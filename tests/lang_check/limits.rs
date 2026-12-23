//! Each size limit of the compiler, from both sides: the last program it admits and the first it refuses. The numbers
//! are those of the Limits section of `docs/language.md`.

use std::time::{Duration, Instant};

use super::{check_files, compile_all, in_contract};

fn limit(what: &str, most: usize, message: &str, source: impl Fn(usize) -> String) {
    if let Err(e) = compile_all(&source(most)) {
        panic!("{what}: {most} is refused: {e}");
    }
    let error = compile_all(&source(most + 1)).err().unwrap_or_else(|| panic!("{what}: {} is admitted", most + 1));
    assert!(error.contains(message), "{what}: {error}");
}

fn constant(value: &str) -> String {
    format!("const X: uint256 = {value};\ncontract C {{ }}")
}

/// `n` declarations, each given its index, from the first to the last or the other way round.
fn declarations(n: usize, reverse: bool, line: impl Fn(usize) -> String) -> String {
    let mut lines: Vec<String> = (0..n).map(line).collect();
    if reverse {
        lines.reverse();
    }
    lines.join("\n")
}

#[test]
fn each_limit_admits_its_last_value_and_refuses_the_next() {
    limit("array elements", 1024, "an array length must be from 1 to 1024", |n| {
        in_contract(&format!("fn f(a: [uint8; {n}]) internal {{ }}"))
    });
    limit("repeated elements", 1024, "an array length must be from 1 to 1024", |n| {
        in_contract(&format!("fn f() internal {{ let a = [true; {n}]; }}"))
    });
    limit("words of a value", 4096, "holds more than 4096 words", |n| {
        let last = n - 4000;
        format!("struct S {{ a: [[uint8; 1000]; 4], b: [uint8; {last}] }}\ncontract C {{ }}")
    });
    limit("variants", 256, "the most is 256", |n| {
        let variants = (0..n).map(|i| format!("V{i}")).collect::<Vec<_>>().join(", ");
        format!("enum E {{ {variants} }}\ncontract C {{ }}")
    });
    limit("item parameters", 8, "an item takes at most 8 parameters, not 9", |n| {
        format!("item f({}) -> (bool);\ncontract C {{ }}", vec!["uint256"; n].join(", "))
    });
    limit("nested types", 64, "types nest more than 64 deep", |n| {
        in_contract(&format!("fn f(a: {}uint8{}) internal {{ }}", "[".repeat(n), "; 1]".repeat(n)))
    });
    // The order of the declarations must not matter to a chain's length.
    for reverse in [false, true] {
        limit("constants", 64, "constants refer to each other more than 64 deep", |n| {
            let chain = declarations(n, reverse, |i| match i {
                0 => "const C0: uint8 = 1;".to_owned(),
                _ => format!("const C{i}: uint8 = C{};", i - 1),
            });
            format!("{chain}\ncontract C {{ }}")
        });
        limit("inheritance", 128, "contracts inherit more than 128 deep", |n| {
            let chain = declarations(n - 1, reverse, |i| match i {
                0 => "abstract contract A0 { }".to_owned(),
                _ => format!("abstract contract A{i} is A{} {{ }}", i - 1),
            });
            format!("{chain}\ncontract C is A{} {{ }}", n - 2)
        });
    }
    limit("literal digits", 1024, "this literal has more than 1024 digits", |n| constant(&"0".repeat(n)));
    limit("literal bits", 4096, "this literal is too large", |n| constant(&format!("(1 << {0}) >> {0}", n - 1)));
    limit("nested expressions", 128, "this nests more than 128 levels deep", |n| {
        // The number inside the parentheses is a level too.
        constant(&format!("{}1{}", "(".repeat(n - 1), ")".repeat(n - 1)))
    });
}

#[test]
fn creation_is_limited() {
    // The root creates `A1`, which creates `A2`, and so on.
    limit("creators", 16, "contracts create each other more than 16 deep", |n| {
        let file = |i: usize| {
            let (import, create) = match i + 1 {
                next if next < n => {
                    (format!("import {{ A{next} }} from \"a{next}.barchan\";"), format!("new A{next}();"))
                }
                _ => Default::default(),
            };
            let separator = if i == 0 { String::new() } else { format!("--- a{i}.barchan\n") };
            format!("{separator}{import}\ncontract A{i} {{ fn f() external {{ {create} }} }}\n")
        };
        (0..n).map(file).collect::<String>()
    });
    limit("contracts created", 1024, "this program holds more than 1024 contracts", |n| {
        let names: Vec<String> = (1..n).map(|i| format!("A{i}")).collect();
        let create: String = names.iter().map(|a| format!("new {a}(); ")).collect();
        let created: String = names.iter().map(|a| format!("contract {a} {{ }}\n")).collect();
        let imports = names.join(", ");
        format!(
            "import {{ {imports} }} from \"a.barchan\";\ncontract C {{ fn f() external {{ {create} }} }}
--- a.barchan\n{created}"
        )
    });
}

/// The bound is far above what these need. Work that grows with the square or cube of their size exceeds it.
#[test]
fn large_programs_check_quickly() {
    let quickly = |what: &str, check: &dyn Fn()| {
        let start = Instant::now();
        check();
        let took = start.elapsed();
        assert!(took < Duration::from_secs(10), "{what} took {took:?}");
    };
    quickly("40 layers of 30 interfaces", &|| {
        let layer = |l: usize| (0..30).map(|i| format!("L{l}_{i}")).collect::<Vec<_>>();
        let mut source = String::from("contract C { }\n");
        for l in 0..40 {
            let bases = if l == 0 { String::new() } else { format!("is {}", layer(l - 1).join(", ")) };
            layer(l).iter().for_each(|name| source += &format!("interface {name} {bases} {{ }}\n"));
        }
        drop(compile_all(&source).unwrap());
    });
    quickly("15 layers where each of 3 contracts creates all of the next", &|| {
        let layer = |l: usize| (0..3).map(|i| format!("L{l}_{i}")).collect::<Vec<_>>();
        let mut source = String::new();
        for l in 0..15 {
            let next = if l < 14 { layer(l + 1) } else { vec![] };
            if l < 14 {
                source += &format!("import {{ {} }} from \"l{}.barchan\";\n", next.join(", "), l + 1);
            }
            let body: String = next.iter().map(|name| format!("new {name}(); ")).collect();
            let names = if l == 0 { vec!["C".to_owned()] } else { layer(l) };
            names.iter().for_each(|name| source += &format!("contract {name} {{ fn f() external {{ {body} }} }}\n"));
            if l < 14 {
                source += &format!("--- l{}.barchan\n", l + 1);
            }
        }
        assert!(compile_all(&source).unwrap_err().contains("more than 1024 contracts"));
    });
    quickly("a chain of 20,000 files that each define `f`", &|| {
        let path = |i: usize| if i == 0 { "contract.barchan".to_owned() } else { format!("f{i}.barchan") };
        let import = |i: usize| format!("import {{ f as below }} from \"{}\";", path(i + 1));
        let file = |i: usize| match i {
            0 => format!("{} contract C {{ }}", import(i)),
            20_000 => "fn f() pure { }".to_owned(),
            _ => format!("{} fn f() pure {{ below(); }}", import(i)),
        };
        let files: Vec<(String, String)> = (0..=20_000).map(|i| (path(i), file(i))).collect();
        let files: Vec<(&str, &str)> = files.iter().map(|(path, text)| (path.as_str(), text.as_str())).collect();
        drop(check_files(&files).unwrap());
    });
}
