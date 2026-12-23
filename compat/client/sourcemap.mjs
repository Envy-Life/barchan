// A decoder for solc source maps, following https://docs.soliditylang.org/en/v0.8.30/internals/source_mappings.html.
// It knows nothing about which compiler wrote the artifact.

const bytesOf = (hex) => Buffer.from(hex.replace(/^0x/, ""), "hex");

/** The program counter of every instruction, in order. */
export function instructionStarts(runtimeHex) {
  const code = bytesOf(runtimeHex);
  const starts = [];
  for (let pc = 0; pc < code.length; pc++) {
    starts.push(pc);
    if (code[pc] >= 0x60 && code[pc] <= 0x7f) pc += code[pc] - 0x5f;
  }
  return starts;
}

/** Expands `s:l:f:j:m` entries, where an empty field repeats the previous entry's. */
export function decodeSourceMap(sourceMap) {
  let previous = ["-1", "-1", "-1", "-", "0"];
  return sourceMap.split(";").map((entry) => {
    const fields = entry.split(":");
    previous = previous.map((old, i) => (fields[i] ? fields[i] : old));
    const [start, length, file] = previous.slice(0, 3).map(Number);
    return { start, length, file, jump: previous[3] };
  });
}

/**
 * The file that declares the contract, its source index and its text. This is the one place that reads two shapes:
 * Foundry keeps the text in the solc metadata, and Barchan, which has no solc metadata, in `sources` keyed by file.
 */
export function declaringSource(artifact) {
  if (artifact.sources) {
    const [file, { id, content }] = Object.entries(artifact.sources).find(([, source]) => source.id === artifact.id);
    return { file, id, content };
  }
  const [file] = Object.keys(artifact.metadata.settings.compilationTarget);
  return { file, id: artifact.id, content: artifact.metadata.sources[file].content };
}

/** The source range of the instruction at `pc`. Offsets in a source map count bytes, not characters. */
export function locate(artifact, pc) {
  const { object, sourceMap } = artifact.deployedBytecode;
  const instruction = instructionStarts(object).indexOf(pc);
  if (instruction < 0) throw new Error(`pc ${pc} is not an instruction of the artifact's runtime`);
  const entry = decodeSourceMap(sourceMap)[instruction];
  if (!entry) throw new Error(`the source map has no entry for instruction ${instruction}`);
  const { file, id, content } = declaringSource(artifact);
  if (entry.file !== id) throw new Error(`instruction ${instruction} maps to source ${entry.file}, not ${file}`);
  const source = Buffer.from(content, "utf8");
  if (entry.start < 0 || entry.start + entry.length > source.length) throw new Error("the range is outside the source");
  const before = source.subarray(0, entry.start).toString("utf8").split("\n");
  return {
    pc,
    instruction,
    file,
    line: before.length,
    sourceLine: content.split("\n")[before.length - 1].trim(),
    column: before.at(-1).length + 1,
    text: source.subarray(entry.start, entry.start + entry.length).toString("utf8"),
    enclosing: before.findLast((line) => /^\s*(function|nonpayable|view)\s/.test(line))?.trim() ?? null,
  };
}

/**
 * The source ranges behind a failed top-level call, innermost first: where it failed, then each call site that led
 * there. solc marks a jump into a function `i` and one out of it `o`. Several failures may share one revert block, so
 * the last conditional jump, not the revert, says which check failed.
 */
export function failingFrames(artifact, structLogs) {
  const starts = new Map(instructionStarts(artifact.deployedBytecode.object).map((pc, i) => [pc, i]));
  const map = decodeSourceMap(artifact.deployedBytecode.sourceMap);
  const branch = structLogs.findLastIndex((log) => log.op === "JUMPI" && log.depth === 1);
  if (branch < 0) throw new Error("the trace has no conditional jump");
  const calls = [];
  for (const { pc, op, depth } of structLogs.slice(0, branch)) {
    if (depth !== 1 || op !== "JUMP") continue;
    const jump = map[starts.get(pc)]?.jump;
    if (jump === "i") calls.push(pc);
    if (jump === "o") calls.pop();
  }
  return [structLogs[branch].pc, ...calls.reverse()].map((pc) => locate(artifact, pc));
}
