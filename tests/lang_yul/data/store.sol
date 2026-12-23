// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

enum Kind { A, B, C }
struct Small { uint8 a; int16 b; address c; bool d; bytes3 e; Kind kind; }
struct Row { uint64 id; Small small; string name; uint16[] tags; address who; int128[3] pair; }
struct Book { uint256 count; mapping(address => bool) seen; Row[] rows; uint8 last; }

contract Store {
    uint128 public a;
    uint64 public b;
    int8 public c;
    bool public d;
    bytes2 public e;
    address public f;
    Kind public kind;
    int72 public g;
    uint256 public whole;
    Small public small;
    Row public row;
    uint16[] public words;
    int24[11] public table;
    Row[] public rows;
    mapping(address => Small) public bag;
    mapping(string => bytes) public notes;
    uint8[][] public grid;
    uint256[2][] public pairs;
    string public text;
    Book public book;
    mapping(uint256 => Book) public books;
    uint8 public lone;
    string[] public names;
    bool[40][2] public flags;
    mapping(bytes4 => mapping(uint8 => int16)) public deep;
    address[] public hosts;
    bytes5[7] public ends;
    uint64 transient t;
    address transient u;
    int32 transient v;

    function set_a(uint128 x) external { a = x; }
    function set_b(uint64 x) external { b = x; }
    function set_c(int8 x) external { c = x; }
    function set_d(bool x) external { d = x; }
    function set_e(bytes2 x) external { e = x; }
    function set_f(address x) external { f = x; }
    function set_kind(Kind x) external { kind = x; }
    function set_g(int72 x) external { g = x; }
    function set_lone(uint8 x) external { lone = x; }
    function add_b(uint64 x) external { b += x; }
    function sub_c(int8 x) external { c -= x; }
    function swap(uint128 x, uint64 y) external { (a, b, whole) = (x, y, a); }
    function delete_words() external { delete a; delete c; delete e; delete kind; }

    function set_small(Small memory x) external { small = x; }
    function set_small_e(bytes3 x) external { small.e = x; }
    function set_small_b(int16 x) external { small.b += x; }
    function get_small() external view returns (Small memory) { return small; }
    function delete_small() external { delete small; }
    function set_row(Row memory x) external { row = x; }
    function get_row() external view returns (Row memory) { return row; }
    function delete_row() external { delete row; }
    function set_pair(uint256 i, int128 x) external { row.pair[i] = x; }
    function get_pair() external view returns (int128[3] memory) { return row.pair; }

    function set_words(uint16[] memory x) external { words = x; }
    function get_words() external view returns (uint16[] memory) { return words; }
    function push_words(uint16 x) external { words.push(x); }
    function grow_words() external { words.push(); }
    function pop_words() external { words.pop(); }
    function set_word(uint256 i, uint16 x) external { words[i] = x; }
    function add_word(uint256 i, uint16 x) external { words[i] += x; }
    function delete_word(uint256 i) external { delete words[i]; }
    function delete_all_words() external { delete words; }
    function count_words() external view returns (uint256) { return words.length; }
    function set_fixed(int24[11] memory x) external { table = x; }
    function get_fixed() external view returns (int24[11] memory) { return table; }
    function set_fixed_at(uint256 i, int24 x) external { table[i] = x; }
    function delete_fixed() external { delete table; }
    function set_ends(bytes5[7] memory x) external { ends = x; }
    function get_ends() external view returns (bytes5[7] memory) { return ends; }
    function set_hosts(address[] memory x) external { hosts = x; }
    function get_hosts() external view returns (address[] memory) { return hosts; }
    function push_host(address x) external { hosts.push(x); }
    function pop_host() external { hosts.pop(); }

    // Without the IR pipeline, solc cannot store an array of structs from memory as a whole.
    function set_rows(Row[] memory x) external {
        while (rows.length > x.length) rows.pop();
        for (uint256 i = 0; i < x.length; i++) if (i < rows.length) rows[i] = x[i]; else rows.push(x[i]);
    }
    function get_rows() external view returns (Row[] memory) { return rows; }
    function push_row(Row memory x) external { rows.push(x); }
    function grow_rows() external { rows.push(); }
    function pop_row() external { rows.pop(); }
    function delete_rows() external { delete rows; }
    function delete_row_at(uint256 i) external { delete rows[i]; }
    function set_row_tag(uint256 i, uint256 j, uint16 x) external { rows[i].tags[j] = x; }
    function push_row_tag(uint256 i, uint16 x) external { rows[i].tags.push(x); }
    function set_row_name(uint256 i, string memory x) external { rows[i].name = x; }
    function copy_row(uint256 i, uint256 j) external { Row memory x = rows[j]; rows[i] = x; }

    function set_bag(address k, Small memory x) external { bag[k] = x; }
    function set_bag_a(address k, uint8 x) external { bag[k].a += x; }
    function delete_bag(address k) external { delete bag[k]; }
    function set_note(string memory k, bytes memory x) external { notes[k] = x; }
    function get_note(string memory k) external view returns (bytes memory) { return notes[k]; }
    function delete_note(string memory k) external { delete notes[k]; }

    function set_grid(uint8[][] memory x) external { grid = x; }
    function get_grid() external view returns (uint8[][] memory) { return grid; }
    function push_grid(uint8[] memory x) external { grid.push(x); }
    function pop_grid() external { grid.pop(); }
    function set_grid_at(uint256 i, uint256 j, uint8 x) external { grid[i][j] = x; }
    function set_grid_row(uint256 i, uint8[] memory x) external { grid[i] = x; }
    function set_pairs(uint256[2][] memory x) external { pairs = x; }
    function get_pairs() external view returns (uint256[2][] memory) { return pairs; }
    function set_pairs_at(uint256 i, uint256 j, uint256 x) external { pairs[i][j] = x; }
    function pop_pairs() external { pairs.pop(); }

    function set_text(string memory x) external { text = x; }
    function get_text() external view returns (string memory) { return text; }
    function text_length() external view returns (uint256) { return bytes(text).length; }
    function delete_text() external { delete text; }
    function set_names(string[] memory x) external { names = x; }
    function get_names() external view returns (string[] memory) { return names; }
    function push_name(string memory x) external { names.push(x); }
    function pop_name() external { names.pop(); }
    function delete_names() external { delete names; }

    function fill_book(address k, uint256 n, Row memory x) external {
        book.count = n; book.seen[k] = true; book.rows.push(x); book.last = 7;
    }
    function delete_book() external { delete book; }
    function seen(address k) external view returns (bool) { return book.seen[k]; }
    function fill_books(uint256 i, address k, Row memory x) external { books[i].seen[k] = true; books[i].rows.push(x); books[i].last = 9; }
    function delete_books(uint256 i) external { delete books[i]; }
    function seen_in(uint256 i, address k) external view returns (bool) { return books[i].seen[k]; }
    function set_flags(bool[40][2] memory x) external { flags = x; }
    function set_flag(uint256 i, uint256 j, bool x) external { flags[i][j] = x; }
    function get_flags() external view returns (bool[40][2] memory) { return flags; }
    function delete_flag_row(uint256 i) external { delete flags[i]; }
    function set_deep(bytes4 k, uint8 l, int16 x) external { deep[k][l] = x; }

    function passing(uint64 x, address y, int32 z) external returns (uint64, address, int32, uint64) {
        uint64 before = t;
        t = x; u = y; v = z;
        t += 1;
        delete v;
        v -= z / 2;
        return (t, u, v, before);
    }
}
