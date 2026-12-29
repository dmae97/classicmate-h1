mod sha256;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::env;
use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const LIMIT: usize = 65_536;
const MAX_CLAUSES: usize = 128;
const _: () = assert!(
    MAX_CLAUSES <= u16::MAX as usize,
    "step refs must fit JsonValue::Int(u16)"
);
const MAX_ATOMS: usize = 96;
const MAX_NAME_LEN: usize = 48;
const MAX_JSON_DEPTH: usize = 3;
const MAX_INT_DIGITS: usize = 3;

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "riscv64",
        target_arch = "riscv32",
        target_arch = "s390x",
        target_arch = "loongarch64"
    )
))]
const UNIX_O_NOFOLLOW: i32 = 0x20000;
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm")))]
const UNIX_O_NOFOLLOW: i32 = 0x8000;
#[cfg(all(
    target_os = "linux",
    any(target_arch = "powerpc", target_arch = "powerpc64")
))]
const UNIX_O_NOFOLLOW: i32 = 0x10000;
#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "sparc",
        target_arch = "sparc64",
        target_arch = "mips",
        target_arch = "mips64"
    )
))]
const UNIX_O_NOFOLLOW: i32 = 0x20000;
#[cfg(any(
    target_os = "macos",
    target_os = "freebsd",
    target_os = "openbsd",
    target_os = "netbsd",
    target_os = "ios"
))]
const UNIX_O_NOFOLLOW: i32 = 0x0100;
#[cfg(all(
    unix,
    not(any(
        all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "riscv64",
                target_arch = "riscv32",
                target_arch = "s390x",
                target_arch = "loongarch64",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "powerpc",
                target_arch = "powerpc64",
                target_arch = "sparc",
                target_arch = "sparc64",
                target_arch = "mips",
                target_arch = "mips64"
            )
        ),
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "ios"
    ))
))]
const UNIX_O_NOFOLLOW: i32 = 0;

#[cfg(all(
    target_os = "linux",
    not(any(
        target_arch = "sparc",
        target_arch = "sparc64",
        target_arch = "mips",
        target_arch = "mips64"
    ))
))]
const UNIX_O_NONBLOCK: i32 = 0x0800;
#[cfg(all(
    target_os = "linux",
    any(target_arch = "sparc", target_arch = "sparc64")
))]
const UNIX_O_NONBLOCK: i32 = 0x4000;
#[cfg(all(target_os = "linux", any(target_arch = "mips", target_arch = "mips64")))]
const UNIX_O_NONBLOCK: i32 = 0x0080;
#[cfg(any(
    target_os = "macos",
    target_os = "freebsd",
    target_os = "openbsd",
    target_os = "netbsd",
    target_os = "ios"
))]
const UNIX_O_NONBLOCK: i32 = 0x0004;
#[cfg(all(
    unix,
    not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "ios"
    ))
))]
const UNIX_O_NONBLOCK: i32 = 0;

#[derive(Debug, Clone, PartialEq, Eq)]
struct Clause {
    label: String,
    inputs: Vec<String>,
    output: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Task {
    clauses: Vec<Clause>,
    goal: String,
}

impl Task {
    fn symbols(&self) -> Vec<String> {
        let mut names = BTreeSet::new();
        names.insert(self.goal.clone());
        for clause in &self.clauses {
            for input in &clause.inputs {
                names.insert(input.clone());
            }
            names.insert(clause.output.clone());
        }
        names.into_iter().collect()
    }

    fn fingerprint(&self) -> String {
        let mut doc = String::from("H1.2\n");
        for clause in &self.clauses {
            doc.push_str(&clause.label);
            for input in &clause.inputs {
                doc.push(' ');
                doc.push_str(input);
            }
            doc.push_str(" -> ");
            doc.push_str(&clause.output);
            doc.push('\n');
        }
        doc.push_str("? ");
        doc.push_str(&self.goal);
        doc.push('\n');
        sha256::hex_digest(doc.as_bytes())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum JsonValue {
    Null,
    Bool(bool),
    Int(u16),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Step {
    label: String,
    refs: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CertPayload {
    Derive(Vec<Step>),
    True(Vec<String>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Certificate {
    h1: String,
    payload: CertPayload,
}

impl Certificate {
    fn to_compact_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\"h1\":");
        push_json_string(&mut out, &self.h1);
        match &self.payload {
            CertPayload::Derive(steps) => {
                out.push_str(",\"derive\":[");
                for (i, step) in steps.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push('[');
                    push_json_string(&mut out, &step.label);
                    for &idx in &step.refs {
                        out.push(',');
                        out.push_str(&idx.to_string());
                    }
                    out.push(']');
                }
                out.push(']');
            }
            CertPayload::True(atoms) => {
                out.push_str(",\"true\":[");
                for (i, atom) in atoms.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    push_json_string(&mut out, atom);
                }
                out.push(']');
            }
        }
        out.push('}');
        out
    }

    fn to_json_value(&self) -> JsonValue {
        let mut obj = BTreeMap::new();
        obj.insert("h1".to_string(), JsonValue::Str(self.h1.clone()));
        match &self.payload {
            CertPayload::Derive(steps) => {
                let mut rows = Vec::with_capacity(steps.len());
                for step in steps {
                    let mut row = Vec::with_capacity(1 + step.refs.len());
                    row.push(JsonValue::Str(step.label.clone()));
                    for &idx in &step.refs {
                        row.push(JsonValue::Int(
                            u16::try_from(idx).expect("step refs are bounded by MAX_CLAUSES"),
                        ));
                    }
                    rows.push(JsonValue::Array(row));
                }
                obj.insert("derive".to_string(), JsonValue::Array(rows));
            }
            CertPayload::True(atoms) => {
                let rows = atoms.iter().cloned().map(JsonValue::Str).collect();
                obj.insert("true".to_string(), JsonValue::Array(rows));
            }
        }
        JsonValue::Object(obj)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Evidence {
    Derive(Vec<Clause>),
    Countermodel(BTreeSet<String>),
}

fn push_json_string(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn reject_symlink_ancestors(path: &Path, label: &str) -> Result<PathBuf, String> {
    // A blank name ("", "   ", "\t") is never an intended artifact path.
    if path.as_os_str().to_string_lossy().trim().is_empty() {
        return Err(format!("{label}: empty path"));
    }
    if fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink()) {
        return Err(format!("{}: symlinks are not permitted", path.display()));
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        env::current_dir()
            .map_err(|e| format!("{}: {e}", path.display()))?
            .join(path)
    };
    let mut cur = PathBuf::new();
    for comp in abs.components() {
        use std::path::Component;
        match comp {
            Component::Prefix(p) => cur.push(p.as_os_str()),
            Component::RootDir => cur.push(Path::new("/")),
            Component::CurDir => {}
            Component::ParentDir => {
                cur.pop();
            }
            Component::Normal(part) => {
                cur.push(part);
                if fs::symlink_metadata(&cur).is_ok_and(|m| m.file_type().is_symlink()) {
                    return Err(format!("{}: symlinks are not permitted", path.display()));
                }
            }
        }
    }
    Ok(cur)
}

fn read_utf8(path: &Path) -> Result<String, String> {
    let checked = reject_symlink_ancestors(path, "input")?;
    let lmeta = fs::symlink_metadata(&checked).map_err(|e| format!("{}: {e}", path.display()))?;
    if lmeta.file_type().is_symlink() {
        return Err(format!("{}: refusing symlink", path.display()));
    }
    if !lmeta.file_type().is_file() {
        return Err(format!("{}: expected a regular file", path.display()));
    }
    let file = {
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            OpenOptions::new()
                .read(true)
                .custom_flags(UNIX_O_NOFOLLOW | UNIX_O_NONBLOCK)
                .open(&checked)
                .map_err(|e| format!("{}: {e}", path.display()))?
        }
        #[cfg(not(unix))]
        {
            OpenOptions::new()
                .read(true)
                .open(&checked)
                .map_err(|e| format!("{}: {e}", path.display()))?
        }
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let fmeta = file
            .metadata()
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if !fmeta.file_type().is_file() || fmeta.dev() != lmeta.dev() || fmeta.ino() != lmeta.ino()
        {
            return Err(format!(
                "{}: refusing symlink or changed file",
                path.display()
            ));
        }
    }
    let mut buf = Vec::new();
    file.take((LIMIT + 1) as u64)
        .read_to_end(&mut buf)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if buf.len() > LIMIT {
        return Err(format!("{}: file exceeds 64 KiB", path.display()));
    }
    String::from_utf8(buf).map_err(|e| {
        let at = e.utf8_error().valid_up_to();
        format!("{}: invalid UTF-8 at byte {at}", path.display())
    })
}

fn write_new_utf8(path: &Path, content: &str) -> Result<(), String> {
    let checked = reject_symlink_ancestors(path, "--lean-out")?;
    if fs::symlink_metadata(&checked).is_ok() {
        return Err(format!(
            "{}: refusing to overwrite existing path or symlink",
            path.display()
        ));
    }
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(UNIX_O_NOFOLLOW);
    }
    let mut file = opts
        .open(&checked)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    // create_new guarantees this process owns the file, so removing it on failure is safe.
    if let Err(e) = file
        .write_all(content.as_bytes())
        .and_then(|()| file.sync_all())
    {
        drop(file);
        let _ = fs::remove_file(&checked);
        return Err(format!("{}: {e}", path.display()));
    }
    Ok(())
}

fn is_valid_name(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() || bytes.len() > MAX_NAME_LEN {
        return false;
    }
    if !bytes[0].is_ascii_alphabetic() {
        return false;
    }
    bytes[1..]
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

fn ascii_splitlines(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\n' | b'\x0b' | b'\x0c' => {
                lines.push(&text[start..i]);
                i += 1;
                start = i;
            }
            b'\r' => {
                lines.push(&text[start..i]);
                if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                    i += 2;
                } else {
                    i += 1;
                }
                start = i;
            }
            _ => {
                i += 1;
            }
        }
    }
    if start < text.len() {
        lines.push(&text[start..]);
    }
    lines
}

fn parse_problem(text: &str) -> Result<Task, String> {
    if text.len() > LIMIT {
        return Err("file exceeds 64 KiB".to_string());
    }
    let mut rows = Vec::new();
    let mut end: Option<String> = None;
    let mut ids = HashSet::new();

    for (idx, line) in ascii_splitlines(text).into_iter().enumerate() {
        let no = idx + 1;
        let body = match line.split_once('#') {
            Some((head, _)) => head,
            None => line,
        };
        let tokens: Vec<&str> = body.split_ascii_whitespace().collect();
        if tokens.is_empty() {
            continue;
        }
        if end.is_some() {
            return Err("query must be last".to_string());
        }

        let (tag, conditions, result): (&str, Vec<&str>, &str) = match tokens.as_slice() {
            ["query", g] if is_valid_name(g) => {
                end = Some((*g).to_string());
                continue;
            }
            ["fact", tag, result] => (*tag, Vec::new(), *result),
            ["infer", tag, a, "->", result] => (*tag, vec![*a], *result),
            ["infer", tag, a, b, "->", result] => (*tag, vec![*a, *b], *result),
            _ => return Err(format!("line {no}: invalid statement")),
        };

        if ids.contains(tag)
            || !is_valid_name(tag)
            || !is_valid_name(result)
            || !conditions.iter().all(|c| is_valid_name(c))
        {
            return Err(format!("line {no}: duplicate label or bad identifier"));
        }

        ids.insert(tag.to_string());
        rows.push(Clause {
            label: tag.to_string(),
            inputs: conditions.into_iter().map(str::to_string).collect(),
            output: result.to_string(),
        });
    }

    let Some(goal) = end else {
        return Err("expected one query and at most 128 clauses".to_string());
    };
    if rows.len() > MAX_CLAUSES {
        return Err("expected one query and at most 128 clauses".to_string());
    }
    let task = Task {
        clauses: rows,
        goal,
    };
    if task.symbols().len() > MAX_ATOMS {
        return Err("too many atoms".to_string());
    }
    Ok(task)
}

struct JsonParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn expect_literal(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err("invalid JSON literal".to_string())
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err("truncated unicode escape".to_string());
        }
        let mut value: u16 = 0;
        for &b in &self.bytes[self.pos..self.pos + 4] {
            let nibble = match b {
                b'0'..=b'9' => u16::from(b - b'0'),
                b'a'..=b'f' => u16::from(b - b'a' + 10),
                b'A'..=b'F' => u16::from(b - b'A' + 10),
                _ => return Err("invalid hex digit in unicode escape".to_string()),
            };
            value = (value << 4) | nibble;
        }
        self.pos += 4;
        Ok(value)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err("expected JSON string".to_string());
        }
        self.pos += 1;
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self
                    .peek()
                    .ok_or_else(|| "unterminated JSON escape".to_string())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if !self.bytes[self.pos..].starts_with(b"\\u") {
                                return Err("unpaired high surrogate in JSON string".to_string());
                            }
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err("invalid low surrogate in JSON string".to_string());
                            }
                            let cp = 0x10000
                                + ((u32::from(code) - 0xD800) << 10)
                                + (u32::from(low) - 0xDC00);
                            let ch = char::from_u32(cp)
                                .ok_or_else(|| "invalid unicode scalar value".to_string())?;
                            out.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err("unexpected low surrogate in JSON string".to_string());
                        } else {
                            let ch = char::from_u32(u32::from(code))
                                .ok_or_else(|| "invalid unicode scalar value".to_string())?;
                            out.push(ch);
                        }
                    }
                    _ => return Err("invalid JSON escape sequence".to_string()),
                }
            } else if b < 0x20 {
                return Err("unescaped control character in JSON string".to_string());
            } else if b < 0x80 {
                out.push(b as char);
                self.pos += 1;
            } else {
                let ch = self.src[self.pos..]
                    .chars()
                    .next()
                    .ok_or_else(|| "unexpected EOF in JSON string".to_string())?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_uint(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if let Some(next) = self.peek() {
                    if next.is_ascii_digit() {
                        return Err("leading zero in JSON number".to_string());
                    }
                    if matches!(next, b'.' | b'e' | b'E') {
                        return Err("only bounded integer references allowed".to_string());
                    }
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while let Some(b) = self.peek() {
                    if b.is_ascii_digit() {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                if let Some(next) = self.peek() {
                    if matches!(next, b'.' | b'e' | b'E') {
                        return Err("only bounded integer references allowed".to_string());
                    }
                }
            }
            _ => return Err("only bounded integer references allowed".to_string()),
        }

        let digits = &self.bytes[start..self.pos];
        if digits.len() > MAX_INT_DIGITS {
            return Err("only bounded integer references allowed".to_string());
        }
        let mut value: u16 = 0;
        for &d in digits {
            value = value * 10 + u16::from(d - b'0');
        }
        Ok(JsonValue::Int(value))
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_DEPTH {
            return Err("excessive nesting".to_string());
        }
        self.pos += 1; // consume '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => return Err("expected ',' or ']' in JSON array".to_string()),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_DEPTH {
            return Err("excessive nesting".to_string());
        }
        self.pos += 1; // consume '{'
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err("expected ':' after JSON object key".to_string());
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            if map.insert(key, val).is_some() {
                return Err("repeated key".to_string());
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err("expected ',' or '}' in JSON object".to_string()),
            }
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'"') => self.parse_string().map(JsonValue::Str),
            Some(b't') => {
                self.expect_literal(b"true")?;
                Ok(JsonValue::Bool(true))
            }
            Some(b'f') => {
                self.expect_literal(b"false")?;
                Ok(JsonValue::Bool(false))
            }
            Some(b'n') => {
                self.expect_literal(b"null")?;
                Ok(JsonValue::Null)
            }
            Some(b'0'..=b'9') => self.parse_uint(),
            Some(b'-' | b'+' | b'N' | b'I') => {
                Err("only bounded integer references allowed".to_string())
            }
            _ => Err("invalid JSON value".to_string()),
        }
    }
}

fn decode(text: &str) -> Result<JsonValue, String> {
    let mut parser = JsonParser::new(text);
    let value = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err("trailing data after JSON value".to_string());
    }
    Ok(value)
}

fn inspect(task: &Task, witness: &JsonValue) -> Result<Evidence, String> {
    let JsonValue::Object(obj) = witness else {
        return Err("problem digest mismatch".to_string());
    };
    let expected_digest = task.fingerprint();
    match obj.get("h1") {
        Some(JsonValue::Str(digest)) if *digest == expected_digest => {}
        _ => return Err("problem digest mismatch".to_string()),
    }

    if obj.len() == 2 && obj.contains_key("true") {
        let Some(JsonValue::Array(chosen)) = obj.get("true") else {
            return Err("expected a list of true atoms".to_string());
        };
        let mut yes = BTreeSet::new();
        for item in chosen {
            let JsonValue::Str(atom) = item else {
                return Err("expected a list of true atoms".to_string());
            };
            yes.insert(atom.clone());
        }
        let symbols: BTreeSet<String> = task.symbols().into_iter().collect();
        if yes.len() != chosen.len() || !yes.is_subset(&symbols) || yes.contains(&task.goal) {
            return Err("invalid atom assignment".to_string());
        }
        for clause in &task.clauses {
            if clause.inputs.iter().all(|a| yes.contains(a)) && !yes.contains(&clause.output) {
                return Err(format!("unsatisfied clause {}", clause.label));
            }
        }
        return Ok(Evidence::Countermodel(yes));
    }

    if obj.len() != 2 || !obj.contains_key("derive") {
        return Err("expected exactly one certificate".to_string());
    }

    let Some(JsonValue::Array(steps)) = obj.get("derive") else {
        return Err("invalid proof length".to_string());
    };
    let num_symbols = task.symbols().len();
    if steps.is_empty() || steps.len() > num_symbols || steps.len() > MAX_ATOMS {
        return Err("invalid proof length".to_string());
    }

    let table: HashMap<&str, &Clause> =
        task.clauses.iter().map(|c| (c.label.as_str(), c)).collect();
    let mut path: Vec<Clause> = Vec::with_capacity(steps.len());
    let mut reach: Vec<u128> = Vec::with_capacity(steps.len());
    let mut heads: HashSet<&str> = HashSet::with_capacity(steps.len());

    for (n, item) in steps.iter().enumerate() {
        let JsonValue::Array(elems) = item else {
            return Err(format!("bad step {n}"));
        };
        let Some(JsonValue::Str(label)) = elems.first() else {
            return Err(format!("bad step {n}"));
        };
        let Some(&clause) = table.get(label.as_str()) else {
            return Err(format!("bad step {n}"));
        };
        if heads.contains(clause.output.as_str()) || elems.len() != 1 + clause.inputs.len() {
            return Err(format!("non-unique output or wrong arity at {n}"));
        }

        let mut mask: u128 = 1u128 << n;
        for (arg, atom) in elems[1..].iter().zip(clause.inputs.iter()) {
            let JsonValue::Int(idx_u16) = arg else {
                return Err(format!("bad reference at {n}"));
            };
            let idx = *idx_u16 as usize;
            if idx >= n || path[idx].output != *atom {
                return Err(format!("bad reference at {n}"));
            }
            mask |= reach[idx];
        }

        heads.insert(clause.output.as_str());
        path.push(clause.clone());
        reach.push(mask);
    }

    let full_mask = (1u128 << path.len()) - 1;
    let last_output_ok = path.last().is_some_and(|c| c.output == task.goal);
    let all_reached = reach.last().is_some_and(|&m| m == full_mask);
    if !last_output_ok || !all_reached {
        return Err("wrong conclusion or unused steps".to_string());
    }

    Ok(Evidence::Derive(path))
}

fn visit_postorder<'a>(
    atom: &'a str,
    chosen: &HashMap<&'a str, &'a Clause>,
    positions: &mut HashMap<&'a str, usize>,
    path: &mut Vec<Step>,
) -> usize {
    if let Some(&pos) = positions.get(atom) {
        return pos;
    }
    let clause = chosen[atom];
    let mut refs = Vec::with_capacity(clause.inputs.len());
    for input in &clause.inputs {
        refs.push(visit_postorder(input.as_str(), chosen, positions, path));
    }
    let pos = path.len();
    positions.insert(atom, pos);
    path.push(Step {
        label: clause.label.clone(),
        refs,
    });
    pos
}

fn produce(task: &Task) -> Result<Certificate, String> {
    let mut chosen: HashMap<&str, &Clause> = HashMap::new();
    let max_rounds = task.symbols().len();
    for _ in 0..max_rounds {
        let mut fresh: Vec<&Clause> = Vec::new();
        for clause in &task.clauses {
            if !chosen.contains_key(clause.output.as_str())
                && clause
                    .inputs
                    .iter()
                    .all(|input| chosen.contains_key(input.as_str()))
            {
                fresh.push(clause);
            }
        }
        if fresh.is_empty() {
            break;
        }
        for clause in fresh {
            chosen.entry(clause.output.as_str()).or_insert(clause);
        }
    }

    let payload = if chosen.contains_key(task.goal.as_str()) {
        let mut positions: HashMap<&str, usize> = HashMap::new();
        let mut path: Vec<Step> = Vec::new();
        visit_postorder(task.goal.as_str(), &chosen, &mut positions, &mut path);
        CertPayload::Derive(path)
    } else {
        let mut atoms: Vec<String> = chosen.keys().map(|s| (*s).to_string()).collect();
        atoms.sort();
        CertPayload::True(atoms)
    };

    let cert = Certificate {
        h1: task.fingerprint(),
        payload,
    };
    inspect(task, &cert.to_json_value())?;
    Ok(cert)
}

fn format_nat_list(nums: &[usize]) -> String {
    let mut out = String::from("[");
    for (i, n) in nums.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&n.to_string());
    }
    out.push(']');
    out
}

fn encode_rules(rows: &[Clause], nums: &HashMap<&str, usize>) -> String {
    let mut out = String::from("[");
    for (i, clause) in rows.iter().enumerate() {
        if i > 0 {
            out.push_str(",\n  ");
        }
        let inputs: Vec<usize> = clause.inputs.iter().map(|a| nums[a.as_str()]).collect();
        let output = nums[clause.output.as_str()];
        out.push('⟨');
        out.push_str(&format_nat_list(&inputs));
        out.push_str(", ");
        out.push_str(&output.to_string());
        out.push('⟩');
    }
    out.push(']');
    out
}

fn emit_lean(task: &Task, witness: &JsonValue) -> Result<String, String> {
    let checked = inspect(task, witness)?;
    let order = task.symbols();
    let nums: HashMap<&str, usize> = order
        .iter()
        .enumerate()
        .map(|(k, s)| (s.as_str(), k))
        .collect();
    let target = nums[task.goal.as_str()];

    let mut lines = vec![
        "import Horn".to_string(),
        "open Horn".to_string(),
        "namespace Replay".to_string(),
        "set_option maxHeartbeats 2000000".to_string(),
        "set_option maxRecDepth 4096".to_string(),
        format!("-- H1.2 {}", task.fingerprint()),
        format!("-- Atoms starting at 0: {}", order.join(", ")),
        format!(
            "def rules : List Rule := {}",
            encode_rules(&task.clauses, &nums)
        ),
    ];

    match checked {
        Evidence::Derive(steps) => {
            lines.push(format!(
                "def evidence : List Rule := {}",
                encode_rules(&steps, &nums)
            ));
            lines.push(format!("theorem verdict : Entails rules {target} :="));
            lines.push("  proof_sound (steps := evidence) (by decide)".to_string());
        }
        Evidence::Countermodel(atoms) => {
            let mut vals: Vec<usize> = atoms.iter().map(|a| nums[a.as_str()]).collect();
            vals.sort_unstable();
            lines.push(format!(
                "def assignment (a : Nat) : Bool := ({} : List Nat).contains a",
                format_nat_list(&vals)
            ));
            lines.push(format!("theorem verdict : ¬ Entails rules {target} :="));
            lines.push("  counterexample_sound (v := assignment) (by decide)".to_string());
        }
    }

    lines.push("#print axioms verdict".to_string());
    lines.push("end Replay".to_string());
    lines.push(String::new());
    Ok(lines.join("\n"))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct OracleSummary {
    total: usize,
    positive: usize,
    negative: usize,
    mismatches: usize,
}

fn run_oracle() -> Result<OracleSummary, String> {
    run_oracle_with(|_, _, _| true)
}

/// Exhaustive truth-table oracle. `extra_check(task, decoded_certificate, expected_entailment)`
/// runs on every case before the verdict is scored; returning `false` counts the case as a mismatch.
fn run_oracle_with(
    mut extra_check: impl FnMut(&Task, &JsonValue, bool) -> bool,
) -> Result<OracleSummary, String> {
    let cols: [(&str, u8); 3] = [("A", 0xAA), ("B", 0xCC), ("C", 0xF0)];
    let col_of = |atom: &str| -> u8 {
        match atom {
            "A" => 0xAA,
            "B" => 0xCC,
            "C" => 0xF0,
            _ => unreachable!(),
        }
    };

    let mut catalog: Vec<(Vec<&str>, &str)> = Vec::with_capacity(11);
    for p in ["", "A", "B", "C"] {
        for &(q, _) in &cols {
            if q != p {
                let premises = if p.is_empty() { Vec::new() } else { vec![p] };
                catalog.push((premises, q));
            }
        }
    }
    catalog.push((vec!["A", "B"], "C"));
    catalog.push((vec!["B", "C"], "A"));

    let mut rows: Vec<(String, u8)> = Vec::with_capacity(catalog.len());
    for (i, (premises, head)) in catalog.iter().enumerate() {
        let mut body = 0xFFu8;
        for &a in premises {
            body &= col_of(a);
        }
        let line = if premises.is_empty() {
            format!("fact r{i} {head}")
        } else {
            format!("infer r{i} {} -> {head}", premises.join(" "))
        };
        let allowed = (0xFF ^ body) | col_of(head);
        rows.push((line, allowed));
    }

    let mut positive = 0usize;
    let mut negative = 0usize;
    let mut mismatches = 0usize;

    for subset in 0..(1usize << rows.len()) {
        let mut models = 0xFFu8;
        let mut prefix = String::new();
        for (j, (line, allowed)) in rows.iter().enumerate() {
            if (subset & (1 << j)) != 0 {
                prefix.push_str(line);
                prefix.push('\n');
                models &= *allowed;
            }
        }

        for &(goal, truth) in &cols {
            let expected = (models & (0xFF ^ truth)) == 0;
            let mut src = prefix.clone();
            src.push_str("query ");
            src.push_str(goal);
            let task = parse_problem(&src)?;
            let cert = produce(&task)?;
            let json_text = cert.to_compact_json();
            let decoded = decode(&json_text)?;
            let verdict = inspect(&task, &decoded)?;
            if !extra_check(&task, &decoded, expected) {
                mismatches += 1;
                continue;
            }

            match (expected, verdict) {
                (true, Evidence::Derive(_)) => {
                    positive += 1;
                }
                (false, Evidence::Countermodel(yes)) => {
                    let mut val = 0u8;
                    for (j, &(atom, _)) in cols.iter().enumerate() {
                        if yes.contains(atom) {
                            val |= 1u8 << j;
                        }
                    }
                    if ((1u8 << val) & models & (0xFF ^ truth)) == 0 {
                        mismatches += 1;
                    } else {
                        negative += 1;
                    }
                }
                _ => {
                    mismatches += 1;
                }
            }
        }
    }

    let total = positive + negative + mismatches;
    Ok(OracleSummary {
        total,
        positive,
        negative,
        mismatches,
    })
}

enum Command {
    Solve {
        task: PathBuf,
    },
    Check {
        task: PathBuf,
        cert: PathBuf,
        lean_out: Option<PathBuf>,
    },
    Oracle,
    Help,
}

fn parse_cli(args: &[String]) -> Result<Command, String> {
    let usage = "usage: h1-rs <solve <task.h1> | check <task.h1> <cert.json> [--lean-out NEW_FILE] | oracle>";
    let Some(sub) = args.first().map(String::as_str) else {
        return Err(usage.to_string());
    };
    match sub {
        "-h" | "--help" => Ok(Command::Help),
        "solve" => {
            if args[1..].iter().any(|a| a == "-h" || a == "--help") {
                return Ok(Command::Help);
            }
            if args.len() != 2 || args[1].starts_with('-') {
                return Err("usage: h1-rs solve <task.h1>".to_string());
            }
            Ok(Command::Solve {
                task: PathBuf::from(&args[1]),
            })
        }
        "check" => {
            let mut positionals: Vec<PathBuf> = Vec::new();
            let mut lean_out: Option<PathBuf> = None;
            let check_usage = "usage: h1-rs check <task.h1> <cert.json> [--lean-out NEW_FILE]";
            let mut i = 1;
            while i < args.len() {
                let arg = &args[i];
                if arg == "--lean-out" {
                    if lean_out.is_some() || i + 1 >= args.len() || args[i + 1].starts_with('-') {
                        return Err(check_usage.to_string());
                    }
                    lean_out = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else if let Some(val) = arg.strip_prefix("--lean-out=") {
                    if lean_out.is_some() {
                        return Err(check_usage.to_string());
                    }
                    lean_out = Some(PathBuf::from(val));
                    i += 1;
                } else if arg == "-h" || arg == "--help" {
                    return Ok(Command::Help);
                } else if arg.starts_with('-') {
                    return Err(format!("unrecognized argument: {arg}"));
                } else {
                    positionals.push(PathBuf::from(arg));
                    i += 1;
                }
            }
            if positionals.len() != 2 {
                return Err(check_usage.to_string());
            }
            let cert = positionals.pop().unwrap();
            let task = positionals.pop().unwrap();
            Ok(Command::Check {
                task,
                cert,
                lean_out,
            })
        }
        "oracle" => {
            if args.len() == 2 && matches!(args[1].as_str(), "-h" | "--help") {
                return Ok(Command::Help);
            }
            if args.len() != 1 {
                return Err("usage: h1-rs oracle".to_string());
            }
            Ok(Command::Oracle)
        }
        _ => Err(usage.to_string()),
    }
}

fn run(args: &[String]) -> u8 {
    let cmd = match parse_cli(args) {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("{msg}");
            return 2;
        }
    };

    match cmd {
        Command::Help => {
            println!("usage: h1-rs <solve <task.h1> | check <task.h1> <cert.json> [--lean-out NEW_FILE] | oracle>");
            0
        }
        Command::Solve { task: task_path } => {
            let result = (|| -> Result<String, String> {
                let raw = read_utf8(&task_path)?;
                let task = parse_problem(&raw)?;
                let cert = produce(&task)?;
                Ok(cert.to_compact_json())
            })();
            match result {
                Ok(json_out) => {
                    println!("{json_out}");
                    0
                }
                Err(err) => {
                    eprintln!("REJECTED {err}");
                    1
                }
            }
        }
        Command::Check {
            task: task_path,
            cert: cert_path,
            lean_out,
        } => {
            let result = (|| -> Result<(&'static str, String), String> {
                let raw_task = read_utf8(&task_path)?;
                let task = parse_problem(&raw_task)?;
                let raw_cert = read_utf8(&cert_path)?;
                let witness = decode(&raw_cert)?;
                let evidence = inspect(&task, &witness)?;
                if let Some(out_path) = lean_out {
                    write_new_utf8(&out_path, &emit_lean(&task, &witness)?)?;
                }
                let tag = match evidence {
                    Evidence::Derive(_) => "ENTAILS",
                    Evidence::Countermodel(_) => "DOES_NOT_ENTAIL",
                };
                Ok((tag, task.fingerprint()))
            })();
            match result {
                Ok((tag, digest)) => {
                    println!("{tag} {digest}");
                    0
                }
                Err(err) => {
                    eprintln!("REJECTED {err}");
                    1
                }
            }
        }
        Command::Oracle => match run_oracle() {
            Ok(summary)
                if summary.mismatches == 0
                    && summary.total == 6144
                    && summary.positive == 4736
                    && summary.negative == 1408 =>
            {
                println!(
                    "ORACLE_PASS {} {} {}",
                    summary.total, summary.positive, summary.negative
                );
                0
            }
            Ok(summary) => {
                eprintln!(
                    "REJECTED oracle mismatch: total={} positive={} negative={} mismatches={}",
                    summary.total, summary.positive, summary.negative, summary.mismatches
                );
                1
            }
            Err(err) => {
                eprintln!("REJECTED {err}");
                1
            }
        },
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    ExitCode::from(run(&args))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blank_paths_are_rejected() {
        for blank in ["", "   ", "\t", " \n "] {
            let err = reject_symlink_ancestors(Path::new(blank), "--lean-out").unwrap_err();
            assert!(err.contains("empty path"), "{blank:?}: {err}");
        }
        assert!(reject_symlink_ancestors(Path::new(" padded.lean"), "--lean-out").is_ok());
    }
    use std::time::{SystemTime, UNIX_EPOCH};

    fn examples_dir() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../examples")
    }

    fn load_example(stem: &str) -> Task {
        let raw = read_utf8(&examples_dir().join(format!("{stem}.h1"))).unwrap();
        parse_problem(&raw).unwrap()
    }

    fn unique_temp_dir(label: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = env::temp_dir().join(format!(
            "classicmate_h1_test_{label}_{}_{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn test_samples_byte_for_byte_parity() {
        for stem in ["permit", "missing", "join", "loop"] {
            let task = load_example(stem);
            let json_path = examples_dir().join(format!("{stem}.json"));
            let lean_path = examples_dir().join(format!("{stem}.lean"));

            let expected_json = read_utf8(&json_path).unwrap();
            let expected_lean = read_utf8(&lean_path).unwrap();

            let produced = produce(&task).unwrap();
            assert_eq!(
                format!("{}\n", produced.to_compact_json()),
                expected_json,
                "JSON mismatch for {stem}"
            );

            let cert_val = decode(&expected_json).unwrap();
            let evidence = inspect(&task, &cert_val).unwrap();
            let is_derive = matches!(evidence, Evidence::Derive(_));
            assert_eq!(is_derive, matches!(stem, "permit" | "join"));

            let emitted_lean = emit_lean(&task, &cert_val).unwrap();
            assert_eq!(emitted_lean, expected_lean, "Lean mismatch for {stem}");
        }
    }

    #[test]
    fn test_digest_scope() {
        let sample = parse_problem("fact a A\nfact b B\nquery B").unwrap();
        let changed = parse_problem("fact b B\nfact a A\nquery B").unwrap();
        let formatted = parse_problem("fact  a A # note\n fact b  B\n\nquery B\n").unwrap();
        assert_eq!(sample.fingerprint(), formatted.fingerprint());
        assert_ne!(sample.fingerprint(), changed.fingerprint());

        let missing = load_example("missing");
        let permit_cert = produce(&load_example("permit")).unwrap().to_json_value();
        assert!(inspect(&missing, &permit_cert).is_err());
    }

    #[test]
    fn test_strict_json() {
        let deep = format!("{}{}", "[".repeat(3000), "]".repeat(3000));
        let cases = [
            r#"{"h1":"a","h1":"a"}"#,
            r#"{"x":1,"x":2}"#,
            r#"{"a":1,"\u0061":2}"#,
            "NaN",
            "Infinity",
            "-Infinity",
            "0.0",
            "-0",
            "-1",
            "+1",
            "01",
            "1e0",
            "1234",
            "[] []",
            "[[[[]]]]",
            r#"{"h1":"a","derive":[[[]]]}"#,
            "[1,]",
            r#"{"a":1,}"#,
            "\"\n\"",
            r#""\uD800""#,
            &deep,
        ];
        for raw in cases {
            assert!(decode(raw).is_err(), "expected decode error for: {raw}");
        }
        // Depth 3 is valid in decode (e.g. root object -> derive array -> step array).
        assert!(decode(r#"{"h1":"a","derive":[["s",0]]}"#).is_ok());
        // Brackets inside strings do not count toward container nesting depth.
        assert!(decode(r#"{"a":"[[[[{\"x\":1}]]]]"}"#).is_ok());
        // Boundary integers 0 and 999 are valid in decode; 1000 is rejected.
        assert_eq!(decode("0").unwrap(), JsonValue::Int(0));
        assert_eq!(decode("999").unwrap(), JsonValue::Int(999));
        assert!(decode("1000").is_err());
    }

    #[test]
    fn test_keys_and_types() {
        let task = load_example("permit");
        let cert = produce(&task).unwrap();
        let JsonValue::Object(base) = cert.to_json_value() else {
            unreachable!();
        };

        let mut missing_h1 = BTreeMap::new();
        missing_h1.insert("derive".to_string(), base["derive"].clone());

        let mut both_keys = base.clone();
        both_keys.insert("true".to_string(), JsonValue::Array(vec![]));

        let mut extra_key = base.clone();
        extra_key.insert("extra".to_string(), JsonValue::Int(0));

        let mut null_derive = base.clone();
        null_derive.insert("derive".to_string(), JsonValue::Null);

        let mut obj_step = base.clone();
        obj_step.insert(
            "derive".to_string(),
            JsonValue::Array(vec![JsonValue::Object(BTreeMap::new())]),
        );

        let bad_cases = vec![
            JsonValue::Null,
            JsonValue::Object(BTreeMap::new()),
            JsonValue::Array(vec![]),
            JsonValue::Object(missing_h1),
            JsonValue::Object(both_keys),
            JsonValue::Object(extra_key),
            JsonValue::Object(null_derive),
            JsonValue::Object(obj_step),
        ];

        for bad in bad_cases {
            assert!(inspect(&task, &bad).is_err(), "expected error for: {bad:?}");
        }
    }

    #[test]
    fn test_invalid_steps() {
        let task = load_example("permit");
        let fp = task.fingerprint();
        let step0 = JsonValue::Array(vec![JsonValue::Str("suite".to_string())]);
        let step1 = JsonValue::Array(vec![JsonValue::Str("signoff".to_string())]);

        let wrap = |proof: Vec<JsonValue>| -> JsonValue {
            let mut obj = BTreeMap::new();
            obj.insert("h1".to_string(), JsonValue::Str(fp.clone()));
            obj.insert("derive".to_string(), JsonValue::Array(proof));
            JsonValue::Object(obj)
        };

        let bad_refs = vec![
            JsonValue::Int(0),
            JsonValue::Bool(true),
            JsonValue::Bool(false),
            JsonValue::Int(2),
            JsonValue::Int(9),
            JsonValue::Str("1".to_string()),
            JsonValue::Null,
            JsonValue::Array(vec![]),
        ];

        let mut bad_last_steps: Vec<JsonValue> = bad_refs
            .into_iter()
            .map(|r| {
                JsonValue::Array(vec![
                    JsonValue::Str("allow".to_string()),
                    JsonValue::Int(0),
                    r,
                ])
            })
            .collect();

        bad_last_steps.extend([
            JsonValue::Array(vec![JsonValue::Str("allow".to_string())]),
            JsonValue::Array(vec![JsonValue::Str("allow".to_string()), JsonValue::Int(0)]),
            JsonValue::Array(vec![
                JsonValue::Str("allow".to_string()),
                JsonValue::Int(1),
                JsonValue::Int(0),
            ]),
            JsonValue::Array(vec![
                JsonValue::Str("allow".to_string()),
                JsonValue::Int(0),
                JsonValue::Int(1),
                JsonValue::Int(1),
            ]),
            JsonValue::Array(vec![
                JsonValue::Str("absent".to_string()),
                JsonValue::Int(0),
                JsonValue::Int(1),
            ]),
        ]);

        let mut bad_proofs: Vec<Vec<JsonValue>> = vec![
            vec![],
            vec![step0.clone(), step1.clone()],
            vec![step0.clone(), step0.clone()],
            vec![JsonValue::Array(vec![
                JsonValue::Str("allow".to_string()),
                JsonValue::Int(0),
                JsonValue::Int(1),
            ])],
        ];
        for s in bad_last_steps {
            bad_proofs.push(vec![step0.clone(), step1.clone(), s]);
        }

        for proof in bad_proofs {
            assert!(
                inspect(&task, &wrap(proof.clone())).is_err(),
                "expected invalid proof: {proof:?}"
            );
        }

        // Also ensure negative and float references are rejected at decode time.
        for bad_raw_ref in ["-1", "1.0"] {
            let raw = format!(
                r#"{{"h1":"{fp}","derive":[["suite"],["signoff"],["allow",0,{bad_raw_ref}]]}}"#
            );
            assert!(decode(&raw).is_err());
        }
    }

    #[test]
    fn test_extraneous_step() {
        let task = parse_problem("fact a A\nfact b B\nquery B").unwrap();
        let raw = format!(
            r#"{{"h1":"{}","derive":[["a"],["b"]]}}"#,
            task.fingerprint()
        );
        let val = decode(&raw).unwrap();
        let err = inspect(&task, &val).unwrap_err();
        assert!(err.contains("unused"), "unexpected error: {err}");
    }

    #[test]
    fn test_shared_premise() {
        let task =
            parse_problem("fact a A\ninfer b A -> B\ninfer c A -> C\ninfer d B C -> D\nquery D")
                .unwrap();
        let cert = produce(&task).unwrap();
        assert_eq!(
            cert.payload,
            CertPayload::Derive(vec![
                Step {
                    label: "a".to_string(),
                    refs: vec![],
                },
                Step {
                    label: "b".to_string(),
                    refs: vec![0],
                },
                Step {
                    label: "c".to_string(),
                    refs: vec![0],
                },
                Step {
                    label: "d".to_string(),
                    refs: vec![1, 2],
                },
            ])
        );

        let alt_raw = format!(
            r#"{{"h1":"{}","derive":[["a"],["c",0],["b",0],["d",2,1]]}}"#,
            task.fingerprint()
        );
        let alt_val = decode(&alt_raw).unwrap();
        let Evidence::Derive(resolved) = inspect(&task, &alt_val).unwrap() else {
            panic!("expected derivation");
        };
        assert_eq!(resolved.len(), 4);
    }

    #[test]
    fn test_false_assignments() {
        let task = load_example("loop");
        let fp = task.fingerprint();
        let wrap = |v: JsonValue| -> JsonValue {
            let mut obj = BTreeMap::new();
            obj.insert("h1".to_string(), JsonValue::Str(fp.clone()));
            obj.insert("true".to_string(), v);
            JsonValue::Object(obj)
        };

        let bad_cases = vec![
            JsonValue::Array(vec![]),
            JsonValue::Array(vec![
                JsonValue::Str("A".to_string()),
                JsonValue::Str("A".to_string()),
            ]),
            JsonValue::Array(vec![
                JsonValue::Str("A".to_string()),
                JsonValue::Str("Goal".to_string()),
            ]),
            JsonValue::Array(vec![
                JsonValue::Str("A".to_string()),
                JsonValue::Str("B".to_string()),
            ]),
            JsonValue::Array(vec![
                JsonValue::Str("A".to_string()),
                JsonValue::Str("D".to_string()),
            ]),
            JsonValue::Str("A".to_string()),
            JsonValue::Array(vec![JsonValue::Bool(true)]),
            JsonValue::Array(vec![JsonValue::Array(vec![JsonValue::Str(
                "A".to_string(),
            )])]),
        ];

        for bad in bad_cases {
            assert!(
                inspect(&task, &wrap(bad.clone())).is_err(),
                "expected invalid assignment: {bad:?}"
            );
        }
    }

    #[test]
    fn test_nonminimal_countermodel() {
        let task = parse_problem("infer f A -> B\nquery C").unwrap();
        let cert = produce(&task).unwrap();
        assert_eq!(cert.payload, CertPayload::True(vec![]));

        let raw = format!(r#"{{"h1":"{}","true":["B"]}}"#, task.fingerprint());
        let val = decode(&raw).unwrap();
        let Evidence::Countermodel(yes) = inspect(&task, &val).unwrap() else {
            panic!("expected countermodel");
        };
        assert_eq!(yes, BTreeSet::from(["B".to_string()]));
    }

    #[test]
    fn test_no_clauses_and_repeated_premises() {
        let empty = parse_problem("query Absent").unwrap();
        assert_eq!(produce(&empty).unwrap().payload, CertPayload::True(vec![]));

        let task = parse_problem("infer both X X -> Y\nfact x X\nquery Y").unwrap();
        assert_eq!(
            produce(&task).unwrap().payload,
            CertPayload::Derive(vec![
                Step {
                    label: "x".to_string(),
                    refs: vec![],
                },
                Step {
                    label: "both".to_string(),
                    refs: vec![0, 0],
                },
            ])
        );
    }

    #[test]
    fn test_invalid_problem() {
        let long_name = format!("query {}", "a".repeat(49));
        let too_many_clauses: String = (0..129).fold(String::new(), |mut acc, i| {
            let _ = writeln!(acc, "fact x{i} A");
            acc
        }) + "query A";
        let too_many_atoms: String = (0..96).fold(String::new(), |mut acc, i| {
            let _ = writeln!(acc, "fact x{i} X{i}");
            acc
        }) + "query Z";

        let cases = [
            "",
            "query P\nquery Q",
            "query P\nfact x X",
            "fact x X\ninfer x X -> Y\nquery X",
            "infer a -> X\nquery P",
            "infer a P Q R -> X\nquery X",
            "fact 2x X\nquery X",
            &long_name,
            "query Ω",
            "query p-q",
            &too_many_clauses,
            &too_many_atoms,
        ];
        for raw in cases {
            assert!(
                parse_problem(raw).is_err(),
                "expected invalid problem for: {}",
                &raw[..raw.len().min(32)]
            );
        }

        // Exact boundary checks: 48-char identifier and 128 clauses are valid.
        let max_name = format!("query {}", "a".repeat(48));
        assert!(parse_problem(&max_name).is_ok());
        let max_clauses: String = (0..128).fold(String::new(), |mut acc, i| {
            let _ = writeln!(acc, "fact x{i} A");
            acc
        }) + "query A";
        assert!(parse_problem(&max_clauses).is_ok());
    }

    #[test]
    fn test_full_96_atom_chain() {
        let mut src = String::new();
        for i in (0..95).rev() {
            let _ = writeln!(src, "infer r{i} X{i} -> X{}", i + 1);
        }
        src.push_str("fact s X0\nquery X95");
        let task = parse_problem(&src).unwrap();
        assert_eq!(task.symbols().len(), 96);
        let cert = produce(&task).unwrap();
        let CertPayload::Derive(steps) = &cert.payload else {
            panic!("expected derivation");
        };
        assert_eq!(steps.len(), 96);
        let decoded = decode(&cert.to_compact_json()).unwrap();
        let Evidence::Derive(resolved) = inspect(&task, &decoded).unwrap() else {
            panic!("expected derivation");
        };
        assert_eq!(resolved.len(), 96);
    }

    #[test]
    fn test_read_utf8_limits_and_symlinks() {
        let dir = unique_temp_dir("io");
        let file_path = dir.join("test.bin");

        fs::write(&file_path, [0xffu8]).unwrap();
        assert!(read_utf8(&file_path).is_err());

        fs::write(&file_path, vec![b'#'; LIMIT + 1]).unwrap();
        assert!(read_utf8(&file_path).is_err());

        fs::write(&file_path, vec![b'#'; LIMIT]).unwrap();
        assert_eq!(read_utf8(&file_path).unwrap().len(), LIMIT);

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let link_path = dir.join("link.h1");
            symlink(&file_path, &link_path).unwrap();
            assert!(read_utf8(&link_path).is_err());

            let dangling_link = dir.join("dangling.lean");
            symlink(dir.join("does_not_exist"), &dangling_link).unwrap();
            assert!(write_new_utf8(&dangling_link, "test").is_err());

            let real_sub = dir.join("real_sub");
            fs::create_dir_all(&real_sub).unwrap();
            let link_dir = dir.join("link_sub");
            symlink(&real_sub, &link_dir).unwrap();
            assert!(write_new_utf8(&link_dir.join("out.lean"), "test").is_err());
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_cli_end_to_end() {
        let dir = unique_temp_dir("cli");
        let out = dir.join("Example.lean");
        let missing_h1 = examples_dir().join("missing.h1");
        let missing_json = examples_dir().join("missing.json");
        let permit_json = examples_dir().join("permit.json");

        // Usage errors return exit code 2.
        assert_eq!(run(&[]), 2);
        assert_eq!(run(&["unknown".to_string()]), 2);
        assert_eq!(run(&["solve".to_string()]), 2);
        assert_eq!(run(&["oracle".to_string(), "extra".to_string()]), 2);

        // Mismatched certificate must exit 1 and must NOT create --lean-out file.
        assert_eq!(
            run(&[
                "check".to_string(),
                missing_h1.display().to_string(),
                permit_json.display().to_string(),
                "--lean-out".to_string(),
                out.display().to_string(),
            ]),
            1
        );
        assert!(!out.exists());

        // Valid check creates --lean-out file matching examples/missing.lean byte-for-byte.
        assert_eq!(
            run(&[
                "check".to_string(),
                missing_h1.display().to_string(),
                missing_json.display().to_string(),
                "--lean-out".to_string(),
                out.display().to_string(),
            ]),
            0
        );
        assert_eq!(
            fs::read(&out).unwrap(),
            fs::read(examples_dir().join("missing.lean")).unwrap()
        );

        // Re-running with existing --lean-out file must refuse overwrite and exit 1.
        assert_eq!(
            run(&[
                "check".to_string(),
                missing_h1.display().to_string(),
                missing_json.display().to_string(),
                "--lean-out".to_string(),
                out.display().to_string(),
            ]),
            1
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_truth_tables_oracle_6144() {
        let summary = run_oracle().unwrap();
        assert_eq!(summary.mismatches, 0);
        assert_eq!(summary.total, 6144);
        assert_eq!(summary.positive, 4736);
        assert_eq!(summary.negative, 1408);
    }

    #[test]
    fn test_cli_rejects_flag_as_option_value() {
        let permit_h1 = examples_dir().join("permit.h1");
        let permit_json = examples_dir().join("permit.json");
        let flag = "--lean-out";
        assert_eq!(
            run(&[
                "check".to_string(),
                permit_h1.display().to_string(),
                permit_json.display().to_string(),
                flag.to_string(),
                "--unknown-flag".to_string(),
            ]),
            2,
            "expected exit 2 for {flag} --unknown-flag"
        );
        assert_eq!(
            run(&[
                "check".to_string(),
                permit_h1.display().to_string(),
                permit_json.display().to_string(),
                format!("{flag}="),
            ]),
            1,
            "expected exit 1 for {flag}= (empty output path parity with h1.py)"
        );
    }

    #[test]
    fn test_subcommand_help_and_sym_dotdot_refusal() {
        let permit_h1 = examples_dir().join("permit.h1");
        let permit_json = examples_dir().join("permit.json");
        for sub in ["solve", "check", "oracle"] {
            assert_eq!(run(&[sub.to_string(), "--help".to_string()]), 0);
            assert_eq!(run(&[sub.to_string(), "-h".to_string()]), 0);
        }
        // Parity with h1.py argparse: `solve <file> --help` exits 0; `--lean-out --help` exits 2.
        assert_eq!(
            run(&[
                "solve".to_string(),
                permit_h1.display().to_string(),
                "--help".to_string(),
            ]),
            0
        );
        let flag = "--lean-out";
        for help_tok in ["--help", "-h"] {
            assert_eq!(
                run(&[
                    "check".to_string(),
                    permit_h1.display().to_string(),
                    permit_json.display().to_string(),
                    flag.to_string(),
                    help_tok.to_string(),
                ]),
                2,
                "expected exit 2 for {flag} {help_tok}"
            );
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let dir = unique_temp_dir("sym_dotdot");
            let real = dir.join("real");
            fs::create_dir_all(&real).unwrap();
            let t_f = real.join("t.h1");
            fs::write(&t_f, "fact a A\nquery A\n").unwrap();
            let sym = dir.join("sym");
            symlink(&real, &sym).unwrap();
            let sneaky_read = sym.join("..").join("real").join("t.h1");
            let sneaky_write = sym.join("..").join("real").join("out.lean");
            assert!(read_utf8(&sneaky_read).is_err());
            assert!(write_new_utf8(&sneaky_write, "x").is_err());
            assert!(!real.join("out.lean").exists());
            let fifo = dir.join("pipe.h1");
            if std::process::Command::new("mkfifo")
                .arg(&fifo)
                .status()
                .is_ok_and(|s| s.success())
            {
                assert!(read_utf8(&fifo).is_err());
            }
            let _ = fs::remove_dir_all(&dir);
        }
    }

    #[test]
    fn test_ascii_linebreaks_only_and_unicode_sep_rejection() {
        for sep in ["\n", "\r\n", "\r", "\x0c", "\x0b"] {
            let src = format!("fact a A{sep}query A{sep}");
            let task = parse_problem(&src).expect("ASCII line break should be accepted");
            assert_eq!(task.goal, "A");
            assert_eq!(task.clauses.len(), 1);
        }
        for bad_sep in ["\x1c", "\x1d", "\x1e", "\u{0085}", "\u{2028}", "\u{2029}"] {
            let src = format!("fact a A{bad_sep}query A\n");
            assert!(
                parse_problem(&src).is_err(),
                "non-ASCII/control line separator {bad_sep:?} must be rejected"
            );
            let commented = format!("fact a A # comment{bad_sep}still comment\nquery A\n");
            let task = parse_problem(&commented)
                .expect("non-ASCII/control separator inside # comment should be ignored");
            assert_eq!(task.goal, "A");
        }
        let oversized = format!("# {}\nquery A\n", "x".repeat(LIMIT));
        assert!(parse_problem(&oversized).is_err());
    }
}
