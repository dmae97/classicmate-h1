# H1.2 file and certificate specification

## 1. Scope and meaning

A problem is a finite ordered list of definite propositional Horn clauses and one atom to query. A valuation selects a set of true atoms. A clause holds if its conclusion is true whenever all its premises are true. An empty premise list makes its conclusion mandatory. A query is entailed when it is true in every valuation satisfying every clause.

A countermodel proves non-entailment by exhibiting one satisfying valuation that omits the query. Non-entailment is not logical negation of the atom. In fact the valuation that makes every atom true satisfies every problem in this fragment. H1.2 has no negative literals, variables, functions, arithmetic or external predicates.

## 2. Problem files

Each CLI input file must be a regular UTF-8 file (not a symlink, directory, or FIFO, and with no symlink ancestor components along its path) of at most 65,536 bytes. The parser splits lines on ASCII line breaks (`\r\n`, `\n`, `\r`, `\f`, `\v`), removes the suffix starting at the first `#` on each line, and splits the remainder on ASCII whitespace (`[ \t\r\n\f]+`); non-ASCII whitespace (such as U+00A0) and non-ASCII/C0 record line separators (`\x1c`, `\x1d`, `\x1e`, U+0085, U+2028, U+2029) outside `#` comments are rejected consistently across Python and Rust. Empty lines are ignored. Each statement occupies its own line. Tokens are case-sensitive. There is no escape syntax. Separate the arrow from both neighbors with ASCII whitespace.

| Statement | Tokens |
| --- | --- |
| Fact | `fact LABEL ATOM` |
| One premise | `infer LABEL ATOM -> ATOM` |
| Two premises | `infer LABEL ATOM ATOM -> ATOM` |
| Final line | `query ATOM` |

Names use the ASCII pattern `[A-Za-z][A-Za-z0-9_]{0,47}`. Clause labels are unique and have a separate namespace from atoms. At most 128 clauses and 96 distinct atoms, counting the query, are allowed. Zero clauses are valid. Exactly one final query is required. Repeated premises are legal. Recursive clauses provide no initial facts of their own.

## 3. Binding the problem

Build an ASCII document consisting of the tag H1.2, one line per clause in original order, and one query line, each terminated with a single LF. On a clause line join the label, its premises in order, the arrow and its conclusion with single spaces. The query line starts with a question mark and one space. For [permit.h1](examples/permit.h1) the bytes render as follows.

```text
H1.2
suite -> TestsPassed
signoff -> Reviewed
allow TestsPassed Reviewed -> MayRelease
? MayRelease
```

The lowercase SHA-256 hex digest of this document, including its final LF, is

```text
b9dfb6ee71b44327ad0839675b3d2961b055a306897882f3678bf1f1a6b47b67
```

Formatting and comments disappear. Labels, atom spelling, order, premises and query all affect the digest. The hash is a consistency check. It carries no signature and provides no evidence about who supplied a fact. Callers must provide their own trusted problem.

## 4. JSON evidence

Each object has exactly two keys, `h1` containing the digest and exactly one of `derive` or `true`. Duplicate keys, extra fields, trailing documents, nesting beyond three containers, unbalanced brackets, unpaired UTF-16 surrogates, non-finite numbers, floats, signed numbers and integers longer than three decimal digits are rejected. Indices must be JSON integers. Booleans cannot act as integers.

### Derivation

[permit.json](examples/permit.json) contains the following complete certificate.

```json
{"h1":"b9dfb6ee71b44327ad0839675b3d2961b055a306897882f3678bf1f1a6b47b67","derive":[["suite"],["signoff"],["allow",0,1]]}
```

A nonempty step list contains at most one step per distinct atom. Each step begins with a clause label, followed by one zero-based reference per premise, in order. Each reference must point strictly backward to a step concluding the corresponding atom. A premise used twice can refer to the same step twice. Reject repeated conclusions. The final step must conclude the query and reach every other step through its references. Multiple valid proofs may exist. A shorter proof is not required.

### Countermodel

[missing.json](examples/missing.json) is a certificate for [the problem without review evidence](examples/missing.h1).

```json
{"h1":"735b390d67329739dfbb48eb96617310f01f38b39b4cb4099ee8367187ba5a90","true":["TestsPassed"]}
```

The array enumerates the true atoms. Other atoms are false. The array must contain distinct known atoms and exclude the query. Its order is immaterial. The checker evaluates every clause, including facts. The valuation need not be minimal.

## 5. Reference producer

The producer starts with an empty set. For each round it selects the first input clause for each new conclusion whose premises were available before that round. Each changing round adds at least one atom. At a fixed point the set satisfies all clauses. If the query is absent, this set witnesses non-entailment. Otherwise the stored justifications point to earlier rounds, so a postorder traversal produces an acyclic proof with shared premises recorded once. This is an informal argument about the algorithm.

## 6. Replay and limits

The exporter numbers all atoms from zero in lexicographic ASCII order. It writes the complete rule list and resolves labels to their actual clauses. The formal model uses natural-number atoms. Its derivation checker checks rule membership and the availability of prior conclusions, while the front end enforces the stricter reference and reachability rules. Countermodels become Boolean functions. The digest and atom legend are comments in the generated file.

| Statement in Horn.lean | Guarantee under its hypotheses |
| --- | --- |
| walk_sound | Recorded atoms may be used if they already hold in the interpretation. |
| proof_sound | An accepted derivation implies entailment. |
| counterexample_sound | An accepted countermodel rules out entailment. |
| exclusive | The abstract checker cannot accept both for one problem. |
| walk_monotonic_seen | Widening the seen atom set preserves walk acceptance. |

The mathematical theorems address abstract encoded data. Input parsing, name resolution, file provenance, digest computation, and the correspondence between the original problem and the generated theorem are trusted separately. The four generated example theorems and five named general theorems depend only on Lean 4 standard axioms (`propext`, `Quot.sound`, and `Classical.choice` as reported by Lean 4.36.0) with zero `sorryAx` and zero custom axioms. An independent pure-Rust `std` checker in `rust/` implements this exact specification for dual-checker parity. Large problems within the parser limits can still exceed replay resource limits. An interrupted or failed replay establishes no result.

### Reproducible test scope

The independent truth-table test uses A, B and C. Its eleven available clauses are three facts, six directed implications between distinct atoms, and two additional implications with premise pairs AB and BC and respective conclusions C and A. It enumerates all 2,048 subsets, checking all three queries under the eight valuations. The 6,144 comparisons divide into 4,736 entailed queries and 1,408 non-entailed queries. `h1-rs oracle` verifies all 6,144 cases against truth tables. The four exported examples undergo separate Lean checks, and Python and Rust must emit byte-identical certificates and Lean modules for each.

### Command status

`solve` emits JSON. `check` emits `ENTAILS` or `DOES_NOT_ENTAIL` plus the digest on successful validation, and optionally writes `--lean-out NEW_FILE` as a brand-new file (removing it again if the write fails, so no partial artifact remains). Both commands use exit status 0 for success. Invalid inputs, empty output paths, symlink/FIFO paths, and file errors use status 1. Argument errors (including flag-like option values) use status 2. A rejected certificate makes no assertion about whether another certificate is valid.
