# ClassicMate H1 (LEAN-5) Public Launch Kit

Website: **https://classicmate.app**
Repository label: `LEAN-5`
Product name: `ClassicMate H1`
License: `ClassicMate Noncommercial License 1.0` (Source Available, free for noncommercial research & learning; commercial license via https://classicmate.app)

> Note before publishing: confirm corporate copyright ownership and commercial license terms with legal counsel before pushing to a public GitHub repository or posting externally. Every draft below explicitly respects Lean FRO trademark guidelines by clarifying that `LEAN-5` is an independent project by ClassicMate and not an official Lean release.

---

## 1. GitHub Release Notes (`v0.1.0-rc1`)

### ClassicMate H1 (`LEAN-5`) v0.1.0-rc1

**ClassicMate** ([https://classicmate.app](https://classicmate.app)) is releasing **ClassicMate H1 (`LEAN-5`) RC1**, an independent proof certificate checker for definite propositional Horn rules with optional replay in **Lean 4**.

#### Highlights
- **Mutually exclusive verifiable answers**: every problem produces either a backward-referenced derivation DAG (`ENTAILS`) or an explicit satisfying countermodel (`DOES_NOT_ENTAIL`) bound to a canonical SHA-256 `H1.2` problem fingerprint.
- **Three-layer independent verification**:
  1. Pure Python standard library reference checker (`h1.py`, zero dependencies).
  2. Pure Rust `std` native checker (`rust/`, zero external crates) with byte-for-byte parity.
  3. Lean 4 kernel replay (`Horn.lean`) proving `walk_sound`, `proof_sound`, `counterexample_sound`, and `exclusive`, with strict `#print axioms` policy checks.
- **Exhaustive verification included**: 6,144 small rule subsets cross-checked against Boolean truth tables (`4,736 ENTAILS`, `1,408 DOES_NOT_ENTAIL`, `0` mismatches) plus 4 adversarial Lean replay rejections (empty derivation, invalid countermodel, indirect custom axiom backdoor, and `sorryAx`).

#### Scope & Notice
`LEAN-5` is the repository name for ClassicMate H1. It is an independent project by ClassicMate and is not affiliated with Lean FRO or an official successor to Lean 4.

#### License
Free for personal learning and noncommercial research under `ClassicMate Noncommercial License 1.0`. Commercial evaluation, internal business workflows, AI model training/evaluation, SaaS/API hosting, and OEM use require a commercial license from ClassicMate at **https://classicmate.app**.

---

## 2. 한국어 커뮤니티 공개문 (GeekNews / Disquiet / 개발자 커뮤니티)

**제목:** ClassicMate H1 (LEAN-5) RC1 공개 — Lean 4 재검증을 지원하는 독립 증명서·반례 검사기

안녕하세요. **ClassicMate** ([https://classicmate.app](https://classicmate.app))에서 독립 증명서 검사기 **ClassicMate H1 (저장소명: LEAN-5)** 공개 후보판 RC1을 공개합니다.

### 무엇을 해결하나요?
규칙 기반 정책 검증이나 AI가 생성한 추론 결과를 그대로 믿지 않고, 제3자가 독립적으로 **증명(ENTAILS)** 또는 **반례(DOES_NOT_ENTAIL)** 를 기계적으로 재검증할 수 있게 만든 경량 증명서 형식(`H1.2`)과 검사기입니다.

### 핵심 특징
- **3중 독립 검증**: 외부 의존성 없는 Python stdlib 검사기(`h1.py`), 외부 크레이트 0개 순수 Rust `std` 검사기(`h1-rs`), Lean 4 형식 메타이론(`Horn.lean`)이 바이트 단위로 동일 명세를 검증합니다.
- **변조 차단**: 입력 규칙 SHA-256 지문 불일치, 중복 JSON 키, 심볼릭 링크, 빈 증명, 거짓 반례, 간접 커스텀 공리 백도어, `sorryAx`를 모두 fail-closed로 거부합니다.
- **재현 가능한 검증**: 6,144건 전수 진리표 대조(`4,736` 귀결 / `1,408` 반례, 오차 0건)와 Lean 4 재검증 스크립트를 포함합니다.

### 정직한 범위 안내
`LEAN-5`는 저장소 이름이며 Lean FRO의 공식 차기 버전이 아닙니다. 현재 공개판은 명제 혼 절(definite Horn clause) 단편에 특화된 독립 증명서 검사기입니다.

### 라이선스
개인 학습과 비상업 연구·교육은 무료(`ClassicMate Noncommercial License 1.0`)입니다. 기업 내부 개발·검증, 상업용 AI 학습·평가, SaaS/API 탑재, 납품·OEM 등 상업적 이용은 **https://classicmate.app** 에서 별도 상업용 라이선스를 문의해 주세요.

---

## 3. Show HN (English)

**Title:** Show HN: ClassicMate H1 (LEAN-5) – Independent Horn proof certificate checker with Lean 4 replay

Hi HN,

We are releasing **ClassicMate H1** (repo `LEAN-5`, built by ClassicMate — https://classicmate.app), a small, zero-dependency proof and countermodel certificate checker for definite propositional Horn clauses with optional Lean 4 kernel replay.

Note up front: `LEAN-5` is our repository label, not an official Lean FRO release, and H1 is deliberately scoped to propositional Horn clauses rather than general-purpose mathematics.

What is inside:
- A strict on-disk format (`H1.2`) with canonical SHA-256 problem digests and two mutually exclusive JSON certificate types (`derive` DAG vs `true` countermodel).
- Two independent zero-dependency checkers matching byte-for-byte: pure Python stdlib (`h1.py`) and pure Rust `std` (`rust/`).
- `Horn.lean` formally proving soundness and mutual exclusion (`walk_sound`, `proof_sound`, `counterexample_sound`, `exclusive`), plus `verify_lean.py` checking `#print axioms` against Lean 4 standard axioms and rejecting empty proofs, bogus countermodels, indirect custom-axiom backdoors, and `sorryAx`.
- Exhaustive verification over 6,144 small rule subsets against Boolean truth tables (4,736 entailed, 1,408 countermodels, 0 mismatches).

Licensing is Source Available (`ClassicMate Noncommercial License 1.0`): free for personal study and noncommercial research; commercial use requires a license from ClassicMate (https://classicmate.app). Feedback on the trust boundary and certificate format is very welcome.

---

## 4. X (Twitter) & LinkedIn (KR / EN)

### X / LinkedIn (한국어)
ClassicMate H1 (`LEAN-5`) RC1을 공개합니다.
외부 의존성 0개의 Python + Rust `std` 이중 검사기와 Lean 4 커널 재검증(`Horn.lean`)으로 증명(`ENTAILS`)과 반례(`DOES_NOT_ENTAIL`)를 독립 검증하는 경량 증명서 검사기입니다.
- 6,144건 전수 진리표 대조 오차 0건
- Lean 4 형식 정리 4개 + 적대적 변조 4건 거부(`#print axioms` 감사 포함)
- 개인 학습·비상업 연구 무료 / 기업 상업용 라이선스: https://classicmate.app
(참고: Lean FRO 공식 버전이 아닌 ClassicMate의 독립 연구 공개판입니다.)

### X / LinkedIn (English)
Introducing ClassicMate H1 (`LEAN-5`) RC1 — an independent proof & countermodel certificate checker with Lean 4 kernel replay.
- Zero-dependency Python + pure Rust `std` dual checkers with byte-for-byte parity
- Formal Lean 4 soundness proofs (`Horn.lean`) + strict `#print axioms` backdoor rejection
- 6,144 exhaustive truth-table checks (0 mismatches)
Free for personal learning & noncommercial research; commercial licensing at https://classicmate.app
(Independent project by ClassicMate; not affiliated with Lean FRO.)
