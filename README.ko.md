# ClassicMate H1 (`classicmate-h1`) · Lean 4 재검증 지원 독립 증명서 검사기

> **제작 및 라이선스 제공: [ClassicMate](https://classicmate.app)** · 공식 웹사이트: **https://classicmate.app** · 저장소: **https://github.com/dmae97/classicmate-h1**
>
> **독립 연구 공개판** · `classicmate-h1`은 **ClassicMate H1**의 공개 저장소입니다. H1은 제한된 명제 혼 절(definite Horn clause) 규칙을 표현하고 독립적으로 증명서와 반례를 검증하는 언어이며, 선택적으로 Lean 4 커널에서 재검증할 수 있습니다. 본 프로젝트는 Lean FRO와 소속·제휴 관계가 없으며 공식 Lean 후속 버전을 배포하지 않습니다.

[ClassicMate 공식 사이트 (classicmate.app)](https://classicmate.app) · [English](README.md) · [문법과 검증 명세](SPEC.md) · [형식 증명](Horn.lean) · [라이선스](LICENSE) · [상업용 라이선스 안내](COMMERCIAL.md) · [공개 배포 키트](docs/LAUNCH_KIT.md)

## 리뷰 기록이 빠지면 어떤 판정이 나올까요?

다음 규칙은 테스트 통과와 리뷰가 모두 주어지면 배포 가능하다는 결론을 도출합니다.

```text
fact suite TestsPassed
fact signoff Reviewed
infer allow TestsPassed Reviewed -> MayRelease
query MayRelease
```

Python 3.11 이상에서 외부 패키지 없이 바로 실행할 수 있습니다.

```sh
python3 h1.py check examples/permit.h1 examples/permit.json
python3 h1.py check examples/missing.h1 examples/missing.json
python3 h1.py check examples/missing.h1 examples/permit.json
```

| 실행 순서 | 판정 | 의미 |
| --- | --- | --- |
| 첫 번째 | `ENTAILS` | 두 사실과 규칙을 이용해 결론을 증명했습니다. |
| 두 번째 | `DOES_NOT_ENTAIL` | `TestsPassed`만 참이고 `Reviewed`·`MayRelease`가 거짓이어도 모든 규칙을 만족합니다. |
| 세 번째 | `REJECTED` | 리뷰가 있던 시점의 증명서를 바뀐 입력에 재사용해 거부했습니다(종료 코드 `1`). |

두 번째 판정은 배포 금지를 증명하는 것이 아니라 주어진 입력만으로는 배포 가능함을 도출할 수 없다는 뜻입니다. H1은 입력 규칙의 논리적 귀결과 반례를 검사하며 실제 테스트 실행이나 리뷰 서명의 진위를 보증하지 않습니다.

## 독립 Rust 네이티브 검사기 (외부 크레이트 0개)

ClassicMate H1은 Python 참조 구현([h1.py](h1.py))과 별도로 외부 의존성 없는 순수 Rust `std` 검사기([rust/](rust/Cargo.toml))를 함께 제공합니다. 두 구현은 [SPEC.md](SPEC.md) 명세와 모든 예제, 6,144건 진리표 오라클에서 바이트 단위로 동일하게 동작합니다.

```sh
cd rust
cargo build --release
./target/release/h1-rs check ../examples/permit.h1 ../examples/permit.json
./target/release/h1-rs check ../examples/missing.h1 ../examples/missing.json
./target/release/h1-rs oracle
```

## 증거 생성과 Lean 4 커널 재검증

```sh
python3 h1.py solve examples/join.h1 > sample.json
python3 h1.py check examples/join.h1 sample.json --lean-out Sample.lean
```

`h1.py check`는 제출된 증거만 검사하며 내장 생성기나 외부 증명 보조기를 암묵적으로 호출하지 않습니다. [SPEC.md](SPEC.md) 형식에 맞는 외부 생성기나 AI 모델 출력도 그대로 검증할 수 있습니다. Lean 4 재검증은 [lean-toolchain](lean-toolchain)에 지정된 툴체인으로 실행합니다.

```sh
mkdir -p build
lean -DwarningAsError=true -o build/Horn.olean Horn.lean
LEAN_PATH="$PWD/build" lean -DwarningAsError=true Sample.lean
python3 -B verify_lean.py
```

## 전체 검증 재현

```sh
python3 -B -m unittest -v
python3 -B verify_lean.py
(cd rust && RUSTFLAGS="-D warnings" cargo test)
python3 -B scripts/verify_release.py --full
python3 -B math_proofs/verify_math_h1.py
python3 -B frontier_audit/h1_erh/verify_frontier_h1.py
python3 -B frontier_audit/zero_axiom_lean/verify_zero_axiom.py
python3 -B -O frontier_audit/dec11_manifest/audit_dec11_manifest.py
```

- **Python 검증**: 엄격한 JSON 파싱, 심볼릭 링크 거부, 재검증 문장 무결성, CLI 동작 및 6,144건 진리표 전수 대조(`ENTAILS 4,736`, `DOES_NOT_ENTAIL 1,408`, 오차 `0`).
- **Rust 교차 검증**: 모든 예제 `.h1`/`.json`/`.lean` 바이트 일치 및 6,144건 진리표 독립 대조.
- **Lean 4 재검증**: [Horn.lean](Horn.lean) 정리 4개(`walk_sound`, `proof_sound`, `counterexample_sound`, `exclusive`)와 예제 4종 검증, `#print axioms` 허용 공리(`propext`, `Quot.sound`, `Classical.choice`) 검사, 적대적 변조 4건(빈 증명, 거짓 반례, 간접 커스텀 공리 백도어, `sorryAx`) 거부 확인.
- **고전 수학 및 2026년 12월 프론티어 공개 감사 키트 (`math_proofs/`, `frontier_audit/`)**:
  - 유한 고전 수학 정리 5건 ([math_proofs/](math_proofs/verify_math_h1.py)).
  - ERH 블루프린트 및 12월 11일 12대 난제 H1 증명서·최소 필요성 반례 23건 ([frontier_audit/h1_erh/](frontier_audit/h1_erh/verify_frontier_h1.py)).
  - `Mathlib` 0줄·공리 0개 bare-`prelude` Lean 4.34.1 핵심 정리 24건 (ERH·ABC·Schanuel·Vojta·Zilber-Pink·Leopoldt/Gross-Kuz'min·코퍼스 건전성, [frontier_audit/zero_axiom_lean/](frontier_audit/zero_axiom_lean/verify_zero_axiom.py)).
  - 순수 Python 표준 라이브러리 기반 12월 11일 12대 난제 Comparator 매니페스트 감사 스크립트 (4/12 명세 누락, 0/27 외부 체커 미적용, `ATG` 11/11 하위 영향 재현, [frontier_audit/dec11_manifest/](frontier_audit/dec11_manifest/audit_dec11_manifest.py)).

## 신뢰 경계

[Horn.lean](Horn.lean)은 추상 규칙 목록에서 증명 검사의 건전성, 반모형 검사의 건전성, 두 성공 판정의 상호 배타성을 형식 증명합니다. 원문 파싱, JSON 디코딩, SHA-256 해시, 파일 바인딩, 생성기의 완전성, 입력 사실의 현실 진위는 형식 정리 범위 밖입니다. 본 공개판은 명제 혼 절 전용 증명서 검사기이며 범용 수학 정리 증명 전체를 대체하지 않습니다.

## 이용 조건 및 ClassicMate 상업용 라이선스

**Source Available · [ClassicMate Noncommercial License 1.0](LICENSE)**

- 개인 학습, 비상업 교육, 독립적인 비상업 대학·연구 용도는 [LICENSE](LICENSE) 조건에 따라 무료입니다.
- 영리기업 내부 개발·평가·CI 검증, 상업용 AI 모델 학습·평가, SaaS/API 서비스 탑재, 고객사 납품·재판매, OEM·온프레미스 공급 등 모든 상업적 이용에는 사전에 **ClassicMate**와 별도 유상 서면 계약을 체결해야 합니다.
- 공식 홈페이지 및 상업용 라이선스 문의: **[https://classicmate.app](https://classicmate.app)** ([상세 안내](COMMERCIAL.md))
