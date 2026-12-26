# Escaping the Local-Derivative Wall

Companion preprints and pure-kernel Lean 4.36.0 formalizations by Jonas Hertner (ORCID `0009-0009-4575-8521`, Brave New Cryptography, December 2026).

Companion interactive parameter calculator: https://brave.new/proximity

## Papers Included

### Paper I: Escaping the Local-Derivative Wall (`hexagon:2612.07735v3`)

- **Title:** Escaping the Local-Derivative Wall: Machine-Checked $O(1/|K|)$ Curve-Explained Proximity Gaps for Folded Reed-Solomon Codes and Zero-Change Round-0/1 FRI
- **PDF (38 pages, blank metadata, linearized):** [Hertner_2026_Escaping_Local_Derivative_Wall.pdf](papers/paper1_escaping_local_derivative_wall/Hertner_2026_Escaping_Local_Derivative_Wall.pdf)
- **Self-contained pdfLaTeX source:** [main.tex](papers/paper1_escaping_local_derivative_wall/main.tex)
- **Revision notes (`v2` to `v3`):** [HEXAGON_RESPONSE_AND_CHANGELOG.md](papers/paper1_escaping_local_derivative_wall/HEXAGON_RESPONSE_AND_CHANGELOG.md)
- **Exact finite-field verification scripts:**
  - Theorem 4(1)(a)/(b)/(c) three-part base-field descent lower bounds, Remark 4 sharpness witnesses (`N = 6, k = 1, r = 2` giving `B <= 5`; `N = 6, k = 2, r = 3` giving `B <= 2`), and Part (3) full-rank counterexample: [verify_thm4_v3.py](papers/paper1_escaping_local_derivative_wall/verify_thm4_v3.py)
  - Exhaustive KoalaBear `H_16` multi-set Sylvester certificates (`L = 3, B = 18` at `alpha = 11/16`; `L = 6, B = 42` at `alpha = 10/16`): [certify_h16_exact.py](papers/paper1_escaping_local_derivative_wall/certify_h16_exact.py)
  - Exact `BF64` multiplier verifier (`gamma_* = x^19 + 1` for `s <= 256`): [verify_bf64_multipliers.py](papers/paper1_escaping_local_derivative_wall/verify_bf64_multipliers.py)
- **Lean 4.36.0 artifact (`FRSKernel/`, 11,972 LOC, zero dependencies):** machine-checks the positive theorems of both escapes (Theorems 1 to 3: zero-change malicious-prover Singleton-capacity Round-0 and Round-1 FRI with Free Sibling-`U_1`-Check and exact `|R(U_1, U_1)| = p^3`; Theorem 5 Parts 1 and 2: shift-chain versus FRI-coset separation; Theorems A and B: curve-explained correlated agreement for shift-chain folded RS achieving `O(1/|K|)` and `O(N/|K|)` under proportional proximity slack, and `O(N/(s|K|))` and `O(N^2/(s|K|))` at zero slack; and 28 zero-axiom concrete zkVM parameter certificates).

### Paper II: The Local-Derivative Wall for Plain Reed-Solomon Proximity (`hexagon:2612.07737v3`)

- **Title:** The Local-Derivative Wall for Plain Reed-Solomon Proximity: Characteristic-2 Collapse, Codimension-2 Jet Bounds, and a 27-Route Obstruction Atlas
- **PDF (48 pages, blank metadata, linearized):** [Hertner_2026_Local_Derivative_Wall_Plain_RS.pdf](papers/paper2_plain_rs_local_derivative_wall/Hertner_2026_Local_Derivative_Wall_Plain_RS.pdf)
- **Self-contained pdfLaTeX source:** [main.tex](papers/paper2_plain_rs_local_derivative_wall/main.tex)
- **Revision notes (`v2` to `v3`):** [HEXAGON_RESPONSE_AND_CHANGELOG.md](papers/paper2_plain_rs_local_derivative_wall/HEXAGON_RESPONSE_AND_CHANGELOG.md)
- **Exact verification scripts (Theorem 1(4) and Theorem 9):** [audit_thm1_4_and_thm9.py](papers/paper2_plain_rs_local_derivative_wall/audit_thm1_4_and_thm9.py), [deep_audit_thm9.py](papers/paper2_plain_rs_local_derivative_wall/deep_audit_thm9.py)
- **Lean 4.36.0 artifact (`PlainRSJetTheorems/`, 3,978 flagship / 17,221 total LOC across 16 modules):** formally verifies arbitrary-`X`-degree linear Hasse ODE bounds (`O3LinearFixed.lean`), the order-3 (`R_6`) codimension-2 symbolic-power jet dimension bound, conditional layer-mass inequality (`b2Crack_layers_bound`, requiring the explicit layer-density hypothesis `hlayer`), and three `Box_3` kernel-decided rational thresholds (`O3B2Crack.lean`), and free-line half-budget reductions (`K72FreeL16.lean`). In Paper II `v3`, Corollary 1 composes the archived Lean lemmas with a 24-bin horizon check to discharge `hlayer` across all 24 certified `71.50`-bit bins, while Remark 3 and Proposition 5 explicitly separate the external `71.65`-bit numerical gap comparison and the analytical order-4 (`R_7`) `72.00`-bit extension from the standalone Lean declarations. Paper II `v3` also adds Lemma 1 separating exact pulled-back subcode optimality (`H_15`, `L = 134, 11`) from lifted constructive lower bounds on `V_21*`, explicitly credits Forbes and Guruswami (Proposition 6.2) on the folded-Wronskian reduced degree in Theorem 10(1), and verifies all `24/24` bibliography entries against primary publisher records.

## Reproducing the Python Verification Scripts

Paper I scripts (`verify_thm4_v3.py`, `certify_h16_exact.py`, `verify_bf64_multipliers.py`) require only Python 3.9+ (standard library only); Paper II scripts (`audit_thm1_4_and_thm9.py`, `deep_audit_thm9.py`) require Python 3.9+ with `numpy`:

```bash
python3 papers/paper1_escaping_local_derivative_wall/verify_thm4_v3.py
python3 papers/paper1_escaping_local_derivative_wall/certify_h16_exact.py
python3 papers/paper1_escaping_local_derivative_wall/verify_bf64_multipliers.py
python3 papers/paper2_plain_rs_local_derivative_wall/audit_thm1_4_and_thm9.py
python3 papers/paper2_plain_rs_local_derivative_wall/deep_audit_thm9.py
```

## Reproducing the Lean 4.36.0 Verification

### 1. Standalone Zero-Dependency Verification of `FRSKernel` (Paper I)

Requires only Lean `v4.36.0` (via `elan`); zero external packages or Mathlib downloads are needed:

```bash
cd FRSKernel
lake build
lake env lean AxiomAudit.lean
lake env leanchecker FRSKernel
lake env leanchecker-paranoid FRSKernel
```

Expected results:
- `lake build` succeeds with 0 errors and 0 warnings (16 jobs).
- `AxiomAudit.lean` audits 87 declarations: 32 zero-axiom (`[]`) declarations (including all 28 concrete zkVM certificates) and 55 standard-axiom declarations using at most `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`, 0 `admit`, 0 `native_decide`, and 0 custom axioms.
- Both `leanchecker` and `leanchecker-paranoid` exit with code 0.

### 2. Verification of `PlainRSJetTheorems` (Paper II)

The 16 modules under `PlainRSJetTheorems/` target Lean `v4.36.0` against the public Proximity Prize repository (`https://github.com/proximity-prize/proximity-prize`). See [PlainRSJetTheorems/README.md](PlainRSJetTheorems/README.md) for exact drop-in build and `#print axioms` commands.

## Release Artifact SHA-256 Digests (`v1.0.3`)

| Artifact | Size (Bytes) | SHA-256 |
| :--- | ---: | :--- |
| `papers/paper1_escaping_local_derivative_wall/Hertner_2026_Escaping_Local_Derivative_Wall.pdf` (`38` pp.) | `533,904` | `8644b15e3ce55e2d236f898efa9e20b20a27c7bb024af7fc1d26f2051775c75a` |
| `papers/paper1_escaping_local_derivative_wall/main.tex` | `180,280` | `f84ebbf6d29d08163377dc874efc182c518a946a73860eaf58bceb11ba66e52f` |
| `papers/paper1_escaping_local_derivative_wall/verify_thm4_v3.py` | `14,336` | `49a0e15e0e33091f64e0590ef23edafce4d36a0038da34ac7b52b19e6d87a1fe` |
| `papers/paper1_escaping_local_derivative_wall/certify_h16_exact.py` | `6,006` | `07e97c5765d64e4ee36c2c6a559b7e2b5e14380e86de418048d4bf6ae25841ce` |
| `papers/paper1_escaping_local_derivative_wall/verify_bf64_multipliers.py` | `8,102` | `fa3e8203362dd2c1e6d5ef028d2771da1b5d50d2004b71316e9d163d64a44cf8` |
| `papers/paper2_plain_rs_local_derivative_wall/Hertner_2026_Local_Derivative_Wall_Plain_RS.pdf` (`48` pp.) | `545,274` | `63559978191b5892f365687973f800e0e2f29d03178d7ad7633c79f89acb829e` |
| `papers/paper2_plain_rs_local_derivative_wall/main.tex` | `230,695` | `022f29e3212ef2b43c10025f4839dcb90e6a8882e9861d10f6d4c11470462d19` |
| `FRSKernel_lean4_v1.0.tar.gz` | `131,352` | `0a8e2cbfff36b7eddd90d41f54cdffb9c961ea377732304275ea87f4446334ef` |
| `PlainRSJetTheorems_lean4_v1.0.tar.gz` | `212,959` | `b74413e8e9fe9d710d780af3dc50cbc2e8f20d9b6eb6253cd3972c6d23088b42` |

## License

Code and Lean 4 formalizations are released under the [MIT License](LICENSE). Preprint manuscripts are copyright (c) 2026 Jonas Hertner.
