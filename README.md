# Escaping the Local-Derivative Wall

Companion preprints and pure-kernel Lean 4.36.0 formalizations by Jonas Hertner (ORCID `0009-0009-4575-8521`, Brave New Cryptography, December 2026).

Companion interactive parameter calculator: https://brave.new/proximity

## Papers Included

### Paper I: Escaping the Local-Derivative Wall

- **Title:** Escaping the Local-Derivative Wall: Machine-Checked $O(1/|K|)$ Curve-Explained Proximity Gaps for Folded Reed-Solomon Codes and Zero-Change Round-0/1 FRI
- **PDF (35 pages, blank metadata, linearized):** [Hertner_2026_Escaping_Local_Derivative_Wall.pdf](papers/paper1_escaping_local_derivative_wall/Hertner_2026_Escaping_Local_Derivative_Wall.pdf)
- **Self-contained pdfLaTeX source:** [main.tex](papers/paper1_escaping_local_derivative_wall/main.tex)
- **Exact `BF64` multiplier verifier (`gamma_* = x^19 + 1` for `s <= 256`):** [verify_bf64_multipliers.py](papers/paper1_escaping_local_derivative_wall/verify_bf64_multipliers.py)
- **Lean 4.36.0 artifact (`FRSKernel/`, 11,972 LOC, zero dependencies):** machine-checks the positive theorems of both escapes (Theorems 1 to 3: zero-change malicious-prover Singleton-capacity Round-0 and Round-1 FRI with Free Sibling-`U_1`-Check and exact `|R(U_1, U_1)| = p^3`; Theorem 5 Parts 1 and 2: shift-chain versus FRI-coset separation; Theorems A and B: curve-explained correlated agreement for shift-chain folded RS achieving `O(1/|K|)` and `O(N/|K|)` under proportional proximity slack, and `O(N/(s|K|))` and `O(N^2/(s|K|))` at zero slack; and 28 zero-axiom concrete zkVM parameter certificates).

### Paper II: The Local-Derivative Wall for Plain Reed-Solomon Proximity

- **Title:** The Local-Derivative Wall for Plain Reed-Solomon Proximity: Characteristic-2 Collapse, Codimension-2 Jet Elimination, and the Complete Obstruction Atlas
- **PDF (44 pages, blank metadata, linearized):** [Hertner_2026_Local_Derivative_Wall_Plain_RS.pdf](papers/paper2_plain_rs_local_derivative_wall/Hertner_2026_Local_Derivative_Wall_Plain_RS.pdf)
- **Self-contained pdfLaTeX source:** [main.tex](papers/paper2_plain_rs_local_derivative_wall/main.tex)
- **Exact verification scripts (Theorem 1(4) and Theorem 9):** [audit_thm1_4_and_thm9.py](papers/paper2_plain_rs_local_derivative_wall/audit_thm1_4_and_thm9.py), [deep_audit_thm9.py](papers/paper2_plain_rs_local_derivative_wall/deep_audit_thm9.py)
- **Lean 4.36.0 artifact (`PlainRSJetTheorems/`, 3,978 flagship / 17,221 total LOC across 16 modules):** formally verifies arbitrary-`X`-degree linear Hasse ODE bounds (`O3LinearFixed.lean`), order-3 (`R_6`) codimension-2 symbolic-power jet elimination through `71.65` bits (`O3B2Crack.lean`), and free-line half-budget reductions (`K72FreeL16.lean`), while a separate analytical order-4 (`R_7`) extension (Proposition 5, not formalized in Lean) closes all `53/53` order-4 bins at `72.00` bits, alongside characteristic-2 four-square elimination, exact multi-radical `RM(2, d)` packing (`56 * 2^d - 392` distinct codewords, deterministic pigeonhole floor `>= 56` for `d >= 9`), corrected Reed-Muller non-saturation (`dim C_tr^perp >= 26,929`), Dickson zero-list theorem, globally optimal `V_21*` list-size records (`L = 134, 48, 11`), continuum order-statistic vacuity and additive-linear multivariate Johnson barrier, higher-order Casoratian period descent, rank-1 one-pole birational collapse, and the synchronized 27-route Obstruction Atlas.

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

## Release Artifact SHA-256 Digests (`v1.0.2`)

| Artifact | Size (Bytes) | SHA-256 |
| :--- | ---: | :--- |
| `Hertner_2026_Escaping_Local_Derivative_Wall.pdf` | `402,320` | `33752f1af1576866efea5734b73766779b4e7a02b2918e5be103b5f6db20fe2f` |
| `Hertner_2026_Local_Derivative_Wall_Plain_RS.pdf` | `510,431` | `8771fb637ec409c29b8c25142af0cbfa80eef5571c459e5dd5b47b8086a7cbd5` |
| `FRSKernel_lean4_v1.0.tar.gz` | `131,352` | `0a8e2cbfff36b7eddd90d41f54cdffb9c961ea377732304275ea87f4446334ef` |
| `PlainRSJetTheorems_lean4_v1.0.tar.gz` | `212,959` | `b74413e8e9fe9d710d780af3dc50cbc2e8f20d9b6eb6253cd3972c6d23088b42` |

## License

Code and Lean 4 formalizations are released under the [MIT License](LICENSE). Preprint manuscripts are copyright (c) 2026 Jonas Hertner.
