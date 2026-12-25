# Escaping the Local-Derivative Wall

Companion preprints and pure-kernel Lean 4.36.0 formalizations by Jonas Hertner (ORCID `0009-0009-4575-8521`, Brave New Cryptography, December 2026).

Companion interactive parameter calculator: https://brave.new/proximity

## Papers Included

### Paper I: Escaping the Local-Derivative Wall

- **Title:** Escaping the Local-Derivative Wall: Machine-Checked $O(1/|K|)$ Folded Proximity Gaps and Zero-Change Singleton-Capacity FRI
- **PDF (31 pages, blank metadata, linearized):** [Hertner_2026_Escaping_Local_Derivative_Wall.pdf](papers/paper1_escaping_local_derivative_wall/Hertner_2026_Escaping_Local_Derivative_Wall.pdf)
- **Self-contained pdfLaTeX source:** [main.tex](papers/paper1_escaping_local_derivative_wall/main.tex)
- **Lean 4.36.0 artifact (`FRSKernel/`, 11,972 LOC, zero dependencies):** machine-checks 100% of all positive theorems (Escape #1 zero-change malicious-prover Singleton-capacity Round-0 and Round-1 FRI with Free Sibling-`U_1`-Check and exact `|R(U_1, U_1)| = p^3`; Escape #2 Theorem A `O(1/|K|)` and char-2-safe Theorem B capacity-optimal `O(N/|K|)` mutual correlated agreement for shift-chain folded RS; shift-chain versus FRI-coset separation; and 28 zero-axiom concrete zkVM certificates).

### Paper II: The Local-Derivative Wall for Plain Reed-Solomon Proximity

- **Title:** The Local-Derivative Wall for Plain Reed-Solomon Proximity: Characteristic-2 Collapse, Codimension-2 Jet Elimination, and the Complete Obstruction Atlas
- **PDF (36 pages, blank metadata, linearized):** [Hertner_2026_Local_Derivative_Wall_Plain_RS.pdf](papers/paper2_plain_rs_local_derivative_wall/Hertner_2026_Local_Derivative_Wall_Plain_RS.pdf)
- **Self-contained pdfLaTeX source:** [main.tex](papers/paper2_plain_rs_local_derivative_wall/main.tex)
- **Lean 4.36.0 artifact (`PlainRSJetTheorems/`, 3,978 flagship / 17,221 total LOC across 16 modules):** verifies linear Hasse ODE bounds (`O3LinearFixed.lean`), codimension-2 symbolic-power jet elimination closing all 53/53 order-4 bins at 72.00 bits (`O3B2Crack.lean`), and free-line reductions (`K72FreeL16.lean`), alongside the characteristic-2 four-square elimination, corrected Reed-Muller non-saturation (`dim C_tr^perp >= 26,929`), Dickson zero-list theorem, globally optimal `V_21*` list-size records (`L = 134, 48, 11`) and 56-bit Gold collapse, five-line multivariate Johnson barrier, higher-order Casoratian period descent, rank-1 one-pole birational collapse, and the synchronized 27-route Obstruction Atlas.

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

## Release Artifact SHA-256 Digests (`v1.0.1`)

| Artifact | Size (Bytes) | SHA-256 |
| :--- | ---: | :--- |
| `Hertner_2026_Escaping_Local_Derivative_Wall.pdf` | `374,744` | `700fb936cdd1b385e9f92ec7e66122267d5b6c5fa8a47a892aa4fa68385b3c23` |
| `Hertner_2026_Local_Derivative_Wall_Plain_RS.pdf` | `444,512` | `a5e52d56ee9db55f25ec3cc85b5836780eafb0611c11c3d52cd8584b62735d85` |
| `FRSKernel_lean4_v1.0.tar.gz` | `131,352` | `0a8e2cbfff36b7eddd90d41f54cdffb9c961ea377732304275ea87f4446334ef` |
| `PlainRSJetTheorems_lean4_v1.0.tar.gz` | `212,959` | `b74413e8e9fe9d710d780af3dc50cbc2e8f20d9b6eb6253cd3972c6d23088b42` |

## License

Code and Lean 4 formalizations are released under the [MIT License](LICENSE). Preprint manuscripts are copyright (c) 2026 Jonas Hertner.
