# FRSKernel: Pure-Kernel Lean 4.36.0 Verification Suite (v1.0)

Companion formalization for:
**Escaping the Local-Derivative Wall: Machine-Checked O(1/|K|) Curve-Explained Proximity Gaps for Folded Reed-Solomon Codes and Zero-Change Round-0/1 FRI**
Author: Jonas Hertner (ORCID: 0009-0009-4575-8521, Brave New Cryptography, https://brave.new/proximity)

## Overview

`FRSKernel` is a self-contained, zero-dependency Lean 4.36.0 library (`11,879` library lines plus a `93`-line axiom audit, `11,972` lines total; pure `Init` only, no Mathlib, no ArkLib) machine-checking the positive algebraic theorems of both escapes in the paper (Theorems 1 to 3, Theorem 5 Parts 1 and 2, Theorems A and B, and 28 concrete parameter certificates). Note: file and theorem identifiers below retain the historical substring `MCA`/`mca` while formalizing *curve-explained correlated agreement* (bounding unexplained parameters `r` not realized by any degree-`<= d` curve with global agreement `>= A_CA`, implying standard correlated agreement with proximity slack `A - A_CA`, and strictly weaker than WHIR Definition 4.8 mutual correlated agreement; see Remark 2 in Paper I):

1. **Escape #1 (Zero-Prover-Change Singleton-Capacity FRI Through Round 1 and Round 2):**
   - `FRSKernel/BaseFieldDescent.lean` (`2,922` LOC): characteristic-free field extensions `FieldExt F K`, Round-0 base-field descent (`base_field_descent_rs`, `round0_bad_challenges_le_p`), exact Round-1 ratio-set cardinality `|R(U_1, U_1)| = p^3` (`ratioSet_U1_exact_card_eq_p_cube`), general ratio-set upper bound (`ratioSet_self_card_le`, closing the `k = 4` `Ext8` bound `p^7 + p^6 + p^5 - p^3 - p^2`), malicious-prover Round-1/2/3 soundness via the free sibling-`U_t` check (`theorem_f1b_c_round1_malicious_soundness`, `theorem_f1b_c_two_round_end_to_end`, `theorem_f1b_c_three_round_end_to_end`), and `4` zero-axiom concrete `KoalaBear.Ext4/5/6/8` certificates.
2. **Escape #2, Theorem A (D_Z = 0, Constant-Operator Shift-Chain FRS/AFRS Curve-Explained CA & FRI-Coset Separation):**
   - `FRSKernel/Algebra.lean` (`837` LOC): characteristic-free `KField K`, constructive Gaussian elimination (`exists_nonzero_nullspace`), Ruffini polynomial root bound (`poly_roots_le_deg`).
   - `FRSKernel/FRSInterpolation.lean` (`1,592` LOC): shift-chain `FRSCode K`, curve interpolation (`frs_curve_interpolation_exists`), recurrence forcing (`frs_agreeing_satisfies_recurrence`), dimension `<= t - 1` decomposition (`frs_subspace_decomposition`), and FRI-coset kernel blowup (`fri_coset_kernel_blowup`).
   - `FRSKernel/LinearMCAReduction.lean` (`1,310` LOC): constructive left inverse, full-rank `m`-tuple lower bound, exact double-counting Theorem A curve-explained CA (`frs_constant_operator_mca`, yielding `O(1/|K|)` under proportional proximity slack and `O(N/(s|K|))` at zero slack), and soundness certificate predicates `CertTheoremA` / `CertTheoremB`.
   - `FRSKernel/ConcreteBounds.lean` (`206` LOC): end-to-end bridge `certTheoremA_implies_mca_soundness` plus `11` zero-axiom concrete zkVM parameter certificates (`6` Theorem A + `5` Theorem B).
3. **Escape #2, Theorem B (D_Z >= 1, Capacity-Approaching Shift-Chain FRS/AFRS Curve-Explained CA):**
   - `FRSKernel/TheoremBMCA.lean` (`5,006` LOC): characteristic-free commutative rings `CRing R` and polynomials `KPoly K`, characteristic-2-safe determinant alternation (`det_eq_cols`, `cSum_antisym_zero`) and Cramer adjugate identity (`cramer_adj_mul`), challenge-independent minor selector (`exists_nonzero_minor_of_full_col_rank`), `K`-constant Lagrange rational-to-polynomial descent (`rational_agreeing_implies_poly_curve`), parameterized `K[Z]` interpolation and pole-cleared back-substitution (`frs_poly_curve_interpolation_exists`, `frs_poly_subspace_decomposition`), full Theorem B curve-explained CA / standard CA (`frs_linear_operator_mca_theorem_b`, `frs_linear_operator_ca_theorem_b`, yielding `O(N/|K|)` under proportional proximity slack and `O(N^2/(s|K|))` at zero slack), certificate bridges (`certTheoremB_implies_mca_soundness`, `certTheoremB_zeroSlack_implies_mca_soundness`), plus `13` zero-axiom Theorem B certificates and rate-check closures.
4. **Root Exports and Transitive Axiom Audit:**
   - `FRSKernel.lean` (`6` LOC) and `AxiomAudit.lean` (`93` LOC, auditing `87` exported declarations).

## Verification Summary

- **Zero external dependencies** (pure Lean 4.36.0 `Init` only; see `lean-toolchain` and `lakefile.toml`).
- **Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`.**
- **Abstract algebraic theorems** depend strictly on Lean's three standard logical axioms `[propext, Classical.choice, Quot.sound]` (with core arithmetic/combinatorial lemmas using fewer or zero axioms).
- **All `28` concrete zkVM certificate and rate-check declarations** (`4` in `BaseFieldDescent.lean`, `11` in `ConcreteBounds.lean`, `13` in `TheoremBMCA.lean`) depend on **zero axioms (`[]`)**.
- Independently verified by `lake build` (`16` jobs, `0` errors, `0` warnings), `lake env lean AxiomAudit.lean`, `leanchecker FRSKernel`, and `leanchecker-paranoid FRSKernel`.

## Reproducing Verification From Scratch

Requires Lean `4.36.0` (managed automatically by `elan` via `lean-toolchain`):

```sh
tar -xzf FRSKernel_lean4_v1.0.tar.gz
cd FRSKernel_lean4_v1.0
lake build
lake env lean AxiomAudit.lean
SYSROOT="$(lean --print-prefix)"
lake env "$SYSROOT/bin/leanchecker" FRSKernel
lake env "$SYSROOT/bin/leanchecker-paranoid" FRSKernel
```

Expected outputs:
- `lake build` completes `16` jobs with `0` errors and `0` warnings.
- `lake env lean AxiomAudit.lean` prints axioms for all `87` audited declarations: every abstract theorem uses at most `[propext, Classical.choice, Quot.sound]` and all `28` concrete zkVM certificates/rate checks print `does not depend on any axioms`.
- Both `leanchecker` and `leanchecker-paranoid` exit with status `0` and no errors.
