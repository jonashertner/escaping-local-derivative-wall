# PlainRSJetTheorems (Lean 4.36.0)

Standalone pure-kernel Lean 4.36.0 formalization accompanying:

*The Local-Derivative Wall for Plain Reed-Solomon Proximity: Characteristic-2 Collapse, Codimension-2 Jet Bounds, and a 27-Route Obstruction Atlas*  
Jonas Hertner (ORCID: 0009-0009-4575-8521, Brave New Cryptography, https://brave.new/proximity)

## Contents (16 Verified Flat Modules, 17,221 LOC Total; 3,978 LOC Flagship)

All modules compile under `leanprover/lean4:v4.36.0` with **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero axioms `[]` for all kernel-decided concrete `KoalaBear` bounds).

### Three Flagship Standalone Theorem Modules (`3,978` LOC)

1. `ProximityPrize/SubmissionLower/O3LinearFixed.lean` (`768` LOC, Mathlib-only imports):
   - Proves the unconditional arbitrary-`deg_X` linear Hasse differential agreement bound (`finrank_homogHasseODE_le`, `card_agree_le_linBound`, `card_linearHasseODE_le`, `card_linearDerivODE_le`) via `RatFunc K` base-change and affine hyperplane incidence induction.
   - Zero-axiom kernel-decided `KoalaBear` evaluations: `koala7150_linBound_o3` (`22`), `koala7175_linBound_o3` (`25`), `koala7200_linBound_o3_o4` (`25` at `r = 3`, `68` at `r = 4`).
2. `ProximityPrize/SubmissionLower/O3B2Crack.lean` (`2,408` LOC):
   - Proves the Order-3 (`R_6 = Omega[U, V, W, Z, S, T]`) Codimension-2 Symbolic-Power Jet Box Theorem (`eq_zero_of_pderiv_ST_mem_prime`, `finrank_net_le_wzTailCount`, `b2Crack_layers_bound`) directly from elementary multivariate polynomial algebra (univariate separable divisibility, shear automorphisms, primitive-element factorization; zero `FaithfullyFlat` or `Zariski-Nagata` imports).
   - Uses the exact true 4-volume numerator `wp^3 * (24 * Dp - 11 * wp)` and verifies the conditional layer-mass bound `b2Crack_layers_bound` (assuming the layer-density hypothesis `hlayer`, discharged across all 24 certified `71.50`-bit bins by Corollary 1 in Paper II `v3`) together with the three `Box_3` kernel-decided rational inequalities `b2Crack_thresh_box3_4000` (`0.091819... < 0.093`), `b2Crack_thresh_box3_6000` (`0.091922... < 0.093`), and `b2Crack_thresh_box3_4000_2060` (`0.107326... < 0.108`). (The composition in Corollary 1, the external `71.65`-bit numerical gap comparison in Remark 3, and the analytical Order-4 `R_7` extension in Proposition 5 are not stored as combined Lean declarations.)
3. `ProximityPrize/SubmissionLower/K72FreeL16.lean` (`802` LOC):
   - Formalizes the one-pole scalar-list-to-MCA transfer (`scalarList_of_markBound`, `protocolClaim_7150_of_halfBudget`, `protocolClaim_7175_of_halfBudget`, `protocolClaim_7200_of_halfBudget`), tying half-budget bounds directly to `ProtocolClaim` without external list-16 tables.

### Supporting Flat Dependency Closure (`13` Modules, `13,243` LOC)

`K72OuterBridge72.lean`, `K72PluckerN.lean`, `K72ResidualN.lean`, `K72SimpleUB.lean`, `O3DivisorBox.lean`, `O3DualBooks.lean`, `O3HyperParent.lean`, `O3Net6.lean`, `O3OuterData7150.lean`, `O3OuterStitch.lean`, `O3PoleBridge7150.lean`, `O3Survey6.lean`, `O3Weigh6.lean`.

## Reproduction Instructions

These modules target the public Ethereum Foundation Proximity Prize Lean 4.36.0 repository (`https://github.com/proximity-prize/proximity-prize`) with `ArkLib` pinned at revision `151fd2944b7b7948d73e6d06cc738db5a5660aa0` (see bundled `lean-toolchain` and `lakefile.toml`).

1. Clone the public Proximity Prize repository at its Lean `v4.36.0` base commit and run its standard `lake exe cache get`.
2. Copy `ProximityPrize/SubmissionLower/*.lean` from this archive into the repository's `ProximityPrize/SubmissionLower/` directory.
3. Run:
   ```bash
   lake build ProximityPrize.SubmissionLower.O3LinearFixed
   lake build ProximityPrize.SubmissionLower.O3B2Crack
   lake build ProximityPrize.SubmissionLower.K72FreeL16
   ```
   (Note: `O3LinearFixed.lean` imports only `Mathlib.*` and can also be compiled directly in any Lean `v4.36.0` + Mathlib project.)

## License

Apache-2.0.
