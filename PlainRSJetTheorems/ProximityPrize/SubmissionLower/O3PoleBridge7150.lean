/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.O3OuterData7150
import ProximityPrize.SubmissionLower.O3HyperParent

/-!
# Concrete 2-Pole Splitting Bridge from `Chord7150` (`[1..15091]`) to `K72Core.PluckerN.two_order3`

Bridges the unconditional `outerData7150.bridge.Chord u Γ h` (`1 ≤ h ≤ 15091`, covering BOTH
`B.natDegree ≤ a` via `h = 1` AND `B.natDegree > a` via `h = B.natDegree - a`) directly to a
concrete coprime degree-`h` 2-pole pair `(D, D')` over `k = AlgebraicClosure K`, with:
- `D ∣ B.map ρ`, `D' ∣ (turn B).map ρ`, `D ≠ 0`, `D' ≠ 0`,
- `D.natDegree = h`, `D'.natDegree = h`, `IsCoprime D D'`,
- `∀ i : I, D.eval (ρ (P1.node i)) ≠ 0 ∧ D'.eval (ρ (P1.node i)) ≠ 0`,
- `∀ z ∈ t, (g z).natDegree ≤ 131071 + h` (ready for `K72Core.PluckerN.two_order3`!),
- `∀ z ∈ t, D ∣ (Polynomial.C (z - w) * V + F z * g z).map ρ`!
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

namespace Order3.O3PoleBridge7150

open Polynomial Finset ProximityPrize.Benchmark
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K72Core.PluckerN
open Order3.O3OuterData7150 Order3.O3HyperParent

/-- Concrete 2-pole Order-3 data extracted unconditionally from `Chord7150 u Γ h` over
`k := AlgebraicClosure K` for EVERY `h ∈ [1..15091]` (including `B.natDegree ≤ a` at `h = 1`!). -/
structure TwoPole7150 (h : ℕ) where
  r : I → K
  g : Koala73.Slices.Decoders
  t : Finset K
  B : Polynomial K
  V : Polynomial K
  F : Koala73.Slices.Decoders
  a : ℕ
  w : K
  chord : Chord r g t B V F a w
  card_ge : chordCard7150 ≤ t.card
  mass_ge : ∀ z ∈ t, 177987 ≤ (marks r (g z)).card
  scale_joint : B.natDegree + a ≤ 15091
  D₀ : Polynomial (AlgebraicClosure K)
  D₁ : Polynomial (AlgebraicClosure K)
  D₀_ne : D₀ ≠ 0
  D₁_ne : D₁ ≠ 0
  D₀_deg : D₀.natDegree = h
  D₁_deg : D₁.natDegree = h
  coprime : IsCoprime D₀ D₁
  D₀_dvd : D₀ ∣ B.map (algebraMap K (AlgebraicClosure K))
  D₁_dvd : D₁ ∣ (turn B).map (algebraMap K (AlgebraicClosure K))
  node_ne₀ : ∀ i : I, D₀.eval (algebraMap K (AlgebraicClosure K) (P1.node i)) ≠ 0
  node_ne₁ : ∀ i : I, D₁.eval (algebraMap K (AlgebraicClosure K) (P1.node i)) ≠ 0
  deg_le : ∀ z ∈ t, (g z).natDegree ≤ 131071 + h
  residue₀ : ∀ z ∈ t,
    D₀ ∣ (Polynomial.C (z - w) * V + F z * g z).map (algebraMap K (AlgebraicClosure K))

private theorem map_frobenius_comm {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP k p]
    (ρ : K →+* k) (P : Polynomial K) :
    (P.map ρ).map (frobenius k p) = (P.map (frobenius K p)).map ρ := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext x
  simp [frobenius_def, map_pow]

/-- **Unconditional 2-Pole Extraction for `71.50b` (`[1..15091]`):**
Every `Chord7150 u Γ h` yields a complete `TwoPole7150 h` bundle over `AlgebraicClosure K` with
unconditional hypotheses, and uniform handling of `B.natDegree ≤ a` (`h = 1`)! -/
theorem twoPole_of_chord7150 {u : Koala73.Protocol.Words} {Γ : Finset K} {h : ℕ}
    (hc : Chord7150 u Γ h) : Nonempty (TwoPole7150 h) := by
  rcases hc with ⟨r, g, t, B, V, F, a, w, hch, hcard, hmass, hjoint, rfl⟩
  let k := AlgebraicClosure K
  let ρ : K →+* k := algebraMap K k
  have : CharP k Soft.Twist.p :=
    charP_of_injective_ringHom ρ.injective Soft.Twist.p
  have : Fact (Nat.Prime Soft.Twist.p) := inferInstance
  have hBmap_ne : B.map ρ ≠ 0 := Polynomial.map_ne_zero hch.nonzero
  have hBdeg : max 1 (B.natDegree - a) ≤ (B.map ρ).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective ρ.injective]
    have hw := hch.width
    omega
  obtain ⟨D₀, hD₀dvd, hD₀deg, hD₀ne⟩ := split_factor_degree (max 1 (B.natDegree - a)) hBmap_ne hBdeg
  have hcopB : IsCoprime (B.map ρ) ((turn B).map ρ) :=
    (Polynomial.isCoprime_map ρ).mpr hch.sep
  have hfrobB : (B.map ρ).map (frobenius k Soft.Twist.p) = (turn B).map ρ :=
    map_frobenius_comm Soft.Twist.p ρ B
  obtain ⟨hD₁dvd, hD₁deg, hcopD⟩ := frobenius_partner Soft.Twist.p hD₀dvd hcopB hfrobB
  let D₁ := D₀.map (frobenius k Soft.Twist.p)
  have hD₁ne : D₁ ≠ 0 := Polynomial.map_ne_zero_iff (frobenius_inj k Soft.Twist.p) |>.mpr hD₀ne
  have hnode₀ : ∀ i : I, D₀.eval (ρ (P1.node i)) ≠ 0 := by
    intro i
    apply eval_ne_zero_of_dvd hD₀dvd
    rw [Polynomial.eval_map_apply]
    intro h0
    exact hch.sites i (ρ.injective (h0.trans (map_zero ρ).symm))
  have hnode₁ : ∀ i : I, D₁.eval (ρ (P1.node i)) ≠ 0 := by
    intro i
    apply frobenius_eval_ne_zero Soft.Twist.p _ (hnode₀ i)
    rw [frobenius_def, ← map_pow]
    have hfix := Soft.Twist.conjugate i Polynomial.X
    simp only [Polynomial.map_X, Polynomial.eval_X] at hfix
    exact congrArg ρ hfix.symm
  have hdeg : ∀ z ∈ t, (g z).natDegree ≤ 131071 + max 1 (B.natDegree - a) := by
    intro z hz
    have hd := hch.degree z hz
    omega
  have hres₀ : ∀ z ∈ t, D₀ ∣ (Polynomial.C (z - w) * V + F z * g z).map ρ := by
    intro z hz
    exact hD₀dvd.trans (Polynomial.map_dvd ρ (hch.residue z hz))
  exact ⟨⟨r, g, t, B, V, F, a, w, hch, hcard, hmass, hjoint, D₀, D₁, hD₀ne, hD₁ne,
    hD₀deg, hD₁deg.trans hD₀deg, hcopD, hD₀dvd, hD₁dvd, hnode₀, hnode₁, hdeg, hres₀⟩⟩

/-- **Unconditional Direct Extraction from `BadMarkAt 177987` (`halfBudget < Γ.card`) -> `TwoPole7150 h`:** -/
theorem twoPole_of_badMarks_7150 (u : Koala73.Protocol.Words) (Γ : Finset K)
    (hΓ : ∀ a ∈ Γ, Nonempty (K72Core.FreeL16.BadMarkAt 177987 u a))
    (hsize : K72Core.FreeL16.halfBudget < Γ.card) :
    ∃ h, 1 ≤ h ∧ h ≤ 15091 ∧ Nonempty (TwoPole7150 h) := by
  obtain ⟨h, hlo, hhi, hc⟩ := chord_of_badMarks_7150 u Γ hΓ hsize
  exact ⟨h, hlo, hhi, twoPole_of_chord7150 hc⟩

end Order3.O3PoleBridge7150
