/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Theorem B1-Linear: Unconditional Arbitrary-`deg_X` Bound for Linear Fixed ODEs (`O3LinearFixed`)

Proves `Theorem B1-Linear` cleanly for arbitrary order `r` (instantiated for both Order-3 `r = 3`
and Order-4 `r = 4`) over any field `K` of prime characteristic `p > k`:

1. **Affine Hyperplane Incidence Induction (`card_agree_le_linBound`):**
   If `Γ ⊆ g₀ + S` lies in an affine subspace of `K[X]` of dimension `≤ d`, every `g ∈ Γ` has
   `g.natDegree ≤ k < A` and agrees with a received word `word : I → K` on at least `A`
   evaluation points (`node : I → K` injective), then
   `Γ.card ≤ linBound (Fintype.card I) A k d`.
2. **Unconditional Linear Fixed ODE Solution Dimension `≤ r` (`finrank_homogHasseODE_le`):**
   For ANY `a : Fin (r + 1) → Polynomial K` of ARBITRARY `X`-degree with `a ⟨r, _⟩ ≠ 0` and
   `k < p` (`p.Prime`), the homogeneous solution space
   `{g ∈ K[X]_{≤ k} : ∑ j, a j * hasseDeriv j g = 0}` has `Module.finrank K ≤ r`.
   Also proves the ordinary-derivative form `∑ j, a j * derivative^[j] g = 0` (`r < p`).
   Zero `deg_X` bound is required: base-changing to the infinite field `RatFunc K` avoids the
   finite-field pitfall where `a_r` could vanish on all of `K`.
3. **Combined Master Theorem (`card_linearHasseODE_le`, `card_linearDerivODE_le`):**
   Every linear `Fixed` order-`r` ODE (with arbitrary `b : Polynomial K` and arbitrary `deg_X`)
   has at most `linBound N A k r` agreeing codewords (`≤ 22` at KoalaBear `71.50b`, `r = 3`,
   `h ≤ 15091`; `≤ 25` at `72.00b`, `r = 3`; `≤ 68` at `72.00b`, `r = 4`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option linter.unusedSectionVars false

noncomputable section

namespace Order3.O3LinearFixed

open Finset Polynomial Module
open scoped Classical

/-! ### 1. Exact Affine Hyperplane Incidence Recurrence `linBound` -/

/-- Recursive incidence ceiling for agreeing codewords in a `d`-dimensional affine subspace of
`K[X]_{≤ k}` on `N` evaluation nodes with agreement threshold `A > k`. -/
def linBound (N A k : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 1 + ((N - A) * linBound N A k d) / (A - k)

theorem linBound_pos (N A k d : ℕ) : 0 < linBound N A k d := by
  cases d <;> simp [linBound]

theorem linBound_mono_d (N A k : ℕ) : Monotone (linBound N A k) := by
  refine monotone_nat_of_le_succ fun d => ?_
  induction d with
  | zero => simp [linBound]
  | succ d ih =>
    simp only [linBound]
    have h1 : (N - A) * linBound N A k d ≤ (N - A) * linBound N A k (d + 1) :=
      Nat.mul_le_mul_left _ ih
    exact Nat.add_le_add_left (Nat.div_le_div_right h1) 1

/-- **Affine Hyperplane Incidence Induction:**
Any finite set `Γ` of polynomials of degree `≤ k` inside an affine subspace `g₀ + S` of
dimension `≤ d`, each agreeing with `word` on at least `A > k` of `N` distinct evaluation nodes,
has cardinality at most `linBound N A k d`. -/
theorem card_agree_le_linBound {K I : Type*} [Field K] [Fintype I]
    {node : I → K} (hnode : Function.Injective node) (word : I → K)
    {k A d : ℕ} (hkA : k < A)
    {S : Submodule K (Polynomial K)} [Module.Finite K S] (hdim : Module.finrank K S ≤ d)
    (g₀ : Polynomial K) (Γ : Finset (Polynomial K))
    (hmem : ∀ g ∈ Γ, g - g₀ ∈ S)
    (hdeg : ∀ g ∈ Γ, g.natDegree ≤ k)
    (hagree : ∀ g ∈ Γ, A ≤ (Finset.univ.filter fun i : I => g.eval (node i) = word i).card) :
    Γ.card ≤ linBound (Fintype.card I) A k d := by
  induction d generalizing S g₀ Γ with
  | zero =>
    simp only [linBound]
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    have hsub : Γ ⊆ {g₀} := by
      intro g hg
      have hm : g - g₀ ∈ (⊥ : Submodule K (Polynomial K)) := hbot ▸ hmem g hg
      rw [Submodule.mem_bot, sub_eq_zero] at hm
      exact Finset.mem_singleton.mpr hm
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ d ih =>
    by_cases hcard : Γ.card ≤ 1
    · exact hcard.trans (by simp [linBound])
    have hne : Γ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₀, hp₀⟩ := hne
    let Γ' : Finset (Polynomial K) := Γ.erase p₀
    have hΓ'card : Γ'.card = Γ.card - 1 := Finset.card_erase_of_mem hp₀
    let Agree₀ : Finset I := Finset.univ.filter fun i : I => p₀.eval (node i) = word i
    let Miss₀ : Finset I := Finset.univ \ Agree₀
    have hAgree₀ : A ≤ Agree₀.card := hagree p₀ hp₀
    have hMiss₀ : Miss₀.card ≤ Fintype.card I - A := by
      have hs : Miss₀.card = Fintype.card I - Agree₀.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    -- Every `g ∈ Γ'` agrees with `word` on at least `A - k` points of `Miss₀`.
    have hmiss_ge : ∀ g ∈ Γ',
        A - k ≤ (Miss₀.filter fun i : I => g.eval (node i) = word i).card := by
      intro g hg
      have hgΓ : g ∈ Γ := Finset.mem_of_mem_erase hg
      have hne_gp : g - p₀ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hg)
      have hdeg_gp : (g - p₀).natDegree ≤ k :=
        (Polynomial.natDegree_sub_le g p₀).trans (max_le (hdeg g hgΓ) (hdeg p₀ hp₀))
      let Ag : Finset I := Finset.univ.filter fun i : I => g.eval (node i) = word i
      have hAg_agree : (Ag ∩ Agree₀).card ≤ k := by
        have hroots : (Ag ∩ Agree₀).card ≤ (g - p₀).natDegree := by
          have himg : ((Ag ∩ Agree₀).image node).card = (Ag ∩ Agree₀).card :=
            Finset.card_image_of_injective _ hnode
          rw [← himg]
          have hsub : ((Ag ∩ Agree₀).image node).val ⊆ (g - p₀).roots := by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            have h1 : g.eval (node i) = word i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
            have h2 : p₀.eval (node i) = word i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
            exact (Polynomial.mem_roots hne_gp).mpr
              (show (g - p₀).eval (node i) = 0 by rw [Polynomial.eval_sub, h1, h2, sub_self])
          have hnodup : ((Ag ∩ Agree₀).image node).val.Nodup := ((Ag ∩ Agree₀).image node).nodup
          have hle_m : ((Ag ∩ Agree₀).image node).val ≤ (g - p₀).roots :=
            (Multiset.le_iff_subset hnodup).mpr hsub
          exact (Multiset.card_le_card hle_m).trans (Polynomial.card_roots' (g - p₀))
        exact hroots.trans hdeg_gp
      have hsub_union : Ag ⊆ (Ag ∩ Agree₀) ∪ (Miss₀.filter fun i : I => g.eval (node i) = word i) := by
        intro i hi
        have hgi : g.eval (node i) = word i := (Finset.mem_filter.mp hi).2
        by_cases hi0 : i ∈ Agree₀
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi, hi0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi0⟩, hgi⟩)
      have hcard_ag : A ≤ Ag.card := hagree g hgΓ
      have hle_u := (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
      omega
    -- Every fiber over `i ∈ Miss₀` lies in a proper affine subspace of dimension `≤ d`.
    have hfiber_le : ∀ i ∈ Miss₀,
        (Γ'.filter fun g => g.eval (node i) = word i).card ≤ linBound (Fintype.card I) A k d := by
      intro i hi
      let Γi : Finset (Polynomial K) := Γ'.filter fun g => g.eval (node i) = word i
      by_cases hΓi : Γi.Nonempty
      · obtain ⟨q₀, hq₀⟩ := hΓi
        have hq₀' : q₀ ∈ Γ' := (Finset.mem_filter.mp hq₀).1
        have hq₀Γ : q₀ ∈ Γ := Finset.mem_of_mem_erase hq₀'
        have hq₀_ev : q₀.eval (node i) = word i := (Finset.mem_filter.mp hq₀).2
        let evL : Polynomial K →ₗ[K] K := (Polynomial.aeval (node i)).toLinearMap
        let Si : Submodule K (Polynomial K) := S ⊓ LinearMap.ker evL
        have hSi_le : Si ≤ S := inf_le_left
        have hSi_lt : Si < S := by
          refine lt_of_le_of_ne hSi_le ?_
          intro heq
          have hmemS : q₀ - p₀ ∈ S := by
            have h1 := hmem q₀ hq₀Γ
            have h2 := hmem p₀ hp₀
            have hsubeq : q₀ - p₀ = (q₀ - g₀) - (p₀ - g₀) := by ring
            rw [hsubeq]
            exact S.sub_mem h1 h2
          have hmemSi : q₀ - p₀ ∈ Si := heq ▸ hmemS
          have hker : evL (q₀ - p₀) = 0 := hmemSi.2
          have hev : (q₀ - p₀).eval (node i) = 0 := by
            simpa [evL, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hker
          rw [Polynomial.eval_sub, hq₀_ev, sub_eq_zero] at hev
          have hnotAg : i ∉ Agree₀ := (Finset.mem_sdiff.mp hi).2
          exact hnotAg (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hev.symm⟩)
        have hfinSi : Module.Finite K Si := Module.Finite.of_injective
          (Submodule.inclusion hSi_le) (Submodule.inclusion_injective hSi_le)
        have hdimSi : Module.finrank K Si ≤ d := by
          have hlt := Submodule.finrank_lt_finrank_of_lt hSi_lt
          omega
        refine @ih Si hfinSi hdimSi q₀ Γi ?_ ?_ ?_
        · intro g hg
          have hgΓ : g ∈ Γ := Finset.mem_of_mem_erase (Finset.mem_filter.mp hg).1
          have hgev : g.eval (node i) = word i := (Finset.mem_filter.mp hg).2
          refine ⟨?_, ?_⟩
          · have hsubeq : g - q₀ = (g - g₀) - (q₀ - g₀) := by ring
            rw [hsubeq]
            exact S.sub_mem (hmem g hgΓ) (hmem q₀ hq₀Γ)
          · change evL (g - q₀) = 0
            have : (g - q₀).eval (node i) = 0 := by rw [Polynomial.eval_sub, hgev, hq₀_ev, sub_self]
            simpa [evL, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
        · intro g hg
          exact hdeg g (Finset.mem_of_mem_erase (Finset.mem_filter.mp hg).1)
        · intro g hg
          exact hagree g (Finset.mem_of_mem_erase (Finset.mem_filter.mp hg).1)
      · change Γi.card ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hΓi, Finset.card_empty]
        exact Nat.zero_le _
    -- Double-counting `(g, i) ∈ Γ' × Miss₀`.
    have hsum_swap :
        ∑ g ∈ Γ', (Miss₀.filter fun i : I => g.eval (node i) = word i).card =
        ∑ i ∈ Miss₀, (Γ'.filter fun g => g.eval (node i) = word i).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hlow : Γ'.card * (A - k) ≤
        ∑ g ∈ Γ', (Miss₀.filter fun i : I => g.eval (node i) = word i).card := by
      calc Γ'.card * (A - k) = ∑ _g ∈ Γ', (A - k) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hmiss_ge
    have hhigh :
        ∑ i ∈ Miss₀, (Γ'.filter fun g => g.eval (node i) = word i).card ≤
        (Fintype.card I - A) * linBound (Fintype.card I) A k d := by
      calc ∑ i ∈ Miss₀, (Γ'.filter fun g => g.eval (node i) = word i).card
          ≤ ∑ _i ∈ Miss₀, linBound (Fintype.card I) A k d := Finset.sum_le_sum hfiber_le
        _ = Miss₀.card * linBound (Fintype.card I) A k d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Fintype.card I - A) * linBound (Fintype.card I) A k d :=
            Nat.mul_le_mul_right _ hMiss₀
    have hmul : (Γ.card - 1) * (A - k) ≤ (Fintype.card I - A) * linBound (Fintype.card I) A k d := by
      rw [← hΓ'card]
      exact hlow.trans (hsum_swap ▸ hhigh)
    have hdiv : Γ.card - 1 ≤ ((Fintype.card I - A) * linBound (Fintype.card I) A k d) / (A - k) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < A - k)).mpr hmul
    simp only [linBound]
    omega

/-! ### 2. Dimension Bound `≤ r` for Linear Fixed Hasse/Ordinary ODEs of Arbitrary `deg_X` -/

/-- The finite-dimensional subspace `{g ∈ K[X] : g.natDegree ≤ k}` of dimension `k + 1`. -/
def degLeSub (K : Type*) [Field K] (k : ℕ) : Submodule K (Polynomial K) where
  carrier := {g | g.natDegree ≤ k}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (Polynomial.natDegree_add_le f g).trans (max_le hf hg)
  smul_mem' c f hf := (Polynomial.natDegree_smul_le c f).trans hf

noncomputable def degLeEquiv (K : Type*) [Field K] (k : ℕ) :
    degLeSub K k ≃ₗ[K] (Fin (k + 1) → K) where
  toFun g i := g.1.coeff i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨∑ i : Fin (k + 1), Polynomial.monomial i.val (v i), by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)⟩
  left_inv g := by
    ext n
    change (∑ i : Fin (k + 1), Polynomial.monomial i.val (g.1.coeff i.val)).coeff n = g.1.coeff n
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hn : n < k + 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro i _ hne
        have : i.val ≠ n := fun e => hne (Fin.ext e)
        simp [this]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [Finset.sum_eq_zero]
      · symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt g.2 (by omega))
      · intro i _
        have : i.val ≠ n := by omega
        simp [this]
  right_inv v := by
    ext i
    change (∑ j : Fin (k + 1), Polynomial.monomial j.val (v j)).coeff i.val = v i
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have : j.val ≠ i.val := fun e => hne (Fin.ext e)
      simp [this]
    · intro h; exact False.elim (h (Finset.mem_univ _))

instance instFiniteDegLeSub (K : Type*) [Field K] (k : ℕ) : Module.Finite K (degLeSub K k) :=
  Module.Finite.equiv (degLeEquiv K k).symm

/-- Linear Hasse-derivative differential operator `g ↦ ∑_{j=0}^r a_j(X) * hasseDeriv j g`. -/
def linearHasseOp {K : Type*} [Field K] {r : ℕ} (a : Fin (r + 1) → Polynomial K) :
    Polynomial K →ₗ[K] Polynomial K where
  toFun g := ∑ j : Fin (r + 1), a j * Polynomial.hasseDeriv j.val g
  map_add' f g := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [map_smul, mul_smul_comm, ← Finset.smul_sum, RingHom.id_apply]

/-- Homogeneous solution subspace `{g ∈ K[X]_{≤ k} : linearHasseOp a g = 0}`. -/
def homogHasseODE {K : Type*} [Field K] {r : ℕ} (a : Fin (r + 1) → Polynomial K) (k : ℕ) :
    Submodule K (Polynomial K) :=
  degLeSub K k ⊓ LinearMap.ker (linearHasseOp a)

instance instFiniteHomogHasseODE {K : Type*} [Field K] {r : ℕ}
    (a : Fin (r + 1) → Polynomial K) (k : ℕ) : Module.Finite K (homogHasseODE a k) :=
  Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)

/-- A prime `p` cannot divide `n!` when `n < p`. -/
private lemma not_dvd_factorial_of_lt {p n : ℕ} (hp : Nat.Prime p) (hnp : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero =>
    intro h
    rw [Nat.factorial_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.two_le
    omega
  | succ n ih =>
    intro h
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos n) h1
      omega
    · exact ih (by omega) h2

/-- Binomial coefficient `Nat.choose m r` is nonzero modulo a prime `p > m`. -/
private lemma choose_ne_zero_of_lt_prime {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp : Nat.Prime p) {m r : ℕ} (hrm : r ≤ m) (hmp : m < p) :
    ((Nat.choose m r : ℕ) : K) ≠ 0 := by
  intro hz
  have hdvd : p ∣ Nat.choose m r := (CharP.cast_eq_zero_iff K p _).mp hz
  have hfac : Nat.choose m r * r.factorial * (m - r).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hrm
  have hdvd_m : p ∣ m.factorial := by
    rw [← hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  exact not_dvd_factorial_of_lt hp hmp hdvd_m

/-- Key Taylor-vanishing lemma over a field `E` of prime characteristic `p > k`:
if `g ∈ E[X]_{≤ k}` satisfies `linearHasseOp a g = 0`, `a_r(x₀) ≠ 0`, and
`(hasseDeriv j g).eval x₀ = 0` for all `j < r`, then `g = 0`. -/
private lemma eq_zero_of_hasseODE_eval_zero {E : Type*} [Field E] {p : ℕ} [CharP E p]
    (hp : Nat.Prime p) {r k : ℕ} (hkp : k < p)
    {a : Fin (r + 1) → Polynomial E} {x₀ : E}
    (hax : (a ⟨r, Nat.lt_succ_self r⟩).eval x₀ ≠ 0)
    {g : Polynomial E} (hdeg : g.natDegree ≤ k)
    (hode : linearHasseOp a g = 0)
    (hinit : ∀ j < r, (Polynomial.hasseDeriv j g).eval x₀ = 0) :
    g = 0 := by
  -- Prove by strong induction on `m ≤ k` that `(hasseDeriv m g).eval x₀ = 0`.
  have hall : ∀ m ≤ k, (Polynomial.hasseDeriv m g).eval x₀ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmk
      by_cases hmr : m < r
      · exact hinit m hmr
      push Not at hmr
      let n : ℕ := m - r
      have hnr : n + r = m := Nat.sub_add_cancel hmr
      have h0 : (Polynomial.hasseDeriv n (linearHasseOp a g)).eval x₀ = 0 := by
        rw [hode, map_zero, Polynomial.eval_zero]
      -- Expand `hasseDeriv n (∑ j, a j * hasseDeriv j g)` via Leibniz rule.
      have hexp :
          (Polynomial.hasseDeriv n (linearHasseOp a g)).eval x₀ =
          ∑ j : Fin (r + 1),
            ∑ pq ∈ Finset.antidiagonal n,
              (Polynomial.hasseDeriv pq.1 (a j)).eval x₀ *
                ((Nat.choose (pq.2 + j.val) pq.2 : ℕ) : E) *
                (Polynomial.hasseDeriv (pq.2 + j.val) g).eval x₀ := by
        simp only [linearHasseOp, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
          Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.hasseDeriv_mul, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun pq _ => ?_
        have hcomp_g := LinearMap.congr_fun (Polynomial.hasseDeriv_comp pq.2 j.val (R := E)) g
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp_g
        rw [Polynomial.eval_mul, hcomp_g, Polynomial.eval_smul, nsmul_eq_mul]
        ring
      rw [hexp] at h0
      -- Every term except `j = r` and `pq = (0, n)` vanishes by `ih`.
      have hsingle :
          (∑ j : Fin (r + 1),
            ∑ pq ∈ Finset.antidiagonal n,
              (Polynomial.hasseDeriv pq.1 (a j)).eval x₀ *
                ((Nat.choose (pq.2 + j.val) pq.2 : ℕ) : E) *
                (Polynomial.hasseDeriv (pq.2 + j.val) g).eval x₀) =
          (a ⟨r, Nat.lt_succ_self r⟩).eval x₀ *
            ((Nat.choose m r : ℕ) : E) *
            (Polynomial.hasseDeriv m g).eval x₀ := by
        rw [Finset.sum_eq_single ⟨r, Nat.lt_succ_self r⟩]
        · rw [Finset.sum_eq_single (0, n)]
          · simp only [Polynomial.hasseDeriv_zero, LinearMap.id_apply, hnr]
            have hch : Nat.choose m n = Nat.choose m r := by
              rw [← hnr, Nat.choose_symm_add, add_comm]
            rw [hch]
          · intro pq hpq hne
            have hpq_sum : pq.1 + pq.2 = n := Finset.mem_antidiagonal.mp hpq
            have hlt : pq.2 + r < m := by
              have hne2 : pq.2 ≠ n := by
                intro e
                apply hne
                exact Prod.ext (by omega) e
              omega
            rw [ih (pq.2 + r) hlt (by omega), mul_zero]
          · intro hnot
            exact False.elim (hnot (Finset.mem_antidiagonal.mpr (zero_add n)))
        · intro j _ hne
          refine Finset.sum_eq_zero fun pq hpq => ?_
          have hpq_sum : pq.1 + pq.2 = n := Finset.mem_antidiagonal.mp hpq
          have hjlt : j.val < r := by
            have := j.isLt
            have : j.val ≠ r := fun e => hne (Fin.ext e)
            omega
          have hlt : pq.2 + j.val < m := by omega
          rw [ih (pq.2 + j.val) hlt (by omega), mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      rw [hsingle] at h0
      have hch_ne : ((Nat.choose m r : ℕ) : E) ≠ 0 :=
        choose_ne_zero_of_lt_prime hp hmr (lt_of_le_of_lt hmk hkp)
      have hprod_ne : (a ⟨r, Nat.lt_succ_self r⟩).eval x₀ * ((Nat.choose m r : ℕ) : E) ≠ 0 :=
        mul_ne_zero hax hch_ne
      exact (mul_eq_zero.mp h0).resolve_left hprod_ne
  -- Now Taylor-expand `g` at `x₀`: `g = ∑ i < k + 1, C ((hasseDeriv i g).eval x₀) * (X - C x₀)^i = 0`.
  have htaylor : g = ∑ i ∈ Finset.range (k + 1),
      Polynomial.C ((Polynomial.hasseDeriv i g).eval x₀) * (Polynomial.X - Polynomial.C x₀) ^ i := by
    have hback : (Polynomial.taylor x₀ g).comp (Polynomial.X - Polynomial.C x₀) = g := by
      rw [Polynomial.taylor_apply, Polynomial.comp_assoc, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X]
    have hdeg_t : (Polynomial.taylor x₀ g).natDegree ≤ k := by
      rw [Polynomial.taylor_apply]
      calc (g.comp (Polynomial.X + Polynomial.C x₀)).natDegree
          ≤ g.natDegree * (Polynomial.X + Polynomial.C x₀).natDegree := Polynomial.natDegree_comp_le
        _ ≤ g.natDegree * 1 := by
            apply Nat.mul_le_mul_left
            simp
        _ = g.natDegree := mul_one _
        _ ≤ k := hdeg
    have hsum_t : Polynomial.taylor x₀ g =
        ∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((Polynomial.taylor x₀ g).coeff i) * Polynomial.X ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range' (Polynomial.taylor x₀ g) (k + 1) (Nat.lt_succ_of_le hdeg_t)]
      exact Finset.sum_congr rfl fun i _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
    calc g = (Polynomial.taylor x₀ g).comp (Polynomial.X - Polynomial.C x₀) := hback.symm
      _ = (∑ i ∈ Finset.range (k + 1),
            Polynomial.C ((Polynomial.taylor x₀ g).coeff i) * Polynomial.X ^ i).comp
            (Polynomial.X - Polynomial.C x₀) := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C x₀)) hsum_t
      _ = ∑ i ∈ Finset.range (k + 1),
            Polynomial.C ((Polynomial.hasseDeriv i g).eval x₀) * (Polynomial.X - Polynomial.C x₀) ^ i := by
          rw [Polynomial.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            Polynomial.taylor_coeff]
  rw [htaylor]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hall i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), map_zero, zero_mul]

/-- Base-change monotonicity of `finrank` for polynomial subspaces under any field embedding
`ι : K →+* E` (proved cleanly by Gaussian pivot extraction on `natDegree`, zero matrix imports). -/
private lemma finrank_map_le {K E : Type*} [Field K] [Field E] (ι : K →+* E)
    (V : Submodule K (Polynomial K)) [Module.Finite K V]
    (W : Submodule E (Polynomial E)) [Module.Finite E W]
    (hmap : ∀ g ∈ V, g.map ι ∈ W) :
    Module.finrank K V ≤ Module.finrank E W := by
  -- Prove by induction on `n = Module.finrank K V` that `V` contains `n` nonzero polynomials
  -- with pairwise distinct `natDegree`s.
  have hpivots : ∀ (U : Submodule K (Polynomial K)) [Module.Finite K U],
      ∃ f : Fin (Module.finrank K U) → Polynomial K,
        (∀ i, f i ∈ U) ∧ (∀ i, f i ≠ 0) ∧ Function.Injective (fun i => (f i).natDegree) := by
    intro U _
    generalize hn : Module.finrank K U = n
    induction n generalizing U with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ n ih =>
      have hne : U ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hn
        omega
      obtain ⟨p, hpU, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      -- Pick a nonzero element `q ∈ U` of MAXIMAL `natDegree`? Even simpler:
      -- pick `d` = max `natDegree` over a finite basis of `U`!
      let b := Module.finBasis K U
      let degs : Finset ℕ := Finset.univ.image fun i : Fin (Module.finrank K U) => (b i).1.natDegree
      have hdegs_ne : degs.Nonempty := by
        have hpos : 0 < Module.finrank K U := by omega
        exact ⟨(b ⟨0, hpos⟩).1.natDegree, Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, rfl⟩⟩
      let dmax : ℕ := degs.max' hdegs_ne
      have hU_le : ∀ g ∈ U, g.natDegree ≤ dmax := by
        intro g hg
        have hrep : (⟨g, hg⟩ : U) = ∑ i, b.repr ⟨g, hg⟩ i • b i := (b.sum_repr ⟨g, hg⟩).symm
        have hgeq : g = ∑ i, b.repr ⟨g, hg⟩ i • (b i).1 := by
          have h1 := congrArg Subtype.val hrep
          rw [Submodule.coe_sum] at h1
          exact h1
        rw [hgeq]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
        exact (Polynomial.natDegree_smul_le _ _).trans
          (Finset.le_max' degs _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      -- Find `q ∈ U` with `q ≠ 0` and `q.natDegree = dmax`.
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.max'_mem degs hdegs_ne)
      let q : Polynomial K := (b i₀).1
      have hqU : q ∈ U := (b i₀).2
      have hq0 : q ≠ 0 := by
        intro hz
        exact b.ne_zero i₀ (Subtype.ext hz)
      have hqdeg : q.natDegree = dmax := hi₀
      have hqcoeff : q.coeff dmax ≠ 0 := by
        rw [← hqdeg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq0
      -- Let `U' = U ⊓ ker (coeff dmax)`: strictly smaller than `U`, codimension 1.
      let coeffL : Polynomial K →ₗ[K] K := Polynomial.lcoeff K dmax
      let U' : Submodule K (Polynomial K) := U ⊓ LinearMap.ker coeffL
      have hU'_le : U' ≤ U := inf_le_left
      have hfinU' : Module.Finite K U' := Module.Finite.of_injective
        (Submodule.inclusion hU'_le) (Submodule.inclusion_injective _)
      -- Show `finrank K U' = n`.
      have hdimU' : Module.finrank K U' = n := by
        let φ : U →ₗ[K] K := coeffL.comp U.subtype
        have hsurj : LinearMap.range φ = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro c
          refine ⟨(c * (q.coeff dmax)⁻¹) • ⟨q, hqU⟩, ?_⟩
          simp only [map_smul, smul_eq_mul, φ, coeffL, LinearMap.comp_apply,
            Submodule.coe_subtype, Polynomial.lcoeff_apply]
          field_simp [hqcoeff]
        have hker : Module.finrank K (LinearMap.ker φ) = Module.finrank K U' := by
          let e : LinearMap.ker φ ≃ₗ[K] U' :=
            { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact e.finrank_eq
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        rw [hsurj, finrank_top, Module.finrank_self, hker, hn] at hrk
        omega
      -- Every nonzero `g ∈ U'` has `g.natDegree < dmax`.
      have hU'_deg : ∀ g ∈ U', g ≠ 0 → g.natDegree < dmax := by
        intro g hg hg0
        have hle := hU_le g hg.1
        have hc0 : g.coeff dmax = 0 := hg.2
        have hne_d : g.natDegree ≠ dmax := by
          intro he
          rw [← he] at hc0
          exact Polynomial.leadingCoeff_ne_zero.mpr hg0 hc0
        omega
      obtain ⟨f', hf'U, hf'0, hf'inj⟩ := @ih U' hfinU' hdimU'
      refine ⟨Fin.cons q f', ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hqU (fun j => (hf'U j).1) i
      · intro i
        refine Fin.cases hq0 (fun j => hf'0 j) i
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
          exfalso
          simp only [Fin.cons_zero, Fin.cons_succ, hqdeg] at hij
          exact (hU'_deg _ (hf'U j') (hf'0 j')).ne hij.symm
        · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
          · exfalso
            simp only [Fin.cons_zero, Fin.cons_succ, hqdeg] at hij
            exact (hU'_deg _ (hf'U i') (hf'0 i')).ne hij
          · simp only [Fin.cons_succ] at hij
            exact congrArg Fin.succ (hf'inj hij)
  obtain ⟨f, hfV, hf0, hfinj⟩ := hpivots V
  -- Map `f i` to `W`: `natDegree (f i |>.map ι) = (f i).natDegree`, so they are `E`-linearly independent!
  let g : Fin (Module.finrank K V) → W := fun i => ⟨(f i).map ι, hmap (f i) (hfV i)⟩
  have hg_deg : ∀ i, (g i).1.natDegree = (f i).natDegree := fun i =>
    Polynomial.natDegree_map_eq_of_injective ι.injective (f i)
  have hg_ne : ∀ i, (g i).1 ≠ 0 := fun i =>
    (Polynomial.map_ne_zero_iff ι.injective).mpr (hf0 i)
  have hli : LinearIndependent E g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    let supp : Finset (Fin (Module.finrank K V)) := Finset.univ.filter fun i => c i ≠ 0
    have hsupp_ne : supp.Nonempty := by
      obtain ⟨i, hi⟩ := hnot
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    -- Pick the unique `i₀ ∈ supp` maximizing `(g i).1.natDegree`.
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image supp (fun i => (g i).1.natDegree) hsupp_ne
    have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    let d₀ : ℕ := (g i₀).1.natDegree
    have hsum0 : (∑ i : Fin (Module.finrank K V), c i • (g i).1).coeff d₀ = 0 := by
      have hval : (∑ i : Fin (Module.finrank K V), c i • (g i).1) = 0 := by
        simpa using congrArg Subtype.val hc
      rw [hval, Polynomial.coeff_zero]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single i₀] at hsum0
    · rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul] at hsum0
      have hlc : (g i₀).1.coeff d₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hg_ne i₀)
      exact mul_ne_zero hci₀ hlc hsum0
    · intro j _ hne
      rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul]
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hj : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
        have hle : (g j).1.natDegree ≤ d₀ := hmax j hj
        have hne_d : (g j).1.natDegree ≠ d₀ := by
          intro he
          rw [hg_deg j, show d₀ = (f i₀).natDegree from hg_deg i₀] at he
          exact hne (hfinj he)
        have hlt : (g j).1.natDegree < d₀ := lt_of_le_of_ne hle hne_d
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simpa using hli.fintype_card_le_finrank

/-- **Theorem B1-Linear (Dimension Bound, Hasse form):**
Over any field `K` of prime characteristic `p > k`, for ANY linear Hasse-derivative ODE
`∑_{j=0}^r a_j(X) * hasseDeriv j g = 0` with `a_r ≠ 0` (ARBITRARY `deg_X`), the space of
solutions of degree `≤ k` has `Module.finrank K ≤ r`. -/
theorem finrank_homogHasseODE_le {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {r k : ℕ} (hkp : k < p) (a : Fin (r + 1) → Polynomial K)
    (har : a ⟨r, Nat.lt_succ_self r⟩ ≠ 0) :
    Module.finrank K (homogHasseODE a k) ≤ r := by
  -- Base-change to the infinite field `E = RatFunc K` of the same prime characteristic `p`.
  let E := RatFunc K
  let ι : K →+* E := algebraMap K E
  have hcharE : CharP E p := charP_of_injective_algebraMap ι.injective p
  have hinfE : Infinite E := by
    refine Infinite.of_injective (fun n : ℕ => algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ n)) ?_
    intro m n hmn
    have hpoly : (Polynomial.X : Polynomial K) ^ m = Polynomial.X ^ n :=
      (IsFractionRing.injective (Polynomial K) (RatFunc K)) hmn
    have hdeg := congrArg Polynomial.natDegree hpoly
    simpa [Polynomial.natDegree_X_pow] using hdeg
  let aE : Fin (r + 1) → Polynomial E := fun j => (a j).map ι
  have hmap : ∀ g ∈ homogHasseODE a k, g.map ι ∈ homogHasseODE aE k := by
    intro g hg
    refine ⟨?_, ?_⟩
    · change (g.map ι).natDegree ≤ k
      exact Polynomial.natDegree_map_le.trans hg.1
    · change linearHasseOp aE (g.map ι) = 0
      have hcomm : linearHasseOp aE (g.map ι) = (linearHasseOp a g).map ι := by
        simp only [linearHasseOp, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_sum,
          Polynomial.map_mul, aE, Polynomial.hasseDeriv_map]
      rw [hcomm, hg.2, Polynomial.map_zero]
  have hbase : Module.finrank K (homogHasseODE a k) ≤ Module.finrank E (homogHasseODE aE k) :=
    finrank_map_le ι (homogHasseODE a k) (homogHasseODE aE k) hmap
  -- Over the infinite field `E`, pick `x₀ : E` with `aE r |>.eval x₀ ≠ 0`.
  have harE : aE ⟨r, Nat.lt_succ_self r⟩ ≠ 0 :=
    (Polynomial.map_ne_zero_iff ι.injective).mpr har
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, (aE ⟨r, Nat.lt_succ_self r⟩).eval x₀ ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (aE ⟨r, Nat.lt_succ_self r⟩).roots.toFinset
    refine ⟨x₀, ?_⟩
    intro hev
    exact hx₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots harE).mpr hev))
  -- Define the `E`-linear jet evaluation map `Φ : homogHasseODE aE k →ₗ[E] (Fin r → E)`.
  let Φ : homogHasseODE aE k →ₗ[E] (Fin r → E) :=
    { toFun := fun g j => (Polynomial.hasseDeriv j.val g.1).eval x₀
      map_add' := fun f g => by ext j; simp
      map_smul' := fun c g => by ext j; simp }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    apply Subtype.ext
    refine eq_zero_of_hasseODE_eval_zero hp hkp hx₀ g.2.1 g.2.2 ?_
    intro j hj
    exact congrFun hg ⟨j, hj⟩
  have hfinE : Module.finrank E (homogHasseODE aE k) ≤ r := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    simpa [Module.finrank_pi] using hle
  exact hbase.trans hfinE

/-- **Theorem B1-Linear (Master Bound, Hasse form):**
For ANY inhomogeneous linear Hasse-derivative Fixed ODE
`∑_{j=0}^r a_j(X) * hasseDeriv j g + b(X) = 0` with `a_r ≠ 0` (ARBITRARY `deg_X`),
the number of degree-`≤ k` solutions agreeing with `word` on `≥ A` of `N` distinct nodes
is at most `linBound N A k r`. -/
theorem card_linearHasseODE_le {K I : Type*} [Field K] [Fintype I]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {node : I → K} (hnode : Function.Injective node) (word : I → K)
    {r k A : ℕ} (hkp : k < p) (hkA : k < A)
    (a : Fin (r + 1) → Polynomial K) (har : a ⟨r, Nat.lt_succ_self r⟩ ≠ 0)
    (b : Polynomial K) (Γ : Finset (Polynomial K))
    (hsol : ∀ g ∈ Γ, linearHasseOp a g + b = 0)
    (hdeg : ∀ g ∈ Γ, g.natDegree ≤ k)
    (hagree : ∀ g ∈ Γ, A ≤ (Finset.univ.filter fun i : I => g.eval (node i) = word i).card) :
    Γ.card ≤ linBound (Fintype.card I) A k r := by
  by_cases hne : Γ.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    refine card_agree_le_linBound hnode word hkA
      (finrank_homogHasseODE_le hp hkp a har) g₀ Γ ?_ hdeg hagree
    intro g hg
    refine ⟨(Polynomial.natDegree_sub_le g g₀).trans (max_le (hdeg g hg) (hdeg g₀ hg₀)), ?_⟩
    change linearHasseOp a (g - g₀) = 0
    rw [map_sub]
    have h1 := hsol g hg
    have h2 := hsol g₀ hg₀
    have : linearHasseOp a g = -b := eq_neg_of_add_eq_zero_left h1
    have : linearHasseOp a g₀ = -b := eq_neg_of_add_eq_zero_left h2
    simp [*]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Ordinary iterated derivative linear differential operator `g ↦ ∑_{j=0}^r a_j(X) * derivative^[j] g`. -/
def linearDerivOp {K : Type*} [Field K] {r : ℕ} (a : Fin (r + 1) → Polynomial K) :
    Polynomial K →ₗ[K] Polynomial K where
  toFun g := ∑ j : Fin (r + 1), a j * (Polynomial.derivative^[j.val] g)
  map_add' f g := by
    have hiter : ∀ n : ℕ, Polynomial.derivative^[n] (f + g) =
        Polynomial.derivative^[n] f + Polynomial.derivative^[n] g := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
    simp only [hiter, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    have hiter : ∀ n : ℕ, Polynomial.derivative^[n] (c • f) =
        c • (Polynomial.derivative^[n] f) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]
    simp only [hiter, mul_smul_comm, ← Finset.smul_sum, RingHom.id_apply]

private lemma iterate_derivative_eq_factorial_smul_hasse {K : Type*} [Field K]
    (n : ℕ) (g : Polynomial K) :
    Polynomial.derivative^[n] g = (n.factorial : K) • Polynomial.hasseDeriv n g := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_smul]
    have h1 : Polynomial.derivative (Polynomial.hasseDeriv n g) =
        Polynomial.hasseDeriv 1 (Polynomial.hasseDeriv n g) := by
      rw [Polynomial.hasseDeriv_one]
    have hcomp := LinearMap.congr_fun (Polynomial.hasseDeriv_comp 1 n (R := K)) g
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
    rw [h1, hcomp, show 1 + n = n + 1 by omega,
      show Nat.choose (n + 1) 1 = n + 1 from Nat.choose_one_right (n + 1),
      smul_comm, ← Nat.cast_smul_eq_nsmul K, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    ring

/-- **Theorem B1-Linear (Master Bound, Ordinary Derivative form):**
For ANY inhomogeneous linear Fixed ODE `∑_{j=0}^r a_j(X) * g^{(j)} + b(X) = 0` with `a_r ≠ 0`
(ARBITRARY `deg_X`) in characteristic `p > max k r`, the number of agreeing degree-`≤ k`
solutions is at most `linBound N A k r`. -/
theorem card_linearDerivODE_le {K I : Type*} [Field K] [Fintype I]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p)
    {node : I → K} (hnode : Function.Injective node) (word : I → K)
    {r k A : ℕ} (hkp : k < p) (hrp : r < p) (hkA : k < A)
    (a : Fin (r + 1) → Polynomial K) (har : a ⟨r, Nat.lt_succ_self r⟩ ≠ 0)
    (b : Polynomial K) (Γ : Finset (Polynomial K))
    (hsol : ∀ g ∈ Γ, linearDerivOp a g + b = 0)
    (hdeg : ∀ g ∈ Γ, g.natDegree ≤ k)
    (hagree : ∀ g ∈ Γ, A ≤ (Finset.univ.filter fun i : I => g.eval (node i) = word i).card) :
    Γ.card ≤ linBound (Fintype.card I) A k r := by
  let a' : Fin (r + 1) → Polynomial K := fun j => Polynomial.C (j.val.factorial : K) * a j
  have hfac_ne : (r.factorial : K) ≠ 0 := by
    intro hz
    exact not_dvd_factorial_of_lt hp hrp ((CharP.cast_eq_zero_iff K p _).mp hz)
  have har' : a' ⟨r, Nat.lt_succ_self r⟩ ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hfac_ne) har
  refine card_linearHasseODE_le hp hnode word hkp hkA a' har' b Γ ?_ hdeg hagree
  intro g hg
  have heq : linearHasseOp a' g = linearDerivOp a g := by
    simp only [linearHasseOp, linearDerivOp, LinearMap.coe_mk, AddHom.coe_mk, a']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iterate_derivative_eq_factorial_smul_hasse, Polynomial.smul_eq_C_mul]
    ring
  rw [heq]
  exact hsol g hg

/-! ### 3. Concrete KoalaBear Numerical Bounds (`decide`) -/

/-- At `71.50b` (`A = 177,987`) and ANY `h ≤ 15,091`, every Order-3 linear Fixed ODE has `≤ 22`
agreeing codewords (`<< 10^15`). -/
theorem koala7150_linBound_o3 :
    linBound 262144 177987 (131071 + 15091) 3 = 22 := by decide

/-- At `71.75b` (`A = 177,746`) and ANY `h ≤ 15,091`, every Order-3 linear Fixed ODE has `≤ 25`
agreeing codewords (`<< 10^15`). -/
theorem koala7175_linBound_o3 :
    linBound 262144 177746 (131071 + 15091) 3 = 25 := by decide

/-- At `72.00b` (`A = 177,505`) and ANY `h ≤ 15,091`, every Order-3 linear Fixed ODE has `≤ 25`
and every Order-4 linear Fixed ODE has `≤ 68` agreeing codewords (`<< 10^15`). -/
theorem koala7200_linBound_o3_o4 :
    linBound 262144 177505 (131071 + 15091) 3 = 25 ∧
    linBound 262144 177505 (131071 + 15091) 4 = 68 := by decide

end Order3.O3LinearFixed
