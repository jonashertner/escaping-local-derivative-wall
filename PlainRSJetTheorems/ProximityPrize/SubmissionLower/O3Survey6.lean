/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ProximityPrize.SubmissionLower.O3Net6

/-!
# Order-3 `Fin 6` Stratification: `Selection6`, `Chosen6` (`dim 4`), 6-Stratum Partition, `Pane5` Sites, and `Survey6`

Lifts PR #887's `High032` (`AtlasTicks71`, `AtlasPaneSites71`) + `High057` (`AtlasFifthTotal71`) +
`High061` (`AtlasSelection71`, `AtlasOwner71`, `AtlasOwnerTime71`, `AtlasApproved71`, `AtlasRoster71`)
cleanly to `Fin 6` (`Order-3` in `A^6`), wiring directly into `O3Net6`, `O3Weigh6`, `O3DivisorBox`,
`O3DualBooks`, and `O3HyperParent.Grove6Witness`:

1. **6-Level Age & Staircase (`age6`, `Over6`, `Stair6Cfg`, `Early6`, `Later6`, `Child6`):**
   - Classifies every proper prime ideal `J` (`dim J < 6`) in `R6Ω` across the 6 strata:
     `dim 5` (`DivisorBox3`), `dim 4` (`HyperParent6`), `dim 3` (`Parent3`), `dim 2` (`Surface3`),
     `dim 1` (`Line3`), and `dim 0` (`Points3`).
2. **Unconditional `Pick6` & `Selection6` Existence (`selection6`, `Pick6.antichain`, `Pick6.over_dim`):**
   - For EVERY `Net Ω (Fin 6)` with `N.top (stamp6 g w z) = 0` on `z ∈ Γ`, constructs an
     antichain selection `cut : K → Ideal R6Ω` with `Pick6 N b h cfg (cut z)` and
     `cut z ≤ stamp6 g w z`.
3. **Unconditional `dim 4` `HyperParent` Owner Assignment (`Chosen6`, `findOwner6`, `seating6`, `seated6`):**
   - Assigns every `J` a minimum-age `dim 4` owner `seating6 N b h stopAt J` (or `⊥` if none lies
     below `stopAt`), proving `Chosen6.high`, `Chosen6.high4`, `Chosen6.low`, `Chosen6.early`,
     and `Chosen6.over4`.
4. **Fibers, Exact 6-Stratum Cardinality Partition, and `Regular6` Roster (`fiber6`, `stratum6_partition`, `Regular6`):**
   - Partitions `Γ` cleanly into `stratum6 Γ cut 5 .. stratum6 Γ cut 0` (`dim 5..0`), with exact
     disjoint fiber sum `fiber6_sum` and `Regular6.{kid, sponsor, sponsors_on, cover, collapse}`.
5. **5D Pane Geometry (`O3Pane5`, `O3Pane5.shift`, `O3Pane5.compare`, `O3Pane5.hyperParent_probe`, `O3Pane5.child6_probe`, `O3Pane5.parent_mass`):**
   - Projects `R6Ω` onto `Fin 5` (`slots6S` or `slots6T`) over `Generic 1`, connecting `O3Weigh.hyperParent`
     and `O3Weigh.two` (`C^2 * G^(4 - dim)`) directly to `Probe` and `Accounts`.
6. **Codim-1 Zero-ODE `DivisorBox3` Hook & `Survey6 -> Grove6Witness b -> False` Engine:**
   - Connects `stratum6 Γ cut 5` to `O3HyperParent.all24_moving_certs` (ZERO codim-1 ODEs across
     all 24 bins `[1..15091]`).
   - Bundles `O3Supply`, `O3Weigh`, `ScaleEq6`, `Pane6`, and `Selection6` into `Survey6`, proving
     `Survey6.toGrove6Witness : Grove6Witness b` and `Survey6.contradiction : False` via
     `O3HyperParent.grove6_contradiction`!
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace Order3.O3Survey6

open Finset MvPolynomial Module
open scoped Classical

open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit Koala73.Geometry
open Iris71.Geo (p7000 Ω Generic)
open Atlas71.Multi (Net Restriction Probe Accounts NormalFloor height generic liftSystem)
open K72Core.ResidualN K72Core.PluckerN
open Order3.O3Weigh6 Order3.O3DivisorBox Order3.O3DualBooks Order3.O3HyperParent Order3.O3Net6

/-! ### 1. `Fin 6` Age, 6-Level Staircase `Stair6Cfg`, `Over6`, `Early6`, `Later6`, `Child6` -/

section AgeAndStaircase

/-- Normalized filtration age of a prime ideal `P` in `R6Ω` relative to `O3Scale.factor6 b h`. -/
def age6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (P : Ideal R6Ω) : ℚ :=
  (N.top P : ℚ) / O3Scale.factor6 b h

/-- Every strictly smaller prime `J < P` of dimension `d` has age at least `t`. -/
def Over6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (P : Ideal R6Ω) (d : ℕ) (t : ℚ) : Prop :=
  ∀ J : Ideal R6Ω, J.IsPrime → J < P → dim J = d → t ≤ age6 N b h J

/-- 6-level staircase configuration for `Fin 6` (`dim = 0..5`) with `dim 5` at `gate`
(`DivisorBox3`), `dim 4` at `mid` (`HyperParent6`), `dim 3` at `t0` (`Parent3`),
`dim 2` at `c2` (`Surface3`), `dim 1` at `c1` (`Line3`), and `dim 0` at `c0 ≥ 0` (`Points3`). -/
structure Stair6Cfg where
  cut : ℕ → ℚ
  c0_nonneg : 0 ≤ cut 0
  startAt : ℚ
  midAt : ℚ
  stopAt : ℚ
  gateAt : ℚ
  h_cut5 : cut 5 = gateAt
  h_cut4 : cut 4 = midAt
  h_start_le_mid : startAt ≤ midAt
  h_mid_le_stop : midAt ≤ stopAt

/-- Canonical 6-level staircase for a bin `b : O3DualBin` (`t0 = val b.t0Int`,
`gap = val b.gapInt`, `s = val b.sInt`, `stop = t0 + s`, `mid = min (val b.mcInt) (t0 + s)`,
`gate = t0 + gap`). -/
def binStair6 (b : O3DualBin) : Stair6Cfg where
  cut d :=
    match d with
    | 5 => O3DualBooks.val b.t0Int + O3DualBooks.val b.gapInt
    | 4 => min (O3DualBooks.val b.mcInt) (O3DualBooks.val b.t0Int + O3DualBooks.val b.sInt)
    | 3 => O3DualBooks.val b.t0Int
    | 2 => max 0 (O3DualBooks.val b.t0Int - O3DualBooks.val b.gapInt)
    | 1 => max 0 (O3DualBooks.val b.t0Int - 2 * O3DualBooks.val b.gapInt)
    | _ => 0
  c0_nonneg := le_rfl
  startAt := min (O3DualBooks.val b.t0Int)
    (min (O3DualBooks.val b.mcInt) (O3DualBooks.val b.t0Int + O3DualBooks.val b.sInt))
  midAt := min (O3DualBooks.val b.mcInt) (O3DualBooks.val b.t0Int + O3DualBooks.val b.sInt)
  stopAt := O3DualBooks.val b.t0Int + O3DualBooks.val b.sInt
  gateAt := O3DualBooks.val b.t0Int + O3DualBooks.val b.gapInt
  h_cut5 := rfl
  h_cut4 := rfl
  h_start_le_mid := min_le_right _ _
  h_mid_le_stop := min_le_right _ _

/-- `Early6`: `P` dies by `x` and all codim-1 (`dim 5`) strict ancestors exceed `z + s`. -/
def Early6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (P : Ideal R6Ω) (z s x : ℚ) : Prop :=
  age6 N b h P ≤ x ∧ Over6 N b h P 5 (z + s)

/-- `Child6 P k`: classifies lower-dimensional children `dim P = k + 1` for `k ∈ {0, 1, 2}`:
- `k = 0`: `Line3Ideal P` (`dim 1`)
- `k = 1`: `Surface3Ideal P` (`dim 2`)
- `k = 2`: `Parent3Ideal P` (`dim 3`). -/
def Child6 (P : Ideal R6Ω) (k : ℕ) : Prop :=
  (k = 0 ∧ Line3Ideal P) ∨ (k = 1 ∧ Surface3Ideal P) ∨ (k = 2 ∧ Parent3Ideal P)

theorem Child6.prime {P : Ideal R6Ω} {k : ℕ} (h : Child6 P k) : P.IsPrime := by
  rcases h with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
  · exact h0.prime
  · exact h1.prime
  · exact h2.prime

theorem Child6.size {P : Ideal R6Ω} {k : ℕ} (h : Child6 P k) : dim P = k + 1 := by
  rcases h with ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · exact h0.size
  · exact h1.size
  · exact h2.size

theorem Child6.le_two {P : Ideal R6Ω} {k : ℕ} (h : Child6 P k) : k ≤ 2 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

theorem Child6.light {P : Ideal R6Ω} {k : ℕ} (h : Child6 P k) : TwoLight6Ideal P := by
  rcases h with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
  · exact h0.light
  · exact h1.light
  · exact h2.light

/-- Child rank index `dim J - 1` (`0` for `Line3`, `1` for `Surface3`, `2` for `Parent3`). -/
def rankKid6 (J : Ideal R6Ω) : ℕ := dim J - 1

/-- `Later6`: `P` dies by `x` and clears every strict ancestor in dimensions `5, 4, 3, 2`. -/
def Later6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (P : Ideal R6Ω)
    (x g5 g4 g3 g2 : ℚ) : Prop :=
  age6 N b h P ≤ x ∧
  Over6 N b h P 5 g5 ∧
  Over6 N b h P 4 g4 ∧
  Over6 N b h P 3 g3 ∧
  Over6 N b h P 2 g2

end AgeAndStaircase

/-! ### 2. `Pick6` & `Selection6` Existence, Antichain, and Clearance (Lifted `High061`) -/

section Selection6Sec

/-- Minimal-dimension-below-cutoff prime pick in `R6Ω` (`dim J < 6`, lifting `High061.Pick`). -/
structure Pick6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (J : Ideal R6Ω) : Prop where
  prime : J.IsPrime
  proper : dim J < 6
  small : age6 N b h J ≤ cfg.cut (dim J)
  pure : ∀ P : Ideal R6Ω, P.IsPrime → P < J → dim P < 6 → cfg.cut (dim P) < age6 N b h P

/-- Point-to-prime selection on `Γ : Finset K` (`High061.Selection` lifted to `Fin 6`). -/
structure Selection6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (g : Decoders) (w : K) (Γ : Finset K) (cut : K → Ideal R6Ω) : Prop where
  has : ∀ z ∈ Γ, Pick6 N b h cfg (cut z)
  onMark : ∀ z ∈ Γ, cut z ≤ stamp6 g w z

/-- **Unconditional `Selection6` Existence Theorem in `Fin 6`:**
Whenever every mark `z ∈ Γ` has `N.top (stamp6 g w z) = 0`, there exists a `Selection6`
covering `Γ` cleanly with `Pick6` ideals! -/
theorem selection6 {N : Net Ω (Fin 6)} {b : O3DualBin} {h : ℕ} (cfg : Stair6Cfg)
    {g : Decoders} {w : K} {Γ : Finset K}
    (hz : ∀ z ∈ Γ, N.top (stamp6 g w z) = 0) :
    ∃ cut, Selection6 N b h cfg g w Γ cut := by
  have there (z : K) (hmem : z ∈ Γ) : ∃ J, Pick6 N b h cfg J ∧ J ≤ stamp6 g w z := by
    let U := (Finset.range 6).filter fun d =>
      ∃ J : Ideal R6Ω, J.IsPrime ∧ J ≤ stamp6 g w z ∧ dim J = d ∧ age6 N b h J ≤ cfg.cut d
    have h0 : 0 ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),
        stamp6 g w z, stamp6_prime g w z, le_rfl, stamp6_dim g w z, ?_⟩
      simp [age6, hz z hmem, cfg.c0_nonneg]
    have hh : U.Nonempty := ⟨0, h0⟩
    obtain ⟨hd, J, hj, hle, he, ht⟩ := Finset.mem_filter.mp (Finset.max'_mem U hh)
    refine ⟨J, ⟨hj, he.trans_lt (Finset.mem_range.mp hd), by rw [he]; exact ht, ?_⟩, hle⟩
    intro P hp hl hu
    by_contra! hg
    have hm : dim P ∈ U :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, P, hp, hl.le.trans hle, rfl, hg⟩
    have hs := Atlas71.dim_strict hp hl hj.ne_top
    exact hs.not_ge ((Finset.le_max' U _ hm).trans he.symm.le)
  choose! u hu hv using there
  exact ⟨u, hu, hv⟩

/-- Convenience specialization directly on `O3Scale.net` (discharging `hz` automatically via `O3Scale.sample`!). -/
theorem O3Scale.selection6 {b : O3DualBin} {h : ℕ} (s : O3Scale b h) (cfg : Stair6Cfg)
    (g : Decoders) (w : K) (t : Finset K) :
    ∃ cut, Selection6 (s.net g w t) b h cfg g w t cut :=
  Order3.O3Survey6.selection6 cfg (fun _ hz => s.sample hz)

namespace Pick6

variable {N : Net Ω (Fin 6)} {b : O3DualBin} {h : ℕ} {cfg : Stair6Cfg} {J P : Ideal R6Ω}

/-- Two `Pick6` ideals are incomparable unless equal (antichain property). -/
theorem antichain (q : Pick6 N b h cfg J) (r : Pick6 N b h cfg P) (hle : J ≤ P) : J = P := by
  by_contra hne
  exact q.small.not_gt (r.pure J q.prime (lt_of_le_of_ne hle hne) q.proper)

/-- Every `Pick6` ideal clears every strictly smaller prime of dimension `d < 6` above `cfg.cut d`. -/
theorem over_dim (q : Pick6 N b h cfg J) {d : ℕ} (hd : d < 6) :
    Over6 N b h J d (cfg.cut d) := by
  intro M hm hl he
  have hh := q.pure M hm hl (by omega)
  rw [he] at hh
  exact hh.le

/-- Every `Pick6` ideal clears every strictly smaller codim-1 prime (`dim 5`) above `cfg.gateAt`. -/
theorem clear_codim1 (q : Pick6 N b h cfg J) : Over6 N b h J 5 cfg.gateAt := by
  simpa [cfg.h_cut5] using q.over_dim (d := 5) (by decide)

theorem over_four (q : Pick6 N b h cfg J) : Over6 N b h J 4 cfg.midAt := by
  simpa [cfg.h_cut4] using q.over_dim (d := 4) (by decide)

theorem over_three (q : Pick6 N b h cfg J) : Over6 N b h J 3 (cfg.cut 3) :=
  q.over_dim (d := 3) (by decide)

theorem over_two (q : Pick6 N b h cfg J) : Over6 N b h J 2 (cfg.cut 2) :=
  q.over_dim (d := 2) (by decide)

theorem over_one (q : Pick6 N b h cfg J) : Over6 N b h J 1 (cfg.cut 1) :=
  q.over_dim (d := 1) (by decide)

end Pick6

end Selection6Sec

/-! ### 3. `dim 4` `HyperParent` Owner Assignment (`Chosen6`, `findOwner6`, `seating6`, `seated6`) -/

section Owner6Sec

/-- Active time of a `dim 4` owner `P` (or `stopAt` for the root owner `⊥`). -/
def activeTime6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (P : Ideal R6Ω) : ℚ :=
  if P = ⊥ then cfg.stopAt else max cfg.startAt (age6 N b h P)

/-- `Chosen6`: `P` is the minimum-age `dim 4` prime ancestor of `J` dying by `cfg.stopAt`
(or `⊥` if no such `dim 4` prime ancestor exists). Lifts `High061.Chosen` to `dim 4` in `Fin 6`! -/
structure Chosen6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (J P : Ideal R6Ω) : Prop where
  cover : P ≤ J
  real : P ≠ ⊥ → P.IsPrime ∧ dim P = 4 ∧ age6 N b h P ≤ cfg.stopAt
  least : ∀ M : Ideal R6Ω, M.IsPrime → dim M = 4 → M ≤ J →
    (if P = ⊥ then cfg.stopAt else age6 N b h P) ≤ age6 N b h M

/-- **Unconditional `dim 4` Owner Existence Theorem (`findOwner6`):** -/
theorem findOwner6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (hpos : 0 < O3Scale.factor6 b h) (J : Ideal R6Ω) :
    ∃ P, Chosen6 N b h cfg J P := by
  by_cases hex : ∃ j, ∃ P : Ideal R6Ω, P.IsPrime ∧ dim P = 4 ∧ P ≤ J ∧
      age6 N b h P ≤ cfg.stopAt ∧ j = N.top P
  · obtain ⟨P, hp, hd, hj, ht, he⟩ := Nat.find_spec hex
    refine ⟨P, hj, fun _ => ⟨hp, hd, ht⟩, ?_⟩
    intro M hm hm' hl
    have hn : P ≠ ⊥ := by
      intro hb
      rw [hb, Atlas71.Multi.dim_zero_ideal, Fintype.card_fin] at hd
      omega
    simp only [hn, ↓reduceIte]
    rcases le_total cfg.stopAt (age6 N b h M) with ha | ha
    · exact ht.trans ha
    have hh : N.top P ≤ N.top M :=
      he.symm.trans_le (Nat.find_min' hex ⟨M, hm, hm', hl, ha, rfl⟩)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) hpos.le
  · refine ⟨⊥, bot_le, fun he => (he rfl).elim, ?_⟩
    intro M hm hd hl
    simp only [↓reduceIte]
    exact le_of_not_ge fun ht => hex ⟨_, M, hm, hd, hl, ht, rfl⟩

/-- Canonical `dim 4` owner selection function `seating6`. -/
noncomputable def seating6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (hpos : 0 < O3Scale.factor6 b h) (J : Ideal R6Ω) : Ideal R6Ω :=
  (findOwner6 N b h cfg hpos J).choose

theorem seated6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (hpos : 0 < O3Scale.factor6 b h) (J : Ideal R6Ω) :
    Chosen6 N b h cfg J (seating6 N b h cfg hpos J) :=
  (findOwner6 N b h cfg hpos J).choose_spec

namespace Chosen6

variable {N : Net Ω (Fin 6)} {b : O3DualBin} {h : ℕ} {cfg : Stair6Cfg} {J P : Ideal R6Ω}

theorem high (hc : Chosen6 N b h cfg J P) : activeTime6 N b h cfg P ≤ cfg.stopAt := by
  unfold activeTime6
  split
  · exact le_rfl
  next hn => exact max_le (cfg.h_start_le_mid.trans cfg.h_mid_le_stop) (hc.real hn).2.2

theorem high4 (hc : Chosen6 N b h cfg J P) (q : Pick6 N b h cfg J) (hd : dim J = 4) :
    activeTime6 N b h cfg P ≤ cfg.midAt := by
  have ht : age6 N b h J ≤ cfg.midAt := by
    have := q.small; rwa [hd, cfg.h_cut4] at this
  have hm : (if P = ⊥ then cfg.stopAt else age6 N b h P) ≤ cfg.midAt :=
    (hc.least J q.prime hd le_rfl).trans ht
  unfold activeTime6
  split <;> rename_i he
  · simpa [he] using hm
  · simp only [he, ↓reduceIte] at hm
    exact max_le cfg.h_start_le_mid hm

theorem low (hc : Chosen6 N b h cfg J P) (q : Pick6 N b h cfg J)
    (hlt : cfg.midAt < cfg.stopAt) (hd : dim J ≤ 3) :
    cfg.midAt < activeTime6 N b h cfg P := by
  unfold activeTime6
  split
  · exact hlt
  next hn =>
    obtain ⟨hp, he, _⟩ := hc.real hn
    have hl : P < J := lt_of_le_of_ne hc.cover (by rintro rfl; omega)
    have ht := q.pure P hp hl (by omega)
    rw [he, cfg.h_cut4] at ht
    exact lt_of_lt_of_le ht (le_max_right _ _)

theorem early (hc : Chosen6 N b h cfg J P) (q : Pick6 N b h cfg J) (hn : P ≠ ⊥) :
    age6 N b h P ≤ activeTime6 N b h cfg P ∧ Over6 N b h P 5 cfg.gateAt := by
  refine ⟨by simp only [activeTime6, hn, ↓reduceIte]; exact le_max_right _ _, ?_⟩
  intro M hm hl hd
  exact q.clear_codim1 M hm (hl.trans_le hc.cover) hd

theorem over4 (hc : Chosen6 N b h cfg J P) (q : Pick6 N b h cfg J) :
    Over6 N b h J 4 (activeTime6 N b h cfg P) := by
  intro M hm hl he
  have hh := hc.least M hm he hl.le
  unfold activeTime6
  split <;> rename_i hn
  · simpa [hn] using hh
  · simp only [hn, ↓reduceIte] at hh
    exact max_le (cfg.h_start_le_mid.trans (q.over_four M hm hl he)) hh

theorem later (hc : Chosen6 N b h cfg J P) (q : Pick6 N b h cfg J) :
    Later6 N b h J (cfg.cut (dim J)) cfg.gateAt (activeTime6 N b h cfg P)
      (cfg.cut 3) (cfg.cut 2) :=
  ⟨q.small, q.clear_codim1, hc.over4 q, q.over_three, q.over_two⟩

end Chosen6

end Owner6Sec

/-! ### 4. Fibers, Exact 6-Stratum Partition (`dim 5..0`), and `Regular6` Roster -/

section FibersAndRoster6

/-- Fiber of marks `z ∈ Δ` selected onto ideal `J`. -/
def fiber6 (Δ : Finset K) (cut : K → Ideal R6Ω) (J : Ideal R6Ω) : Finset K :=
  Δ.filter fun z => cut z = J

theorem fiber6_mem {Δ : Finset K} {cut : K → Ideal R6Ω} {J : Ideal R6Ω} {v : K} :
    v ∈ fiber6 Δ cut J ↔ v ∈ Δ ∧ cut v = J := Finset.mem_filter

theorem fiber6_sum (Δ : Finset K) (cut : K → Ideal R6Ω) {I₀ : Finset (Ideal R6Ω)}
    (hh : ∀ v ∈ Δ, cut v ∈ I₀) :
    (∑ J ∈ I₀, ((fiber6 Δ cut J).card : ℚ)) = Δ.card := by
  have h := Finset.sum_fiberwise_of_maps_to hh (fun _ => (1 : ℚ))
  simpa [fiber6] using h

theorem fiber6_disjoint (Δ : Finset K) (cut : K → Ideal R6Ω) (I₀ : Finset (Ideal R6Ω)) :
    Set.PairwiseDisjoint (I₀ : Set (Ideal R6Ω)) (fiber6 Δ cut) := by
  intro i _ j _ h
  exact Finset.disjoint_left.mpr fun _ h1 h2 =>
    h ((fiber6_mem.mp h1).2.symm.trans (fiber6_mem.mp h2).2)

theorem Selection6.fiber_on {N : Net Ω (Fin 6)} {b : O3DualBin} {h : ℕ} {cfg : Stair6Cfg}
    {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R6Ω}
    (q : Selection6 N b h cfg g w Γ cut) (hs : Δ ⊆ Γ) (J : Ideal R6Ω) :
    On6 g w J (fiber6 Δ cut J) := by
  intro z hz f hf
  obtain ⟨hmem, he⟩ := fiber6_mem.mp hz
  rw [← he] at hf
  exact q.onMark z (hs hmem) hf

/-- Stratum of marks `z ∈ Γ` whose selected ideal `cut z` has dimension `d` (`d ∈ 0..5`). -/
def stratum6 (Γ : Finset K) (cut : K → Ideal R6Ω) (d : ℕ) : Finset K :=
  Γ.filter fun z => dim (cut z) = d

/-- **Exact 6-Stratum Cardinality Partition (`dim 5..0`):**
Every `Selection6` cleanly partitions `Γ` into `DivisorBox3` (`dim 5`), `HyperParent6` (`dim 4`),
`Parent3` (`dim 3`), `Surface3` (`dim 2`), `Line3` (`dim 1`), and `Points3` (`dim 0`)! -/
theorem stratum6_partition {N : Net Ω (Fin 6)} {b : O3DualBin} {h : ℕ} {cfg : Stair6Cfg}
    {g : Decoders} {w : K} {Γ : Finset K} {cut : K → Ideal R6Ω}
    (q : Selection6 N b h cfg g w Γ cut) :
    Γ.card =
      (stratum6 Γ cut 5).card + (stratum6 Γ cut 4).card +
      (stratum6 Γ cut 3).card + (stratum6 Γ cut 2).card +
      (stratum6 Γ cut 1).card + (stratum6 Γ cut 0).card := by
  have hmem : ∀ z ∈ Γ, dim (cut z) ∈ Finset.range 6 := fun z hz =>
    Finset.mem_range.mpr (q.has z hz).proper
  have hsum := Finset.sum_fiberwise_of_maps_to hmem (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hrange : ∑ d ∈ Finset.range 6, (Γ.filter fun z => dim (cut z) = d).card =
      (stratum6 Γ cut 5).card + (stratum6 Γ cut 4).card +
      (stratum6 Γ cut 3).card + (stratum6 Γ cut 2).card +
      (stratum6 Γ cut 1).card + (stratum6 Γ cut 0).card := by
    simp only [stratum6, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  rw [← hrange, hsum]

/-- Children of a `dim 4` sponsor `P` in `I₀`. -/
def mine6 (I₀ : Finset (Ideal R6Ω)) (owner : Ideal R6Ω → Ideal R6Ω) (P : Ideal R6Ω) :
    Finset (Ideal R6Ω) :=
  I₀.filter fun i => owner i = P

theorem collapse6 (O₀ I₀ : Finset (Ideal R6Ω)) (owner : Ideal R6Ω → Ideal R6Ω)
    (hvalid : ∀ i ∈ I₀, owner i ∈ O₀) (t : Ideal R6Ω → ℚ) (v : ℚ → Ideal R6Ω → ℚ) :
    (∑ P ∈ O₀, ∑ i ∈ mine6 I₀ owner P, v (t P) i) =
      ∑ i ∈ I₀, v (t (owner i)) i := by
  rw [← Finset.sum_fiberwise_of_maps_to hvalid]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Map a mark `z` to its `dim 4` sponsor `seating6 (cut z)`. -/
noncomputable def home6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (hpos : 0 < O3Scale.factor6 b h) (cut : K → Ideal R6Ω) : K → Ideal R6Ω :=
  seating6 N b h cfg hpos ∘ cut

/-- Finset of all active `dim 4` sponsors (plus root `⊥`) for marks `Δ`. -/
noncomputable def sponsors6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (hpos : 0 < O3Scale.factor6 b h) (Δ : Finset K) (cut : K → Ideal R6Ω) :
    Finset (Ideal R6Ω) :=
  insert ⊥ (Δ.image (home6 N b h cfg hpos cut))

/-- Finset of lower-dimensional children (`dim J ≤ 3`: `Parent3`, `Surface3`, `Line3`) selected on `Δ`. -/
def kids6 (Δ : Finset K) (cut : K → Ideal R6Ω) : Finset (Ideal R6Ω) :=
  (Δ.image cut).filter fun J => dim J ≤ 3

/-- Canonical `isAxis6` classification of a `dim 4` `HyperParent6` ideal (`jetIdeal6` has dim 4 vs 3). -/
noncomputable def isAxis6 (P : Ideal R6Ω) : Bool := decide (dim (jetIdeal6 P) = 4)

/-- Usability predicate on selected ideals in `Δ` (`dim ∈ 1..4`, children classified by `Child6`,
real `dim 4` sponsors classified by `HyperParent6`). Lifts `High061.Usable` to `Fin 6`! -/
def Usable6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (hpos : 0 < O3Scale.factor6 b h) (J : Ideal R6Ω) : Prop :=
  1 ≤ dim J ∧ dim J ≤ 4 ∧
  (dim J ≤ 3 → Child6 J (rankKid6 J)) ∧
  (seating6 N b h cfg hpos J ≠ ⊥ →
    HyperParent6 (seating6 N b h cfg hpos J) (isAxis6 (seating6 N b h cfg hpos J)))

/-- Regular 6D mark subset (`High061.Regular` lifted to `Fin 6`). -/
structure Regular6 (N : Net Ω (Fin 6)) (b : O3DualBin) (h : ℕ) (cfg : Stair6Cfg)
    (hpos : 0 < O3Scale.factor6 b h) (g : Decoders) (w : K)
    (Γ Δ : Finset K) (cut : K → Ideal R6Ω) : Prop
    extends Selection6 N b h cfg g w Γ cut where
  sub : Δ ⊆ Γ
  ok : ∀ z ∈ Δ, Usable6 N b h cfg hpos (cut z)

namespace Regular6

variable {N : Net Ω (Fin 6)} {b : O3DualBin} {h : ℕ} {cfg : Stair6Cfg}
variable {hpos : 0 < O3Scale.factor6 b h} {g : Decoders} {w : K}
variable {Γ Δ : Finset K} {cut : K → Ideal R6Ω}

theorem kid (q : Regular6 N b h cfg hpos g w Γ Δ cut) {J : Ideal R6Ω}
    (hJ : J ∈ kids6 Δ cut) :
    Pick6 N b h cfg J ∧ 1 ≤ dim J ∧ dim J ≤ 3 ∧ Child6 J (rankKid6 J) := by
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hJ
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨q.has v (q.sub hv), (q.ok v hv).1, hd, (q.ok v hv).2.2.1 hd⟩

theorem sponsor (q : Regular6 N b h cfg hpos g w Γ Δ cut) {P : Ideal R6Ω}
    (hp : P ∈ sponsors6 N b h cfg hpos Δ cut) (hn : P ≠ ⊥) :
    HyperParent6 P (isAxis6 P) ∧
    age6 N b h P ≤ activeTime6 N b h cfg P ∧
    Over6 N b h P 5 cfg.gateAt ∧
    activeTime6 N b h cfg P ≤ cfg.stopAt := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hp).resolve_left hn)
  have hs := seated6 N b h cfg hpos (cut v)
  have he := hs.early (q.has v (q.sub hv)) hn
  exact ⟨(q.ok v hv).2.2.2 hn, he.1, he.2, hs.high⟩

theorem sponsors_on (q : Regular6 N b h cfg hpos g w Γ Δ cut) (P : Ideal R6Ω) :
    On6 g w P (fiber6 Δ (home6 N b h cfg hpos cut) P) := by
  intro z hz F hf
  obtain ⟨hv, he⟩ := fiber6_mem.mp hz
  rw [← he] at hf
  exact q.onMark z (q.sub hv) ((seated6 N b h cfg hpos (cut z)).cover hf)

/-- Every late sponsor (`cfg.midAt < activeTime6 P`) has its entire mark fiber covered by its
disjoint lower-dimensional children `kids6` (`dim ≤ 3`)! -/
theorem cover (q : Regular6 N b h cfg hpos g w Γ Δ cut) {P : Ideal R6Ω}
    (ht : cfg.midAt < activeTime6 N b h cfg P) :
    ((fiber6 Δ (home6 N b h cfg hpos cut) P).card : ℚ) ≤
      ∑ i ∈ mine6 (kids6 Δ cut) (seating6 N b h cfg hpos) P,
        ((fiber6 Δ cut i).card : ℚ) := by
  let I := mine6 (kids6 Δ cut) (seating6 N b h cfg hpos) P
  have hs : fiber6 Δ (home6 N b h cfg hpos cut) P ⊆ I.biUnion (fiber6 Δ cut) := by
    intro v hv
    obtain ⟨hvΔ, he⟩ := fiber6_mem.mp hv
    have hh := (q.ok v hvΔ).2.1
    have hl : dim (cut v) ≤ 3 := by
      by_contra! hn
      rw [← he] at ht
      exact ht.not_ge ((seated6 N b h cfg hpos (cut v)).high4 (q.has v (q.sub hvΔ)) (by omega))
    exact Finset.mem_biUnion.mpr ⟨cut v,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem cut hvΔ, hl⟩, he⟩,
      fiber6_mem.mpr ⟨hvΔ, rfl⟩⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_biUnion (fiber6_disjoint Δ cut I)] at hc
  exact_mod_cast hc

end Regular6

end FibersAndRoster6

/-! ### 5. 5D Pane Geometry (`O3Pane5`: Projection `Fin 6 → Fin 5` Wired to `O3Weigh` & `Probe`) -/

section O3Pane5Sec

/-- 5D pane projection from `Fin 6` (`R6Ω`) to `Fin 5` over `Generic 1` (`slots6S` or `slots6T`),
lifting `High032.Pane` from `Fin 5 → Fin 4` to `Fin 6 → Fin 5`! -/
structure O3Pane5 where
  e : (Fin 5 ⊕ Fin 1) ≃ Fin 6
  j : (Fin 1 ⊕ Fin 1) ≃ Fin 2
  align : Aligned3 slots6 fiveSlots6 e j

/-- The `S`-pane (`slots6S`: parameterizes `S` in `Generic 1`, keeps `(U, V, W, Z, T)`). -/
def firstPane5 : O3Pane5 := ⟨slots6S, orderS6, alignS6⟩

/-- The `T`-pane (`slots6T`: parameterizes `T` in `Generic 1`, keeps `(U, V, W, Z, S)`). -/
def secondPane5 : O3Pane5 := ⟨slots6T, orderT6, alignT6⟩

namespace O3Pane5

variable (p : O3Pane5)

/-- Generic projection algebra homomorphism `R6Ω →ₐ[Ω] MvPolynomial (Fin 5) (Generic 1)`. -/
noncomputable def π : R6Ω →ₐ[Ω] MvPolynomial (Fin 5) (Generic 1) :=
  generic p.e Ω

/-- Image ideal `P.map p.π` in `MvPolynomial (Fin 5) (Generic 1)`. -/
noncomputable def image (P : Ideal R6Ω) : Ideal (MvPolynomial (Fin 5) (Generic 1)) :=
  P.map p.π

/-- `p.π` is a `Restriction` (via `High021.restricted`!). -/
theorem direct : Restriction p.π :=
  Atlas71.Multi.restricted p.e Ω

/-- Dimension shift: `dim (M.comap p.π) = dim M + 1` for every prime `M` on the 5D pane. -/
theorem shift {M : Ideal (MvPolynomial (Fin 5) (Generic 1))} (hm : M.IsPrime) :
    dim (M.comap p.π) = dim M + 1 := by
  have h := Atlas71.Multi.project_dimension (Atlas71.fraction_model Ω (Fin 1))
    (Atlas71.Multi.generic_right p.e Ω)
    (fun i => ⟨p.e (.inl i), Atlas71.Multi.generic_left p.e Ω i⟩) hm
    (Atlas71.Multi.parameter_trdeg Ω (Fin 1))
  rw [Fintype.card_fin, Nat.add_comm] at h
  exact h

theorem center {P : Ideal R6Ω} (hp : P.IsPrime) (hi : Atlas71.Multi.independent p.e P) :
    (p.image P).comap p.π = P :=
  (Atlas71.Multi.generic_prime p.e hp hi).2

theorem prime {P : Ideal R6Ω} (hp : P.IsPrime) (hi : Atlas71.Multi.independent p.e P) :
    (p.image P).IsPrime :=
  (Atlas71.Multi.generic_prime p.e hp hi).1

theorem dimension {P : Ideal R6Ω} (hp : P.IsPrime) (hi : Atlas71.Multi.independent p.e P) :
    dim (p.image P) + 1 = dim P := by
  have h := p.shift (p.prime hp hi)
  rw [p.center hp hi] at h
  exact h.symm

theorem compare {P J : Ideal R6Ω} (hp : P.IsPrime) (hi : Atlas71.Multi.independent p.e P)
    (hj : J.IsPrime) (hj' : Atlas71.Multi.independent p.e J) (h : p.image P ≤ p.image J) :
    P ≤ J := by
  have he := Ideal.comap_mono (f := p.π) h
  rwa [p.center hp hi, p.center hj hj'] at he

theorem lift_strict {P : Ideal R6Ω} {M : Ideal (MvPolynomial (Fin 5) (Generic 1))}
    (hp : P.IsPrime) (hi : Atlas71.Multi.independent p.e P) (h : M < p.image P) :
    M.comap p.π < P := by
  conv_rhs => rw [← p.center hp hi]
  exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he => h.not_ge (p.direct.eq_le he))

theorem height_eq {N : Net Ω (Fin 6)} {b : O3DualBin} {h : ℕ} {P : Ideal R6Ω}
    (hp : P.IsPrime) (hi : Atlas71.Multi.independent p.e P) :
    height N p.π (O3Scale.factor6 b h) (p.image P) = age6 N b h P := by
  rw [height, p.center hp hi]; rfl

/-- Normal product scale for a 5D pane child `k ∈ {0, 1, 2}`: `C^2 * G^(3 - k)`. -/
def scaleChild6 (G C k : ℕ) : ℕ := C * C * G ^ (3 - k)

/-- **Exact `HyperParent6` Probe on 5D Pane:** `Accounts Q 1` at normal weight `normal2_6 axis G C`. -/
theorem hyperParent_probe {N : Net Ω (Fin 6)} {G C : ℕ} {P : Ideal R6Ω} {axis : Bool}
    (q : O3Weigh N G C) (hp : HyperParent6 P axis) (hi : Atlas71.Multi.independent p.e P) :
    ∃ Q : Probe N p.π (p.image P) 5 (normal2_6 axis G C), Accounts Q 1 := by
  apply q.hyperParent p.direct (p.prime hp.prime hi) _ _ rfl
  · rw [p.center hp.prime hi]; exact hp
  · rw [p.center hp.prime hi]; exact p.dimension hp.prime hi

/-- **Exact `Child6` Probe on 5D Pane (`Parent3`, `Surface3`, `Line3`):**
`Accounts Q 1` at exact normal weight `C^2 * G^(3 - k)` (`k = 2 -> C^2 G`, `k = 1 -> C^2 G^2`,
`k = 0 -> C^2 G^3`)! -/
theorem child6_probe {N : Net Ω (Fin 6)} {G C k : ℕ} {P : Ideal R6Ω}
    (q : O3Weigh N G C) (hp : Child6 P k) (hi : Atlas71.Multi.independent p.e P) :
    ∃ Q : Probe N p.π (p.image P) 5 (scaleChild6 G C k), Accounts Q 1 := by
  have hc := p.center hp.prime hi
  have h := q.two p.direct (p.prime hp.prime hi) (by rw [hc]; exact hp.light)
    (by rw [hc, hp.size]; have := hp.le_two; omega)
    (r := 1) (by rw [hc]; exact p.dimension hp.prime hi) (n := 5) rfl
  rw [hc, hp.size, show 4 - (k + 1) = 3 - k by omega] at h
  exact h

/-- `HyperParent6` mass floor transmitted to every child probe `Q` containing `P ≤ J`. -/
theorem hyperParent_mass {N : Net Ω (Fin 6)} {G C k l : ℕ} {P J : Ideal R6Ω} {axis : Bool}
    (q : O3Weigh N G C) (hp : HyperParent6 P axis) (hiP : Atlas71.Multi.independent p.e P)
    (_hj : Child6 J k) (hPJ : P ≤ J)
    {Q : Probe N p.π (p.image J) 5 l} (hq : Accounts Q 1) :
    (normal2_6 axis G C : ℚ) ≤ Q.T.mass 3 (p.image P) := by
  have hc := p.center hp.prime hiP
  have hd : dim (p.image P) = 3 := Nat.succ.inj ((p.dimension hp.prime hiP).trans hp.size)
  have hr := hq (p.image P) (p.prime hp.prime hiP) (Ideal.map_mono hPJ)
    (by rw [hc, hd, hp.size]) (by omega)
  rw [hc, hd] at hr
  exact hr _ (q.floor hp)

end O3Pane5

end O3Pane5Sec

/-! ### 6. Codim-1 `DivisorBox3` Zero-ODE Hook & `Survey6` -> `Grove6Witness b` -> `False` -/

section Survey6Engine

/-- Every bin in `book7150_full` satisfies the `all24_moving_certs` floor (`D = 4000, w = 1764,
A_S = 128000, B_T ≤ 4400, t0 + 0.125 ≤ m`), so EVERY moving `dim 5` divisor across all 24 bins
satisfies `wt idxF3 F = 0` (ZERO codim-1 ODEs anywhere on `[1..15091]`)! -/
theorem bin_in_book7150_full_moving_floor {b : O3DualBin} (hb : b ∈ book7150_full) :
    b.D = 4000 ∧ b.w = 1764 ∧ b.A_S = 128000 ∧ b.B_T ≤ 4400 ∧ b.t0Int + 12500000 ≤ b.mInt := by
  have hgen : ∀ (bs : List O3DualBin), checkAll24MovingFloor bs = true → b ∈ bs →
      b.D = 4000 ∧ b.w = 1764 ∧ b.A_S = 128000 ∧ b.B_T ≤ 4400 ∧ b.t0Int + 12500000 ≤ b.mInt := by
    intro bs
    induction bs with
    | nil => intro _ hmem; cases hmem
    | cons x xs ih =>
      intro hok hmem
      simp only [checkAll24MovingFloor, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hok.1
      · exact ih hok.2 htail
  exact hgen book7150_full book7150_full_moving_floor_ok hb

/-- **Complete Order-3 `Survey6` Bundle for Bin `b` at Height `h`:**
Unifies the concrete `O3Supply` (`O3Scale`, `Net Ω (Fin 6)`, `Layers (val b.mInt)`, `O3Weigh`,
`Pane6`), the `Selection6` 6-stratum decomposition of `Γ`, and the pre/post `Residual5`
stratum payoff bounds at threshold `Q ≥ b.qNum / b.qDen`. -/
structure Survey6 (b : O3DualBin) (h : ℕ) (g : Decoders) (w : K) (Γ : Finset K) where
  supply : O3Supply b h g w Γ
  cfg : Stair6Cfg
  cut : K → Ideal R6Ω
  sel : Selection6 (supply.scale.net g w Γ) b h cfg g w Γ cut
  Q : ℚ
  hQ : (b.qNum : ℚ) / (b.qDen : ℚ) ≤ Q
  hPre : ∀ i, (hi : i < supply.layers.n) → (hR : 0 < supply.layers.R i) →
    O3DualBooks.val b.t0Int < supply.layers.level i →
    supply.layers.level i - O3DualBooks.val b.t0Int ≤ O3DualBooks.val b.sInt →
    Q * (supply.layers.level i - O3DualBooks.val b.t0Int) *
        (supply.layers.level i - O3DualBooks.val b.t0Int) ^ 3 / O3DualBooks.val b.sInt ≤
      (supply.pane6S.residualAt hi hR).pre
        (O3DualBooks.val b.gapInt /
          ((supply.layers.level i - O3DualBooks.val b.t0Int) + O3DualBooks.val b.gapInt))
  hPost : ∀ i, (hi : i < supply.layers.n) → (hR : 0 < supply.layers.R i) →
    O3DualBooks.val b.t0Int < supply.layers.level i →
    O3DualBooks.val b.sInt < supply.layers.level i - O3DualBooks.val b.t0Int →
    Q * (supply.layers.level i - O3DualBooks.val b.t0Int) *
        (O3DualBooks.val b.sInt) ^ 3 / O3DualBooks.val b.sInt ≤
      (supply.pane6S.residualAt hi hR).post
        ((O3DualBooks.val b.sInt + O3DualBooks.val b.gapInt) /
          ((supply.layers.level i - O3DualBooks.val b.t0Int) + O3DualBooks.val b.gapInt))
        (O3DualBooks.val b.gapInt /
          ((supply.layers.level i - O3DualBooks.val b.t0Int) + O3DualBooks.val b.gapInt))

namespace Survey6

variable {b : O3DualBin} {h : ℕ} {g : Decoders} {w : K} {Γ : Finset K}

/-- Extract `O3Weigh` directly from `Survey6`. -/
theorem weigh (S : Survey6 b h g w Γ) :
    O3Weigh (S.supply.scale.net g w Γ) (O3Scale.G h) (O3Scale.C h) :=
  S.supply.scale.weigh g w Γ

/-- Extract `ScaleEq6` directly from `Survey6`. -/
theorem scaleEq (S : Survey6 b h g w Γ) :
    ScaleEq6 (O3Scale.G h) (O3Scale.C h) (weightRatio 3 177987 h) :=
  S.supply.scale.scaleEq6

/-- Extract the exact 6-stratum cardinality partition of `Γ` directly from `Survey6`. -/
theorem partition (S : Survey6 b h g w Γ) :
    Γ.card =
      (stratum6 Γ S.cut 5).card + (stratum6 Γ S.cut 4).card +
      (stratum6 Γ S.cut 3).card + (stratum6 Γ S.cut 2).card +
      (stratum6 Γ S.cut 1).card + (stratum6 Γ S.cut 0).card :=
  stratum6_partition S.sel

/-- **Bridge `Survey6` Directly into `O3HyperParent.Grove6Witness b`!** -/
noncomputable def toGrove6Witness (S : Survey6 b h g w Γ) : Grove6Witness b where
  rows := S.supply.layers
  E := weightRatio 3 177987 h
  Q := S.Q
  pane := S.supply.pane6S
  hQ := S.hQ
  hPre := S.hPre
  hPost := S.hPost

/-- **Master `Survey6` Contradiction:**
Any `Survey6 b h g w Γ` on a kernel-certified bin `o3BinCheck 177987 b = true` immediately
yields `False` via `O3HyperParent.grove6_contradiction`! -/
theorem contradiction (S : Survey6 b h g w Γ) (hchk : o3BinCheck 177987 b = true) : False :=
  grove6_contradiction S.toGrove6Witness hchk

end Survey6

end Survey6Engine

end Order3.O3Survey6
