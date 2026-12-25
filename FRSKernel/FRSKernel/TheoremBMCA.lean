import FRSKernel.LinearMCAReduction
import FRSKernel.ConcreteBounds

/-!
# Theorem B: Capacity-Optimal Strictly Linear-in-`N` MCA (`D_Z >= 1`) in Pure-Kernel Lean 4

Zero-dependency, zero-`sorry`, zero-custom-axiom, zero-`native_decide` formalization of
Paper 1 Theorem 5 (Theorem B, Appendix A.2) over an arbitrary commutative field `K`
(prime fields such as `KoalaBear` and characteristic-2 binary fields such as `BF64` alike):

1. Univariate polynomial ring `K[Z]` (`KPoly K := Nat -> K`) with Cauchy product, degree bounds
   `HasDegLe`, evaluation homomorphism `pEval`, integral-domain cancellation, and root bounds.
2. Column-0 Laplace determinant `det`, adjugate `adj`, column-alternation (valid in char 2
   without `2 != 0`), exact Cramer identity `adj A * A = det A * I`, polynomial degree bounds
   `deg(det M) <= m * D_M` and `deg(adj M) <= (m - 1) * D_M`, and full-column-rank nonzero
   minor existence `exists_nonzero_minor_of_full_col_rank`.
3. Lagrange polynomiality descent (`rational_agreeing_implies_poly_curve`): any rational curve
   `N(Z, X) / D(Z)` agreeing with a degree-`<= d` curve `u(Z)` on `>= k` points (`A_CA * s >= k`)
   is identically a degree-`<= d` polynomial curve `F(Z, X)` in `K[Z][X]`.
4. `K[Z]` bivariate curve interpolation (`frs_poly_curve_interpolation_exists`, `D_Z >= 1`)
   under the exact Paper 1 surplus condition `d * (R - D - k) < Delta * (D_Z + 1)`.
5. Cleared-numerator lower-triangular back-substitution (`frs_poly_subspace_decomposition`)
   preventing quadratic `Z`-degree blowup: exact linear degree `<= (k - m) * D_Z + d` for
   `F0_tilde` and `<= (k - m) * D_Z` for `P_total` and `H_tilde`.
6. Adjugate pole-clearing and exact double-counting (`frs_linear_operator_mca_theorem_b` and
   `frs_linear_operator_ca_theorem_b`), matching Paper 1 Eq. (eq:thmB-bound) and connecting
   end-to-end to `CertTheoremB` via `certTheoremB_implies_mca_soundness`.
7. Zero-axiom (`[]`) concrete zkVM certificates for `BF64.Ext3`, `KoalaBear.Ext5`, and
   `KoalaBear.Ext6`.
-/

namespace FRSKernel.TheoremBMCA

open FRSKernel
open FRSKernel.ConcreteBounds

private theorem ite_t {P : Prop} [Decidable P] {α : Sort _} {a b : α} (h : P) :
    (if P then a else b) = a := by simp only [h, ite_true]

private theorem ite_f {P : Prop} [Decidable P] {α : Sort _} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp only [h, ite_false]

private theorem dite_t {P : Prop} [Decidable P] {α : Sort _} {a : P → α} {b : ¬ P → α} (h : P) :
    (if h' : P then a h' else b h') = a h := by simp only [h, dite_true]

private theorem dite_f {P : Prop} [Decidable P] {α : Sort _} {a : P → α} {b : ¬ P → α} (h : ¬ P) :
    (if h' : P then a h' else b h') = b h := by simp only [h, dite_false]

-- =============================================================================
-- 1. Commutative Ring Abstraction & Univariate Polynomial Ring K[Z]
-- =============================================================================

section CommRingAndKPoly

/-- Minimal commutative ring interface (instantiated for any `KField K` and for `KPoly K`). -/
class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} [CRing R]

def sub (a b : R) : R := add a (neg b)

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : R) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_unique {a b : R} (h : add a b = zero) : b = neg a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg]

theorem neg_zero : neg (zero : R) = zero :=
  (neg_unique (add_zero zero)).symm

theorem neg_neg (a : R) : neg (neg a) = a :=
  (neg_unique (neg_add a)).symm

theorem neg_add_distrib (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  symm; apply neg_unique
  calc add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := add_assoc _ _ _
    _ = add a (add (neg a) (add b (neg b))) := by
        rw [← add_assoc b, add_comm b (neg a), add_assoc]
    _ = add a (add (neg a) zero) := by rw [add_neg]
    _ = add a (neg a) := by rw [add_zero]
    _ = zero := add_neg a

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply neg_unique
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : R) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

/-- Finite sum over `Fin n` in any `CRing`. -/
def cSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => zero
  | _ + 1, f => add (cSum (fun i => f i.castSucc)) (f (Fin.last _))

theorem cSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    cSum f = cSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem cSum_zero {n : Nat} : cSum (fun _ : Fin n => (zero : R)) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cSum, ih, zero_add]

theorem cSum_add {n : Nat} (f g : Fin n → R) :
    cSum (fun i => add (f i) (g i)) = add (cSum f) (cSum g) := by
  induction n with
  | zero => simp [cSum, zero_add]
  | succ n ih =>
    simp only [cSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc add (add (cSum (fun i => f i.castSucc)) (cSum (fun i => g i.castSucc)))
             (add (f (Fin.last n)) (g (Fin.last n)))
        = add (cSum (fun i => f i.castSucc))
              (add (cSum (fun i => g i.castSucc)) (add (f (Fin.last n)) (g (Fin.last n)))) :=
          add_assoc _ _ _
      _ = add (cSum (fun i => f i.castSucc))
              (add (f (Fin.last n)) (add (cSum (fun i => g i.castSucc)) (g (Fin.last n)))) := by
          rw [← add_assoc (cSum (fun i => g i.castSucc)),
              add_comm (cSum (fun i => g i.castSucc)) (f (Fin.last n)), add_assoc]
      _ = add (add (cSum (fun i => f i.castSucc)) (f (Fin.last n)))
              (add (cSum (fun i => g i.castSucc)) (g (Fin.last n))) :=
          (add_assoc _ _ _).symm

theorem cSum_neg {n : Nat} (f : Fin n → R) :
    cSum (fun i => neg (f i)) = neg (cSum f) := by
  induction n with
  | zero => simp [cSum, neg_zero]
  | succ n ih =>
    simp only [cSum]
    rw [ih (fun i => f i.castSucc), neg_add_distrib]

theorem cSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    mul c (cSum f) = cSum (fun i => mul c (f i)) := by
  induction n with
  | zero => simp [cSum, mul_zero]
  | succ n ih =>
    simp only [cSum, left_distrib, ih (fun i => f i.castSucc)]

theorem cSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    mul (cSum f) c = cSum (fun i => mul (f i) c) := by
  rw [mul_comm, cSum_mul_left]
  exact cSum_congr (fun i => mul_comm c (f i))

theorem cSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    cSum (fun i => cSum (fun j => f i j)) = cSum (fun j => cSum (fun i => f i j)) := by
  induction m with
  | zero => simp [cSum, cSum_zero]
  | succ m ih =>
    simp only [cSum]
    rw [ih (fun i j => f i.castSucc j), ← cSum_add]

theorem cSum_single {n : Nat} (k : Fin n) (v : R) :
    cSum (fun i : Fin n => if i = k then v else zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [cSum]
    by_cases hk : k = Fin.last n
    · subst hk
      have hz : cSum (fun i : Fin n => if i.castSucc = Fin.last n then v else zero) = zero := by
        have h0 : cSum (fun i : Fin n => if i.castSucc = Fin.last n then v else zero) =
            cSum (fun _ : Fin n => (zero : R)) := by
          apply cSum_congr; intro i
          have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt i.isLt
          exact ite_f hne
        rw [h0]; exact cSum_zero
      rw [hz, zero_add, ite_t rfl]
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h => hk (Fin.ext h))
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk_eq : k'.castSucc = k := Fin.ext rfl
      have hne_last : Fin.last n ≠ k := fun h => hk h.symm
      rw [ite_f hne_last, add_zero]
      have hcong : cSum (fun i : Fin n => if i.castSucc = k then v else zero) =
          cSum (fun i : Fin n => if i = k' then v else zero) := by
        apply cSum_congr; intro i
        have hiff : (i.castSucc = k) ↔ (i = k') := by
          constructor
          · intro heq; exact Fin.ext (by simpa [k'] using congrArg Fin.val heq)
          · intro heq; rw [heq, hk_eq]
        by_cases hi : i = k'
        · rw [ite_t (hiff.mpr hi), ite_t hi]
        · rw [ite_f (fun h => hi (hiff.mp h)), ite_f hi]
      rw [hcong]
      exact ih k'

theorem cSum_succ_first {n : Nat} (f : Fin (n + 1) → R) :
    cSum f = add (f ⟨0, Nat.zero_lt_succ n⟩) (cSum (fun i : Fin n => f i.succ)) := by
  induction n with
  | zero =>
    simp only [cSum, zero_add, add_zero]
    rfl
  | succ n ih =>
    change add (cSum (fun i : Fin (n + 1) => f i.castSucc)) (f (Fin.last (n + 1))) =
           add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
               (add (cSum (fun i : Fin n => f i.castSucc.succ)) (f (Fin.last n).succ))
    rw [ih (fun i => f i.castSucc), add_assoc]
    rfl

/-- Sign factor `(-1)^k` in any `CRing R` (valid in every characteristic, including char 2). -/
def cSign (k : Nat) : R :=
  if k % 2 = 0 then one else neg one

theorem cSign_zero : (cSign 0 : R) = one := by
  simp [cSign]

theorem cSign_succ (k : Nat) : (cSign (k + 1) : R) = neg (cSign k) := by
  unfold cSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [ite_t h, ite_f h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [ite_f h, ite_t h1, neg_neg]

theorem cSign_add (a b : Nat) : (cSign (a + b) : R) = mul (cSign a) (cSign b) := by
  induction b with
  | zero => rw [Nat.add_zero, cSign_zero, mul_one]
  | succ b ih =>
    rw [Nat.add_succ, cSign_succ, cSign_succ, mul_neg, ih]

theorem cSign_mul_self (k : Nat) : mul (cSign k : R) (cSign k) = one := by
  unfold cSign
  by_cases h : k % 2 = 0
  · rw [ite_t h, one_mul]
  · rw [ite_f h, neg_mul_neg, one_mul]

end CRing

/-- Every `KField K` is a `CRing K`. -/
instance instCRingOfKField (K : Type) [KField K] : CRing K where
  zero := KField.zero
  one := KField.one
  add := KField.add
  neg := KField.neg
  mul := KField.mul
  add_comm := KField.add_comm
  add_assoc := KField.add_assoc
  zero_add := KField.zero_add
  add_neg := KField.add_neg
  mul_comm := KField.mul_comm
  mul_assoc := KField.mul_assoc
  one_mul := KField.one_mul
  left_distrib := KField.left_distrib

theorem cSum_eq_finSum {K : Type} [KField K] {n : Nat} (f : Fin n → K) :
    CRing.cSum f = finSum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [CRing.cSum, finSum]
    rw [ih (fun i => f i.castSucc)]
    rfl

-- -----------------------------------------------------------------------------
-- Univariate Polynomials K[Z] as `Nat → K` with explicit degree witness `HasDegLe`
-- -----------------------------------------------------------------------------

variable {K : Type} [KField K]

/-- Formal univariate polynomial in `Z` over `K`, represented by its coefficient sequence `Nat → K`. -/
abbrev KPoly (K : Type) := Nat → K

/-- Degree witness: `p` has formal degree `≤ d` (all coefficients above `d` vanish). -/
def HasDegLe (p : KPoly K) (d : Nat) : Prop :=
  ∀ n : Nat, d < n → p n = KField.zero

def pZero : KPoly K := fun _ => KField.zero

def pOne : KPoly K := fun n => if n = 0 then KField.one else KField.zero

def pConst (c : K) : KPoly K := fun n => if n = 0 then c else KField.zero

def pScale (c : K) (p : KPoly K) : KPoly K := fun n => KField.mul c (p n)

def pAdd (p q : KPoly K) : KPoly K := fun n => KField.add (p n) (q n)

def pNeg (p : KPoly K) : KPoly K := fun n => KField.neg (p n)

def pSub (p q : KPoly K) : KPoly K := fun n => KField.sub (p n) (q n)

/-- Cauchy product `(p * q)[n] = ∑_{i=0}^n p[i] * q[n - i]`. -/
def pMul (p q : KPoly K) : KPoly K :=
  fun n => finSum (fun i : Fin (n + 1) => KField.mul (p i.val) (q (n - i.val)))

theorem pAdd_comm (p q : KPoly K) : pAdd p q = pAdd q p := by
  funext n; exact KField.add_comm _ _

theorem pAdd_assoc (p q r : KPoly K) : pAdd (pAdd p q) r = pAdd p (pAdd q r) := by
  funext n; exact KField.add_assoc _ _ _

theorem pZero_add (p : KPoly K) : pAdd pZero p = p := by
  funext n; exact KField.zero_add _

theorem pAdd_neg (p : KPoly K) : pAdd p (pNeg p) = pZero := by
  funext n; exact KField.add_neg _

/-- Reversing `Fin (n + 1)` preserves `finSum`. -/
theorem finSum_rev {n : Nat} (f : Fin (n + 1) → K) :
    finSum (fun i : Fin (n + 1) => f ⟨n - i.val, by omega⟩) = finSum f := by
  induction n with
  | zero =>
    simp only [finSum, KField.zero_add]
    rfl
  | succ n ih =>
    rw [finSum_succ_first (fun i : Fin (n + 2) => f ⟨n + 1 - i.val, by omega⟩)]
    rw [finSum_split_last f, KField.add_comm]
    congr 1
    have hstep := ih (fun i : Fin (n + 1) => f i.castSucc)
    rw [← hstep]
    apply finSum_congr; intro i
    congr 1
    apply Fin.ext
    show n + 1 - (i.val + 1) = n - i.val
    omega

theorem pMul_comm (p q : KPoly K) : pMul p q = pMul q p := by
  funext n
  unfold pMul
  rw [← finSum_rev (fun i : Fin (n + 1) => KField.mul (q i.val) (p (n - i.val)))]
  apply finSum_congr
  intro i
  have hsub : n - (n - i.val) = i.val := by omega
  rw [hsub, KField.mul_comm]

theorem pOne_mul (p : KPoly K) : pMul pOne p = p := by
  funext n
  unfold pMul pOne
  rw [← cSum_eq_finSum]
  have hcongr : CRing.cSum (fun i : Fin (n + 1) => KField.mul (if i.val = 0 then KField.one else KField.zero) (p (n - i.val))) =
      CRing.cSum (fun i : Fin (n + 1) => if i = ⟨0, Nat.zero_lt_succ n⟩ then p n else KField.zero) := by
    apply CRing.cSum_congr
    intro i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
      rw [ite_t h0, ite_t hi, h0, Nat.sub_zero, KField.one_mul]
    · have hi : i ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun heq => h0 (congrArg Fin.val heq)
      rw [ite_f h0, ite_f hi, KField.zero_mul]
  rw [hcongr]
  exact CRing.cSum_single ⟨0, Nat.zero_lt_succ n⟩ (p n)

theorem pLeft_distrib (p q r : KPoly K) : pMul p (pAdd q r) = pAdd (pMul p q) (pMul p r) := by
  funext n
  unfold pMul pAdd
  rw [← finSum_add]
  apply finSum_congr
  intro i
  exact KField.left_distrib _ _ _

/-- Triangular sum reindexing for Cauchy-product associativity:
    `∑_{a=0}^n ∑_{b=0}^a F(b, a - b, n - a) = ∑_{b=0}^n ∑_{c=0}^{n-b} F(b, c, n - b - c)`. -/
theorem finSum_tri_assoc {n : Nat} (F : Nat → Nat → Nat → K) :
    finSum (fun a : Fin (n + 1) =>
      finSum (fun b : Fin (a.val + 1) => F b.val (a.val - b.val) (n - a.val))) =
    finSum (fun b : Fin (n + 1) =>
      finSum (fun c : Fin (n - b.val + 1) => F b.val c.val (n - b.val - c.val))) := by
  -- Both sides equal the double sum over `(b, c) ∈ Fin (n+1) × Fin (n+1)` with guard `b + c ≤ n`!
  let G : Fin (n + 1) → Fin (n + 1) → K := fun b c =>
    if b.val + c.val ≤ n then F b.val c.val (n - (b.val + c.val)) else KField.zero
  have hrhs : finSum (fun b : Fin (n + 1) =>
      finSum (fun c : Fin (n - b.val + 1) => F b.val c.val (n - b.val - c.val))) =
      finSum (fun b : Fin (n + 1) => finSum (fun c : Fin (n + 1) => G b c)) := by
    apply finSum_congr; intro b
    -- Extend `Fin (n - b.val + 1)` to `Fin (n + 1)` with zeros for `c > n - b.val`
    have hext : ∀ m : Nat, m ≤ n + 1 → ∀ (h : Nat → K),
        finSum (fun c : Fin m => h c.val) =
        finSum (fun c : Fin (n + 1) => if c.val < m then h c.val else KField.zero) := by
      intro m hm h
      have hgo : ∀ k : Nat, k ≤ n + 1 →
          finSum (fun c : Fin k => if c.val < m then h c.val else KField.zero) =
          if _hk : k ≤ m then finSum (fun c : Fin k => h c.val)
          else finSum (fun c : Fin m => h c.val) := by
        intro k hk
        induction k with
        | zero =>
          simp only [Nat.zero_le, dite_true, finSum]
        | succ k ihk =>
          simp only [finSum, Fin.val_castSucc, Fin.val_last]
          rw [ihk (Nat.le_of_succ_le hk)]
          by_cases hkm : k + 1 ≤ m
          · have hk1 : k ≤ m := Nat.le_of_succ_le hkm
            have hlt : k < m := hkm
            rw [dite_t hkm, dite_t hk1, ite_t hlt]
          · rw [dite_f hkm]
            by_cases hkm2 : k ≤ m
            · have heq : k = m := by omega
              subst heq
              rw [dite_t (Nat.le_refl k), ite_f (Nat.lt_irrefl k), KField.add_zero]
            · have hnlt : ¬ (k < m) := by omega
              rw [dite_f hkm2, ite_f hnlt, KField.add_zero]
      have hfull := hgo (n + 1) (Nat.le_refl _)
      by_cases hm' : n + 1 ≤ m
      · have hmeq : m = n + 1 := by omega
        subst hmeq
        rw [dite_t (Nat.le_refl _)] at hfull
        exact hfull.symm
      · rw [dite_f hm'] at hfull
        exact hfull.symm
    rw [hext (n - b.val + 1) (by omega) (fun c => F b.val c (n - b.val - c))]
    apply finSum_congr; intro c
    unfold G
    by_cases hbc : b.val + c.val ≤ n
    · have hlt : c.val < n - b.val + 1 := by omega
      rw [ite_t hlt, ite_t hbc]
      have hsub : n - b.val - c.val = n - (b.val + c.val) := by omega
      rw [hsub]
    · have hnlt : ¬ (c.val < n - b.val + 1) := by omega
      rw [ite_f hnlt, ite_f hbc]
  have hlhs : finSum (fun a : Fin (n + 1) =>
      finSum (fun b : Fin (a.val + 1) => F b.val (a.val - b.val) (n - a.val))) =
      finSum (fun b : Fin (n + 1) => finSum (fun c : Fin (n + 1) => G b c)) := by
    have hextA : ∀ a : Fin (n + 1),
        finSum (fun b : Fin (a.val + 1) => F b.val (a.val - b.val) (n - a.val)) =
        finSum (fun b : Fin (n + 1) => if b.val ≤ a.val then F b.val (a.val - b.val) (n - a.val) else KField.zero) := by
      intro a
      have hgo : ∀ k : Nat, k ≤ n + 1 →
          finSum (fun b : Fin k => if b.val ≤ a.val then F b.val (a.val - b.val) (n - a.val) else KField.zero) =
          if _hk : k ≤ a.val + 1 then finSum (fun b : Fin k => F b.val (a.val - b.val) (n - a.val))
          else finSum (fun b : Fin (a.val + 1) => F b.val (a.val - b.val) (n - a.val)) := by
        intro k hk
        induction k with
        | zero => simp [finSum]
        | succ k ihk =>
          rw [finSum_split_last]
          dsimp only [Fin.val_castSucc, Fin.val_last]
          rw [ihk (Nat.le_of_succ_le hk)]
          by_cases hka : k + 1 ≤ a.val + 1
          · rw [dite_t hka, dite_t (Nat.le_of_succ_le hka), ite_t (by omega)]
            rfl
          · rw [dite_f hka]
            by_cases hka2 : k ≤ a.val + 1
            · have heq : k = a.val + 1 := by omega
              rw [dite_t hka2, ite_f (by omega), KField.add_zero]
              subst heq; rfl
            · rw [dite_f hka2, ite_f (by omega), KField.add_zero]
      have hfull := hgo (n + 1) (Nat.le_refl _)
      by_cases ha : n + 1 ≤ a.val + 1
      · have heq : a.val + 1 = n + 1 := by omega
        rw [dite_t ha] at hfull
        have hreidx : finSum (fun b : Fin (a.val + 1) => F b.val (a.val - b.val) (n - a.val)) =
            finSum (fun b : Fin (n + 1) => F b.val (a.val - b.val) (n - a.val)) := by
          have hfin : ∀ (p q : Nat) (hpq : p = q) (g : Nat → K),
              finSum (fun c : Fin p => g c.val) = finSum (fun c : Fin q => g c.val) := by
            intro p q hpq g; subst hpq; rfl
          exact hfin (a.val + 1) (n + 1) heq (fun x => F x (a.val - x) (n - a.val))
        rw [hreidx, ← hfull]
      · rw [dite_f ha] at hfull
        exact hfull.symm
    rw [finSum_congr hextA, finSum_comm]
    apply finSum_congr; intro b
    have hfin : ∀ (p q : Nat) (hpq : p = q) (g : Nat → K),
        finSum (fun c : Fin p => g c.val) = finSum (fun c : Fin q => g c.val) := by
      intro p q hpq g; subst hpq; rfl
    have hshift : ∀ m : Nat, m ≤ n + 1 →
        finSum (fun a : Fin m => if b.val ≤ a.val then F b.val (a.val - b.val) (n - a.val) else KField.zero) =
        finSum (fun c : Fin (m - b.val) => F b.val c.val (n - (b.val + c.val))) := by
      intro m hm
      induction m with
      | zero =>
        rw [hfin (0 - b.val) 0 (Nat.zero_sub b.val) (fun c => F b.val c (n - (b.val + c)))]
        rfl
      | succ m ihm =>
        simp only [finSum, Fin.val_castSucc, Fin.val_last]
        rw [ihm (Nat.le_of_succ_le hm)]
        by_cases hbm : b.val ≤ m
        · have hsub_succ : m + 1 - b.val = (m - b.val) + 1 := by omega
          rw [ite_t hbm]
          rw [hfin (m + 1 - b.val) ((m - b.val) + 1) hsub_succ (fun c => F b.val c (n - (b.val + c)))]
          simp only [finSum, Fin.val_castSucc, Fin.val_last]
          have heq2 : b.val + (m - b.val) = m := by omega
          rw [heq2]
        · rw [ite_f hbm, KField.add_zero]
          exact hfin (m - b.val) (m + 1 - b.val) (by omega) (fun c => F b.val c (n - (b.val + c)))
    rw [hshift (n + 1) (Nat.le_refl _)]
    have hlen : n + 1 - b.val = n - b.val + 1 := by omega
    rw [hfin (n + 1 - b.val) (n - b.val + 1) hlen (fun c => F b.val c (n - (b.val + c)))]
    have hgo2 : ∀ k : Nat, k ≤ n + 1 →
        finSum (fun c : Fin k => if b.val + c.val ≤ n then F b.val c.val (n - (b.val + c.val)) else KField.zero) =
        if _hk : k ≤ n - b.val + 1 then finSum (fun c : Fin k => F b.val c.val (n - (b.val + c.val)))
        else finSum (fun c : Fin (n - b.val + 1) => F b.val c.val (n - (b.val + c.val))) := by
      intro k hk
      induction k with
      | zero => simp [finSum]
      | succ k ihk =>
        rw [finSum_split_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [ihk (Nat.le_of_succ_le hk)]
        by_cases hkb : k + 1 ≤ n - b.val + 1
        · rw [dite_t hkb, dite_t (Nat.le_of_succ_le hkb), ite_t (by omega)]
          rfl
        · rw [dite_f hkb]
          by_cases hkb2 : k ≤ n - b.val + 1
          · have heq : k = n - b.val + 1 := by omega
            rw [dite_t hkb2, ite_f (by omega), KField.add_zero]
            subst heq; rfl
          · rw [dite_f hkb2, ite_f (by omega), KField.add_zero]
    have hfull2 := hgo2 (n + 1) (Nat.le_refl _)
    unfold G
    by_cases hnb : n + 1 ≤ n - b.val + 1
    · have heq : n - b.val + 1 = n + 1 := by omega
      rw [dite_t hnb] at hfull2
      rw [hfin (n - b.val + 1) (n + 1) heq (fun c => F b.val c (n - (b.val + c))), ← hfull2]
    · rw [dite_f hnb] at hfull2
      exact hfull2.symm
  rw [hlhs, hrhs]

theorem pMul_assoc (p q r : KPoly K) : pMul (pMul p q) r = pMul p (pMul q r) := by
  funext n
  unfold pMul
  calc finSum (fun a : Fin (n + 1) =>
          KField.mul (finSum (fun b : Fin (a.val + 1) => KField.mul (p b.val) (q (a.val - b.val)))) (r (n - a.val)))
      = finSum (fun a : Fin (n + 1) =>
          finSum (fun b : Fin (a.val + 1) => KField.mul (KField.mul (p b.val) (q (a.val - b.val))) (r (n - a.val)))) := by
        apply finSum_congr; intro a; exact (finSum_mul_right _ _).symm
    _ = finSum (fun b : Fin (n + 1) =>
          finSum (fun c : Fin (n - b.val + 1) => KField.mul (KField.mul (p b.val) (q c.val)) (r (n - b.val - c.val)))) :=
        finSum_tri_assoc (fun x y z => KField.mul (KField.mul (p x) (q y)) (r z))
    _ = finSum (fun b : Fin (n + 1) =>
          finSum (fun c : Fin (n - b.val + 1) => KField.mul (p b.val) (KField.mul (q c.val) (r (n - b.val - c.val))))) := by
        apply finSum_congr; intro b; apply finSum_congr; intro c; exact KField.mul_assoc _ _ _
    _ = finSum (fun b : Fin (n + 1) =>
          KField.mul (p b.val) (finSum (fun c : Fin (n - b.val + 1) => KField.mul (q c.val) (r (n - b.val - c.val))))) := by
        apply finSum_congr; intro b; exact finSum_mul_left _ _

/-- `KPoly K` forms an exact commutative ring `CRing (KPoly K)`. -/
instance instCRingKPoly (K : Type) [KField K] : CRing (KPoly K) where
  zero := pZero
  one := pOne
  add := pAdd
  neg := pNeg
  mul := pMul
  add_comm := pAdd_comm
  add_assoc := pAdd_assoc
  zero_add := pZero_add
  add_neg := pAdd_neg
  mul_comm := pMul_comm
  mul_assoc := pMul_assoc
  one_mul := pOne_mul
  left_distrib := pLeft_distrib

theorem pSub_eq_ring_sub (p q : KPoly K) : pSub p q = CRing.sub p q := by
  funext n; rfl

theorem pScale_eq_pMul_pConst (c : K) (p : KPoly K) : pScale c p = pMul (pConst c) p := by
  funext n
  unfold pScale pMul pConst
  rw [← cSum_eq_finSum]
  have hcongr : CRing.cSum (fun i : Fin (n + 1) => KField.mul (if i.val = 0 then c else KField.zero) (p (n - i.val))) =
      CRing.cSum (fun i : Fin (n + 1) => if i = ⟨0, Nat.zero_lt_succ n⟩ then KField.mul c (p n) else KField.zero) := by
    apply CRing.cSum_congr; intro i
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
      rw [ite_t h0, ite_t hi, h0, Nat.sub_zero]
    · have hi : i ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun heq => h0 (congrArg Fin.val heq)
      rw [ite_f h0, ite_f hi, KField.zero_mul]
  rw [hcongr]
  exact (CRing.cSum_single ⟨0, Nat.zero_lt_succ n⟩ (KField.mul c (p n))).symm

-- Degree-bound propagation lemmas for `KPoly K`:

theorem hasDegLe_mono {p : KPoly K} {d1 d2 : Nat} (h : HasDegLe p d1) (hle : d1 ≤ d2) :
    HasDegLe p d2 :=
  fun n hn => h n (Nat.lt_of_le_of_lt hle hn)

theorem hasDegLe_pZero (d : Nat) : HasDegLe (pZero : KPoly K) d :=
  fun _ _ => rfl

theorem hasDegLe_pOne (d : Nat) : HasDegLe (pOne : KPoly K) d := by
  intro n hn; unfold pOne; rw [ite_f (by omega)]

theorem hasDegLe_pConst (c : K) (d : Nat) : HasDegLe (pConst c) d := by
  intro n hn; unfold pConst; rw [ite_f (by omega)]

theorem hasDegLe_cSign (k d : Nat) : HasDegLe (CRing.cSign k : KPoly K) d := by
  unfold CRing.cSign
  by_cases h : k % 2 = 0
  · rw [ite_t h]; exact hasDegLe_pOne d
  · rw [ite_f h]; intro n hn; change KField.neg (pOne n) = KField.zero
    rw [hasDegLe_pOne d n hn]; exact KField.neg_zero

theorem hasDegLe_pScale (c : K) {p : KPoly K} {d : Nat} (hp : HasDegLe p d) :
    HasDegLe (pScale c p) d := by
  intro n hn; unfold pScale; rw [hp n hn, KField.mul_zero]

theorem hasDegLe_pAdd {p q : KPoly K} {d : Nat} (hp : HasDegLe p d) (hq : HasDegLe q d) :
    HasDegLe (pAdd p q) d := by
  intro n hn; unfold pAdd; rw [hp n hn, hq n hn, KField.zero_add]

theorem hasDegLe_pNeg {p : KPoly K} {d : Nat} (hp : HasDegLe p d) :
    HasDegLe (pNeg p) d := by
  intro n hn; unfold pNeg; rw [hp n hn]; exact KField.neg_zero

theorem hasDegLe_pSub {p q : KPoly K} {d : Nat} (hp : HasDegLe p d) (hq : HasDegLe q d) :
    HasDegLe (pSub p q) d := by
  intro n hn; unfold pSub KField.sub; rw [hp n hn, hq n hn, KField.neg_zero, KField.zero_add]

theorem hasDegLe_pMul {p q : KPoly K} {d1 d2 : Nat} (hp : HasDegLe p d1) (hq : HasDegLe q d2) :
    HasDegLe (pMul p q) (d1 + d2) := by
  intro n hn
  unfold pMul
  rw [← finSum_zero (n := n + 1)]
  apply finSum_congr; intro i
  by_cases hi : d1 < i.val
  · rw [hp i.val hi, KField.zero_mul]
  · have hj : d2 < n - i.val := by omega
    rw [hq (n - i.val) hj, KField.mul_zero]

theorem hasDegLe_cSum {n d : Nat} (f : Fin n → KPoly K) (hf : ∀ i, HasDegLe (f i) d) :
    HasDegLe (CRing.cSum f) d := by
  induction n with
  | zero => exact hasDegLe_pZero d
  | succ n ih =>
    simp only [CRing.cSum]
    exact hasDegLe_pAdd (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem cSum_poly_apply {n : Nat} (f : Fin n → KPoly K) (ez : Nat) :
    CRing.cSum f ez = finSum (fun i : Fin n => f i ez) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [CRing.cSum, finSum]
    change KField.add (CRing.cSum (fun i => f i.castSucc) ez) (f (Fin.last n) ez) = _
    rw [ih (fun i => f i.castSucc)]

-- Evaluation homomorphism `pEval : KPoly K → Nat → K → K`:

/-- Evaluate a `KPoly K` of degree `≤ d` at `r ∈ K`. -/
def pEval (p : KPoly K) (d : Nat) (r : K) : K :=
  evalPoly (fun i : Fin (d + 1) => p i.val) r

theorem pEval_eq_of_deg_le {p : KPoly K} {d1 d2 : Nat} (hp : HasDegLe p d1) (hle : d1 ≤ d2) (r : K) :
    pEval p d2 r = pEval p d1 r := by
  induction d2 with
  | zero =>
    have h0 : d1 = 0 := by omega
    subst h0; rfl
  | succ d2 ih =>
    by_cases h : d1 ≤ d2
    · unfold pEval evalPoly
      simp only [finSum, Fin.val_castSucc, Fin.val_last]
      have hz : p (d2 + 1) = KField.zero := hp (d2 + 1) (by omega)
      rw [hz, KField.zero_mul, KField.add_zero]
      exact ih h
    · have heq : d1 = d2 + 1 := by omega
      subst heq; rfl

theorem pEval_pZero (d : Nat) (r : K) : pEval (pZero : KPoly K) d r = KField.zero := by
  unfold pEval evalPoly pZero
  exact Eq.trans (finSum_congr (fun _ => KField.zero_mul _)) (finSum_zero (d + 1))

theorem pEval_pOne (d : Nat) (r : K) : pEval (pOne : KPoly K) d r = KField.one := by
  rw [pEval_eq_of_deg_le (hasDegLe_pOne 0) (Nat.zero_le d)]
  unfold pEval evalPoly pOne
  simp [finSum, KField.zero_add, KField.kpow, KField.mul_one]

theorem pEval_pConst (c : K) (d : Nat) (r : K) : pEval (pConst c) d r = c := by
  rw [pEval_eq_of_deg_le (hasDegLe_pConst c 0) (Nat.zero_le d)]
  unfold pEval evalPoly pConst
  simp [finSum, KField.zero_add, KField.kpow, KField.mul_one]

theorem pEval_cSign (k d : Nat) (r : K) :
    pEval (CRing.cSign k : KPoly K) d r = (CRing.cSign k : K) := by
  unfold CRing.cSign
  by_cases h : k % 2 = 0
  · rw [ite_t h, ite_t h]; exact pEval_pOne d r
  · rw [ite_f h, ite_f h]
    change pEval (pNeg pOne) d r = KField.neg KField.one
    unfold pEval evalPoly pNeg
    have hneg : finSum (fun i : Fin (d + 1) => KField.mul (KField.neg (pOne i.val)) (KField.kpow r i.val)) =
        KField.neg (finSum (fun i : Fin (d + 1) => KField.mul (pOne i.val) (KField.kpow r i.val))) := by
      rw [← finSum_neg]
      apply finSum_congr; intro i; exact KField.neg_mul _ _
    rw [hneg]
    exact congrArg KField.neg (pEval_pOne d r)

theorem pEval_pScale (c : K) (p : KPoly K) (d : Nat) (r : K) :
    pEval (pScale c p) d r = KField.mul c (pEval p d r) := by
  unfold pEval evalPoly pScale
  rw [← finSum_mul_left]
  apply finSum_congr; intro i; exact KField.mul_assoc _ _ _

theorem pEval_pAdd (p q : KPoly K) (d : Nat) (r : K) :
    pEval (pAdd p q) d r = KField.add (pEval p d r) (pEval q d r) := by
  unfold pEval evalPoly pAdd
  rw [← finSum_add]
  apply finSum_congr; intro i; exact KField.right_distrib _ _ _

theorem pEval_pNeg (p : KPoly K) (d : Nat) (r : K) :
    pEval (pNeg p) d r = KField.neg (pEval p d r) := by
  unfold pEval evalPoly pNeg
  rw [← finSum_neg]
  apply finSum_congr; intro i; exact KField.neg_mul _ _

theorem pEval_pSub (p q : KPoly K) (d : Nat) (r : K) :
    pEval (pSub p q) d r = KField.sub (pEval p d r) (pEval q d r) := by
  have hsub : pSub p q = pAdd p (pNeg q) := by funext n; rfl
  rw [hsub, pEval_pAdd, pEval_pNeg]; rfl

theorem pEval_cSum {n : Nat} (f : Fin n → KPoly K) (d : Nat) (r : K) :
    pEval (CRing.cSum f) d r = CRing.cSum (fun i => pEval (f i) d r) := by
  induction n with
  | zero => exact pEval_pZero d r
  | succ n ih =>
    simp only [CRing.cSum]
    change pEval (pAdd (CRing.cSum (fun i => f i.castSucc)) (f (Fin.last n))) d r = _
    rw [pEval_pAdd, ih (fun i => f i.castSucc)]
    rfl

theorem pEval_pMul {p q : KPoly K} {d1 d2 : Nat}
    (hp : HasDegLe p d1) (hq : HasDegLe q d2) (r : K) :
    pEval (pMul p q) (d1 + d2) r = KField.mul (pEval p d1 r) (pEval q d2 r) := by
  unfold pEval evalPoly pMul
  have h1 : finSum (fun n : Fin (d1 + d2 + 1) =>
      KField.mul (finSum (fun i : Fin (n.val + 1) => KField.mul (p i.val) (q (n.val - i.val))))
                 (KField.kpow r n.val)) =
      finSum (fun i : Fin (d1 + d2 + 1) =>
        finSum (fun j : Fin (d1 + d2 - i.val + 1) =>
          KField.mul (KField.mul (p i.val) (q j.val)) (KField.kpow r (i.val + j.val)))) := by
    have hpull : finSum (fun n : Fin (d1 + d2 + 1) =>
        KField.mul (finSum (fun i : Fin (n.val + 1) => KField.mul (p i.val) (q (n.val - i.val))))
                   (KField.kpow r n.val)) =
        finSum (fun n : Fin (d1 + d2 + 1) =>
          finSum (fun i : Fin (n.val + 1) =>
            KField.mul (KField.mul (p i.val) (q (n.val - i.val))) (KField.kpow r (i.val + (n.val - i.val))))) := by
      apply finSum_congr; intro n
      rw [← finSum_mul_right]
      apply finSum_congr; intro i
      have hadd : i.val + (n.val - i.val) = n.val := by omega
      rw [hadd]
    rw [hpull]
    exact finSum_tri_assoc (n := d1 + d2) (fun x y _ => KField.mul (KField.mul (p x) (q y)) (KField.kpow r (x + y)))
  rw [h1]
  have hinner : ∀ i : Fin (d1 + d2 + 1),
      finSum (fun j : Fin (d1 + d2 - i.val + 1) =>
        KField.mul (KField.mul (p i.val) (q j.val)) (KField.kpow r (i.val + j.val))) =
      if i.val ≤ d1 then
        KField.mul (KField.mul (p i.val) (KField.kpow r i.val))
          (finSum (fun j : Fin (d2 + 1) => KField.mul (q j.val) (KField.kpow r j.val)))
      else KField.zero := by
    intro i
    by_cases hi : i.val ≤ d1
    · rw [ite_t hi]
      have hfactor : finSum (fun j : Fin (d1 + d2 - i.val + 1) =>
          KField.mul (KField.mul (p i.val) (q j.val)) (KField.kpow r (i.val + j.val))) =
          KField.mul (KField.mul (p i.val) (KField.kpow r i.val))
            (finSum (fun j : Fin (d1 + d2 - i.val + 1) => KField.mul (q j.val) (KField.kpow r j.val))) := by
        rw [← finSum_mul_left]
        apply finSum_congr; intro j
        rw [KField.kpow_add]
        calc KField.mul (KField.mul (p i.val) (q j.val)) (KField.mul (KField.kpow r i.val) (KField.kpow r j.val))
            = KField.mul (p i.val) (KField.mul (q j.val) (KField.mul (KField.kpow r i.val) (KField.kpow r j.val))) :=
              KField.mul_assoc _ _ _
          _ = KField.mul (p i.val) (KField.mul (KField.kpow r i.val) (KField.mul (q j.val) (KField.kpow r j.val))) := by
              rw [← KField.mul_assoc (q j.val), KField.mul_comm (q j.val) (KField.kpow r i.val), KField.mul_assoc]
          _ = KField.mul (KField.mul (p i.val) (KField.kpow r i.val)) (KField.mul (q j.val) (KField.kpow r j.val)) :=
              (KField.mul_assoc _ _ _).symm
      rw [hfactor]
      congr 1
      exact pEval_eq_of_deg_le hq (by omega) r
    · rw [ite_f hi]
      rw [← finSum_zero (d1 + d2 - i.val + 1)]
      apply finSum_congr; intro j
      rw [hp i.val (by omega), KField.zero_mul, KField.zero_mul]
  rw [finSum_congr hinner]
  have houter : ∀ k : Nat, d1 ≤ k →
      finSum (fun i : Fin (k + 1) =>
        if i.val ≤ d1 then
          KField.mul (KField.mul (p i.val) (KField.kpow r i.val))
            (finSum (fun j : Fin (d2 + 1) => KField.mul (q j.val) (KField.kpow r j.val)))
        else KField.zero) =
      finSum (fun i : Fin (d1 + 1) =>
        KField.mul (KField.mul (p i.val) (KField.kpow r i.val))
          (finSum (fun j : Fin (d2 + 1) => KField.mul (q j.val) (KField.kpow r j.val)))) := by
    intro k hk
    induction k with
    | zero =>
      have hd0 : d1 = 0 := by omega
      subst hd0
      simp only [finSum, Fin.val_last, Nat.le_refl, ite_true]
    | succ k ihk =>
      by_cases hkd : d1 ≤ k
      · rw [finSum_split_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [ite_f (by omega), KField.add_zero]
        exact ihk hkd
      · have heq : d1 = k + 1 := by omega
        subst heq
        apply finSum_congr; intro i
        rw [ite_t (Nat.lt_succ_iff.mp i.isLt)]
  rw [houter (d1 + d2) (Nat.le_add_right d1 d2), finSum_mul_right]

-- Integral domain & root-counting lemmas for `KPoly K`:

/-- Every nonzero polynomial of degree `≤ d` has a unique maximum nonzero index `m ≤ d`. -/
theorem exists_max_nonzero {p : KPoly K} {d : Nat} (hp : HasDegLe p d) (hne : ∃ n, p n ≠ KField.zero) :
    ∃ m : Nat, m ≤ d ∧ p m ≠ KField.zero ∧ ∀ n, m < n → p n = KField.zero := by
  induction d with
  | zero =>
    obtain ⟨n, hn⟩ := hne
    have hn0 : n = 0 := by
      apply Classical.byContradiction
      intro h0
      exact hn (hp n (by omega))
    subst hn0
    exact ⟨0, Nat.le_refl 0, hn, hp⟩
  | succ d ih =>
    by_cases htop : p (d + 1) ≠ KField.zero
    · exact ⟨d + 1, Nat.le_refl _, htop, hp⟩
    · have htop0 : p (d + 1) = KField.zero := Classical.byContradiction htop
      have hpd : HasDegLe p d := by
        intro n hn
        by_cases heq : n = d + 1
        · subst heq; exact htop0
        · exact hp n (by omega)
      obtain ⟨m, hmle, hmne, hmtop⟩ := ih hpd
      exact ⟨m, Nat.le_succ_of_le hmle, hmne, hmtop⟩

/-- `KPoly K` is an integral domain on finite-degree polynomials: product of nonzero polynomials is nonzero. -/
theorem pMul_ne_zero {p q : KPoly K} {dp dq : Nat}
    (hp : HasDegLe p dp) (hq : HasDegLe q dq)
    (hpne : ∃ n, p n ≠ KField.zero) (hqne : ∃ n, q n ≠ KField.zero) :
    ∃ n, pMul p q n ≠ KField.zero := by
  obtain ⟨mp, _, hmp_ne, hmp_top⟩ := exists_max_nonzero hp hpne
  obtain ⟨mq, _, hmq_ne, hmq_top⟩ := exists_max_nonzero hq hqne
  refine ⟨mp + mq, ?_⟩
  unfold pMul
  have hsingle : finSum (fun i : Fin (mp + mq + 1) => KField.mul (p i.val) (q (mp + mq - i.val))) =
      KField.mul (p mp) (q mq) := by
    rw [← cSum_eq_finSum]
    have hcongr : CRing.cSum (fun i : Fin (mp + mq + 1) => KField.mul (p i.val) (q (mp + mq - i.val))) =
        CRing.cSum (fun i : Fin (mp + mq + 1) => if i = ⟨mp, by omega⟩ then KField.mul (p mp) (q mq) else KField.zero) := by
      apply CRing.cSum_congr; intro i
      by_cases hi : i.val = mp
      · have hieq : i = ⟨mp, by omega⟩ := Fin.ext hi
        rw [ite_t hieq, hi, Nat.add_sub_cancel_left]
      · have hine : i ≠ ⟨mp, by omega⟩ := fun h => hi (congrArg Fin.val h)
        rw [ite_f hine]
        by_cases hgt : mp < i.val
        · rw [hmp_top i.val hgt, KField.zero_mul]
        · have hqgt : mq < mp + mq - i.val := by omega
          rw [hmq_top _ hqgt, KField.mul_zero]
    rw [hcongr]
    exact CRing.cSum_single ⟨mp, by omega⟩ (KField.mul (p mp) (q mq))
  rw [hsingle]
  exact KField.mul_ne_zero hmp_ne hmq_ne

/-- Left cancellation in `KPoly K` for finite-degree polynomials. -/
theorem pMul_left_cancel {D p q : KPoly K} {dD dp dq : Nat}
    (hD : HasDegLe D dD) (hp : HasDegLe p dp) (hq : HasDegLe q dq)
    (hDne : ∃ n, D n ≠ KField.zero)
    (heq : ∀ n, pMul D p n = pMul D q n) :
    ∀ n, p n = q n := by
  intro n
  apply Classical.byContradiction
  intro hne
  let diff := pSub p q
  have hdiff_deg : HasDegLe diff (max dp dq) :=
    hasDegLe_pSub (hasDegLe_mono hp (Nat.le_max_left dp dq)) (hasDegLe_mono hq (Nat.le_max_right dp dq))
  have hdiff_ne : ∃ k, diff k ≠ KField.zero :=
    ⟨n, fun hz => hne (KField.sub_eq_zero.mp hz)⟩
  obtain ⟨m, hmne⟩ := pMul_ne_zero hD hdiff_deg hDne hdiff_ne
  apply hmne
  have hmul_sub : pMul D diff = pSub (pMul D p) (pMul D q) := by
    change CRing.mul D (CRing.sub p q) = CRing.sub (CRing.mul D p) (CRing.mul D q)
    unfold CRing.sub
    rw [CRing.left_distrib, CRing.mul_neg]
  rw [hmul_sub]
  unfold pSub
  rw [heq m]
  exact KField.sub_self _

/-- Root-count bound for `KPoly K`: a nonzero polynomial of degree `≤ d` has at most `d` roots. -/
theorem pRoots_le_deg {p : KPoly K} {d : Nat}
    (hp : HasDegLe p d) (hne : ∃ n, p n ≠ KField.zero)
    (L : List K) (hnd : L.Nodup)
    (hroots : ∀ r ∈ L, pEval p d r = KField.zero) :
    L.length ≤ d := by
  have hne_fin : ∃ i : Fin (d + 1), p i.val ≠ KField.zero := by
    obtain ⟨n, hn⟩ := hne
    have hle : n ≤ d := by
      apply Classical.byContradiction
      intro hgt
      exact hn (hp n (by omega))
    exact ⟨⟨n, Nat.lt_succ_of_le hle⟩, hn⟩
  exact poly_roots_le_deg (fun i : Fin (d + 1) => p i.val) hne_fin L hnd hroots

end CommRingAndKPoly

-- =============================================================================
-- 2. Determinant, Adjugate, Cramer's Identity & Nonzero Minor (Arbitrary Char)
-- =============================================================================

section DetAdjugateCramer

/-- Order-preserving injection `Fin m → Fin (m + 1)` skipping index `k`. -/
def skipFin {m : Nat} (k : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if _h : i.val < k.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipFin_ne {m : Nat} (k : Fin (m + 1)) (i : Fin m) : skipFin k i ≠ k := by
  unfold skipFin
  split
  · rename_i hlt; intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
  · rename_i hge; intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega

theorem skipFin_zero {m : Nat} (i : Fin m) :
    skipFin ⟨0, Nat.zero_lt_succ m⟩ i = i.succ := by
  unfold skipFin
  have h : ¬ (i.val < 0) := Nat.not_lt_zero _
  rw [dite_f h]; rfl

theorem skipFin_lt {m : Nat} {k : Fin (m + 1)} {i : Fin m} (h : i.val < k.val) :
    (skipFin k i).val = i.val := by
  unfold skipFin; rw [dite_t h]

theorem skipFin_ge {m : Nat} {k : Fin (m + 1)} {i : Fin m} (h : k.val ≤ i.val) :
    (skipFin k i).val = i.val + 1 := by
  unfold skipFin; rw [dite_f (by omega)]

/-- Commutation of two `skipFin` insertions: skipping `a` then `b` (with `a ≤ b`) equals
    skipping `b + 1` then `a`. -/
theorem skipFin_comm {m : Nat} (a : Fin (m + 1)) (b : Fin (m + 1)) (hab : a.val ≤ b.val) (i : Fin m) :
    skipFin a.castSucc (skipFin b i) = skipFin b.succ (skipFin a i) := by
  apply Fin.ext
  by_cases hia : i.val < a.val
  · have hib : i.val < b.val := Nat.lt_of_lt_of_le hia hab
    rw [skipFin_lt (by rw [skipFin_lt hib]; exact hia), skipFin_lt hib,
        skipFin_lt (by rw [skipFin_lt hia]; exact Nat.lt_succ_of_lt hib), skipFin_lt hia]
  · by_cases hib : i.val < b.val
    · have ha_le : a.val ≤ i.val := Nat.le_of_not_lt hia
      rw [skipFin_ge (by show a.val ≤ (skipFin b i).val; rw [skipFin_lt hib]; exact ha_le), skipFin_lt hib,
          skipFin_lt (by show (skipFin a i).val < b.val + 1; rw [skipFin_ge ha_le]; exact Nat.succ_lt_succ hib),
          skipFin_ge ha_le]
    · have ha_le : a.val ≤ i.val := Nat.le_of_not_lt hia
      have hb_le : b.val ≤ i.val := Nat.le_of_not_lt hib
      rw [skipFin_ge (by show a.val ≤ (skipFin b i).val; rw [skipFin_ge hb_le]; omega), skipFin_ge hb_le,
          skipFin_ge (by show b.val + 1 ≤ (skipFin a i).val; rw [skipFin_ge ha_le]; exact Nat.succ_le_succ hb_le),
          skipFin_ge ha_le]

/-- `(m × m)` submatrix obtained by deleting row `r` and column `c`. -/
def minor {R : Type} {m : Nat} (A : Fin (m + 1) → Fin (m + 1) → R)
    (r c : Fin (m + 1)) : Fin m → Fin m → R :=
  fun i j => A (skipFin r i) (skipFin c j)

/-- Swap two adjacent columns `c` and `c + 1` of an `m × m` matrix. -/
def swapColsAdj {R : Type} {m : Nat} (A : Fin m → Fin m → R) (c : Nat) (hc : c + 1 < m) :
    Fin m → Fin m → R :=
  fun i j =>
    if j.val = c then A i ⟨c + 1, hc⟩
    else if j.val = c + 1 then A i ⟨c, Nat.lt_of_succ_lt hc⟩
    else A i j

/-- Determinant over any commutative ring `CRing R`, defined by column-0 Laplace expansion. -/
def det {R : Type} [CRing R] : {m : Nat} → (Fin m → Fin m → R) → R
  | 0, _ => CRing.one
  | m + 1, A =>
    CRing.cSum (fun r : Fin (m + 1) =>
      CRing.mul (CRing.cSign r.val)
        (CRing.mul (A r ⟨0, Nat.zero_lt_succ m⟩) (det (minor A r ⟨0, Nat.zero_lt_succ m⟩))))

/-- Classical adjugate matrix `adj A ν q = (-1)^{q + ν} det(minor A q ν)` over any `CRing R`. -/
def adj {R : Type} [CRing R] : {m : Nat} → (Fin m → Fin m → R) → Fin m → Fin m → R
  | 0, _, ν, _ => Fin.elim0 ν
  | _ + 1, A, ν, q => CRing.mul (CRing.cSign (q.val + ν.val)) (det (minor A q ν))

section DetProperties

variable {R : Type} [CRing R]

theorem det_congr {m : Nat} {A B : Fin m → Fin m → R} (h : ∀ i j, A i j = B i j) :
    det A = det B := by
  have heq : A = B := funext (fun i => funext (fun j => h i j))
  rw [heq]

/-- Any matrix with an all-zero row has `det = 0`. -/
theorem det_zero_row {m : Nat} (A : Fin m → Fin m → R) (r0 : Fin m)
    (hz : ∀ c : Fin m, A r0 c = CRing.zero) : det A = CRing.zero := by
  induction m with
  | zero => exact Fin.elim0 r0
  | succ m ih =>
    simp only [det]
    rw [← CRing.cSum_zero (n := m + 1)]
    apply CRing.cSum_congr; intro r
    by_cases hr : r = r0
    · subst hr
      rw [hz ⟨0, Nat.zero_lt_succ m⟩, CRing.zero_mul, CRing.mul_zero]
    · -- Since `r ≠ r0`, `r0` survives in `minor A r 0` at some index `r0'`!
      have hex : ∃ r0' : Fin m, skipFin r r0' = r0 := by
        by_cases hlt : r0.val < r.val
        · refine ⟨⟨r0.val, by omega⟩, Fin.ext ?_⟩
          rw [skipFin_lt hlt]
        · have hgt : r.val < r0.val := by
            have hne : r.val ≠ r0.val := fun h => hr (Fin.ext h)
            omega
          refine ⟨⟨r0.val - 1, by omega⟩, Fin.ext ?_⟩
          have hge : r.val ≤ r0.val - 1 := by omega
          rw [skipFin_ge (by show r.val ≤ r0.val - 1; exact hge)]
          show r0.val - 1 + 1 = r0.val
          omega
      obtain ⟨r0', hr0'⟩ := hex
      have hmin : det (minor A r ⟨0, Nat.zero_lt_succ m⟩) = CRing.zero :=
        ih (minor A r ⟨0, Nat.zero_lt_succ m⟩) r0' (fun c => by
          unfold minor; rw [hr0']; exact hz _)
      rw [hmin, CRing.mul_zero, CRing.mul_zero]

/-- Double expansion of `det A` along columns 0 and 1 (for `m + 2`):
    `det A = ∑_{r1} ∑_{r2} (-1)^{r1 + r2} * A[r1, 0] * A[skip r1 r2, 1] * det(minor2 A r1 r2)`. -/
theorem det_expand_col01 {m : Nat} (A : Fin (m + 2) → Fin (m + 2) → R) :
    det A = CRing.cSum (fun r1 : Fin (m + 2) =>
      CRing.cSum (fun r2 : Fin (m + 1) =>
        CRing.mul (CRing.cSign (r1.val + r2.val))
          (CRing.mul (A r1 ⟨0, Nat.zero_lt_succ (m + 1)⟩)
            (CRing.mul (A (skipFin r1 r2) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩)
              (det (fun i j => A (skipFin r1 (skipFin r2 i)) j.succ.succ)))))) := by
  simp only [det]
  apply CRing.cSum_congr; intro r1
  rw [CRing.cSum_mul_left, CRing.cSum_mul_left]
  apply CRing.cSum_congr; intro r2
  rw [CRing.cSign_add]
  have h1 : minor A r1 ⟨0, Nat.zero_lt_succ (m + 1)⟩ r2 ⟨0, Nat.zero_lt_succ m⟩ =
      A (skipFin r1 r2) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ := by
    unfold minor; rw [skipFin_zero]; rfl
  have h2 : minor (minor A r1 ⟨0, Nat.zero_lt_succ (m + 1)⟩) r2 ⟨0, Nat.zero_lt_succ m⟩ =
      (fun i j => A (skipFin r1 (skipFin r2 i)) j.succ.succ) := by
    funext i j; unfold minor; rw [skipFin_zero, skipFin_zero]
  rw [h1, h2]
  calc CRing.mul (CRing.cSign r1.val)
          (CRing.mul (A r1 ⟨0, Nat.zero_lt_succ (m + 1)⟩)
            (CRing.mul (CRing.cSign r2.val)
              (CRing.mul (A (skipFin r1 r2) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩)
                (det (fun i j => A (skipFin r1 (skipFin r2 i)) j.succ.succ)))))
      = CRing.mul (CRing.cSign r1.val)
          (CRing.mul (CRing.cSign r2.val)
            (CRing.mul (A r1 ⟨0, Nat.zero_lt_succ (m + 1)⟩)
              (CRing.mul (A (skipFin r1 r2) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩)
                (det (fun i j => A (skipFin r1 (skipFin r2 i)) j.succ.succ))))) := by
        rw [← CRing.mul_assoc (A r1 _), CRing.mul_comm (A r1 _) (CRing.cSign r2.val), CRing.mul_assoc]
    _ = CRing.mul (CRing.mul (CRing.cSign r1.val) (CRing.cSign r2.val))
          (CRing.mul (A r1 ⟨0, Nat.zero_lt_succ (m + 1)⟩)
            (CRing.mul (A (skipFin r1 r2) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩)
              (det (fun i j => A (skipFin r1 (skipFin r2 i)) j.succ.succ)))) :=
        (CRing.mul_assoc _ _ _).symm

/-- Antisymmetric pairing identity over ANY `CRing R` (including characteristic 2!!):
    for any `g : Fin n → Fin n → R` satisfying `g i j = - g j i` and `g i i = 0`,
    `∑_i ∑_j g i j = 0`! -/
theorem cSum_antisym_zero {n : Nat} (g : Fin n → Fin n → R)
    (hdiag : ∀ i, g i i = CRing.zero)
    (hanti : ∀ i j, g i j = CRing.neg (g j i)) :
    CRing.cSum (fun i : Fin n => CRing.cSum (fun j : Fin n => g i j)) = CRing.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [CRing.cSum]
    rw [CRing.cSum_add]
    have hinner : CRing.cSum (fun i : Fin n => CRing.cSum (fun j : Fin n => g i.castSucc j.castSucc)) = CRing.zero :=
      ih (fun i j => g i.castSucc j.castSucc) (fun i => hdiag i.castSucc) (fun i j => hanti i.castSucc j.castSucc)
    rw [hinner, CRing.zero_add, hdiag (Fin.last n), CRing.add_zero]
    rw [CRing.cSum_congr (fun i : Fin n => hanti i.castSucc (Fin.last n)), CRing.cSum_neg, CRing.neg_add]

/-- Express the `r1, r2` double sum from `det_expand_col01` as a square `Fin (m+2) × Fin (m+2)` sum
    with `0` on the diagonal `a = b`! -/
theorem cSum_skip_eq_square {m : Nat} (F : Fin (m + 2) → Fin (m + 2) → R)
    (hdiag : ∀ a, F a a = CRing.zero) :
    CRing.cSum (fun r1 : Fin (m + 2) => CRing.cSum (fun r2 : Fin (m + 1) => F r1 (skipFin r1 r2))) =
    CRing.cSum (fun a : Fin (m + 2) => CRing.cSum (fun b : Fin (m + 2) => F a b)) := by
  apply CRing.cSum_congr; intro r1
  -- Show `∑_{r2 : Fin (m+1)} F r1 (skipFin r1 r2) = ∑_{b : Fin (m+2)} F r1 b` (using `F r1 r1 = 0`)!
  have hstep : ∀ (k : Nat) (hk : k ≤ m + 1),
      CRing.cSum (fun b : Fin (k + 1) => F r1 ⟨b.val, by have := b.isLt; omega⟩) =
      if _hk : r1.val ≤ k then
        CRing.cSum (fun i : Fin k => F r1 (skipFin r1 ⟨i.val, by have := i.isLt; omega⟩))
      else
        CRing.cSum (fun i : Fin (k + 1) => F r1 (skipFin r1 ⟨i.val, by have := i.isLt; omega⟩)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [CRing.cSum, CRing.zero_add, Fin.val_last]
      by_cases hr0 : r1.val ≤ 0
      · rw [dite_t hr0]
        have heq : (⟨0, by omega⟩ : Fin (m + 2)) = r1 := Fin.ext (by show 0 = r1.val; omega)
        rw [heq, hdiag r1]
      · rw [dite_f hr0]
        have heq : skipFin r1 ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
          Fin.ext (skipFin_lt (by show 0 < r1.val; omega))
        rw [heq]
    | succ k ihk =>
      change CRing.add (CRing.cSum (fun b : Fin (k + 1) => F r1 ⟨b.val, by have := b.isLt; omega⟩))
                       (F r1 ⟨k + 1, by omega⟩) = _
      rw [ihk (Nat.le_of_succ_le hk)]
      by_cases hrk : r1.val ≤ k
      · have hrk1 : r1.val ≤ k + 1 := Nat.le_succ_of_le hrk
        rw [dite_t hrk, dite_t hrk1]
        change CRing.add (CRing.cSum (fun i : Fin k => F r1 (skipFin r1 ⟨i.val, by have := i.isLt; omega⟩)))
                         (F r1 ⟨k + 1, by omega⟩) =
               CRing.add (CRing.cSum (fun i : Fin k => F r1 (skipFin r1 ⟨i.val, by have := i.isLt; omega⟩)))
                         (F r1 (skipFin r1 ⟨k, by omega⟩))
        congr 1
        have heq : skipFin r1 ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ :=
          Fin.ext (skipFin_ge (by show r1.val ≤ k; exact hrk))
        rw [heq]
      · by_cases hreq : r1.val = k + 1
        · have hrk1 : r1.val ≤ k + 1 := by omega
          rw [dite_f hrk, dite_t hrk1]
          have hfin : (⟨k + 1, by omega⟩ : Fin (m + 2)) = r1 := Fin.ext hreq.symm
          rw [hfin, hdiag r1, CRing.add_zero]
        · have hrk1 : ¬ (r1.val ≤ k + 1) := by omega
          rw [dite_f hrk, dite_f hrk1]
          change CRing.add (CRing.cSum (fun i : Fin (k + 1) => F r1 (skipFin r1 ⟨i.val, by have := i.isLt; omega⟩)))
                           (F r1 ⟨k + 1, by omega⟩) =
                 CRing.add (CRing.cSum (fun i : Fin (k + 1) => F r1 (skipFin r1 ⟨i.val, by have := i.isLt; omega⟩)))
                           (F r1 (skipFin r1 ⟨k + 1, by omega⟩))
          congr 1
          have heq : skipFin r1 ⟨k + 1, by omega⟩ = ⟨k + 1, by omega⟩ :=
            Fin.ext (skipFin_lt (by show k + 1 < r1.val; omega))
          rw [heq]
  have hfull := hstep (m + 1) (Nat.le_refl _)
  rw [dite_t (Nat.lt_succ_iff.mp r1.isLt)] at hfull
  exact hfull.symm

/-- Canonical minor-2 matrix deleting two distinct rows `a ≠ b` and columns `0, 1`. -/
def minor01Pair {m : Nat} (A : Fin (m + 2) → Fin (m + 2) → R) (a b : Fin (m + 2)) :
    Fin m → Fin m → R :=
  if h : a.val < b.val then
    fun i j => A (skipFin a (skipFin ⟨b.val - 1, by omega⟩ i)) j.succ.succ
  else if h2 : b.val < a.val then
    fun i j => A (skipFin b (skipFin ⟨a.val - 1, by omega⟩ i)) j.succ.succ
  else
    fun _ _ => CRing.zero

theorem minor01Pair_symm {m : Nat} (A : Fin (m + 2) → Fin (m + 2) → R) (a b : Fin (m + 2)) :
    minor01Pair A a b = minor01Pair A b a := by
  unfold minor01Pair
  by_cases h1 : a.val < b.val
  · have h2 : ¬ (b.val < a.val) := by omega
    rw [dite_t h1, dite_f h2, dite_t h1]
  · by_cases h2 : b.val < a.val
    · rw [dite_f h1, dite_t h2, dite_t h2]
    · rw [dite_f h1, dite_f h2, dite_f h2, dite_f h1]

/-- Key helper relating `skipFin r1 (skipFin r2 i)` to symmetric `minor01Pair A r1 (skipFin r1 r2)`! -/
theorem minor01Pair_eq_skip {m : Nat} (A : Fin (m + 2) → Fin (m + 2) → R)
    (r1 : Fin (m + 2)) (r2 : Fin (m + 1)) :
    (fun i j => A (skipFin r1 (skipFin r2 i)) j.succ.succ) = minor01Pair A r1 (skipFin r1 r2) := by
  funext i j
  unfold minor01Pair
  by_cases hlt : r2.val < r1.val
  · have hval : (skipFin r1 r2).val = r2.val := skipFin_lt hlt
    have h1 : ¬ (r1.val < (skipFin r1 r2).val) := by omega
    have h2 : (skipFin r1 r2).val < r1.val := by omega
    rw [dite_f h1, dite_t h2]
    congr 1
    -- `skipFin r1 (skipFin r2 i) = skipFin (skipFin r1 r2) (skipFin ⟨r1.val - 1, _⟩ i)`!
    let a : Fin (m + 1) := r2
    let b : Fin (m + 1) := ⟨r1.val - 1, by omega⟩
    have hab : a.val ≤ b.val := by show r2.val ≤ r1.val - 1; omega
    have hcomm := skipFin_comm a b hab i
    have h1eq : a.castSucc = skipFin r1 r2 := Fin.ext (by simp [a, hval])
    have h2eq : b.succ = r1 := Fin.ext (by show (r1.val - 1) + 1 = r1.val; omega)
    rw [h1eq, h2eq] at hcomm
    exact hcomm.symm
  · have hval : (skipFin r1 r2).val = r2.val + 1 := skipFin_ge (by omega)
    have h1 : r1.val < (skipFin r1 r2).val := by omega
    rw [dite_t h1]
    have heq : (⟨(skipFin r1 r2).val - 1, by omega⟩ : Fin (m + 1)) = r2 :=
      Fin.ext (by show (skipFin r1 r2).val - 1 = r2.val; omega)
    rw [heq]

/-- Square-sum formula for `det A` (`m + 2`) highlighting exact column-0/column-1 antisymmetry! -/
theorem det_eq_square_col01 {m : Nat} (A : Fin (m + 2) → Fin (m + 2) → R) :
    det A = CRing.cSum (fun a : Fin (m + 2) =>
      CRing.cSum (fun b : Fin (m + 2) =>
        if a.val < b.val then
          CRing.mul (CRing.cSign (a.val + b.val - 1))
            (CRing.mul (A a ⟨0, Nat.zero_lt_succ (m + 1)⟩)
              (CRing.mul (A b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩) (det (minor01Pair A a b))))
        else if b.val < a.val then
          CRing.mul (CRing.cSign (a.val + b.val))
            (CRing.mul (A a ⟨0, Nat.zero_lt_succ (m + 1)⟩)
              (CRing.mul (A b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩) (det (minor01Pair A a b))))
        else CRing.zero)) := by
  let F : Fin (m + 2) → Fin (m + 2) → R := fun a b =>
    if a.val < b.val then
      CRing.mul (CRing.cSign (a.val + b.val - 1))
        (CRing.mul (A a ⟨0, Nat.zero_lt_succ (m + 1)⟩)
          (CRing.mul (A b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩) (det (minor01Pair A a b))))
    else if b.val < a.val then
      CRing.mul (CRing.cSign (a.val + b.val))
        (CRing.mul (A a ⟨0, Nat.zero_lt_succ (m + 1)⟩)
          (CRing.mul (A b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩) (det (minor01Pair A a b))))
    else CRing.zero
  have hdiag : ∀ a, F a a = CRing.zero := by
    intro a; unfold F; rw [ite_f (Nat.lt_irrefl _), ite_f (Nat.lt_irrefl _)]
  rw [← cSum_skip_eq_square F hdiag, det_expand_col01]
  apply CRing.cSum_congr; intro r1
  apply CRing.cSum_congr; intro r2
  rw [minor01Pair_eq_skip]
  unfold F
  by_cases hlt : r2.val < r1.val
  · have hval : (skipFin r1 r2).val = r2.val := skipFin_lt hlt
    rw [ite_f (by omega), ite_t (by omega), hval]
  · have hval : (skipFin r1 r2).val = r2.val + 1 := skipFin_ge (by omega)
    rw [ite_t (by omega)]
    have heq : r1.val + (skipFin r1 r2).val - 1 = r1.val + r2.val := by omega
    rw [heq]

/-- If column `0` equals column `1`, then `det A = 0` (valid in EVERY characteristic including char 2!). -/
theorem det_eq_col01 {m : Nat} (A : Fin (m + 2) → Fin (m + 2) → R)
    (heq : ∀ i : Fin (m + 2), A i ⟨0, Nat.zero_lt_succ (m + 1)⟩ = A i ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩) :
    det A = CRing.zero := by
  rw [det_eq_square_col01]
  apply cSum_antisym_zero
  · intro a; rw [ite_f (Nat.lt_irrefl _), ite_f (Nat.lt_irrefl _)]
  · intro a b
    by_cases h1 : a.val < b.val
    · have h2 : ¬ (b.val < a.val) := by omega
      rw [ite_t h1, ite_f h2, ite_t h1]
      rw [minor01Pair_symm A b a, ← heq a, ← heq b]
      have hsign : (CRing.cSign (b.val + a.val) : R) = CRing.neg (CRing.cSign (a.val + b.val - 1)) := by
        have hs : b.val + a.val = (a.val + b.val - 1) + 1 := by omega
        rw [hs, CRing.cSign_succ]
      rw [hsign, CRing.neg_mul, CRing.neg_neg]
      congr 1
      rw [← CRing.mul_assoc, CRing.mul_comm (A a _) (A b _), CRing.mul_assoc]
    · by_cases h2 : b.val < a.val
      · rw [ite_f h1, ite_t h2, ite_t h2]
        rw [minor01Pair_symm A b a, ← heq a, ← heq b]
        have hsign : (CRing.cSign (a.val + b.val) : R) = CRing.neg (CRing.cSign (b.val + a.val - 1)) := by
          have hs : a.val + b.val = (b.val + a.val - 1) + 1 := by omega
          rw [hs, CRing.cSign_succ]
        rw [hsign, CRing.neg_mul]
        congr 1; congr 1
        rw [← CRing.mul_assoc, CRing.mul_comm (A a _) (A b _), CRing.mul_assoc]
      · rw [ite_f h1, ite_f h2, ite_f h2, ite_f h1, CRing.neg_zero]

/-- Swapping column `0` and column `1` negates `det A`. -/
theorem det_swap_col01 {m : Nat} (A : Fin (m + 2) → Fin (m + 2) → R) :
    det (swapColsAdj A 0 (Nat.succ_lt_succ (Nat.zero_lt_succ m))) = CRing.neg (det A) := by
  let B := swapColsAdj A 0 (Nat.succ_lt_succ (Nat.zero_lt_succ m))
  have hB0 : ∀ i, B i ⟨0, Nat.zero_lt_succ (m + 1)⟩ = A i ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ := by
    intro i; simp [B, swapColsAdj]
  have hB1 : ∀ i, B i ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ = A i ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
    intro i; simp [B, swapColsAdj]
  have hBmin : ∀ a b, minor01Pair B a b = minor01Pair A a b := by
    intro a b; unfold minor01Pair
    split
    · funext i j; simp [B, swapColsAdj]
    · split
      · funext i j; simp [B, swapColsAdj]
      · rfl
  rw [det_eq_square_col01 B, det_eq_square_col01 A, ← CRing.cSum_neg]
  rw [CRing.cSum_comm (fun a b => _)]
  apply CRing.cSum_congr; intro a
  rw [← CRing.cSum_neg]
  apply CRing.cSum_congr; intro b
  rw [hB0, hB1, hBmin, minor01Pair_symm A b a]
  by_cases h1 : a.val < b.val
  · have h2 : ¬ (b.val < a.val) := by omega
    rw [ite_f h2, ite_t h1, ite_t h1]
    have hsign : (CRing.cSign (b.val + a.val) : R) = CRing.neg (CRing.cSign (a.val + b.val - 1)) := by
      have hs : b.val + a.val = (a.val + b.val - 1) + 1 := by omega
      rw [hs, CRing.cSign_succ]
    rw [hsign, CRing.neg_mul]
    congr 1; congr 1
    rw [← CRing.mul_assoc, CRing.mul_comm (A b _) (A a _), CRing.mul_assoc]
  · by_cases h2 : b.val < a.val
    · rw [ite_t h2, ite_f h1, ite_t h2]
      have hsign : (CRing.cSign (a.val + b.val) : R) = CRing.neg (CRing.cSign (b.val + a.val - 1)) := by
        have hs : a.val + b.val = (b.val + a.val - 1) + 1 := by omega
        rw [hs, CRing.cSign_succ]
      rw [hsign, CRing.neg_mul, CRing.neg_neg]
      congr 1
      rw [← CRing.mul_assoc, CRing.mul_comm (A b _) (A a _), CRing.mul_assoc]
    · rw [ite_f h2, ite_f h1, ite_f h1, ite_f h2, CRing.neg_zero]

/-- Swapping ANY two adjacent columns `c` and `c + 1` negates `det`. -/
theorem det_swap_cols_adj {m : Nat} (A : Fin m → Fin m → R) (c : Nat) (hc : c + 1 < m) :
    det (swapColsAdj A c hc) = CRing.neg (det A) := by
  induction m generalizing c with
  | zero => omega
  | succ m ih =>
    cases c with
    | zero =>
      cases m with
      | zero => omega
      | succ m => exact det_swap_col01 A
    | succ c =>
      simp only [det]
      rw [← CRing.cSum_neg]
      apply CRing.cSum_congr; intro r
      have hcol0 : swapColsAdj A (c + 1) hc r ⟨0, Nat.zero_lt_succ m⟩ = A r ⟨0, Nat.zero_lt_succ m⟩ := by
        simp [swapColsAdj]
      have hmin : minor (swapColsAdj A (c + 1) hc) r ⟨0, Nat.zero_lt_succ m⟩ =
          swapColsAdj (minor A r ⟨0, Nat.zero_lt_succ m⟩) c (by omega) := by
        funext i j
        unfold minor swapColsAdj
        simp only [skipFin_zero, Fin.val_succ]
        by_cases h1 : j.val = c
        · rw [ite_t (by omega), ite_t h1]; rfl
        · by_cases h2 : j.val = c + 1
          · rw [ite_f (by omega), ite_t (by omega), ite_f h1, ite_t h2]; rfl
          · rw [ite_f (by omega), ite_f (by omega), ite_f h1, ite_f h2]
      rw [hcol0, hmin, ih (minor A r ⟨0, Nat.zero_lt_succ m⟩) c (by omega), CRing.mul_neg, CRing.mul_neg]

/-- If two adjacent columns `c` and `c + 1` are equal, `det A = 0` (valid in EVERY characteristic!). -/
theorem det_eq_cols_adj {m : Nat} (A : Fin m → Fin m → R) (c : Nat) (hc : c + 1 < m)
    (heq : ∀ i : Fin m, A i ⟨c, Nat.lt_of_succ_lt hc⟩ = A i ⟨c + 1, hc⟩) :
    det A = CRing.zero := by
  induction m generalizing c with
  | zero => omega
  | succ m ih =>
    cases c with
    | zero =>
      cases m with
      | zero => omega
      | succ m => exact det_eq_col01 A heq
    | succ c =>
      simp only [det]
      rw [← CRing.cSum_zero (n := m + 1)]
      apply CRing.cSum_congr; intro r
      have hmin : det (minor A r ⟨0, Nat.zero_lt_succ m⟩) = CRing.zero :=
        ih (minor A r ⟨0, Nat.zero_lt_succ m⟩) c (by omega) (fun i => by
          unfold minor; simp only [skipFin_zero]; exact heq (skipFin r i))
      rw [hmin, CRing.mul_zero, CRing.mul_zero]

/-- Move column `k` of an `(m + 1) × (m + 1)` matrix to column `0` (preserving relative order of others). -/
def moveColToZero {m : Nat} (A : Fin (m + 1) → Fin (m + 1) → R) (k : Fin (m + 1)) :
    Fin (m + 1) → Fin (m + 1) → R :=
  fun i j =>
    if h0 : j.val = 0 then A i k
    else A i (skipFin k ⟨j.val - 1, by omega⟩)

/-- Moving column `k` to column `0` multiplies `det` by `(-1)^k`. -/
theorem det_moveColToZero {m : Nat} (A : Fin (m + 1) → Fin (m + 1) → R) (k : Fin (m + 1)) :
    det (moveColToZero A k) = CRing.mul (CRing.cSign k.val) (det A) := by
  obtain ⟨kv, hkv⟩ := k
  induction kv generalizing A with
  | zero =>
    rw [CRing.cSign_zero, CRing.one_mul]
    apply det_congr; intro i j
    unfold moveColToZero
    by_cases h0 : j.val = 0
    · rw [dite_t h0]; congr 1; exact Fin.ext h0.symm
    · rw [dite_f h0]; congr 1; apply Fin.ext
      rw [skipFin_ge (Nat.zero_le _)]
      show (j.val - 1) + 1 = j.val; omega
  | succ kv ih =>
    let A' := swapColsAdj A kv hkv
    have hmove : moveColToZero A ⟨kv + 1, hkv⟩ = moveColToZero A' ⟨kv, Nat.lt_of_succ_lt hkv⟩ := by
      funext i j
      unfold moveColToZero A' swapColsAdj
      by_cases h0 : j.val = 0
      · rw [dite_t h0, dite_t h0, ite_t rfl]
      · rw [dite_f h0, dite_f h0]
        by_cases hlt : j.val - 1 < kv
        · have h1 : (skipFin ⟨kv + 1, hkv⟩ ⟨j.val - 1, by omega⟩).val = j.val - 1 :=
            skipFin_lt (by show j.val - 1 < kv + 1; omega)
          have h2 : (skipFin ⟨kv, Nat.lt_of_succ_lt hkv⟩ ⟨j.val - 1, by omega⟩).val = j.val - 1 :=
            skipFin_lt hlt
          rw [ite_f (by omega), ite_f (by omega)]
          congr 1; exact Fin.ext (by omega)
        · by_cases heq : j.val - 1 = kv
          · have h1 : (skipFin ⟨kv + 1, hkv⟩ ⟨j.val - 1, by omega⟩).val = kv := by
              rw [skipFin_lt (by show j.val - 1 < kv + 1; omega)]; exact heq
            have h2 : (skipFin ⟨kv, Nat.lt_of_succ_lt hkv⟩ ⟨j.val - 1, by omega⟩).val = kv + 1 := by
              rw [skipFin_ge (by show kv ≤ j.val - 1; omega)]; show (j.val - 1) + 1 = kv + 1; omega
            rw [ite_f (by omega), ite_t h2]
            congr 1; exact Fin.ext h1
          · have h1 : (skipFin ⟨kv + 1, hkv⟩ ⟨j.val - 1, by omega⟩).val = j.val := by
              rw [skipFin_ge (by show kv + 1 ≤ j.val - 1; omega)]; show (j.val - 1) + 1 = j.val; omega
            have h2 : (skipFin ⟨kv, Nat.lt_of_succ_lt hkv⟩ ⟨j.val - 1, by omega⟩).val = j.val := by
              rw [skipFin_ge (by show kv ≤ j.val - 1; omega)]; show (j.val - 1) + 1 = j.val; omega
            rw [ite_f (by omega), ite_f (by omega)]
            congr 1; exact Fin.ext (by omega)
    rw [hmove, ih A' (Nat.lt_of_succ_lt hkv), det_swap_cols_adj A kv hkv, CRing.cSign_succ,
        CRing.mul_neg, CRing.neg_mul]

/-- **Laplace expansion along ANY column `μ`:** `det A = ∑_q (-1)^{q + μ} det(minor A q μ) * A q μ`. -/
theorem det_col_expand {m : Nat} (A : Fin (m + 1) → Fin (m + 1) → R) (μ : Fin (m + 1)) :
    det A = CRing.cSum (fun q : Fin (m + 1) => CRing.mul (adj A μ q) (A q μ)) := by
  have hmv := det_moveColToZero A μ
  have hinv := congrArg (CRing.mul (CRing.cSign μ.val)) hmv
  rw [← CRing.mul_assoc, CRing.cSign_mul_self, CRing.one_mul] at hinv
  rw [← hinv]
  simp only [det]
  rw [CRing.cSum_mul_left]
  apply CRing.cSum_congr; intro q
  have hcol0 : moveColToZero A μ q ⟨0, Nat.zero_lt_succ m⟩ = A q μ := by
    simp [moveColToZero]
  have hmin : minor (moveColToZero A μ) q ⟨0, Nat.zero_lt_succ m⟩ = minor A q μ := by
    funext i j
    unfold minor moveColToZero
    rw [skipFin_zero]
    have hne : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
    rw [dite_f hne]
    rfl
  rw [hcol0, hmin]
  simp only [adj, CRing.cSign_add]
  calc CRing.mul (CRing.cSign μ.val) (CRing.mul (CRing.cSign q.val) (CRing.mul (A q μ) (det (minor A q μ))))
      = CRing.mul (CRing.mul (CRing.cSign q.val) (CRing.cSign μ.val)) (CRing.mul (det (minor A q μ)) (A q μ)) := by
        rw [← CRing.mul_assoc, CRing.mul_comm (CRing.cSign μ.val) (CRing.cSign q.val),
            CRing.mul_comm (A q μ) (det (minor A q μ))]
    _ = CRing.mul (CRing.mul (CRing.mul (CRing.cSign q.val) (CRing.cSign μ.val)) (det (minor A q μ))) (A q μ) :=
        (CRing.mul_assoc _ _ _).symm

/-- Any two equal columns `c1 ≠ c2` force `det A = 0` (valid in EVERY characteristic including char 2!). -/
theorem det_eq_cols {m : Nat} (A : Fin m → Fin m → R) (c1 c2 : Fin m)
    (hne : c1 ≠ c2) (heq : ∀ i : Fin m, A i c1 = A i c2) : det A = CRing.zero := by
  cases m with
  | zero => exact Fin.elim0 c1
  | succ m =>
    have hlt_case : ∀ (k : Nat) (B : Fin (m + 1) → Fin (m + 1) → R) (a b : Fin (m + 1)),
        a.val < b.val → b.val - a.val = k → (∀ i, B i a = B i b) → det B = CRing.zero := by
      intro k
      induction k with
      | zero => intro _ a b hab hk _; omega
      | succ k ihk =>
        intro B a b hab hk hBeq
        by_cases hk0 : k = 0
        · have hb1 : b.val = a.val + 1 := by omega
          exact det_eq_cols_adj B a.val (by omega) (fun i => by
            have ha' : (⟨a.val, by omega⟩ : Fin (m + 1)) = a := Fin.ext rfl
            have hb' : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) = b := Fin.ext hb1.symm
            rw [ha', hb']; exact hBeq i)
        · have ha1 : a.val + 1 < m + 1 := by omega
          let B' := swapColsAdj B a.val ha1
          have hswap : det B' = CRing.neg (det B) := det_swap_cols_adj B a.val ha1
          have hB'z : det B' = CRing.zero :=
            ihk B' ⟨a.val + 1, ha1⟩ b (by show a.val + 1 < b.val; omega) (by show b.val - (a.val + 1) = k; omega) (fun i => by
              unfold B' swapColsAdj
              rw [ite_f (by show a.val + 1 ≠ a.val; omega), ite_t (by show a.val + 1 = a.val + 1; rfl),
                  ite_f (by omega), ite_f (by omega)]
              exact hBeq i)
          rw [hB'z] at hswap
          have hneg := congrArg CRing.neg hswap
          rw [CRing.neg_zero, CRing.neg_neg] at hneg
          exact hneg.symm
    by_cases hlt : c1.val < c2.val
    · exact hlt_case (c2.val - c1.val) A c1 c2 hlt rfl heq
    · have hgt : c2.val < c1.val := by
        have hv : c1.val ≠ c2.val := fun h => hne (Fin.ext h)
        omega
      exact hlt_case (c1.val - c2.val) A c2 c1 hgt rfl (fun i => (heq i).symm)

/-- **EXACT CRAMER IDENTITY OVER ANY `CRing R` (ARBITRARY CHARACTERISTIC):**
    `∑_q adj(A)_{ν, q} * A_{q, μ} = δ_{ν, μ} * det(A)`. -/
theorem cramer_adj_mul {m : Nat} (A : Fin m → Fin m → R) (ν μ : Fin m) :
    CRing.cSum (fun q : Fin m => CRing.mul (adj A ν q) (A q μ)) =
      if ν = μ then det A else CRing.zero := by
  cases m with
  | zero => exact Fin.elim0 ν
  | succ m =>
    by_cases h : ν = μ
    · subst h
      rw [ite_t rfl]
      exact (det_col_expand A ν).symm
    · rw [ite_f h]
      let B : Fin (m + 1) → Fin (m + 1) → R := fun i j => if j = ν then A i μ else A i j
      have hB_det : det B = CRing.zero := det_eq_cols B ν μ h (fun i => by
        unfold B; rw [ite_t rfl, ite_f (Ne.symm h)])
      have hB_exp := det_col_expand B ν
      rw [hB_det] at hB_exp
      rw [hB_exp]
      apply CRing.cSum_congr; intro q
      have hBq : B q ν = A q μ := by simp [B]
      have hBmin : minor B q ν = minor A q ν := by
        funext i j; unfold minor B; rw [ite_f (skipFin_ne ν j)]
      simp only [adj, hBq, hBmin]

/-- Replace a single column `c0` of `A` by a vector `v`. -/
def setCol {m : Nat} (A : Fin m → Fin m → R) (c0 : Fin m) (v : Fin m → R) :
    Fin m → Fin m → R :=
  fun i j => if j = c0 then v i else A i j

/-- Column linearity of `det`: `det(setCol A c0 (u + v)) = det(setCol A c0 u) + det(setCol A c0 v)`. -/
theorem det_setCol_add {m : Nat} (A : Fin m → Fin m → R) (c0 : Fin m) (u v : Fin m → R) :
    det (setCol A c0 (fun i => CRing.add (u i) (v i))) =
      CRing.add (det (setCol A c0 u)) (det (setCol A c0 v)) := by
  cases m with
  | zero => exact Fin.elim0 c0
  | succ m =>
    rw [det_col_expand (setCol A c0 (fun i => CRing.add (u i) (v i))) c0,
        det_col_expand (setCol A c0 u) c0,
        det_col_expand (setCol A c0 v) c0,
        ← CRing.cSum_add]
    apply CRing.cSum_congr; intro q
    have hmin1 : minor (setCol A c0 (fun i => CRing.add (u i) (v i))) q c0 = minor A q c0 := by
      funext i j; unfold minor setCol; rw [ite_f (skipFin_ne c0 j)]
    have hmin2 : minor (setCol A c0 u) q c0 = minor A q c0 := by
      funext i j; unfold minor setCol; rw [ite_f (skipFin_ne c0 j)]
    have hmin3 : minor (setCol A c0 v) q c0 = minor A q c0 := by
      funext i j; unfold minor setCol; rw [ite_f (skipFin_ne c0 j)]
    simp only [adj, hmin1, hmin2, hmin3, setCol, ite_true]
    exact CRing.left_distrib _ _ _

/-- Scaling column `c0` by `s` multiplies `det` by `s`. -/
theorem det_setCol_scale {m : Nat} (A : Fin m → Fin m → R) (c0 : Fin m) (s : R) (v : Fin m → R) :
    det (setCol A c0 (fun i => CRing.mul s (v i))) = CRing.mul s (det (setCol A c0 v)) := by
  cases m with
  | zero => exact Fin.elim0 c0
  | succ m =>
    rw [det_col_expand (setCol A c0 (fun i => CRing.mul s (v i))) c0,
        det_col_expand (setCol A c0 v) c0,
        CRing.cSum_mul_left]
    apply CRing.cSum_congr; intro q
    have hmin1 : minor (setCol A c0 (fun i => CRing.mul s (v i))) q c0 = minor A q c0 := by
      funext i j; unfold minor setCol; rw [ite_f (skipFin_ne c0 j)]
    have hmin2 : minor (setCol A c0 v) q c0 = minor A q c0 := by
      funext i j; unfold minor setCol; rw [ite_f (skipFin_ne c0 j)]
    simp only [adj, hmin1, hmin2, setCol, ite_true]
    rw [← CRing.mul_assoc, CRing.mul_comm _ s, CRing.mul_assoc]

/-- Adding a scalar multiple of column `c1` to a distinct column `c2` preserves `det`. -/
theorem det_col_add_mul {m : Nat} (A : Fin m → Fin m → R) (c1 c2 : Fin m) (hne : c1 ≠ c2) (s : R) :
    det (setCol A c2 (fun i => CRing.add (A i c2) (CRing.mul s (A i c1)))) = det A := by
  rw [det_setCol_add, det_setCol_scale]
  have h1 : setCol A c2 (fun i => A i c2) = A := by
    funext i j; unfold setCol; split
    · rename_i h; subst h; rfl
    · rfl
  have h2 : det (setCol A c2 (fun i => A i c1)) = CRing.zero :=
    det_eq_cols _ c1 c2 hne (fun i => by unfold setCol; rw [ite_f hne, ite_t rfl])
  rw [h1, h2, CRing.mul_zero, CRing.add_zero]

/-- Block-triangular determinant: if row `0` vanishes outside `(0, 0)`, `det A = A 0 0 * det (minor A 0 0)`. -/
theorem det_row0_sparse {m : Nat} (A : Fin (m + 1) → Fin (m + 1) → R)
    (hrow0 : ∀ j : Fin m, A ⟨0, Nat.zero_lt_succ m⟩ j.succ = CRing.zero) :
    det A = CRing.mul (A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)
                      (det (minor A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)) := by
  simp only [det]
  rw [CRing.cSum_succ_first]
  rw [CRing.cSign_zero, CRing.one_mul]
  have hrest : CRing.cSum (fun i : Fin m =>
      CRing.mul (CRing.cSign i.succ.val)
        (CRing.mul (A i.succ ⟨0, Nat.zero_lt_succ m⟩) (det (minor A i.succ ⟨0, Nat.zero_lt_succ m⟩)))) = CRing.zero := by
    rw [← CRing.cSum_zero (n := m)]
    apply CRing.cSum_congr; intro i
    have hminz : det (minor A i.succ ⟨0, Nat.zero_lt_succ m⟩) = CRing.zero := by
      cases m with
      | zero => exact Fin.elim0 i
      | succ m =>
        apply det_zero_row _ ⟨0, Nat.zero_lt_succ m⟩
        intro c
        unfold minor
        rw [skipFin_zero]
        have h0 : skipFin i.succ ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ (m + 1)⟩ :=
          Fin.ext (skipFin_lt (Nat.zero_lt_succ i.val))
        rw [h0]
        exact hrow0 c
    rw [hminz, CRing.mul_zero, CRing.mul_zero]
  rw [hrest, CRing.add_zero]

end DetProperties

-- Polynomial-matrix degree & evaluation homomorphism theorems for `det` and `adj`:

section PolyDetAdj

variable {K : Type} [KField K]

theorem hasDegLe_det {m D : Nat} (M : Fin m → Fin m → KPoly K)
    (hM : ∀ i j, HasDegLe (M i j) D) : HasDegLe (det M) (m * D) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, det]
    exact hasDegLe_pOne (K := K) 0
  | succ m ih =>
    simp only [det]
    apply hasDegLe_cSum
    intro r
    have h1 : HasDegLe (CRing.cSign r.val : KPoly K) 0 := hasDegLe_cSign r.val 0
    have h2 : HasDegLe (M r ⟨0, Nat.zero_lt_succ m⟩) D := hM r ⟨0, Nat.zero_lt_succ m⟩
    have h3 : HasDegLe (det (minor M r ⟨0, Nat.zero_lt_succ m⟩)) (m * D) :=
      ih (minor M r ⟨0, Nat.zero_lt_succ m⟩) (fun i j => hM _ _)
    have h23 : HasDegLe (pMul (M r ⟨0, Nat.zero_lt_succ m⟩) (det (minor M r ⟨0, Nat.zero_lt_succ m⟩))) (D + m * D) :=
      hasDegLe_pMul h2 h3
    have h123 : HasDegLe (pMul (CRing.cSign r.val) (pMul (M r ⟨0, Nat.zero_lt_succ m⟩) (det (minor M r ⟨0, Nat.zero_lt_succ m⟩)))) (0 + (D + m * D)) :=
      hasDegLe_pMul h1 h23
    exact hasDegLe_mono h123 (by rw [Nat.zero_add, Nat.succ_mul, Nat.add_comm]; exact Nat.le_refl _)

theorem hasDegLe_adj {m D : Nat} (M : Fin m → Fin m → KPoly K)
    (hM : ∀ i j, HasDegLe (M i j) D) (ν q : Fin m) :
    HasDegLe (adj M ν q) ((m - 1) * D) := by
  cases m with
  | zero => exact Fin.elim0 ν
  | succ m =>
    unfold adj
    have h1 : HasDegLe (CRing.cSign (q.val + ν.val) : KPoly K) 0 := hasDegLe_cSign _ 0
    have h2 : HasDegLe (det (minor M q ν)) (m * D) := hasDegLe_det (minor M q ν) (fun i j => hM _ _)
    have h12 := hasDegLe_pMul h1 h2
    exact hasDegLe_mono h12 (by simp)

theorem pEval_det {m D : Nat} (M : Fin m → Fin m → KPoly K)
    (hM : ∀ i j, HasDegLe (M i j) D) (r : K) :
    pEval (det M) (m * D) r = det (fun i j => pEval (M i j) D r) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, det]
    exact pEval_pOne 0 r
  | succ m ih =>
    simp only [det]
    rw [pEval_cSum]
    apply CRing.cSum_congr; intro row
    have hdeg_eq : (m + 1) * D = 0 + (D + m * D) := by rw [Nat.zero_add, Nat.succ_mul, Nat.add_comm]
    have h1 : HasDegLe (CRing.cSign row.val : KPoly K) 0 := hasDegLe_cSign row.val 0
    have h2 : HasDegLe (M row ⟨0, Nat.zero_lt_succ m⟩) D := hM row ⟨0, Nat.zero_lt_succ m⟩
    have h3 : HasDegLe (det (minor M row ⟨0, Nat.zero_lt_succ m⟩)) (m * D) :=
      hasDegLe_det (minor M row ⟨0, Nat.zero_lt_succ m⟩) (fun i j => hM _ _)
    have h23 : HasDegLe (pMul (M row ⟨0, Nat.zero_lt_succ m⟩) (det (minor M row ⟨0, Nat.zero_lt_succ m⟩))) (D + m * D) :=
      hasDegLe_pMul h2 h3
    rw [hdeg_eq]
    change pEval (pMul (CRing.cSign row.val) (pMul (M row ⟨0, Nat.zero_lt_succ m⟩) (det (minor M row ⟨0, Nat.zero_lt_succ m⟩)))) (0 + (D + m * D)) r = _
    rw [pEval_pMul h1 h23, pEval_cSign, pEval_pMul h2 h3, ih (minor M row ⟨0, Nat.zero_lt_succ m⟩) (fun i j => hM _ _)]
    rfl

theorem pEval_adj {m D : Nat} (M : Fin m → Fin m → KPoly K)
    (hM : ∀ i j, HasDegLe (M i j) D) (ν q : Fin m) (r : K) :
    pEval (adj M ν q) ((m - 1) * D) r = adj (fun i j => pEval (M i j) D r) ν q := by
  cases m with
  | zero => exact Fin.elim0 ν
  | succ m =>
    unfold adj
    have hdeg_eq : (m + 1 - 1) * D = 0 + m * D := by simp
    have h1 : HasDegLe (CRing.cSign (q.val + ν.val) : KPoly K) 0 := hasDegLe_cSign _ 0
    have h2 : HasDegLe (det (minor M q ν)) (m * D) := hasDegLe_det (minor M q ν) (fun i j => hM _ _)
    rw [hdeg_eq]
    change pEval (pMul (CRing.cSign (q.val + ν.val)) (det (minor M q ν))) (0 + m * D) r = _
    rw [pEval_pMul h1 h2, pEval_cSign, pEval_det (minor M q ν) (fun i j => hM _ _)]
    rfl

end PolyDetAdj

-- Full-column-rank minor existence over any `KField K`:

section FullRankMinor

variable {K : Type} [KField K]

/-- Eliminating column `0` from columns `1..k` via column operations preserves `det`! -/
theorem det_elim_row0_cols {m : Nat} (A : Fin (m + 1) → Fin (m + 1) → K)
    (h00 : A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ KField.zero) :
    det A =
      KField.mul (A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)
        (det (fun a b : Fin m =>
          KField.sub (A a.succ b.succ)
            (KField.mul (KField.mul (A ⟨0, Nat.zero_lt_succ m⟩ b.succ)
                          (KField.inv (A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)))
                        (A a.succ ⟨0, Nat.zero_lt_succ m⟩)))) := by
  let a00 := A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
  let c : Fin m → K := fun j => KField.neg (KField.mul (A ⟨0, Nat.zero_lt_succ m⟩ j.succ) (KField.inv a00))
  let stepMat (k : Nat) : Fin (m + 1) → Fin (m + 1) → K := fun i j =>
    if _h : 1 ≤ j.val ∧ j.val ≤ k then
      KField.add (A i j) (KField.mul (c ⟨j.val - 1, by omega⟩) (A i ⟨0, Nat.zero_lt_succ m⟩))
    else A i j
  have hstep : ∀ k : Nat, k ≤ m → det (stepMat k) = det A := by
    intro k hk
    induction k with
    | zero =>
      apply det_congr; intro i j
      unfold stepMat
      rw [dite_f (by omega)]
    | succ k ihk =>
      let c2 : Fin (m + 1) := ⟨k + 1, by omega⟩
      have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ c2 := fun h => by
        have hval := congrArg Fin.val h; dsimp only [c2] at hval; omega
      have hmat : stepMat (k + 1) =
          setCol (stepMat k) c2 (fun i =>
            CRing.add (stepMat k i c2) (CRing.mul (c ⟨k, by omega⟩) (stepMat k i ⟨0, Nat.zero_lt_succ m⟩))) := by
        funext i j
        unfold setCol stepMat
        by_cases hj : j = c2
        · subst hj
          have h1 : 1 ≤ c2.val ∧ c2.val ≤ k + 1 := by show 1 ≤ k + 1 ∧ k + 1 ≤ k + 1; omega
          have h2 : ¬ (1 ≤ c2.val ∧ c2.val ≤ k) := by show ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k); omega
          have h3 : ¬ (1 ≤ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val ∧ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val ≤ k) := by
            show ¬ (1 ≤ 0 ∧ 0 ≤ k); omega
          rw [dite_t h1, ite_t rfl]
          simp only [h2, h3, dite_false]
          rfl
        · rw [ite_f hj]
          have hjne : j.val ≠ k + 1 := fun h => hj (Fin.ext h)
          by_cases hle : 1 ≤ j.val ∧ j.val ≤ k
          · have hle' : 1 ≤ j.val ∧ j.val ≤ k + 1 := ⟨hle.1, Nat.le_succ_of_le hle.2⟩
            rw [dite_t hle', dite_t hle]
          · have hle' : ¬ (1 ≤ j.val ∧ j.val ≤ k + 1) := by omega
            rw [dite_f hle', dite_f hle]
      rw [hmat, det_col_add_mul (stepMat k) ⟨0, Nat.zero_lt_succ m⟩ c2 hne (c ⟨k, by omega⟩)]
      exact ihk (Nat.le_of_succ_le hk)
  rw [← hstep m (Nat.le_refl m)]
  have hrow0 : ∀ j : Fin m, stepMat m ⟨0, Nat.zero_lt_succ m⟩ j.succ = KField.zero := by
    intro j
    unfold stepMat
    have hj : 1 ≤ j.succ.val ∧ j.succ.val ≤ m := by show 1 ≤ j.val + 1 ∧ j.val + 1 ≤ m; omega
    rw [dite_t hj]
    show KField.add (A ⟨0, Nat.zero_lt_succ m⟩ j.succ)
           (KField.mul (KField.neg (KField.mul (A ⟨0, Nat.zero_lt_succ m⟩ j.succ) (KField.inv a00))) a00) = KField.zero
    rw [KField.neg_mul, KField.mul_assoc, KField.inv_mul_cancel h00, KField.mul_one, KField.add_neg]
  rw [det_row0_sparse (stepMat m) hrow0]
  have h00eq : stepMat m ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ = a00 := by
    unfold stepMat; rw [dite_f (by show ¬ (1 ≤ 0 ∧ 0 ≤ m); omega)]
  rw [h00eq]
  congr 1
  apply det_congr; intro a b
  unfold minor stepMat
  rw [skipFin_zero, skipFin_zero]
  have hb : 1 ≤ b.succ.val ∧ b.succ.val ≤ m := by show 1 ≤ b.val + 1 ∧ b.val + 1 ≤ m; omega
  rw [dite_t hb]
  show KField.add (A a.succ b.succ)
         (KField.mul (KField.neg (KField.mul (A ⟨0, Nat.zero_lt_succ m⟩ b.succ) (KField.inv a00))) (A a.succ ⟨0, Nat.zero_lt_succ m⟩)) = _
  rw [KField.neg_mul]; rfl

/-- **FULL-COLUMN-RANK NONZERO MINOR EXISTENCE (OVER ANY FIELD `K`):**
    If `E : Fin R → Fin m → K` has full column rank `m`, there exists an `m`-row selector
    `sel : Fin m → Fin R` whose `m × m` minor has nonzero determinant. -/
theorem exists_nonzero_minor_of_full_col_rank {R m : Nat} (E : Fin R → Fin m → K)
    (hfull : HasFullColRank E) :
    ∃ sel : Fin m → Fin R, det (fun a b => E (sel a) b) ≠ KField.zero := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, KField.zero_ne_one.symm⟩
  | succ m ih =>
    have hex0 : ∃ r0 : Fin R, E r0 ⟨0, Nat.zero_lt_succ m⟩ ≠ KField.zero := by
      apply Classical.byContradiction
      intro hno
      have hzero_col0 : ∀ r : Fin R, E r ⟨0, Nat.zero_lt_succ m⟩ = KField.zero :=
        fun r => Classical.byContradiction fun hne => hno ⟨r, hne⟩
      let e0 : Fin (m + 1) → K := fun j => if j = ⟨0, Nat.zero_lt_succ m⟩ then KField.one else KField.zero
      have hker : ∀ r : Fin R, finSum (fun j : Fin (m + 1) => KField.mul (E r j) (e0 j)) = KField.zero := by
        intro r
        rw [← finSum_zero (m + 1)]
        apply finSum_congr; intro j
        unfold e0
        by_cases hj : j = ⟨0, Nat.zero_lt_succ m⟩
        · subst hj; rw [ite_t rfl, hzero_col0 r, KField.zero_mul]
        · rw [ite_f hj, KField.mul_zero]
      have h0 := hfull e0 hker ⟨0, Nat.zero_lt_succ m⟩
      simp [e0] at h0
      exact KField.zero_ne_one h0.symm
    obtain ⟨r0, hr0⟩ := hex0
    let E' : Fin R → Fin m → K := fun r j =>
      KField.sub (E r j.succ)
        (KField.mul (KField.mul (E r0 j.succ) (KField.inv (E r0 ⟨0, Nat.zero_lt_succ m⟩)))
                    (E r ⟨0, Nat.zero_lt_succ m⟩))
    have hfull' : HasFullColRank E' := by
      intro v' hv'
      let v0 : K := KField.neg (KField.mul (KField.inv (E r0 ⟨0, Nat.zero_lt_succ m⟩))
                      (finSum (fun j : Fin m => KField.mul (E r0 j.succ) (v' j))))
      let v : Fin (m + 1) → K := fun j =>
        if _h0 : j.val = 0 then v0 else v' ⟨j.val - 1, by omega⟩
      have hker : ∀ r : Fin R, finSum (fun j : Fin (m + 1) => KField.mul (E r j) (v j)) = KField.zero := by
        intro r
        rw [finSum_succ_first]
        have hv0_eq : v 0 = v0 := by simp only [v, Fin.val_zero]; rfl
        have hvs_eq : ∀ j : Fin m, v j.succ = v' j := by
          intro j; simp only [v, Fin.val_succ, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
        rw [hv0_eq]
        rw [finSum_congr (fun j => by rw [hvs_eq j])]
        have hsum_eq : KField.add (KField.mul (E r 0) v0)
              (finSum (fun j : Fin m => KField.mul (E r j.succ) (v' j))) =
            finSum (fun j : Fin m => KField.mul (E' r j) (v' j)) := by
          unfold E' v0
          rw [KField.mul_neg, ← KField.mul_assoc, ← finSum_mul_left]
          rw [← finSum_neg, KField.add_comm, ← finSum_add]
          apply finSum_congr; intro j
          unfold KField.sub
          rw [KField.right_distrib, KField.neg_mul]
          congr 1; congr 1
          calc KField.mul (KField.mul (E r ⟨0, Nat.zero_lt_succ m⟩) (KField.inv (E r0 ⟨0, Nat.zero_lt_succ m⟩)))
                          (KField.mul (E r0 j.succ) (v' j))
              = KField.mul (KField.mul (KField.mul (E r ⟨0, Nat.zero_lt_succ m⟩) (KField.inv (E r0 ⟨0, Nat.zero_lt_succ m⟩)))
                            (E r0 j.succ)) (v' j) := (KField.mul_assoc _ _ _).symm
            _ = KField.mul (KField.mul (KField.mul (E r0 j.succ) (KField.inv (E r0 ⟨0, Nat.zero_lt_succ m⟩)))
                            (E r ⟨0, Nat.zero_lt_succ m⟩)) (v' j) := by
                congr 1
                calc KField.mul (KField.mul (E r ⟨0, Nat.zero_lt_succ m⟩) (KField.inv (E r0 ⟨0, Nat.zero_lt_succ m⟩))) (E r0 j.succ)
                    = KField.mul (E r ⟨0, Nat.zero_lt_succ m⟩) (KField.mul (KField.inv (E r0 ⟨0, Nat.zero_lt_succ m⟩)) (E r0 j.succ)) :=
                      KField.mul_assoc _ _ _
                  _ = KField.mul (E r ⟨0, Nat.zero_lt_succ m⟩) (KField.mul (E r0 j.succ) (KField.inv (E r0 ⟨0, Nat.zero_lt_succ m⟩))) := by
                      rw [KField.mul_comm (KField.inv _) (E r0 j.succ)]
                  _ = KField.mul (KField.mul (E r0 j.succ) (KField.inv (E r0 ⟨0, Nat.zero_lt_succ m⟩))) (E r ⟨0, Nat.zero_lt_succ m⟩) :=
                      KField.mul_comm _ _
        rw [hsum_eq]
        exact hv' r
      intro j
      have hj := hfull v hker j.succ
      simp [v] at hj
      exact hj
    obtain ⟨sel', hsel'⟩ := ih E' hfull'
    let sel : Fin (m + 1) → Fin R := fun a =>
      if _h0 : a.val = 0 then r0 else sel' ⟨a.val - 1, by omega⟩
    refine ⟨sel, ?_⟩
    have h00 : E (sel ⟨0, Nat.zero_lt_succ m⟩) ⟨0, Nat.zero_lt_succ m⟩ = E r0 ⟨0, Nat.zero_lt_succ m⟩ := by
      simp [sel]
    rw [det_elim_row0_cols (fun a b => E (sel a) b) (by rw [h00]; exact hr0)]
    apply KField.mul_ne_zero (by rw [h00]; exact hr0)
    have hsub_eq : (fun a b : Fin m =>
        KField.sub (E (sel a.succ) b.succ)
          (KField.mul (KField.mul (E (sel ⟨0, Nat.zero_lt_succ m⟩) b.succ)
                        (KField.inv (E (sel ⟨0, Nat.zero_lt_succ m⟩) ⟨0, Nat.zero_lt_succ m⟩)))
                      (E (sel a.succ) ⟨0, Nat.zero_lt_succ m⟩))) =
        (fun a b : Fin m => E' (sel' a) b) := by
      funext a b
      have hsel0 : sel ⟨0, Nat.zero_lt_succ m⟩ = r0 := by simp only [sel, dite_true]
      have hsels : sel a.succ = sel' a := by
        simp only [sel, Fin.val_succ, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
      rw [hsel0, hsels]
    rw [hsub_eq]
    exact hsel'

end FullRankMinor

end DetAdjugateCramer

-- =============================================================================
-- 3. Lagrange Polynomiality Descent (Rational Curve -> Polynomial Curve)
-- =============================================================================

section LagrangeDescent

variable {K : Type} [KField K]

/-- Multiply a polynomial `p : KPoly K` by the linear factor `(X - c)`. -/
def mulLinear (c : K) (p : KPoly K) : KPoly K :=
  fun n =>
    match n with
    | 0 => KField.neg (KField.mul c (p 0))
    | n + 1 => KField.sub (p n) (KField.mul c (p (n + 1)))

theorem hasDegLe_mulLinear (c : K) {p : KPoly K} {d : Nat} (hp : HasDegLe p d) :
    HasDegLe (mulLinear c p) (d + 1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    change KField.sub (p n) (KField.mul c (p (n + 1))) = KField.zero
    rw [hp n (by omega), hp (n + 1) (by omega), KField.mul_zero, KField.sub_self]

theorem pEval_mulLinear (c : K) {p : KPoly K} {d : Nat} (hp : HasDegLe p d) (x : K) :
    pEval (mulLinear c p) (d + 1) x = KField.mul (KField.sub x c) (pEval p d x) := by
  let lin : KPoly K := fun n => if n = 0 then KField.neg c else if n = 1 then KField.one else KField.zero
  have hmul : mulLinear c p = pMul lin p := by
    funext n
    unfold mulLinear pMul lin
    cases n with
    | zero =>
      simp only [finSum, Fin.val_last, KField.zero_add, ite_true, Nat.sub_zero, KField.neg_mul]
    | succ n =>
      rw [finSum_succ_first, finSum_succ_first]
      have hrest : finSum (fun i : Fin n =>
          KField.mul (if i.succ.succ.val = 0 then KField.neg c else if i.succ.succ.val = 1 then KField.one else KField.zero)
                     (p (n + 1 - i.succ.succ.val))) = KField.zero := by
        refine Eq.trans ?_ (finSum_zero n)
        apply finSum_congr; intro i
        have h0 : i.succ.succ.val ≠ 0 := by simp
        have h1 : i.succ.succ.val ≠ 1 := by simp
        rw [ite_f h0, ite_f h1, KField.zero_mul]
      rw [hrest, KField.add_zero]
      simp only [Fin.val_zero, Fin.val_succ, ite_true, Nat.sub_zero, Nat.add_sub_cancel,
                 show (1 : Nat) ≠ 0 by omega, ite_false, KField.one_mul, KField.neg_mul]
      change KField.sub (p n) (KField.mul c (p (n + 1))) =
             KField.add (KField.neg (KField.mul c (p (n + 1)))) (p n)
      rw [KField.add_comm]; rfl
  have hlin_deg : HasDegLe lin 1 := by
    intro n hn; unfold lin; rw [ite_f (by omega), ite_f (by omega)]
  have hlin_eval : pEval lin 1 x = KField.sub x c := by
    unfold pEval evalPoly lin
    simp only [finSum, KField.zero_add, Fin.val_castSucc, Fin.val_last,
               ite_true, show (1 : Nat) ≠ 0 by omega, ite_false,
               KField.kpow, KField.mul_one, KField.one_mul]
    rw [KField.add_comm]; rfl
  rw [hmul, Nat.add_comm d 1, pEval_pMul hlin_deg hp x, hlin_eval]

/-- Build the product polynomial `∏_{y ∈ ys} (X - y)` as a `KPoly K` of degree `≤ ys.length`. -/
def prodLinear : List K → KPoly K
  | [] => pOne
  | y :: ys => mulLinear y (prodLinear ys)

theorem hasDegLe_prodLinear (ys : List K) : HasDegLe (prodLinear ys) ys.length := by
  induction ys with
  | nil => exact hasDegLe_pOne 0
  | cons y ys ih =>
    simp only [prodLinear, List.length_cons]
    exact hasDegLe_mulLinear y ih

theorem pEval_prodLinear_mem (ys : List K) (x : K) (hx : x ∈ ys) :
    pEval (prodLinear ys) ys.length x = KField.zero := by
  induction ys with
  | nil => cases hx
  | cons y ys ih =>
    simp only [prodLinear, List.length_cons]
    rw [pEval_mulLinear y (hasDegLe_prodLinear ys) x]
    cases hx with
    | head => rw [KField.sub_self, KField.zero_mul]
    | tail _ hmem => rw [ih hmem, KField.mul_zero]

theorem pEval_prodLinear_not_mem (ys : List K) (x : K) (hx : x ∉ ys) :
    pEval (prodLinear ys) ys.length x ≠ KField.zero := by
  induction ys with
  | nil =>
    simp only [prodLinear, List.length_nil]
    rw [pEval_pOne]
    exact KField.zero_ne_one.symm
  | cons y ys ih =>
    simp only [prodLinear, List.length_cons]
    rw [pEval_mulLinear y (hasDegLe_prodLinear ys) x]
    have hxy : x ≠ y := fun h => hx (by rw [h]; exact List.mem_cons_self)
    have hsub : KField.sub x y ≠ KField.zero := fun h => hxy (KField.sub_eq_zero.mp h)
    have htl : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    exact KField.mul_ne_zero hsub (ih htl)

/-- Explicit Lagrange basis polynomials over any field `K` for `k` pairwise distinct points `x`. -/
noncomputable def lagrangeBasis {k : Nat} (x : Fin k → K)
    (a : Fin k) : Fin k → K :=
  let others : List K := ((List.finRange k).filter (fun b => decide (b ≠ a))).map x
  let num : KPoly K := prodLinear others
  let den : K := pEval num others.length (x a)
  fun e => KField.mul (KField.inv den) (num e.val)

theorem list_filter_ne_length {k : Nat} (a : Fin k) :
    ((List.finRange k).filter (fun b => decide (b ≠ a))).length + 1 = k := by
  have hfilt_not : ∀ xs : List (Fin k), a ∉ xs → xs.filter (fun b => decide (b ≠ a)) = xs := by
    intro xs hnot
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      have hy : y ≠ a := fun h => hnot (by rw [h]; exact List.mem_cons_self)
      simp only [List.filter, hy, ne_eq, not_false_eq_true, decide_true]
      congr 1
      exact ih (fun h => hnot (List.mem_cons_of_mem y h))
  have hpart : ∀ L : List (Fin k), L.Nodup → a ∈ L →
      (L.filter (fun b => decide (b ≠ a))).length + 1 = L.length := by
    intro L hnd ha
    induction L with
    | nil => cases ha
    | cons hd tl ih =>
      have hcons := List.nodup_cons.mp hnd
      by_cases hda : hd = a
      · have hnot : a ∉ tl := by rw [← hda]; exact hcons.1
        simp only [List.filter, hda, ne_eq, not_true_eq_false, decide_false, hfilt_not tl hnot, List.length_cons]
      · have hmem_tl : a ∈ tl := by
          cases ha with
          | head => exact absurd rfl hda
          | tail _ h => exact h
        have hhd : decide (hd ≠ a) = true := decide_eq_true hda
        simp only [List.filter, hhd, List.length_cons]
        have hrec := ih hcons.2 hmem_tl
        omega
  have h := hpart (List.finRange k) (List.nodup_finRange k) (List.mem_finRange a)
  rw [List.length_finRange] at h
  exact h

theorem lagrangeBasis_eval {k : Nat} (x : Fin k → K)
    (hx : ∀ a b : Fin k, a ≠ b → x a ≠ x b) (a b : Fin k) :
    evalPolyLt (lagrangeBasis x a) (x b) = if b = a then KField.one else KField.zero := by
  let others : List K := ((List.finRange k).filter (fun c => decide (c ≠ a))).map x
  have hlen : others.length + 1 = k := by
    unfold others; rw [List.length_map]; exact list_filter_ne_length a
  let num : KPoly K := prodLinear others
  let den : K := pEval num others.length (x a)
  have hxa_not : x a ∉ others := by
    intro hm
    unfold others at hm
    rw [List.mem_map] at hm
    obtain ⟨c, hc, hxc⟩ := hm
    have hcne : c ≠ a := of_decide_eq_true (List.mem_filter.mp hc).2
    exact hx c a hcne hxc
  have hden_ne : den ≠ KField.zero := pEval_prodLinear_not_mem others (x a) hxa_not
  have heval_eq : evalPolyLt (lagrangeBasis x a) (x b) =
      KField.mul (KField.inv den) (pEval num others.length (x b)) := by
    unfold lagrangeBasis evalPolyLt
    have hmul : finSum (fun e : Fin k => KField.mul (KField.mul (KField.inv den) (num e.val)) (KField.kpow (x b) e.val)) =
        KField.mul (KField.inv den) (finSum (fun e : Fin k => KField.mul (num e.val) (KField.kpow (x b) e.val))) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro e; exact KField.mul_assoc _ _ _
    rw [hmul]
    congr 1
    unfold pEval evalPoly
    have hreidx : ∀ (p q : Nat) (hpq : p = q) (g : Nat → K),
        finSum (fun i : Fin p => g i.val) = finSum (fun i : Fin q => g i.val) := by
      intro p q hpq g; subst hpq; rfl
    exact hreidx k (others.length + 1) hlen.symm (fun n => KField.mul (num n) (KField.kpow (x b) n))
  rw [heval_eq]
  by_cases hba : b = a
  · subst hba
    rw [ite_t rfl]
    exact KField.inv_mul_cancel hden_ne
  · rw [ite_f hba]
    have hxb_mem : x b ∈ others := by
      unfold others; rw [List.mem_map]
      exact ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hba⟩, rfl⟩
    rw [pEval_prodLinear_mem others (x b) hxb_mem, KField.mul_zero]

/-- Curve word as a `KPoly K` of degree `≤ d`. -/
def uPoly (C : FRSCode K) {d : Nat} (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (j : Fin C.M) (i : Fin C.s) : KPoly K :=
  fun n => if h : n < d + 1 then u ⟨n, h⟩ j i else KField.zero

theorem hasDegLe_uPoly (C : FRSCode K) {d : Nat} (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (j : Fin C.M) (i : Fin C.s) : HasDegLe (uPoly C u j i) d := by
  intro n hn; unfold uPoly; rw [dite_f (by omega)]

theorem pEval_uPoly (C : FRSCode K) {d : Nat} (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (j : Fin C.M) (i : Fin C.s) (r : K) :
    pEval (uPoly C u j i) d r = evalCurveWord u r j i := by
  unfold pEval evalPoly uPoly evalCurveWord
  apply finSum_congr; intro l
  simp only [l.isLt, dite_true]

/-- Codeword curve `F : Fin (d + 1) → Fin C.k → K` as `Fin C.k → KPoly K` of degree `≤ d`. -/
def curvePoly (C : FRSCode K) {d : Nat} (F : Fin (d + 1) → Fin C.k → K) (e : Fin C.k) : KPoly K :=
  fun n => if h : n < d + 1 then F ⟨n, h⟩ e else KField.zero

theorem hasDegLe_curvePoly (C : FRSCode K) {d : Nat} (F : Fin (d + 1) → Fin C.k → K) (e : Fin C.k) :
    HasDegLe (curvePoly C F e) d := by
  intro n hn; unfold curvePoly; rw [dite_f (by omega)]

theorem pEval_curvePoly (C : FRSCode K) {d : Nat} (F : Fin (d + 1) → Fin C.k → K) (e : Fin C.k) (r : K) :
    pEval (curvePoly C F e) d r = evalCurvePoly F r e := by
  unfold pEval evalPoly curvePoly evalCurvePoly
  apply finSum_congr; intro l
  simp only [l.isLt, dite_true]

/-- Formal `K[Z]` evaluation of a polynomial-coefficient codeword `N : Fin C.k → KPoly K` at `(j, i)`. -/
def polyEncode (C : FRSCode K) (N : Fin C.k → KPoly K) (j : Fin C.M) (i : Fin C.s) : KPoly K :=
  CRing.cSum (fun e : Fin C.k => pScale (KField.kpow (frsPoint C j i) e.val) (N e))

theorem hasDegLe_polyEncode (C : FRSCode K) {deg : Nat} (N : Fin C.k → KPoly K)
    (hN : ∀ e, HasDegLe (N e) deg) (j : Fin C.M) (i : Fin C.s) :
    HasDegLe (polyEncode C N j i) deg :=
  hasDegLe_cSum _ (fun e => hasDegLe_pScale _ (hN e))

theorem polyEncode_apply (C : FRSCode K) (N : Fin C.k → KPoly K) (j : Fin C.M) (i : Fin C.s) (ez : Nat) :
    polyEncode C N j i ez = evalPolyLt (fun e : Fin C.k => N e ez) (frsPoint C j i) := by
  unfold polyEncode evalPolyLt
  rw [cSum_poly_apply]
  apply finSum_congr; intro e
  unfold pScale; exact KField.mul_comm _ _

theorem pEval_polyEncode (C : FRSCode K) {deg : Nat} (N : Fin C.k → KPoly K)
    (j : Fin C.M) (i : Fin C.s) (r : K) :
    pEval (polyEncode C N j i) deg r = frsEncode C (fun e => pEval (N e) deg r) j i := by
  unfold polyEncode frsEncode evalPolyLt
  rw [pEval_cSum, cSum_eq_finSum]
  apply finSum_congr; intro e
  rw [pEval_pScale, KField.mul_comm]

theorem polyEncode_pMul_left (C : FRSCode K) (D : KPoly K) (N : Fin C.k → KPoly K)
    (j : Fin C.M) (i : Fin C.s) :
    polyEncode C (fun e => pMul D (N e)) j i = pMul D (polyEncode C N j i) := by
  unfold polyEncode
  change CRing.cSum (fun e : Fin C.k => pScale (KField.kpow (frsPoint C j i) e.val) (CRing.mul D (N e))) =
         CRing.mul D (CRing.cSum (fun e : Fin C.k => pScale (KField.kpow (frsPoint C j i) e.val) (N e)))
  rw [CRing.cSum_mul_left]
  apply CRing.cSum_congr; intro e
  rw [pScale_eq_pMul_pConst, pScale_eq_pMul_pConst]
  change CRing.mul (pConst _) (CRing.mul D (N e)) = CRing.mul D (CRing.mul (pConst _) (N e))
  rw [← CRing.mul_assoc, CRing.mul_comm (pConst _) D, CRing.mul_assoc]

/-- **LAGRANGE POLYNOMIALITY DESCENT:**
    If a rational curve `N(Z, X) / D(Z)` (`D != 0`) agrees formally in `K[Z]` with `u(Z)` on a
    nodup block list `S_star` with `C.k ≤ S_star.length * C.s`, then there exists a genuine
    degree-`≤ d` polynomial curve `F : Fin (d + 1) → Fin C.k → K` such that:
    1. `∀ j ∈ S_star, j ∈ globalAgreeBlocks C u F`, AND
    2. `N(Z, X) = D(Z) * F(Z, X)` identically in `K[Z][X]`! -/
theorem rational_agreeing_implies_poly_curve (C : FRSCode K) {d degD : Nat}
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (D : KPoly K) (hD_deg : HasDegLe D degD) (hD_ne : ∃ n, D n ≠ KField.zero)
    (N : Fin C.k → KPoly K)
    (S_star : List (Fin C.M)) (hS_nd : S_star.Nodup) (hS_len : C.k ≤ S_star.length * C.s)
    (hS_agr : ∀ j ∈ S_star, ∀ i : Fin C.s, ∀ ez : Nat,
      polyEncode C N j i ez = pMul D (uPoly C u j i) ez) :
    ∃ F : Fin (d + 1) → Fin C.k → K,
      (∀ j ∈ S_star, j ∈ globalAgreeBlocks C u F) ∧
      (∀ (e : Fin C.k) (ez : Nat), N e ez = pMul D (curvePoly C F e) ez) := by
  -- Flatten `S_star` into `S_star.length * C.s ≥ C.k` pairs `(j, i)` with pairwise distinct evaluation points!
  let pts : List (Fin C.M × Fin C.s) :=
    S_star.flatMap (fun j => (List.finRange C.s).map (fun i => (j, i)))
  have hpts_len : pts.length = S_star.length * C.s := by
    have hgo : ∀ L : List (Fin C.M),
        (L.flatMap (fun j => (List.finRange C.s).map (fun i => (j, i)))).length = L.length * C.s := by
      intro L; induction L with
      | nil => simp
      | cons j0 tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
                   List.length_cons, Nat.succ_mul, ih, Nat.add_comm]
    exact hgo S_star
  have hpts_mem : ∀ p ∈ pts, p.1 ∈ S_star := by
    intro p hp
    simp only [pts, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨j, hj, i, _, rfl⟩ := hp
    exact hj
  have hpts_nd : pts.Nodup := by
    have hgo : ∀ L : List (Fin C.M), L.Nodup →
        (L.flatMap (fun j => (List.finRange C.s).map (fun i => (j, i)))).Nodup := by
      intro L hL; induction L with
      | nil => simp
      | cons j0 tl ih =>
        have hc := List.nodup_cons.mp hL
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hc.2, ?_⟩
        · have hmap : ∀ Is : List (Fin C.s), Is.Nodup → (Is.map (fun i => (j0, i))).Nodup := by
            intro Is hIs; induction Is with
            | nil => simp
            | cons i0 itl ihi =>
              have hi := List.nodup_cons.mp hIs
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihi hi.2⟩
              intro hm; rw [List.mem_map] at hm
              obtain ⟨i1, hi1, heq⟩ := hm
              have : i1 = i0 := (Prod.mk.inj heq).2
              subst this; exact hi.1 hi1
          exact hmap _ (List.nodup_finRange C.s)
        · intro u1 hu1 v1 hv1 heq
          subst heq
          rw [List.mem_map] at hu1; obtain ⟨_, _, rfl⟩ := hu1
          rw [List.mem_flatMap] at hv1; obtain ⟨j1, hj1, hv2⟩ := hv1
          rw [List.mem_map] at hv2; obtain ⟨_, _, heq2⟩ := hv2
          have : j1 = j0 := (Prod.mk.inj heq2).1
          subst this; exact hc.1 hj1
    exact hgo S_star hS_nd
  -- Extract the first `C.k` pairs and their pairwise distinct evaluation points!
  let Pk : Fin C.k → Fin C.M × Fin C.s := fun a => pts.get ⟨a.val, by omega⟩
  let x : Fin C.k → K := fun a => frsPoint C (Pk a).1 (Pk a).2
  have hpts_get_inj : ∀ (i j : Fin pts.length), pts.get i = pts.get j → i = j := by
    have hgo : ∀ (L : List (Fin C.M × Fin C.s)), L.Nodup →
        ∀ (i j : Fin L.length), L.get i = L.get j → i = j := by
      intro L hL
      induction L with
      | nil => intro i; exact Fin.elim0 i
      | cons hd tl ih =>
        have hc := List.nodup_cons.mp hL
        intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j' =>
            exfalso
            have hmem : tl.get j' ∈ tl := List.get_mem tl j'
            have heq : hd = tl.get j' := hij
            rw [← heq] at hmem
            exact hc.1 hmem
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            exfalso
            have hmem : tl.get i' ∈ tl := List.get_mem tl i'
            have heq : tl.get i' = hd := hij
            rw [heq] at hmem
            exact hc.1 hmem
          | succ j' =>
            exact congrArg Fin.succ (ih hc.2 i' j' hij)
    exact hgo pts hpts_nd
  have hx_inj : ∀ a b : Fin C.k, a ≠ b → x a ≠ x b := by
    intro a b hab hxeq
    have hpeq := C.hpts_distinct (Pk a).1 (Pk b).1 (Pk a).2 (Pk b).2 hxeq
    have hp_eq : Pk a = Pk b := Prod.ext hpeq.1 hpeq.2
    have hidx := hpts_get_inj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hp_eq
    have hval : a.val = b.val := congrArg (fun z : Fin pts.length => z.val) hidx
    exact hab (Fin.ext hval)
  -- Construct the explicit degree-`≤ d` Lagrange interpolant curve `F`:
  let F : Fin (d + 1) → Fin C.k → K := fun l e =>
    finSum (fun a : Fin C.k => KField.mul (u l (Pk a).1 (Pk a).2) (lagrangeBasis x a e))
  have hF_eval : ∀ (l : Fin (d + 1)) (b : Fin C.k),
      evalPolyLt (F l) (x b) = u l (Pk b).1 (Pk b).2 := by
    intro l b
    unfold F evalPolyLt
    have hswap : finSum (fun e : Fin C.k =>
        KField.mul (finSum (fun a : Fin C.k => KField.mul (u l (Pk a).1 (Pk a).2) (lagrangeBasis x a e)))
                   (KField.kpow (x b) e.val)) =
        finSum (fun a : Fin C.k =>
          KField.mul (u l (Pk a).1 (Pk a).2) (evalPolyLt (lagrangeBasis x a) (x b))) := by
      have h1 : finSum (fun e : Fin C.k =>
          KField.mul (finSum (fun a : Fin C.k => KField.mul (u l (Pk a).1 (Pk a).2) (lagrangeBasis x a e)))
                     (KField.kpow (x b) e.val)) =
          finSum (fun e : Fin C.k =>
            finSum (fun a : Fin C.k =>
              KField.mul (u l (Pk a).1 (Pk a).2) (KField.mul (lagrangeBasis x a e) (KField.kpow (x b) e.val)))) := by
        apply finSum_congr; intro e
        rw [← finSum_mul_right]
        apply finSum_congr; intro a
        exact KField.mul_assoc _ _ _
      rw [h1, finSum_comm]
      apply finSum_congr; intro a
      exact finSum_mul_left _ _
    rw [hswap, ← cSum_eq_finSum]
    have hcongr : CRing.cSum (fun a : Fin C.k =>
        KField.mul (u l (Pk a).1 (Pk a).2) (evalPolyLt (lagrangeBasis x a) (x b))) =
        CRing.cSum (fun a : Fin C.k => if a = b then u l (Pk b).1 (Pk b).2 else KField.zero) := by
      apply CRing.cSum_congr; intro a
      rw [lagrangeBasis_eval x hx_inj a b]
      by_cases hab : a = b
      · subst hab; rw [ite_t rfl, ite_t rfl, KField.mul_one]
      · rw [ite_f (Ne.symm hab), ite_f hab, KField.mul_zero]
    rw [hcongr]
    exact CRing.cSum_single b (u l (Pk b).1 (Pk b).2)
  have hN_eq : ∀ (e : Fin C.k) (ez : Nat), N e ez = pMul D (curvePoly C F e) ez := by
    intro e ez
    let diffX : Fin C.k → K := fun e' => KField.sub (N e' ez) (pMul D (curvePoly C F e') ez)
    have hroots : ∀ b : Fin C.k, evalPolyLt diffX (x b) = KField.zero := by
      intro b
      unfold diffX
      have hlin : evalPolyLt (fun e' => KField.sub (N e' ez) (pMul D (curvePoly C F e') ez)) (x b) =
          KField.sub (evalPolyLt (fun e' => N e' ez) (x b))
                     (evalPolyLt (fun e' => pMul D (curvePoly C F e') ez) (x b)) := by
        unfold evalPolyLt
        rw [← finSum_sub]
        apply finSum_congr; intro e'
        exact KField.right_distrib_sub _ _ _
      rw [hlin]
      apply KField.sub_eq_zero.mpr
      have hlhs : evalPolyLt (fun e' => N e' ez) (x b) = pMul D (uPoly C u (Pk b).1 (Pk b).2) ez := by
        rw [← polyEncode_apply]
        exact hS_agr (Pk b).1 (hpts_mem (Pk b) (List.get_mem pts _)) (Pk b).2 ez
      have hrhs : evalPolyLt (fun e' => pMul D (curvePoly C F e') ez) (x b) =
          pMul D (polyEncode C (curvePoly C F) (Pk b).1 (Pk b).2) ez := by
        rw [← polyEncode_apply, polyEncode_pMul_left]
      rw [hlhs, hrhs]
      have hpeq : polyEncode C (curvePoly C F) (Pk b).1 (Pk b).2 = uPoly C u (Pk b).1 (Pk b).2 := by
        funext n
        rw [polyEncode_apply]
        unfold curvePoly uPoly
        by_cases hn : n < d + 1
        · rw [dite_t hn]
          have hcongr : evalPolyLt (fun e' => if h : n < d + 1 then F ⟨n, h⟩ e' else KField.zero) (x b) =
              evalPolyLt (F ⟨n, hn⟩) (x b) := by
            unfold evalPolyLt; apply finSum_congr; intro e'; simp only [hn, dite_true]
          rw [hcongr]
          exact hF_eval ⟨n, hn⟩ b
        · rw [dite_f hn]
          unfold evalPolyLt
          refine Eq.trans ?_ (finSum_zero C.k)
          apply finSum_congr; intro e'; simp only [hn, dite_false, KField.zero_mul]
      rw [hpeq]
    have hdiff_zero : ∀ e' : Fin C.k, diffX e' = KField.zero := by
      apply Classical.byContradiction
      intro hne
      have hex : ∃ e' : Fin C.k, diffX e' ≠ KField.zero :=
        Classical.byContradiction fun hno => hne (fun e' => Classical.byContradiction fun h => hno ⟨e', h⟩)
      let xlist : List K := (List.finRange C.k).map x
      have hxnd : xlist.Nodup := by
        have hgo : ∀ L : List (Fin C.k), L.Nodup → (L.map x).Nodup := by
          intro L hL; induction L with
          | nil => simp
          | cons a tl ih =>
            have hc := List.nodup_cons.mp hL
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hc.2⟩
            intro hm; rw [List.mem_map] at hm
            obtain ⟨b, hb, hba⟩ := hm
            have : b = a := Classical.byContradiction fun h => hx_inj b a h hba
            subst this; exact hc.1 hb
        exact hgo _ (List.nodup_finRange C.k)
      have hlt := evalPolyLt_roots_lt C.hk_pos diffX hex xlist hxnd (fun r hr => by
        rw [List.mem_map] at hr; obtain ⟨b, _, rfl⟩ := hr; exact hroots b)
      have hlen_x : xlist.length = C.k := by simp [xlist]
      rw [hlen_x] at hlt
      have hk := C.hk_pos
      omega
    exact KField.sub_eq_zero.mp (hdiff_zero e)
  refine ⟨F, ?_, hN_eq⟩
  intro j hj
  rw [mem_globalAgreeBlocks]
  intro l i
  have hmul_eq : ∀ ez : Nat,
      pMul D (polyEncode C (curvePoly C F) j i) ez = pMul D (uPoly C u j i) ez := by
    intro ez
    rw [← polyEncode_pMul_left]
    have hfun : (fun e : Fin C.k => pMul D (curvePoly C F e)) = N :=
      funext (fun e => funext (fun n => (hN_eq e n).symm))
    rw [hfun]
    exact hS_agr j hj i ez
  have hcancel := pMul_left_cancel hD_deg
    (hasDegLe_polyEncode C (curvePoly C F) (hasDegLe_curvePoly C F) j i)
    (hasDegLe_uPoly C u j i) hD_ne hmul_eq l.val
  rw [polyEncode_apply] at hcancel
  unfold uPoly at hcancel
  rw [dite_t l.isLt] at hcancel
  rw [← hcancel]
  unfold frsEncode evalPolyLt curvePoly
  apply finSum_congr; intro e
  simp only [l.isLt, dite_true]

end LagrangeDescent

-- =============================================================================
-- 4. Step 1: K[Z] Bivariate Curve Interpolation (D_Z >= 1, Arbitrary Char)
-- =============================================================================

section PolyInterpolation

variable {K : Type} [KField K]

/-- Convert a bounded coefficient table `Fin (deg + 1) → K` to a `KPoly K`. -/
def finToPoly {deg : Nat} (c : Fin (deg + 1) → K) : KPoly K :=
  fun n => if h : n < deg + 1 then c ⟨n, h⟩ else KField.zero

theorem hasDegLe_finToPoly {deg : Nat} (c : Fin (deg + 1) → K) :
    HasDegLe (finToPoly c) deg := by
  intro n hn; unfold finToPoly; rw [dite_f (by omega)]

theorem pEval_finToPoly {deg : Nat} (c : Fin (deg + 1) → K) (r : K) :
    pEval (finToPoly c) deg r = evalPoly c r := by
  unfold pEval evalPoly finToPoly
  apply finSum_congr; intro i
  simp only [i.isLt, dite_true]

/-- **STEP 1 (K[Z] CURVE INTERPOLATION EXISTENCE, PAPER 1 APPENDIX A.2):**
    Under Paper 1 Eq. (eq:thmB-cond), there exist polynomials `A0(Z, X)` (`deg_X < D + k`,
    `deg_Z ≤ D_Z + d`) and `A1(Z, X), ..., At(Z, X)` (`deg_X ≤ D`, `deg_Z ≤ D_Z`) with
    `(A1, ..., At) ≠ 0` such that the formal `K[Z]` window identity vanishes on all `M * (s - t + 1)`
    length-`t` shift windows! Works over ANY field `K` (prime or characteristic 2). -/
theorem frs_poly_curve_interpolation_exists (C : FRSCode K) {t d D_Z D : Nat}
    (ht_pos : 1 ≤ t) (ht_le : t ≤ C.s)
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (hsurplus_pos : C.M * (C.s - t + 1) < (t + 1) * D + C.k + t)
    (hDZ_exist : d * (C.M * (C.s - t + 1) - (D + C.k)) <
      ((t + 1) * D + C.k + t - C.M * (C.s - t + 1)) * (D_Z + 1))
    (hnondeg : D + C.k ≤ C.M * (C.s - t + 1)) :
    ∃ (A0 : Fin (D + C.k) → Fin (D_Z + d + 1) → K)
      (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K),
      (∃ (i : Fin t) (ex : Fin (D + 1)) (ez : Fin (D_Z + 1)), Ai i ex ez ≠ KField.zero) ∧
      ∀ (j : Fin C.M) (w : Fin (C.s - t + 1)) (r : K),
        let x := frsPoint C j ⟨w.val, by have := w.isLt; omega⟩
        KField.add
          (evalPolyLt (fun ex => evalPoly (A0 ex) r) x)
          (finSum (fun i : Fin t =>
            KField.mul (evalPoly (fun ex => evalPoly (Ai i ex) r) x)
              (evalCurveWord u r j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩))) =
          KField.zero := by
  let W := C.s - t + 1
  have hW_pos : 0 < W := by omega
  have hW_le : W ≤ C.s := by omega
  let nA0 := D + C.k
  let nAi := D + 1
  let nZ0 := D_Z + d + 1
  let nZi := D_Z + 1
  have hnA0_pos : 0 < nA0 := by have := C.hk_pos; omega
  have hnAi_pos : 0 < nAi := by omega
  have hnZ0_pos : 0 < nZ0 := by omega
  have hnZi_pos : 0 < nZi := by omega
  let nrows := C.M * W * nZ0
  let ncols := nA0 * nZ0 + t * (nAi * nZi)
  -- Verify `nrows < ncols` directly from `hsurplus_pos`, `hDZ_exist`, `hnondeg`!
  have hunder : nrows < ncols := by
    have hsum_eq : nA0 + t * nAi = (t + 1) * D + C.k + t := by
      dsimp only [nA0, nAi]
      rw [Nat.mul_succ, Nat.succ_mul]
      omega
    have hZ0_eq : nZ0 = nZi + d := by dsimp only [nZ0, nZi]; omega
    have hcol_eq : ncols = (nA0 + t * nAi) * nZi + d * nA0 := by
      dsimp only [ncols]
      rw [hZ0_eq, Nat.mul_add nA0 nZi d, ← Nat.mul_assoc t nAi nZi,
          Nat.add_mul nA0 (t * nAi) nZi, Nat.mul_comm nA0 d]
      omega
    have hrow_eq : nrows = (C.M * W) * nZi + d * nA0 + d * (C.M * W - nA0) := by
      dsimp only [nrows]
      rw [hZ0_eq, Nat.mul_add, Nat.mul_comm (C.M * W) d, Nat.add_assoc, ← Nat.mul_add]
      have hnon : nA0 ≤ C.M * W := hnondeg
      rw [Nat.add_sub_cancel' hnon]
    have hdiff_mul : (nA0 + t * nAi) * nZi = (C.M * W) * nZi + ((nA0 + t * nAi) - C.M * W) * nZi := by
      rw [← Nat.add_mul]
      have hsurp : C.M * W < nA0 + t * nAi := by rw [hsum_eq]; exact hsurplus_pos
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hsurp)]
    rw [hcol_eq, hrow_eq, hdiff_mul, hsum_eq]
    have hdz : d * (C.M * W - nA0) < ((t + 1) * D + C.k + t - C.M * W) * nZi := hDZ_exist
    omega
  -- Row index encoding: `rowIdx j w ez = (j * W + w) * nZ0 + ez`
  let rowIdx : Fin C.M → Fin W → Fin nZ0 → Fin nrows := fun j w ez =>
    ⟨(j.val * W + w.val) * nZ0 + ez.val, by
      have h1 : j.val * W + w.val < C.M * W := by
        calc j.val * W + w.val < j.val * W + W := Nat.add_lt_add_left w.isLt _
          _ = (j.val + 1) * W := by rw [Nat.succ_mul]
          _ ≤ C.M * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt j.isLt)
      calc (j.val * W + w.val) * nZ0 + ez.val
          < (j.val * W + w.val) * nZ0 + nZ0 := Nat.add_lt_add_left ez.isLt _
        _ = (j.val * W + w.val + 1) * nZ0 := by rw [Nat.succ_mul]
        _ ≤ (C.M * W) * nZ0 := Nat.mul_le_mul_right nZ0 (Nat.succ_le_of_lt h1)⟩
  let rowToJ : Fin nrows → Fin C.M := fun r =>
    ⟨(r.val / nZ0) / W, by
      have h1 : r.val / nZ0 < C.M * W :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq r.isLt (Nat.mul_comm (C.M * W) nZ0))
      exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm C.M W))⟩
  let rowToW : Fin nrows → Fin W := fun r => ⟨(r.val / nZ0) % W, Nat.mod_lt _ hW_pos⟩
  let rowToZ : Fin nrows → Fin nZ0 := fun r => ⟨r.val % nZ0, Nat.mod_lt _ hnZ0_pos⟩
  -- Build the `nrows × ncols` homogeneous linear system!
  let Mat : Fin nrows → Fin ncols → K := fun r c =>
    let j := rowToJ r
    let w := rowToW r
    let ez := rowToZ r
    let x := frsPoint C j ⟨w.val, by have := w.isLt; omega⟩
    if _hc : c.val < nA0 * nZ0 then
      let cex := c.val / nZ0
      let cez := c.val % nZ0
      if cez = ez.val then KField.kpow x cex else KField.zero
    else
      let off := c.val - nA0 * nZ0
      let ci := off / (nAi * nZi)
      let rem := off % (nAi * nZi)
      let cex := rem / nZi
      let cq := rem % nZi
      if h : ci < t ∧ cq ≤ ez.val ∧ ez.val - cq < d + 1 then
        KField.mul (KField.kpow x cex)
          (u ⟨ez.val - cq, h.2.2⟩ j ⟨w.val + ci, by have := w.isLt; have := h.1; omega⟩)
      else KField.zero
  -- Solve by constructive Gaussian elimination!
  obtain ⟨v, ⟨c0, hc0⟩, hv⟩ := exists_nonzero_nullspace hunder Mat
  -- Unpack `v` into `A0` and `Ai`!
  let A0 : Fin nA0 → Fin nZ0 → K := fun ex ez =>
    v ⟨ex.val * nZ0 + ez.val, by
      have h1 : ex.val * nZ0 + ez.val < nA0 * nZ0 := by
        calc ex.val * nZ0 + ez.val < ex.val * nZ0 + nZ0 := Nat.add_lt_add_left ez.isLt _
          _ = (ex.val + 1) * nZ0 := by rw [Nat.succ_mul]
          _ ≤ nA0 * nZ0 := Nat.mul_le_mul_right nZ0 (Nat.succ_le_of_lt ex.isLt)
      exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)⟩
  let Ai : Fin t → Fin nAi → Fin nZi → K := fun i ex q =>
    v ⟨nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val, by
      have h1 : i.val * nAi + ex.val < t * nAi := by
        calc i.val * nAi + ex.val < i.val * nAi + nAi := Nat.add_lt_add_left ex.isLt _
          _ = (i.val + 1) * nAi := by rw [Nat.succ_mul]
          _ ≤ t * nAi := Nat.mul_le_mul_right nAi (Nat.succ_le_of_lt i.isLt)
      have h2 : (i.val * nAi + ex.val) * nZi + q.val < t * (nAi * nZi) := by
        calc (i.val * nAi + ex.val) * nZi + q.val
            < (i.val * nAi + ex.val) * nZi + nZi := Nat.add_lt_add_left q.isLt _
          _ = (i.val * nAi + ex.val + 1) * nZi := by rw [Nat.succ_mul]
          _ ≤ (t * nAi) * nZi := Nat.mul_le_mul_right nZi (Nat.succ_le_of_lt h1)
          _ = t * (nAi * nZi) := Nat.mul_assoc t nAi nZi
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_left h2 _⟩
  -- For every `(j, w, ez)`, unpack row `(j, w, ez)` into exact `K[Z]` coefficient vanishing!
  have hcoeff_eq : ∀ (j : Fin C.M) (w : Fin W) (ez : Fin nZ0),
      let x := frsPoint C j ⟨w.val, by have := w.isLt; omega⟩
      KField.add
        (evalPolyLt (fun ex => A0 ex ez) x)
        (finSum (fun i : Fin t =>
          pMul (finToPoly (fun q : Fin nZi => evalPoly (fun ex => Ai i ex q) x))
               (uPoly C u j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩) ez.val)) =
        KField.zero := by
    intro j w ez
    let r := rowIdx j w ez
    have hrZ : rowToZ r = ez := by
      apply Fin.ext
      simp only [rowToZ, r, rowIdx]
      rw [Nat.mul_comm (j.val * W + w.val) nZ0, Nat.mul_add_mod, Nat.mod_eq_of_lt ez.isLt]
    have hdiv1 : r.val / nZ0 = j.val * W + w.val := by
      simp only [r, rowIdx]
      rw [Nat.mul_comm (j.val * W + w.val) nZ0, Nat.mul_add_div hnZ0_pos, Nat.div_eq_of_lt ez.isLt, Nat.add_zero]
    have hrJ : rowToJ r = j := by
      apply Fin.ext
      simp only [rowToJ, hdiv1]
      rw [Nat.mul_comm j.val W, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt w.isLt, Nat.add_zero]
    have hrW : rowToW r = w := by
      apply Fin.ext
      simp only [rowToW, hdiv1]
      rw [Nat.mul_comm j.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
    let x := frsPoint C j ⟨w.val, by have := w.isLt; omega⟩
    have hvr := hv r
    -- Express `Mat r c * v c` pointwise as Kronecker sum over `ex : Fin nA0` + `(i, ex, q)`!
    have hpt : ∀ c : Fin ncols,
        KField.mul (Mat r c) (v c) =
          KField.add
            (finSum (fun ex : Fin nA0 =>
              if c.val = ex.val * nZ0 + ez.val then KField.mul (A0 ex ez) (KField.kpow x ex.val) else KField.zero))
            (finSum (fun i : Fin t =>
              finSum (fun q : Fin nZi =>
                finSum (fun ex : Fin nAi =>
                  if c.val = nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val then
                    if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
                      KField.mul (KField.mul (Ai i ex q) (KField.kpow x ex.val))
                        (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
                    else KField.zero
                  else KField.zero)))) := by
      intro c
      by_cases hc : c.val < nA0 * nZ0
      · -- First block (`A0`)
        have h2z : finSum (fun i : Fin t => finSum (fun q : Fin nZi => finSum (fun ex : Fin nAi =>
            if c.val = nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val then
              if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
                KField.mul (KField.mul (Ai i ex q) (KField.kpow x ex.val))
                  (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
              else KField.zero
            else KField.zero))) = KField.zero := by
          refine Eq.trans ?_ (finSum_zero t)
          apply finSum_congr; intro i
          refine Eq.trans ?_ (finSum_zero nZi)
          apply finSum_congr; intro q
          refine Eq.trans ?_ (finSum_zero nAi)
          apply finSum_congr; intro ex
          rw [ite_f (by omega)]
        rw [h2z, KField.add_zero]
        simp only [Mat, hrJ, hrW, hrZ, hc, dite_true]
        by_cases hcez : c.val % nZ0 = ez.val
        · rw [ite_t hcez]
          let ex0 : Fin nA0 := ⟨c.val / nZ0, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hc (Nat.mul_comm nA0 nZ0))⟩
          have hex0_eq : c.val = ex0.val * nZ0 + ez.val := by
            rw [← hcez]; simp only [ex0]; rw [Nat.mul_comm]; exact (Nat.div_add_mod c.val nZ0).symm
          have hcong : finSum (fun ex : Fin nA0 =>
              if c.val = ex.val * nZ0 + ez.val then KField.mul (A0 ex ez) (KField.kpow x ex.val) else KField.zero) =
              finSum (fun ex : Fin nA0 => if ex = ex0 then KField.mul (A0 ex0 ez) (KField.kpow x ex0.val) else KField.zero) := by
            apply finSum_congr; intro ex
            have hiff : c.val = ex.val * nZ0 + ez.val ↔ ex = ex0 := by
              constructor
              · intro h; apply Fin.ext
                have hdiv : c.val / nZ0 = ex.val := by
                  rw [h, Nat.mul_comm ex.val nZ0, Nat.mul_add_div hnZ0_pos, Nat.div_eq_of_lt ez.isLt, Nat.add_zero]
                exact hdiv.symm
              · intro h; rw [h]; exact hex0_eq
            by_cases hex : ex = ex0
            · subst hex; rw [ite_t hex0_eq, ite_t rfl]
            · rw [ite_f (fun h => hex (hiff.mp h)), ite_f hex]
          rw [hcong, finSum_single]
          have hvc : A0 ex0 ez = v c := by simp only [A0]; congr 1; exact Fin.ext hex0_eq.symm
          rw [hvc, KField.mul_comm]
        · rw [ite_f hcez, KField.zero_mul]
          symm
          refine Eq.trans ?_ (finSum_zero nA0)
          apply finSum_congr; intro ex
          have hne : c.val ≠ ex.val * nZ0 + ez.val := by
            intro h
            apply hcez
            rw [h, Nat.mul_comm ex.val nZ0, Nat.mul_add_mod, Nat.mod_eq_of_lt ez.isLt]
          rw [ite_f hne]
      · -- Second block (`Ai`)
        have h1z : finSum (fun ex : Fin nA0 =>
            if c.val = ex.val * nZ0 + ez.val then KField.mul (A0 ex ez) (KField.kpow x ex.val) else KField.zero) =
            KField.zero := by
          refine Eq.trans ?_ (finSum_zero nA0)
          apply finSum_congr; intro ex
          have hlt : ex.val * nZ0 + ez.val < nA0 * nZ0 := by
            calc ex.val * nZ0 + ez.val < ex.val * nZ0 + nZ0 := Nat.add_lt_add_left ez.isLt _
              _ = (ex.val + 1) * nZ0 := by rw [Nat.succ_mul]
              _ ≤ nA0 * nZ0 := Nat.mul_le_mul_right nZ0 (Nat.succ_le_of_lt ex.isLt)
          rw [ite_f (by omega)]
        rw [h1z, KField.zero_add]
        let off := c.val - nA0 * nZ0
        have hoff_lt : off < t * (nAi * nZi) := by have := c.isLt; dsimp only [off]; omega
        have hnAiZi_pos : 0 < nAi * nZi := Nat.mul_pos hnAi_pos hnZi_pos
        let i0 : Fin t := ⟨off / (nAi * nZi),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hoff_lt (Nat.mul_comm t (nAi * nZi)))⟩
        let rem := off % (nAi * nZi)
        have hrem_lt : rem < nAi * nZi := Nat.mod_lt off hnAiZi_pos
        let ex0 : Fin nAi := ⟨rem / nZi,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hrem_lt (Nat.mul_comm nAi nZi))⟩
        let q0 : Fin nZi := ⟨rem % nZi, Nat.mod_lt rem hnZi_pos⟩
        have hc_eq : c.val = nA0 * nZ0 + (i0.val * nAi + ex0.val) * nZi + q0.val := by
          have hdm1 : (nAi * nZi) * i0.val + rem = off := Nat.div_add_mod off (nAi * nZi)
          have hdm2 : nZi * ex0.val + q0.val = rem := Nat.div_add_mod rem nZi
          have hcomb : (i0.val * nAi + ex0.val) * nZi + q0.val = off := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm i0.val (nAi * nZi), Nat.mul_comm ex0.val nZi]
            omega
          have hge : nA0 * nZ0 ≤ c.val := Nat.le_of_not_lt hc
          dsimp only [off] at hcomb
          omega
        -- Uniqueness of `(i, q, ex)` matching `c.val`!
        have huniq : ∀ (i : Fin t) (q : Fin nZi) (ex : Fin nAi),
            c.val = nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val ↔ (i = i0 ∧ q = q0 ∧ ex = ex0) := by
          intro i q ex
          constructor
          · intro heq
            have hoff_eq : off = (i.val * nAi + ex.val) * nZi + q.val := by
              dsimp only [off]; omega
            have hrem_eq : (i.val * nAi + ex.val) * nZi + q.val = i.val * (nAi * nZi) + (ex.val * nZi + q.val) := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
            have hsub_lt : ex.val * nZi + q.val < nAi * nZi := by
              calc ex.val * nZi + q.val < ex.val * nZi + nZi := Nat.add_lt_add_left q.isLt _
                _ = (ex.val + 1) * nZi := by rw [Nat.succ_mul]
                _ ≤ nAi * nZi := Nat.mul_le_mul_right nZi (Nat.succ_le_of_lt ex.isLt)
            have hi_eq : i = i0 := by
              apply Fin.ext
              have hd : off / (nAi * nZi) = i.val := by
                rw [hoff_eq, hrem_eq, Nat.mul_comm i.val (nAi * nZi),
                    Nat.mul_add_div hnAiZi_pos, Nat.div_eq_of_lt hsub_lt, Nat.add_zero]
              exact hd.symm
            have hrem_val : rem = ex.val * nZi + q.val := by
              show off % (nAi * nZi) = _
              rw [hoff_eq, hrem_eq, Nat.mul_comm i.val (nAi * nZi), Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
            have hex_eq : ex = ex0 := by
              apply Fin.ext
              have hd : rem / nZi = ex.val := by
                rw [hrem_val, Nat.mul_comm ex.val nZi, Nat.mul_add_div hnZi_pos, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
              exact hd.symm
            have hq_eq : q = q0 := by
              apply Fin.ext
              have hm : rem % nZi = q.val := by
                rw [hrem_val, Nat.mul_comm ex.val nZi, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
              exact hm.symm
            exact ⟨hi_eq, hq_eq, hex_eq⟩
          · rintro ⟨rfl, rfl, rfl⟩; exact hc_eq
        -- Collapse the triple sum to `(i0, q0, ex0)`!
        let val0 : K :=
          if hq : q0.val ≤ ez.val ∧ ez.val - q0.val < d + 1 then
            KField.mul (KField.mul (Ai i0 ex0 q0) (KField.kpow x ex0.val))
              (u ⟨ez.val - q0.val, hq.2⟩ j ⟨w.val + i0.val, by have := w.isLt; have := i0.isLt; omega⟩)
          else KField.zero
        have htriple : finSum (fun i : Fin t => finSum (fun q : Fin nZi => finSum (fun ex : Fin nAi =>
            if c.val = nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val then
              if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
                KField.mul (KField.mul (Ai i ex q) (KField.kpow x ex.val))
                  (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
              else KField.zero
            else KField.zero))) = val0 := by
          have h1 : finSum (fun i : Fin t => finSum (fun q : Fin nZi => finSum (fun ex : Fin nAi =>
              if c.val = nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val then
                if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
                  KField.mul (KField.mul (Ai i ex q) (KField.kpow x ex.val))
                    (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
                else KField.zero
              else KField.zero))) =
              finSum (fun i : Fin t => if i = i0 then val0 else KField.zero) := by
            apply finSum_congr; intro i
            by_cases hi : i = i0
            · subst hi; rw [ite_t rfl]
              have h2 : finSum (fun q : Fin nZi => finSum (fun ex : Fin nAi =>
                  if c.val = nA0 * nZ0 + (i0.val * nAi + ex.val) * nZi + q.val then
                    if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
                      KField.mul (KField.mul (Ai i0 ex q) (KField.kpow x ex.val))
                        (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i0.val, by have := w.isLt; have := i0.isLt; omega⟩)
                    else KField.zero
                  else KField.zero)) =
                  finSum (fun q : Fin nZi => if q = q0 then val0 else KField.zero) := by
                apply finSum_congr; intro q
                by_cases hq : q = q0
                · subst hq; rw [ite_t rfl]
                  have h3 : finSum (fun ex : Fin nAi =>
                      if c.val = nA0 * nZ0 + (i0.val * nAi + ex.val) * nZi + q0.val then
                        if hq' : q0.val ≤ ez.val ∧ ez.val - q0.val < d + 1 then
                          KField.mul (KField.mul (Ai i0 ex q0) (KField.kpow x ex.val))
                            (u ⟨ez.val - q0.val, hq'.2⟩ j ⟨w.val + i0.val, by have := w.isLt; have := i0.isLt; omega⟩)
                        else KField.zero
                      else KField.zero) =
                      finSum (fun ex : Fin nAi => if ex = ex0 then val0 else KField.zero) := by
                    apply finSum_congr; intro ex
                    by_cases hex : ex = ex0
                    · subst hex; rw [ite_t hc_eq, ite_t rfl]
                    · rw [ite_f (fun h => hex ((huniq i0 q0 ex).mp h).2.2), ite_f hex]
                  rw [h3, finSum_single]
                · rw [ite_f hq]
                  refine Eq.trans ?_ (finSum_zero nAi)
                  apply finSum_congr; intro ex
                  rw [ite_f (fun h => hq ((huniq i0 q ex).mp h).2.1)]
              rw [h2, finSum_single]
            · rw [ite_f hi]
              refine Eq.trans ?_ (finSum_zero nZi)
              apply finSum_congr; intro q
              refine Eq.trans ?_ (finSum_zero nAi)
              apply finSum_congr; intro ex
              rw [ite_f (fun h => hi ((huniq i q ex).mp h).1)]
          rw [h1, finSum_single]
        rw [htriple]
        simp only [Mat, hrJ, hrW, hrZ, hc, dite_false]
        have hv_eq : Ai i0 ex0 q0 = v c := by simp only [Ai]; congr 1; exact Fin.ext hc_eq.symm
        by_cases hq : q0.val ≤ ez.val ∧ ez.val - q0.val < d + 1
        · have hcond : i0.val < t ∧ q0.val ≤ ez.val ∧ ez.val - q0.val < d + 1 := ⟨i0.isLt, hq.1, hq.2⟩
          dsimp only [val0]
          rw [dite_t hcond, dite_t hq, hv_eq]
          calc KField.mul (KField.mul (KField.kpow x ex0.val)
                    (u ⟨ez.val - q0.val, hcond.2.2⟩ j ⟨w.val + i0.val, _⟩)) (v c)
              = KField.mul (v c) (KField.mul (KField.kpow x ex0.val)
                    (u ⟨ez.val - q0.val, hcond.2.2⟩ j ⟨w.val + i0.val, _⟩)) := KField.mul_comm _ _
            _ = KField.mul (KField.mul (v c) (KField.kpow x ex0.val))
                    (u ⟨ez.val - q0.val, hq.2⟩ j ⟨w.val + i0.val, _⟩) := (KField.mul_assoc _ _ _).symm
        · have hcond : ¬ (i0.val < t ∧ q0.val ≤ ez.val ∧ ez.val - q0.val < d + 1) := fun h => hq ⟨h.2.1, h.2.2⟩
          dsimp only [val0]
          rw [dite_f hcond, dite_f hq, KField.zero_mul]
    -- Sum `hpt` over all `c : Fin ncols`!
    rw [finSum_congr hpt, finSum_add] at hvr
    -- Simplify Part 1 (`A0` sum):
    have hsum1 : finSum (fun c : Fin ncols =>
        finSum (fun ex : Fin nA0 =>
          if c.val = ex.val * nZ0 + ez.val then KField.mul (A0 ex ez) (KField.kpow x ex.val) else KField.zero)) =
        evalPolyLt (fun ex => A0 ex ez) x := by
      rw [finSum_comm]
      unfold evalPolyLt
      apply finSum_congr; intro ex
      let c1 : Fin ncols := ⟨ex.val * nZ0 + ez.val, by
        have h1 : ex.val * nZ0 + ez.val < nA0 * nZ0 := by
          calc ex.val * nZ0 + ez.val < ex.val * nZ0 + nZ0 := Nat.add_lt_add_left ez.isLt _
            _ = (ex.val + 1) * nZ0 := by rw [Nat.succ_mul]
            _ ≤ nA0 * nZ0 := Nat.mul_le_mul_right nZ0 (Nat.succ_le_of_lt ex.isLt)
        exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)⟩
      have hcong : finSum (fun c : Fin ncols =>
          if c.val = ex.val * nZ0 + ez.val then KField.mul (A0 ex ez) (KField.kpow x ex.val) else KField.zero) =
          finSum (fun c : Fin ncols => if c = c1 then KField.mul (A0 ex ez) (KField.kpow x ex.val) else KField.zero) := by
        apply finSum_congr; intro c
        by_cases hce : c = c1
        · subst hce; rw [ite_t rfl, ite_t rfl]
        · have hne : c.val ≠ ex.val * nZ0 + ez.val := fun h => hce (Fin.ext h)
          rw [ite_f hne, ite_f hce]
      rw [hcong, finSum_single]
    -- Simplify Part 2 (`Ai * u` Cauchy-product sum):
    have hsum2 : finSum (fun c : Fin ncols =>
        finSum (fun i : Fin t =>
          finSum (fun q : Fin nZi =>
            finSum (fun ex : Fin nAi =>
              if c.val = nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val then
                if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
                  KField.mul (KField.mul (Ai i ex q) (KField.kpow x ex.val))
                    (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
                else KField.zero
              else KField.zero)))) =
        finSum (fun i : Fin t =>
          pMul (finToPoly (fun q : Fin nZi => evalPoly (fun ex => Ai i ex q) x))
               (uPoly C u j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩) ez.val) := by
      rw [finSum_comm]
      apply finSum_congr; intro i
      rw [finSum_comm]
      have hinner_q : ∀ q : Fin nZi,
          finSum (fun c : Fin ncols => finSum (fun ex : Fin nAi =>
            if c.val = nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val then
              if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
                KField.mul (KField.mul (Ai i ex q) (KField.kpow x ex.val))
                  (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
              else KField.zero
            else KField.zero)) =
          if q.val ≤ ez.val then
            KField.mul (evalPoly (fun ex => Ai i ex q) x)
              (uPoly C u j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩ (ez.val - q.val))
          else KField.zero := by
        intro q
        rw [finSum_comm]
        have hex_collapse : ∀ ex : Fin nAi,
            finSum (fun c : Fin ncols =>
              if c.val = nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val then
                if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
                  KField.mul (KField.mul (Ai i ex q) (KField.kpow x ex.val))
                    (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
                else KField.zero
              else KField.zero) =
            if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
              KField.mul (KField.mul (Ai i ex q) (KField.kpow x ex.val))
                (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
            else KField.zero := by
          intro ex
          let c2 : Fin ncols := ⟨nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val, by
            have h1 : i.val * nAi + ex.val < t * nAi := by
              calc i.val * nAi + ex.val < i.val * nAi + nAi := Nat.add_lt_add_left ex.isLt _
                _ = (i.val + 1) * nAi := by rw [Nat.succ_mul]
                _ ≤ t * nAi := Nat.mul_le_mul_right nAi (Nat.succ_le_of_lt i.isLt)
            have h2 : (i.val * nAi + ex.val) * nZi + q.val < t * (nAi * nZi) := by
              calc (i.val * nAi + ex.val) * nZi + q.val
                  < (i.val * nAi + ex.val) * nZi + nZi := Nat.add_lt_add_left q.isLt _
                _ = (i.val * nAi + ex.val + 1) * nZi := by rw [Nat.succ_mul]
                _ ≤ (t * nAi) * nZi := Nat.mul_le_mul_right nZi (Nat.succ_le_of_lt h1)
                _ = t * (nAi * nZi) := Nat.mul_assoc t nAi nZi
            rw [Nat.add_assoc]; exact Nat.add_lt_add_left h2 _⟩
          have hcong : finSum (fun c : Fin ncols =>
              if c.val = nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val then
                if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
                  KField.mul (KField.mul (Ai i ex q) (KField.kpow x ex.val))
                    (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
                else KField.zero
              else KField.zero) =
              finSum (fun c : Fin ncols => if c = c2 then
                if hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 then
                  KField.mul (KField.mul (Ai i ex q) (KField.kpow x ex.val))
                    (u ⟨ez.val - q.val, hq.2⟩ j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)
                else KField.zero
              else KField.zero) := by
            apply finSum_congr; intro c
            by_cases hce : c = c2
            · subst hce; rw [ite_t rfl, ite_t rfl]
            · have hne : c.val ≠ nA0 * nZ0 + (i.val * nAi + ex.val) * nZi + q.val := fun h => hce (Fin.ext h)
              rw [ite_f hne, ite_f hce]
          rw [hcong, finSum_single]
        rw [finSum_congr hex_collapse]
        by_cases hqle : q.val ≤ ez.val
        · rw [ite_t hqle]
          by_cases hlt : ez.val - q.val < d + 1
          · have hq : q.val ≤ ez.val ∧ ez.val - q.val < d + 1 := ⟨hqle, hlt⟩
            unfold evalPoly uPoly
            rw [dite_t hlt, ← finSum_mul_right]
            apply finSum_congr; intro ex; rw [dite_t hq]
          · have hq : ¬ (q.val ≤ ez.val ∧ ez.val - q.val < d + 1) := fun h => hlt h.2
            unfold uPoly
            rw [dite_f hlt, KField.mul_zero]
            refine Eq.trans ?_ (finSum_zero nAi)
            apply finSum_congr; intro ex; rw [dite_f hq]
        · rw [ite_f hqle]
          have hq : ¬ (q.val ≤ ez.val ∧ ez.val - q.val < d + 1) := fun h => hqle h.1
          refine Eq.trans ?_ (finSum_zero nAi)
          apply finSum_congr; intro ex; rw [dite_f hq]
      rw [finSum_congr hinner_q]
      -- Match `∑_{q < nZi} (if q ≤ ez then ... else 0)` with `pMul ... ez.val = ∑_{q ≤ ez} ...`!
      unfold pMul
      have hmatch : ∀ (a b : Nat) (g : Nat → K),
          (∀ n, a ≤ n → g n = KField.zero) → (∀ n, b ≤ n → g n = KField.zero) →
          finSum (fun q : Fin a => g q.val) = finSum (fun q : Fin b => g q.val) := by
        intro a b g ha hb
        have htrunc : ∀ (m k : Nat), m ≤ k → (∀ n, m ≤ n → g n = KField.zero) →
            finSum (fun q : Fin k => g q.val) = finSum (fun q : Fin m => g q.val) := by
          intro m k hmk hm
          induction k with
          | zero =>
            have hm0 : m = 0 := by omega
            subst hm0; rfl
          | succ k ihk =>
            by_cases h : m ≤ k
            · rw [finSum_split_last]
              dsimp only [Fin.val_castSucc, Fin.val_last]
              rw [hm k h, KField.add_zero]
              exact ihk h
            · have : m = k + 1 := by omega
              subst this; rfl
        by_cases hab : a ≤ b
        · exact (htrunc a b hab ha).symm
        · exact htrunc b a (by omega) hb
      let g : Nat → K := fun q =>
        KField.mul (finToPoly (fun q' : Fin nZi => evalPoly (fun ex => Ai i ex q') x) q)
          (uPoly C u j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩ (ez.val - q))
      have hlhs_g : finSum (fun q : Fin nZi =>
          if q.val ≤ ez.val then
            KField.mul (evalPoly (fun ex => Ai i ex q) x)
              (uPoly C u j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩ (ez.val - q.val))
          else KField.zero) =
          finSum (fun q : Fin nZi => if q.val ≤ ez.val then g q.val else KField.zero) := by
        apply finSum_congr; intro q
        by_cases hq : q.val ≤ ez.val
        · rw [ite_t hq, ite_t hq]
          dsimp only [g, finToPoly]
          rw [dite_t q.isLt]
        · rw [ite_f hq, ite_f hq]
      have hrhs_g : finSum (fun q : Fin (ez.val + 1) => g q.val) =
          finSum (fun q : Fin (ez.val + 1) => if q.val ≤ ez.val then g q.val else KField.zero) := by
        apply finSum_congr; intro q
        rw [ite_t (Nat.lt_succ_iff.mp q.isLt)]
      rw [hlhs_g, hrhs_g]
      apply hmatch nZi (ez.val + 1) (fun q => if q ≤ ez.val then g q else KField.zero)
      · intro n hn
        by_cases hle : n ≤ ez.val
        · rw [ite_t hle]; unfold g finToPoly; rw [dite_f (by omega), KField.zero_mul]
        · rw [ite_f hle]
      · intro n hn; rw [ite_f (by omega)]
    rw [hsum1, hsum2] at hvr
    exact hvr
  -- Now prove `(Ai)` is NOT identically zero (else `A0 · ez` has `M * W ≥ D + k` distinct roots)!
  have hAi_ne : ∃ (i : Fin t) (ex : Fin nAi) (q : Fin nZi), Ai i ex q ≠ KField.zero := by
    by_cases hne : ∃ (i : Fin t) (ex : Fin nAi) (q : Fin nZi), Ai i ex q ≠ KField.zero
    · exact hne
    · exfalso
      have hAi0 : ∀ (i : Fin t) (ex : Fin nAi) (q : Fin nZi), Ai i ex q = KField.zero :=
        fun i ex q => Classical.byContradiction fun h => hne ⟨i, ex, q, h⟩
      have hA0_zero : ∀ (ex : Fin nA0) (ez : Fin nZ0), A0 ex ez = KField.zero := by
        intro ex ez
        -- Fix `ez`; polynomial `X ↦ ∑_{ex} A0 ex ez * X^{ex}` vanishes at ALL `M * W` distinct window points!
        have hall : ∀ ex' : Fin nA0, A0 ex' ez = KField.zero := by
          apply Classical.byContradiction
          intro hnot0
          have hex : ∃ ex' : Fin nA0, A0 ex' ez ≠ KField.zero :=
            Classical.byContradiction fun hno => hnot0 (fun ex' => Classical.byContradiction fun h => hno ⟨ex', h⟩)
          let pts := windowPoints C W hW_le (List.finRange C.M)
          have hnd : pts.Nodup := windowPoints_nodup C W hW_le (List.finRange C.M) (List.nodup_finRange C.M)
          have hlen : pts.length = C.M * W := by rw [windowPoints_length, List.length_finRange]
          have hroots : ∀ x ∈ pts, evalPolyLt (fun ex' => A0 ex' ez) x = KField.zero := by
            intro x hx
            obtain ⟨j, _, w, hxj⟩ := (mem_windowPoints C W hW_le (List.finRange C.M) x).mp hx
            rw [← hxj]
            have hreq := hcoeff_eq j w ez
            have hsum0 : finSum (fun i : Fin t =>
                pMul (finToPoly (fun q : Fin nZi => evalPoly (fun ex' => Ai i ex' q) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩)))
                     (uPoly C u j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩) ez.val) = KField.zero := by
              refine Eq.trans ?_ (finSum_zero t)
              apply finSum_congr; intro i
              unfold pMul
              refine Eq.trans ?_ (finSum_zero (ez.val + 1))
              apply finSum_congr; intro q
              have hf0 : finToPoly (fun q' : Fin nZi => evalPoly (fun ex' => Ai i ex' q') (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩)) q.val = KField.zero := by
                unfold finToPoly
                split
                · rename_i hqlt
                  unfold evalPoly
                  refine Eq.trans ?_ (finSum_zero nAi)
                  apply finSum_congr; intro ex'
                  dsimp only
                  rw [hAi0 i ex' ⟨q.val, hqlt⟩, KField.zero_mul]
                · rfl
              rw [hf0, KField.zero_mul]
            dsimp only at hreq
            rw [hsum0, KField.add_zero] at hreq
            exact hreq
          have hbound := evalPolyLt_roots_lt (by have := C.hk_pos; omega) (fun ex' => A0 ex' ez) hex pts hnd hroots
          rw [hlen] at hbound
          have hk1 : 1 ≤ C.k := C.hk_pos
          have hnon : nA0 ≤ C.M * W := hnondeg
          omega
        exact hall ex
      -- Contradicts `v c0 ≠ 0`!
      apply hc0
      by_cases hc : c0.val < nA0 * nZ0
      · let ex0 : Fin nA0 := ⟨c0.val / nZ0, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hc (Nat.mul_comm nA0 nZ0))⟩
        let ez0 : Fin nZ0 := ⟨c0.val % nZ0, Nat.mod_lt _ hnZ0_pos⟩
        have heq : A0 ex0 ez0 = v c0 := by
          simp only [A0]; congr 1; apply Fin.ext
          simp only [ex0, ez0]; rw [Nat.mul_comm]; exact Nat.div_add_mod c0.val nZ0
        rw [← heq]; exact hA0_zero ex0 ez0
      · let off := c0.val - nA0 * nZ0
        have hoff_lt : off < t * (nAi * nZi) := by have := c0.isLt; dsimp only [off]; omega
        have hnAiZi_pos : 0 < nAi * nZi := Nat.mul_pos hnAi_pos hnZi_pos
        let i0 : Fin t := ⟨off / (nAi * nZi),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hoff_lt (Nat.mul_comm t (nAi * nZi)))⟩
        let rem := off % (nAi * nZi)
        have hrem_lt : rem < nAi * nZi := Nat.mod_lt off hnAiZi_pos
        let ex0 : Fin nAi := ⟨rem / nZi,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hrem_lt (Nat.mul_comm nAi nZi))⟩
        let q0 : Fin nZi := ⟨rem % nZi, Nat.mod_lt rem hnZi_pos⟩
        have heq : Ai i0 ex0 q0 = v c0 := by
          simp only [Ai]; congr 1; apply Fin.ext
          have hdm1 : (nAi * nZi) * i0.val + rem = off := Nat.div_add_mod off (nAi * nZi)
          have hdm2 : nZi * ex0.val + q0.val = rem := Nat.div_add_mod rem nZi
          have hcomb : (i0.val * nAi + ex0.val) * nZi + q0.val = off := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm i0.val (nAi * nZi), Nat.mul_comm ex0.val nZi]
            omega
          have hge : nA0 * nZ0 ≤ c0.val := Nat.le_of_not_lt hc
          dsimp only [off] at hcomb
          show nA0 * nZ0 + (i0.val * nAi + ex0.val) * nZi + q0.val = c0.val
          omega
        rw [← heq]; exact hAi0 i0 ex0 q0
  -- Evaluate the vanishing `K[Z]` window polynomial at any `r : K`!
  refine ⟨A0, Ai, hAi_ne, ?_⟩
  intro j w r
  let x := frsPoint C j ⟨w.val, by have := w.isLt; omega⟩
  -- Define the `KPoly K` window polynomial `Wpoly` of degree `≤ D_Z + d`:
  let pA0x : KPoly K := CRing.cSum (fun ex : Fin nA0 => pScale (KField.kpow x ex.val) (finToPoly (A0 ex)))
  let pAix : Fin t → KPoly K := fun i => finToPoly (fun q : Fin nZi => evalPoly (fun ex => Ai i ex q) x)
  let Wpoly : KPoly K := pAdd pA0x (CRing.cSum (fun i : Fin t =>
    pMul (pAix i) (uPoly C u j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)))
  have hW_deg : HasDegLe Wpoly (D_Z + d) := by
    apply hasDegLe_pAdd
    · exact hasDegLe_cSum _ (fun ex => hasDegLe_pScale _ (hasDegLe_finToPoly (A0 ex)))
    · exact hasDegLe_cSum _ (fun i => hasDegLe_pMul (hasDegLe_finToPoly _) (hasDegLe_uPoly C u j _))
  -- Every coefficient `ez ≤ D_Z + d` of `Wpoly` is `0` by `hcoeff_eq`!
  have hW_zero : ∀ ez : Fin (D_Z + d + 1), Wpoly ez.val = KField.zero := by
    intro ez
    unfold Wpoly pAdd pA0x pAix
    rw [cSum_poly_apply, cSum_poly_apply]
    have h1 : finSum (fun ex : Fin nA0 => pScale (KField.kpow x ex.val) (finToPoly (A0 ex)) ez.val) =
        evalPolyLt (fun ex => A0 ex ez) x := by
      unfold evalPolyLt pScale finToPoly
      apply finSum_congr; intro ex
      simp only [ez.isLt, dite_true]
      exact KField.mul_comm _ _
    rw [h1]
    exact hcoeff_eq j w ez
  -- Therefore `pEval Wpoly (D_Z + d) r = 0`!
  have hWeval0 : pEval Wpoly (D_Z + d) r = KField.zero := by
    unfold pEval evalPoly
    refine Eq.trans ?_ (finSum_zero (D_Z + d + 1))
    apply finSum_congr; intro ez
    dsimp only
    rw [hW_zero ez, KField.zero_mul]
  -- Expand `pEval Wpoly (D_Z + d) r` into the goal!
  dsimp only
  rw [← hWeval0]
  symm
  unfold Wpoly
  rw [pEval_pAdd]
  congr 1
  · unfold pA0x
    rw [pEval_cSum, cSum_eq_finSum]
    unfold evalPolyLt
    apply finSum_congr; intro ex
    rw [pEval_pScale, pEval_finToPoly, KField.mul_comm]
  · rw [pEval_cSum, cSum_eq_finSum]
    apply finSum_congr; intro i
    rw [pEval_pMul (hasDegLe_finToPoly _) (hasDegLe_uPoly C u j _) r, pEval_uPoly]
    congr 1
    rw [pEval_finToPoly]
    -- Show `evalPoly (fun q => evalPoly (fun ex => Ai i ex q) x) r = evalPoly (fun ex => evalPoly (Ai i ex) r) x`!
    unfold evalPoly
    have h1 : finSum (fun q : Fin nZi => KField.mul (finSum (fun ex : Fin nAi => KField.mul (Ai i ex q) (KField.kpow x ex.val))) (KField.kpow r q.val)) =
        finSum (fun q : Fin nZi => finSum (fun ex : Fin nAi => KField.mul (KField.mul (Ai i ex q) (KField.kpow r q.val)) (KField.kpow x ex.val))) := by
      apply finSum_congr; intro q
      rw [← finSum_mul_right]
      apply finSum_congr; intro ex
      rw [KField.mul_assoc, KField.mul_comm (KField.kpow x ex.val) (KField.kpow r q.val), ← KField.mul_assoc]
    rw [h1, finSum_comm]
    apply finSum_congr; intro ex
    exact finSum_mul_right _ _

/-- **AGREEMENT-TO-RECURRENCE VANISHING FOR `K[Z]`-INTERPOLANT:**
    For any `r : K` and agreeing `f : Fin C.k → K` on a nodup block list `S` with
    `D + C.k ≤ S.length * (C.s - t + 1)`, every `X^e` coefficient (`e < D + C.k`) of
    `A0(r, X) + ∑_i Ai(r, X) * f(ω^i X)` vanishes identically! -/
theorem frs_poly_agreeing_satisfies_recurrence (C : FRSCode K) {t d D_Z D : Nat}
    (ht_pos : 1 ≤ t) (ht_le : t ≤ C.s)
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (A0 : Fin (D + C.k) → Fin (D_Z + d + 1) → K)
    (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K)
    (hinterp : ∀ (j : Fin C.M) (w : Fin (C.s - t + 1)) (r : K),
      let x := frsPoint C j ⟨w.val, by have := w.isLt; omega⟩
      KField.add
        (evalPolyLt (fun ex => evalPoly (A0 ex) r) x)
        (finSum (fun i : Fin t =>
          KField.mul (evalPoly (fun ex => evalPoly (Ai i ex) r) x)
            (evalCurveWord u r j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩))) =
        KField.zero)
    (r : K) (f : Fin C.k → K)
    (S : List (Fin C.M)) (hS_nd : S.Nodup)
    (hS_agr : ∀ j ∈ S, blockAgrees C f (evalCurveWord u r) j)
    (hA_thresh : D + C.k ≤ S.length * (C.s - t + 1)) :
    ∀ e : Fin (D + C.k),
      KField.add (evalPoly (A0 e) r) (shiftOpCoeff C (fun i ex => evalPoly (Ai i ex) r) f e.val) = KField.zero := by
  let A0r : Fin (D + C.k) → K := fun e => evalPoly (A0 e) r
  let Air : Fin t → Fin (D + 1) → K := fun i ex => evalPoly (Ai i ex) r
  let R : Fin (D + C.k) → K := fun e => KField.add (A0r e) (shiftOpCoeff C Air f e.val)
  by_cases hne : ∃ e : Fin (D + C.k), R e ≠ KField.zero
  · exfalso
    let W := C.s - t + 1
    have hW_le : W ≤ C.s := by omega
    let pts := windowPoints C W hW_le S
    have hnd : pts.Nodup := windowPoints_nodup C W hW_le S hS_nd
    have hlen : pts.length = S.length * W := windowPoints_length C W hW_le S
    have hroots : ∀ x ∈ pts, evalPolyLt R x = KField.zero := by
      intro x hx
      obtain ⟨j, hjS, w, hxj⟩ := (mem_windowPoints C W hW_le S x).mp hx
      rw [← hxj, evalPolyLt_recurrence C A0r Air f]
      have harg : ∀ i : Fin t,
          evalPolyLt f (KField.mul (KField.kpow C.omega i.val) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩)) =
          evalCurveWord u r j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩ := by
        intro i
        have hpt_eq : KField.mul (KField.kpow C.omega i.val) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩) =
            frsPoint C j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩ := by
          unfold frsPoint
          rw [← KField.mul_assoc, ← KField.kpow_add, Nat.add_comm]
        rw [hpt_eq]
        exact hS_agr j hjS ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩
      have hsum : finSum (fun i : Fin t =>
          KField.mul (evalPoly (Air i) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
            (evalPolyLt f (KField.mul (KField.kpow C.omega i.val) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩)))) =
          finSum (fun i : Fin t =>
            KField.mul (evalPoly (Air i) (frsPoint C j ⟨w.val, by have := w.isLt; omega⟩))
              (evalCurveWord u r j ⟨w.val + i.val, by have := w.isLt; have := i.isLt; omega⟩)) := by
        apply finSum_congr; intro i; rw [harg i]
      rw [hsum]
      exact hinterp j w r
    have hbound := evalPolyLt_roots_lt (by have := C.hk_pos; omega) R hne pts hnd hroots
    rw [hlen] at hbound
    have hk1 : 1 ≤ C.k := C.hk_pos
    have hAth : D + C.k ≤ S.length * W := hA_thresh
    omega
  · intro e; exact Classical.byContradiction (fun h => hne ⟨e, h⟩)

end PolyInterpolation

-- =============================================================================
-- 5. Step 2: Cleared-Numerator Lower-Triangular Back-Substitution over K[Z]
-- =============================================================================

section ClearedBackSub

variable {K : Type} [KField K]

/-- Minimal `X`-degree `e0 ≤ D` where some `Ai i e0` is a nonzero `K[Z]` polynomial. -/
def minNonzeroPolyDeg {t D D_Z : Nat} (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K) : Nat :=
  let rec go (e : Nat) : Nat :=
    if h : e < D + 1 then
      if (List.finRange t).any (fun i =>
        (List.finRange (D_Z + 1)).any (fun ez => decide (Ai i ⟨e, h⟩ ez ≠ KField.zero))) then e
      else go (e + 1)
    else D + 1
  termination_by (D + 1) - e
  go 0

theorem minNonzeroPolyDeg_spec {t D D_Z : Nat} (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K)
    (hne : ∃ (i : Fin t) (e : Fin (D + 1)) (ez : Fin (D_Z + 1)), Ai i e ez ≠ KField.zero) :
    ∃ he0 : minNonzeroPolyDeg Ai < D + 1,
      (∃ (i : Fin t) (ez : Fin (D_Z + 1)), Ai i ⟨minNonzeroPolyDeg Ai, he0⟩ ez ≠ KField.zero) ∧
      ∀ (i : Fin t) (e : Fin (D + 1)) (ez : Fin (D_Z + 1)),
        e.val < minNonzeroPolyDeg Ai → Ai i e ez = KField.zero := by
  have hgo : ∀ (rem start : Nat), rem = (D + 1) - start →
      (∀ (i : Fin t) (e : Fin (D + 1)) (ez : Fin (D_Z + 1)), e.val < start → Ai i e ez = KField.zero) →
      ∃ he0 : minNonzeroPolyDeg.go Ai start < D + 1,
        (∃ (i : Fin t) (ez : Fin (D_Z + 1)), Ai i ⟨minNonzeroPolyDeg.go Ai start, he0⟩ ez ≠ KField.zero) ∧
        ∀ (i : Fin t) (e : Fin (D + 1)) (ez : Fin (D_Z + 1)),
          e.val < minNonzeroPolyDeg.go Ai start → Ai i e ez = KField.zero := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hprev
      exfalso
      obtain ⟨i, e, ez, hie⟩ := hne
      exact hie (hprev i e ez (by have := e.isLt; omega))
    | succ rem ih =>
      intro start hrem hprev
      have hlt : start < D + 1 := by omega
      have hstep : minNonzeroPolyDeg.go Ai start =
          if (List.finRange t).any (fun i =>
            (List.finRange (D_Z + 1)).any (fun ez => decide (Ai i ⟨start, hlt⟩ ez ≠ KField.zero)))
          then start
          else minNonzeroPolyDeg.go Ai (start + 1) := by
        rw [minNonzeroPolyDeg.go]; simp only [hlt, dite_true]
      by_cases hany : (List.finRange t).any (fun i =>
          (List.finRange (D_Z + 1)).any (fun ez => decide (Ai i ⟨start, hlt⟩ ez ≠ KField.zero))) = true
      · have heq : minNonzeroPolyDeg.go Ai start = start := by rw [hstep]; simp only [hany, ite_true]
        rw [heq]
        refine ⟨hlt, ?_, hprev⟩
        rw [List.any_eq_true] at hany
        obtain ⟨i, _, hi⟩ := hany
        rw [List.any_eq_true] at hi
        obtain ⟨ez, _, hez⟩ := hi
        exact ⟨i, ez, of_decide_eq_true hez⟩
      · have heq : minNonzeroPolyDeg.go Ai start = minNonzeroPolyDeg.go Ai (start + 1) := by
          rw [hstep]; simp only [hany, Bool.false_eq_true, ite_false]
        rw [heq]
        have hstart0 : ∀ (i : Fin t) (ez : Fin (D_Z + 1)), Ai i ⟨start, hlt⟩ ez = KField.zero := by
          intro i ez
          exact Classical.byContradiction fun hnz =>
            hany (List.any_eq_true.mpr ⟨i, List.mem_finRange i,
              List.any_eq_true.mpr ⟨ez, List.mem_finRange ez, decide_eq_true hnz⟩⟩)
        have hprev' : ∀ (i : Fin t) (e : Fin (D + 1)) (ez : Fin (D_Z + 1)),
            e.val < start + 1 → Ai i e ez = KField.zero := by
          intro i e ez he
          by_cases hlt' : e.val < start
          · exact hprev i e ez hlt'
          · have heq' : e = ⟨start, hlt⟩ := Fin.ext (by simp; omega)
            rw [heq']; exact hstart0 i ez
        exact ih (start + 1) (by omega) hprev'
  exact hgo (D + 1) 0 (by omega) (fun _ _ _ h => absurd h (Nat.not_lt_zero _))

/-- Diagonal `K[Z]` polynomial `B_j(Z) = ∑_{i < t} Ai_i[e0](Z) * ω^{i * j}` of degree `≤ D_Z`. -/
def diagPoly (C : FRSCode K) {t D D_Z : Nat}
    (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) (j : Nat) : KPoly K :=
  CRing.cSum (fun i : Fin t => pScale (KField.kpow C.omega (i.val * j)) (finToPoly (Ai i ⟨e0, he0⟩)))

theorem hasDegLe_diagPoly (C : FRSCode K) {t D D_Z : Nat}
    (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) (j : Nat) :
    HasDegLe (diagPoly C Ai e0 he0 j) D_Z :=
  hasDegLe_cSum _ (fun _ => hasDegLe_pScale _ (hasDegLe_finToPoly _))

theorem pEval_diagPoly (C : FRSCode K) {t D D_Z : Nat}
    (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K)
    (e0 : Nat) (he0 : e0 < D + 1) (j : Fin C.k) (r : K) :
    pEval (diagPoly C Ai e0 he0 j.val) D_Z r =
      diagEntry C (fun i ex => evalPoly (Ai i ex) r) e0 he0 j := by
  unfold diagPoly diagEntry evalPolyLt
  rw [pEval_cSum, cSum_eq_finSum]
  apply finSum_congr; intro i
  rw [pEval_pScale, pEval_finToPoly, KField.mul_comm, ← KField.kpow_mul, Nat.mul_comm]

/-- Lower-triangular off-diagonal `K[Z]` polynomial `L_{e, p}(Z)` (`p < e`) of degree `≤ D_Z`. -/
def lowerPoly (C : FRSCode K) {t D D_Z : Nat}
    (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K)
    (e0 e p : Nat) : KPoly K :=
  if h : e0 + e - p < D + 1 then
    CRing.cSum (fun i : Fin t => pScale (KField.kpow C.omega (i.val * p)) (finToPoly (Ai i ⟨e0 + e - p, h⟩)))
  else pZero

theorem hasDegLe_lowerPoly (C : FRSCode K) {t D D_Z : Nat}
    (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K)
    (e0 e p : Nat) : HasDegLe (lowerPoly C Ai e0 e p) D_Z := by
  unfold lowerPoly
  split
  · exact hasDegLe_cSum _ (fun i => hasDegLe_pScale _ (hasDegLe_finToPoly _))
  · exact hasDegLe_pZero D_Z

theorem pEval_lowerPoly (C : FRSCode K) {t D D_Z : Nat}
    (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K)
    (e0 e p : Nat) (r : K) :
    pEval (lowerPoly C Ai e0 e p) D_Z r =
      lowerEntry C (fun i ex => evalPoly (Ai i ex) r) e0 e p := by
  unfold lowerPoly lowerEntry
  split
  · rw [pEval_cSum, cSum_eq_finSum]
    apply finSum_congr; intro i
    rw [pEval_pScale, pEval_finToPoly, KField.mul_comm]
  · exact pEval_pZero D_Z r

/-- Segment product `P_seg isFree B a b = ∏_{a ≤ j < b, ¬isFree j} B j` in `K[Z]`. -/
def segProd (isFree : Nat → Bool) (B : Nat → KPoly K) (a : Nat) : Nat → KPoly K
  | 0 => pOne
  | b + 1 =>
    if a ≤ b then
      if isFree b then segProd isFree B a b
      else pMul (segProd isFree B a b) (B b)
    else pOne

/-- Count of non-free indices `j ∈ [a, b)`. -/
def nonFreeCount (isFree : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 =>
    if a ≤ b then
      if isFree b then nonFreeCount isFree a b
      else nonFreeCount isFree a b + 1
    else 0

theorem segProd_self (isFree : Nat → Bool) (B : Nat → KPoly K) (a : Nat) :
    segProd isFree B a a = pOne := by
  cases a with
  | zero => rfl
  | succ a => simp only [segProd, Nat.not_le.mpr (Nat.lt_succ_self a), ite_false]

theorem nonFreeCount_self (isFree : Nat → Bool) (a : Nat) :
    nonFreeCount isFree a a = 0 := by
  cases a with
  | zero => rfl
  | succ a => simp only [nonFreeCount, Nat.not_le.mpr (Nat.lt_succ_self a), ite_false]

theorem segProd_mul_segProd (isFree : Nat → Bool) (B : Nat → KPoly K) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    pMul (segProd isFree B a b) (segProd isFree B b c) = segProd isFree B a c := by
  induction c with
  | zero =>
    have hb0 : b = 0 := by omega
    have ha0 : a = 0 := by omega
    subst hb0; subst ha0
    exact pOne_mul pOne
  | succ c ih =>
    by_cases hle : b ≤ c
    · have ha_le : a ≤ c := Nat.le_trans hab hle
      simp only [segProd, hle, ha_le, ite_true]
      cases isFree c
      · simp only [Bool.false_eq_true, ite_false]
        rw [← pMul_assoc, ih hle]
      · simp only [ite_true]
        exact ih hle
    · have hbc_eq : b = c + 1 := by omega
      subst hbc_eq
      rw [segProd_self, pMul_comm, pOne_mul]

theorem nonFreeCount_add (isFree : Nat → Bool) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    nonFreeCount isFree a b + nonFreeCount isFree b c = nonFreeCount isFree a c := by
  induction c with
  | zero =>
    have hb0 : b = 0 := by omega
    have ha0 : a = 0 := by omega
    subst hb0; subst ha0; rfl
  | succ c ih =>
    by_cases hle : b ≤ c
    · have ha_le : a ≤ c := Nat.le_trans hab hle
      simp only [nonFreeCount, hle, ha_le, ite_true]
      cases isFree c
      · simp only [Bool.false_eq_true, ite_false]
        have := ih hle; omega
      · simp only [ite_true]; exact ih hle
    · have hbc_eq : b = c + 1 := by omega
      subst hbc_eq
      rw [nonFreeCount_self, Nat.add_zero]

theorem hasDegLe_segProd (isFree : Nat → Bool) (B : Nat → KPoly K) (D_Z : Nat)
    (hB : ∀ j, HasDegLe (B j) D_Z) (a b : Nat) :
    HasDegLe (segProd isFree B a b) (nonFreeCount isFree a b * D_Z) := by
  induction b with
  | zero =>
    simp only [segProd, nonFreeCount, Nat.zero_mul]
    exact hasDegLe_pOne (K := K) 0
  | succ b ih =>
    simp only [segProd, nonFreeCount]
    by_cases hab : a ≤ b
    · rw [ite_t hab, ite_t hab]
      cases isFree b
      · simp only [Bool.false_eq_true, ite_false, Nat.succ_mul]
        exact hasDegLe_pMul ih (hB b)
      · simp only [ite_true]
        exact ih
    · rw [ite_f hab, ite_f hab, Nat.zero_mul]
      exact hasDegLe_pOne (K := K) 0

theorem segProd_ne_zero (isFree : Nat → Bool) (B : Nat → KPoly K) (D_Z : Nat)
    (hB : ∀ j, HasDegLe (B j) D_Z)
    (hBne : ∀ j, isFree j = false → ∃ n, B j n ≠ KField.zero) (a b : Nat) :
    ∃ n, segProd isFree B a b n ≠ KField.zero := by
  induction b with
  | zero => exact ⟨0, by simp [segProd, pOne]; exact KField.zero_ne_one.symm⟩
  | succ b ih =>
    simp only [segProd]
    by_cases hab : a ≤ b
    · rw [ite_t hab]
      cases hf : isFree b
      · simp only [Bool.false_eq_true, ite_false]
        exact pMul_ne_zero (hasDegLe_segProd isFree B D_Z hB a b) (hB b) ih (hBne b hf)
      · simp only [ite_true]; exact ih
    · rw [ite_f hab]; exact ⟨0, by simp [pOne]; exact KField.zero_ne_one.symm⟩

theorem nonFreeCount_add_freeCount (isFree : Nat → Bool) (k : Nat) :
    nonFreeCount isFree 0 k + ((List.finRange k).filter (fun j => isFree j.val)).length = k := by
  induction k with
  | zero => simp [nonFreeCount]
  | succ k ih =>
    have hfr : List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] :=
      List.finRange_succ_last
    rw [hfr, List.filter_append, List.length_append]
    have hmap_len : (((List.finRange k).map Fin.castSucc).filter (fun j : Fin (k + 1) => isFree j.val)).length =
        ((List.finRange k).filter (fun j : Fin k => isFree j.val)).length := by
      have hgo : ∀ L : List (Fin k),
          ((L.map Fin.castSucc).filter (fun j : Fin (k + 1) => isFree j.val)).length =
          (L.filter (fun j : Fin k => isFree j.val)).length := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.map_cons, List.filter_cons, Fin.val_castSucc]
          by_cases hfx : isFree x.val = true
          · rw [ite_t hfx, ite_t hfx, List.length_cons, List.length_cons, ihx]
          · rw [ite_f hfx, ite_f hfx, ihx]
      exact hgo (List.finRange k)
    rw [hmap_len]
    simp only [nonFreeCount, Nat.zero_le, ite_true, List.filter_cons, List.filter_nil, Fin.val_last]
    by_cases hfk : isFree k = true
    · rw [ite_t hfk, ite_t hfk, List.length_singleton]; omega
    · rw [ite_f hfk, ite_f hfk, List.length_nil]; omega

/-- Cleared-numerator particular recursion `F0_num e` (targeting `P_before (e + 1) * f_part[e]`). -/
def clearedF0Num (isFree : Nat → Bool) (B : Nat → KPoly K)
    (A0p : Nat → KPoly K) (Lp : Nat → Nat → KPoly K) (e0 : Nat) : Nat → KPoly K
  | e =>
    if isFree e then pZero
    else
      pNeg (pAdd
        (pMul (segProd isFree B 0 e) (A0p (e0 + e)))
        (CRing.cSum (fun p : Fin e =>
          pMul (segProd isFree B (p.val + 1) e)
            (pMul (Lp e p.val) (clearedF0Num isFree B A0p Lp e0 p.val)))))

/-- Cleared-numerator homogeneous basis recursion `H_num freeIdx e` (targeting `P_before (e + 1) * h_ν[e]`). -/
def clearedHNum (isFree : Nat → Bool) (B : Nat → KPoly K)
    (Lp : Nat → Nat → KPoly K) (freeIdx : Nat) : Nat → KPoly K
  | e =>
    if isFree e then
      if e = freeIdx then segProd isFree B 0 (e + 1) else pZero
    else
      pNeg (CRing.cSum (fun p : Fin e =>
        pMul (segProd isFree B (p.val + 1) e)
          (pMul (Lp e p.val) (clearedHNum isFree B Lp freeIdx p.val))))

/-- **LINEAR `Z`-DEGREE BOUND FOR `clearedF0Num` (ZERO QUADRATIC BLOWUP!):**
    `deg_Z(clearedF0Num e) ≤ nonFreeCount 0 (e + 1) * D_Z + d`. -/
theorem hasDegLe_clearedF0Num (isFree : Nat → Bool) (B : Nat → KPoly K)
    (A0p : Nat → KPoly K) (Lp : Nat → Nat → KPoly K) (e0 D_Z d : Nat)
    (hB : ∀ j, HasDegLe (B j) D_Z)
    (hA0 : ∀ n, HasDegLe (A0p n) (D_Z + d))
    (hL : ∀ e p, HasDegLe (Lp e p) D_Z) :
    ∀ e : Nat, HasDegLe (clearedF0Num isFree B A0p Lp e0 e) (nonFreeCount isFree 0 (e + 1) * D_Z + d) := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [clearedF0Num]
    cases hf : isFree e
    · simp only [Bool.false_eq_true, ite_false]
      have hnf : nonFreeCount isFree 0 (e + 1) = nonFreeCount isFree 0 e + 1 := by
        simp only [nonFreeCount, Nat.zero_le, ite_true, hf, Bool.false_eq_true, ite_false]
      apply hasDegLe_pNeg
      apply hasDegLe_pAdd
      · have h1 := hasDegLe_pMul (hasDegLe_segProd isFree B D_Z hB 0 e) (hA0 (e0 + e))
        exact hasDegLe_mono h1 (by rw [hnf, Nat.succ_mul]; omega)
      · apply hasDegLe_cSum; intro p
        have hih := ih p.val p.isLt
        have hseg := hasDegLe_segProd isFree B D_Z hB (p.val + 1) e
        have h2 := hasDegLe_pMul (hL e p.val) hih
        have h3 := hasDegLe_pMul hseg h2
        have hadd := nonFreeCount_add isFree (Nat.zero_le (p.val + 1)) (Nat.succ_le_of_lt p.isLt)
        have hdeg_le : nonFreeCount isFree (p.val + 1) e * D_Z + (D_Z + (nonFreeCount isFree 0 (p.val + 1) * D_Z + d)) ≤
            nonFreeCount isFree 0 (e + 1) * D_Z + d := by
          rw [hnf, ← hadd, Nat.succ_mul, Nat.add_mul]
          omega
        exact hasDegLe_mono h3 hdeg_le
    · simp only [ite_true]
      exact hasDegLe_pZero _

/-- **LINEAR `Z`-DEGREE BOUND FOR `clearedHNum` (ZERO QUADRATIC BLOWUP!):**
    `deg_Z(clearedHNum freeIdx e) ≤ nonFreeCount 0 (e + 1) * D_Z`. -/
theorem hasDegLe_clearedHNum (isFree : Nat → Bool) (B : Nat → KPoly K)
    (Lp : Nat → Nat → KPoly K) (freeIdx D_Z : Nat)
    (hB : ∀ j, HasDegLe (B j) D_Z)
    (hL : ∀ e p, HasDegLe (Lp e p) D_Z) :
    ∀ e : Nat, HasDegLe (clearedHNum isFree B Lp freeIdx e) (nonFreeCount isFree 0 (e + 1) * D_Z) := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [clearedHNum]
    cases hf : isFree e
    · simp only [Bool.false_eq_true, ite_false]
      have hnf : nonFreeCount isFree 0 (e + 1) = nonFreeCount isFree 0 e + 1 := by
        simp only [nonFreeCount, Nat.zero_le, ite_true, hf, Bool.false_eq_true, ite_false]
      apply hasDegLe_pNeg
      apply hasDegLe_cSum; intro p
      have hih := ih p.val p.isLt
      have hseg := hasDegLe_segProd isFree B D_Z hB (p.val + 1) e
      have h2 := hasDegLe_pMul (hL e p.val) hih
      have h3 := hasDegLe_pMul hseg h2
      have hadd := nonFreeCount_add isFree (Nat.zero_le (p.val + 1)) (Nat.succ_le_of_lt p.isLt)
      have hdeg_le : nonFreeCount isFree (p.val + 1) e * D_Z + (D_Z + nonFreeCount isFree 0 (p.val + 1) * D_Z) ≤
          nonFreeCount isFree 0 (e + 1) * D_Z := by
        rw [hnf, ← hadd, Nat.succ_mul, Nat.add_mul]
        omega
      exact hasDegLe_mono h3 hdeg_le
    · simp only [ite_true]
      by_cases he : e = freeIdx
      · rw [ite_t he]; exact hasDegLe_segProd isFree B D_Z hB 0 (e + 1)
      · rw [ite_f he]; exact hasDegLe_pZero _

/-- **POINTWISE BACK-SUBSTITUTION INVARIANT (VALID AT EVERY `r : K`, NO DIVISION!):**
    For any `r : K` and any solution `f : Fin C.k → K` of the lower-triangular recurrence at `r`,
    `P_before(e + 1)(r) * f[e] = F0_num(e)(r) + ∑_{ν < m} f[Z_B[ν]] * H_num(Z_B[ν], e)(r)`. -/
theorem clearedBackSub_eval_invariant
    (isFree : Nat → Bool) (B : Nat → KPoly K)
    (A0p : Nat → KPoly K) (Lp : Nat → Nat → KPoly K)
    (e0 k D_Z d : Nat)
    (hB : ∀ j, HasDegLe (B j) D_Z)
    (hA0 : ∀ n, HasDegLe (A0p n) (D_Z + d))
    (hL : ∀ e p, HasDegLe (Lp e p) D_Z)
    (Z_B : List (Fin k)) (hZB_nd : Z_B.Nodup)
    (hZB_iff : ∀ j : Fin k, j ∈ Z_B ↔ isFree j.val = true)
    (r : K) (f : Fin k → K)
    (hrec : ∀ e : Fin k,
      KField.add (pEval (A0p (e0 + e.val)) (D_Z + d) r)
        (KField.add (KField.mul (pEval (B e.val) D_Z r) (f e))
          (finSum (fun p : Fin e.val => KField.mul (pEval (Lp e.val p.val) D_Z r) (f ⟨p.val, Nat.lt_trans p.isLt e.isLt⟩)))) =
        KField.zero) :
    ∀ e : Fin k,
      KField.mul (pEval (segProd isFree B 0 (e.val + 1)) (nonFreeCount isFree 0 (e.val + 1) * D_Z) r) (f e) =
      KField.add
        (pEval (clearedF0Num isFree B A0p Lp e0 e.val) (nonFreeCount isFree 0 (e.val + 1) * D_Z + d) r)
        (finSum (fun ν : Fin Z_B.length =>
          KField.mul (f (Z_B.get ν))
            (pEval (clearedHNum isFree B Lp (Z_B.get ν).val e.val) (nonFreeCount isFree 0 (e.val + 1) * D_Z) r))) := by
  intro ⟨ev, hev⟩
  induction ev using Nat.strongRecOn with
  | ind ev ih =>
    cases hf : isFree ev
    · -- Non-free index: `segProd 0 (ev + 1) = segProd 0 ev * B ev`
      have hnf : nonFreeCount isFree 0 (ev + 1) = nonFreeCount isFree 0 ev + 1 := by
        simp only [nonFreeCount, Nat.zero_le, ite_true, hf, Bool.false_eq_true, ite_false]
      have hP_step : segProd isFree B 0 (ev + 1) = pMul (segProd isFree B 0 ev) (B ev) := by
        simp only [segProd, Nat.zero_le, ite_true, hf, Bool.false_eq_true, ite_false]
      have hP_eval : pEval (segProd isFree B 0 (ev + 1)) (nonFreeCount isFree 0 (ev + 1) * D_Z) r =
          KField.mul (pEval (segProd isFree B 0 ev) (nonFreeCount isFree 0 ev * D_Z) r) (pEval (B ev) D_Z r) := by
        rw [hP_step, hnf, Nat.succ_mul]
        exact pEval_pMul (hasDegLe_segProd isFree B D_Z hB 0 ev) (hB ev) r
      -- From `hrec ⟨ev, hev⟩`: `B(ev)(r) * f(ev) = -(A0(e0+ev)(r) + ∑_{p < ev} L(ev, p)(r) * f(p))`
      have hbf : KField.mul (pEval (B ev) D_Z r) (f ⟨ev, hev⟩) =
          KField.neg (KField.add (pEval (A0p (e0 + ev)) (D_Z + d) r)
            (finSum (fun p : Fin ev => KField.mul (pEval (Lp ev p.val) D_Z r) (f ⟨p.val, Nat.lt_trans p.isLt hev⟩)))) := by
        apply KField.neg_eq_of_add_eq_zero
        have hr0 := hrec ⟨ev, hev⟩
        calc KField.add (KField.add (pEval (A0p (e0 + ev)) (D_Z + d) r)
                          (finSum (fun p : Fin ev => KField.mul (pEval (Lp ev p.val) D_Z r) (f ⟨p.val, Nat.lt_trans p.isLt hev⟩))))
                        (KField.mul (pEval (B ev) D_Z r) (f ⟨ev, hev⟩))
            = KField.add (pEval (A0p (e0 + ev)) (D_Z + d) r)
                (KField.add (finSum (fun p : Fin ev => KField.mul (pEval (Lp ev p.val) D_Z r) (f ⟨p.val, Nat.lt_trans p.isLt hev⟩)))
                            (KField.mul (pEval (B ev) D_Z r) (f ⟨ev, hev⟩))) := KField.add_assoc _ _ _
          _ = KField.add (pEval (A0p (e0 + ev)) (D_Z + d) r)
                (KField.add (KField.mul (pEval (B ev) D_Z r) (f ⟨ev, hev⟩))
                            (finSum (fun p : Fin ev => KField.mul (pEval (Lp ev p.val) D_Z r) (f ⟨p.val, Nat.lt_trans p.isLt hev⟩)))) := by
                rw [KField.add_comm (finSum _)]
          _ = KField.zero := hr0
      rw [hP_eval, KField.mul_assoc, hbf, KField.mul_neg, KField.left_distrib, ← finSum_mul_left]
      -- For each `p < ev`, split `P_before ev = P_seg (p + 1) ev * P_before (p + 1)` and apply IH!
      have hterm : ∀ p : Fin ev,
          KField.mul (pEval (segProd isFree B 0 ev) (nonFreeCount isFree 0 ev * D_Z) r)
            (KField.mul (pEval (Lp ev p.val) D_Z r) (f ⟨p.val, Nat.lt_trans p.isLt hev⟩)) =
          KField.add
            (pEval (pMul (segProd isFree B (p.val + 1) ev)
              (pMul (Lp ev p.val) (clearedF0Num isFree B A0p Lp e0 p.val)))
              (nonFreeCount isFree 0 (ev + 1) * D_Z + d) r)
            (finSum (fun ν : Fin Z_B.length =>
              KField.mul (f (Z_B.get ν))
                (pEval (pMul (segProd isFree B (p.val + 1) ev)
                  (pMul (Lp ev p.val) (clearedHNum isFree B Lp (Z_B.get ν).val p.val)))
                  (nonFreeCount isFree 0 (ev + 1) * D_Z) r))) := by
        intro p
        have hadd := nonFreeCount_add isFree (Nat.zero_le (p.val + 1)) (Nat.succ_le_of_lt p.isLt)
        have hPsplit : pEval (segProd isFree B 0 ev) (nonFreeCount isFree 0 ev * D_Z) r =
            KField.mul
              (pEval (segProd isFree B 0 (p.val + 1)) (nonFreeCount isFree 0 (p.val + 1) * D_Z) r)
              (pEval (segProd isFree B (p.val + 1) ev) (nonFreeCount isFree (p.val + 1) ev * D_Z) r) := by
          rw [← segProd_mul_segProd isFree B (Nat.zero_le (p.val + 1)) (Nat.succ_le_of_lt p.isLt),
              ← hadd, Nat.add_mul]
          exact pEval_pMul (hasDegLe_segProd isFree B D_Z hB 0 (p.val + 1))
                           (hasDegLe_segProd isFree B D_Z hB (p.val + 1) ev) r
        rw [hPsplit]
        have hrearr : KField.mul (KField.mul (pEval (segProd isFree B 0 (p.val + 1)) (nonFreeCount isFree 0 (p.val + 1) * D_Z) r)
                                             (pEval (segProd isFree B (p.val + 1) ev) (nonFreeCount isFree (p.val + 1) ev * D_Z) r))
                                 (KField.mul (pEval (Lp ev p.val) D_Z r) (f ⟨p.val, Nat.lt_trans p.isLt hev⟩)) =
            KField.mul (KField.mul (pEval (segProd isFree B (p.val + 1) ev) (nonFreeCount isFree (p.val + 1) ev * D_Z) r)
                                   (pEval (Lp ev p.val) D_Z r))
                       (KField.mul (pEval (segProd isFree B 0 (p.val + 1)) (nonFreeCount isFree 0 (p.val + 1) * D_Z) r)
                                   (f ⟨p.val, Nat.lt_trans p.isLt hev⟩)) := by
          calc KField.mul (KField.mul (pEval (segProd isFree B 0 (p.val + 1)) _ r) (pEval (segProd isFree B (p.val + 1) ev) _ r))
                          (KField.mul (pEval (Lp ev p.val) D_Z r) (f ⟨p.val, _⟩))
              = KField.mul (pEval (segProd isFree B 0 (p.val + 1)) _ r)
                  (KField.mul (pEval (segProd isFree B (p.val + 1) ev) _ r)
                    (KField.mul (pEval (Lp ev p.val) D_Z r) (f ⟨p.val, _⟩))) := KField.mul_assoc _ _ _
            _ = KField.mul (pEval (segProd isFree B 0 (p.val + 1)) _ r)
                  (KField.mul (KField.mul (pEval (segProd isFree B (p.val + 1) ev) _ r) (pEval (Lp ev p.val) D_Z r))
                              (f ⟨p.val, _⟩)) := by rw [KField.mul_assoc]
            _ = KField.mul (KField.mul (pEval (segProd isFree B (p.val + 1) ev) _ r) (pEval (Lp ev p.val) D_Z r))
                  (KField.mul (pEval (segProd isFree B 0 (p.val + 1)) _ r) (f ⟨p.val, _⟩)) := by
                rw [← KField.mul_assoc, KField.mul_comm (pEval (segProd isFree B 0 (p.val + 1)) _ r), KField.mul_assoc]
        rw [hrearr, ih p.val p.isLt (Nat.lt_trans p.isLt hev), KField.left_distrib, ← finSum_mul_left]
        congr 1
        · have hdegF0 := hasDegLe_clearedF0Num isFree B A0p Lp e0 D_Z d hB hA0 hL p.val
          have hdegSeg := hasDegLe_segProd isFree B D_Z hB (p.val + 1) ev
          have hdeg_eq : nonFreeCount isFree (p.val + 1) ev * D_Z + (D_Z + (nonFreeCount isFree 0 (p.val + 1) * D_Z + d)) =
              nonFreeCount isFree 0 (ev + 1) * D_Z + d := by
            rw [hnf, ← hadd, Nat.succ_mul, Nat.add_mul]; omega
          rw [← hdeg_eq, pEval_pMul hdegSeg (hasDegLe_pMul (hL ev p.val) hdegF0) r,
              pEval_pMul (hL ev p.val) hdegF0 r, KField.mul_assoc]
        · apply finSum_congr; intro ν
          have hdegH := hasDegLe_clearedHNum isFree B Lp (Z_B.get ν).val D_Z hB hL p.val
          have hdegSeg := hasDegLe_segProd isFree B D_Z hB (p.val + 1) ev
          have hdeg_eq : nonFreeCount isFree (p.val + 1) ev * D_Z + (D_Z + nonFreeCount isFree 0 (p.val + 1) * D_Z) =
              nonFreeCount isFree 0 (ev + 1) * D_Z := by
            rw [hnf, ← hadd, Nat.succ_mul, Nat.add_mul]; omega
          rw [← hdeg_eq, pEval_pMul hdegSeg (hasDegLe_pMul (hL ev p.val) hdegH) r,
              pEval_pMul (hL ev p.val) hdegH r]
          calc KField.mul (KField.mul (pEval (segProd isFree B (p.val + 1) ev) _ r) (pEval (Lp ev p.val) D_Z r))
                          (KField.mul (f (Z_B.get ν)) (pEval (clearedHNum isFree B Lp (Z_B.get ν).val p.val) _ r))
              = KField.mul (f (Z_B.get ν))
                  (KField.mul (KField.mul (pEval (segProd isFree B (p.val + 1) ev) _ r) (pEval (Lp ev p.val) D_Z r))
                              (pEval (clearedHNum isFree B Lp (Z_B.get ν).val p.val) _ r)) := by
                rw [← KField.mul_assoc, KField.mul_comm _ (f (Z_B.get ν)), KField.mul_assoc]
            _ = KField.mul (f (Z_B.get ν))
                  (KField.mul (pEval (segProd isFree B (p.val + 1) ev) _ r)
                              (KField.mul (pEval (Lp ev p.val) D_Z r)
                                          (pEval (clearedHNum isFree B Lp (Z_B.get ν).val p.val) _ r))) := by
                rw [KField.mul_assoc]
      rw [finSum_congr hterm, finSum_add, finSum_comm]
      rw [← KField.add_assoc, KField.neg_add_distrib]
      congr 1
      · -- Match `clearedF0Num`!
        rw [clearedF0Num]
        simp only [hf, Bool.false_eq_true, ite_false]
        rw [pEval_pNeg, pEval_pAdd, pEval_cSum, cSum_eq_finSum]
        congr 1; congr 1
        have hdeg_eq : nonFreeCount isFree 0 ev * D_Z + (D_Z + d) = nonFreeCount isFree 0 (ev + 1) * D_Z + d := by
          rw [hnf, Nat.succ_mul]; omega
        rw [← hdeg_eq, pEval_pMul (hasDegLe_segProd isFree B D_Z hB 0 ev) (hA0 (e0 + ev)) r]
      · -- Match `∑_ν f[Z_B[ν]] * clearedHNum`!
        rw [← finSum_neg]
        apply finSum_congr; intro ν
        rw [clearedHNum]
        simp only [hf, Bool.false_eq_true, ite_false]
        rw [pEval_pNeg, KField.mul_neg, pEval_cSum, cSum_eq_finSum, ← finSum_mul_left]
    · -- Free index: `⟨ev, hev⟩ ∈ Z_B`!
      have hmem : (⟨ev, hev⟩ : Fin k) ∈ Z_B := (hZB_iff ⟨ev, hev⟩).mpr hf
      obtain ⟨ν0, hν0⟩ : ∃ ν0 : Fin Z_B.length, Z_B.get ν0 = ⟨ev, hev⟩ := by
        have hgo : ∀ (L : List (Fin k)) (x : Fin k), x ∈ L → ∃ idx : Fin L.length, L.get idx = x := by
          intro L x hx; induction L with
          | nil => cases hx
          | cons hd tl iht =>
            cases hx with
            | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
            | tail _ htl => obtain ⟨idx, hidx⟩ := iht htl; exact ⟨idx.succ, hidx⟩
        exact hgo Z_B ⟨ev, hev⟩ hmem
      have hget_inj : ∀ ν1 ν2 : Fin Z_B.length, Z_B.get ν1 = Z_B.get ν2 → ν1 = ν2 := by
        have hgo : ∀ (L : List (Fin k)), L.Nodup → ∀ (i j : Fin L.length), L.get i = L.get j → i = j := by
          intro L hL; induction L with
          | nil => intro i; exact Fin.elim0 i
          | cons hd tl iht =>
            have hc := List.nodup_cons.mp hL
            intro i j hij
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => rfl
              | succ j' =>
                exfalso
                have hm := List.get_mem tl j'
                have heq : hd = tl.get j' := hij
                rw [← heq] at hm; exact hc.1 hm
            | succ i' =>
              cases j using Fin.cases with
              | zero =>
                exfalso
                have hm := List.get_mem tl i'
                have heq : tl.get i' = hd := hij
                rw [heq] at hm; exact hc.1 hm
              | succ j' => exact congrArg Fin.succ (iht hc.2 i' j' hij)
        exact hgo Z_B hZB_nd
      rw [clearedF0Num]; simp only [hf, ite_true]
      rw [pEval_pZero, KField.zero_add]
      have hcong : finSum (fun ν : Fin Z_B.length =>
          KField.mul (f (Z_B.get ν))
            (pEval (clearedHNum isFree B Lp (Z_B.get ν).val ev) (nonFreeCount isFree 0 (ev + 1) * D_Z) r)) =
          finSum (fun ν : Fin Z_B.length =>
            if ν = ν0 then KField.mul (f ⟨ev, hev⟩) (pEval (segProd isFree B 0 (ev + 1)) (nonFreeCount isFree 0 (ev + 1) * D_Z) r)
            else KField.zero) := by
        apply finSum_congr; intro ν
        rw [clearedHNum]; simp only [hf, ite_true]
        by_cases hν : ν = ν0
        · subst hν
          have hval : (Z_B.get ν).val = ev := congrArg Fin.val hν0
          rw [ite_t hval.symm, ite_t rfl, hν0]
        · have hne : ev ≠ (Z_B.get ν).val := fun h => hν (hget_inj ν ν0 (Fin.ext (by rw [← h, hν0])))
          rw [ite_f hne, ite_f hν, pEval_pZero, KField.mul_zero]
      rw [hcong, finSum_single, KField.mul_comm]

/-- **STEP 2 (CLEARED-NUMERATOR `K[Z]` SUBSPACE DECOMPOSITION, PAPER 1 APPENDIX A.2):**
    Given a nonzero `K[Z]` interpolation pair `(A0, Ai)`, EITHER:
    - (`inl`) there exists a nonzero polynomial `p_low ∈ K[Z]` of degree `≤ D_Z + d` vanishing at EVERY
      `r ∈ K` admitting any recurrence solution (giving `|G| ≤ D_Z + d ≤ k * D_Z + d`), OR
    - (`inr`) there exist `m ≤ t - 1`, a nonzero common denominator `P_total ∈ K[Z]` (`deg_Z ≤ (k - m) * D_Z`),
      cleared particular curve `F0_tilde : Fin C.k → KPoly K` (`deg_Z ≤ (k - m) * D_Z + d`), and
      cleared basis `H_tilde : Fin m → Fin C.k → KPoly K` (`deg_Z ≤ (k - m) * D_Z`) such that:
      1. At EVERY `r` with `pEval P_total ((k - m) * D_Z) r ≠ 0`, the specialized basis `H_tilde(r)`
         is `K`-linearly independent!
      2. At EVERY `r` and EVERY solution `f_r` of the recurrence, there exists `c : Fin m → K` with
         `P_total(r) * f_r(e) = F0_tilde(e)(r) + ∑_ν c_ν * H_tilde(ν, e)(r)`! -/
theorem frs_poly_subspace_decomposition (C : FRSCode K) {t d D_Z D : Nat}
    (ht_pos : 1 ≤ t)
    (A0 : Fin (D + C.k) → Fin (D_Z + d + 1) → K)
    (Ai : Fin t → Fin (D + 1) → Fin (D_Z + 1) → K)
    (hAi_ne : ∃ (i : Fin t) (ex : Fin (D + 1)) (ez : Fin (D_Z + 1)), Ai i ex ez ≠ KField.zero) :
    (∃ (p_low : KPoly K),
      HasDegLe p_low (D_Z + d) ∧ (∃ n, p_low n ≠ KField.zero) ∧
      ∀ (r : K) (f : Fin C.k → K),
        (∀ e : Fin (D + C.k),
          KField.add (evalPoly (A0 e) r) (shiftOpCoeff C (fun i ex => evalPoly (Ai i ex) r) f e.val) = KField.zero) →
        pEval p_low (D_Z + d) r = KField.zero) ∨
    (∃ (m : Nat) (_hm : m ≤ t - 1)
       (P_total : KPoly K) (F0_tilde : Fin C.k → KPoly K) (H_tilde : Fin m → Fin C.k → KPoly K),
      HasDegLe P_total ((C.k - m) * D_Z) ∧
      (∃ n, P_total n ≠ KField.zero) ∧
      (∀ e : Fin C.k, HasDegLe (F0_tilde e) ((C.k - m) * D_Z + d)) ∧
      (∀ (ν : Fin m) (e : Fin C.k), HasDegLe (H_tilde ν e) ((C.k - m) * D_Z)) ∧
      (∀ (r : K), pEval P_total ((C.k - m) * D_Z) r ≠ KField.zero →
        ∀ c : Fin m → K,
          (∀ e : Fin C.k, finSum (fun ν => KField.mul (c ν) (pEval (H_tilde ν e) ((C.k - m) * D_Z) r)) = KField.zero) →
          ∀ ν : Fin m, c ν = KField.zero) ∧
      (∀ (r : K) (f : Fin C.k → K),
        (∀ e : Fin (D + C.k),
          KField.add (evalPoly (A0 e) r) (shiftOpCoeff C (fun i ex => evalPoly (Ai i ex) r) f e.val) = KField.zero) →
        ∃ c : Fin m → K, ∀ e : Fin C.k,
          KField.mul (pEval P_total ((C.k - m) * D_Z) r) (f e) =
            KField.add (pEval (F0_tilde e) ((C.k - m) * D_Z + d) r)
              (finSum (fun ν => KField.mul (c ν) (pEval (H_tilde ν e) ((C.k - m) * D_Z) r))))) := by
  obtain ⟨he0, ⟨i0, ez0, hi0ez0⟩, hmin⟩ := minNonzeroPolyDeg_spec Ai hAi_ne
  let e0 := minNonzeroPolyDeg Ai
  -- Check degenerate low-X-degree case: `∃ n < e0, A0 n ≠ 0`!
  by_cases hlow : ∃ (n : Fin (D + C.k)) (ez : Fin (D_Z + d + 1)), n.val < e0 ∧ A0 n ez ≠ KField.zero
  · left
    obtain ⟨n, ez, hn_lt, hnez⟩ := hlow
    refine ⟨finToPoly (A0 n), hasDegLe_finToPoly (A0 n), ⟨ez.val, by simp [finToPoly, ez.isLt, hnez]⟩, ?_⟩
    intro r f hrec
    rw [pEval_finToPoly]
    have hshift0 : shiftOpCoeff C (fun i ex => evalPoly (Ai i ex) r) f n.val = KField.zero := by
      unfold shiftOpCoeff
      refine Eq.trans ?_ (finSum_zero C.k)
      apply finSum_congr; intro idx
      by_cases hcond : idx.val ≤ n.val ∧ n.val - idx.val ≤ D
      · rw [ite_t hcond]
        have hsum0 : finSum (fun i : Fin t =>
            if h : n.val - idx.val < D + 1 then
              KField.mul (evalPoly (Ai i ⟨n.val - idx.val, h⟩) r) (KField.kpow C.omega (i.val * idx.val))
            else KField.zero) = KField.zero := by
          refine Eq.trans ?_ (finSum_zero t)
          apply finSum_congr; intro i
          have hlt : n.val - idx.val < D + 1 := Nat.lt_succ_of_le hcond.2
          rw [dite_t hlt]
          have hev0 : evalPoly (Ai i ⟨n.val - idx.val, hlt⟩) r = KField.zero := by
            unfold evalPoly
            refine Eq.trans ?_ (finSum_zero (D_Z + 1))
            apply finSum_congr; intro ez'
            rw [hmin i ⟨n.val - idx.val, hlt⟩ ez' (by show n.val - idx.val < e0; omega), KField.zero_mul]
          rw [hev0, KField.zero_mul]
        rw [hsum0, KField.mul_zero]
      · rw [ite_f hcond]
    have hrn := hrec n
    rw [hshift0, KField.add_zero] at hrn
    exact hrn
  · -- Regular case: `∀ n < e0, A0 n = 0`!
    right
    let B : Nat → KPoly K := diagPoly C Ai e0 he0
    let A0p : Nat → KPoly K := fun n => if h : n < D + C.k then finToPoly (A0 ⟨n, h⟩) else pZero
    let Lp : Nat → Nat → KPoly K := lowerPoly C Ai e0
    have hB_deg : ∀ j, HasDegLe (B j) D_Z := hasDegLe_diagPoly C Ai e0 he0
    have hA0_deg : ∀ n, HasDegLe (A0p n) (D_Z + d) := by
      intro n; unfold A0p; split
      · exact hasDegLe_finToPoly _
      · exact hasDegLe_pZero _
    have hL_deg : ∀ e p, HasDegLe (Lp e p) D_Z := hasDegLe_lowerPoly C Ai e0
    -- Decidable `isFree j`: `B j` vanishes identically on `0..D_Z`!
    let isFree : Nat → Bool := fun j =>
      (List.finRange (D_Z + 1)).all (fun ez => decide (B j ez.val = KField.zero))
    have hisFree_true : ∀ j, isFree j = true ↔ ∀ ez : Nat, B j ez = KField.zero := by
      intro j
      constructor
      · intro h ez
        by_cases hlt : ez < D_Z + 1
        · have hall := List.all_eq_true.mp h ⟨ez, hlt⟩ (List.mem_finRange _)
          exact of_decide_eq_true hall
        · exact hB_deg j ez (by omega)
      · intro hall
        apply List.all_eq_true.mpr; intro ez _
        exact decide_eq_true (hall ez.val)
    have hisFree_false : ∀ j, isFree j = false → ∃ n, B j n ≠ KField.zero := by
      intro j hf
      apply Classical.byContradiction
      intro hno
      have hall : ∀ n, B j n = KField.zero := fun n => Classical.byContradiction fun h => hno ⟨n, h⟩
      have ht := (hisFree_true j).mpr hall
      rw [ht] at hf
      exact Bool.noConfusion hf
    -- Free index list `Z_B ⊆ Fin C.k` and proof that `m := Z_B.length ≤ t - 1`!
    let Z_B : List (Fin C.k) := (List.finRange C.k).filter (fun j => isFree j.val)
    have hZB_nd : Z_B.Nodup := List.Pairwise.filter _ (List.nodup_finRange C.k)
    have hZB_iff : ∀ j : Fin C.k, j ∈ Z_B ↔ isFree j.val = true := by
      intro j; unfold Z_B; rw [List.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange j, h⟩⟩
    let m := Z_B.length
    have hm_le : m ≤ t - 1 := by
      -- Look at `Z^{ez0}` coefficient of `B(Z, W)`: `Bw i := Ai i ⟨e0, he0⟩ ez0` (nonzero at `i0`!).
      let Bw : Fin t → K := fun i => Ai i ⟨e0, he0⟩ ez0
      have hBw_ne : ∃ i : Fin t, Bw i ≠ KField.zero := ⟨i0, hi0ez0⟩
      let wRoots : List K := Z_B.map (fun j => KField.kpow C.omega j.val)
      have hw_nd : wRoots.Nodup := by
        have hgo : ∀ L : List (Fin C.k), L.Nodup → (L.map (fun j => KField.kpow C.omega j.val)).Nodup := by
          intro L hL; induction L with
          | nil => simp
          | cons a tl iht =>
            have hc := List.nodup_cons.mp hL
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, iht hc.2⟩
            intro hm; rw [List.mem_map] at hm
            obtain ⟨b, hb, hba⟩ := hm
            have : b = a := Classical.byContradiction fun hne => C.homega_order b a hne hba
            subst this; exact hc.1 hb
        exact hgo Z_B hZB_nd
      have hw_roots : ∀ x ∈ wRoots, evalPolyLt Bw x = KField.zero := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨j, hjZB, rfl⟩ := hx
        have hfree := (hisFree_true j.val).mp ((hZB_iff j).mp hjZB) ez0.val
        unfold B diagPoly at hfree
        rw [cSum_poly_apply] at hfree
        rw [← hfree]
        unfold evalPolyLt Bw pScale finToPoly
        apply finSum_congr; intro i
        simp only [ez0.isLt, dite_true]
        rw [KField.mul_comm, ← KField.kpow_mul, Nat.mul_comm]
      have hlt := evalPolyLt_roots_lt ht_pos Bw hBw_ne wRoots hw_nd hw_roots
      have hlen_w : wRoots.length = m := List.length_map _
      omega
    -- Non-free count equals `C.k - m`!
    have hnf_total : nonFreeCount isFree 0 C.k = C.k - m := by
      have h := nonFreeCount_add_freeCount isFree C.k
      change nonFreeCount isFree 0 C.k + m = C.k at h
      omega
    -- Define `P_total`, `F0_tilde`, and `H_tilde`!
    let P_total : KPoly K := segProd isFree B 0 C.k
    let F0_tilde : Fin C.k → KPoly K := fun e =>
      pMul (segProd isFree B (e.val + 1) C.k) (clearedF0Num isFree B A0p Lp e0 e.val)
    let H_tilde : Fin m → Fin C.k → KPoly K := fun ν e =>
      pMul (segProd isFree B (e.val + 1) C.k) (clearedHNum isFree B Lp (Z_B.get ν).val e.val)
    have hP_deg : HasDegLe P_total ((C.k - m) * D_Z) := by
      rw [← hnf_total]; exact hasDegLe_segProd isFree B D_Z hB_deg 0 C.k
    have hP_ne : ∃ n, P_total n ≠ KField.zero :=
      segProd_ne_zero isFree B D_Z hB_deg hisFree_false 0 C.k
    have hF0_deg : ∀ e : Fin C.k, HasDegLe (F0_tilde e) ((C.k - m) * D_Z + d) := by
      intro e
      have h1 := hasDegLe_pMul (hasDegLe_segProd isFree B D_Z hB_deg (e.val + 1) C.k)
                   (hasDegLe_clearedF0Num isFree B A0p Lp e0 D_Z d hB_deg hA0_deg hL_deg e.val)
      have hadd := nonFreeCount_add isFree (Nat.zero_le (e.val + 1)) (Nat.succ_le_of_lt e.isLt)
      exact hasDegLe_mono h1 (by rw [← hnf_total, ← hadd, Nat.add_mul]; omega)
    have hH_deg : ∀ (ν : Fin m) (e : Fin C.k), HasDegLe (H_tilde ν e) ((C.k - m) * D_Z) := by
      intro ν e
      have h1 := hasDegLe_pMul (hasDegLe_segProd isFree B D_Z hB_deg (e.val + 1) C.k)
                   (hasDegLe_clearedHNum isFree B Lp (Z_B.get ν).val D_Z hB_deg hL_deg e.val)
      have hadd := nonFreeCount_add isFree (Nat.zero_le (e.val + 1)) (Nat.succ_le_of_lt e.isLt)
      exact hasDegLe_mono h1 (by rw [← hnf_total, ← hadd, Nat.add_mul]; omega)
    -- Identity matrix on `Z_B`: `H_tilde ν (Z_B.get μ) = if ν = μ then P_total else pZero`!
    have hH_diag : ∀ (ν μ : Fin m),
        H_tilde ν (Z_B.get μ) = if ν = μ then P_total else pZero := by
      intro ν μ
      let eμ := Z_B.get μ
      have hfree_μ : isFree eμ.val = true := (hZB_iff eμ).mp (List.get_mem Z_B μ)
      change pMul (segProd isFree B (eμ.val + 1) C.k) (clearedHNum isFree B Lp (Z_B.get ν).val eμ.val) = _
      rw [clearedHNum]; simp only [hfree_μ, ite_true]
      have hget_inj : ∀ i j : Fin m, Z_B.get i = Z_B.get j → i = j := by
        have hgo : ∀ (L : List (Fin C.k)), L.Nodup → ∀ (i j : Fin L.length), L.get i = L.get j → i = j := by
          intro L hL; induction L with
          | nil => intro i; exact Fin.elim0 i
          | cons hd tl iht =>
            have hc := List.nodup_cons.mp hL
            intro i j hij
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => rfl
              | succ j' =>
                exfalso
                have hm := List.get_mem tl j'
                have heq : hd = tl.get j' := hij
                rw [← heq] at hm; exact hc.1 hm
            | succ i' =>
              cases j using Fin.cases with
              | zero =>
                exfalso
                have hm := List.get_mem tl i'
                have heq : tl.get i' = hd := hij
                rw [heq] at hm; exact hc.1 hm
              | succ j' => exact congrArg Fin.succ (iht hc.2 i' j' hij)
        exact hgo Z_B hZB_nd
      by_cases hνμ : ν = μ
      · subst hνμ
        rw [ite_t rfl, ite_t rfl, pMul_comm]
        exact segProd_mul_segProd isFree B (Nat.zero_le (eμ.val + 1)) (Nat.succ_le_of_lt eμ.isLt)
      · have hne_val : eμ.val ≠ (Z_B.get ν).val := fun h => hνμ (hget_inj ν μ (Fin.ext h.symm))
        rw [ite_f hne_val, ite_f hνμ]
        change CRing.mul _ CRing.zero = CRing.zero
        exact CRing.mul_zero _
    refine ⟨m, hm_le, P_total, F0_tilde, H_tilde, hP_deg, hP_ne, hF0_deg, hH_deg, ?_, ?_⟩
    · -- Linear independence of `H_tilde(r)` whenever `P_total(r) ≠ 0`!
      intro r hPr c hc μ
      have hμ := hc (Z_B.get μ)
      have hcong : finSum (fun ν : Fin m => KField.mul (c ν) (pEval (H_tilde ν (Z_B.get μ)) ((C.k - m) * D_Z) r)) =
          finSum (fun ν : Fin m => if ν = μ then KField.mul (c μ) (pEval P_total ((C.k - m) * D_Z) r) else KField.zero) := by
        apply finSum_congr; intro ν
        rw [hH_diag ν μ]
        by_cases hνμ : ν = μ
        · subst hνμ; rw [ite_t rfl, ite_t rfl]
        · rw [ite_f hνμ, ite_f hνμ, pEval_pZero, KField.mul_zero]
      rw [hcong, finSum_single] at hμ
      rcases KField.mul_eq_zero hμ with hcz | hPz
      · exact hcz
      · exact absurd hPz hPr
    · -- Exact cleared-numerator representation at EVERY `r` and EVERY solution `f`!
      intro r f hrec
      -- First check `f` satisfies the lower-triangular recurrence `hrec_tri`!
      have hrec_tri : ∀ e : Fin C.k,
          KField.add (pEval (A0p (e0 + e.val)) (D_Z + d) r)
            (KField.add (KField.mul (pEval (B e.val) D_Z r) (f e))
              (finSum (fun p : Fin e.val => KField.mul (pEval (Lp e.val p.val) D_Z r) (f ⟨p.val, Nat.lt_trans p.isLt e.isLt⟩)))) =
            KField.zero := by
        intro e
        have he_lt : e0 + e.val < D + C.k := by omega
        have hr0 := hrec ⟨e0 + e.val, he_lt⟩
        have hA0_eq : pEval (A0p (e0 + e.val)) (D_Z + d) r = evalPoly (A0 ⟨e0 + e.val, he_lt⟩) r := by
          unfold A0p; rw [dite_t he_lt, pEval_finToPoly]
        rw [hA0_eq]
        have hmin_r : ∀ (i : Fin t) (ex : Fin (D + 1)), ex.val < e0 → evalPoly (Ai i ex) r = KField.zero := by
          intro i ex hex
          unfold evalPoly
          refine Eq.trans ?_ (finSum_zero (D_Z + 1))
          apply finSum_congr; intro ez
          rw [hmin i ex ez hex, KField.zero_mul]
        have htri := shiftOpCoeff_lowerTriangular C (fun i ex => evalPoly (Ai i ex) r) e0 he0 hmin_r f e
        rw [htri] at hr0
        rw [← hr0]
        congr 1; congr 1
        · rw [pEval_diagPoly]
        · -- Match `∑_{p : Fin e.val} L(e, p) * f p` with `∑_{m : Fin C.k} (if m < e then lowerEntry ... * f m else 0)`!
          have hfin_ext : ∀ (a b : Nat) (hab : a ≤ b) (g : Fin b → K),
              finSum (fun p : Fin a => g ⟨p.val, Nat.lt_of_lt_of_le p.isLt hab⟩) =
              finSum (fun m : Fin b => if m.val < a then g m else KField.zero) := by
            intro a b hab g
            have hgo : ∀ k : Nat, (hk : k ≤ b) →
                finSum (fun m : Fin k => if m.val < a then g ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩ else KField.zero) =
                if hka : k ≤ a then finSum (fun p : Fin k => g ⟨p.val, Nat.lt_of_lt_of_le p.isLt hk⟩)
                else finSum (fun p : Fin a => g ⟨p.val, Nat.lt_of_lt_of_le p.isLt hab⟩) := by
              intro k hk
              induction k with
              | zero => simp [finSum]
              | succ k ihk =>
                rw [finSum_split_last]
                dsimp only [Fin.val_castSucc, Fin.val_last]
                rw [ihk (Nat.le_of_succ_le hk)]
                by_cases hka : k + 1 ≤ a
                · rw [dite_t hka, dite_t (Nat.le_of_succ_le hka), ite_t (by omega)]; rfl
                · rw [dite_f hka]
                  by_cases hka2 : k ≤ a
                  · have heq : k = a := by omega
                    rw [dite_t hka2, ite_f (by omega), KField.add_zero]
                    subst heq; rfl
                  · rw [dite_f hka2, ite_f (by omega), KField.add_zero]
            have hfull := hgo b (Nat.le_refl b)
            by_cases hba : b ≤ a
            · have heq : a = b := by omega
              subst heq
              rw [dite_t (Nat.le_refl a)] at hfull
              exact hfull.symm
            · rw [dite_f hba] at hfull
              exact hfull.symm
          have hL_congr : finSum (fun p : Fin e.val => KField.mul (pEval (Lp e.val p.val) D_Z r) (f ⟨p.val, Nat.lt_trans p.isLt e.isLt⟩)) =
              finSum (fun p : Fin e.val => KField.mul (lowerEntry C (fun i ex => evalPoly (Ai i ex) r) e0 e.val p.val) (f ⟨p.val, Nat.lt_trans p.isLt e.isLt⟩)) :=
            finSum_congr (fun p => by rw [pEval_lowerPoly])
          rw [hL_congr]
          exact hfin_ext e.val C.k (Nat.le_of_lt e.isLt)
            (fun m => KField.mul (lowerEntry C (fun i ex => evalPoly (Ai i ex) r) e0 e.val m.val) (f m))
      have hinv := clearedBackSub_eval_invariant isFree B A0p Lp e0 C.k D_Z d hB_deg hA0_deg hL_deg Z_B hZB_nd hZB_iff r f hrec_tri
      refine ⟨fun ν => f (Z_B.get ν), ?_⟩
      intro e
      have he_inv := hinv e
      have hadd := nonFreeCount_add isFree (Nat.zero_le (e.val + 1)) (Nat.succ_le_of_lt e.isLt)
      have hP_split : pEval P_total ((C.k - m) * D_Z) r =
          KField.mul
            (pEval (segProd isFree B (e.val + 1) C.k) (nonFreeCount isFree (e.val + 1) C.k * D_Z) r)
            (pEval (segProd isFree B 0 (e.val + 1)) (nonFreeCount isFree 0 (e.val + 1) * D_Z) r) := by
        unfold P_total
        rw [← segProd_mul_segProd isFree B (Nat.zero_le (e.val + 1)) (Nat.succ_le_of_lt e.isLt),
            pMul_comm, ← hnf_total, ← hadd, Nat.add_comm (nonFreeCount isFree 0 (e.val + 1)), Nat.add_mul]
        exact pEval_pMul (hasDegLe_segProd isFree B D_Z hB_deg (e.val + 1) C.k)
                         (hasDegLe_segProd isFree B D_Z hB_deg 0 (e.val + 1)) r
      rw [hP_split, KField.mul_assoc, he_inv, KField.left_distrib, ← finSum_mul_left]
      congr 1
      · unfold F0_tilde
        have hdeg_eq : nonFreeCount isFree (e.val + 1) C.k * D_Z + (nonFreeCount isFree 0 (e.val + 1) * D_Z + d) =
            (C.k - m) * D_Z + d := by
          rw [← hnf_total, ← hadd, Nat.add_mul]; omega
        rw [← hdeg_eq,
            pEval_pMul (hasDegLe_segProd isFree B D_Z hB_deg (e.val + 1) C.k)
                       (hasDegLe_clearedF0Num isFree B A0p Lp e0 D_Z d hB_deg hA0_deg hL_deg e.val) r]
      · apply finSum_congr; intro ν
        unfold H_tilde
        have hdeg_eq : nonFreeCount isFree (e.val + 1) C.k * D_Z + nonFreeCount isFree 0 (e.val + 1) * D_Z =
            (C.k - m) * D_Z := by
          rw [← hnf_total, ← hadd, Nat.add_mul]; omega
        rw [← hdeg_eq,
            pEval_pMul (hasDegLe_segProd isFree B D_Z hB_deg (e.val + 1) C.k)
                       (hasDegLe_clearedHNum isFree B Lp (Z_B.get ν).val D_Z hB_deg hL_deg e.val) r,
            ← KField.mul_assoc, KField.mul_comm _ (f (Z_B.get ν)), KField.mul_assoc]

end ClearedBackSub

-- =============================================================================
-- 6. Step 3: Adjugate Pole-Clearing & Exact Linear-in-`N` Theorem B MCA + CA
-- =============================================================================

section TheoremBProof

variable {K : Type} [KField K]

private noncomputable def cDecide (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

private theorem cDecide_eq_true {p : Prop} (h : p) : cDecide p = true :=
  @decide_eq_true p (Classical.propDecidable p) h

private theorem of_cDecide_eq_true {p : Prop} (h : cDecide p = true) : p :=
  @of_decide_eq_true p (Classical.propDecidable p) h

private theorem listSum_mono {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : listSum L f ≤ listSum L g := by
  induction L with
  | nil => simp [listSum]
  | cons a tl ih =>
    simp only [listSum_cons]
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem listSum_mul_right {α : Type} (L : List α) (f : α → Nat) (c : Nat) :
    listSum L (fun x => f x * c) = listSum L f * c := by
  induction L with
  | nil => simp [listSum]
  | cons a tl ih =>
    simp only [listSum_cons, ih, Nat.add_mul]

private theorem filter_partition_length {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a
    · simp only [Bool.false_eq_true, Bool.not_false, ite_false, ite_true, List.length_cons]
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
      omega

private theorem nodup_filter_local {α : Type} (p : α → Bool) {L : List α} (hnd : L.Nodup) :
    (L.filter p).Nodup :=
  List.Pairwise.filter p hnd

private theorem cartPow_elem_length_local {α : Type} (S : List α) :
    ∀ (m : Nat) (T : List α), T ∈ cartPow S m → T.length = m := by
  intro m
  induction m with
  | zero =>
    intro T hT
    simp only [cartPow, List.mem_singleton] at hT
    subst hT; rfl
  | succ m ih =>
    intro T hT
    simp only [cartPow, List.mem_flatMap, List.mem_map] at hT
    obtain ⟨_, _, rest, hrest, rfl⟩ := hT
    simp only [List.length_cons, ih rest hrest]

private theorem cartPow_mem_entries_local {α : Type} {S : List α} :
    ∀ {m : Nat} {T : List α}, T ∈ cartPow S m → ∀ x ∈ T, x ∈ S := by
  intro m
  induction m with
  | zero =>
    intro T hT x hx
    simp only [cartPow, List.mem_singleton] at hT
    subst hT; cases hx
  | succ m ih =>
    intro T hT x hx
    simp only [cartPow, List.mem_flatMap, List.mem_map] at hT
    obtain ⟨a, ha, rest, hrest, rfl⟩ := hT
    cases hx with
    | head => exact ha
    | tail _ htl => exact ih hrest x htl

private theorem cartPow_subset_local {α : Type} {S1 S2 : List α} (hsub : ∀ x ∈ S1, x ∈ S2) :
    ∀ (m : Nat) (T : List α), T ∈ cartPow S1 m → T ∈ cartPow S2 m := by
  intro m
  induction m with
  | zero => intro T hT; exact hT
  | succ m ih =>
    intro T hT
    simp only [cartPow, List.mem_flatMap, List.mem_map] at hT ⊢
    obtain ⟨a, ha, rest, hrest, rfl⟩ := hT
    exact ⟨a, hsub a ha, rest, ih rest hrest, rfl⟩

/-- **THEOREM B (EXACT ZERO-BIG-O CAPACITY-OPTIMAL LINEAR-IN-`N` MCA OVER ANY FIELD `K`):**
    Formalization of Paper 1 Theorem 5 (Appendix A.2) over an arbitrary commutative field `K`
    (prime fields such as `KoalaBear` and characteristic-2 binary fields such as `BF64` alike):
    Under Paper 1 Eq. (eq:thmB-cond),
      `C.M * (C.s - t + 1) < (t + 1) * D + C.k + t`,
      `d * (C.M * (C.s - t + 1) - (D + C.k)) < ((t + 1) * D + C.k + t - C.M * (C.s - t + 1)) * (D_Z + 1)`,
      `D + C.k ≤ A * (C.s - t + 1)`, `C.k ≤ A_CA * C.s`, `A_CA ≤ A ≤ C.M`,
    EVERY finite nodup list `G ⊆ K` of unexplained good parameters satisfies the exact
    pure-Nat linear-in-`N` inequality:
      `G.length * ((A - (C.k - 1) / C.s)^(t - 1) * (A - A_CA + 1)) ≤`
      `  ((A - (C.k - 1) / C.s)^(t - 1) * (A - A_CA + 1) + t * C.M^t + (t - 1) * C.M^(t - 1) * (A - A_CA + 1)) * (C.k * D_Z + d)`. -/
theorem frs_linear_operator_mca_theorem_b (C : FRSCode K) {t d D_Z D A_CA A : Nat}
    (ht_pos : 1 ≤ t) (ht_le : t ≤ C.s)
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (hsurplus_pos : C.M * (C.s - t + 1) < (t + 1) * D + C.k + t)
    (hDZ_exist : d * (C.M * (C.s - t + 1) - (D + C.k)) <
      ((t + 1) * D + C.k + t - C.M * (C.s - t + 1)) * (D_Z + 1))
    (hnondeg : D + C.k ≤ C.M * (C.s - t + 1))
    (hA_thresh : D + C.k ≤ A * (C.s - t + 1))
    (hACA_rate : C.k ≤ A_CA * C.s)
    (hACA_le : A_CA ≤ A) (hA_le : A ≤ C.M)
    (G : List K) (hG_nd : G.Nodup)
    (hG_unexp : ∀ r ∈ G,
      ∃ (f_r : Fin C.k → K) (S_r : List (Fin C.M)),
        S_r.Nodup ∧ A ≤ S_r.length ∧
        (∀ j ∈ S_r, blockAgrees C f_r (evalCurveWord u r) j) ∧
        (∀ F : Fin (d + 1) → Fin C.k → K,
          A_CA ≤ (globalAgreeBlocks C u F).length →
          ∃ idx : Fin C.k, f_r idx ≠ evalCurvePoly F r idx)) :
    G.length * ((A - (C.k - 1) / C.s) ^ (t - 1) * (A - A_CA + 1)) ≤
      ((A - (C.k - 1) / C.s) ^ (t - 1) * (A - A_CA + 1) +
        t * C.M ^ t +
        (t - 1) * C.M ^ (t - 1) * (A - A_CA + 1)) * (C.k * D_Z + d) := by
  let gap := A - (C.k - 1) / C.s
  let step := A - A_CA + 1
  -- Step 1: K[Z] bivariate curve interpolation!
  obtain ⟨A0, Ai, hAi_ne, hinterp⟩ :=
    frs_poly_curve_interpolation_exists C ht_pos ht_le u hsurplus_pos hDZ_exist hnondeg
  -- Every `r ∈ G` yields an agreeing `f_r` satisfying the recurrence at `r`!
  have hG_rec : ∀ r ∈ G,
      ∃ (f_r : Fin C.k → K) (S_r : List (Fin C.M)),
        S_r.Nodup ∧ A ≤ S_r.length ∧
        (∀ j ∈ S_r, blockAgrees C f_r (evalCurveWord u r) j) ∧
        (∀ F : Fin (d + 1) → Fin C.k → K,
          A_CA ≤ (globalAgreeBlocks C u F).length →
          ∃ idx : Fin C.k, f_r idx ≠ evalCurvePoly F r idx) ∧
        (∀ e : Fin (D + C.k),
          KField.add (evalPoly (A0 e) r) (shiftOpCoeff C (fun i ex => evalPoly (Ai i ex) r) f_r e.val) = KField.zero) := by
    intro r hr
    obtain ⟨f_r, S_r, hnd, hlen, hagr, hunexp⟩ := hG_unexp r hr
    have hS_thresh : D + C.k ≤ S_r.length * (C.s - t + 1) :=
      Nat.le_trans hA_thresh (Nat.mul_le_mul_right _ hlen)
    exact ⟨f_r, S_r, hnd, hlen, hagr, hunexp,
      frs_poly_agreeing_satisfies_recurrence C ht_pos ht_le u A0 Ai hinterp r f_r S_r hnd hagr hS_thresh⟩
  -- Step 2: Cleared-numerator lower-triangular K[Z] subspace decomposition!
  rcases frs_poly_subspace_decomposition C ht_pos A0 Ai hAi_ne with hlow | hreg
  · -- Degenerate low-X-degree branch: `G.length ≤ D_Z + d ≤ C.k * D_Z + d`!
    obtain ⟨p_low, hp_deg, hp_ne, hp_root⟩ := hlow
    have hG_le : G.length ≤ D_Z + d := by
      apply pRoots_le_deg hp_deg hp_ne G hG_nd
      intro r hr
      obtain ⟨f_r, _, _, _, _, _, hrec⟩ := hG_rec r hr
      exact hp_root r f_r hrec
    have hDZ_le : D_Z + d ≤ C.k * D_Z + d := by
      have hk1 : 1 ≤ C.k := C.hk_pos
      have h1 : D_Z ≤ C.k * D_Z := by
        calc D_Z = 1 * D_Z := (Nat.one_mul D_Z).symm
          _ ≤ C.k * D_Z := Nat.mul_le_mul_right D_Z hk1
      omega
    have hG_le_kd : G.length ≤ C.k * D_Z + d := Nat.le_trans hG_le hDZ_le
    calc G.length * (gap ^ (t - 1) * step)
        ≤ (C.k * D_Z + d) * (gap ^ (t - 1) * step) := Nat.mul_le_mul_right _ hG_le_kd
      _ = (gap ^ (t - 1) * step) * (C.k * D_Z + d) := Nat.mul_comm _ _
      _ ≤ (gap ^ (t - 1) * step + t * C.M ^ t + (t - 1) * C.M ^ (t - 1) * step) * (C.k * D_Z + d) :=
          Nat.mul_le_mul_right _ (by omega)
  · -- Regular branch: cleared-numerator basis `P_total, F0_tilde, H_tilde` with `m ≤ t - 1`!
    obtain ⟨m, hm_le, P_total, F0_tilde, H_tilde, hP_deg, hP_ne, hF0_deg, hH_deg, hH_indep, hrepr⟩ := hreg
    let D_M := (C.k - m) * D_Z
    have hDM_le : D_M ≤ C.k * D_Z := Nat.mul_le_mul_right D_Z (Nat.sub_le C.k m)
    -- Partition `G` into degenerate poles `G_deg` (`P_total(r) = 0`) and regular points `G_reg` (`P_total(r) ≠ 0`)!
    let isPole : K → Bool := fun r => decide (pEval P_total D_M r = KField.zero)
    let G_deg := G.filter isPole
    let G_reg := G.filter (fun r => !isPole r)
    have hG_part : G_deg.length + G_reg.length = G.length := filter_partition_length G isPole
    have hGdeg_nd : G_deg.Nodup := nodup_filter_local _ hG_nd
    have hGreg_nd : G_reg.Nodup := nodup_filter_local _ hG_nd
    have hGdeg_le : G_deg.length ≤ D_M := by
      apply pRoots_le_deg hP_deg hP_ne G_deg hGdeg_nd
      intro r hr
      exact of_decide_eq_true (List.mem_filter.mp hr).2
    have hGreg_mem : ∀ r ∈ G_reg, r ∈ G ∧ pEval P_total D_M r ≠ KField.zero := by
      intro r hr
      have hm := List.mem_filter.mp hr
      refine ⟨hm.1, ?_⟩
      intro hz
      have hbt : isPole r = true := decide_eq_true hz
      have hnb := hm.2
      rw [hbt] at hnb
      exact Bool.noConfusion hnb
    -- Safe block extractor for any `T : List (Fin C.M)` and index `a : Fin m`:
    let Tget (T : List (Fin C.M)) (a : Fin m) : Fin C.M :=
      if h : a.val < T.length then T.get ⟨a.val, h⟩ else ⟨0, C.hM_pos⟩
    have hTget_mem : ∀ (T : List (Fin C.M)), T.length = m → ∀ a : Fin m, Tget T a ∈ T := by
      intro T hTlen a
      unfold Tget
      have hlt : a.val < T.length := by omega
      rw [dite_t hlt]
      exact List.get_mem T ⟨a.val, hlt⟩
    -- Row decoding `Fin (m * C.s) → Fin m × Fin C.s`:
    have hs_pos : 0 < C.s := C.hs_pos
    let rowBlk (row : Fin (m * C.s)) : Fin m :=
      ⟨row.val / C.s, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq row.isLt (Nat.mul_comm m C.s))⟩
    let rowCoord (row : Fin (m * C.s)) : Fin C.s := ⟨row.val % C.s, Nat.mod_lt _ hs_pos⟩
    -- Polynomial evaluation matrix `E_poly T : Fin (m * C.s) → Fin m → KPoly K` (degree `≤ D_M`)!
    let E_poly (T : List (Fin C.M)) : Fin (m * C.s) → Fin m → KPoly K :=
      fun row ν => polyEncode C (H_tilde ν) (Tget T (rowBlk row)) (rowCoord row)
    have hE_deg : ∀ T row ν, HasDegLe (E_poly T row ν) D_M :=
      fun T row ν => hasDegLe_polyEncode C (H_tilde ν) (hH_deg ν) _ _
    -- Nonzero-minor predicate depending ONLY on `T` (NOT on `r`!)!
    let HasMinor (T : List (Fin C.M)) : Prop :=
      T.length = m ∧ ∃ sel : Fin m → Fin (m * C.s),
        ∃ ez : Nat, det (fun a b => E_poly T (sel a) b) ez ≠ KField.zero
    -- Link: if `r ∈ G_reg` and `T` (`T.length = m`) has `FullRankOnBlocks C (H_r r) T`, then `HasMinor T`!
    let H_r (r : K) : Fin m → Fin C.k → K := fun ν e => pEval (H_tilde ν e) D_M r
    have hfull_implies_hasMinor : ∀ (r : K) (T : List (Fin C.M)),
        T.length = m → FullRankOnBlocks C (H_r r) T → HasMinor T := by
      intro r T hTlen hfullT
      refine ⟨hTlen, ?_⟩
      -- Show `E_eval := fun row ν => pEval (E_poly T row ν) D_M r` has `HasFullColRank`!
      let E_eval : Fin (m * C.s) → Fin m → K := fun row ν => pEval (E_poly T row ν) D_M r
      have hfull_E : HasFullColRank E_eval := by
        intro v hv
        apply hfullT v
        intro blk hblk i
        -- Find index `a : Fin m` with `Tget T a = blk`!
        have hex_a : ∃ a : Fin m, Tget T a = blk := by
          have hgo : ∀ (L : List (Fin C.M)), blk ∈ L → ∃ idx : Fin L.length, L.get idx = blk := by
            intro L hL; induction L with
            | nil => cases hL
            | cons hd tl iht =>
              cases hL with
              | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
              | tail _ htl => obtain ⟨idx, hidx⟩ := iht htl; exact ⟨idx.succ, hidx⟩
          obtain ⟨idx, hidx⟩ := hgo T hblk
          refine ⟨⟨idx.val, by omega⟩, ?_⟩
          unfold Tget
          rw [dite_t idx.isLt]
          exact hidx
        obtain ⟨a, ha⟩ := hex_a
        let row : Fin (m * C.s) := ⟨a.val * C.s + i.val, by
          calc a.val * C.s + i.val < a.val * C.s + C.s := Nat.add_lt_add_left i.isLt _
            _ = (a.val + 1) * C.s := by rw [Nat.succ_mul]
            _ ≤ m * C.s := Nat.mul_le_mul_right C.s (Nat.succ_le_of_lt a.isLt)⟩
        have hrb : rowBlk row = a := by
          apply Fin.ext; simp only [rowBlk, row]
          rw [Nat.mul_comm a.val C.s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        have hrc : rowCoord row = i := by
          apply Fin.ext; simp only [rowCoord, row]
          rw [Nat.mul_comm a.val C.s, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        have hrow := hv row
        rw [frsEncode_linComb]
        rw [← hrow]
        apply finSum_congr; intro ν
        rw [KField.mul_comm]
        congr 1
        unfold E_eval E_poly
        rw [hrb, hrc, ha, pEval_polyEncode]
      obtain ⟨sel, hsel⟩ := exists_nonzero_minor_of_full_col_rank E_eval hfull_E
      refine ⟨sel, ?_⟩
      -- If `det (E_poly T ∘ sel)` were identically zero, its evaluation at `r` would be `0`!
      apply Classical.byContradiction
      intro hno
      have hall0 : ∀ ez : Nat, det (fun a b => E_poly T (sel a) b) ez = KField.zero :=
        fun ez => Classical.byContradiction fun hne => hno ⟨ez, hne⟩
      have hev0 : pEval (det (fun a b => E_poly T (sel a) b)) (m * D_M) r = KField.zero := by
        unfold pEval evalPoly
        refine Eq.trans ?_ (finSum_zero (m * D_M + 1))
        apply finSum_congr; intro ez
        dsimp only
        rw [hall0 ez.val, KField.zero_mul]
      rw [pEval_det (fun a b => E_poly T (sel a) b) (fun a b => hE_deg T (sel a) b) r] at hev0
      exact hsel hev0
    -- Choose ONE fixed `m × m` row selector `sel_T T` per tuple `T` (INDEPENDENT of `r`!)!
    let sel_T (T : List (Fin C.M)) : Fin m → Fin (m * C.s) :=
      @dite _ (HasMinor T) (Classical.propDecidable _)
        (fun h => Classical.choose h.2)
        (fun _ a => ⟨a.val * C.s, by
          calc a.val * C.s < a.val * C.s + C.s := Nat.lt_add_of_pos_right hs_pos
            _ = (a.val + 1) * C.s := by rw [Nat.succ_mul]
            _ ≤ m * C.s := Nat.mul_le_mul_right C.s (Nat.succ_le_of_lt a.isLt)⟩)
    let M_T (T : List (Fin C.M)) : Fin m → Fin m → KPoly K :=
      fun a b => E_poly T (sel_T T a) b
    let Delta_T (T : List (Fin C.M)) : KPoly K := det (M_T T)
    let adj_T (T : List (Fin C.M)) : Fin m → Fin m → KPoly K := adj (M_T T)
    let D_T (T : List (Fin C.M)) : KPoly K := pMul P_total (Delta_T T)
    let v_T (T : List (Fin C.M)) (q : Fin m) : KPoly K :=
      let blk := Tget T (rowBlk (sel_T T q))
      let crd := rowCoord (sel_T T q)
      pSub (pMul P_total (uPoly C u blk crd)) (polyEncode C F0_tilde blk crd)
    let c_T (T : List (Fin C.M)) (ν : Fin m) : KPoly K :=
      CRing.cSum (fun q : Fin m => pMul (adj_T T ν q) (v_T T q))
    let N_T (T : List (Fin C.M)) (e : Fin C.k) : KPoly K :=
      pAdd (pMul (Delta_T T) (F0_tilde e))
        (CRing.cSum (fun ν : Fin m => pMul (c_T T ν) (H_tilde ν e)))
    -- Exact degree bounds for `Delta_T`, `adj_T`, `D_T`, `v_T`, `c_T`, `N_T`:
    have hDelta_deg : ∀ T, HasDegLe (Delta_T T) (m * D_M) :=
      fun T => hasDegLe_det (M_T T) (fun a b => hE_deg T (sel_T T a) b)
    have hDelta_ne : ∀ T, HasMinor T → ∃ ez, Delta_T T ez ≠ KField.zero := by
      intro T hT
      unfold Delta_T M_T sel_T
      rw [@dite_t (HasMinor T) (Classical.propDecidable _) _ _ _ hT]
      exact Classical.choose_spec hT.2
    have hadj_deg : ∀ T ν q, HasDegLe (adj_T T ν q) ((m - 1) * D_M) :=
      fun T ν q => hasDegLe_adj (M_T T) (fun a b => hE_deg T (sel_T T a) b) ν q
    have hDT_deg : ∀ T, HasDegLe (D_T T) ((m + 1) * D_M) := by
      intro T
      have h1 := hasDegLe_pMul hP_deg (hDelta_deg T)
      exact hasDegLe_mono h1 (by rw [Nat.succ_mul, Nat.add_comm]; exact Nat.le_refl _)
    have hDT_ne : ∀ T, HasMinor T → ∃ ez, D_T T ez ≠ KField.zero :=
      fun T hT => pMul_ne_zero hP_deg (hDelta_deg T) hP_ne (hDelta_ne T hT)
    have hvT_deg : ∀ T q, HasDegLe (v_T T q) (D_M + d) := by
      intro T q
      exact hasDegLe_pSub (hasDegLe_pMul hP_deg (hasDegLe_uPoly C u _ _))
                          (hasDegLe_polyEncode C F0_tilde hF0_deg _ _)
    have hcT_deg : ∀ T ν, HasDegLe (c_T T ν) (m * D_M + d) := by
      intro T ν
      apply hasDegLe_cSum; intro q
      have h1 := hasDegLe_pMul (hadj_deg T ν q) (hvT_deg T q)
      have hm1 : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le ν.val) ν.isLt
      have hdeg_eq : (m - 1) * D_M + (D_M + d) = m * D_M + d := by
        have : (m - 1) + 1 = m := by omega
        calc (m - 1) * D_M + (D_M + d) = ((m - 1) * D_M + D_M) + d := by omega
          _ = ((m - 1) + 1) * D_M + d := by rw [Nat.succ_mul]
          _ = m * D_M + d := by rw [this]
      exact hasDegLe_mono h1 (by omega)
    have hNT_deg : ∀ T e, HasDegLe (N_T T e) ((m + 1) * D_M + d) := by
      intro T e
      apply hasDegLe_pAdd
      · have h1 := hasDegLe_pMul (hDelta_deg T) (hF0_deg e)
        exact hasDegLe_mono h1 (by rw [Nat.succ_mul]; omega)
      · apply hasDegLe_cSum; intro ν
        have h1 := hasDegLe_pMul (hcT_deg T ν) (hH_deg ν e)
        exact hasDegLe_mono h1 (by rw [Nat.succ_mul]; omega)
    -- **KEY CRAMER SPECIALIZATION IDENTITY:**
    -- Whenever `P(r) * f_r = F0_tilde(r) + ∑ c_ν H_tilde(r)` and `f_r` agrees with `u(r)` on `T`,
    -- `N_T(r, e) = D_T(r) * f_r e` identically (ZERO division!)!
    have hNT_spec : ∀ (T : List (Fin C.M)), T.length = m →
        ∀ (r : K) (f_r : Fin C.k → K) (c : Fin m → K),
        (∀ e : Fin C.k, KField.mul (pEval P_total D_M r) (f_r e) =
          KField.add (pEval (F0_tilde e) (D_M + d) r)
            (finSum (fun ν => KField.mul (c ν) (pEval (H_tilde ν e) D_M r)))) →
        (∀ j ∈ T, blockAgrees C f_r (evalCurveWord u r) j) →
        ∀ e : Fin C.k,
          pEval (N_T T e) ((m + 1) * D_M + d) r =
            KField.mul (pEval (D_T T) ((m + 1) * D_M) r) (f_r e) := by
      intro T hTlen r f_r c hfc hTagr
      -- Step A: `v_T(q)(r) = ∑_μ M_T(q, μ)(r) * c μ` for every `q : Fin m`!
      have hv_eval : ∀ q : Fin m,
          pEval (v_T T q) (D_M + d) r =
            finSum (fun μ : Fin m => KField.mul (pEval (M_T T q μ) D_M r) (c μ)) := by
        intro q
        let blk := Tget T (rowBlk (sel_T T q))
        let crd := rowCoord (sel_T T q)
        have hblk_mem : blk ∈ T := hTget_mem T hTlen (rowBlk (sel_T T q))
        have hagr_q : frsEncode C f_r blk crd = evalCurveWord u r blk crd := hTagr blk hblk_mem crd
        unfold v_T
        rw [pEval_pSub, pEval_pMul hP_deg (hasDegLe_uPoly C u blk crd) r, pEval_uPoly, ← hagr_q, pEval_polyEncode]
        -- Expand `P(r) * frsEncode C f_r blk crd` using `hfc`!
        have hPf : KField.mul (pEval P_total D_M r) (frsEncode C f_r blk crd) =
            KField.add (frsEncode C (fun e => pEval (F0_tilde e) (D_M + d) r) blk crd)
              (finSum (fun μ : Fin m => KField.mul (pEval (M_T T q μ) D_M r) (c μ))) := by
          unfold frsEncode evalPolyLt
          rw [← finSum_mul_left]
          have h1 : finSum (fun e : Fin C.k => KField.mul (pEval P_total D_M r) (KField.mul (f_r e) (KField.kpow (frsPoint C blk crd) e.val))) =
              finSum (fun e : Fin C.k =>
                KField.add
                  (KField.mul (pEval (F0_tilde e) (D_M + d) r) (KField.kpow (frsPoint C blk crd) e.val))
                  (finSum (fun μ : Fin m =>
                    KField.mul (KField.mul (pEval (H_tilde μ e) D_M r) (KField.kpow (frsPoint C blk crd) e.val)) (c μ)))) := by
            apply finSum_congr; intro e
            rw [← KField.mul_assoc, hfc e, KField.right_distrib]
            congr 1
            rw [← finSum_mul_right]
            apply finSum_congr; intro μ
            calc KField.mul (KField.mul (c μ) (pEval (H_tilde μ e) D_M r)) (KField.kpow (frsPoint C blk crd) e.val)
                = KField.mul (c μ) (KField.mul (pEval (H_tilde μ e) D_M r) (KField.kpow (frsPoint C blk crd) e.val)) :=
                  KField.mul_assoc _ _ _
              _ = KField.mul (KField.mul (pEval (H_tilde μ e) D_M r) (KField.kpow (frsPoint C blk crd) e.val)) (c μ) :=
                  KField.mul_comm _ _
          rw [h1, finSum_add, finSum_comm]
          congr 1
          apply finSum_congr; intro μ
          rw [finSum_mul_right]
          congr 1
          unfold M_T E_poly
          rw [pEval_polyEncode]
          rfl
        rw [hPf, KField.add_comm, KField.add_sub_cancel]
      -- Step B: By Cramer's Identity `cramer_adj_mul`, `c_T(ν)(r) = Delta_T(r) * c ν`!
      have hc_eval : ∀ ν : Fin m,
          pEval (c_T T ν) (m * D_M + d) r =
            KField.mul (pEval (Delta_T T) (m * D_M) r) (c ν) := by
        intro ν
        have hm1 : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le ν.val) ν.isLt
        have hdeg_eq : (m - 1) * D_M + (D_M + d) = m * D_M + d := by
          have : (m - 1) + 1 = m := by omega
          calc (m - 1) * D_M + (D_M + d) = ((m - 1) * D_M + D_M) + d := by omega
            _ = ((m - 1) + 1) * D_M + d := by rw [Nat.succ_mul]
            _ = m * D_M + d := by rw [this]
        unfold c_T
        rw [pEval_cSum, cSum_eq_finSum]
        have h1 : finSum (fun q : Fin m => pEval (pMul (adj_T T ν q) (v_T T q)) (m * D_M + d) r) =
            finSum (fun q : Fin m =>
              finSum (fun μ : Fin m =>
                KField.mul (KField.mul (adj (fun a b => pEval (M_T T a b) D_M r) ν q) (pEval (M_T T q μ) D_M r)) (c μ))) := by
          apply finSum_congr; intro q
          rw [← hdeg_eq, pEval_pMul (hadj_deg T ν q) (hvT_deg T q) r,
              pEval_adj (M_T T) (fun a b => hE_deg T (sel_T T a) b) ν q r, hv_eval q, ← finSum_mul_left]
          apply finSum_congr; intro μ
          exact (KField.mul_assoc _ _ _).symm
        rw [h1, finSum_comm]
        have h2 : finSum (fun μ : Fin m =>
            finSum (fun q : Fin m =>
              KField.mul (KField.mul (adj (fun a b => pEval (M_T T a b) D_M r) ν q) (pEval (M_T T q μ) D_M r)) (c μ))) =
            finSum (fun μ : Fin m =>
              if μ = ν then KField.mul (det (fun a b => pEval (M_T T a b) D_M r)) (c ν) else KField.zero) := by
          apply finSum_congr; intro μ
          rw [finSum_mul_right, ← cSum_eq_finSum]
          have hcr := cramer_adj_mul (fun a b => pEval (M_T T a b) D_M r) ν μ
          change KField.mul (CRing.cSum (fun q : Fin m => CRing.mul (adj (fun a b => pEval (M_T T a b) D_M r) ν q) (pEval (M_T T q μ) D_M r))) (c μ) = _
          rw [hcr]
          by_cases hμν : μ = ν
          · subst hμν; rw [ite_t rfl, ite_t rfl]
          · rw [ite_f (Ne.symm hμν), ite_f hμν]; exact KField.zero_mul (c μ)
        rw [h2, finSum_single]
        unfold Delta_T
        rw [pEval_det (M_T T) (fun a b => hE_deg T (sel_T T a) b) r]
      -- Step C: Assemble `N_T(r, e) = Delta_T(r) * (P_total(r) * f_r e) = D_T(r) * f_r e`!
      intro e
      have hdeg1 : m * D_M + (D_M + d) = (m + 1) * D_M + d := by rw [Nat.succ_mul]; omega
      have hdegD : D_M + m * D_M = (m + 1) * D_M := by rw [Nat.succ_mul, Nat.add_comm]
      have hDT_ev : pEval (D_T T) ((m + 1) * D_M) r =
          KField.mul (pEval P_total D_M r) (pEval (Delta_T T) (m * D_M) r) := by
        unfold D_T
        rw [← hdegD]
        exact pEval_pMul hP_deg (hDelta_deg T) r
      rw [hDT_ev]
      unfold N_T
      rw [pEval_pAdd, pEval_cSum, cSum_eq_finSum, ← hdeg1, pEval_pMul (hDelta_deg T) (hF0_deg e) r]
      have hsum_eq : finSum (fun ν : Fin m => pEval (pMul (c_T T ν) (H_tilde ν e)) (m * D_M + (D_M + d)) r) =
          KField.mul (pEval (Delta_T T) (m * D_M) r)
            (finSum (fun ν : Fin m => KField.mul (c ν) (pEval (H_tilde ν e) D_M r))) := by
        rw [← finSum_mul_left]
        apply finSum_congr; intro ν
        have heq_deg : m * D_M + (D_M + d) = (m * D_M + d) + D_M := by omega
        rw [heq_deg, pEval_pMul (hcT_deg T ν) (hH_deg ν e) r, hc_eval ν, KField.mul_assoc]
      rw [hsum_eq, ← KField.left_distrib, ← hfc e, ← KField.mul_assoc, KField.mul_comm (pEval (Delta_T T) (m * D_M) r)]
    -- Formal K[Z] agreement block list `S_star T` for each tuple `T`:
    let degDisc := (m + 1) * D_M + d
    let S_star (T : List (Fin C.M)) : List (Fin C.M) :=
      (List.finRange C.M).filter (fun j =>
        (List.finRange C.s).all (fun i =>
          (List.finRange (degDisc + 1)).all (fun ez =>
            decide (polyEncode C (N_T T) j i ez.val = pMul (D_T T) (uPoly C u j i) ez.val))))
    have hSstar_nd : ∀ T, (S_star T).Nodup := fun T => nodup_filter_local _ (List.nodup_finRange C.M)
    have hmem_Sstar : ∀ T j,
        j ∈ S_star T ↔ ∀ (i : Fin C.s) (ez : Nat), polyEncode C (N_T T) j i ez = pMul (D_T T) (uPoly C u j i) ez := by
      intro T j
      unfold S_star
      rw [List.mem_filter]
      constructor
      · intro ⟨_, hall⟩ i ez
        by_cases hlt : ez < degDisc + 1
        · have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
          have hez := List.all_eq_true.mp hi ⟨ez, hlt⟩ (List.mem_finRange _)
          exact of_decide_eq_true hez
        · have h1 := hasDegLe_polyEncode C (N_T T) (hNT_deg T) j i ez (by omega)
          have h2 := hasDegLe_pMul (hDT_deg T) (hasDegLe_uPoly C u j i) ez (by omega)
          rw [h1, h2]
      · intro hall
        refine ⟨List.mem_finRange j, ?_⟩
        apply List.all_eq_true.mpr; intro i _
        apply List.all_eq_true.mpr; intro ez _
        exact decide_eq_true (hall i ez.val)
    -- **KEY LAGRANGE POLYNOMIALITY CONTRADICTION:**
    -- For every unexplained `r ∈ G_reg`, `T` (`HasMinor T`, `T ⊆ S_r`, `Delta_T(r) ≠ 0`) has `(S_star T).length < A_CA`!
    have hSstar_lt : ∀ (r : K), r ∈ G_reg →
        ∀ (f_r : Fin C.k → K) (c : Fin m → K) (T : List (Fin C.M)),
        HasMinor T →
        pEval (Delta_T T) (m * D_M) r ≠ KField.zero →
        (∀ e : Fin C.k, KField.mul (pEval P_total D_M r) (f_r e) =
          KField.add (pEval (F0_tilde e) (D_M + d) r)
            (finSum (fun ν => KField.mul (c ν) (pEval (H_tilde ν e) D_M r)))) →
        (∀ j ∈ T, blockAgrees C f_r (evalCurveWord u r) j) →
        (∀ F : Fin (d + 1) → Fin C.k → K,
          A_CA ≤ (globalAgreeBlocks C u F).length →
          ∃ idx : Fin C.k, f_r idx ≠ evalCurvePoly F r idx) →
        (S_star T).length < A_CA := by
      intro r hr f_r c T hT hDelta_r hfc hTagr hunexp
      apply Classical.byContradiction
      intro hge_not
      have hge : A_CA ≤ (S_star T).length := Nat.le_of_not_lt hge_not
      have hk_le : C.k ≤ (S_star T).length * C.s := Nat.le_trans hACA_rate (Nat.mul_le_mul_right C.s hge)
      obtain ⟨F, hF_glob, hN_eq⟩ := rational_agreeing_implies_poly_curve C u
        (D_T T) (hDT_deg T) (hDT_ne T hT) (N_T T) (S_star T) (hSstar_nd T) hk_le
        (fun j hj => (hmem_Sstar T j).mp hj)
      have hF_len : A_CA ≤ (globalAgreeBlocks C u F).length :=
        Nat.le_trans hge (nodup_sublist_length_le (S_star T) (globalAgreeBlocks C u F) (hSstar_nd T) hF_glob)
      obtain ⟨idx, hidx_ne⟩ := hunexp F hF_len
      -- Derive contradiction `f_r idx = evalCurvePoly F r idx` from `N_T(r, idx) = D_T(r) * f_r idx`!
      have h1 := hNT_spec T hT.1 r f_r c hfc hTagr idx
      have h2 : pEval (N_T T idx) degDisc r =
          KField.mul (pEval (D_T T) ((m + 1) * D_M) r) (evalCurvePoly F r idx) := by
        have hfun : N_T T idx = pMul (D_T T) (curvePoly C F idx) := funext (hN_eq idx)
        rw [hfun, pEval_pMul (hDT_deg T) (hasDegLe_curvePoly C F idx) r, pEval_curvePoly]
      have heq_mul : KField.mul (pEval (D_T T) ((m + 1) * D_M) r) (f_r idx) =
          KField.mul (pEval (D_T T) ((m + 1) * D_M) r) (evalCurvePoly F r idx) :=
        h1.symm.trans h2
      have hDT_r_ne : pEval (D_T T) ((m + 1) * D_M) r ≠ KField.zero := by
        have hdegD : D_M + m * D_M = (m + 1) * D_M := by rw [Nat.succ_mul, Nat.add_comm]
        unfold D_T
        rw [← hdegD, pEval_pMul hP_deg (hDelta_deg T) r]
        exact KField.mul_ne_zero (hGreg_mem r hr).2 hDelta_r
      have hfr_eq : f_r idx = evalCurvePoly F r idx := by
        have hinv := congrArg (KField.mul (KField.inv (pEval (D_T T) ((m + 1) * D_M) r))) heq_mul
        rw [← KField.mul_assoc, ← KField.mul_assoc, KField.inv_mul_cancel hDT_r_ne,
            KField.one_mul, KField.one_mul] at hinv
        exact hinv
      exact hidx_ne hfr_eq
    -- **TWO-RELATION DOUBLE COUNTING OVER `G_reg`!**
    let X_all : List (List (Fin C.M)) := cartPow (List.finRange C.M) m
    let Y_all : List (List (Fin C.M) × Fin C.M) := listProd X_all (List.finRange C.M)
    have hX_len : X_all.length = C.M ^ m := by
      unfold X_all; rw [cartPow_length, List.length_finRange]
    have hY_len : Y_all.length = C.M ^ (m + 1) := by
      unfold Y_all; rw [listProd_length, hX_len, List.length_finRange, Nat.pow_succ]
    let Rel1 (r : K) (T : List (Fin C.M)) : Bool :=
      cDecide (HasMinor T ∧ pEval (Delta_T T) (m * D_M) r = KField.zero)
    let Rel2 (r : K) (p : List (Fin C.M) × Fin C.M) : Bool :=
      cDecide (HasMinor p.1 ∧
        pEval (Delta_T p.1) (m * D_M) r ≠ KField.zero ∧
        p.2 ∉ S_star p.1 ∧
        ∀ i : Fin C.s, pEval (polyEncode C (N_T p.1) p.2 i) degDisc r =
          KField.mul (pEval (D_T p.1) ((m + 1) * D_M) r) (evalCurveWord u r p.2 i))
    -- Upper bound 1: For EVERY `T ∈ X_all`, `|G_reg.filter (Rel1 · T)| ≤ m * D_M`!
    have hupper1 : ∀ T ∈ X_all, (G_reg.filter (fun r => Rel1 r T)).length ≤ m * D_M := by
      intro T _
      let GT := G_reg.filter (fun r => Rel1 r T)
      by_cases hT : HasMinor T
      · apply pRoots_le_deg (hDelta_deg T) (hDelta_ne T hT) GT (nodup_filter_local _ hGreg_nd)
        intro r hr
        exact (of_cDecide_eq_true (List.mem_filter.mp hr).2).2
      · have hnil : GT = [] := by
          cases hgt : GT with
          | nil => rfl
          | cons r0 _ =>
            exfalso
            have hr0 : r0 ∈ GT := by rw [hgt]; exact List.mem_cons_self
            exact hT (of_cDecide_eq_true (List.mem_filter.mp hr0).2).1
        change GT.length ≤ m * D_M
        rw [hnil]; exact Nat.zero_le _
    -- Upper bound 2: For EVERY `(T, j) ∈ Y_all`, `|G_reg.filter (Rel2 · (T, j))| ≤ degDisc`!
    have hupper2 : ∀ p ∈ Y_all, (G_reg.filter (fun r => Rel2 r p)).length ≤ degDisc := by
      intro ⟨T, j⟩ _
      let Gp := G_reg.filter (fun r => Rel2 r (T, j))
      by_cases hcond : HasMinor T ∧ j ∉ S_star T
      · -- Since `j ∉ S_star T`, there exists `i0 : Fin C.s` and `ez0 : Nat` where the discrepancy polynomial is nonzero!
        have hex_diff : ∃ (i0 : Fin C.s) (ez0 : Nat),
            polyEncode C (N_T T) j i0 ez0 ≠ pMul (D_T T) (uPoly C u j i0) ez0 := by
          apply Classical.byContradiction
          intro hno
          apply hcond.2
          rw [hmem_Sstar]
          intro i ez
          exact Classical.byContradiction fun hne => hno ⟨i, ez, hne⟩
        obtain ⟨i0, ez0, hdiff⟩ := hex_diff
        let polyDiff : KPoly K := pSub (polyEncode C (N_T T) j i0) (pMul (D_T T) (uPoly C u j i0))
        have hp_deg : HasDegLe polyDiff degDisc :=
          hasDegLe_pSub (hasDegLe_polyEncode C (N_T T) (hNT_deg T) j i0)
                        (hasDegLe_pMul (hDT_deg T) (hasDegLe_uPoly C u j i0))
        have hp_ne : ∃ n, polyDiff n ≠ KField.zero :=
          ⟨ez0, fun hz => hdiff (KField.sub_eq_zero.mp hz)⟩
        apply pRoots_le_deg hp_deg hp_ne Gp (nodup_filter_local _ hGreg_nd)
        intro r hr
        have hrel := of_cDecide_eq_true (List.mem_filter.mp hr).2
        unfold polyDiff
        rw [pEval_pSub, pEval_pMul (hDT_deg T) (hasDegLe_uPoly C u j i0) r, pEval_uPoly]
        exact KField.sub_eq_zero.mpr (hrel.2.2.2 i0)
      · have hnil : Gp = [] := by
          cases hgp : Gp with
          | nil => rfl
          | cons r0 _ =>
            exfalso
            have hr0 : r0 ∈ Gp := by rw [hgp]; exact List.mem_cons_self
            have hrel := of_cDecide_eq_true (List.mem_filter.mp hr0).2
            exact hcond ⟨hrel.1, hrel.2.2.1⟩
        change Gp.length ≤ degDisc
        rw [hnil]; exact Nat.zero_le _
    -- Per-`r` lower bound (`r ∈ G_reg`): `gap^m * step ≤ |X_all.filter (Rel1 r)| * step + |Y_all.filter (Rel2 r)|`!
    have hlower : ∀ r ∈ G_reg,
        gap ^ m * step ≤
          (X_all.filter (fun T => Rel1 r T)).length * step +
          (Y_all.filter (fun p => Rel2 r p)).length := by
      intro r hr
      have hrG := (hGreg_mem r hr).1
      have hPr := (hGreg_mem r hr).2
      obtain ⟨f_r, S_r, hSr_nd, hSr_len, hSr_agr, hunexp, hrec⟩ := hG_rec r hrG
      obtain ⟨c, hfc⟩ := hrepr r f_r hrec
      obtain ⟨GoodT, hGT_nd, hGT_sub, hGT_len, hGT_full⟩ :=
        fullRank_tuples_lower_bound C (H_r r) (hH_indep r hPr) S_r hSr_nd
      -- Partition `GoodT` into singular (`Rel1 r T`) and nonsingular (`!Rel1 r T`)!
      let SingT := GoodT.filter (fun T => Rel1 r T)
      let RegT := GoodT.filter (fun T => !Rel1 r T)
      have hpart_GT : SingT.length + RegT.length = GoodT.length :=
        filter_partition_length GoodT (fun T => Rel1 r T)
      -- Bound 1: `SingT.length ≤ (X_all.filter (fun T => Rel1 r T)).length`!
      have hSing_le : SingT.length ≤ (X_all.filter (fun T => Rel1 r T)).length := by
        apply nodup_sublist_length_le SingT (X_all.filter (fun T => Rel1 r T)) (nodup_filter_local _ hGT_nd)
        intro T hT
        have hm := List.mem_filter.mp hT
        rw [List.mem_filter]
        exact ⟨cartPow_subset_local (fun x _ => List.mem_finRange x) m T (hGT_sub T hm.1), hm.2⟩
      -- Bound 2: `RegT.length * step ≤ (Y_all.filter (fun p => Rel2 r p)).length`!
      have hReg_le : RegT.length * step ≤ (Y_all.filter (fun p => Rel2 r p)).length := by
        -- For every `T ∈ RegT`, `T` has `HasMinor T`, `Delta_T(r) ≠ 0`, and `|S_r \ S_star T| ≥ step`!
        have hReg_info : ∀ T ∈ RegT,
            HasMinor T ∧ pEval (Delta_T T) (m * D_M) r ≠ KField.zero ∧
            step ≤ (S_r.filter (fun j => decide (j ∉ S_star T))).length := by
          intro T hT
          have hm := List.mem_filter.mp hT
          have hTlen : T.length = m := cartPow_elem_length_local S_r m T (hGT_sub T hm.1)
          have hTmin : HasMinor T := hfull_implies_hasMinor r T hTlen (hGT_full T hm.1)
          have hDelta_ne_r : pEval (Delta_T T) (m * D_M) r ≠ KField.zero := by
            intro hz
            have hbt : Rel1 r T = true := cDecide_eq_true ⟨hTmin, hz⟩
            have hnb := hm.2
            rw [hbt] at hnb
            exact Bool.noConfusion hnb
          have hTagr : ∀ j ∈ T, blockAgrees C f_r (evalCurveWord u r) j :=
            fun j hj => hSr_agr j (cartPow_mem_entries_local (hGT_sub T hm.1) j hj)
          have hlt := hSstar_lt r hr f_r c T hTmin hDelta_ne_r hfc hTagr hunexp
          -- Partition `S_r` into `inStar` and `outStar`!
          let inStar := S_r.filter (fun j => decide (j ∈ S_star T))
          let outStar := S_r.filter (fun j => decide (j ∉ S_star T))
          have hpart_S : inStar.length + outStar.length = S_r.length := by
            have hneg_eq : outStar = S_r.filter (fun j => !decide (j ∈ S_star T)) := by
              unfold outStar
              have hgo : ∀ L : List (Fin C.M),
                  L.filter (fun j => decide (j ∉ S_star T)) = L.filter (fun j => !decide (j ∈ S_star T)) := by
                intro L; induction L with
                | nil => rfl
                | cons a tl iht =>
                  simp only [List.filter_cons]
                  by_cases ha : a ∈ S_star T
                  · simp only [ha, not_true_eq_false, decide_false, decide_true, Bool.not_true,
                               Bool.false_eq_true, ite_false, iht]
                  · simp only [ha, not_false_eq_true, decide_true, decide_false, Bool.not_false,
                               ite_true, iht]
              exact hgo S_r
            rw [hneg_eq]
            exact filter_partition_length S_r (fun j => decide (j ∈ S_star T))
          have hin_le : inStar.length ≤ (S_star T).length :=
            nodup_sublist_length_le inStar (S_star T) (nodup_filter_local _ hSr_nd)
              (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2)
          have hout_ge : step ≤ outStar.length := by
            dsimp only [step]; omega
          exact ⟨hTmin, hDelta_ne_r, hout_ge⟩
        -- Build explicit nodup list of pairs `(T, j)` with `T ∈ RegT`, `j ∈ S_r \ S_star T`!
        let pairs : List (List (Fin C.M) × Fin C.M) :=
          RegT.flatMap (fun T =>
            (S_r.filter (fun j => decide (j ∉ S_star T))).map (fun j => (T, j)))
        have hpairs_nd : pairs.Nodup := by
          have hgo : ∀ L : List (List (Fin C.M)), L.Nodup →
              (L.flatMap (fun T =>
                (S_r.filter (fun j => decide (j ∉ S_star T))).map (fun j => (T, j)))).Nodup := by
            intro L hL; induction L with
            | nil => simp
            | cons T0 tl iht =>
              have hc := List.nodup_cons.mp hL
              simp only [List.flatMap_cons, List.nodup_append]
              refine ⟨?_, iht hc.2, ?_⟩
              · have hmap : ∀ Js : List (Fin C.M), Js.Nodup → (Js.map (fun j => (T0, j))).Nodup := by
                  intro Js hJs; induction Js with
                  | nil => simp
                  | cons j0 js ihj =>
                    have hj := List.nodup_cons.mp hJs
                    rw [List.map_cons, List.nodup_cons]
                    refine ⟨?_, ihj hj.2⟩
                    intro hm; rw [List.mem_map] at hm
                    obtain ⟨j1, hj1, heq⟩ := hm
                    have : j1 = j0 := (Prod.mk.inj heq).2
                    subst this; exact hj.1 hj1
                exact hmap _ (nodup_filter_local _ hSr_nd)
              · intro u1 hu1 v1 hv1 heq
                subst heq
                rw [List.mem_map] at hu1; obtain ⟨_, _, rfl⟩ := hu1
                rw [List.mem_flatMap] at hv1; obtain ⟨T1, hT1, hv2⟩ := hv1
                rw [List.mem_map] at hv2; obtain ⟨_, _, heq2⟩ := hv2
                have : T1 = T0 := (Prod.mk.inj heq2).1
                subst this; exact hc.1 hT1
          exact hgo RegT (nodup_filter_local _ hGT_nd)
        have hpairs_sub : ∀ p ∈ pairs, p ∈ Y_all.filter (fun p => Rel2 r p) := by
          intro p hp
          simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
          obtain ⟨T, hT, j, ⟨hjS, hjNotStar⟩, rfl⟩ := hp
          have hinfo := hReg_info T hT
          have hT_in_GT : T ∈ GoodT := (List.mem_filter.mp hT).1
          rw [List.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [mem_listProd]
            exact ⟨cartPow_subset_local (fun x _ => List.mem_finRange x) m T (hGT_sub T hT_in_GT), List.mem_finRange j⟩
          · apply cDecide_eq_true
            refine ⟨hinfo.1, hinfo.2.1, of_decide_eq_true hjNotStar, ?_⟩
            intro i
            have hTagr : ∀ blk ∈ T, blockAgrees C f_r (evalCurveWord u r) blk :=
              fun blk hblk => hSr_agr blk (cartPow_mem_entries_local (hGT_sub T hT_in_GT) blk hblk)
            rw [pEval_polyEncode]
            have hcongr : frsEncode C (fun e => pEval (N_T T e) degDisc r) j i =
                KField.mul (pEval (D_T T) ((m + 1) * D_M) r) (frsEncode C f_r j i) := by
              unfold frsEncode evalPolyLt
              rw [← finSum_mul_left]
              apply finSum_congr; intro e
              dsimp only [degDisc]
              rw [hNT_spec T hinfo.1.1 r f_r c hfc hTagr e, KField.mul_assoc]
            rw [hcongr, hSr_agr j hjS i]
        have hpairs_len : RegT.length * step ≤ pairs.length := by
          have hfl : ∀ L : List (List (Fin C.M)),
              (∀ T ∈ L, step ≤ (S_r.filter (fun j => decide (j ∉ S_star T))).length) →
              L.length * step ≤
                (L.flatMap (fun T =>
                  (S_r.filter (fun j => decide (j ∉ S_star T))).map (fun j => (T, j)))).length := by
            intro L hL; induction L with
            | nil => simp
            | cons T0 tl iht =>
              simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
              have h1 := hL T0 List.mem_cons_self
              have h2 := iht (fun T hT => hL T (List.mem_cons_of_mem T0 hT))
              omega
          exact hfl RegT (fun T hT => (hReg_info T hT).2.2)
        exact Nat.le_trans hpairs_len (nodup_sublist_length_le pairs _ hpairs_nd hpairs_sub)
      have hgap_pow : gap ^ m ≤ GoodT.length :=
        Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le_sub_right hSr_len _) m) hGT_len
      calc gap ^ m * step
          ≤ GoodT.length * step := Nat.mul_le_mul_right step hgap_pow
        _ = (SingT.length + RegT.length) * step := by rw [hpart_GT]
        _ = SingT.length * step + RegT.length * step := Nat.add_mul _ _ _
        _ ≤ (X_all.filter (fun T => Rel1 r T)).length * step + (Y_all.filter (fun p => Rel2 r p)).length :=
            Nat.add_le_add (Nat.mul_le_mul_right step hSing_le) hReg_le
    -- Sum `hlower` over all `r ∈ G_reg` and swap sums via `listSum_comm`!
    have hsum_rel1 : listSum G_reg (fun r => (X_all.filter (fun T => Rel1 r T)).length) ≤ C.M ^ m * (m * D_M) := by
      have h1 : listSum G_reg (fun r => (X_all.filter (fun T => Rel1 r T)).length) =
          listSum X_all (fun T => (G_reg.filter (fun r => Rel1 r T)).length) := by
        have hl : listSum G_reg (fun r => (X_all.filter (fun T => Rel1 r T)).length) =
            listSum G_reg (fun r => listSum X_all (fun T => if Rel1 r T then 1 else 0)) := by
          apply Nat.le_antisymm
          · exact listSum_mono G_reg _ _ (fun r _ => by rw [filter_length_eq_listSum]; exact Nat.le_refl _)
          · exact listSum_mono G_reg _ _ (fun r _ => by rw [filter_length_eq_listSum]; exact Nat.le_refl _)
        have hr : listSum X_all (fun T => (G_reg.filter (fun r => Rel1 r T)).length) =
            listSum X_all (fun T => listSum G_reg (fun r => if Rel1 r T then 1 else 0)) := by
          apply Nat.le_antisymm
          · exact listSum_mono X_all _ _ (fun T _ => by rw [filter_length_eq_listSum]; exact Nat.le_refl _)
          · exact listSum_mono X_all _ _ (fun T _ => by rw [filter_length_eq_listSum]; exact Nat.le_refl _)
        rw [hl, hr, listSum_comm]
      rw [h1, ← hX_len]
      exact listSum_le_const X_all _ (m * D_M) hupper1
    have hsum_rel2 : listSum G_reg (fun r => (Y_all.filter (fun p => Rel2 r p)).length) ≤ C.M ^ (m + 1) * degDisc := by
      have h1 : listSum G_reg (fun r => (Y_all.filter (fun p => Rel2 r p)).length) =
          listSum Y_all (fun p => (G_reg.filter (fun r => Rel2 r p)).length) := by
        have hl : listSum G_reg (fun r => (Y_all.filter (fun p => Rel2 r p)).length) =
            listSum G_reg (fun r => listSum Y_all (fun p => if Rel2 r p then 1 else 0)) := by
          apply Nat.le_antisymm
          · exact listSum_mono G_reg _ _ (fun r _ => by rw [filter_length_eq_listSum]; exact Nat.le_refl _)
          · exact listSum_mono G_reg _ _ (fun r _ => by rw [filter_length_eq_listSum]; exact Nat.le_refl _)
        have hr : listSum Y_all (fun p => (G_reg.filter (fun r => Rel2 r p)).length) =
            listSum Y_all (fun p => listSum G_reg (fun r => if Rel2 r p then 1 else 0)) := by
          apply Nat.le_antisymm
          · exact listSum_mono Y_all _ _ (fun p _ => by rw [filter_length_eq_listSum]; exact Nat.le_refl _)
          · exact listSum_mono Y_all _ _ (fun p _ => by rw [filter_length_eq_listSum]; exact Nat.le_refl _)
        rw [hl, hr, listSum_comm]
      rw [h1, ← hY_len]
      exact listSum_le_const Y_all _ degDisc hupper2
    have hGreg_bound_m : G_reg.length * (gap ^ m * step) ≤
        C.M ^ m * (m * D_M) * step + C.M ^ (m + 1) * degDisc := by
      calc G_reg.length * (gap ^ m * step)
          ≤ listSum G_reg (fun r => (X_all.filter (fun T => Rel1 r T)).length * step +
                                    (Y_all.filter (fun p => Rel2 r p)).length) :=
            listSum_const_le G_reg _ (gap ^ m * step) hlower
        _ = listSum G_reg (fun r => (X_all.filter (fun T => Rel1 r T)).length * step) +
            listSum G_reg (fun r => (Y_all.filter (fun p => Rel2 r p)).length) := listSum_add _ _ _
        _ = listSum G_reg (fun r => (X_all.filter (fun T => Rel1 r T)).length) * step +
            listSum G_reg (fun r => (Y_all.filter (fun p => Rel2 r p)).length) := by
            rw [listSum_mul_right]
        _ ≤ C.M ^ m * (m * D_M) * step + C.M ^ (m + 1) * degDisc :=
            Nat.add_le_add (Nat.mul_le_mul_right step hsum_rel1) hsum_rel2
    -- Lift `m → t - 1` by multiplying by `gap ^ (t - 1 - m) ≤ C.M ^ (t - 1 - m)`!
    have hgap_le_M : gap ^ (t - 1 - m) ≤ C.M ^ (t - 1 - m) :=
      Nat.pow_le_pow_left (Nat.le_trans (Nat.sub_le _ _) hA_le) _
    have hexp_t1 : m + (t - 1 - m) = t - 1 := by omega
    have hexp_t : (m + 1) + (t - 1 - m) = t := by omega
    have hdeg1_le : m * D_M ≤ (t - 1) * (C.k * D_Z + d) :=
      Nat.mul_le_mul hm_le (Nat.le_trans hDM_le (Nat.le_add_right _ _))
    have hdeg2_le : degDisc ≤ t * (C.k * D_Z + d) := by
      dsimp only [degDisc]
      have h1 : (m + 1) * D_M ≤ t * (C.k * D_Z) := Nat.mul_le_mul (by omega) hDM_le
      have h2 : d ≤ t * d := by
        calc d = 1 * d := (Nat.one_mul d).symm
          _ ≤ t * d := Nat.mul_le_mul_right d ht_pos
      rw [Nat.mul_add]
      omega
    have hGreg_lifted : G_reg.length * (gap ^ (t - 1) * step) ≤
        (t * C.M ^ t + (t - 1) * C.M ^ (t - 1) * step) * (C.k * D_Z + d) := by
      have hmul := Nat.mul_le_mul_right (gap ^ (t - 1 - m)) hGreg_bound_m
      have hlhs : G_reg.length * (gap ^ m * step) * gap ^ (t - 1 - m) =
          G_reg.length * (gap ^ (t - 1) * step) := by
        calc G_reg.length * (gap ^ m * step) * gap ^ (t - 1 - m)
            = G_reg.length * (gap ^ m * gap ^ (t - 1 - m) * step) := by
              rw [Nat.mul_assoc, Nat.mul_assoc (gap ^ m), Nat.mul_comm step (gap ^ (t - 1 - m)), ← Nat.mul_assoc (gap ^ m)]
          _ = G_reg.length * (gap ^ (t - 1) * step) := by rw [← Nat.pow_add, hexp_t1]
      have hrhs1 : C.M ^ m * (m * D_M) * step * gap ^ (t - 1 - m) ≤
          (t - 1) * C.M ^ (t - 1) * step * (C.k * D_Z + d) := by
        calc C.M ^ m * (m * D_M) * step * gap ^ (t - 1 - m)
            ≤ C.M ^ m * (m * D_M) * step * C.M ^ (t - 1 - m) := Nat.mul_le_mul_left _ hgap_le_M
          _ = C.M ^ m * C.M ^ (t - 1 - m) * step * (m * D_M) := by
              rw [Nat.mul_assoc (C.M ^ m), Nat.mul_comm (m * D_M), ← Nat.mul_assoc (C.M ^ m)]
              rw [Nat.mul_assoc (C.M ^ m * step), Nat.mul_comm (m * D_M), ← Nat.mul_assoc (C.M ^ m * step)]
              rw [Nat.mul_assoc (C.M ^ m) step (C.M ^ (t - 1 - m)), Nat.mul_comm step (C.M ^ (t - 1 - m)),
                  ← Nat.mul_assoc (C.M ^ m)]
          _ = C.M ^ (t - 1) * step * (m * D_M) := by rw [← Nat.pow_add, hexp_t1]
          _ ≤ C.M ^ (t - 1) * step * ((t - 1) * (C.k * D_Z + d)) := Nat.mul_le_mul_left _ hdeg1_le
          _ = (t - 1) * C.M ^ (t - 1) * step * (C.k * D_Z + d) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (C.M ^ (t - 1) * step) (t - 1), ← Nat.mul_assoc]
      have hrhs2 : C.M ^ (m + 1) * degDisc * gap ^ (t - 1 - m) ≤
          t * C.M ^ t * (C.k * D_Z + d) := by
        calc C.M ^ (m + 1) * degDisc * gap ^ (t - 1 - m)
            ≤ C.M ^ (m + 1) * degDisc * C.M ^ (t - 1 - m) := Nat.mul_le_mul_left _ hgap_le_M
          _ = C.M ^ (m + 1) * C.M ^ (t - 1 - m) * degDisc := by
              rw [Nat.mul_assoc, Nat.mul_comm degDisc, ← Nat.mul_assoc]
          _ = C.M ^ t * degDisc := by rw [← Nat.pow_add, hexp_t]
          _ ≤ C.M ^ t * (t * (C.k * D_Z + d)) := Nat.mul_le_mul_left _ hdeg2_le
          _ = t * C.M ^ t * (C.k * D_Z + d) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (C.M ^ t) t]
      rw [hlhs, Nat.add_mul] at hmul
      calc G_reg.length * (gap ^ (t - 1) * step)
          ≤ (t - 1) * C.M ^ (t - 1) * step * (C.k * D_Z + d) + t * C.M ^ t * (C.k * D_Z + d) :=
            Nat.le_trans hmul (Nat.add_le_add hrhs1 hrhs2)
        _ = (t * C.M ^ t + (t - 1) * C.M ^ (t - 1) * step) * (C.k * D_Z + d) := by
            rw [Nat.add_comm, ← Nat.add_mul]
    -- Finally add degenerate poles `G_deg` (`G_deg.length ≤ D_M ≤ C.k * D_Z + d`)!
    have hGdeg_lifted : G_deg.length * (gap ^ (t - 1) * step) ≤
        (gap ^ (t - 1) * step) * (C.k * D_Z + d) := by
      calc G_deg.length * (gap ^ (t - 1) * step)
          ≤ (C.k * D_Z + d) * (gap ^ (t - 1) * step) :=
            Nat.mul_le_mul_right _ (Nat.le_trans hGdeg_le (Nat.le_trans hDM_le (Nat.le_add_right _ _)))
        _ = (gap ^ (t - 1) * step) * (C.k * D_Z + d) := Nat.mul_comm _ _
    calc G.length * (gap ^ (t - 1) * step)
        = (G_deg.length + G_reg.length) * (gap ^ (t - 1) * step) := by rw [hG_part]
      _ = G_deg.length * (gap ^ (t - 1) * step) + G_reg.length * (gap ^ (t - 1) * step) := Nat.add_mul _ _ _
      _ ≤ (gap ^ (t - 1) * step) * (C.k * D_Z + d) +
          (t * C.M ^ t + (t - 1) * C.M ^ (t - 1) * step) * (C.k * D_Z + d) :=
          Nat.add_le_add hGdeg_lifted hGreg_lifted
      _ = (gap ^ (t - 1) * step + t * C.M ^ t + (t - 1) * C.M ^ (t - 1) * step) * (C.k * D_Z + d) := by
          rw [← Nat.add_mul, Nat.add_assoc]

/-- **COROLLARY (CORRELATED AGREEMENT FOR THEOREM B OVER ANY FIELD `K`):**
    If a nodup list `G` of good parameters `r ∈ K` exceeds the exact Theorem B linear-in-`N`
    threshold, then there EXISTS a global degree-`≤ d` polynomial curve `F` with simultaneous
    correlated agreement on at least `A_CA` blocks! -/
theorem frs_linear_operator_ca_theorem_b (C : FRSCode K) {t d D_Z D A_CA A : Nat}
    (ht_pos : 1 ≤ t) (ht_le : t ≤ C.s)
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (hsurplus_pos : C.M * (C.s - t + 1) < (t + 1) * D + C.k + t)
    (hDZ_exist : d * (C.M * (C.s - t + 1) - (D + C.k)) <
      ((t + 1) * D + C.k + t - C.M * (C.s - t + 1)) * (D_Z + 1))
    (hnondeg : D + C.k ≤ C.M * (C.s - t + 1))
    (hA_thresh : D + C.k ≤ A * (C.s - t + 1))
    (hACA_rate : C.k ≤ A_CA * C.s)
    (hACA_le : A_CA ≤ A) (hA_le : A ≤ C.M)
    (G : List K) (hG_nd : G.Nodup)
    (hG_good : ∀ r ∈ G,
      ∃ (f_r : Fin C.k → K) (S_r : List (Fin C.M)),
        S_r.Nodup ∧ A ≤ S_r.length ∧ ∀ j ∈ S_r, blockAgrees C f_r (evalCurveWord u r) j)
    (hG_large :
      ((A - (C.k - 1) / C.s) ^ (t - 1) * (A - A_CA + 1) +
        t * C.M ^ t +
        (t - 1) * C.M ^ (t - 1) * (A - A_CA + 1)) * (C.k * D_Z + d) <
      G.length * ((A - (C.k - 1) / C.s) ^ (t - 1) * (A - A_CA + 1))) :
    ∃ F : Fin (d + 1) → Fin C.k → K, A_CA ≤ (globalAgreeBlocks C u F).length := by
  apply Classical.byContradiction
  intro hno
  have hbound := frs_linear_operator_mca_theorem_b C ht_pos ht_le u hsurplus_pos hDZ_exist
    hnondeg hA_thresh hACA_rate hACA_le hA_le G hG_nd (fun r hr => by
      obtain ⟨f_r, S_r, h1, h2, h3⟩ := hG_good r hr
      exact ⟨f_r, S_r, h1, h2, h3, fun F hF => absurd ⟨F, hF⟩ hno⟩)
  omega

/-- **END-TO-END BRIDGE (THEOREM B):**
    Connects ANY certified `CertTheoremB` bundle (with `C.k ≤ A_CA * C.s`) directly to the
    abstract `frs_linear_operator_mca_theorem_b` and `theorem_b_soundness_cert`, proving
    `G.length * 2 ^ lam ≤ q` (strict `lam`-bit algebraic soundness) over ANY `KField K`! -/
theorem certTheoremB_implies_mca_soundness
    {q N s k t d DZ D A_CA A_ver lam q_cnt : Nat}
    (hcert : CertTheoremB q N s k t d DZ D A_CA A_ver lam q_cnt)
    (hACA_rate : k ≤ A_CA * s)
    (C : FRSCode K) (hM : C.M = N / s) (hs : C.s = s) (hk : C.k = k)
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (G : List K) (hG_nd : G.Nodup)
    (hG_unexp : ∀ r ∈ G,
      ∃ (f_r : Fin C.k → K) (S_r : List (Fin C.M)),
        S_r.Nodup ∧ A_ver ≤ S_r.length ∧
        (∀ j ∈ S_r, blockAgrees C f_r (evalCurveWord u r) j) ∧
        (∀ F : Fin (d + 1) → Fin C.k → K,
          A_CA ≤ (globalAgreeBlocks C u F).length →
          ∃ idx : Fin C.k, f_r idx ≠ evalCurvePoly F r idx)) :
    G.length * 2 ^ lam ≤ q := by
  have hht_le : t ≤ C.s := by rw [hs]; exact hcert.ht_le
  have hsurp : C.M * (C.s - t + 1) < (t + 1) * D + C.k + t := by
    rw [hM, hs, hk]; exact hcert.hsurplus_pos
  have hdz : d * (C.M * (C.s - t + 1) - (D + C.k)) <
      ((t + 1) * D + C.k + t - C.M * (C.s - t + 1)) * (DZ + 1) := by
    rw [hM, hs, hk]; exact hcert.hDZ_exist
  have hnon : D + C.k ≤ C.M * (C.s - t + 1) := by
    rw [hM, hs, hk]; exact hcert.hnondeg
  have hAth : D + C.k ≤ A_ver * (C.s - t + 1) := by
    rw [hs, hk]; exact hcert.hA_thresh
  have hrate : C.k ≤ A_CA * C.s := by
    rw [hs, hk]; exact hACA_rate
  have hAle : A_ver ≤ C.M := by
    rw [hM]; exact hcert.hA_le
  have hmca := frs_linear_operator_mca_theorem_b C
    hcert.ht_pos hht_le u hsurp hdz hnon hAth hrate hcert.hACA_le hAle G hG_nd hG_unexp
  rw [hM, hs, hk] at hmca
  exact theorem_b_soundness_cert hcert.hden_pos hmca hcert.hmca_cert

/-- **ZERO-SLACK END-TO-END BRIDGE (THEOREM B):**
    When `A_CA = A_ver` (zero proximity slack), `k ≤ A_CA * s` is derived AUTOMATICALLY from
    `hcert.hA_thresh : D + k ≤ A_ver * (s - t + 1)` without any extra hypothesis! -/
theorem certTheoremB_zeroSlack_implies_mca_soundness
    {q N s k t d DZ D A lam q_cnt : Nat}
    (hcert : CertTheoremB q N s k t d DZ D A A lam q_cnt)
    (C : FRSCode K) (hM : C.M = N / s) (hs : C.s = s) (hk : C.k = k)
    (u : Fin (d + 1) → Fin C.M → Fin C.s → K)
    (G : List K) (hG_nd : G.Nodup)
    (hG_unexp : ∀ r ∈ G,
      ∃ (f_r : Fin C.k → K) (S_r : List (Fin C.M)),
        S_r.Nodup ∧ A ≤ S_r.length ∧
        (∀ j ∈ S_r, blockAgrees C f_r (evalCurveWord u r) j) ∧
        (∀ F : Fin (d + 1) → Fin C.k → K,
          A ≤ (globalAgreeBlocks C u F).length →
          ∃ idx : Fin C.k, f_r idx ≠ evalCurvePoly F r idx)) :
    G.length * 2 ^ lam ≤ q := by
  have hrate : k ≤ A * s := by
    have h1 : k ≤ D + k := Nat.le_add_left k D
    have h2 : D + k ≤ A * (s - t + 1) := hcert.hA_thresh
    have h3 : s - t + 1 ≤ s := by have := hcert.ht_pos; have := hcert.ht_le; omega
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.mul_le_mul_left A h3))
  exact certTheoremB_implies_mca_soundness hcert hrate C hM hs hk u G hG_nd hG_unexp

end TheoremBProof

-- =============================================================================
-- 7. Zero-Axiom (`[]`) Concrete zkVM Theorem B Certificates (Paper 1 Tables 3-5)
-- =============================================================================

section ConcreteTheoremBCertificates

-- (1) BF64.Ext3 (192b, CHAR 2!), N = 2^20, rho = 1/2, s = 16, t = 3, D_Z = 96, 128-bit ZERO-PoW!
--     delta = 0.320602 (71.38b score, +6.74b above 64.64b char-2 wall), queries = 230,
--     exact 239.69 KiB Table 3 Merkle Pareto optimum (-9.87 KiB, -1,198 verifier hashes).
theorem cert_thmB_bf64_ext3_s16_t3 :
    CertTheoremB qBF64Ext3 (2 ^ 20) 16 (2 ^ 19) 3 1 96 99062 44525 44525 128 230 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- (2) BF64.Ext3 (192b, CHAR 2!), N = 2^21 (Binary Profile!), rho = 1/2, s = 16, t = 3, D_Z = 96, 128-bit!
--     delta = 0.320602 (71.38b score), queries = 230 (zero slack!).
theorem cert_thmB_bf64_ext3_s16_t3_N21 :
    CertTheoremB qBF64Ext3 (2 ^ 21) 16 (2 ^ 20) 3 1 96 198124 89050 89050 128 230 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- (3) BF64.Ext3 (192b, CHAR 2!), N = 2^21, rho = 1/2, s = 32, t = 4, D_Z = 96, 128-bit ZERO-PoW!
--     delta = 0.357880 (81.80b score, +17.16b above 64.64b char-2 wall), queries = 201!
theorem cert_thmB_bf64_ext3_s32_t4 :
    CertTheoremB qBF64Ext3 (2 ^ 21) 32 (2 ^ 20) 4 1 96 171796 42082 42082 128 201 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- (4) BF64.Ext3 (192b, CHAR 2!), literal max x^i-disjoint AFRS_{46, x} (M = 2^18, N = 46 * 2^18),
--     rho = 1/2, s = 46, t = 5, D_Z = 96, 128-bit ZERO-PoW!
--     delta = 0.376335 (87.19b score, +22.55b above 64.64b char-2 wall), queries = 188!
theorem cert_thmB_bf64_ext3_s46_t5 :
    CertTheoremB qBF64Ext3 (46 * 2 ^ 18) 46 (23 * 2 ^ 18) 5 1 96 837242 163490 163490 128 188 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- (5) BF64.Ext3 (192b, CHAR 2!), N = 2^21, rho = 1/2, s = 64, t = 7, D_Z = 64, 128-bit ZERO-PoW!
--     delta = 0.391479 (91.73b score, beating 91.09b and +27.09b above 64.64b char-2 wall), queries = 179!
theorem cert_thmB_bf64_ext3_s64_t7_91b :
    CertTheoremB qBF64Ext3 (2 ^ 21) 64 (2 ^ 20) 7 1 64 107926 19940 19940 128 179 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- (6) BF64.Ext3 (192b, CHAR 2!), N = 2^21, rho = 1/2, s = 128, t = 8, D_Z = 32, 128-bit ZERO-PoW!
--     delta = 0.416809 (99.58b score, beating 99.25b and +34.94b above 64.64b char-2 wall), queries = 165!
theorem cert_thmB_bf64_ext3_s128_t8_99b :
    CertTheoremB qBF64Ext3 (2 ^ 21) 128 (2 ^ 20) 8 1 32 106551 9547 9555 128 165 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cert_thmB_bf64_ext3_s128_t8_rate_ok : 2 ^ 20 ≤ 9547 * 128 := by decide

-- (7) KoalaBear.Ext5 (154.94b), N = 2^20, rho = 1/2, s = 32, t = 4, D_Z = 96, 100-bit ZERO-PoW!
--     delta = 0.357880 (81.80b score), queries = 157, exact 176.19 KiB Table 5 optimum (-19.34 KiB)!
theorem cert_thmB_koala_ext5_s32_t4_100b :
    CertTheoremB qKoalaExt5 (2 ^ 20) 32 (2 ^ 19) 4 1 96 85898 21041 21041 100 157 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- (8) KoalaBear.Ext5 (154.94b), N = 2^20, rho = 1/2, s = 32, t = 5, D_Z = 96, 100-bit ZERO-PoW!
--     delta = 0.356506 (81.41b score), queries = 158!
--     (Note: at 128-bit zero-PoW, KoalaBear.Ext5 requires Theorem A D_Z = 0, already certified in
--      `ConcreteBounds.cert_koalaExt5_N20_s32_t5_128b` and `cert_koalaExt5_N24_s32_t5_128b`,
--      because Theorem B's linear factor `k * D_Z + d >= 2^19` adds >= 19 bits, needing >= 174.53b.)
theorem cert_thmB_koala_ext5_s32_t5_100b :
    CertTheoremB qKoalaExt5 (2 ^ 20) 32 (2 ^ 19) 5 1 96 66098 21086 21086 100 158 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- (9) KoalaBear.Ext6 (185.93b), N = 2^20, rho = 1/2, s = 32, t = 4, D_Z = 96, 128-bit ZERO-PoW!
--     delta = 0.357880 (81.80b score), queries = 201 (vs 256 Johnson),
--     EXACT 224.44 KiB Table 3 Pareto optimum (-24.12 KiB, -1,599 verifier hashes)!
theorem cert_thmB_koala_ext6_s32_t4 :
    CertTheoremB qKoalaExt6 (2 ^ 20) 32 (2 ^ 19) 4 1 96 85898 21041 21041 128 201 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- (10) KoalaBear.Ext6 (185.93b), N = 2^24, rho = 1/2, s = 32, t = 4, D_Z = 96, 128-bit ZERO-PoW!
--      delta = 0.357878 (81.80b score), queries = 201, exact 325.84 KiB (-31.07 KiB, ZERO N=2^24 cliff)!
theorem cert_thmB_koala_ext6_N24_s32_t4 :
    CertTheoremB qKoalaExt6 (2 ^ 24) 32 (2 ^ 23) 4 1 96 1374368 336655 336657 128 201 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cert_thmB_koala_ext6_N24_s32_t4_rate_ok : 2 ^ 23 ≤ 336655 * 32 := by decide

-- Also certify `k <= A_CA * s` for the 5 pre-existing Theorem B certificates in `ConcreteBounds.lean`,
-- upgrading ALL 15 Theorem B certificates across `ConcreteBounds` + `TheoremBMCA` to end-to-end MCA soundness!
theorem cert_existing_thmB_all_rate_ok :
    2 ^ 19 ≤ 21154 * 32 ∧
    2 ^ 19 ≤ 10028 * 64 ∧
    2 ^ 23 ≤ 340355 * 32 ∧
    2 ^ 20 ≤ 20009 * 64 ∧
    2 ^ 20 ≤ 9569 * 128 := by decide

end ConcreteTheoremBCertificates

end FRSKernel.TheoremBMCA
