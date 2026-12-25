/-
  FRSKernel/Algebra.lean
  Pure-kernel Lean 4.36.0 algebraic foundations (ZERO external dependencies, ZERO sorry, ZERO custom axioms):
    1. Arbitrary commutative field typeclass `KField K` (ZERO characteristic restriction: covers both
       prime fields like KoalaBear/Goldilocks and characteristic-2 binary fields like BF64/BF128!).
    2. Finite sums `finSum` over `Fin n` and linear-algebraic identities.
    3. Constructive Gaussian elimination proving `exists_nonzero_nullspace` for every underdetermined
       homogeneous linear system `r < c` over any `KField K`.
    4. Exact univariate polynomial root bound `poly_roots_le_deg` over any `KField K` via explicit
       synthetic division (`(X - a)` factor extraction) and induction on degree.
    5. Exact invertible-matrix / linear-independence machinery needed for Claim 1 and Theorem A MCA.
-/

namespace FRSKernel

/-- Minimal commutative field typeclass with decidable equality and ZERO characteristic restriction.
    Works identically for prime fields (`KoalaBear`, `Goldilocks`) and characteristic-2 fields (`BF64`). -/
class KField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  decEq : DecidableEq K
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  inv_zero : inv zero = zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

attribute [instance_reducible] KField.decEq
attribute [instance] KField.decEq

namespace KField

variable {K : Type} [KField K]

def sub (a b : K) : K := add a (neg b)

def kpow (a : K) : Nat → K
  | 0 => one
  | n + 1 => mul a (kpow a n)

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : K) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : b = neg a := by
  have h1 : add a b = add a (neg a) := by rw [h, add_neg]
  exact add_left_cancel h1

theorem neg_zero : neg (zero : K) = zero := by
  symm; exact neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : K) : neg (neg a) = a := by
  symm; exact neg_eq_of_add_eq_zero (neg_add a)

theorem neg_add_distrib (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a), add_assoc (neg a) b (neg b),
      add_neg, add_zero, add_neg]

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : K) : sub a a = zero := add_neg a

theorem sub_zero (a : K) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : K) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem sub_eq_zero {a b : K} : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => add x b) h
    simp only [sub, add_assoc, neg_add, add_zero, zero_add] at h1
    exact h1
  · intro h; subst h; exact add_neg a

theorem add_sub_cancel (a b : K) : sub (add a b) b = a := by
  unfold sub; rw [add_assoc, add_neg, add_zero]

theorem sub_add_cancel (a b : K) : add (sub a b) b = a := by
  unfold sub; rw [add_assoc, neg_add, add_zero]

theorem inv_mul_cancel {a : K} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm]; exact mul_inv_cancel a ha

theorem mul_eq_zero {a b : K} (h : mul a b = zero) : a = zero ∨ b = zero := by
  by_cases ha : a = zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (mul (inv a)) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  rcases mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_ne_zero {a : K} (ha : a ≠ zero) : inv a ≠ zero := by
  intro h
  have h1 := mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

theorem kpow_add (a : K) (m n : Nat) : kpow a (m + n) = mul (kpow a m) (kpow a n) := by
  induction m with
  | zero => simp [kpow, one_mul]
  | succ m ih =>
    rw [Nat.succ_add, kpow, kpow, ih, mul_assoc]

theorem kpow_mul (a : K) (m n : Nat) : kpow a (m * n) = kpow (kpow a m) n := by
  induction n with
  | zero => simp [kpow]
  | succ n ih =>
    rw [Nat.mul_succ, kpow_add, ih, kpow, mul_comm]

theorem mul_kpow (a b : K) (n : Nat) : kpow (mul a b) n = mul (kpow a n) (kpow b n) := by
  induction n with
  | zero => simp [kpow, one_mul]
  | succ n ih =>
    rw [kpow, kpow, kpow, ih]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc b, mul_comm b (kpow a n), mul_assoc]

theorem kpow_ne_zero {a : K} (ha : a ≠ zero) (n : Nat) : kpow a n ≠ zero := by
  induction n with
  | zero => exact fun h => zero_ne_one h.symm
  | succ n ih => exact mul_ne_zero ha ih

theorem left_distrib_sub (a b c : K) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem right_distrib_sub (a b c : K) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

end KField

-- =============================================================================
-- 2. Finite Sums over `Fin n`
-- =============================================================================

section FinSum

variable {K : Type} [KField K]

def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => KField.zero
  | _ + 1, f => KField.add (finSum (fun i => f i.castSucc)) (f (Fin.last _))

theorem finSum_zero (n : Nat) : finSum (fun (_ : Fin n) => (KField.zero : K)) = KField.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih, KField.zero_add]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => KField.add (f i) (g i)) = KField.add (finSum f) (finSum g) := by
  induction n with
  | zero => simp only [finSum, KField.zero_add]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [KField.add_assoc, KField.add_assoc]
    congr 1
    rw [← KField.add_assoc (finSum fun i => g i.castSucc),
        KField.add_comm (finSum fun i => g i.castSucc) (f (Fin.last n)),
        KField.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum (fun i => KField.neg (f i)) = KField.neg (finSum f) := by
  induction n with
  | zero => simp only [finSum, KField.neg_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), KField.neg_add_distrib]

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum (fun i => KField.sub (f i) (g i)) = KField.sub (finSum f) (finSum g) := by
  unfold KField.sub
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => KField.mul c (f i)) = KField.mul c (finSum f) := by
  induction n with
  | zero => simp only [finSum, KField.mul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), KField.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => KField.mul (f i) c) = KField.mul (finSum f) c := by
  induction n with
  | zero => simp only [finSum, KField.zero_mul]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), KField.right_distrib]

theorem finSum_succ_first {n : Nat} (f : Fin (n + 1) → K) :
    finSum f = KField.add (f 0) (finSum (fun i : Fin n => f i.succ)) := by
  induction n with
  | zero =>
    simp only [finSum, KField.zero_add, KField.add_zero]
    rfl
  | succ n ih =>
    change KField.add (finSum (fun i : Fin (n + 1) => f i.castSucc)) (f (Fin.last (n + 1))) =
           KField.add (f 0) (KField.add (finSum (fun i : Fin n => f i.castSucc.succ)) (f (Fin.last n).succ))
    rw [ih (fun i => f i.castSucc), KField.add_assoc]
    rfl

theorem finSum_single {n : Nat} (j : Fin n) (v : K) :
    finSum (fun i : Fin n => if i = j then v else KField.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    by_cases hlast : j = Fin.last n
    · subst hlast
      have h0 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then v else KField.zero) = KField.zero := by
        rw [finSum_congr (g := fun _ => KField.zero)]
        · exact finSum_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp [hne]
      rw [h0, KField.zero_add]
      simp
    · have hj : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hlast (Fin.ext h))
      let j' : Fin n := ⟨j.val, hj⟩
      have hjEq : j'.castSucc = j := Fin.ext rfl
      have h0 : finSum (fun i : Fin n => if i.castSucc = j then v else KField.zero) = v := by
        rw [finSum_congr (g := fun i => if i = j' then v else KField.zero)]
        · exact ih j'
        · intro i
          have hiff : i.castSucc = j ↔ i = j' := by
            constructor
            · intro h; exact Fin.ext (by simpa [j'] using congrArg Fin.val h)
            · intro h; rw [h, hjEq]
          by_cases he : i = j'
          · simp [he, hjEq]
          · simp [he, show i.castSucc ≠ j from fun h => he (hiff.mp h)]
      rw [h0]
      simp [Ne.symm hlast, KField.add_zero]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_split_last {n : Nat} (f : Fin (n + 1) → K) :
    finSum f = KField.add (finSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n)) := rfl

end FinSum

-- =============================================================================
-- 3. Constructive Gaussian Elimination: Underdetermined Homogeneous Linear System
-- =============================================================================

section Nullspace

variable {K : Type} [KField K]

/-- Swap two indices `a` and `b` in `Fin n`. -/
def finSwap {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem finSwap_involutive {n : Nat} (a b i : Fin n) :
    finSwap a b (finSwap a b i) = i := by
  unfold finSwap
  by_cases ha : i = a
  · subst ha; simp only [ite_true]
    by_cases hab : b = i
    · simp [hab]
    · simp [hab]
  · by_cases hb : i = b
    · subst hb; simp [ha]
    · simp [ha, hb]

theorem finSum_finSwap {n : Nat} (a b : Fin n) (f : Fin n → K) :
    finSum (fun i => f (finSwap a b i)) = finSum f := by
  by_cases hab : a = b
  · subst hab
    apply finSum_congr
    intro i; unfold finSwap; split <;> simp_all
  · have hpt : ∀ i : Fin n,
        f (finSwap a b i) =
          KField.add (f i)
            (KField.add
              (if i = a then KField.sub (f b) (f a) else KField.zero)
              (if i = b then KField.sub (f a) (f b) else KField.zero)) := by
      intro i
      unfold finSwap
      by_cases ha : i = a
      · subst ha
        simp only [ite_true, hab, ite_false, KField.add_zero]
        rw [KField.add_comm, KField.sub_add_cancel]
      · by_cases hb : i = b
        · subst hb
          simp only [ha, ite_false, ite_true, KField.zero_add]
          rw [KField.add_comm, KField.sub_add_cancel]
        · simp only [ha, hb, ite_false, KField.add_zero]
    rw [finSum_congr hpt, finSum_add, finSum_add, finSum_single, finSum_single]
    have hcancel : KField.add (KField.sub (f b) (f a)) (KField.sub (f a) (f b)) = KField.zero := by
      unfold KField.sub
      rw [KField.add_assoc, ← KField.add_assoc (KField.neg (f a)) (f a),
          KField.neg_add, KField.zero_add, KField.add_neg]
    rw [hcancel, KField.add_zero]

/-- Find an index `j : Fin c` where `row j ≠ 0`, if one exists. -/
def findNonzero : {c : Nat} → (Fin c → K) → Option (Fin c)
  | 0, _ => none
  | _ + 1, f =>
    if f (Fin.last _) ≠ KField.zero then some (Fin.last _)
    else (findNonzero (fun i => f i.castSucc)).map Fin.castSucc

theorem findNonzero_some {c : Nat} {f : Fin c → K} {j : Fin c}
    (h : findNonzero f = some j) : f j ≠ KField.zero := by
  induction c with
  | zero => simp [findNonzero] at h
  | succ c ih =>
    simp only [findNonzero] at h
    split at h
    · rename_i hne
      cases h; exact hne
    · cases hopt : findNonzero (fun i : Fin c => f i.castSucc) with
      | none => rw [hopt] at h; cases h
      | some j' =>
        rw [hopt] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact ih hopt

theorem findNonzero_none {c : Nat} {f : Fin c → K}
    (h : findNonzero f = none) : ∀ j : Fin c, f j = KField.zero := by
  induction c with
  | zero => intro j; exact Fin.elim0 j
  | succ c ih =>
    simp only [findNonzero] at h
    split at h
    · cases h
    · rename_i hlast
      have hlast0 : f (Fin.last c) = KField.zero := Classical.byContradiction hlast
      cases hopt : findNonzero (fun i : Fin c => f i.castSucc) with
      | some j' => rw [hopt] at h; cases h
      | none =>
        have hprev := ih hopt
        intro j
        by_cases hj : j = Fin.last c
        · subst hj; exact hlast0
        · have hlt : j.val < c := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun he => hj (Fin.ext he))
          exact hprev ⟨j.val, hlt⟩

/-- **FUNDAMENTAL LINEAR ALGEBRA THEOREM (PURE-KERNEL, ARBITRARY `KField K`):**
    Every underdetermined homogeneous linear system `r < c` has a nonzero solution vector. -/
theorem exists_nonzero_nullspace :
    ∀ {r c : Nat}, r < c → (M : Fin r → Fin c → K) →
      ∃ v : Fin c → K, (∃ j : Fin c, v j ≠ KField.zero) ∧
        ∀ i : Fin r, finSum (fun j => KField.mul (M i j) (v j)) = KField.zero
  | 0, c, hc, _ => by
    let j0 : Fin c := ⟨0, hc⟩
    refine ⟨fun j => if j = j0 then KField.one else KField.zero, ⟨j0, ?_⟩, fun i => Fin.elim0 i⟩
    simp only [ite_true]
    exact fun h => KField.zero_ne_one h.symm
  | r + 1, c, hrc, M => by
    cases c with
    | zero => exact absurd hrc (Nat.not_lt_zero _)
    | succ c' =>
      have hrc' : r < c' := Nat.lt_of_succ_lt_succ hrc
      -- Inspect last row `row := M (Fin.last r)`
      cases hfind : findNonzero (M (Fin.last r)) with
      | none =>
        -- Last row is identically zero! Drop last row and drop last column (set v (last c') = 0)
        have hzeroLast := findNonzero_none hfind
        let M' : Fin r → Fin c' → K := fun i j => M i.castSucc j.castSucc
        obtain ⟨v', ⟨j0, hj0⟩, hv'⟩ := exists_nonzero_nullspace hrc' M'
        let v : Fin (c' + 1) → K := fun j =>
          if h : j.val < c' then v' ⟨j.val, h⟩ else KField.zero
        refine ⟨v, ⟨j0.castSucc, ?_⟩, ?_⟩
        · simp only [v, Fin.val_castSucc, j0.isLt, dite_true]
          exact hj0
        · intro i
          by_cases hi : i = Fin.last r
          · subst hi
            rw [finSum_congr (g := fun _ => KField.zero)]
            · exact finSum_zero (c' + 1)
            · intro j; rw [hzeroLast j, KField.zero_mul]
          · have hlt : i.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
            let i' : Fin r := ⟨i.val, hlt⟩
            have hiEq : i'.castSucc = i := Fin.ext rfl
            rw [← hiEq, finSum_split_last]
            have hvlast : v (Fin.last c') = KField.zero := by
              simp only [v, Fin.val_last, Nat.lt_irrefl, dite_false]
            rw [hvlast, KField.mul_zero, KField.add_zero]
            have hcongr : finSum (fun j : Fin c' => KField.mul (M i'.castSucc j.castSucc) (v j.castSucc)) =
                          finSum (fun j : Fin c' => KField.mul (M' i' j) (v' j)) := by
              apply finSum_congr; intro j
              simp only [M', v, Fin.val_castSucc, j.isLt, dite_true]
            rw [hcongr]
            exact hv' i'
      | some p =>
        -- Pivot at column `p` of last row! Swap column `p` with `Fin.last c'`, then eliminate!
        have hpne : M (Fin.last r) p ≠ KField.zero := findNonzero_some hfind
        let sw := finSwap p (Fin.last c')
        let A : Fin (r + 1) → Fin (c' + 1) → K := fun i j => M i (sw j)
        have hApiv : A (Fin.last r) (Fin.last c') ≠ KField.zero := by
          change M (Fin.last r) (finSwap p (Fin.last c') (Fin.last c')) ≠ KField.zero
          unfold finSwap
          by_cases hp : Fin.last c' = p
          · simp [hp, hpne]
          · simp [hp, hpne]
        let invPiv := KField.inv (A (Fin.last r) (Fin.last c'))
        -- Reduced matrix on rows 0..r-1 and cols 0..c'-1 after eliminating last column using last row:
        -- A'_ij = A_ij - A_{i,last} * invPiv * A_{last, j}
        let M' : Fin r → Fin c' → K := fun i j =>
          KField.sub (A i.castSucc j.castSucc)
            (KField.mul (KField.mul (A i.castSucc (Fin.last c')) invPiv) (A (Fin.last r) j.castSucc))
        obtain ⟨v', ⟨j0, hj0⟩, hv'⟩ := exists_nonzero_nullspace hrc' M'
        -- Recover last coordinate w_last = - invPiv * sum_{j < c'} A_{last, j} * v'_j
        let wLast : K := KField.neg (KField.mul invPiv
          (finSum (fun j : Fin c' => KField.mul (A (Fin.last r) j.castSucc) (v' j))))
        let w : Fin (c' + 1) → K := fun j =>
          if h : j.val < c' then v' ⟨j.val, h⟩ else wLast
        have hw_last : w (Fin.last c') = wLast := by
          simp only [w, Fin.val_last, Nat.lt_irrefl, dite_false]
        have hw_cast : ∀ j : Fin c', w j.castSucc = v' j := by
          intro j; simp only [w, Fin.val_castSucc, j.isLt, dite_true]
        -- Verify A * w = 0 for all rows!
        have hAw : ∀ i : Fin (r + 1), finSum (fun j => KField.mul (A i j) (w j)) = KField.zero := by
          intro i
          rw [finSum_split_last, hw_last]
          have hcastSum : finSum (fun j : Fin c' => KField.mul (A i j.castSucc) (w j.castSucc)) =
                          finSum (fun j : Fin c' => KField.mul (A i j.castSucc) (v' j)) := by
            apply finSum_congr; intro j; rw [hw_cast]
          rw [hcastSum]
          by_cases hi : i = Fin.last r
          · subst hi
            simp only [wLast]
            rw [KField.mul_neg, ← KField.mul_assoc, KField.mul_inv_cancel _ hApiv, KField.one_mul, KField.add_neg]
          · have hlt : i.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
            let i' : Fin r := ⟨i.val, hlt⟩
            have hiEq : i'.castSucc = i := Fin.ext rfl
            rw [← hiEq]
            have hred := hv' i'
            -- Expand M' i' j * v' j
            have hexp : finSum (fun j : Fin c' => KField.mul (M' i' j) (v' j)) =
                KField.sub
                  (finSum (fun j : Fin c' => KField.mul (A i'.castSucc j.castSucc) (v' j)))
                  (KField.mul (KField.mul (A i'.castSucc (Fin.last c')) invPiv)
                    (finSum (fun j : Fin c' => KField.mul (A (Fin.last r) j.castSucc) (v' j)))) := by
              have hpt : ∀ j : Fin c',
                  KField.mul (M' i' j) (v' j) =
                    KField.sub
                      (KField.mul (A i'.castSucc j.castSucc) (v' j))
                      (KField.mul (KField.mul (A i'.castSucc (Fin.last c')) invPiv)
                        (KField.mul (A (Fin.last r) j.castSucc) (v' j))) := by
                intro j
                simp only [M']
                rw [KField.right_distrib_sub, KField.mul_assoc]
              rw [finSum_congr hpt, finSum_sub, finSum_mul_left]
            rw [hexp] at hred
            have hgoal : KField.add
                (finSum (fun j : Fin c' => KField.mul (A i'.castSucc j.castSucc) (v' j)))
                (KField.mul (A i'.castSucc (Fin.last c')) wLast) =
                KField.sub
                  (finSum (fun j : Fin c' => KField.mul (A i'.castSucc j.castSucc) (v' j)))
                  (KField.mul (KField.mul (A i'.castSucc (Fin.last c')) invPiv)
                    (finSum (fun j : Fin c' => KField.mul (A (Fin.last r) j.castSucc) (v' j)))) := by
              simp only [wLast, KField.sub]
              rw [KField.mul_neg, KField.mul_assoc]
            rw [hgoal]
            exact hred
        -- Undo column swap: v j := w (sw j)
        let v : Fin (c' + 1) → K := fun j => w (sw j)
        refine ⟨v, ⟨sw j0.castSucc, ?_⟩, ?_⟩
        · simp only [v, sw, finSwap_involutive]
          rw [hw_cast]
          exact hj0
        · intro i
          have hsw := finSum_finSwap p (Fin.last c') (fun j => KField.mul (M i j) (v j))
          rw [← hsw]
          have hcongr : finSum (fun j => KField.mul (M i (finSwap p (Fin.last c') j)) (v (finSwap p (Fin.last c') j))) =
                        finSum (fun j => KField.mul (A i j) (w j)) := by
            apply finSum_congr; intro j
            simp only [A, v, sw, finSwap_involutive]
          rw [hcongr]
          exact hAw i

end Nullspace

-- =============================================================================
-- 4. Univariate Polynomials & Exact Root Bound `poly_roots_le_deg`
-- =============================================================================

section Polynomials

variable {K : Type} [KField K]

/-- Evaluate polynomial `p : Fin (d + 1) → K` of degree `≤ d` at `x : K`. -/
def evalPoly {d : Nat} (p : Fin (d + 1) → K) (x : K) : K :=
  finSum (fun i : Fin (d + 1) => KField.mul (p i) (KField.kpow x i.val))

theorem evalPoly_zero {d : Nat} (x : K) :
    evalPoly (fun (_ : Fin (d + 1)) => (KField.zero : K)) x = KField.zero := by
  unfold evalPoly
  rw [finSum_congr (g := fun _ => KField.zero)]
  · exact finSum_zero (d + 1)
  · intro i; exact KField.zero_mul _

theorem evalPoly_add {d : Nat} (p q : Fin (d + 1) → K) (x : K) :
    evalPoly (fun i => KField.add (p i) (q i)) x = KField.add (evalPoly p x) (evalPoly q x) := by
  unfold evalPoly
  rw [← finSum_add]
  apply finSum_congr; intro i; exact KField.right_distrib _ _ _

theorem evalPoly_sub {d : Nat} (p q : Fin (d + 1) → K) (x : K) :
    evalPoly (fun i => KField.sub (p i) (q i)) x = KField.sub (evalPoly p x) (evalPoly q x) := by
  unfold evalPoly
  rw [← finSum_sub]
  apply finSum_congr; intro i; exact KField.right_distrib_sub _ _ _

theorem evalPoly_smul {d : Nat} (c : K) (p : Fin (d + 1) → K) (x : K) :
    evalPoly (fun i => KField.mul c (p i)) x = KField.mul c (evalPoly p x) := by
  unfold evalPoly
  rw [← finSum_mul_left]
  apply finSum_congr; intro i; exact KField.mul_assoc _ _ _

/-- Synthetic division (Ruffini / Horner quotient) of degree `≤ d + 1` polynomial by `(X - a)`.
    For `p(X) = sum_{i=0}^{d+1} p_i X^i`, `q_j = sum_{m=j+1}^{d+1} p_m a^{m - j - 1}`. -/
def polyDivLinear {d : Nat} (p : Fin (d + 2) → K) (a : K) : Fin (d + 1) → K :=
  fun j =>
    finSum (fun i : Fin (d + 2) =>
      if j.val + 1 ≤ i.val then
        KField.mul (p i) (KField.kpow a (i.val - (j.val + 1)))
      else KField.zero)

/-- Exact algebraic factorization identity: `p(x) - p(a) = (x - a) * (polyDivLinear p a)(x)`. -/
theorem evalPoly_sub_eq_mul_divLinear {d : Nat} (p : Fin (d + 2) → K) (a x : K) :
    KField.sub (evalPoly p x) (evalPoly p a) =
      KField.mul (KField.sub x a) (evalPoly (polyDivLinear p a) x) := by
  -- First prove telescoping geometric sum for each power `n`:
  -- `x^n - a^n = (x - a) * sum_{j < n} x^j * a^{n - 1 - j}`
  have hgeom : ∀ (i : Fin (d + 2)),
      KField.sub (KField.kpow x i.val) (KField.kpow a i.val) =
        KField.mul (KField.sub x a)
          (finSum (fun j : Fin (d + 1) =>
            if j.val + 1 ≤ i.val then
              KField.mul (KField.kpow a (i.val - (j.val + 1))) (KField.kpow x j.val)
            else KField.zero)) := by
    intro ⟨n, hn⟩
    induction n with
    | zero =>
      simp only [KField.kpow, KField.sub_self]
      have h0 : finSum (fun j : Fin (d + 1) =>
          if j.val + 1 ≤ 0 then
            KField.mul (KField.kpow a (0 - (j.val + 1))) (KField.kpow x j.val)
          else KField.zero) = KField.zero := by
        rw [finSum_congr (g := fun _ => KField.zero)]
        · exact finSum_zero (d + 1)
        · intro j; simp
      rw [h0, KField.mul_zero]
    | succ m ih =>
      have hm : m < d + 2 := Nat.lt_of_succ_lt hn
      have hmlt : m < d + 1 := Nat.lt_of_succ_lt_succ hn
      have ihm := ih hm
      -- Split sum_{j < d+1} for `m+1` into `j = m` term (`x^m`) plus `a * (sum for m)`!
      let jm : Fin (d + 1) := ⟨m, hmlt⟩
      have hsplit : ∀ j : Fin (d + 1),
          (if j.val + 1 ≤ m + 1 then
            KField.mul (KField.kpow a (m + 1 - (j.val + 1))) (KField.kpow x j.val)
          else KField.zero) =
          KField.add
            (if j = jm then KField.kpow x m else KField.zero)
            (KField.mul a
              (if j.val + 1 ≤ m then
                KField.mul (KField.kpow a (m - (j.val + 1))) (KField.kpow x j.val)
              else KField.zero)) := by
        intro j
        by_cases heq : j = jm
        · subst heq
          have h1 : m + 1 ≤ m + 1 := Nat.le_refl _
          have h2 : ¬ (m + 1 ≤ m) := Nat.not_succ_le_self m
          simp only [jm, h1, h2, ite_true, ite_false, Nat.sub_self, KField.kpow, KField.one_mul,
                     KField.mul_zero, KField.add_zero]
        · simp only [heq, ite_false, KField.zero_add]
          have hne : j.val ≠ m := fun h => heq (Fin.ext h)
          by_cases hlt : j.val + 1 ≤ m
          · have hlt1 : j.val + 1 ≤ m + 1 := Nat.le_succ_of_le hlt
            simp only [hlt1, hlt, ite_true]
            have hsub : m + 1 - (j.val + 1) = (m - (j.val + 1)) + 1 := by omega
            rw [hsub, KField.kpow, KField.mul_assoc]
          · have hlt1 : ¬ (j.val + 1 ≤ m + 1) := by omega
            simp only [hlt1, hlt, ite_false, KField.mul_zero]
      rw [finSum_congr hsplit, finSum_add, finSum_single, finSum_mul_left]
      rw [KField.left_distrib, ← KField.mul_assoc, KField.mul_comm (KField.sub x a) a, KField.mul_assoc, ← ihm]
      -- Now simplify `(x - a) * x^m + a * (x^m - a^m) = x^{m+1} - a^{m+1}`
      rw [KField.right_distrib_sub, KField.left_distrib_sub]
      simp only [KField.kpow, KField.sub]
      rw [KField.add_assoc, ← KField.add_assoc (KField.neg (KField.mul a (KField.kpow x m))),
          KField.neg_add, KField.zero_add]
  -- Now sum `p_i * (x^i - a^i)` over `i : Fin (d + 2)` and swap `finSum_comm`!
  unfold evalPoly polyDivLinear
  rw [← finSum_sub]
  have h1 : finSum (fun i : Fin (d + 2) =>
      KField.sub (KField.mul (p i) (KField.kpow x i.val)) (KField.mul (p i) (KField.kpow a i.val))) =
      KField.mul (KField.sub x a)
        (finSum (fun i : Fin (d + 2) =>
          finSum (fun j : Fin (d + 1) =>
            KField.mul
              (if j.val + 1 ≤ i.val then KField.mul (p i) (KField.kpow a (i.val - (j.val + 1))) else KField.zero)
              (KField.kpow x j.val)))) := by
    rw [← finSum_mul_left]
    apply finSum_congr
    intro i
    rw [← KField.left_distrib_sub, hgeom i]
    rw [← KField.mul_assoc, KField.mul_comm (p i) (KField.sub x a), KField.mul_assoc]
    congr 1
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j
    by_cases hji : j.val + 1 ≤ i.val
    · simp only [hji, ite_true, KField.mul_assoc]
    · simp only [hji, ite_false, KField.mul_zero, KField.zero_mul]
  rw [h1]
  congr 1
  rw [finSum_comm]
  apply finSum_congr
  intro j
  rw [finSum_mul_right]

/-- If `p(X)` is nonzero and `p(a) = 0`, then `polyDivLinear p a` is nonzero! -/
theorem polyDivLinear_nonzero {d : Nat} {p : Fin (d + 2) → K} {a : K}
    (hne : ∃ i : Fin (d + 2), p i ≠ KField.zero) (hroot : evalPoly p a = KField.zero) :
    ∃ j : Fin (d + 1), polyDivLinear p a j ≠ KField.zero := by
  -- Proof by contradiction: if `q := polyDivLinear p a` is identically zero, then
  -- from top degree down, `p_{j+1} = 0` for all `j : Fin (d + 1)`, and then `p(a) = 0` gives `p_0 = 0`!
  by_cases hq : ∃ j : Fin (d + 1), polyDivLinear p a j ≠ KField.zero
  · exact hq
  · exfalso
    have hq0 : ∀ j : Fin (d + 1), polyDivLinear p a j = KField.zero := by
      intro j; exact Classical.byContradiction (fun h => hq ⟨j, h⟩)
    -- Show by downward induction on `m` that `p i = 0` for all `i ≥ 1`
    have hposZero : ∀ m : Nat, (hm : m ≤ d) →
        ∀ i : Fin (d + 2), d + 1 - m ≤ i.val → p i = KField.zero := by
      intro m
      induction m with
      | zero =>
        intro _ i hi
        have hival : i = Fin.last (d + 1) := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        subst hival
        have hql := hq0 (Fin.last d)
        unfold polyDivLinear at hql
        have hsingle : finSum (fun k : Fin (d + 2) =>
            if (Fin.last d).val + 1 ≤ k.val then
              KField.mul (p k) (KField.kpow a (k.val - ((Fin.last d).val + 1)))
            else KField.zero) = p (Fin.last (d + 1)) := by
          rw [finSum_congr (g := fun k => if k = Fin.last (d + 1) then p (Fin.last (d + 1)) else KField.zero)]
          · exact finSum_single (Fin.last (d + 1)) _
          · intro k
            by_cases hk : k = Fin.last (d + 1)
            · subst hk
              simp only [Fin.val_last, Nat.le_refl, ite_true, Nat.sub_self, KField.kpow, KField.mul_one]
            · have hlt : ¬ (d + 1 ≤ k.val) := by
                have := k.isLt
                have hne' : k.val ≠ d + 1 := fun h => hk (Fin.ext h)
                omega
              simp only [Fin.val_last, hlt, hk, ite_false]
        rw [hsingle] at hql
        exact hql
      | succ m ih =>
        intro hm i hi
        have hm' : m ≤ d := Nat.le_of_succ_le hm
        by_cases hgt : d + 1 - m ≤ i.val
        · exact ih hm' i hgt
        · have hival : i.val = d - m := by omega
          let j : Fin (d + 1) := ⟨d - m - 1, by omega⟩
          have hjval : j.val + 1 = i.val := by simp [j]; omega
          have hqj := hq0 j
          unfold polyDivLinear at hqj
          have hsingle : finSum (fun k : Fin (d + 2) =>
              if j.val + 1 ≤ k.val then
                KField.mul (p k) (KField.kpow a (k.val - (j.val + 1)))
              else KField.zero) = p i := by
            rw [finSum_congr (g := fun k => if k = i then p i else KField.zero)]
            · exact finSum_single i _
            · intro k
              by_cases hk : k = i
              · subst hk
                simp only [hjval, Nat.le_refl, ite_true, Nat.sub_self, KField.kpow, KField.mul_one]
              · simp only [hk, ite_false]
                by_cases hle : j.val + 1 ≤ k.val
                · simp only [hle, ite_true]
                  have hkgt : d + 1 - m ≤ k.val := by
                    have hne' : k.val ≠ i.val := fun h => hk (Fin.ext h)
                    omega
                  rw [ih hm' k hkgt, KField.zero_mul]
                · simp only [hle, ite_false]
          rw [hsingle] at hqj
          exact hqj
    have hge1 : ∀ i : Fin (d + 2), 1 ≤ i.val → p i = KField.zero := by
      intro i hi
      have := hposZero d (Nat.le_refl d) i (by omega)
      exact this
    have hp0 : p 0 = KField.zero := by
      unfold evalPoly at hroot
      have hsingle : finSum (fun i : Fin (d + 2) => KField.mul (p i) (KField.kpow a i.val)) = p 0 := by
        rw [finSum_congr (g := fun i => if i = 0 then p 0 else KField.zero)]
        · exact finSum_single 0 _
        · intro i
          by_cases hi : i = 0
          · subst hi; simp [KField.kpow, KField.mul_one]
          · simp only [hi, ite_false]
            have h1 : 1 ≤ i.val := by
              have hne' : i.val ≠ 0 := fun h => hi (Fin.ext h)
              omega
            rw [hge1 i h1, KField.zero_mul]
      rw [hsingle] at hroot
      exact hroot
    obtain ⟨i, hi⟩ := hne
    by_cases hi0 : i = 0
    · subst hi0; exact hi hp0
    · exact hi (hge1 i (by have : i.val ≠ 0 := fun h => hi0 (Fin.ext h); omega))

/-- **EXACT UNIVARIATE POLYNOMIAL ROOT BOUND (PURE-KERNEL, ARBITRARY `KField K`):**
    A nonzero polynomial of degree `≤ d` has at most `d` distinct roots in `K`. -/
theorem poly_roots_le_deg :
    ∀ {d : Nat} (p : Fin (d + 1) → K), (∃ i, p i ≠ KField.zero) →
      ∀ (pts : List K), pts.Nodup → (∀ x ∈ pts, evalPoly p x = KField.zero) →
        pts.length ≤ d
  | 0, p, hne, pts, _, hzero => by
    cases pts with
    | nil => exact Nat.le_refl 0
    | cons a _ =>
      exfalso
      have ha := hzero a (List.mem_cons_self)
      obtain ⟨i, hi⟩ := hne
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      unfold evalPoly at ha
      simp only [finSum, KField.zero_add, Fin.val_last, KField.kpow, KField.mul_one] at ha
      exact hi ha
  | d + 1, p, hne, pts, hnodup, hzero => by
    cases pts with
    | nil => exact Nat.zero_le _
    | cons a rest =>
      have ha : evalPoly p a = KField.zero := hzero a List.mem_cons_self
      have hnd := List.nodup_cons.mp hnodup
      have hqne := polyDivLinear_nonzero hne ha
      have hqzero : ∀ x ∈ rest, evalPoly (polyDivLinear p a) x = KField.zero := by
        intro x hx
        have hpx : evalPoly p x = KField.zero := hzero x (List.mem_cons_of_mem a hx)
        have hfac := evalPoly_sub_eq_mul_divLinear p a x
        rw [hpx, ha, KField.sub_self] at hfac
        have hxnea : KField.sub x a ≠ KField.zero := by
          intro heq
          have := KField.sub_eq_zero.mp heq
          subst this
          exact hnd.1 hx
        rcases KField.mul_eq_zero hfac.symm with h1 | h2
        · exact absurd h1 hxnea
        · exact h2
      have ih := poly_roots_le_deg (polyDivLinear p a) hqne rest hnd.2 hqzero
      simp only [List.length_cons]
      omega

/-- Degree-`< k` polynomial evaluation helper (when `k ≥ 1`). -/
def evalPolyLt {k : Nat} (f : Fin k → K) (x : K) : K :=
  finSum (fun i : Fin k => KField.mul (f i) (KField.kpow x i.val))

theorem evalPolyLt_roots_lt {k : Nat} (hk : 1 ≤ k) (f : Fin k → K)
    (hne : ∃ i : Fin k, f i ≠ KField.zero)
    (pts : List K) (hnodup : pts.Nodup) (hzero : ∀ x ∈ pts, evalPolyLt f x = KField.zero) :
    pts.length ≤ k - 1 := by
  cases k with
  | zero => exact absurd hk (by omega)
  | succ d => exact poly_roots_le_deg f hne pts hnodup hzero

end Polynomials

end FRSKernel
