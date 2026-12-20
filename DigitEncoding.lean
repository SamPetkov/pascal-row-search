import Mathlib
import PascalOracle
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PascalOracle

/-! ## Section 1: Base-`p` Digit Vector Encoding and Decoding -/

private lemma div_mod_unique' {p a b n : ℕ} (hp : 0 < p) (hb : b < p) (hn : p * a + b = n) :
    n / p = a ∧ n % p = b := by
  have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
  have hlt : n % p < p := Nat.mod_lt n hp
  have hq : n / p = a := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hmul : p * (n / p + 1) ≤ p * a := Nat.mul_le_mul_left p h
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · have hmul : p * (a + 1) ≤ p * (n / p) := Nat.mul_le_mul_left p h
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  rw [hq] at hdm
  exact ⟨hq, by omega⟩

/-- Extract the `d` base-`p` digits of `n` as a vector `Fin d → Fin p`. -/
def digitsOf (p d : ℕ) (hp : 0 < p) (n : ℕ) : Fin d → Fin p :=
  fun i => ⟨n / p ^ i.val % p, Nat.mod_lt _ hp⟩

/-- Reconstruct a natural number `< p ^ d` from its `d` base-`p` digits. -/
def ofDigits (p d : ℕ) (x : Fin d → Fin p) : ℕ :=
  ∑ i : Fin d, (x i).val * p ^ i.val

private lemma ofDigits_succ (p d : ℕ) (x : Fin (d + 1) → Fin p) :
    ofDigits p (d + 1) x = p * ofDigits p d (fun i => x i.succ) + (x 0).val := by
  unfold ofDigits
  rw [Fin.sum_univ_succ]
  have hsum :
      (∑ i : Fin d, (x i.succ).val * p ^ (i.succ : Fin (d + 1)).val) =
        p * ∑ i : Fin d, (x i.succ).val * p ^ i.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, pow_succ']
    ring
  rw [hsum]
  simp only [Fin.val_zero, pow_zero, Nat.mul_one]
  omega

theorem ofDigits_lt {p d : ℕ} (hp : 0 < p) :
    ∀ (x : Fin d → Fin p), ofDigits p d x < p ^ d := by
  induction d with
  | zero =>
      intro x
      simp [ofDigits]
  | succ d ih =>
      intro x
      rw [ofDigits_succ, pow_succ']
      have hq : ofDigits p d (fun i => x i.succ) < p ^ d := ih (fun i => x i.succ)
      have hr : (x 0).val < p := (x 0).isLt
      have h1 : ofDigits p d (fun i => x i.succ) + 1 ≤ p ^ d := hq
      have h2 : p * (ofDigits p d (fun i => x i.succ) + 1) ≤ p * p ^ d :=
        Nat.mul_le_mul_left p h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega

theorem digitsOf_ofDigits {p d : ℕ} (hp : 0 < p) :
    ∀ (x : Fin d → Fin p), digitsOf p d hp (ofDigits p d x) = x := by
  induction d with
  | zero =>
      intro x
      funext i
      exact Fin.elim0 i
  | succ d ih =>
      intro x
      have hEq : p * ofDigits p d (fun i => x i.succ) + (x 0).val = ofDigits p (d + 1) x :=
        (ofDigits_succ p d x).symm
      have ⟨hdiv, hmod⟩ := div_mod_unique' hp (x 0).isLt hEq
      funext i
      apply Fin.ext
      refine Fin.cases ?_ ?_ i
      · simp only [digitsOf, Fin.val_zero, pow_zero, Nat.div_one, hmod]
      · intro j
        have hih := congrArg Fin.val (congrFun (ih (fun k => x k.succ)) j)
        simp only [digitsOf, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        simpa [digitsOf] using hih

theorem ofDigits_injective {p d : ℕ} (hp : 0 < p) :
    Function.Injective (ofDigits p d) := by
  intro x y hxy
  have h := congrArg (digitsOf p d hp) hxy
  rwa [digitsOf_ofDigits hp x, digitsOf_ofDigits hp y] at h

/-- Lucas's criterion on digit-vector representations: for `x : Fin d → Fin p` and
    `k : Fin (p ^ d)`, `(ofDigits p d x).choose k % p ≠ 0` iff `k`'s base-`p` digits are
    coordinatewise `≤ x`. -/
theorem choose_ofDigits_iff {p d : ℕ} (hp : p.Prime)
    (x : Fin d → Fin p) (k : Fin (p ^ d)) :
    (ofDigits p d x).choose k.val % p ≠ 0 ↔
      ∀ i : Fin d, (digitsOf p d hp.pos k.val i).val ≤ (x i).val := by
  rw [choose_mod_prime_ne_zero_iff_digits_le hp d (ofDigits p d x) k.val
        (ofDigits_lt hp.pos x) k.isLt]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    have hdig : ofDigits p d x / p ^ i.val % p = (x i).val :=
      congrArg Fin.val (congrFun (digitsOf_ofDigits hp.pos x) i)
    simpa [digitsOf, hdig] using hi
  · intro h i hi
    have hdig : ofDigits p d x / p ^ i % p = (x ⟨i, hi⟩).val :=
      congrArg Fin.val (congrFun (digitsOf_ofDigits hp.pos x) ⟨i, hi⟩)
    have h' := h ⟨i, hi⟩
    simpa [digitsOf, hdig] using h'

#print axioms digitsOf_ofDigits
#print axioms ofDigits_injective
#print axioms choose_ofDigits_iff
end PascalOracle
