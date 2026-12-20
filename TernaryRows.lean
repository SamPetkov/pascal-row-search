import Mathlib
import Ternary
import PascalOracle

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TernaryRows

/-! ### Genuine ternary Pascal-row search on the actual binomial oracle -/

/-- A deterministic adaptive binary decision tree for identifying an unknown row
`n : Fin (3 ^ d)` of Pascal's triangle using column queries `k : Fin (3 ^ d)` that test
whether `Nat.choose n.val k.val % 3 ≠ 0`. -/
inductive RowTree (d : ℕ) where
  | leaf (ans : Fin (3 ^ d)) : RowTree d
  | node (query : Fin (3 ^ d)) (yes no : RowTree d) : RowTree d

/-- Evaluate a row-search tree on target row `n : Fin (3 ^ d)`.
At an internal node querying column `k : Fin (3 ^ d)`, branch to `yes` iff
`n.val.choose k.val % 3 ≠ 0`. -/
def RowTree.eval {d : ℕ} : RowTree d → Fin (3 ^ d) → Fin (3 ^ d)
  | .leaf ans, _ => ans
  | .node k yes no, n =>
    if n.val.choose k.val % 3 ≠ 0 then yes.eval n else no.eval n

/-- Number of binomial queries made by `t` on target row `n : Fin (3 ^ d)`. -/
def RowTree.depth {d : ℕ} : RowTree d → Fin (3 ^ d) → ℕ
  | .leaf _, _ => 0
  | .node k yes no, n =>
    1 + if n.val.choose k.val % 3 ≠ 0 then yes.depth n else no.depth n

/-- Worst-case number of binomial queries made by `t` (height of the decision tree). -/
def RowTree.height {d : ℕ} : RowTree d → ℕ
  | .leaf _ => 0
  | .node _ yes no => 1 + max yes.height no.height

/-- A row-search tree is correct if it identifies every row `n : Fin (3 ^ d)`. -/
def RowTree.Correct {d : ℕ} (t : RowTree d) : Prop :=
  ∀ n : Fin (3 ^ d), t.eval n = n

lemma RowTree.depth_le_height {d : ℕ} (t : RowTree d) (n : Fin (3 ^ d)) :
    t.depth n ≤ t.height := by
  induction t with
  | leaf _ => exact le_rfl
  | node k yes no ihyes ihno =>
    dsimp only [RowTree.depth, RowTree.height]
    by_cases h : n.val.choose k.val % 3 ≠ 0
    · rw [if_pos h]
      have h1 : yes.depth n ≤ max yes.height no.height := le_trans ihyes (le_max_left _ _)
      omega
    · rw [if_neg h]
      have h1 : no.depth n ≤ max yes.height no.height := le_trans ihno (le_max_right _ _)
      omega

/-! ### Explicit base-3 digit bijection `Fin (3 ^ d) ≃ (Fin d → Fin 3)` -/

/-- Extract the `d` base-3 digits of `n : Fin (3 ^ d)` as a vector `Fin d → Fin 3`. -/
def toDigits {d : ℕ} (n : Fin (3 ^ d)) : Fin d → Fin 3 :=
  fun i => ⟨n.val / 3 ^ i.val % 3, Nat.mod_lt _ (by decide)⟩

private lemma eq_of_div_pow_mod_eq :
    ∀ (d a b : ℕ), a < 3 ^ d → b < 3 ^ d →
      (∀ i : ℕ, i < d → a / 3 ^ i % 3 = b / 3 ^ i % 3) → a = b
  | 0, a, b, ha, hb, _ => by
    simp only [pow_zero] at ha hb
    omega
  | d + 1, a, b, ha, hb, h => by
    have h0 : a % 3 = b % 3 := by
      simpa only [pow_zero, Nat.div_one] using h 0 (Nat.zero_lt_succ d)
    have ha' : a / 3 < 3 ^ d := by
      rw [pow_succ] at ha
      have hdm := Nat.div_add_mod a 3
      omega
    have hb' : b / 3 < 3 ^ d := by
      rw [pow_succ] at hb
      have hdm := Nat.div_add_mod b 3
      omega
    have hdiv : a / 3 = b / 3 := by
      apply eq_of_div_pow_mod_eq d (a / 3) (b / 3) ha' hb'
      intro i hi
      have hi' := h (i + 1) (Nat.succ_lt_succ hi)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi'
      exact hi'
    have hda := Nat.div_add_mod a 3
    have hdb := Nat.div_add_mod b 3
    omega

theorem toDigits_injective (d : ℕ) : Function.Injective (@toDigits d) := by
  intro a b hab
  apply Fin.ext
  apply eq_of_div_pow_mod_eq d a.val b.val a.isLt b.isLt
  intro i hi
  exact congrArg Fin.val (congrFun hab ⟨i, hi⟩)

theorem toDigits_bijective (d : ℕ) : Function.Bijective (@toDigits d) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨toDigits_injective d, ?_⟩
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

#print axioms toDigits_bijective

/-- Explicit bijection between row/column indices `Fin (3 ^ d)` and base-3 digit vectors
`Fin d → Fin 3`. -/
noncomputable def digitsEquiv (d : ℕ) : Fin (3 ^ d) ≃ (Fin d → Fin 3) :=
  Equiv.ofBijective (@toDigits d) (toDigits_bijective d)

lemma digitsEquiv_apply_val {d : ℕ} (n : Fin (3 ^ d)) (i : Fin d) :
    (digitsEquiv d n i).val = n.val / 3 ^ i.val % 3 := rfl

/-! ### Lucas's theorem bridge for `p = 3` -/


/-- Equation (1) of the manuscript for `p = 3`:
for `n, k < 3 ^ d`, `Nat.choose n k % 3 ≠ 0` iff every base-3 digit of `k` is at most
the corresponding base-3 digit of `n`. -/
theorem choose_mod_three_ne_zero_iff {d : ℕ} (n k : Fin (3 ^ d)) :
    n.val.choose k.val % 3 ≠ 0 ↔ ∀ i : Fin d, digitsEquiv d k i ≤ digitsEquiv d n i := by
  rw [PascalOracle.choose_mod_prime_ne_zero_iff_digits_le (by norm_num : Nat.Prime 3) d n.val k.val n.isLt k.isLt]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

#print axioms choose_mod_three_ne_zero_iff

/-! ### Bidirectional tree translation between `RowTree d` and `Ternary.DecisionTree d` -/

/-- Translate a binomial row-search tree `RowTree d` into a coordinatewise threshold tree
`Ternary.DecisionTree d` via `digitsEquiv d`. -/
noncomputable def RowTree.toVecTree {d : ℕ} : RowTree d → Ternary.DecisionTree d
  | .leaf ans => .leaf (digitsEquiv d ans)
  | .node k yes no => .node (digitsEquiv d k) yes.toVecTree no.toVecTree

/-- Translate a coordinatewise threshold tree `Ternary.DecisionTree d` into a binomial
row-search tree `RowTree d` via `(digitsEquiv d).symm`. -/
noncomputable def RowTree.ofVecTree {d : ℕ} : Ternary.DecisionTree d → RowTree d
  | .leaf ans => .leaf ((digitsEquiv d).symm ans)
  | .node a yes no =>
    .node ((digitsEquiv d).symm a) (RowTree.ofVecTree yes) (RowTree.ofVecTree no)

lemma RowTree.toVecTree_height {d : ℕ} (t : RowTree d) :
    t.toVecTree.height = t.height := by
  induction t with
  | leaf _ => rfl
  | node _ yes no ihyes ihno =>
    dsimp only [RowTree.toVecTree, RowTree.height, Ternary.DecisionTree.height]
    rw [ihyes, ihno]

lemma RowTree.toVecTree_eval {d : ℕ} (t : RowTree d) (n : Fin (3 ^ d)) :
    t.toVecTree.eval (digitsEquiv d n) = digitsEquiv d (t.eval n) := by
  induction t with
  | leaf _ => rfl
  | node k yes no ihyes ihno =>
    dsimp only [RowTree.toVecTree, RowTree.eval, Ternary.DecisionTree.eval]
    by_cases h : n.val.choose k.val % 3 ≠ 0
    · have h' : ∀ i : Fin d, digitsEquiv d k i ≤ digitsEquiv d n i :=
        (choose_mod_three_ne_zero_iff n k).mp h
      rw [if_pos h', if_pos h]
      exact ihyes
    · have h' : ¬ ∀ i : Fin d, digitsEquiv d k i ≤ digitsEquiv d n i :=
        fun hx => h ((choose_mod_three_ne_zero_iff n k).mpr hx)
      rw [if_neg h', if_neg h]
      exact ihno

lemma RowTree.toVecTree_depth {d : ℕ} (t : RowTree d) (n : Fin (3 ^ d)) :
    t.toVecTree.depth (digitsEquiv d n) = t.depth n := by
  induction t with
  | leaf _ => rfl
  | node k yes no ihyes ihno =>
    dsimp only [RowTree.toVecTree, RowTree.depth, Ternary.DecisionTree.depth]
    by_cases h : n.val.choose k.val % 3 ≠ 0
    · have h' : ∀ i : Fin d, digitsEquiv d k i ≤ digitsEquiv d n i :=
        (choose_mod_three_ne_zero_iff n k).mp h
      rw [if_pos h', if_pos h, ihyes]
    · have h' : ¬ ∀ i : Fin d, digitsEquiv d k i ≤ digitsEquiv d n i :=
        fun hx => h ((choose_mod_three_ne_zero_iff n k).mpr hx)
      rw [if_neg h', if_neg h, ihno]

lemma RowTree.toVecTree_correct {d : ℕ} {t : RowTree d} (ht : t.Correct) :
    t.toVecTree.Correct := by
  intro x
  let n : Fin (3 ^ d) := (digitsEquiv d).symm x
  have hnx : digitsEquiv d n = x := (digitsEquiv d).apply_symm_apply x
  rw [← hnx, t.toVecTree_eval n, ht n]

lemma RowTree.ofVecTree_height {d : ℕ} (t : Ternary.DecisionTree d) :
    (RowTree.ofVecTree t).height = t.height := by
  induction t with
  | leaf _ => rfl
  | node _ yes no ihyes ihno =>
    dsimp only [RowTree.ofVecTree, RowTree.height, Ternary.DecisionTree.height]
    rw [ihyes, ihno]

lemma RowTree.ofVecTree_eval {d : ℕ} (t : Ternary.DecisionTree d) (n : Fin (3 ^ d)) :
    (RowTree.ofVecTree t).eval n = (digitsEquiv d).symm (t.eval (digitsEquiv d n)) := by
  induction t with
  | leaf _ => rfl
  | node a yes no ihyes ihno =>
    dsimp only [RowTree.ofVecTree, RowTree.eval, Ternary.DecisionTree.eval]
    have horacle :
        n.val.choose ((digitsEquiv d).symm a).val % 3 ≠ 0 ↔
          ∀ i : Fin d, a i ≤ digitsEquiv d n i := by
      rw [choose_mod_three_ne_zero_iff n ((digitsEquiv d).symm a)]
      simp only [(digitsEquiv d).apply_symm_apply]
    by_cases h : ∀ i : Fin d, a i ≤ digitsEquiv d n i
    · rw [if_pos (horacle.mpr h), if_pos h]
      exact ihyes
    · rw [if_neg (fun hx => h (horacle.mp hx)), if_neg h]
      exact ihno

lemma RowTree.ofVecTree_correct {d : ℕ} {t : Ternary.DecisionTree d} (ht : t.Correct) :
    (RowTree.ofVecTree t).Correct := by
  intro n
  rw [RowTree.ofVecTree_eval t n, ht (digitsEquiv d n), (digitsEquiv d).symm_apply_apply n]

/-! ### Exact minimum worst-case query count `2 * d` on the actual binomial oracle -/

/-- Adaptive path-depth lower bound on the genuine binomial oracle:
every correct row-search tree asks at least `2 * d` binomial queries on some row
`n : Fin (3 ^ d)`. -/
theorem rowTree_lower_bound_depth (d : ℕ) (t : RowTree d) (ht : t.Correct) :
    ∃ n : Fin (3 ^ d), 2 * d ≤ t.depth n := by
  obtain ⟨x, hx⟩ := Ternary.ternary_lower_bound_depth d t.toVecTree (t.toVecTree_correct ht)
  let n : Fin (3 ^ d) := (digitsEquiv d).symm x
  refine ⟨n, ?_⟩
  have hdep : t.toVecTree.depth x = t.depth n := by
    have hnx : digitsEquiv d n = x := (digitsEquiv d).apply_symm_apply x
    rw [← hnx, t.toVecTree_depth n]
  rw [← hdep]
  exact hx

#print axioms rowTree_lower_bound_depth

/-- Full adaptive lower bound on the genuine binomial oracle:
every correct deterministic row-search tree on `Fin (3 ^ d)` has height at least `2 * d`. -/
theorem rowTree_lower_bound (d : ℕ) (t : RowTree d) (ht : t.Correct) :
    2 * d ≤ t.height := by
  rw [← t.toVecTree_height]
  exact Ternary.ternary_lower_bound d t.toVecTree (t.toVecTree_correct ht)

#print axioms rowTree_lower_bound

/-- Matching upper bound on the genuine binomial oracle:
there exists a correct deterministic row-search tree on `Fin (3 ^ d)` of height `2 * d`. -/
theorem rowTree_upper_bound (d : ℕ) :
    ∃ t : RowTree d, t.Correct ∧ t.height = 2 * d := by
  obtain ⟨t, ht, hheight⟩ := Ternary.ternary_upper_bound d
  exact ⟨RowTree.ofVecTree t, RowTree.ofVecTree_correct ht,
    (RowTree.ofVecTree_height t).trans hheight⟩

#print axioms rowTree_upper_bound

/-- The minimum worst-case number of deterministic adaptive binomial queries
`n.val.choose k.val % 3 ≠ 0` needed to identify an arbitrary row `n : Fin (3 ^ d)`. -/
noncomputable def T3Rows (d : ℕ) : ℕ :=
  sInf { h : ℕ | ∃ t : RowTree d, t.Correct ∧ t.height = h }

/-- `2 * d` is the exact least worst-case query count among all correct row-search trees
on `Fin (3 ^ d)` using the genuine binomial oracle. -/
theorem T3Rows_isLeast (d : ℕ) :
    IsLeast { h : ℕ | ∃ t : RowTree d, t.Correct ∧ t.height = h } (2 * d) := by
  refine ⟨rowTree_upper_bound d, ?_⟩
  rintro h ⟨t, ht, rfl⟩
  exact rowTree_lower_bound d t ht

#print axioms T3Rows_isLeast

theorem T3Rows_le (d : ℕ) : T3Rows d ≤ 2 * d := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro a _
    exact Nat.zero_le a
  · exact rowTree_upper_bound d

theorem T3Rows_ge (d : ℕ) : 2 * d ≤ T3Rows d := by
  apply le_csInf
  · exact ⟨2 * d, rowTree_upper_bound d⟩
  · intro h hh
    obtain ⟨t, ht, rfl⟩ := hh
    exact rowTree_lower_bound d t ht

/-- Main theorem (equation (3) of the manuscript on the actual binomial oracle):
`T_3(d) = 2 * d` for every `d : ℕ`. -/
theorem T3Rows_eq (d : ℕ) : T3Rows d = 2 * d :=
  le_antisymm (T3Rows_le d) (T3Rows_ge d)

#print axioms T3Rows_eq

end TernaryRows
