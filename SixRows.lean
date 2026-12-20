import Mathlib
import PascalOracle
import PascalTrees
import DigitEncoding
import SixDigits

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PascalOracle

/-- Translate a binomial-oracle `QueryTree (p ^ d)` into a coordinate-dominance
    `SixDigits.DecisionTree p d` by encoding each query `k` and leaf answer via `digitsOf`. -/
def queryTreeToDecisionTree {p d : ℕ} (hp : 0 < p) :
    QueryTree (p ^ d) → SixDigits.DecisionTree p d
  | .leaf ans => SixDigits.DecisionTree.leaf (digitsOf p d hp ans)
  | .ask k yes no =>
      SixDigits.DecisionTree.node (digitsOf p d hp k.val)
        (queryTreeToDecisionTree hp yes)
        (queryTreeToDecisionTree hp no)

/-- Translating a `QueryTree` to a `SixDigits.DecisionTree` preserves depth. -/
theorem queryTreeToDecisionTree_depth {p d : ℕ} (hp : 0 < p) (t : QueryTree (p ^ d)) :
    (queryTreeToDecisionTree hp t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | ask _ yes no ihy ihn =>
      simp only [queryTreeToDecisionTree, SixDigits.DecisionTree.depth, QueryTree.depth, ihy, ihn]

#print axioms queryTreeToDecisionTree_depth

/-- Evaluation of the translated digit tree agrees with `digitsOf` of binomial-oracle evaluation. -/
theorem queryTreeToDecisionTree_eval {p d : ℕ} (hp : p.Prime)
    (t : QueryTree (p ^ d)) (x : SixDigits.DigitVec p d) :
    (queryTreeToDecisionTree hp.pos t).eval x =
      digitsOf p d hp.pos (t.eval p (ofDigits p d x)) := by
  induction t with
  | leaf _ => rfl
  | ask k yes no ihy ihn =>
      simp only [queryTreeToDecisionTree, SixDigits.DecisionTree.eval, QueryTree.eval]
      by_cases hc : (ofDigits p d x).choose k.val % p ≠ 0
      · have hc' : SixDigits.Dom (digitsOf p d hp.pos k.val) x :=
          (choose_ofDigits_iff hp x k).mp hc
        rw [if_pos hc', if_pos hc]
        exact ihy
      · have hc' : ¬ SixDigits.Dom (digitsOf p d hp.pos k.val) x :=
          fun hdom => hc ((choose_ofDigits_iff hp x k).mpr hdom)
        rw [if_neg hc', if_neg hc]
        exact ihn

#print axioms queryTreeToDecisionTree_eval

/-- A correct `QueryTree (p ^ d)` maps to a `SixDigits.DecisionTree.Valid` digit tree. -/
theorem queryTreeToDecisionTree_valid {p d : ℕ} (hp : p.Prime)
    (t : QueryTree (p ^ d)) (ht : t.Solves p d) :
    (queryTreeToDecisionTree hp.pos t).Valid := by
  intro x
  rw [queryTreeToDecisionTree_eval hp t x, ht (ofDigits p d x) (ofDigits_lt hp.pos x)]
  exact digitsOf_ofDigits hp.pos x

#print axioms queryTreeToDecisionTree_valid

private lemma prime_five : Nat.Prime 5 := by norm_num

/-- Every binomial-oracle query tree solving all `5 ^ 6` rows modulo `5` has depth at least `15`. -/
theorem six_digits_lower_bound (t : QueryTree (5 ^ 6)) (ht : t.Solves 5 6) :
    15 ≤ t.depth := by
  have hvalid : (queryTreeToDecisionTree prime_five.pos t).Valid :=
    queryTreeToDecisionTree_valid prime_five t ht
  have hge : 15 ≤ (queryTreeToDecisionTree prime_five.pos t).depth :=
    SixDigits.depth_ge_15 (queryTreeToDecisionTree prime_five.pos t) hvalid
  rwa [queryTreeToDecisionTree_depth prime_five.pos t] at hge

#print axioms six_digits_lower_bound

/-- Exact six-digit complexity modulo 5 in the true binomial oracle: `T_5(6) = 15`. -/
theorem pascalCost_five_six : pascalCost 5 6 = 15 := by
  apply le_antisymm
  · have hsub := pascalCost_subadditive prime_five 5 1
    rw [pascalCost_five_five, pascalCost_five_one] at hsub
    exact hsub
  · exact le_pascalCost prime_five six_digits_lower_bound

#print axioms pascalCost_five_six

end PascalOracle
