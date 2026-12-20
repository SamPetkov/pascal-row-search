import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Six-Digit Obstruction for the Coordinate Dominance Oracle (`T_5(6) = 15`)

This file formalizes the combinatorial lower bound `T_5(6) ≥ 15` (and matching upper bound
`T_5(6) = 15`) from Samuil Petkov's paper
*Finding a Row of Pascal's Triangle from Its Nonzero Entries*
in the real coordinate dominance oracle on `{0, 1, 2, 3, 4}⁶`.

## Structure of the proof
1. **Oracle and Decision Trees**: Define `DigitVec p d := Fin d → Fin p`, the coordinatewise
   dominance predicate `Dom a x := ∀ i, a i ≤ x i`, deterministic adaptive binary decision trees
   `DecisionTree p d`, their evaluation `eval`, worst-case query depth `depth`, and validity
   `Valid`.
2. **Capacity Bound and All-No Path**: Prove that any subtree correct on a set `S` satisfies
   `S.card ≤ 2 ^ t.depth`. Following the all-no branch of a putative depth-14 tree for 4 steps
   forces 4 threshold vectors `a₀, a₁, a₂, a₃` such that at each step `j ∈ {0, 1, 2, 3}`, both
   children have size at most `2 ^ (13 - j)`.
3. **Inclusion-Exclusion on up to 4 Boxes**: Prove the exact inclusion-exclusion identities
   relating the surviving set cardinality `V(H)` to box volumes `boxSize a = ∏ i, (5 - a i)`.
4. **Coordinate Symmetry Reduction**: Prove permutation invariance of `V` and `GoodSplit`, and
   prove that any vector can be sorted on any contiguous index range `[lo, hi]` by a permutation
   fixing all coordinates outside `[lo, hi]`.
5. **Kernel-Checked Obstruction**: Classify all permissible all-no continuations at
   steps 0, 1, 2 (reproducing Table 1 up to symmetry) and rule out
   every permissible 4th threshold at step 3 using factorized algebraic identities and small
   `decide` certificates.
6. **Main Theorems**: Deduce `no_four_all_no_splits`, `no_depth_14_tree`, `depth_ge_15`,
   construct a depth-15 tree from three copies of the 2-digit depth-5 tree (`exists_depth_15_tree`),
   and conclude `T_five_six : T 5 6 = 15`.
-/

namespace SixDigits

/-! ## Section 1: Coordinate Dominance Oracle and Decision Trees -/

/-- A `d`-digit base-`p` vector in `{0, …, p - 1}^d`. -/
abbrev DigitVec (p d : Nat) := Fin d → Fin p

/-- A 6-digit base-5 vector in `{0, 1, 2, 3, 4}⁶`. -/
abbrev Vec := DigitVec 5 6

/-- Coordinatewise dominance oracle: `a ≤ x` in every coordinate. -/
abbrev Dom {p d : Nat} (a x : DigitVec p d) : Prop :=
  ∀ i : Fin d, a i ≤ x i

/-- A deterministic adaptive binary decision tree for the coordinate dominance oracle. -/
inductive DecisionTree (p d : Nat) where
  | leaf (ans : DigitVec p d) : DecisionTree p d
  | node (query : DigitVec p d) (yesBranch noBranch : DecisionTree p d) : DecisionTree p d

namespace DecisionTree

/-- Evaluate a decision tree on a hidden vector `x` using the coordinate dominance oracle. -/
def eval {p d : Nat} : DecisionTree p d → DigitVec p d → DigitVec p d
  | leaf ans, _ => ans
  | node q y n, x => if Dom q x then eval y x else eval n x

/-- Worst-case number of queries (height) of a decision tree. -/
def depth {p d : Nat} : DecisionTree p d → Nat
  | leaf _ => 0
  | node _ y n => 1 + max (depth y) (depth n)

/-- A decision tree is valid if it correctly identifies every input in `{0, …, p - 1}^d`. -/
def Valid {p d : Nat} (t : DecisionTree p d) : Prop :=
  ∀ x : DigitVec p d, t.eval x = x

end DecisionTree

/-- Optimal worst-case query complexity `T_p(d)` in the coordinate dominance oracle. -/
noncomputable def T (p d : Nat) : Nat :=
  sInf { k : Nat | ∃ t : DecisionTree p d, t.Valid ∧ t.depth ≤ k }

/-! ## Section 2: Surviving Sets, Capacity Bound, and 4-Step All-No Condition -/

/-- Partition cardinality for a finset filtered by a decidable predicate and its negation. -/
lemma card_filter_add_card_filter_not {α : Type*}
    (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter (fun x => ¬ p x)).card = S.card := by
  letI := Classical.decEq α
  have h := Finset.card_union_add_card_inter (S.filter p) (S.filter (fun x => ¬ p x))
  have hunion : S.filter p ∪ S.filter (fun x => ¬ p x) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  have hinter : S.filter p ∩ S.filter (fun x => ¬ p x) = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hp⟩, ⟨_, hnp⟩⟩
      exact False.elim (hnp hp)
    · intro hx
      exact False.elim (by simpa using hx)
  have h0 : (∅ : Finset α).card = 0 := by simp
  rw [hunion, hinter, h0] at h
  omega

/-- Leaf capacity bound: any decision tree that identifies all points of `S` satisfies
`|S| ≤ 2 ^ depth`. -/
lemma card_le_two_pow_depth {p d : Nat} (t : DecisionTree p d) (S : Finset (DigitVec p d))
    (hS : ∀ x ∈ S, t.eval x = x) :
    S.card ≤ 2 ^ t.depth := by
  induction t generalizing S with
  | leaf ans =>
    have hsub : S ⊆ {ans} := by
      intro x hx
      rw [Finset.mem_singleton]
      exact (hS x hx).symm
    calc
      S.card ≤ ({ans} : Finset (DigitVec p d)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton ans
      _ = 2 ^ (DecisionTree.leaf ans : DecisionTree p d).depth := rfl
  | node q y n ihy ihn =>
    set Sy := S.filter (fun x => Dom q x)
    set Sn := S.filter (fun x => ¬ Dom q x)
    have hcard : Sy.card + Sn.card = S.card :=
      card_filter_add_card_filter_not S (fun x => Dom q x)
    have hy : Sy.card ≤ 2 ^ y.depth := by
      apply ihy
      intro x hx
      have hx' : x ∈ S ∧ Dom q x := Finset.mem_filter.mp hx
      have hev := hS x hx'.1
      simp only [DecisionTree.eval] at hev
      rw [if_pos hx'.2] at hev
      exact hev
    have hn : Sn.card ≤ 2 ^ n.depth := by
      apply ihn
      intro x hx
      have hx' : x ∈ S ∧ ¬ Dom q x := Finset.mem_filter.mp hx
      have hev := hS x hx'.1
      simp only [DecisionTree.eval] at hev
      rw [if_neg hx'.2] at hev
      exact hev
    have h1 : 2 ^ y.depth ≤ 2 ^ max y.depth n.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : 2 ^ n.depth ≤ 2 ^ max y.depth n.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    change S.card ≤ 2 ^ (1 + max y.depth n.depth)
    rw [Nat.add_comm 1 (max y.depth n.depth), Nat.pow_succ]
    omega

/-- `avoidsAll H x` holds when `x` answers "no" to every threshold vector in `H`. -/
def avoidsAll : List Vec → Vec → Prop
  | [], _ => True
  | a :: H, x => ¬ Dom a x ∧ avoidsAll H x

instance instDecidableAvoidsAll : (H : List Vec) → (x : Vec) → Decidable (avoidsAll H x)
  | [], _ => isTrue trivial
  | a :: H, x =>
    if hdom : Dom a x then
      isFalse (fun (h : ¬ Dom a x ∧ avoidsAll H x) => h.1 hdom)
    else
      match instDecidableAvoidsAll H x with
      | isTrue hrest => isTrue (And.intro hdom hrest)
      | isFalse hnrest => isFalse (fun (h : ¬ Dom a x ∧ avoidsAll H x) => hnrest h.2)

/-- The set of surviving vectors in `{0, …, 4}⁶` after receiving "no" to every test in `H`. -/
def survSet (H : List Vec) : Finset Vec :=
  Finset.univ.filter (fun x => avoidsAll H x)

/-- Number of surviving vectors `V(H)` after receiving "no" to every test in `H`. -/
def V (H : List Vec) : Nat :=
  (survSet H).card

lemma card_univ_vec : (Finset.univ : Finset Vec).card = 15625 := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  decide

lemma V_nil : V [] = 15625 := by
  unfold V survSet
  have h : (Finset.univ : Finset Vec).filter (fun x => avoidsAll [] x) = Finset.univ := by
    ext x
    simp [avoidsAll]
  rw [h, card_univ_vec]

lemma V_cons_le (a : Vec) (H : List Vec) : V (a :: H) ≤ V H := by
  unfold V
  apply Finset.card_le_card
  intro x hx
  simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and, avoidsAll] at hx ⊢
  exact hx.2

/-- After history `H`, testing `a` leaves both the "no" child `V (a :: H)` and the "yes" child
`V H - V (a :: H)` of cardinality at most `bound`. -/
def GoodSplit (H : List Vec) (a : Vec) (bound : Nat) : Prop :=
  V (a :: H) ≤ bound ∧ V H - V (a :: H) ≤ bound

/-- One step along the all-no branch of a decision tree. -/
lemma step_no_branch (t : DecisionTree 5 6) (H : List Vec) (k : Nat)
    (ht : ∀ x ∈ survSet H, t.eval x = x)
    (hdepth : t.depth ≤ k + 1)
    (hcard : 1 < V H) :
    ∃ (a : Vec) (t' : DecisionTree 5 6),
      GoodSplit H a (2 ^ k) ∧
      (∀ x ∈ survSet (a :: H), t'.eval x = x) ∧
      t'.depth ≤ k := by
  cases t with
  | leaf ans =>
    have hle := card_le_two_pow_depth (DecisionTree.leaf ans) (survSet H) ht
    simp only [DecisionTree.depth, pow_zero] at hle
    unfold V at hcard
    omega
  | node q y n =>
    simp only [DecisionTree.depth] at hdepth
    have hy_le : y.depth ≤ max y.depth n.depth := Nat.le_max_left _ _
    have hn_le : n.depth ≤ max y.depth n.depth := Nat.le_max_right _ _
    have hy_depth : y.depth ≤ k := by omega
    have hn_depth : n.depth ≤ k := by omega
    have hno : (survSet H).filter (fun x => ¬ Dom q x) = survSet (q :: H) := by
      ext x
      simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and, avoidsAll]
      exact and_comm
    have hsplit : ((survSet H).filter (fun x => Dom q x)).card + V (q :: H) = V H := by
      unfold V
      rw [← hno]
      exact card_filter_add_card_filter_not (survSet H) (fun x => Dom q x)
    have hy_valid : ∀ x ∈ (survSet H).filter (fun x => Dom q x), y.eval x = x := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hev := ht x hx'.1
      simp only [DecisionTree.eval] at hev
      rw [if_pos hx'.2] at hev
      exact hev
    have hn_valid : ∀ x ∈ survSet (q :: H), n.eval x = x := by
      intro x hx
      have hx' : x ∈ survSet H ∧ ¬ Dom q x := by
        rw [← hno] at hx
        exact Finset.mem_filter.mp hx
      have hev := ht x hx'.1
      simp only [DecisionTree.eval] at hev
      rw [if_neg hx'.2] at hev
      exact hev
    have hy_card : ((survSet H).filter (fun x => Dom q x)).card ≤ 2 ^ k :=
      le_trans (card_le_two_pow_depth y _ hy_valid) (Nat.pow_le_pow_right (by omega) hy_depth)
    have hn_card : V (q :: H) ≤ 2 ^ k :=
      le_trans (card_le_two_pow_depth n _ hn_valid) (Nat.pow_le_pow_right (by omega) hn_depth)
    refine ⟨q, n, ⟨hn_card, ?_⟩, hn_valid, hn_depth⟩
    omega

/-- Any valid decision tree of depth `≤ 14` yields 4 all-no thresholds with both children
at step `j ∈ {0, 1, 2, 3}` bounded by `2 ^ (13 - j)`. -/
theorem depth_14_implies_four_good_splits (t : DecisionTree 5 6)
    (hv : t.Valid) (hd : t.depth ≤ 14) :
    ∃ a₀ a₁ a₂ a₃ : Vec,
      GoodSplit [] a₀ 8192 ∧
      GoodSplit [a₀] a₁ 4096 ∧
      GoodSplit [a₁, a₀] a₂ 2048 ∧
      GoodSplit [a₂, a₁, a₀] a₃ 1024 := by
  have ht0 : ∀ x ∈ survSet [], t.eval x = x := fun x _ => hv x
  have hc0 : 1 < V [] := by rw [V_nil]; omega
  obtain ⟨a₀, t₁, hg0, ht1, hd1⟩ := step_no_branch t [] 13 ht0 hd hc0
  have hg0' : GoodSplit [] a₀ 8192 := hg0
  have hc1 : 1 < V [a₀] := by
    have h0 := hg0'.2
    rw [V_nil] at h0
    omega
  obtain ⟨a₁, t₂, hg1, ht2, hd2⟩ := step_no_branch t₁ [a₀] 12 ht1 hd1 hc1
  have hg1' : GoodSplit [a₀] a₁ 4096 := hg1
  have hc2 : 1 < V [a₁, a₀] := by
    have h0 := hg0'.2
    have h1 := hg1'.2
    rw [V_nil] at h0
    omega
  obtain ⟨a₂, t₃, hg2, ht3, hd3⟩ := step_no_branch t₂ [a₁, a₀] 11 ht2 hd2 hc2
  have hg2' : GoodSplit [a₁, a₀] a₂ 2048 := hg2
  have hc3 : 1 < V [a₂, a₁, a₀] := by
    have h0 := hg0'.2
    have h1 := hg1'.2
    have h2 := hg2'.2
    rw [V_nil] at h0
    omega
  obtain ⟨a₃, _t₄, hg3, _ht4, _hd4⟩ := step_no_branch t₃ [a₂, a₁, a₀] 10 ht3 hd3 hc3
  exact ⟨a₀, a₁, a₂, a₃, hg0', hg1', hg2', hg3⟩

/-! ## Section 3: Boxes and Inclusion-Exclusion up to 4 Thresholds -/

/-- Upper box `{ x ∈ {0, …, 4}⁶ | a ≤ x }`. -/
def boxSet (a : Vec) : Finset Vec :=
  Finset.univ.filter (fun x => Dom a x)

/-- Product formula for box cardinality: `∏ l, (5 - a l)`. -/
def boxSize (a : Vec) : Nat :=
  (5 - (a 0).val) * (5 - (a 1).val) * (5 - (a 2).val) *
  (5 - (a 3).val) * (5 - (a 4).val) * (5 - (a 5).val)

/-- Componentwise maximum of two threshold vectors. -/
def supVec (a b : Vec) : Vec :=
  fun i => max (a i) (b i)

lemma val_max_fin5 (a b : Fin 5) : (max a b).val = max a.val b.val := by
  by_cases h : a ≤ b
  · have hv : a.val ≤ b.val := h
    rw [max_eq_right h, max_eq_right hv]
  · have h' : b ≤ a := le_of_not_ge h
    have hv : b.val ≤ a.val := h'
    rw [max_eq_left h', max_eq_left hv]

lemma max_0_val_fin5 (a : Fin 5) : (max (0 : Fin 5) a).val = a.val := by
  rw [val_max_fin5]
  exact max_eq_right (Nat.zero_le a.val)

lemma max_1_val_fin5 (a : Fin 5) : (max (1 : Fin 5) a).val = max 1 a.val := by
  rw [val_max_fin5]
  rfl

lemma max_2_val_fin5 (a : Fin 5) : (max (2 : Fin 5) a).val = max 2 a.val := by
  rw [val_max_fin5]
  rfl

lemma supVec_supVec_right (a b c : Vec) :
    supVec (supVec a c) (supVec b c) = supVec (supVec a b) c := by
  funext i
  apply Fin.ext
  simp only [supVec, val_max_fin5]
  omega

lemma prod_fin6 (f : Fin 6 → Nat) :
    (∏ i : Fin 6, f i) = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := by
  have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [huniv]
  simp
  ring

lemma card_filter_ge_fin5 (d : Fin 5) :
    ((Finset.univ : Finset (Fin 5)).filter (fun v => d ≤ v)).card = 5 - d.val := by
  fin_cases d <;> decide

lemma card_boxSet (a : Vec) : (boxSet a).card = boxSize a := by
  have hEq : boxSet a =
      Fintype.piFinset (fun i : Fin 6 => (Finset.univ : Finset (Fin 5)).filter (fun v => a i ≤ v)) := by
    ext x
    simp [boxSet, Dom, Fintype.mem_piFinset]
  rw [hEq, Fintype.card_piFinset]
  simp_rw [card_filter_ge_fin5]
  exact prod_fin6 (fun i => 5 - (a i).val)

lemma boxSet_inter (a b : Vec) : boxSet a ∩ boxSet b = boxSet (supVec a b) := by
  ext x
  simp only [Finset.mem_inter, boxSet, Finset.mem_filter, Finset.mem_univ, true_and, Dom, supVec]
  constructor
  · rintro ⟨ha, hb⟩ i
    exact max_le (ha i) (hb i)
  · intro h
    exact ⟨fun i => le_trans (le_max_left _ _) (h i), fun i => le_trans (le_max_right _ _) (h i)⟩

lemma card_compl_finset (U : Finset Vec) :
    (Finset.univ.filter (fun x => x ∉ U)).card + U.card = 15625 := by
  have h1 := card_filter_add_card_filter_not (Finset.univ : Finset Vec) (fun x => x ∈ U)
  have h2 : (Finset.univ : Finset Vec).filter (fun x => x ∈ U) = U := by
    ext x
    simp
  rw [h2, card_univ_vec] at h1
  omega

lemma card_union2 (a b : Vec) :
    (boxSet a ∪ boxSet b).card + boxSize (supVec a b) = boxSize a + boxSize b := by
  have h := Finset.card_union_add_card_inter (boxSet a) (boxSet b)
  rw [boxSet_inter, card_boxSet, card_boxSet, card_boxSet] at h
  exact h

lemma card_union3 (a b c : Vec) :
    (boxSet a ∪ boxSet b ∪ boxSet c).card + boxSize (supVec a c) + boxSize (supVec b c) =
    (boxSet a ∪ boxSet b).card + boxSize c + boxSize (supVec (supVec a b) c) := by
  have h1 := Finset.card_union_add_card_inter (boxSet a ∪ boxSet b) (boxSet c)
  have hinter : (boxSet a ∪ boxSet b) ∩ boxSet c = boxSet (supVec a c) ∪ boxSet (supVec b c) := by
    rw [Finset.union_inter_distrib_right, boxSet_inter, boxSet_inter]
  have h2 := card_union2 (supVec a c) (supVec b c)
  rw [supVec_supVec_right] at h2
  rw [hinter, card_boxSet] at h1
  omega

lemma card_union4 (a b c d : Vec) :
    (boxSet a ∪ boxSet b ∪ boxSet c ∪ boxSet d).card
      + boxSize (supVec a d) + boxSize (supVec b d) + boxSize (supVec c d)
      + boxSize (supVec (supVec (supVec a b) c) d) =
    (boxSet a ∪ boxSet b ∪ boxSet c).card + boxSize d
      + boxSize (supVec (supVec a b) d) + boxSize (supVec (supVec a c) d)
      + boxSize (supVec (supVec b c) d) := by
  have h1 := Finset.card_union_add_card_inter (boxSet a ∪ boxSet b ∪ boxSet c) (boxSet d)
  have hinter : (boxSet a ∪ boxSet b ∪ boxSet c) ∩ boxSet d =
      boxSet (supVec a d) ∪ boxSet (supVec b d) ∪ boxSet (supVec c d) := by
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        boxSet_inter, boxSet_inter, boxSet_inter]
  have h2 := card_union3 (supVec a d) (supVec b d) (supVec c d)
  have h3 := card_union2 (supVec a d) (supVec b d)
  simp only [supVec_supVec_right] at h2 h3
  rw [hinter, card_boxSet] at h1
  omega

lemma survSet_1 (a : Vec) :
    survSet [a] = Finset.univ.filter (fun x => x ∉ boxSet a) := by
  ext x
  simp [survSet, avoidsAll, boxSet]

lemma survSet_2 (a b : Vec) :
    survSet [b, a] = Finset.univ.filter (fun x => x ∉ boxSet a ∪ boxSet b) := by
  ext x
  simp only [survSet, avoidsAll, boxSet, Finset.mem_filter, Finset.mem_univ, true_and,
             Finset.mem_union, not_or]
  tauto

lemma survSet_3 (a b c : Vec) :
    survSet [c, b, a] = Finset.univ.filter (fun x => x ∉ boxSet a ∪ boxSet b ∪ boxSet c) := by
  ext x
  simp only [survSet, avoidsAll, boxSet, Finset.mem_filter, Finset.mem_univ, true_and,
             Finset.mem_union, not_or]
  tauto

lemma survSet_4 (a b c d : Vec) :
    survSet [d, c, b, a] =
      Finset.univ.filter (fun x => x ∉ boxSet a ∪ boxSet b ∪ boxSet c ∪ boxSet d) := by
  ext x
  simp only [survSet, avoidsAll, boxSet, Finset.mem_filter, Finset.mem_univ, true_and,
             Finset.mem_union, not_or]
  tauto

/-- 1-box inclusion-exclusion: `V [a] + boxSize a = 15625`. -/
lemma V_ie1 (a : Vec) : V [a] + boxSize a = 15625 := by
  unfold V
  rw [survSet_1, ← card_boxSet a]
  exact card_compl_finset (boxSet a)

/-- 2-box inclusion-exclusion step. -/
lemma V_ie2 (a b : Vec) :
    V [b, a] + boxSize b = V [a] + boxSize (supVec a b) := by
  have h1 : V [a] + (boxSet a).card = 15625 := by
    unfold V; rw [survSet_1]; exact card_compl_finset (boxSet a)
  have h2 : V [b, a] + (boxSet a ∪ boxSet b).card = 15625 := by
    unfold V; rw [survSet_2]; exact card_compl_finset (boxSet a ∪ boxSet b)
  have hu := card_union2 a b
  rw [card_boxSet] at h1
  omega

/-- 3-box inclusion-exclusion step. -/
lemma V_ie3 (a b c : Vec) :
    V [c, b, a] + boxSize c + boxSize (supVec (supVec a b) c) =
    V [b, a] + boxSize (supVec a c) + boxSize (supVec b c) := by
  have h2 : V [b, a] + (boxSet a ∪ boxSet b).card = 15625 := by
    unfold V; rw [survSet_2]; exact card_compl_finset (boxSet a ∪ boxSet b)
  have h3 : V [c, b, a] + (boxSet a ∪ boxSet b ∪ boxSet c).card = 15625 := by
    unfold V; rw [survSet_3]; exact card_compl_finset (boxSet a ∪ boxSet b ∪ boxSet c)
  have hu := card_union3 a b c
  omega

/-- 4-box inclusion-exclusion step. -/
lemma V_ie4 (a b c d : Vec) :
    V [d, c, b, a] + boxSize d
      + boxSize (supVec (supVec a b) d)
      + boxSize (supVec (supVec a c) d)
      + boxSize (supVec (supVec b c) d) =
    V [c, b, a]
      + boxSize (supVec a d)
      + boxSize (supVec b d)
      + boxSize (supVec c d)
      + boxSize (supVec (supVec (supVec a b) c) d) := by
  have h3 : V [c, b, a] + (boxSet a ∪ boxSet b ∪ boxSet c).card = 15625 := by
    unfold V; rw [survSet_3]; exact card_compl_finset (boxSet a ∪ boxSet b ∪ boxSet c)
  have h4 : V [d, c, b, a] + (boxSet a ∪ boxSet b ∪ boxSet c ∪ boxSet d).card = 15625 := by
    unfold V; rw [survSet_4]; exact card_compl_finset (boxSet a ∪ boxSet b ∪ boxSet c ∪ boxSet d)
  have hu := card_union4 a b c d
  omega

lemma delta2_eq (a b : Vec) :
    (V [a] - V [b, a]) + boxSize (supVec a b) = boxSize b := by
  have h1 := V_ie2 a b
  have h2 := V_cons_le b [a]
  omega

lemma delta3_eq (a b c : Vec) :
    (V [b, a] - V [c, b, a]) + boxSize (supVec a c) + boxSize (supVec b c) =
    boxSize c + boxSize (supVec (supVec a b) c) := by
  have h1 := V_ie3 a b c
  have h2 := V_cons_le c [b, a]
  omega

lemma delta4_eq (a b c d : Vec) :
    (V [c, b, a] - V [d, c, b, a])
      + boxSize (supVec a d) + boxSize (supVec b d) + boxSize (supVec c d)
      + boxSize (supVec (supVec (supVec a b) c) d) =
    boxSize d
      + boxSize (supVec (supVec a b) d)
      + boxSize (supVec (supVec a c) d)
      + boxSize (supVec (supVec b c) d) := by
  have h1 := V_ie4 a b c d
  have h2 := V_cons_le d [c, b, a]
  omega

/-! ## Section 4: Coordinate Permutation Invariance and Range Sorting -/

/-- Permute the 6 coordinates of a threshold vector. -/
def permVec (σ : Equiv.Perm (Fin 6)) (a : Vec) : Vec :=
  fun i => a (σ i)

lemma permVec_trans (σ₁ σ₂ : Equiv.Perm (Fin 6)) (a : Vec) :
    permVec (σ₁.trans σ₂) a = permVec σ₁ (permVec σ₂ a) := rfl

lemma dom_permVec_iff (σ : Equiv.Perm (Fin 6)) (a x : Vec) :
    Dom (permVec σ a) x ↔ Dom a (permVec σ.symm x) := by
  constructor
  · intro h j
    have hj := h (σ.symm j)
    unfold permVec at hj ⊢
    simpa only [Equiv.apply_symm_apply] using hj
  · intro h i
    have hi := h (σ i)
    unfold permVec at hi ⊢
    simpa only [Equiv.symm_apply_apply] using hi

lemma avoidsAll_map_perm (σ : Equiv.Perm (Fin 6)) (H : List Vec) (x : Vec) :
    avoidsAll (H.map (permVec σ)) x ↔ avoidsAll H (permVec σ.symm x) := by
  induction H with
  | nil => simp [avoidsAll]
  | cons a t ih =>
    simp only [List.map_cons, avoidsAll, dom_permVec_iff, ih]

/-- Surviving set size `V(H)` is invariant under coordinate permutations. -/
lemma V_map_perm (σ : Equiv.Perm (Fin 6)) (H : List Vec) :
    V (H.map (permVec σ)) = V H := by
  unfold V
  refine Finset.card_bij (fun x _ => permVec σ.symm x) ?_ ?_ ?_
  · intro x hx
    simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (avoidsAll_map_perm σ H x).mp hx
  · intro x₁ _ x₂ _ h
    funext i
    have hi := congr_fun h (σ i)
    unfold permVec at hi
    simpa only [Equiv.symm_apply_apply] using hi
  · intro y hy
    refine ⟨permVec σ y, ?_, ?_⟩
    · simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [avoidsAll_map_perm]
      have heq : permVec σ.symm (permVec σ y) = y := by
        funext i
        simp [permVec]
      rwa [heq]
    · funext i
      simp [permVec]

lemma goodSplit_map_perm (σ : Equiv.Perm (Fin 6)) (H : List Vec) (a : Vec) (b : Nat) :
    GoodSplit H a b → GoodSplit (H.map (permVec σ)) (permVec σ a) b := by
  intro ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [← List.map_cons, V_map_perm]
    exact h1
  · rw [← List.map_cons, V_map_perm, V_map_perm]
    exact h2

/-- Inversion set of `g` restricted to indices in `[lo, hi]`. -/
def invSetRange (lo hi : Nat) (g : Vec) : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter (fun p => lo ≤ p.1.val ∧ p.1.val < p.2.val ∧ p.2.val ≤ hi ∧ g p.2 < g p.1)

/-- Swapping an adjacent inversion in `[lo, hi]` strictly decreases the number of inversions
in `[lo, hi]`. -/
lemma card_invSetRange_swap_lt (lo hi : Nat) (a : Vec) (i j : Fin 6)
    (hlo : lo ≤ i.val) (hj : j.val = i.val + 1) (hhi : j.val ≤ hi) (hinv : a j < a i) :
    (invSetRange lo hi (permVec (Equiv.swap i j) a)).card < (invSetRange lo hi a).card := by
  set τ : Equiv.Perm (Fin 6) := Equiv.swap i j
  set g : Vec := permVec τ a
  let φ : Fin 6 × Fin 6 → Fin 6 × Fin 6 := fun p => (τ p.1, τ p.2)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ h
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext (τ.injective h.1) (τ.injective h.2)
  have hsub : (invSetRange lo hi g).image φ ⊆ invSetRange lo hi a := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨u, v⟩, hp, rfl⟩
    simp only [invSetRange, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hlu, huv, hvh, hgv⟩
    have hgt : a (τ v) < a (τ u) := hgv
    have hτi : τ i = j := Equiv.swap_apply_left i j
    have hτj : τ j = i := Equiv.swap_apply_right i j
    have hord : lo ≤ (τ u).val ∧ (τ u).val < (τ v).val ∧ (τ v).val ≤ hi := by
      by_cases hu1 : u = i
      · by_cases hv2 : v = j
        · rw [hu1, hv2, hτi, hτj] at hgt
          have h1 : (a j).val < (a i).val := hinv
          have h2 : (a i).val < (a j).val := hgt
          omega
        · have hv1 : v ≠ i := by intro h; rw [hu1, h] at huv; omega
          have hτv : τ v = v := Equiv.swap_apply_of_ne_of_ne hv1 hv2
          have hvne : v.val ≠ j.val := fun h => hv2 (Fin.ext h)
          have hu_val : u.val = i.val := congrArg Fin.val hu1
          rw [hu1, hτi, hτv]
          omega
      · by_cases hu2 : u = j
        · have hv1 : v ≠ i := by intro h; rw [hu2, h] at huv; omega
          have hv2 : v ≠ j := by intro h; rw [hu2, h] at huv; omega
          have hτv : τ v = v := Equiv.swap_apply_of_ne_of_ne hv1 hv2
          have hu_val : u.val = j.val := congrArg Fin.val hu2
          rw [hu2, hτj, hτv]
          omega
        · have hτu : τ u = u := Equiv.swap_apply_of_ne_of_ne hu1 hu2
          by_cases hv1 : v = i
          · have hv_val : v.val = i.val := congrArg Fin.val hv1
            rw [hv1, hτu, hτi]
            omega
          · by_cases hv2 : v = j
            · have hune : u.val ≠ i.val := fun h => hu1 (Fin.ext h)
              have hv_val : v.val = j.val := congrArg Fin.val hv2
              rw [hv2, hτu, hτj]
              omega
            · have hτv : τ v = v := Equiv.swap_apply_of_ne_of_ne hv1 hv2
              rw [hτu, hτv]
              omega
    exact ⟨hord.1, hord.2.1, hord.2.2, hgt⟩
  have hij_mem : (i, j) ∈ invSetRange lo hi a := by
    simp only [invSetRange, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hlo, by omega, hhi, hinv⟩
  have hij_not_mem : (i, j) ∉ (invSetRange lo hi g).image φ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨u, v⟩, hp, hpeq⟩
    simp only [φ, Prod.mk.injEq] at hpeq
    have hu : u = j := τ.injective (hpeq.1.trans (Equiv.swap_apply_right i j).symm)
    have hv : v = i := τ.injective (hpeq.2.trans (Equiv.swap_apply_left i j).symm)
    simp only [invSetRange, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    subst hu
    subst hv
    omega
  have hssub : (invSetRange lo hi g).image φ ⊂ invSetRange lo hi a :=
    ⟨hsub, fun h => hij_not_mem (h hij_mem)⟩
  rw [← Finset.card_image_of_injective (invSetRange lo hi g) hφ_inj]
  exact Finset.card_lt_card hssub

/-- If a vector has no adjacent inversion in `[lo, hi]`, it is nondecreasing on `[lo, hi]`. -/
lemma mono_range_of_no_adj_inv (lo hi : Nat) (a : Vec)
    (hadj : ∀ i j : Fin 6, lo ≤ i.val → j.val = i.val + 1 → j.val ≤ hi → a i ≤ a j) :
    ∀ u v : Fin 6, lo ≤ u.val → u.val ≤ v.val → v.val ≤ hi → a u ≤ a v := by
  have hstep : ∀ d : Nat, ∀ u v : Fin 6,
      lo ≤ u.val → v.val = u.val + d → v.val ≤ hi → a u ≤ a v := by
    intro d
    induction d with
    | zero =>
      intro u v _ hvu _
      have heq : u = v := Fin.ext (by omega)
      subst heq
      exact le_refl _
    | succ d ih =>
      intro u v hlo hvu hhi
      let w : Fin 6 := ⟨u.val + d, by omega⟩
      have hw : w.val = u.val + d := rfl
      have huw : a u ≤ a w := ih u w hlo hw (by omega)
      have hwv : a w ≤ a v := hadj w v (by omega) (by omega) hhi
      exact le_trans huw hwv
  intro u v hlo huv hhi
  exact hstep (v.val - u.val) u v hlo (by omega) hhi

/-- Any vector `a : Vec` can be sorted nondecreasingly on a contiguous range `[lo, hi]`
by a permutation fixing every index outside `[lo, hi]`. -/
lemma exists_perm_sort_range (lo hi : Nat) (a : Vec) :
    ∃ σ : Equiv.Perm (Fin 6),
      (∀ k : Fin 6, k.val < lo ∨ hi < k.val → σ k = k) ∧
      (∀ u v : Fin 6, lo ≤ u.val → u.val ≤ v.val → v.val ≤ hi →
        permVec σ a u ≤ permVec σ a v) := by
  refine Nat.strongRecOn
    (motive := fun n => ∀ b : Vec, (invSetRange lo hi b).card = n →
      ∃ σ : Equiv.Perm (Fin 6),
        (∀ k : Fin 6, k.val < lo ∨ hi < k.val → σ k = k) ∧
        (∀ u v : Fin 6, lo ≤ u.val → u.val ≤ v.val → v.val ≤ hi →
          permVec σ b u ≤ permVec σ b v))
    (invSetRange lo hi a).card ?_ a rfl
  intro n ih b hb
  by_cases hadj : ∀ i j : Fin 6, lo ≤ i.val → j.val = i.val + 1 → j.val ≤ hi → b i ≤ b j
  · refine ⟨Equiv.refl (Fin 6), fun _ _ => rfl, ?_⟩
    exact mono_range_of_no_adj_inv lo hi b hadj
  · push Not at hadj
    rcases hadj with ⟨i, j, hlo, hj, hhi, hinv⟩
    let τ : Equiv.Perm (Fin 6) := Equiv.swap i j
    have hlt : (invSetRange lo hi (permVec τ b)).card < n := by
      rw [← hb]
      exact card_invSetRange_swap_lt lo hi b i j hlo hj hhi hinv
    obtain ⟨σ', hfix', hmono'⟩ := ih _ hlt (permVec τ b) rfl
    refine ⟨σ'.trans τ, ?_, ?_⟩
    · intro k hk
      simp only [Equiv.trans_apply]
      rw [hfix' k hk]
      have hki : k ≠ i := fun h => by subst h; omega
      have hkj : k ≠ j := fun h => by subst h; omega
      exact Equiv.swap_apply_of_ne_of_ne hki hkj
    · intro u v hlu huv hvh
      exact hmono' u v hlu huv hvh

/-- A permutation fixing all indices outside `[lo, hi]` maps `[lo, hi]` into `[lo, hi]`. -/
lemma perm_maps_range (σ : Equiv.Perm (Fin 6)) (lo hi : Nat)
    (hfix : ∀ k : Fin 6, k.val < lo ∨ hi < k.val → σ k = k)
    (k : Fin 6) (hk : lo ≤ k.val ∧ k.val ≤ hi) :
    lo ≤ (σ k).val ∧ (σ k).val ≤ hi := by
  by_contra h
  have hout : (σ k).val < lo ∨ hi < (σ k).val := by omega
  have heq : σ (σ k) = σ k := hfix (σ k) hout
  have hkk : σ k = k := σ.injective heq
  rw [hkk] at hout
  omega

/-- A permutation fixing all indices outside `[lo, hi]` leaves invariant any vector that is
constant on `[lo, hi]`. -/
lemma permVec_eq_of_const_on_range (σ : Equiv.Perm (Fin 6)) (lo hi : Nat)
    (hfix : ∀ k : Fin 6, k.val < lo ∨ hi < k.val → σ k = k)
    (v : Vec) (c : Fin 5) (hconst : ∀ k : Fin 6, lo ≤ k.val ∧ k.val ≤ hi → v k = c) :
    permVec σ v = v := by
  funext k
  unfold permVec
  by_cases hk : lo ≤ k.val ∧ k.val ≤ hi
  · have hsk := perm_maps_range σ lo hi hfix k hk
    rw [hconst (σ k) hsk, hconst k hk]
  · have hout : k.val < lo ∨ hi < k.val := by omega
    rw [hfix k hout]

/-! ## Section 5: Concrete Threshold Vectors and Factorized Arithmetic Certificates -/

/-- Construct a 6-coordinate vector from its 6 base-5 digits. -/
def mkVec (x0 x1 x2 x3 x4 x5 : Fin 5) : Vec := fun i =>
  match i.val with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | _ => x5

@[simp] lemma mkVec_0 (x0 x1 x2 x3 x4 x5 : Fin 5) : mkVec x0 x1 x2 x3 x4 x5 0 = x0 := rfl
@[simp] lemma mkVec_1 (x0 x1 x2 x3 x4 x5 : Fin 5) : mkVec x0 x1 x2 x3 x4 x5 1 = x1 := rfl
@[simp] lemma mkVec_2 (x0 x1 x2 x3 x4 x5 : Fin 5) : mkVec x0 x1 x2 x3 x4 x5 2 = x2 := rfl
@[simp] lemma mkVec_3 (x0 x1 x2 x3 x4 x5 : Fin 5) : mkVec x0 x1 x2 x3 x4 x5 3 = x3 := rfl
@[simp] lemma mkVec_4 (x0 x1 x2 x3 x4 x5 : Fin 5) : mkVec x0 x1 x2 x3 x4 x5 4 = x4 := rfl
@[simp] lemma mkVec_5 (x0 x1 x2 x3 x4 x5 : Fin 5) : mkVec x0 x1 x2 x3 x4 x5 5 = x5 := rfl

lemma mkVec_eq_self (a : Vec) : mkVec (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = a := by
  funext i
  fin_cases i <;> rfl

-- Canonical threshold vectors appearing in Table 1 and their pairwise/triple joins
def v_000012 : Vec := mkVec 0 0 0 0 1 2
def v_000111 : Vec := mkVec 0 0 0 1 1 1
def v_001001 : Vec := mkVec 0 0 1 0 0 1
def v_012000 : Vec := mkVec 0 1 2 0 0 0
def v_111000 : Vec := mkVec 1 1 1 0 0 0
def v_000110 : Vec := mkVec 0 0 0 1 1 0
def v_001010 : Vec := mkVec 0 0 1 0 1 0
def v_011000 : Vec := mkVec 0 1 1 0 0 0
def v_101000 : Vec := mkVec 1 0 1 0 0 0
def v_110000 : Vec := mkVec 1 1 0 0 0 0
def v_001111 : Vec := mkVec 0 0 1 1 1 1
def v_012111 : Vec := mkVec 0 1 2 1 1 1
def v_111111 : Vec := mkVec 1 1 1 1 1 1
def v_001011 : Vec := mkVec 0 0 1 0 1 1
def v_011111 : Vec := mkVec 0 1 1 1 1 1
def v_011001 : Vec := mkVec 0 1 1 0 0 1
def v_101111 : Vec := mkVec 1 0 1 1 1 1
def v_110111 : Vec := mkVec 1 1 0 1 1 1
def v_112000 : Vec := mkVec 1 1 2 0 0 0
def v_112111 : Vec := mkVec 1 1 2 1 1 1

lemma sup_000111_001001 : supVec v_000111 v_001001 = v_001111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_000111_012000 : supVec v_000111 v_012000 = v_012111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_000111_111000 : supVec v_000111 v_111000 = v_111111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_001001_000110 : supVec v_001001 v_000110 = v_001111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_000111_001010 : supVec v_000111 v_001010 = v_001111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_001001_001010 : supVec v_001001 v_001010 = v_001011 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_001111_001010 : supVec v_001111 v_001010 = v_001111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_000111_011000 : supVec v_000111 v_011000 = v_011111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_001001_011000 : supVec v_001001 v_011000 = v_011001 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_001111_011000 : supVec v_001111 v_011000 = v_011111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_000111_101000 : supVec v_000111 v_101000 = v_101111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_012000_101000 : supVec v_012000 v_101000 = v_112000 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_012111_101000 : supVec v_012111 v_101000 = v_112111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_000111_110000 : supVec v_000111 v_110000 = v_110111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_012000_110000 : supVec v_012000 v_110000 = v_112000 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

lemma sup_012111_110000 : supVec v_012111 v_110000 = v_112111 := by
  funext i; apply Fin.ext; rw [supVec, val_max_fin5]; fin_cases i <;> decide

-- Helper arithmetic functions and small value tables
def prod2 (a b : Fin 5) : Nat := (5 - a.val) * (5 - b.val)
def prod3 (a b c : Fin 5) : Nat := (5 - a.val) * (5 - b.val) * (5 - c.val)
def diff2 (a b : Fin 5) : Nat := (5 - a.val) * (5 - b.val) - (5 - max 1 a.val) * (5 - max 1 b.val)
def diff3 (a b c : Fin 5) : Nat :=
  (5 - a.val) * (5 - b.val) * (5 - c.val) -
  (5 - max 1 a.val) * (5 - max 1 b.val) * (5 - max 1 c.val)
def F1A (u v : Fin 5) : Nat :=
  (5 - u.val) * (5 - v.val) - (5 - max 1 u.val) * (5 - max 2 v.val)
def G2A0 (c2 c3 c4 : Fin 5) : Nat :=
  prod3 c2 c3 c4 + 4 * ((5 - c2.val) - (5 - max 1 c2.val)) * diff2 c3 c4

def L21 (c0 c1 c2 : Fin 5) : Nat :=
  ((5 - c0.val) * (5 - c1.val) * (5 - c2.val) +
   (5 - max 1 c0.val) * (5 - max 1 c1.val) * (5 - max 2 c2.val)) -
  ((5 - c0.val) * (5 - max 1 c1.val) * (5 - max 2 c2.val) +
   (5 - max 1 c0.val) * (5 - c1.val) * (5 - max 1 c2.val))

def L22 (c0 c1 c2 : Fin 5) : Nat :=
  ((5 - c0.val) * (5 - c1.val) * (5 - c2.val) +
   (5 - max 1 c0.val) * (5 - max 1 c1.val) * (5 - max 2 c2.val)) -
  ((5 - c0.val) * (5 - max 1 c1.val) * (5 - max 2 c2.val) +
   (5 - max 1 c0.val) * (5 - max 1 c1.val) * (5 - c2.val))

def S1 : List Nat := [1, 2, 3, 4, 5]
def S2 : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 25]
def S3 : List Nat :=
  [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24,
   25, 27, 30, 32, 36, 40, 45, 48, 50, 60, 64, 75, 80, 100, 125]
def D2 : List Nat := [0, 1, 2, 3, 4, 9]
def D3 : List Nat := [0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 27, 36, 61]
def F1A_vals : List Nat := [0, 1, 2, 3, 4, 6, 8, 13]

lemma mem_S1 : ∀ a : Fin 5, 5 - a.val ∈ S1 := by decide
lemma mem_S2 : ∀ a b : Fin 5, prod2 a b ∈ S2 := by decide
lemma mem_S3_aux : ∀ x ∈ S2, ∀ c : Fin 5, x * (5 - c.val) ∈ S3 := by decide
lemma mem_S3 (a b c : Fin 5) : prod3 a b c ∈ S3 := mem_S3_aux (prod2 a b) (mem_S2 a b) c
lemma mem_D2 : ∀ a b : Fin 5, diff2 a b ∈ D2 := by decide
lemma mem_D3 : ∀ a b c : Fin 5, diff3 a b c ∈ D3 := by decide
lemma mem_F1A : ∀ u v : Fin 5, F1A u v ∈ F1A_vals := by decide

lemma diff2_le : ∀ a b : Fin 5,
    (5 - max 1 a.val) * (5 - max 1 b.val) ≤ (5 - a.val) * (5 - b.val) := by decide
lemma diff3_le : ∀ a b c : Fin 5,
    (5 - max 1 a.val) * (5 - max 1 b.val) * (5 - max 1 c.val) ≤
    (5 - a.val) * (5 - b.val) * (5 - c.val) := by decide
lemma F1A_le : ∀ u v : Fin 5,
    (5 - max 1 u.val) * (5 - max 2 v.val) ≤ (5 - u.val) * (5 - v.val) := by decide

lemma L21_le : ∀ c0 c1 c2 : Fin 5,
    (5 - c0.val) * (5 - max 1 c1.val) * (5 - max 2 c2.val) +
    (5 - max 1 c0.val) * (5 - c1.val) * (5 - max 1 c2.val) ≤
    (5 - c0.val) * (5 - c1.val) * (5 - c2.val) +
    (5 - max 1 c0.val) * (5 - max 1 c1.val) * (5 - max 2 c2.val) := by decide

lemma L22_le : ∀ c0 c1 c2 : Fin 5,
    (5 - c0.val) * (5 - max 1 c1.val) * (5 - max 2 c2.val) +
    (5 - max 1 c0.val) * (5 - max 1 c1.val) * (5 - c2.val) ≤
    (5 - c0.val) * (5 - c1.val) * (5 - c2.val) +
    (5 - max 1 c0.val) * (5 - max 1 c1.val) * (5 - max 2 c2.val) := by decide

lemma mul6_le {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Nat}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) :
    a0 * a1 * a2 * a3 * a4 * a5 ≤ b0 * b1 * b2 * b3 * b4 * b5 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3) h4) h5

/-! ## Section 6: Step 0 Classification (First Row of Table 1) -/

lemma step0_tail : ∀ d3 d4 d5 : Fin 5, d3 ≤ d4 → d4 ≤ d5 →
    7433 ≤ 125 * (5 - d3.val) * (5 - d4.val) * (5 - d5.val) →
    125 * (5 - d3.val) * (5 - d4.val) * (5 - d5.val) ≤ 8192 →
    (d3 = 0 ∧ d4 = 1 ∧ d5 = 2) ∨ (d3 = 1 ∧ d4 = 1 ∧ d5 = 1) := by
  decide

/-- Up to coordinate permutation, the only permissible first thresholds are `000012` and `000111`. -/
lemma step0_classify (a₀ : Vec) (hg : GoodSplit [] a₀ 8192) :
    ∃ σ : Equiv.Perm (Fin 6), permVec σ a₀ = v_000012 ∨ permVec σ a₀ = v_000111 := by
  obtain ⟨σ, _, hmono⟩ := exists_perm_sort_range 0 5 a₀
  refine ⟨σ, ?_⟩
  set b : Vec := permVec σ a₀
  have hgb : GoodSplit [] b 8192 := by
    simpa only [List.map_nil] using goodSplit_map_perm σ [] a₀ 8192 hg
  have hie := V_ie1 b
  have hlo : 7433 ≤ boxSize b := by
    have h1 := hgb.1
    omega
  have hhi : boxSize b ≤ 8192 := by
    have h2 := hgb.2
    rw [V_nil] at h2
    omega
  have hb01 : b 0 ≤ b 1 := hmono 0 1 (by omega) (by omega) (by omega)
  have hb12 : b 1 ≤ b 2 := hmono 1 2 (by omega) (by omega) (by omega)
  have hb23 : b 2 ≤ b 3 := hmono 2 3 (by omega) (by omega) (by omega)
  have hb34 : b 3 ≤ b 4 := hmono 3 4 (by omega) (by omega) (by omega)
  have hb45 : b 4 ≤ b 5 := hmono 4 5 (by omega) (by omega) (by omega)
  have hb2_zero : (b 2).val = 0 := by
    by_contra hne
    have hge2 : 1 ≤ (b 2).val := by omega
    have hge3 : 1 ≤ (b 3).val := le_trans hge2 hb23
    have hge4 : 1 ≤ (b 4).val := le_trans hge3 hb34
    have hge5 : 1 ≤ (b 5).val := le_trans hge4 hb45
    have hle : boxSize b ≤ 5 * 5 * 4 * 4 * 4 * 4 := by
      unfold boxSize
      exact mul6_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have h0 : b 0 = 0 := Fin.ext (by have : (b 0).val ≤ (b 2).val := le_trans hb01 hb12; omega)
  have h1 : b 1 = 0 := Fin.ext (by have : (b 1).val ≤ (b 2).val := hb12; omega)
  have h2 : b 2 = 0 := Fin.ext hb2_zero
  have hbox : boxSize b = 125 * (5 - (b 3).val) * (5 - (b 4).val) * (5 - (b 5).val) := by
    unfold boxSize
    rw [h0, h1, h2]
    rfl
  rw [hbox] at hlo hhi
  rcases step0_tail (b 3) (b 4) (b 5) hb34 hb45 hlo hhi with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
  · left
    funext i
    fin_cases i <;> simp [v_000012, h0, h1, h2, h3, h4, h5]
  · right
    funext i
    fin_cases i <;> simp [v_000111, h0, h1, h2, h3, h4, h5]

/-! ## Section 7: Step 1 Classification (Rows 2–3 of Table 1) -/

lemma V_000012 : V [v_000012] = 8125 := by
  have h := V_ie1 v_000012
  have hb : boxSize v_000012 = 7500 := by decide
  omega

lemma V_000111 : V [v_000111] = 7625 := by
  have h := V_ie1 v_000111
  have hb : boxSize v_000111 = 8000 := by decide
  omega

lemma F1A_cases : ∀ u v : Fin 5, F1A u v ≤ 6 ∨ F1A u v = 8 ∨ F1A u v = 13 := by decide
lemma S2_prod4_props : ∀ x ∈ S2, ∀ y ∈ S2,
    (x * y ≤ 500 ∨ x * y = 625) ∧ ¬ (310 ≤ x * y ∧ x * y ≤ 315) := by decide

/-- History `000012` has no permissible second threshold (`V = 8125`). -/
lemma step1A_none (a₁ : Vec) : ¬ GoodSplit [v_000012] a₁ 4096 := by
  intro hg
  have hΔ := delta2_eq v_000012 a₁
  set P₀ : Nat := prod2 (a₁ 0) (a₁ 1) * prod2 (a₁ 2) (a₁ 3)
  have hbox1 : boxSize a₁ = P₀ * ((5 - (a₁ 4).val) * (5 - (a₁ 5).val)) := by
    unfold boxSize P₀
    simp only [prod2]
    ring
  have hbox2 : boxSize (supVec v_000012 a₁) =
      P₀ * ((5 - max 1 (a₁ 4).val) * (5 - max 2 (a₁ 5).val)) := by
    unfold boxSize supVec P₀
    simp only [prod2, v_000012, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5, max_2_val_fin5]
    ring
  have hF : F1A (a₁ 4) (a₁ 5) + (5 - max 1 (a₁ 4).val) * (5 - max 2 (a₁ 5).val) =
      (5 - (a₁ 4).val) * (5 - (a₁ 5).val) :=
    Nat.sub_add_cancel (F1A_le (a₁ 4) (a₁ 5))
  have hmul : P₀ * F1A (a₁ 4) (a₁ 5) + boxSize (supVec v_000012 a₁) = boxSize a₁ := by
    rw [hbox1, hbox2, ← Nat.mul_add, hF]
  have hΔeq : V [v_000012] - V [a₁, v_000012] = P₀ * F1A (a₁ 4) (a₁ 5) := by omega
  have hlo : 4029 ≤ P₀ * F1A (a₁ 4) (a₁ 5) := by
    have h1 := hg.1
    rw [V_000012] at hΔeq
    omega
  have hhi : P₀ * F1A (a₁ 4) (a₁ 5) ≤ 4096 := by
    rw [← hΔeq]
    exact hg.2
  have hP := S2_prod4_props (prod2 (a₁ 0) (a₁ 1)) (mem_S2 _ _) (prod2 (a₁ 2) (a₁ 3)) (mem_S2 _ _)
  rcases F1A_cases (a₁ 4) (a₁ 5) with hf | hf | hf
  · have hPle : P₀ ≤ 625 := by omega
    have hbound : P₀ * F1A (a₁ 4) (a₁ 5) ≤ 625 * 6 := Nat.mul_le_mul hPle hf
    omega
  · rw [hf] at hlo hhi
    omega
  · rw [hf] at hlo hhi
    omega

lemma step1B_pairs : ∀ p ∈ S3, ∀ d ∈ D3, 3529 ≤ p * d → p * d ≤ 4096 →
    (p = 100 ∧ d = 36) ∨ (p = 60 ∧ d = 61) ∨ (p = 64 ∧ d = 61) := by decide

lemma prod3_eq_100 : ∀ x y z : Fin 5, x ≤ y → y ≤ z → prod3 x y z = 100 →
    x = 0 ∧ y = 0 ∧ z = 1 := by decide
lemma prod3_eq_60 : ∀ x y z : Fin 5, x ≤ y → y ≤ z → prod3 x y z = 60 →
    x = 0 ∧ y = 1 ∧ z = 2 := by decide
lemma prod3_eq_64 : ∀ x y z : Fin 5, x ≤ y → y ≤ z → prod3 x y z = 64 →
    x = 1 ∧ y = 1 ∧ z = 1 := by decide
lemma diff3_eq_36 : ∀ x y z : Fin 5, x ≤ y → y ≤ z → diff3 x y z = 36 →
    x = 0 ∧ y = 0 ∧ z = 1 := by decide
lemma diff3_eq_61 : ∀ x y z : Fin 5, diff3 x y z = 61 →
    x = 0 ∧ y = 0 ∧ z = 0 := by decide

/-- After `000111`, up to a coordinate permutation fixing `000111`, the only permissible second
thresholds are `001001`, `012000`, and `111000`. -/
lemma step1B_classify (a₁ : Vec) (hg : GoodSplit [v_000111] a₁ 4096) :
    ∃ σ : Equiv.Perm (Fin 6),
      permVec σ v_000111 = v_000111 ∧
      (permVec σ a₁ = v_001001 ∨ permVec σ a₁ = v_012000 ∨ permVec σ a₁ = v_111000) := by
  obtain ⟨σ₁, hfix₁, hmono₁⟩ := exists_perm_sort_range 0 2 a₁
  obtain ⟨σ₂, hfix₂, hmono₂⟩ := exists_perm_sort_range 3 5 (permVec σ₁ a₁)
  let σ : Equiv.Perm (Fin 6) := σ₂.trans σ₁
  have hv₁ : permVec σ₁ v_000111 = v_000111 :=
    permVec_eq_of_const_on_range σ₁ 0 2 hfix₁ v_000111 0 (by decide)
  have hv₂ : permVec σ₂ v_000111 = v_000111 :=
    permVec_eq_of_const_on_range σ₂ 3 5 hfix₂ v_000111 1 (by decide)
  have hv : permVec σ v_000111 = v_000111 := by
    rw [permVec_trans, hv₁, hv₂]
  refine ⟨σ, hv, ?_⟩
  set b : Vec := permVec σ a₁
  have hgb : GoodSplit [v_000111] b 4096 := by
    have h := goodSplit_map_perm σ [v_000111] a₁ 4096 hg
    simpa only [List.map_cons, List.map_nil, hv] using h
  have hb01 : b 0 ≤ b 1 := by
    have h0 : σ₂ 0 = 0 := hfix₂ 0 (by omega)
    have h1 : σ₂ 1 = 1 := hfix₂ 1 (by omega)
    change permVec σ₁ a₁ (σ₂ 0) ≤ permVec σ₁ a₁ (σ₂ 1)
    rw [h0, h1]
    exact hmono₁ 0 1 (by omega) (by omega) (by omega)
  have hb12 : b 1 ≤ b 2 := by
    have h1 : σ₂ 1 = 1 := hfix₂ 1 (by omega)
    have h2 : σ₂ 2 = 2 := hfix₂ 2 (by omega)
    change permVec σ₁ a₁ (σ₂ 1) ≤ permVec σ₁ a₁ (σ₂ 2)
    rw [h1, h2]
    exact hmono₁ 1 2 (by omega) (by omega) (by omega)
  have hb34 : b 3 ≤ b 4 := hmono₂ 3 4 (by omega) (by omega) (by omega)
  have hb45 : b 4 ≤ b 5 := hmono₂ 4 5 (by omega) (by omega) (by omega)
  have hΔ := delta2_eq v_000111 b
  have hbox1 : boxSize b = prod3 (b 0) (b 1) (b 2) * prod3 (b 3) (b 4) (b 5) := by
    unfold boxSize prod3
    ring
  have hbox2 : boxSize (supVec v_000111 b) =
      prod3 (b 0) (b 1) (b 2) *
      ((5 - max 1 (b 3).val) * (5 - max 1 (b 4).val) * (5 - max 1 (b 5).val)) := by
    unfold boxSize supVec prod3
    simp only [v_000111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hd3 : diff3 (b 3) (b 4) (b 5) +
      (5 - max 1 (b 3).val) * (5 - max 1 (b 4).val) * (5 - max 1 (b 5).val) =
      prod3 (b 3) (b 4) (b 5) :=
    Nat.sub_add_cancel (diff3_le (b 3) (b 4) (b 5))
  have hmul : prod3 (b 0) (b 1) (b 2) * diff3 (b 3) (b 4) (b 5) + boxSize (supVec v_000111 b) =
      boxSize b := by
    rw [hbox1, hbox2, ← Nat.mul_add, hd3]
  have hΔeq : V [v_000111] - V [b, v_000111] = prod3 (b 0) (b 1) (b 2) * diff3 (b 3) (b 4) (b 5) := by
    omega
  have hlo : 3529 ≤ prod3 (b 0) (b 1) (b 2) * diff3 (b 3) (b 4) (b 5) := by
    have h1 := hgb.1
    rw [V_000111] at hΔeq
    omega
  have hhi : prod3 (b 0) (b 1) (b 2) * diff3 (b 3) (b 4) (b 5) ≤ 4096 := by
    rw [← hΔeq]
    exact hgb.2
  rcases step1B_pairs _ (mem_S3 (b 0) (b 1) (b 2)) _ (mem_D3 (b 3) (b 4) (b 5)) hlo hhi with
    ⟨hp, hd⟩ | ⟨hp, hd⟩ | ⟨hp, hd⟩
  · left
    obtain ⟨h0, h1, h2⟩ := prod3_eq_100 (b 0) (b 1) (b 2) hb01 hb12 hp
    obtain ⟨h3, h4, h5⟩ := diff3_eq_36 (b 3) (b 4) (b 5) hb34 hb45 hd
    funext i; fin_cases i <;> simp [v_001001, h0, h1, h2, h3, h4, h5]
  · right; left
    obtain ⟨h0, h1, h2⟩ := prod3_eq_60 (b 0) (b 1) (b 2) hb01 hb12 hp
    obtain ⟨h3, h4, h5⟩ := diff3_eq_61 (b 3) (b 4) (b 5) hd
    funext i; fin_cases i <;> simp [v_012000, h0, h1, h2, h3, h4, h5]
  · right; right
    obtain ⟨h0, h1, h2⟩ := prod3_eq_64 (b 0) (b 1) (b 2) hb01 hb12 hp
    obtain ⟨h3, h4, h5⟩ := diff3_eq_61 (b 3) (b 4) (b 5) hd
    funext i; fin_cases i <;> simp [v_111000, h0, h1, h2, h3, h4, h5]

/-! ## Section 8: Step 2 Classification (Rows 4–6 of Table 1) -/

lemma V_000111_001001 : V [v_001001, v_000111] = 4025 := by
  have h := V_ie2 v_000111 v_001001
  rw [V_000111, sup_000111_001001] at h
  have hb1 : boxSize v_001001 = 10000 := by decide
  have hb2 : boxSize v_001111 = 6400 := by decide
  omega

lemma V_000111_012000 : V [v_012000, v_000111] = 3965 := by
  have h := V_ie2 v_000111 v_012000
  rw [V_000111, sup_000111_012000] at h
  have hb1 : boxSize v_012000 = 7500 := by decide
  have hb2 : boxSize v_012111 = 3840 := by decide
  omega

lemma V_000111_111000 : V [v_111000, v_000111] = 3721 := by
  have h := V_ie2 v_000111 v_111000
  rw [V_000111, sup_000111_111000] at h
  have hb1 : boxSize v_111000 = 8000 := by decide
  have hb2 : boxSize v_111111 = 4096 := by decide
  omega

lemma step2C_none_pairs : ∀ d₁ ∈ D3, ∀ d₂ ∈ D3,
    ¬ (1673 ≤ d₁ * d₂ ∧ d₁ * d₂ ≤ 2048) := by decide

/-- History `000111, 111000` has no permissible third threshold (`V = 3721`). -/
lemma step2C_none (a₂ : Vec) : ¬ GoodSplit [v_111000, v_000111] a₂ 2048 := by
  intro hg
  have hΔ := delta3_eq v_000111 v_111000 a₂
  rw [sup_000111_111000] at hΔ
  set Δ : Nat := V [v_111000, v_000111] - V [a₂, v_111000, v_000111]
  set P : Nat := prod3 (a₂ 0) (a₂ 1) (a₂ 2)
  set P' : Nat := (5 - max 1 (a₂ 0).val) * (5 - max 1 (a₂ 1).val) * (5 - max 1 (a₂ 2).val)
  set Q : Nat := prod3 (a₂ 3) (a₂ 4) (a₂ 5)
  set Q' : Nat := (5 - max 1 (a₂ 3).val) * (5 - max 1 (a₂ 4).val) * (5 - max 1 (a₂ 5).val)
  have hB0 : boxSize a₂ = P * Q := by
    unfold boxSize P Q
    simp only [prod3]
    ring
  have hB1 : boxSize (supVec v_000111 a₂) = P * Q' := by
    unfold boxSize supVec P Q'
    simp only [prod3, v_000111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB2 : boxSize (supVec v_111000 a₂) = P' * Q := by
    unfold boxSize supVec P' Q
    simp only [prod3, v_111000, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB12 : boxSize (supVec v_111111 a₂) = P' * Q' := by
    unfold boxSize supVec P' Q'
    simp only [v_111111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5, max_1_val_fin5]
    ring
  have hP : diff3 (a₂ 0) (a₂ 1) (a₂ 2) + P' = P := Nat.sub_add_cancel (diff3_le _ _ _)
  have hQ : diff3 (a₂ 3) (a₂ 4) (a₂ 5) + Q' = Q := Nat.sub_add_cancel (diff3_le _ _ _)
  have hΔz : (Δ : Int) + boxSize (supVec v_000111 a₂) + boxSize (supVec v_111000 a₂) =
      boxSize a₂ + boxSize (supVec v_111111 a₂) := by exact_mod_cast hΔ
  have hPz : (diff3 (a₂ 0) (a₂ 1) (a₂ 2) : Int) + P' = P := by exact_mod_cast hP
  have hQz : (diff3 (a₂ 3) (a₂ 4) (a₂ 5) : Int) + Q' = Q := by exact_mod_cast hQ
  have hΔ' : (Δ : Int) = (boxSize a₂ : Int) + boxSize (supVec v_111111 a₂)
      - boxSize (supVec v_000111 a₂) - boxSize (supVec v_111000 a₂) := by omega
  have hP' : (diff3 (a₂ 0) (a₂ 1) (a₂ 2) : Int) = (P : Int) - P' := by omega
  have hQ' : (diff3 (a₂ 3) (a₂ 4) (a₂ 5) : Int) = (Q : Int) - Q' := by omega
  have hEq : (Δ : Int) = ((diff3 (a₂ 0) (a₂ 1) (a₂ 2) * diff3 (a₂ 3) (a₂ 4) (a₂ 5) : Nat) : Int) := by
    rw [Nat.cast_mul, hΔ', hP', hQ', hB0, hB1, hB2, hB12]
    push_cast
    ring
  have hΔeq : Δ = diff3 (a₂ 0) (a₂ 1) (a₂ 2) * diff3 (a₂ 3) (a₂ 4) (a₂ 5) := by exact_mod_cast hEq
  have hlo : 1673 ≤ Δ := by
    have h1 := hg.1
    have hV := V_000111_111000
    omega
  have hhi : Δ ≤ 2048 := hg.2
  rw [hΔeq] at hlo hhi
  exact step2C_none_pairs _ (mem_D3 _ _ _) _ (mem_D3 _ _ _) ⟨hlo, hhi⟩

lemma step2B_triples : ∀ a ∈ S1, ∀ f ∈ F1A_vals, ∀ d ∈ D3,
    1917 ≤ a * f * d → a * f * d ≤ 2048 → a = 4 ∧ f = 8 ∧ d = 61 := by decide

lemma F1A_eq_8 : ∀ u v : Fin 5, F1A u v = 8 → (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by decide

/-- After `000111, 012000`, the only permissible third thresholds are `101000` and `110000`. -/
lemma step2B_classify (a₂ : Vec) (hg : GoodSplit [v_012000, v_000111] a₂ 2048) :
    a₂ = v_101000 ∨ a₂ = v_110000 := by
  have hΔ := delta3_eq v_000111 v_012000 a₂
  rw [sup_000111_012000] at hΔ
  set Δ : Nat := V [v_012000, v_000111] - V [a₂, v_012000, v_000111]
  set s0 : Nat := 5 - (a₂ 0).val
  set U : Nat := (5 - (a₂ 1).val) * (5 - (a₂ 2).val)
  set U' : Nat := (5 - max 1 (a₂ 1).val) * (5 - max 2 (a₂ 2).val)
  set Q : Nat := prod3 (a₂ 3) (a₂ 4) (a₂ 5)
  set Q' : Nat := (5 - max 1 (a₂ 3).val) * (5 - max 1 (a₂ 4).val) * (5 - max 1 (a₂ 5).val)
  have hB0 : boxSize a₂ = s0 * U * Q := by
    unfold boxSize s0 U Q
    simp only [prod3]
    ring
  have hB1 : boxSize (supVec v_000111 a₂) = s0 * U * Q' := by
    unfold boxSize supVec s0 U Q'
    simp only [v_000111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB2 : boxSize (supVec v_012000 a₂) = s0 * U' * Q := by
    unfold boxSize supVec s0 U' Q
    simp only [prod3, v_012000, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5, max_2_val_fin5]
    ring
  have hB12 : boxSize (supVec v_012111 a₂) = s0 * U' * Q' := by
    unfold boxSize supVec s0 U' Q'
    simp only [v_012111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5, max_2_val_fin5]
    ring
  have hF : F1A (a₂ 1) (a₂ 2) + U' = U := Nat.sub_add_cancel (F1A_le _ _)
  have hQ : diff3 (a₂ 3) (a₂ 4) (a₂ 5) + Q' = Q := Nat.sub_add_cancel (diff3_le _ _ _)
  have hΔz : (Δ : Int) + boxSize (supVec v_000111 a₂) + boxSize (supVec v_012000 a₂) =
      boxSize a₂ + boxSize (supVec v_012111 a₂) := by exact_mod_cast hΔ
  have hFz : (F1A (a₂ 1) (a₂ 2) : Int) + U' = U := by exact_mod_cast hF
  have hQz : (diff3 (a₂ 3) (a₂ 4) (a₂ 5) : Int) + Q' = Q := by exact_mod_cast hQ
  have hΔ' : (Δ : Int) = (boxSize a₂ : Int) + boxSize (supVec v_012111 a₂)
      - boxSize (supVec v_000111 a₂) - boxSize (supVec v_012000 a₂) := by omega
  have hF' : (F1A (a₂ 1) (a₂ 2) : Int) = (U : Int) - U' := by omega
  have hQ' : (diff3 (a₂ 3) (a₂ 4) (a₂ 5) : Int) = (Q : Int) - Q' := by omega
  have hEq : (Δ : Int) = ((s0 * F1A (a₂ 1) (a₂ 2) * diff3 (a₂ 3) (a₂ 4) (a₂ 5) : Nat) : Int) := by
    rw [Nat.cast_mul, Nat.cast_mul, hΔ', hF', hQ', hB0, hB1, hB2, hB12]
    push_cast
    ring
  have hΔeq : Δ = s0 * F1A (a₂ 1) (a₂ 2) * diff3 (a₂ 3) (a₂ 4) (a₂ 5) := by exact_mod_cast hEq
  have hlo : 1917 ≤ Δ := by
    have h1 := hg.1
    have hV := V_000111_012000
    omega
  have hhi : Δ ≤ 2048 := hg.2
  rw [hΔeq] at hlo hhi
  obtain ⟨ha0, hf, hd⟩ :=
    step2B_triples s0 (mem_S1 (a₂ 0)) _ (mem_F1A _ _) _ (mem_D3 _ _ _) hlo hhi
  have h0 : a₂ 0 = 1 := Fin.ext (by omega)
  obtain ⟨h3, h4, h5⟩ := diff3_eq_61 (a₂ 3) (a₂ 4) (a₂ 5) hd
  rcases F1A_eq_8 (a₂ 1) (a₂ 2) hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; funext i; fin_cases i <;> simp [v_101000, h0, h1, h2, h3, h4, h5]
  · right; funext i; fin_cases i <;> simp [v_110000, h0, h1, h2, h3, h4, h5]

lemma diff2_le_9 : ∀ a b : Fin 5, diff2 a b ≤ 9 := by decide
lemma prod2_eq_25 : ∀ a b : Fin 5, prod2 a b = 25 → a = 0 ∧ b = 0 := by decide
lemma prod2_eq_20 : ∀ a b : Fin 5, a ≤ b → prod2 a b = 20 → a = 0 ∧ b = 1 := by decide
lemma step2A_c2_zero : ∀ p ∈ S2, ∀ c3 c4 : Fin 5, c3 ≤ c4 →
    1977 ≤ p * G2A0 0 c3 c4 → p * G2A0 0 c3 c4 ≤ 2048 → p = 25 ∧ c3 = 1 ∧ c4 = 1 := by decide
lemma step2A_c2_pos : ∀ p ∈ S2, ∀ q ∈ S3, q ≤ 100 →
    1977 ≤ p * q → p * q ≤ 2048 → (p = 25 ∧ q = 80) ∨ (p = 20 ∧ q = 100) := by decide
lemma prod3_eq_80_pos : ∀ c2 c3 c4 : Fin 5, 1 ≤ c2.val → c3 ≤ c4 →
    prod3 c2 c3 c4 = 80 → c2 = 1 ∧ c3 = 0 ∧ c4 = 1 := by decide
lemma prod3_eq_100_pos : ∀ c2 c3 c4 : Fin 5, 1 ≤ c2.val → c3 ≤ c4 →
    prod3 c2 c3 c4 = 100 → c2 = 1 ∧ c3 = 0 ∧ c4 = 0 := by decide

/-- After `000111, 001001`, up to a coordinate permutation fixing both tests, the only
permissible third thresholds are `000110`, `001010`, and `011000`. -/
lemma step2A_classify (a₂ : Vec) (hg : GoodSplit [v_001001, v_000111] a₂ 2048) :
    ∃ σ : Equiv.Perm (Fin 6),
      permVec σ v_000111 = v_000111 ∧
      permVec σ v_001001 = v_001001 ∧
      (permVec σ a₂ = v_000110 ∨ permVec σ a₂ = v_001010 ∨ permVec σ a₂ = v_011000) := by
  obtain ⟨σ₁, hfix₁, hmono₁⟩ := exists_perm_sort_range 0 1 a₂
  obtain ⟨σ₂, hfix₂, hmono₂⟩ := exists_perm_sort_range 3 4 (permVec σ₁ a₂)
  let σ : Equiv.Perm (Fin 6) := σ₂.trans σ₁
  have hv0_1 : permVec σ₁ v_000111 = v_000111 :=
    permVec_eq_of_const_on_range σ₁ 0 1 hfix₁ v_000111 0 (by decide)
  have hv0_2 : permVec σ₂ v_000111 = v_000111 :=
    permVec_eq_of_const_on_range σ₂ 3 4 hfix₂ v_000111 1 (by decide)
  have hv0 : permVec σ v_000111 = v_000111 := by rw [permVec_trans, hv0_1, hv0_2]
  have hv1_1 : permVec σ₁ v_001001 = v_001001 :=
    permVec_eq_of_const_on_range σ₁ 0 1 hfix₁ v_001001 0 (by decide)
  have hv1_2 : permVec σ₂ v_001001 = v_001001 :=
    permVec_eq_of_const_on_range σ₂ 3 4 hfix₂ v_001001 0 (by decide)
  have hv1 : permVec σ v_001001 = v_001001 := by rw [permVec_trans, hv1_1, hv1_2]
  refine ⟨σ, hv0, hv1, ?_⟩
  set b : Vec := permVec σ a₂
  have hgb : GoodSplit [v_001001, v_000111] b 2048 := by
    have h := goodSplit_map_perm σ [v_001001, v_000111] a₂ 2048 hg
    simpa only [List.map_cons, List.map_nil, hv0, hv1] using h
  have hb01 : b 0 ≤ b 1 := by
    have h0 : σ₂ 0 = 0 := hfix₂ 0 (by omega)
    have h1 : σ₂ 1 = 1 := hfix₂ 1 (by omega)
    change permVec σ₁ a₂ (σ₂ 0) ≤ permVec σ₁ a₂ (σ₂ 1)
    rw [h0, h1]
    exact hmono₁ 0 1 (by omega) (by omega) (by omega)
  have hb34 : b 3 ≤ b 4 := hmono₂ 3 4 (by omega) (by omega) (by omega)
  have hΔ := delta3_eq v_000111 v_001001 b
  rw [sup_000111_001001] at hΔ
  set Δ : Nat := V [v_001001, v_000111] - V [b, v_001001, v_000111]
  have hlo : 1977 ≤ Δ := by
    have h1 := hgb.1
    have hV := V_000111_001001
    omega
  have hhi : Δ ≤ 2048 := hgb.2
  set P₀₁ : Nat := prod2 (b 0) (b 1)
  set s2 : Nat := 5 - (b 2).val
  set s2' : Nat := 5 - max 1 (b 2).val
  set q : Nat := (5 - (b 3).val) * (5 - (b 4).val)
  set q' : Nat := (5 - max 1 (b 3).val) * (5 - max 1 (b 4).val)
  set s5 : Nat := 5 - (b 5).val
  set s5' : Nat := 5 - max 1 (b 5).val
  have hB0 : boxSize b = P₀₁ * s2 * q * s5 := by
    unfold boxSize P₀₁ s2 q s5
    simp only [prod2]
    ring
  have hB1 : boxSize (supVec v_000111 b) = P₀₁ * s2 * q' * s5' := by
    unfold boxSize supVec P₀₁ s2 q' s5'
    simp only [prod2, v_000111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB2 : boxSize (supVec v_001001 b) = P₀₁ * s2' * q * s5' := by
    unfold boxSize supVec P₀₁ s2' q s5'
    simp only [prod2, v_001001, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB12 : boxSize (supVec v_001111 b) = P₀₁ * s2' * q' * s5' := by
    unfold boxSize supVec P₀₁ s2' q' s5'
    simp only [prod2, v_001111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hΔz : (Δ : Int) + boxSize (supVec v_000111 b) + boxSize (supVec v_001001 b) =
      boxSize b + boxSize (supVec v_001111 b) := by exact_mod_cast hΔ
  have hΔ' : (Δ : Int) = (boxSize b : Int) + boxSize (supVec v_001111 b)
      - boxSize (supVec v_000111 b) - boxSize (supVec v_001001 b) := by omega
  have hs2_le : s2' ≤ s2 := by unfold s2 s2'; omega
  have hs2z : ((s2 - s2' : Nat) : Int) = (s2 : Int) - s2' := by
    have h : (s2 - s2') + s2' = s2 := Nat.sub_add_cancel hs2_le
    have hz : ((s2 - s2' : Nat) : Int) + s2' = s2 := by exact_mod_cast h
    omega
  have hqz : (diff2 (b 3) (b 4) : Int) = (q : Int) - q' := by
    have h : diff2 (b 3) (b 4) + q' = q := Nat.sub_add_cancel (diff2_le (b 3) (b 4))
    have hz : (diff2 (b 3) (b 4) : Int) + q' = q := by exact_mod_cast h
    omega
  by_cases hb5 : (b 5).val = 0
  · have hb5_eq : b 5 = 0 := Fin.ext hb5
    have hs5_val : s5 = 5 := by unfold s5; omega
    have hs5'_val : s5' = 4 := by unfold s5'; omega
    have hEq : (Δ : Int) = ((P₀₁ * G2A0 (b 2) (b 3) (b 4) : Nat) : Int) := by
      have hG : G2A0 (b 2) (b 3) (b 4) = s2 * q + 4 * (s2 - s2') * diff2 (b 3) (b 4) := by
        unfold G2A0 prod3 s2 s2' q
        ring
      rw [hG, hΔ', hB0, hB1, hB2, hB12, hs5_val, hs5'_val]
      simp only [Nat.cast_mul, Nat.cast_add]
      rw [hs2z, hqz]
      push_cast
      ring
    have hΔeq : Δ = P₀₁ * G2A0 (b 2) (b 3) (b 4) := by exact_mod_cast hEq
    rw [hΔeq] at hlo hhi
    by_cases hb2 : (b 2).val = 0
    · have hb2_eq : b 2 = 0 := Fin.ext hb2
      rw [hb2_eq] at hlo hhi
      obtain ⟨hp, h3, h4⟩ := step2A_c2_zero P₀₁ (mem_S2 _ _) (b 3) (b 4) hb34 hlo hhi
      obtain ⟨h0, h1⟩ := prod2_eq_25 (b 0) (b 1) hp
      left
      funext i; fin_cases i <;> simp [v_000110, h0, h1, hb2_eq, h3, h4, hb5_eq]
    · have hb2_pos : 1 ≤ (b 2).val := by omega
      have hGeq : G2A0 (b 2) (b 3) (b 4) = prod3 (b 2) (b 3) (b 4) := by
        unfold G2A0
        have hm : max 1 (b 2).val = (b 2).val := max_eq_right hb2_pos
        rw [hm]
        simp
      rw [hGeq] at hlo hhi
      have hq_le : prod3 (b 2) (b 3) (b 4) ≤ 100 := by
        unfold prod3
        have h1 : 5 - (b 2).val ≤ 4 := by omega
        have h2 : 5 - (b 3).val ≤ 5 := by omega
        have h3 : 5 - (b 4).val ≤ 5 := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      rcases step2A_c2_pos P₀₁ (mem_S2 _ _) _ (mem_S3 _ _ _) hq_le hlo hhi with
        ⟨hp, hq⟩ | ⟨hp, hq⟩
      · right; left
        obtain ⟨h0, h1⟩ := prod2_eq_25 (b 0) (b 1) hp
        obtain ⟨h2, h3, h4⟩ := prod3_eq_80_pos (b 2) (b 3) (b 4) hb2_pos hb34 hq
        funext i; fin_cases i <;> simp [v_001010, h0, h1, h2, h3, h4, hb5_eq]
      · right; right
        obtain ⟨h0, h1⟩ := prod2_eq_20 (b 0) (b 1) hb01 hp
        obtain ⟨h2, h3, h4⟩ := prod3_eq_100_pos (b 2) (b 3) (b 4) hb2_pos hb34 hq
        funext i; fin_cases i <;> simp [v_011000, h0, h1, h2, h3, h4, hb5_eq]
  · have hb5_pos : 1 ≤ (b 5).val := by omega
    have hs5_eq : s5' = s5 := by
      unfold s5 s5'
      rw [max_eq_right hb5_pos]
    have hEq : (Δ : Int) = ((P₀₁ * (s2 - s2') * diff2 (b 3) (b 4) * s5 : Nat) : Int) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hΔ', hB0, hB1, hB2, hB12, hs5_eq, hs2z, hqz]
      push_cast
      ring
    have hΔeq : Δ = P₀₁ * (s2 - s2') * diff2 (b 3) (b 4) * s5 := by exact_mod_cast hEq
    have hP_le : P₀₁ ≤ 25 := by
      unfold P₀₁ prod2
      have h0 : 5 - (b 0).val ≤ 5 := by omega
      have h1 : 5 - (b 1).val ≤ 5 := by omega
      exact Nat.mul_le_mul h0 h1
    have hs2_diff_le : s2 - s2' ≤ 1 := by unfold s2 s2'; omega
    have hd_le : diff2 (b 3) (b 4) ≤ 9 := diff2_le_9 (b 3) (b 4)
    have hs5_le : s5 ≤ 4 := by unfold s5; omega
    have hbound : Δ ≤ 25 * 1 * 9 * 4 := by
      rw [hΔeq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hP_le hs2_diff_le) hd_le) hs5_le
    omega

/-! ## Section 9: Step 3 Elimination of All Five 3-Test Histories (Rows 7–8 of Table 1) -/

lemma V_H11_eq_V2 : V [v_000110, v_001001, v_000111] = V [v_000110, v_001001] := by
  unfold V
  apply congrArg Finset.card
  ext x
  simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and, avoidsAll]
  constructor
  · rintro ⟨h1, h2, _, _⟩
    exact ⟨h1, h2, trivial⟩
  · rintro ⟨h1, h2, _⟩
    refine ⟨h1, h2, ?_, trivial⟩
    intro hdom
    apply h1
    intro i
    have hle : v_000110 i ≤ v_000111 i := by fin_cases i <;> decide
    exact le_trans hle (hdom i)

lemma V_H11_cons_eq (a₃ : Vec) :
    V [a₃, v_000110, v_001001, v_000111] = V [a₃, v_000110, v_001001] := by
  unfold V
  congr 1
  ext x
  simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and, avoidsAll]
  constructor
  · rintro ⟨h0, h1, h2, _, _⟩
    exact ⟨h0, h1, h2, trivial⟩
  · rintro ⟨h0, h1, h2, _⟩
    refine ⟨h0, h1, h2, ?_, trivial⟩
    intro hdom
    apply h1
    intro i
    have hle : v_000110 i ≤ v_000111 i := by fin_cases i <;> decide
    exact le_trans hle (hdom i)

lemma V_H11 : V [v_000110, v_001001, v_000111] = 2025 := by
  rw [V_H11_eq_V2]
  have h1 := V_ie1 v_001001
  have h2 := V_ie2 v_001001 v_000110
  rw [sup_001001_000110] at h2
  have hb1 : boxSize v_001001 = 10000 := by decide
  have hb2 : boxSize v_000110 = 10000 := by decide
  have hb3 : boxSize v_001111 = 6400 := by decide
  omega

lemma step3_H11_none_vals : ∀ p ∈ S2, ∀ b ∈ D2, ∀ c ∈ D2,
    ¬ (1001 ≤ p * b * c ∧ p * b * c ≤ 1024) := by decide

/-- History `000111, 001001, 000110` (`V = 2025`) has no permissible fourth threshold. -/
lemma step3_H11_none (a₃ : Vec) :
    ¬ GoodSplit [v_000110, v_001001, v_000111] a₃ 1024 := by
  intro hg
  have hΔ := delta3_eq v_001001 v_000110 a₃
  rw [sup_001001_000110] at hΔ
  set Δ : Nat := V [v_000110, v_001001] - V [a₃, v_000110, v_001001]
  set P₀₁ : Nat := prod2 (a₃ 0) (a₃ 1)
  set A : Nat := (5 - (a₃ 2).val) * (5 - (a₃ 5).val)
  set A' : Nat := (5 - max 1 (a₃ 2).val) * (5 - max 1 (a₃ 5).val)
  set B : Nat := (5 - (a₃ 3).val) * (5 - (a₃ 4).val)
  set B' : Nat := (5 - max 1 (a₃ 3).val) * (5 - max 1 (a₃ 4).val)
  have hB0 : boxSize a₃ = P₀₁ * A * B := by
    unfold boxSize P₀₁ A B
    simp only [prod2]
    ring
  have hB1 : boxSize (supVec v_001001 a₃) = P₀₁ * A' * B := by
    unfold boxSize supVec P₀₁ A' B
    simp only [prod2, v_001001, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB2 : boxSize (supVec v_000110 a₃) = P₀₁ * A * B' := by
    unfold boxSize supVec P₀₁ A B'
    simp only [prod2, v_000110, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB12 : boxSize (supVec v_001111 a₃) = P₀₁ * A' * B' := by
    unfold boxSize supVec P₀₁ A' B'
    simp only [prod2, v_001111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hAz : (diff2 (a₃ 2) (a₃ 5) : Int) = (A : Int) - A' := by
    have h : diff2 (a₃ 2) (a₃ 5) + A' = A := Nat.sub_add_cancel (diff2_le _ _)
    have hz : (diff2 (a₃ 2) (a₃ 5) : Int) + A' = A := by exact_mod_cast h
    omega
  have hBz : (diff2 (a₃ 3) (a₃ 4) : Int) = (B : Int) - B' := by
    have h : diff2 (a₃ 3) (a₃ 4) + B' = B := Nat.sub_add_cancel (diff2_le _ _)
    have hz : (diff2 (a₃ 3) (a₃ 4) : Int) + B' = B := by exact_mod_cast h
    omega
  have hΔz : (Δ : Int) + boxSize (supVec v_001001 a₃) + boxSize (supVec v_000110 a₃) =
      boxSize a₃ + boxSize (supVec v_001111 a₃) := by exact_mod_cast hΔ
  have hΔ' : (Δ : Int) = (boxSize a₃ : Int) + boxSize (supVec v_001111 a₃)
      - boxSize (supVec v_001001 a₃) - boxSize (supVec v_000110 a₃) := by omega
  have hEq : (Δ : Int) = ((P₀₁ * diff2 (a₃ 2) (a₃ 5) * diff2 (a₃ 3) (a₃ 4) : Nat) : Int) := by
    rw [Nat.cast_mul, Nat.cast_mul, hΔ', hAz, hBz, hB0, hB1, hB2, hB12]
    push_cast
    ring
  have hΔeq : Δ = P₀₁ * diff2 (a₃ 2) (a₃ 5) * diff2 (a₃ 3) (a₃ 4) := by exact_mod_cast hEq
  have hlo : 1001 ≤ Δ := by
    have h1 := hg.1
    rw [V_H11_cons_eq] at h1
    have hV := V_H11
    rw [V_H11_eq_V2] at hV
    omega
  have hhi : Δ ≤ 1024 := by
    have h2 := hg.2
    rw [V_H11_eq_V2, V_H11_cons_eq] at h2
    exact h2
  rw [hΔeq] at hlo hhi
  exact step3_H11_none_vals P₀₁ (mem_S2 _ _) _ (mem_D2 _ _) _ (mem_D2 _ _) ⟨hlo, hhi⟩

lemma V_H12 : V [v_001010, v_001001, v_000111] = 2025 := by
  have h := V_ie3 v_000111 v_001001 v_001010
  rw [V_000111_001001, sup_000111_001001, sup_000111_001010, sup_001001_001010,
      sup_001111_001010] at h
  have hb1 : boxSize v_001010 = 10000 := by decide
  have hb2 : boxSize v_001111 = 6400 := by decide
  have hb3 : boxSize v_001011 = 8000 := by decide
  omega

lemma diff3_le_36_of_pos : ∀ x y z : Fin 5,
    (1 ≤ y.val ∨ 1 ≤ z.val) → diff3 x y z ≤ 36 := by decide

lemma step3_H12_zero_none : ∀ p ∈ S2, ∀ c3 : Fin 5,
    ¬ (1001 ≤ p * (diff3 c3 0 0 + 4 * (5 - c3.val)) ∧
       p * (diff3 c3 0 0 + 4 * (5 - c3.val)) ≤ 1024) := by decide

/-- History `000111, 001001, 001010` (`V = 2025`) has no permissible fourth threshold. -/
lemma step3_H12_none (a₃ : Vec) :
    ¬ GoodSplit [v_001010, v_001001, v_000111] a₃ 1024 := by
  intro hg
  have hΔ := delta4_eq v_000111 v_001001 v_001010 a₃
  rw [sup_000111_001001, sup_000111_001010, sup_001001_001010, sup_001111_001010] at hΔ
  set Δ : Nat := V [v_001010, v_001001, v_000111] - V [a₃, v_001010, v_001001, v_000111]
  have hlo : 1001 ≤ Δ := by
    have h1 := hg.1
    have hV := V_H12
    omega
  have hhi : Δ ≤ 1024 := hg.2
  set P₀₁ : Nat := prod2 (a₃ 0) (a₃ 1)
  set s2 : Nat := 5 - (a₃ 2).val
  set s2' : Nat := 5 - max 1 (a₃ 2).val
  set s3 : Nat := 5 - (a₃ 3).val
  set s3' : Nat := 5 - max 1 (a₃ 3).val
  set s4 : Nat := 5 - (a₃ 4).val
  set s4' : Nat := 5 - max 1 (a₃ 4).val
  set s5 : Nat := 5 - (a₃ 5).val
  set s5' : Nat := 5 - max 1 (a₃ 5).val
  have hB : boxSize a₃ = P₀₁ * s2 * s3 * s4 * s5 := by
    unfold boxSize P₀₁ s2 s3 s4 s5
    simp only [prod2]
    
  have hB0 : boxSize (supVec v_000111 a₃) = P₀₁ * s2 * s3' * s4' * s5' := by
    unfold boxSize supVec P₀₁ s2 s3' s4' s5'
    simp only [prod2, v_000111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    
  have hB1 : boxSize (supVec v_001001 a₃) = P₀₁ * s2' * s3 * s4 * s5' := by
    unfold boxSize supVec P₀₁ s2' s3 s4 s5'
    simp only [prod2, v_001001, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    
  have hB2 : boxSize (supVec v_001010 a₃) = P₀₁ * s2' * s3 * s4' * s5 := by
    unfold boxSize supVec P₀₁ s2' s3 s4' s5
    simp only [prod2, v_001010, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    
  have hB1111 : boxSize (supVec v_001111 a₃) = P₀₁ * s2' * s3' * s4' * s5' := by
    unfold boxSize supVec P₀₁ s2' s3' s4' s5'
    simp only [prod2, v_001111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    
  have hB1011 : boxSize (supVec v_001011 a₃) = P₀₁ * s2' * s3 * s4' * s5' := by
    unfold boxSize supVec P₀₁ s2' s3 s4' s5'
    simp only [prod2, v_001011, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    
  have hs2z : ((s2 - s2' : Nat) : Int) = (s2 : Int) - s2' := by
    have h : (s2 - s2') + s2' = s2 := Nat.sub_add_cancel (by unfold s2 s2'; omega)
    have hz : ((s2 - s2' : Nat) : Int) + s2' = s2 := by exact_mod_cast h
    omega
  have hs4z : ((s4 - s4' : Nat) : Int) = (s4 : Int) - s4' := by
    have h : (s4 - s4') + s4' = s4 := Nat.sub_add_cancel (by unfold s4 s4'; omega)
    have hz : ((s4 - s4' : Nat) : Int) + s4' = s4 := by exact_mod_cast h
    omega
  have hs5z : ((s5 - s5' : Nat) : Int) = (s5 : Int) - s5' := by
    have h : (s5 - s5') + s5' = s5 := Nat.sub_add_cancel (by unfold s5 s5'; omega)
    have hz : ((s5 - s5' : Nat) : Int) + s5' = s5 := by exact_mod_cast h
    omega
  have hd3z : (diff3 (a₃ 3) (a₃ 4) (a₃ 5) : Int) = (s3 : Int) * s4 * s5 - s3' * s4' * s5' := by
    have h : diff3 (a₃ 3) (a₃ 4) (a₃ 5) + s3' * s4' * s5' = s3 * s4 * s5 :=
      Nat.sub_add_cancel (diff3_le _ _ _)
    have hz : (diff3 (a₃ 3) (a₃ 4) (a₃ 5) : Int) + ((s3' * s4' * s5' : Nat) : Int) =
        ((s3 * s4 * s5 : Nat) : Int) := by exact_mod_cast h
    push_cast at hz
    omega
  have hΔz : (Δ : Int) + boxSize (supVec v_000111 a₃) + boxSize (supVec v_001001 a₃)
      + boxSize (supVec v_001010 a₃) + boxSize (supVec v_001111 a₃) =
      boxSize a₃ + boxSize (supVec v_001111 a₃) + boxSize (supVec v_001111 a₃)
      + boxSize (supVec v_001011 a₃) := by exact_mod_cast hΔ
  have hΔ' : (Δ : Int) = (boxSize a₃ : Int) + boxSize (supVec v_001111 a₃)
      + boxSize (supVec v_001011 a₃)
      - boxSize (supVec v_000111 a₃) - boxSize (supVec v_001001 a₃)
      - boxSize (supVec v_001010 a₃) := by omega
  have hEq : (Δ : Int) = ((P₀₁ * ((s2 - s2') * diff3 (a₃ 3) (a₃ 4) (a₃ 5)
      + s2' * s3 * (s4 - s4') * (s5 - s5')) : Nat) : Int) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        hΔ', hB, hB0, hB1, hB2, hB1111, hB1011, hs2z, hs4z, hs5z, hd3z]
    push_cast
    ring
  have hΔeq : Δ = P₀₁ * ((s2 - s2') * diff3 (a₃ 3) (a₃ 4) (a₃ 5)
      + s2' * s3 * (s4 - s4') * (s5 - s5')) := by exact_mod_cast hEq
  have hP_le : P₀₁ ≤ 25 := by
    unfold P₀₁ prod2
    have h0 : 5 - (a₃ 0).val ≤ 5 := by omega
    have h1 : 5 - (a₃ 1).val ≤ 5 := by omega
    exact Nat.mul_le_mul h0 h1
  by_cases h45 : 1 ≤ (a₃ 4).val ∨ 1 ≤ (a₃ 5).val
  · have hzero : (s4 - s4') * (s5 - s5') = 0 := by
      rcases h45 with h4 | h5
      · have : s4 - s4' = 0 := by unfold s4 s4'; omega
        rw [this]; simp
      · have : s5 - s5' = 0 := by unfold s5 s5'; omega
        rw [this]; simp
    have hd_le : diff3 (a₃ 3) (a₃ 4) (a₃ 5) ≤ 36 := diff3_le_36_of_pos _ _ _ h45
    have hs2_le : s2 - s2' ≤ 1 := by unfold s2 s2'; omega
    have hbound : Δ ≤ 25 * (1 * 36 + 0) := by
      rw [hΔeq, Nat.mul_assoc (s2' * s3), hzero]
      simp only [Nat.mul_zero, Nat.add_zero]
      exact Nat.mul_le_mul hP_le (Nat.mul_le_mul hs2_le hd_le)
    omega
  · have h4 : a₃ 4 = 0 := Fin.ext (by omega)
    have h5 : a₃ 5 = 0 := Fin.ext (by omega)
    have hs4_diff : s4 - s4' = 1 := by unfold s4 s4'; rw [h4]; decide
    have hs5_diff : s5 - s5' = 1 := by unfold s5 s5'; rw [h5]; decide
    by_cases h2 : 1 ≤ (a₃ 2).val
    · have hs2_diff : s2 - s2' = 0 := by unfold s2 s2'; omega
      have hs2'_le : s2' ≤ 4 := by unfold s2'; omega
      have hs3_le : s3 ≤ 5 := by unfold s3; omega
      have hbound : Δ ≤ 25 * (4 * 5) := by
        rw [hΔeq, hs2_diff, hs4_diff, hs5_diff]
        simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_one]
        exact Nat.mul_le_mul hP_le (Nat.mul_le_mul hs2'_le hs3_le)
      omega
    · have h2z : a₃ 2 = 0 := Fin.ext (by omega)
      have hs2_diff : s2 - s2' = 1 := by unfold s2 s2'; rw [h2z]; decide
      have hs2'_val : s2' = 4 := by unfold s2'; rw [h2z]; decide
      rw [hΔeq, hs2_diff, hs2'_val, hs4_diff, hs5_diff, h4, h5] at hlo hhi
      simp only [Nat.one_mul, Nat.mul_one] at hlo hhi
      exact step3_H12_zero_none P₀₁ (mem_S2 _ _) (a₃ 3) ⟨hlo, hhi⟩

lemma V_H13 : V [v_011000, v_001001, v_000111] = 2025 := by
  have h := V_ie3 v_000111 v_001001 v_011000
  rw [V_000111_001001, sup_000111_001001, sup_000111_011000, sup_001001_011000,
      sup_001111_011000] at h
  have hb1 : boxSize v_011000 = 10000 := by decide
  have hb2 : boxSize v_011111 = 5120 := by decide
  have hb3 : boxSize v_011001 = 8000 := by decide
  omega

lemma step3_H13_c1pos_none : ∀ a ∈ S1, ∀ b ∈ [1, 2, 3, 4], ∀ d ∈ D3,
    ¬ (1001 ≤ a * b * d ∧ a * b * d ≤ 1024) := by decide

lemma step3_H13_zero_none : ∀ c0 c3 c4 : Fin 5,
    ¬ (1001 ≤ (5 - c0.val) * (5 * diff3 c3 c4 0 + 4 * (5 - c3.val) * (5 - c4.val)) ∧
       (5 - c0.val) * (5 * diff3 c3 c4 0 + 4 * (5 - c3.val) * (5 - c4.val)) ≤ 1024) := by decide

/-- History `000111, 001001, 011000` (`V = 2025`) has no permissible fourth threshold. -/
lemma step3_H13_none (a₃ : Vec) :
    ¬ GoodSplit [v_011000, v_001001, v_000111] a₃ 1024 := by
  intro hg
  have hΔ := delta4_eq v_000111 v_001001 v_011000 a₃
  rw [sup_000111_001001, sup_000111_011000, sup_001001_011000, sup_001111_011000] at hΔ
  set Δ : Nat := V [v_011000, v_001001, v_000111] - V [a₃, v_011000, v_001001, v_000111]
  have hlo : 1001 ≤ Δ := by
    have h1 := hg.1
    have hV := V_H13
    omega
  have hhi : Δ ≤ 1024 := hg.2
  set s0 : Nat := 5 - (a₃ 0).val
  set s1 : Nat := 5 - (a₃ 1).val
  set s1' : Nat := 5 - max 1 (a₃ 1).val
  set s2 : Nat := 5 - (a₃ 2).val
  set s2' : Nat := 5 - max 1 (a₃ 2).val
  set s3 : Nat := 5 - (a₃ 3).val
  set s3' : Nat := 5 - max 1 (a₃ 3).val
  set s4 : Nat := 5 - (a₃ 4).val
  set s4' : Nat := 5 - max 1 (a₃ 4).val
  set s5 : Nat := 5 - (a₃ 5).val
  set s5' : Nat := 5 - max 1 (a₃ 5).val
  have hB : boxSize a₃ = s0 * s1 * s2 * s3 * s4 * s5 := rfl
  have hB0 : boxSize (supVec v_000111 a₃) = s0 * s1 * s2 * s3' * s4' * s5' := by
    unfold boxSize supVec s0 s1 s2 s3' s4' s5'
    simp only [v_000111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
  have hB1 : boxSize (supVec v_001001 a₃) = s0 * s1 * s2' * s3 * s4 * s5' := by
    unfold boxSize supVec s0 s1 s2' s3 s4 s5'
    simp only [v_001001, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
  have hB2 : boxSize (supVec v_011000 a₃) = s0 * s1' * s2' * s3 * s4 * s5 := by
    unfold boxSize supVec s0 s1' s2' s3 s4 s5
    simp only [v_011000, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
  have hB001111 : boxSize (supVec v_001111 a₃) = s0 * s1 * s2' * s3' * s4' * s5' := by
    unfold boxSize supVec s0 s1 s2' s3' s4' s5'
    simp only [v_001111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
  have hB011001 : boxSize (supVec v_011001 a₃) = s0 * s1' * s2' * s3 * s4 * s5' := by
    unfold boxSize supVec s0 s1' s2' s3 s4 s5'
    simp only [v_011001, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
  have hs1z : ((s1 - s1' : Nat) : Int) = (s1 : Int) - s1' := by
    have h : (s1 - s1') + s1' = s1 := Nat.sub_add_cancel (by unfold s1 s1'; omega)
    have hz : ((s1 - s1' : Nat) : Int) + s1' = s1 := by exact_mod_cast h
    omega
  have hs2z : ((s2 - s2' : Nat) : Int) = (s2 : Int) - s2' := by
    have h : (s2 - s2') + s2' = s2 := Nat.sub_add_cancel (by unfold s2 s2'; omega)
    have hz : ((s2 - s2' : Nat) : Int) + s2' = s2 := by exact_mod_cast h
    omega
  have hs5z : ((s5 - s5' : Nat) : Int) = (s5 : Int) - s5' := by
    have h : (s5 - s5') + s5' = s5 := Nat.sub_add_cancel (by unfold s5 s5'; omega)
    have hz : ((s5 - s5' : Nat) : Int) + s5' = s5 := by exact_mod_cast h
    omega
  have hd3z : (diff3 (a₃ 3) (a₃ 4) (a₃ 5) : Int) = (s3 : Int) * s4 * s5 - s3' * s4' * s5' := by
    have h : diff3 (a₃ 3) (a₃ 4) (a₃ 5) + s3' * s4' * s5' = s3 * s4 * s5 :=
      Nat.sub_add_cancel (diff3_le _ _ _)
    have hz : (diff3 (a₃ 3) (a₃ 4) (a₃ 5) : Int) + ((s3' * s4' * s5' : Nat) : Int) =
        ((s3 * s4 * s5 : Nat) : Int) := by exact_mod_cast h
    push_cast at hz
    omega
  have hΔz : (Δ : Int) + boxSize (supVec v_000111 a₃) + boxSize (supVec v_001001 a₃)
      + boxSize (supVec v_011000 a₃) + boxSize (supVec v_011111 a₃) =
      boxSize a₃ + boxSize (supVec v_001111 a₃) + boxSize (supVec v_011111 a₃)
      + boxSize (supVec v_011001 a₃) := by exact_mod_cast hΔ
  have hΔ' : (Δ : Int) = (boxSize a₃ : Int) + boxSize (supVec v_001111 a₃)
      + boxSize (supVec v_011001 a₃)
      - boxSize (supVec v_000111 a₃) - boxSize (supVec v_001001 a₃)
      - boxSize (supVec v_011000 a₃) := by omega
  have hEq : (Δ : Int) = ((s0 * ((s2 - s2') * s1 * diff3 (a₃ 3) (a₃ 4) (a₃ 5)
      + s2' * (s1 - s1') * s3 * s4 * (s5 - s5')) : Nat) : Int) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_mul,
        hΔ', hB, hB0, hB1, hB2, hB001111, hB011001, hs1z, hs2z, hs5z, hd3z]
    push_cast
    ring
  have hΔeq : Δ = s0 * ((s2 - s2') * s1 * diff3 (a₃ 3) (a₃ 4) (a₃ 5)
      + s2' * (s1 - s1') * s3 * s4 * (s5 - s5')) := by exact_mod_cast hEq
  have hs0_le : s0 ≤ 5 := by unfold s0; omega
  by_cases h2 : 1 ≤ (a₃ 2).val
  · have hs2_diff : s2 - s2' = 0 := by unfold s2 s2'; omega
    have hs2'_le : s2' ≤ 4 := by unfold s2'; omega
    have hs1_diff_le : s1 - s1' ≤ 1 := by unfold s1 s1'; omega
    have hs3_le : s3 ≤ 5 := by unfold s3; omega
    have hs4_le : s4 ≤ 5 := by unfold s4; omega
    have hs5_diff_le : s5 - s5' ≤ 1 := by unfold s5 s5'; omega
    have hinner : s2' * (s1 - s1') * s3 * s4 * (s5 - s5') ≤ 4 * 1 * 5 * 5 * 1 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs2'_le hs1_diff_le) hs3_le)
        hs4_le) hs5_diff_le
    have hbound : Δ ≤ 5 * 100 := by
      rw [hΔeq, hs2_diff]
      simp only [Nat.zero_mul, Nat.zero_add]
      exact Nat.mul_le_mul hs0_le hinner
    omega
  · have h2z : a₃ 2 = 0 := Fin.ext (by omega)
    have hs2_diff : s2 - s2' = 1 := by unfold s2 s2'; rw [h2z]; decide
    have hs2'_val : s2' = 4 := by unfold s2'; rw [h2z]; decide
    by_cases h5 : 1 ≤ (a₃ 5).val
    · have hs5_diff : s5 - s5' = 0 := by unfold s5 s5'; omega
      have hd_le : diff3 (a₃ 3) (a₃ 4) (a₃ 5) ≤ 36 := diff3_le_36_of_pos _ _ _ (Or.inr h5)
      have hs1_le : s1 ≤ 5 := by unfold s1; omega
      have hbound : Δ ≤ 5 * (5 * 36) := by
        rw [hΔeq, hs2_diff, hs5_diff]
        simp only [Nat.one_mul, Nat.mul_zero, Nat.add_zero]
        exact Nat.mul_le_mul hs0_le (Nat.mul_le_mul hs1_le hd_le)
      omega
    · have h5z : a₃ 5 = 0 := Fin.ext (by omega)
      have hs5_diff : s5 - s5' = 1 := by unfold s5 s5'; rw [h5z]; decide
      by_cases h1 : 1 ≤ (a₃ 1).val
      · have hs1_diff : s1 - s1' = 0 := by unfold s1 s1'; omega
        have hΔsimp : Δ = s0 * s1 * diff3 (a₃ 3) (a₃ 4) (a₃ 5) := by
          rw [hΔeq, hs2_diff, hs1_diff]
          simp only [Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
          ring
        have hs1_mem : s1 ∈ [1, 2, 3, 4] := by
          unfold s1
          have hlt : (a₃ 1).val < 5 := (a₃ 1).isLt
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
        rw [hΔsimp] at hlo hhi
        exact step3_H13_c1pos_none s0 (mem_S1 (a₃ 0)) s1 hs1_mem _ (mem_D3 _ _ _) ⟨hlo, hhi⟩
      · have h1z : a₃ 1 = 0 := Fin.ext (by omega)
        have hs1_val : s1 = 5 := by unfold s1; rw [h1z]; decide
        have hs1_diff : s1 - s1' = 1 := by unfold s1 s1'; rw [h1z]; decide
        rw [hΔeq, hs2_diff, hs2'_val, hs1_diff, hs1_val, hs5_diff, h5z] at hlo hhi
        simp only [Nat.one_mul, Nat.mul_one] at hlo hhi
        exact step3_H13_zero_none (a₃ 0) (a₃ 3) (a₃ 4) ⟨hlo, hhi⟩

lemma V_H21 : V [v_101000, v_012000, v_000111] = 2013 := by
  have h := V_ie3 v_000111 v_012000 v_101000
  rw [V_000111_012000, sup_000111_012000, sup_000111_101000, sup_012000_101000,
      sup_012111_101000] at h
  have hb1 : boxSize v_101000 = 10000 := by decide
  have hb2 : boxSize v_101111 = 5120 := by decide
  have hb3 : boxSize v_112000 = 6000 := by decide
  have hb4 : boxSize v_112111 = 3072 := by decide
  omega

lemma V_H22 : V [v_110000, v_012000, v_000111] = 2013 := by
  have h := V_ie3 v_000111 v_012000 v_110000
  rw [V_000111_012000, sup_000111_012000, sup_000111_110000, sup_012000_110000,
      sup_012111_110000] at h
  have hb1 : boxSize v_110000 = 10000 := by decide
  have hb2 : boxSize v_110111 = 5120 := by decide
  have hb3 : boxSize v_112000 = 6000 := by decide
  have hb4 : boxSize v_112111 = 3072 := by decide
  omega

lemma L21_bounds : ∀ c0 c1 c2 : Fin 5, L21 c0 c1 c2 ≤ 33 ∧ L21 c0 c1 c2 ≠ 28 := by decide
lemma L22_bounds : ∀ c0 c1 c2 : Fin 5, L22 c0 c1 c2 ≤ 33 ∧ L22 c0 c1 c2 ≠ 28 := by decide

lemma step3_2013_none (l d : Nat) (hl1 : l ≤ 33) (hl2 : l ≠ 28) (hd : d ∈ D3) :
    ¬ (989 ≤ l * d ∧ l * d ≤ 1024) := by
  simp only [D3, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-- History `000111, 012000, 101000` (`V = 2013`) has no permissible fourth threshold. -/
lemma step3_H21_none (a₃ : Vec) :
    ¬ GoodSplit [v_101000, v_012000, v_000111] a₃ 1024 := by
  intro hg
  have hΔ := delta4_eq v_000111 v_012000 v_101000 a₃
  rw [sup_000111_012000, sup_000111_101000, sup_012000_101000, sup_012111_101000] at hΔ
  set Δ : Nat := V [v_101000, v_012000, v_000111] - V [a₃, v_101000, v_012000, v_000111]
  have hlo : 989 ≤ Δ := by
    have h1 := hg.1
    have hV := V_H21
    omega
  have hhi : Δ ≤ 1024 := hg.2
  set T0 : Nat := (5 - (a₃ 0).val) * (5 - (a₃ 1).val) * (5 - (a₃ 2).val)
  set T1 : Nat := (5 - (a₃ 0).val) * (5 - max 1 (a₃ 1).val) * (5 - max 2 (a₃ 2).val)
  set T2 : Nat := (5 - max 1 (a₃ 0).val) * (5 - (a₃ 1).val) * (5 - max 1 (a₃ 2).val)
  set T12 : Nat := (5 - max 1 (a₃ 0).val) * (5 - max 1 (a₃ 1).val) * (5 - max 2 (a₃ 2).val)
  set Q : Nat := (5 - (a₃ 3).val) * (5 - (a₃ 4).val) * (5 - (a₃ 5).val)
  set Q' : Nat := (5 - max 1 (a₃ 3).val) * (5 - max 1 (a₃ 4).val) * (5 - max 1 (a₃ 5).val)
  have hB : boxSize a₃ = T0 * Q := by unfold boxSize T0 Q; ring
  have hB0 : boxSize (supVec v_000111 a₃) = T0 * Q' := by
    unfold boxSize supVec T0 Q'
    simp only [v_000111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB1 : boxSize (supVec v_012000 a₃) = T1 * Q := by
    unfold boxSize supVec T1 Q
    simp only [v_012000, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5, max_2_val_fin5]
    ring
  have hB2 : boxSize (supVec v_101000 a₃) = T2 * Q := by
    unfold boxSize supVec T2 Q
    simp only [v_101000, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB01 : boxSize (supVec v_012111 a₃) = T1 * Q' := by
    unfold boxSize supVec T1 Q'
    simp only [v_012111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5, max_2_val_fin5]
    ring
  have hB02 : boxSize (supVec v_101111 a₃) = T2 * Q' := by
    unfold boxSize supVec T2 Q'
    simp only [v_101111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB12 : boxSize (supVec v_112000 a₃) = T12 * Q := by
    unfold boxSize supVec T12 Q
    simp only [v_112000, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5, max_2_val_fin5]
    ring
  have hB012 : boxSize (supVec v_112111 a₃) = T12 * Q' := by
    unfold boxSize supVec T12 Q'
    simp only [v_112111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_1_val_fin5, max_2_val_fin5]
    ring
  have hLz : (L21 (a₃ 0) (a₃ 1) (a₃ 2) : Int) = (T0 : Int) + T12 - T1 - T2 := by
    have h : L21 (a₃ 0) (a₃ 1) (a₃ 2) + (T1 + T2) = T0 + T12 :=
      Nat.sub_add_cancel (L21_le _ _ _)
    have hz : (L21 (a₃ 0) (a₃ 1) (a₃ 2) : Int) + ((T1 + T2 : Nat) : Int) =
        ((T0 + T12 : Nat) : Int) := by exact_mod_cast h
    push_cast at hz
    omega
  have hQz : (diff3 (a₃ 3) (a₃ 4) (a₃ 5) : Int) = (Q : Int) - Q' := by
    have h : diff3 (a₃ 3) (a₃ 4) (a₃ 5) + Q' = Q := Nat.sub_add_cancel (diff3_le _ _ _)
    have hz : (diff3 (a₃ 3) (a₃ 4) (a₃ 5) : Int) + Q' = Q := by exact_mod_cast h
    omega
  have hΔz : (Δ : Int) + boxSize (supVec v_000111 a₃) + boxSize (supVec v_012000 a₃)
      + boxSize (supVec v_101000 a₃) + boxSize (supVec v_112111 a₃) =
      boxSize a₃ + boxSize (supVec v_012111 a₃) + boxSize (supVec v_101111 a₃)
      + boxSize (supVec v_112000 a₃) := by exact_mod_cast hΔ
  have hΔ' : (Δ : Int) = (boxSize a₃ : Int) + boxSize (supVec v_012111 a₃)
      + boxSize (supVec v_101111 a₃) + boxSize (supVec v_112000 a₃)
      - boxSize (supVec v_000111 a₃) - boxSize (supVec v_012000 a₃)
      - boxSize (supVec v_101000 a₃) - boxSize (supVec v_112111 a₃) := by omega
  have hEq : (Δ : Int) = ((L21 (a₃ 0) (a₃ 1) (a₃ 2) * diff3 (a₃ 3) (a₃ 4) (a₃ 5) : Nat) : Int) := by
    rw [Nat.cast_mul, hΔ', hLz, hQz, hB, hB0, hB1, hB2, hB01, hB02, hB12, hB012]
    push_cast
    ring
  have hΔeq : Δ = L21 (a₃ 0) (a₃ 1) (a₃ 2) * diff3 (a₃ 3) (a₃ 4) (a₃ 5) := by exact_mod_cast hEq
  rw [hΔeq] at hlo hhi
  have hb := L21_bounds (a₃ 0) (a₃ 1) (a₃ 2)
  exact step3_2013_none _ _ hb.1 hb.2 (mem_D3 _ _ _) ⟨hlo, hhi⟩

/-- History `000111, 012000, 110000` (`V = 2013`) has no permissible fourth threshold. -/
lemma step3_H22_none (a₃ : Vec) :
    ¬ GoodSplit [v_110000, v_012000, v_000111] a₃ 1024 := by
  intro hg
  have hΔ := delta4_eq v_000111 v_012000 v_110000 a₃
  rw [sup_000111_012000, sup_000111_110000, sup_012000_110000, sup_012111_110000] at hΔ
  set Δ : Nat := V [v_110000, v_012000, v_000111] - V [a₃, v_110000, v_012000, v_000111]
  have hlo : 989 ≤ Δ := by
    have h1 := hg.1
    have hV := V_H22
    omega
  have hhi : Δ ≤ 1024 := hg.2
  set T0 : Nat := (5 - (a₃ 0).val) * (5 - (a₃ 1).val) * (5 - (a₃ 2).val)
  set T1 : Nat := (5 - (a₃ 0).val) * (5 - max 1 (a₃ 1).val) * (5 - max 2 (a₃ 2).val)
  set T2 : Nat := (5 - max 1 (a₃ 0).val) * (5 - max 1 (a₃ 1).val) * (5 - (a₃ 2).val)
  set T12 : Nat := (5 - max 1 (a₃ 0).val) * (5 - max 1 (a₃ 1).val) * (5 - max 2 (a₃ 2).val)
  set Q : Nat := (5 - (a₃ 3).val) * (5 - (a₃ 4).val) * (5 - (a₃ 5).val)
  set Q' : Nat := (5 - max 1 (a₃ 3).val) * (5 - max 1 (a₃ 4).val) * (5 - max 1 (a₃ 5).val)
  have hB : boxSize a₃ = T0 * Q := by unfold boxSize T0 Q; ring
  have hB0 : boxSize (supVec v_000111 a₃) = T0 * Q' := by
    unfold boxSize supVec T0 Q'
    simp only [v_000111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB1 : boxSize (supVec v_012000 a₃) = T1 * Q := by
    unfold boxSize supVec T1 Q
    simp only [v_012000, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5, max_2_val_fin5]
    ring
  have hB2 : boxSize (supVec v_110000 a₃) = T2 * Q := by
    unfold boxSize supVec T2 Q
    simp only [v_110000, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB01 : boxSize (supVec v_012111 a₃) = T1 * Q' := by
    unfold boxSize supVec T1 Q'
    simp only [v_012111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5, max_2_val_fin5]
    ring
  have hB02 : boxSize (supVec v_110111 a₃) = T2 * Q' := by
    unfold boxSize supVec T2 Q'
    simp only [v_110111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5]
    ring
  have hB12 : boxSize (supVec v_112000 a₃) = T12 * Q := by
    unfold boxSize supVec T12 Q
    simp only [v_112000, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_0_val_fin5, max_1_val_fin5, max_2_val_fin5]
    ring
  have hB012 : boxSize (supVec v_112111 a₃) = T12 * Q' := by
    unfold boxSize supVec T12 Q'
    simp only [v_112111, mkVec_0, mkVec_1, mkVec_2, mkVec_3, mkVec_4, mkVec_5,
               max_1_val_fin5, max_2_val_fin5]
    ring
  have hLz : (L22 (a₃ 0) (a₃ 1) (a₃ 2) : Int) = (T0 : Int) + T12 - T1 - T2 := by
    have h : L22 (a₃ 0) (a₃ 1) (a₃ 2) + (T1 + T2) = T0 + T12 :=
      Nat.sub_add_cancel (L22_le _ _ _)
    have hz : (L22 (a₃ 0) (a₃ 1) (a₃ 2) : Int) + ((T1 + T2 : Nat) : Int) =
        ((T0 + T12 : Nat) : Int) := by exact_mod_cast h
    push_cast at hz
    omega
  have hQz : (diff3 (a₃ 3) (a₃ 4) (a₃ 5) : Int) = (Q : Int) - Q' := by
    have h : diff3 (a₃ 3) (a₃ 4) (a₃ 5) + Q' = Q := Nat.sub_add_cancel (diff3_le _ _ _)
    have hz : (diff3 (a₃ 3) (a₃ 4) (a₃ 5) : Int) + Q' = Q := by exact_mod_cast h
    omega
  have hΔz : (Δ : Int) + boxSize (supVec v_000111 a₃) + boxSize (supVec v_012000 a₃)
      + boxSize (supVec v_110000 a₃) + boxSize (supVec v_112111 a₃) =
      boxSize a₃ + boxSize (supVec v_012111 a₃) + boxSize (supVec v_110111 a₃)
      + boxSize (supVec v_112000 a₃) := by exact_mod_cast hΔ
  have hΔ' : (Δ : Int) = (boxSize a₃ : Int) + boxSize (supVec v_012111 a₃)
      + boxSize (supVec v_110111 a₃) + boxSize (supVec v_112000 a₃)
      - boxSize (supVec v_000111 a₃) - boxSize (supVec v_012000 a₃)
      - boxSize (supVec v_110000 a₃) - boxSize (supVec v_112111 a₃) := by omega
  have hEq : (Δ : Int) = ((L22 (a₃ 0) (a₃ 1) (a₃ 2) * diff3 (a₃ 3) (a₃ 4) (a₃ 5) : Nat) : Int) := by
    rw [Nat.cast_mul, hΔ', hLz, hQz, hB, hB0, hB1, hB2, hB01, hB02, hB12, hB012]
    push_cast
    ring
  have hΔeq : Δ = L22 (a₃ 0) (a₃ 1) (a₃ 2) * diff3 (a₃ 3) (a₃ 4) (a₃ 5) := by exact_mod_cast hEq
  rw [hΔeq] at hlo hhi
  have hb := L22_bounds (a₃ 0) (a₃ 1) (a₃ 2)
  exact step3_2013_none _ _ hb.1 hb.2 (mem_D3 _ _ _) ⟨hlo, hhi⟩

/-! ## Section 10: Main Lower Bound Theorems -/

/-- No sequence of 4 all-no thresholds `a₀, a₁, a₂, a₃` can keep both children bounded by
`2 ^ (13 - j)` at every step `j ∈ {0, 1, 2, 3}`. -/
theorem no_four_all_no_splits :
    ¬ ∃ a₀ a₁ a₂ a₃ : Vec,
      GoodSplit [] a₀ 8192 ∧
      GoodSplit [a₀] a₁ 4096 ∧
      GoodSplit [a₁, a₀] a₂ 2048 ∧
      GoodSplit [a₂, a₁, a₀] a₃ 1024 := by
  rintro ⟨a₀, a₁, a₂, a₃, hg0, hg1, hg2, hg3⟩
  obtain ⟨σ₀, h0⟩ := step0_classify a₀ hg0
  have hg1' := goodSplit_map_perm σ₀ [a₀] a₁ 4096 hg1
  have hg2' := goodSplit_map_perm σ₀ [a₁, a₀] a₂ 2048 hg2
  have hg3' := goodSplit_map_perm σ₀ [a₂, a₁, a₀] a₃ 1024 hg3
  simp only [List.map_cons, List.map_nil] at hg1' hg2' hg3'
  set b₁ : Vec := permVec σ₀ a₁
  set b₂ : Vec := permVec σ₀ a₂
  set b₃ : Vec := permVec σ₀ a₃
  rcases h0 with h0 | h0
  · rw [h0] at hg1'
    exact step1A_none b₁ hg1'
  · rw [h0] at hg1' hg2' hg3'
    obtain ⟨σ₁, hfix₁, h1⟩ := step1B_classify b₁ hg1'
    have hg2'' := goodSplit_map_perm σ₁ [b₁, v_000111] b₂ 2048 hg2'
    have hg3'' := goodSplit_map_perm σ₁ [b₂, b₁, v_000111] b₃ 1024 hg3'
    simp only [List.map_cons, List.map_nil, hfix₁] at hg2'' hg3''
    set c₂ : Vec := permVec σ₁ b₂
    set c₃ : Vec := permVec σ₁ b₃
    rcases h1 with h1 | h1 | h1
    · rw [h1] at hg2'' hg3''
      obtain ⟨σ₂, hfix2_0, hfix2_1, h2⟩ := step2A_classify c₂ hg2''
      have hg3''' := goodSplit_map_perm σ₂ [c₂, v_001001, v_000111] c₃ 1024 hg3''
      simp only [List.map_cons, List.map_nil, hfix2_0, hfix2_1] at hg3'''
      set d₃ : Vec := permVec σ₂ c₃
      rcases h2 with h2 | h2 | h2
      · rw [h2] at hg3'''; exact step3_H11_none d₃ hg3'''
      · rw [h2] at hg3'''; exact step3_H12_none d₃ hg3'''
      · rw [h2] at hg3'''; exact step3_H13_none d₃ hg3'''
    · rw [h1] at hg2'' hg3''
      rcases step2B_classify c₂ hg2'' with h2 | h2
      · rw [h2] at hg3''; exact step3_H21_none c₃ hg3''
      · rw [h2] at hg3''; exact step3_H22_none c₃ hg3''
    · rw [h1] at hg2''
      exact step2C_none c₂ hg2''

#print axioms no_four_all_no_splits

/-- No deterministic adaptive binary decision tree of depth `≤ 14` can identify every
vector in `{0, 1, 2, 3, 4}⁶` using the coordinate dominance oracle. -/
theorem no_depth_14_tree (t : DecisionTree 5 6) (hv : t.Valid) : ¬ t.depth ≤ 14 := by
  intro hd
  exact no_four_all_no_splits (depth_14_implies_four_good_splits t hv hd)

#print axioms no_depth_14_tree

/-- Combinatorial lower bound: every valid decision tree for 6 base-5 digits requires
at least 15 queries in the worst case (`T_5(6) ≥ 15`). -/
theorem depth_ge_15 (t : DecisionTree 5 6) (hv : t.Valid) : 15 ≤ t.depth := by
  have h := no_depth_14_tree t hv
  omega

#print axioms depth_ge_15

/-! ## Section 11: Matching Upper Bound via Three 2-Digit Depth-5 Trees (`T_5(6) = 15`) -/

/-- Construct a 2-digit base-5 vector. -/
def mkVec2 (x0 x1 : Fin 5) : DigitVec 5 2 := fun i =>
  if i.val = 0 then x0 else x1

/-- Query `y ∈ {1, 2, 3, 4}` in 2 steps for a known `x`. -/
def treeY14 (x : Fin 5) : DecisionTree 5 2 :=
  DecisionTree.node (mkVec2 0 3)
    (DecisionTree.node (mkVec2 0 4)
      (DecisionTree.leaf (mkVec2 x 4))
      (DecisionTree.leaf (mkVec2 x 3)))
    (DecisionTree.node (mkVec2 0 2)
      (DecisionTree.leaf (mkVec2 x 2))
      (DecisionTree.leaf (mkVec2 x 1)))

/-- Query `y ∈ {2, 3, 4}` in 2 steps for a known `x`. -/
def treeY24 (x : Fin 5) : DecisionTree 5 2 :=
  DecisionTree.node (mkVec2 0 3)
    (DecisionTree.node (mkVec2 0 4)
      (DecisionTree.leaf (mkVec2 x 4))
      (DecisionTree.leaf (mkVec2 x 3)))
    (DecisionTree.leaf (mkVec2 x 2))

/-- The optimal depth-5 decision tree for two base-5 digits (`T_5(2) = 5`). -/
def tree5_2 : DecisionTree 5 2 :=
  DecisionTree.node (mkVec2 2 1)
    -- YES: x ∈ {2, 3, 4}, y ∈ {1, 2, 3, 4} (depth 4)
    (DecisionTree.node (mkVec2 3 0)
      (DecisionTree.node (mkVec2 4 0) (treeY14 4) (treeY14 3))
      (treeY14 2))
    -- NO: ¬(x ≥ 2 ∧ y ≥ 1) (depth 4)
    (DecisionTree.node (mkVec2 0 2)
      -- YES: x ∈ {0, 1}, y ∈ {2, 3, 4} (depth 3)
      (DecisionTree.node (mkVec2 1 0) (treeY24 1) (treeY24 0))
      -- NO: y ∈ {0, 1} ∧ ¬(x ≥ 2 ∧ y ≥ 1) (depth 3)
      (DecisionTree.node (mkVec2 2 0)
        -- YES: x ∈ {2, 3, 4}, y = 0 (depth 2)
        (DecisionTree.node (mkVec2 3 0)
          (DecisionTree.node (mkVec2 4 0)
            (DecisionTree.leaf (mkVec2 4 0))
            (DecisionTree.leaf (mkVec2 3 0)))
          (DecisionTree.leaf (mkVec2 2 0)))
        -- NO: x ∈ {0, 1}, y ∈ {0, 1} (depth 2)
        (DecisionTree.node (mkVec2 1 0)
          (DecisionTree.node (mkVec2 0 1)
            (DecisionTree.leaf (mkVec2 1 1))
            (DecisionTree.leaf (mkVec2 1 0)))
          (DecisionTree.node (mkVec2 0 1)
            (DecisionTree.leaf (mkVec2 0 1))
            (DecisionTree.leaf (mkVec2 0 0))))))

lemma tree5_2_depth : tree5_2.depth = 5 := rfl

lemma tree5_2_valid_aux : ∀ i : Fin 2, ∀ a b : Fin 5,
    tree5_2.eval (mkVec2 a b) i = mkVec2 a b i := by decide

lemma tree5_2_valid : tree5_2.Valid := by
  intro x
  have hx : x = mkVec2 (x 0) (x 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  funext i
  exact tree5_2_valid_aux i (x 0) (x 1)

/-- Embed a 2-digit threshold `(a, b)` into coordinates `(i, j)` of a 6-digit query,
with threshold `0` on all other coordinates. -/
def pairQuery (i j : Fin 6) (a b : Fin 5) : Vec := fun m =>
  if m = i then a else if m = j then b else 0

lemma dom_pairQuery (i j : Fin 6) (hij : i ≠ j) (a b : Fin 5) (x : Vec) :
    Dom (pairQuery i j a b) x ↔ a ≤ x i ∧ b ≤ x j := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hi := h i; simpa [pairQuery] using hi
    · have hj := h j; simpa [pairQuery, hij.symm] using hj
  · rintro ⟨ha, hb⟩ m
    unfold pairQuery
    split_ifs with h1 h2
    · subst h1; exact ha
    · subst h2; exact hb
    · exact Nat.zero_le (x m).val

lemma dom_vec2_iff (q : DigitVec 5 2) (u v : Fin 5) :
    Dom q (mkVec2 u v) ↔ q 0 ≤ u ∧ q 1 ≤ v := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ m
    fin_cases m
    · exact h0
    · exact h1

/-- Run a 2-digit decision tree on coordinates `(i, j)` and continue with `k`. -/
def liftPair (i j : Fin 6) (k : Fin 5 → Fin 5 → DecisionTree 5 6) :
    DecisionTree 5 2 → DecisionTree 5 6
  | DecisionTree.leaf ans => k (ans 0) (ans 1)
  | DecisionTree.node q y n =>
      DecisionTree.node (pairQuery i j (q 0) (q 1)) (liftPair i j k y) (liftPair i j k n)

lemma eval_liftPair (i j : Fin 6) (hij : i ≠ j) (k : Fin 5 → Fin 5 → DecisionTree 5 6)
    (t : DecisionTree 5 2) (x : Vec) :
    (liftPair i j k t).eval x =
      (k (t.eval (mkVec2 (x i) (x j)) 0) (t.eval (mkVec2 (x i) (x j)) 1)).eval x := by
  induction t with
  | leaf ans => rfl
  | node q y n ihy ihn =>
    simp only [liftPair, DecisionTree.eval]
    have hiff : Dom (pairQuery i j (q 0) (q 1)) x ↔ Dom q (mkVec2 (x i) (x j)) :=
      (dom_pairQuery i j hij (q 0) (q 1) x).trans (dom_vec2_iff q (x i) (x j)).symm
    by_cases hd : Dom (pairQuery i j (q 0) (q 1)) x
    · rw [if_pos hd, if_pos (hiff.mp hd)]
      exact ihy
    · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h))]
      exact ihn

lemma depth_liftPair (i j : Fin 6) (k : Fin 5 → Fin 5 → DecisionTree 5 6)
    (t : DecisionTree 5 2) (d : Nat) (hk : ∀ a b, (k a b).depth ≤ d) :
    (liftPair i j k t).depth ≤ t.depth + d := by
  induction t with
  | leaf ans =>
    simpa [liftPair, DecisionTree.depth] using hk (ans 0) (ans 1)
  | node q y n ihy ihn =>
    simp only [liftPair, DecisionTree.depth]
    have h1 : y.depth ≤ max y.depth n.depth := Nat.le_max_left _ _
    have h2 : n.depth ≤ max y.depth n.depth := Nat.le_max_right _ _
    have hm : max (liftPair i j k y).depth (liftPair i j k n).depth ≤ max y.depth n.depth + d :=
      max_le (by omega) (by omega)
    omega

/-- A depth-15 decision tree for 6 base-5 digits built from three independent copies of `tree5_2`. -/
def tree5_6 : DecisionTree 5 6 :=
  liftPair 0 1 (fun x0 x1 =>
    liftPair 2 3 (fun x2 x3 =>
      liftPair 4 5 (fun x4 x5 =>
        DecisionTree.leaf (mkVec x0 x1 x2 x3 x4 x5))
      tree5_2)
    tree5_2)
  tree5_2

lemma tree5_6_valid : tree5_6.Valid := by
  intro x
  unfold tree5_6
  rw [eval_liftPair 0 1 (by decide), tree5_2_valid]
  rw [eval_liftPair 2 3 (by decide), tree5_2_valid]
  rw [eval_liftPair 4 5 (by decide), tree5_2_valid]
  exact mkVec_eq_self x

lemma tree5_6_depth_le : tree5_6.depth ≤ 15 := by
  unfold tree5_6
  have h45 : ∀ x0 x1 x2 x3 : Fin 5,
      (liftPair 4 5 (fun x4 x5 => DecisionTree.leaf (mkVec x0 x1 x2 x3 x4 x5)) tree5_2).depth ≤ 5 := by
    intro x0 x1 x2 x3
    have h := depth_liftPair 4 5 (fun x4 x5 => DecisionTree.leaf (mkVec x0 x1 x2 x3 x4 x5))
      tree5_2 0 (fun _ _ => le_refl 0)
    rw [tree5_2_depth] at h
    exact h
  have h23 : ∀ x0 x1 : Fin 5,
      (liftPair 2 3 (fun x2 x3 =>
        liftPair 4 5 (fun x4 x5 => DecisionTree.leaf (mkVec x0 x1 x2 x3 x4 x5)) tree5_2)
        tree5_2).depth ≤ 10 := by
    intro x0 x1
    have h := depth_liftPair 2 3 _ tree5_2 5 (h45 x0 x1)
    rw [tree5_2_depth] at h
    exact h
  have h01 := depth_liftPair 0 1 _ tree5_2 10 h23
  rw [tree5_2_depth] at h01
  exact h01

/-- There exists a valid decision tree for 6 base-5 digits of exact depth 15. -/
theorem exists_depth_15_tree : ∃ t : DecisionTree 5 6, t.Valid ∧ t.depth = 15 := by
  refine ⟨tree5_6, tree5_6_valid, ?_⟩
  exact le_antisymm tree5_6_depth_le (depth_ge_15 tree5_6 tree5_6_valid)

#print axioms exists_depth_15_tree

/-- Exact six-digit query complexity in the coordinate dominance oracle: `T_5(6) = 15`. -/
theorem T_five_six : T 5 6 = 15 := by
  unfold T
  apply le_antisymm
  · apply Nat.sInf_le
    obtain ⟨t, ht, hd⟩ := exists_depth_15_tree
    exact ⟨t, ht, le_of_eq hd⟩
  · apply le_csInf
    · obtain ⟨t, ht, hd⟩ := exists_depth_15_tree
      exact ⟨15, t, ht, le_of_eq hd⟩
    · rintro k ⟨t, ht, hd⟩
      exact le_trans (depth_ge_15 t ht) hd

#print axioms T_five_six

end SixDigits
