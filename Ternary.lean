import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Ternary

/-- A deterministic adaptive binary decision tree for identifying an unknown ternary vector
`x : Fin d → Fin 3` using coordinatewise threshold queries `∀ i : Fin d, a i ≤ x i`. -/
inductive DecisionTree (d : ℕ) where
  | leaf (ans : Fin d → Fin 3) : DecisionTree d
  | node (query : Fin d → Fin 3) (yes no : DecisionTree d) : DecisionTree d

/-- Evaluate a decision tree on an input vector `x : Fin d → Fin 3`.
At an internal node with threshold vector `a`, branch to `yes` iff `a i ≤ x i` for every `i`. -/
def DecisionTree.eval {d : ℕ} : DecisionTree d → (Fin d → Fin 3) → (Fin d → Fin 3)
  | .leaf ans, _ => ans
  | .node a yes no, x =>
    if ∀ i : Fin d, a i ≤ x i then yes.eval x else no.eval x

/-- Number of threshold queries made by `t` on input `x`. -/
def DecisionTree.depth {d : ℕ} : DecisionTree d → (Fin d → Fin 3) → ℕ
  | .leaf _, _ => 0
  | .node a yes no, x =>
    1 + if ∀ i : Fin d, a i ≤ x i then yes.depth x else no.depth x

/-- Worst-case number of threshold queries made by `t` (height of the binary tree). -/
def DecisionTree.height {d : ℕ} : DecisionTree d → ℕ
  | .leaf _ => 0
  | .node _ yes no => 1 + max yes.height no.height

/-- A decision tree is correct if it identifies every ternary vector `x : Fin d → Fin 3`. -/
def DecisionTree.Correct {d : ℕ} (t : DecisionTree d) : Prop :=
  ∀ x : Fin d → Fin 3, t.eval x = x

lemma DecisionTree.depth_le_height {d : ℕ} (t : DecisionTree d) (x : Fin d → Fin 3) :
    t.depth x ≤ t.height := by
  induction t with
  | leaf _ => exact le_rfl
  | node a yes no ihyes ihno =>
    dsimp only [DecisionTree.depth, DecisionTree.height]
    by_cases h : ∀ i : Fin d, a i ≤ x i
    · rw [if_pos h]
      have h1 : yes.depth x ≤ max yes.height no.height := le_trans ihyes (le_max_left _ _)
      omega
    · rw [if_neg h]
      have h1 : no.depth x ≤ max yes.height no.height := le_trans ihno (le_max_right _ _)
      omega

/-! ### Elementary `Fin 3` helpers -/

private lemma fin3_val_zero : (0 : Fin 3).val = 0 := by decide
private lemma fin3_val_one : (1 : Fin 3).val = 1 := by decide
private lemma fin3_val_two : (2 : Fin 3).val = 2 := by decide

private lemma fin3_le_iff (a b : Fin 3) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

private lemma fin3_zero_le (v : Fin 3) : (0 : Fin 3) ≤ v := by
  rw [fin3_le_iff, fin3_val_zero]
  exact Nat.zero_le v.val

private lemma fin3_le_one_of_ne_two {v : Fin 3} (h : v ≠ 2) : v ≤ 1 := by
  rw [fin3_le_iff, fin3_val_one]
  have hv : v.val < 3 := v.isLt
  have hne : v.val ≠ 2 := fun h2 => h (Fin.ext (h2.trans fin3_val_two.symm))
  omega

private lemma fin3_eq_two_of_two_le {v : Fin 3} (h : (2 : Fin 3) ≤ v) : v = 2 := by
  rw [fin3_le_iff, fin3_val_two] at h
  have hv : v.val < 3 := v.isLt
  exact Fin.ext (by rw [fin3_val_two]; omega)

private lemma fin3_eq_zero_or_one_of_le_one {v : Fin 3} (h : v ≤ 1) : v = 0 ∨ v = 1 := by
  rw [fin3_le_iff, fin3_val_one] at h
  by_cases h0 : v.val = 0
  · exact Or.inl (Fin.ext (h0.trans fin3_val_zero.symm))
  · exact Or.inr (Fin.ext (by rw [fin3_val_one]; omega))

private lemma fin3_eq_zero_of_not_one_le {v : Fin 3} (h : ¬ ((1 : Fin 3) ≤ v)) : v = 0 := by
  rw [fin3_le_iff, fin3_val_one] at h
  exact Fin.ext (by rw [fin3_val_zero]; omega)

private lemma fin3_eq_one_of_one_le_not_two_le {v : Fin 3}
    (h1 : (1 : Fin 3) ≤ v) (h2 : ¬ ((2 : Fin 3) ≤ v)) : v = 1 := by
  rw [fin3_le_iff, fin3_val_one] at h1
  rw [fin3_le_iff, fin3_val_two] at h2
  exact Fin.ext (by rw [fin3_val_one]; omega)

/-! ### Coordinate modification and `Finset` helpers -/

/-- Replace coordinate `i` of `x` by `v`. -/
def setCoord {d : ℕ} (x : Fin d → Fin 3) (i : Fin d) (v : Fin 3) (j : Fin d) : Fin 3 :=
  if j = i then v else x j

/-- Single-coordinate threshold query: threshold `v` at `i` and `0` elsewhere. -/
def singleQuery {d : ℕ} (i : Fin d) (v : Fin 3) (j : Fin d) : Fin 3 :=
  if j = i then v else 0

private lemma forall_singleQuery_le {d : ℕ} (i : Fin d) (v : Fin 3) (x : Fin d → Fin 3) :
    (∀ j : Fin d, singleQuery i v j ≤ x j) ↔ v ≤ x i := by
  constructor
  · intro h
    have hi := h i
    rw [singleQuery, if_pos rfl] at hi
    exact hi
  · intro h j
    by_cases hji : j = i
    · rw [hji, singleQuery, if_pos rfl]
      exact h
    · rw [singleQuery, if_neg hji]
      exact fin3_zero_le (x j)

private lemma finset_eq_singleton_of_card_eq_one {α : Type*} [DecidableEq α]
    {s : Finset α} (h : s.card = 1) : ∃ i : α, s = {i} := by
  have hpos : 0 < s.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  refine ⟨i, ?_⟩
  have her : (s.erase i).card = 0 := by
    have := Finset.card_erase_of_mem hi
    omega
  ext j
  rw [Finset.mem_singleton]
  constructor
  · intro hj
    by_contra hji
    have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
    have hpos' : 0 < (s.erase i).card := Finset.card_pos.mpr ⟨j, hj'⟩
    omega
  · intro hji
    exact hji ▸ hi

private lemma card_compl_union_le {d : ℕ} (A B : Finset (Fin d)) :
    (Finset.univ \ A).card ≤ (Finset.univ \ (A ∪ B)).card + B.card := by
  have hsub : Finset.univ \ A ⊆ (Finset.univ \ (A ∪ B)) ∪ B := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_union]
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · exact Or.inl ⟨hx.1, fun h => h.elim hx.2 hxB⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private lemma card_compl_insert_le {d : ℕ} (A : Finset (Fin d)) (i : Fin d) :
    (Finset.univ \ A).card ≤ (Finset.univ \ insert i A).card + 1 := by
  have hsub : Finset.univ \ A ⊆ insert i (Finset.univ \ insert i A) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_insert]
    by_cases hxi : x = i
    · exact Or.inl hxi
    · exact Or.inr ⟨hx.1, fun h => h.elim hxi hx.2⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-! ### Adversary state and active-pool lower bound (`T_3(d) ≥ 2 * d`) -/

/-- Coordinates `i` where query `a` has its unique threshold `2` (all other coordinates `≤ 1`). -/
def uniqueTwoSet {d : ℕ} (a : Fin d → Fin 3) : Finset (Fin d) :=
  Finset.univ.filter (fun i => a i = 2 ∧ ∀ j : Fin d, j ≠ i → a j ≤ 1)

private lemma uniqueTwoSet_card_le_one {d : ℕ} (a : Fin d → Fin 3) :
    (uniqueTwoSet a).card ≤ 1 := by
  by_cases h0 : (uniqueTwoSet a).card = 0
  · omega
  · have hpos : 0 < (uniqueTwoSet a).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hsub : uniqueTwoSet a ⊆ {i} := by
      intro j hj
      rw [Finset.mem_singleton]
      rw [uniqueTwoSet, Finset.mem_filter] at hi hj
      by_contra hne
      have hle : a j ≤ 1 := hi.2.2 j hne
      have h2 : a j = 2 := hj.2.1
      rw [h2] at hle
      exact (by decide : ¬ ((2 : Fin 3) ≤ 1)) hle
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    exact hle

/-- Adversary state tracking assigned zeros, assigned ones, active recorded pools of free
coordinates (each of size at least two, requiring at least one zero), and coordinates already
blocked from promotion to `2` by a previous unique-`2` query. -/
structure AdvState (d : ℕ) where
  zeros : Finset (Fin d)
  ones : Finset (Fin d)
  pools : Finset (Finset (Fin d))
  blocked : Finset (Fin d)
  disj : Disjoint zeros ones
  pools_sub : ∀ P ∈ pools, P ⊆ Finset.univ \ (zeros ∪ ones)
  pools_card : ∀ P ∈ pools, 2 ≤ P.card

/-- Unassigned (free) coordinates in state `s`. -/
def AdvState.free {d : ℕ} (s : AdvState d) : Finset (Fin d) :=
  Finset.univ \ (s.zeros ∪ s.ones)

/-- Initial adversary state before any queries are answered. -/
def AdvState.init (d : ℕ) : AdvState d where
  zeros := ∅
  ones := ∅
  pools := ∅
  blocked := ∅
  disj := by
    rw [Finset.disjoint_left]
    intro a ha
    simp at ha
  pools_sub := by
    intro P hP
    simp at hP
  pools_card := by
    intro P hP
    simp at hP

/-- Vectors `x : Fin d → Fin 3` guaranteed to remain consistent with adversary state `s`.
Only vectors with at most one coordinate equal to `2` (and never on `blocked`) are needed. -/
def AdvState.Admissible {d : ℕ} (s : AdvState d) (x : Fin d → Fin 3) : Prop :=
  (∀ i ∈ s.zeros, x i = 0) ∧
  (∀ i ∈ s.ones, (1 : Fin 3) ≤ x i) ∧
  (∀ P ∈ s.pools, ∃ i ∈ P, x i = 0) ∧
  (∀ i ∈ s.blocked, x i ≤ 1) ∧
  (∀ i j : Fin d, x i = 2 → x j = 2 → i = j)

/-- Canonical binary vector consistent with `s`: `1` on `s.ones` and `0` elsewhere. -/
def AdvState.baseVec {d : ℕ} (s : AdvState d) (j : Fin d) : Fin 3 :=
  if j ∈ s.ones then 1 else 0

private lemma AdvState.baseVec_admissible {d : ℕ} (s : AdvState d) :
    s.Admissible s.baseVec := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hni : i ∉ s.ones := Finset.disjoint_left.mp s.disj hi
    rw [AdvState.baseVec, if_neg hni]
  · intro i hi
    rw [AdvState.baseVec, if_pos hi]

  · intro P hP
    have hcard : 2 ≤ P.card := s.pools_card P hP
    have hpos : 0 < P.card := by omega
    obtain ⟨i, hiP⟩ := Finset.card_pos.mp hpos
    have hifree : i ∈ Finset.univ \ (s.zeros ∪ s.ones) := s.pools_sub P hP hiP
    rw [Finset.mem_sdiff, Finset.mem_union] at hifree
    have hni : i ∉ s.ones := fun h => hifree.2 (Or.inr h)
    exact ⟨i, hiP, by rw [AdvState.baseVec, if_neg hni]⟩
  · intro i _
    by_cases hi : i ∈ s.ones
    · rw [AdvState.baseVec, if_pos hi]

    · rw [AdvState.baseVec, if_neg hi]
      exact fin3_zero_le 1
  · intro i _ hi _
    exfalso
    by_cases hio : i ∈ s.ones
    · rw [AdvState.baseVec, if_pos hio] at hi
      exact (by decide : (1 : Fin 3) ≠ 2) hi
    · rw [AdvState.baseVec, if_neg hio] at hi
      exact (by decide : (0 : Fin 3) ≠ 2) hi

/-- Core inductive potential bound for the active-pool adversary:
for every subtree `t` that is correct on all `s`-admissible vectors, there exists an
`s`-admissible vector `x` whose query depth satisfies
`s.free.card + (univ \ (s.zeros ∪ s.blocked)).card ≤ t.depth x + s.pools.card`. -/
theorem lower_bound_depth_aux {d : ℕ} (t : DecisionTree d) :
    ∀ (s : AdvState d),
      (∀ x : Fin d → Fin 3, s.Admissible x → t.eval x = x) →
      ∃ x : Fin d → Fin 3, s.Admissible x ∧
        s.free.card + (Finset.univ \ (s.zeros ∪ s.blocked)).card ≤ t.depth x + s.pools.card := by
  induction t with
  | leaf ans =>
    intro s hcorr
    have hbase_adm : s.Admissible s.baseVec := s.baseVec_admissible
    have hbase_eq : ans = s.baseVec := hcorr s.baseVec hbase_adm
    have hfree_empty : s.free = ∅ := by
      ext i
      constructor
      · intro hi
        exfalso
        have hi' : i ∈ Finset.univ ∧ ¬ (i ∈ s.zeros ∨ i ∈ s.ones) := by
          simpa only [AdvState.free, Finset.mem_sdiff, Finset.mem_union] using hi
        have hiz : i ∉ s.zeros := fun h => hi'.2 (Or.inl h)
        have hio : i ∉ s.ones := fun h => hi'.2 (Or.inr h)
        let x1 : Fin d → Fin 3 := setCoord s.baseVec i 1
        have hx1_adm : s.Admissible x1 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro j hj
            have hji : j ≠ i := fun h => hiz (h ▸ hj)
            have hjo : j ∉ s.ones := Finset.disjoint_left.mp s.disj hj
            dsimp only [x1]
            rw [setCoord, if_neg hji, AdvState.baseVec, if_neg hjo]
          · intro j hj
            dsimp only [x1]
            rw [setCoord]
            by_cases hji : j = i
            · rw [if_pos hji]

            · rw [if_neg hji, AdvState.baseVec, if_pos hj]

          · intro P hP
            have hcard : 2 ≤ P.card := s.pools_card P hP
            obtain ⟨j, hjP, hji⟩ : ∃ j ∈ P, j ≠ i := by
              by_cases hiP : i ∈ P
              · have he : (P.erase i).card = P.card - 1 := Finset.card_erase_of_mem hiP
                have hpos : 0 < (P.erase i).card := by omega
                obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
                rw [Finset.mem_erase] at hj
                exact ⟨j, hj.2, hj.1⟩
              · have hpos : 0 < P.card := by omega
                obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
                exact ⟨j, hj, fun h => hiP (h ▸ hj)⟩
            have hjfree : j ∈ Finset.univ \ (s.zeros ∪ s.ones) := s.pools_sub P hP hjP
            rw [Finset.mem_sdiff, Finset.mem_union] at hjfree
            have hjo : j ∉ s.ones := fun h => hjfree.2 (Or.inr h)
            refine ⟨j, hjP, ?_⟩
            dsimp only [x1]
            rw [setCoord, if_neg hji, AdvState.baseVec, if_neg hjo]
          · intro j _
            dsimp only [x1]
            rw [setCoord]
            by_cases hji : j = i
            · rw [if_pos hji]

            · rw [if_neg hji]
              by_cases hjo : j ∈ s.ones
              · rw [AdvState.baseVec, if_pos hjo]

              · rw [AdvState.baseVec, if_neg hjo]
                exact fin3_zero_le 1
          · intro j _ hj _
            exfalso
            dsimp only [x1] at hj
            rw [setCoord] at hj
            by_cases hji : j = i
            · rw [if_pos hji] at hj
              exact (by decide : (1 : Fin 3) ≠ 2) hj
            · rw [if_neg hji] at hj
              by_cases hjo : j ∈ s.ones
              · rw [AdvState.baseVec, if_pos hjo] at hj
                exact (by decide : (1 : Fin 3) ≠ 2) hj
              · rw [AdvState.baseVec, if_neg hjo] at hj
                exact (by decide : (0 : Fin 3) ≠ 2) hj
        have hx1_eq : ans = x1 := hcorr x1 hx1_adm
        have hsame : s.baseVec i = x1 i := congrFun (hbase_eq.symm.trans hx1_eq) i
        have h0 : s.baseVec i = 0 := by rw [AdvState.baseVec, if_neg hio]
        have h1 : x1 i = 1 := by dsimp only [x1]; rw [setCoord, if_pos rfl]
        rw [h0, h1] at hsame
        exact (by decide : (0 : Fin 3) ≠ 1) hsame
      · intro hi
        simp at hi
    have hunblocked_empty : Finset.univ \ (s.zeros ∪ s.blocked) = ∅ := by
      ext i
      constructor
      · intro hi
        exfalso
        rw [Finset.mem_sdiff, Finset.mem_union] at hi
        have hiz : i ∉ s.zeros := fun h => hi.2 (Or.inl h)
        have hib : i ∉ s.blocked := fun h => hi.2 (Or.inr h)
        have hio : i ∈ s.ones := by
          by_contra hnio
          have hifree : i ∈ s.free := by
            rw [AdvState.free, Finset.mem_sdiff, Finset.mem_union]
            exact ⟨Finset.mem_univ i, fun h => h.elim hiz hnio⟩
          rw [hfree_empty] at hifree
          simp at hifree
        let x2 : Fin d → Fin 3 := setCoord s.baseVec i 2
        have hx2_adm : s.Admissible x2 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro j hj
            have hji : j ≠ i := fun h => hiz (h ▸ hj)
            have hjo : j ∉ s.ones := Finset.disjoint_left.mp s.disj hj
            dsimp only [x2]
            rw [setCoord, if_neg hji, AdvState.baseVec, if_neg hjo]
          · intro j hj
            dsimp only [x2]
            rw [setCoord]
            by_cases hji : j = i
            · rw [if_pos hji]
              exact (by decide : (1 : Fin 3) ≤ 2)
            · rw [if_neg hji, AdvState.baseVec, if_pos hj]

          · intro P hP
            exfalso
            have hcard : 2 ≤ P.card := s.pools_card P hP
            have hpos : 0 < P.card := by omega
            obtain ⟨j, hjP⟩ := Finset.card_pos.mp hpos
            have hjfree : j ∈ s.free := s.pools_sub P hP hjP
            rw [hfree_empty] at hjfree
            simp at hjfree
          · intro j hj
            have hji : j ≠ i := fun h => hib (h ▸ hj)
            dsimp only [x2]
            rw [setCoord, if_neg hji]
            by_cases hjo : j ∈ s.ones
            · rw [AdvState.baseVec, if_pos hjo]

            · rw [AdvState.baseVec, if_neg hjo]
              exact fin3_zero_le 1
          · intro j k hj hk
            have hji : j = i := by
              by_contra hne
              dsimp only [x2] at hj
              rw [setCoord, if_neg hne] at hj
              by_cases hjo : j ∈ s.ones
              · rw [AdvState.baseVec, if_pos hjo] at hj
                exact (by decide : (1 : Fin 3) ≠ 2) hj
              · rw [AdvState.baseVec, if_neg hjo] at hj
                exact (by decide : (0 : Fin 3) ≠ 2) hj
            have hki : k = i := by
              by_contra hne
              dsimp only [x2] at hk
              rw [setCoord, if_neg hne] at hk
              by_cases hko : k ∈ s.ones
              · rw [AdvState.baseVec, if_pos hko] at hk
                exact (by decide : (1 : Fin 3) ≠ 2) hk
              · rw [AdvState.baseVec, if_neg hko] at hk
                exact (by decide : (0 : Fin 3) ≠ 2) hk
            exact hji.trans hki.symm
        have hx2_eq : ans = x2 := hcorr x2 hx2_adm
        have hsame : s.baseVec i = x2 i := congrFun (hbase_eq.symm.trans hx2_eq) i
        have h1 : s.baseVec i = 1 := by rw [AdvState.baseVec, if_pos hio]
        have h2 : x2 i = 2 := by dsimp only [x2]; rw [setCoord, if_pos rfl]
        rw [h1, h2] at hsame
        exact (by decide : (1 : Fin 3) ≠ 2) hsame
      · intro hi
        simp at hi
    refine ⟨s.baseVec, hbase_adm, ?_⟩
    rw [hfree_empty, hunblocked_empty, Finset.card_empty]
    omega
  | node a yes no ihyes ihno =>
    intro s hcorr
    by_cases h2 : ∃ k : Fin d, a k = 2
    · -- Case 1: query contains a threshold 2; answer no and block any unique-2 coordinate.
      let s' : AdvState d := {
        zeros := s.zeros
        ones := s.ones
        pools := s.pools
        blocked := s.blocked ∪ uniqueTwoSet a
        disj := s.disj
        pools_sub := s.pools_sub
        pools_card := s.pools_card
      }
      have hsub : ∀ x : Fin d → Fin 3, s'.Admissible x → s.Admissible x := by
        intro x hx
        rcases hx with ⟨h0, h1, hp, hb, hu⟩
        exact ⟨h0, h1, hp, fun i hi => hb i (Finset.mem_union.mpr (Or.inl hi)), hu⟩
      have hno : ∀ x : Fin d → Fin 3, s'.Admissible x → ¬ (∀ k : Fin d, a k ≤ x k) := by
        intro x hx hle
        rcases hx with ⟨_, _, _, hb, hu⟩
        obtain ⟨k0, hk0⟩ := h2
        have hxk0 : x k0 = 2 := fin3_eq_two_of_two_le (hk0 ▸ hle k0)
        have hk0_mem : k0 ∈ uniqueTwoSet a := by
          rw [uniqueTwoSet, Finset.mem_filter]
          refine ⟨Finset.mem_univ k0, hk0, fun j hjk => ?_⟩
          apply fin3_le_one_of_ne_two
          intro haj
          have hxj : x j = 2 := fin3_eq_two_of_two_le (haj ▸ hle j)
          exact hjk (hu j k0 hxj hxk0)
        have hle1 : x k0 ≤ 1 := hb k0 (Finset.mem_union.mpr (Or.inr hk0_mem))
        rw [hxk0] at hle1
        exact (by decide : ¬ ((2 : Fin 3) ≤ 1)) hle1
      have hcorr' : ∀ x : Fin d → Fin 3, s'.Admissible x → no.eval x = x := by
        intro x hx
        have h := hcorr x (hsub x hx)
        dsimp only [DecisionTree.eval] at h
        rw [if_neg (hno x hx)] at h
        exact h
      obtain ⟨x, hx, hbound⟩ := ihno s' hcorr'
      refine ⟨x, hsub x hx, ?_⟩
      have hdep : (DecisionTree.node a yes no).depth x = 1 + no.depth x := by
        dsimp only [DecisionTree.depth]
        rw [if_neg (hno x hx)]
      change s.free.card + (Finset.univ \ (s.zeros ∪ (s.blocked ∪ uniqueTwoSet a))).card ≤
          no.depth x + s.pools.card at hbound
      have hcard_u : (uniqueTwoSet a).card ≤ 1 := uniqueTwoSet_card_le_one a
      have hcompl : (Finset.univ \ (s.zeros ∪ s.blocked)).card ≤
          (Finset.univ \ (s.zeros ∪ (s.blocked ∪ uniqueTwoSet a))).card +
            (uniqueTwoSet a).card := by
        have heq : s.zeros ∪ (s.blocked ∪ uniqueTwoSet a) =
            (s.zeros ∪ s.blocked) ∪ uniqueTwoSet a :=
          (Finset.union_assoc s.zeros s.blocked (uniqueTwoSet a)).symm
        rw [heq]
        exact card_compl_union_le (s.zeros ∪ s.blocked) (uniqueTwoSet a)
      omega
    · -- All thresholds in `a` are 0 or 1.
      have ha_le_one : ∀ k : Fin d, a k ≤ 1 := fun k =>
        fin3_le_one_of_ne_two (fun hk => h2 ⟨k, hk⟩)
      by_cases hz : ∃ i ∈ s.zeros, a i = 1
      · -- Case 2: query tests a coordinate already assigned 0; answer no without state change.
        have hno : ∀ x : Fin d → Fin 3, s.Admissible x → ¬ (∀ k : Fin d, a k ≤ x k) := by
          intro x hx hle
          obtain ⟨i, hiz, hai⟩ := hz
          have hxi : x i = 0 := hx.1 i hiz
          have h10 : (1 : Fin 3) ≤ 0 := by
            have hi := hle i
            rw [hai, hxi] at hi
            exact hi
          exact (by decide : ¬ ((1 : Fin 3) ≤ 0)) h10
        have hcorr' : ∀ x : Fin d → Fin 3, s.Admissible x → no.eval x = x := by
          intro x hx
          have h := hcorr x hx
          dsimp only [DecisionTree.eval] at h
          rw [if_neg (hno x hx)] at h
          exact h
        obtain ⟨x, hx, hbound⟩ := ihno s hcorr'
        refine ⟨x, hx, ?_⟩
        have hdep : (DecisionTree.node a yes no).depth x = 1 + no.depth x := by
          dsimp only [DecisionTree.depth]
          rw [if_neg (hno x hx)]
        omega
      · have ha_zeros : ∀ i ∈ s.zeros, a i ≠ 1 := fun i hi hai => hz ⟨i, hi, hai⟩
        let S : Finset (Fin d) := s.free.filter (fun i => a i = 1)
        by_cases hS0 : S.card = 0
        · -- Case 3: no free coordinate has threshold 1; answer yes without state change.
          have hyes : ∀ x : Fin d → Fin 3, s.Admissible x → ∀ k : Fin d, a k ≤ x k := by
            intro x hx k
            rcases fin3_eq_zero_or_one_of_le_one (ha_le_one k) with h0 | h1
            · rw [h0]
              exact fin3_zero_le (x k)
            · rw [h1]
              have hkz : k ∉ s.zeros := fun h => ha_zeros k h h1
              have hkf : k ∉ s.free := by
                intro hkf
                have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hkf, h1⟩
                have hpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hkS⟩
                omega
              have hko : k ∈ s.ones := by
                by_contra hko
                apply hkf
                rw [AdvState.free, Finset.mem_sdiff, Finset.mem_union]
                exact ⟨Finset.mem_univ k, fun h => h.elim hkz hko⟩
              exact hx.2.1 k hko
          have hcorr' : ∀ x : Fin d → Fin 3, s.Admissible x → yes.eval x = x := by
            intro x hx
            have h := hcorr x hx
            dsimp only [DecisionTree.eval] at h
            rw [if_pos (hyes x hx)] at h
            exact h
          obtain ⟨x, hx, hbound⟩ := ihyes s hcorr'
          refine ⟨x, hx, ?_⟩
          have hdep : (DecisionTree.node a yes no).depth x = 1 + yes.depth x := by
            dsimp only [DecisionTree.depth]
            rw [if_pos (hyes x hx)]
          omega
        · by_cases hS2 : 2 ≤ S.card
          · -- Case 4: at least two free coordinates have threshold 1; answer no and record S.
            let s' : AdvState d := {
              zeros := s.zeros
              ones := s.ones
              pools := insert S s.pools
              blocked := s.blocked
              disj := s.disj
              pools_sub := by
                intro P hP
                rw [Finset.mem_insert] at hP
                rcases hP with rfl | hP
                · intro j hj
                  exact (Finset.mem_filter.mp hj).1
                · exact s.pools_sub P hP
              pools_card := by
                intro P hP
                rw [Finset.mem_insert] at hP
                rcases hP with rfl | hP
                · exact hS2
                · exact s.pools_card P hP
            }
            have hsub : ∀ x : Fin d → Fin 3, s'.Admissible x → s.Admissible x := by
              intro x hx
              rcases hx with ⟨h0, h1, hp, hb, hu⟩
              exact ⟨h0, h1, fun P hP => hp P (Finset.mem_insert_of_mem hP), hb, hu⟩
            have hno : ∀ x : Fin d → Fin 3, s'.Admissible x → ¬ (∀ k : Fin d, a k ≤ x k) := by
              intro x hx hle
              obtain ⟨i, hiS, hxi⟩ := hx.2.2.1 S (Finset.mem_insert_self S s.pools)
              have hai : a i = 1 := (Finset.mem_filter.mp hiS).2
              have h10 : (1 : Fin 3) ≤ 0 := by
                have hi := hle i
                rw [hai, hxi] at hi
                exact hi
              exact (by decide : ¬ ((1 : Fin 3) ≤ 0)) h10
            have hcorr' : ∀ x : Fin d → Fin 3, s'.Admissible x → no.eval x = x := by
              intro x hx
              have h := hcorr x (hsub x hx)
              dsimp only [DecisionTree.eval] at h
              rw [if_neg (hno x hx)] at h
              exact h
            obtain ⟨x, hx, hbound⟩ := ihno s' hcorr'
            refine ⟨x, hsub x hx, ?_⟩
            have hdep : (DecisionTree.node a yes no).depth x = 1 + no.depth x := by
              dsimp only [DecisionTree.depth]
              rw [if_neg (hno x hx)]
            change s.free.card + (Finset.univ \ (s.zeros ∪ s.blocked)).card ≤
                no.depth x + (insert S s.pools).card at hbound
            have hpins : (insert S s.pools).card ≤ s.pools.card + 1 :=
              Finset.card_insert_le S s.pools
            omega
          · -- Singleton free set `S = {i}`.
            have hS1 : S.card = 1 := by omega
            obtain ⟨i, hSi⟩ := finset_eq_singleton_of_card_eq_one hS1
            have hiS : i ∈ S := hSi ▸ Finset.mem_singleton_self i
            have hifree : i ∈ s.free := (Finset.mem_filter.mp hiS).1
            have hai : a i = 1 := (Finset.mem_filter.mp hiS).2
            have hi_not_zo : ¬ (i ∈ s.zeros ∨ i ∈ s.ones) := by
              have h := hifree
              rw [AdvState.free, Finset.mem_sdiff, Finset.mem_union] at h
              exact h.2
            have hi_not_zeros : i ∉ s.zeros := fun h => hi_not_zo (Or.inl h)
            have hi_not_ones : i ∉ s.ones := fun h => hi_not_zo (Or.inr h)
            have hfree_card : (s.free.erase i).card + 1 = s.free.card := by
              have he := Finset.card_erase_of_mem hifree
              have hpos : 0 < s.free.card := Finset.card_pos.mpr ⟨i, hifree⟩
              omega
            by_cases hpool : ∃ P ∈ s.pools, i ∈ P
            · -- Case 5: `i` occurs in a recorded pool; assign `x_i = 0`, answer no, erase pools with `i`.
              have hfree_eq : Finset.univ \ (insert i s.zeros ∪ s.ones) = s.free.erase i := by
                ext j
                simp only [AdvState.free, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
                  Finset.mem_erase, Finset.mem_univ, true_and]
                tauto
              let s' : AdvState d := {
                zeros := insert i s.zeros
                ones := s.ones
                pools := s.pools.filter (fun P => i ∉ P)
                blocked := s.blocked
                disj := by
                  rw [Finset.disjoint_left]
                  intro j hj
                  rw [Finset.mem_insert] at hj
                  rcases hj with rfl | hjz
                  · exact hi_not_ones
                  · exact Finset.disjoint_left.mp s.disj hjz
                pools_sub := by
                  intro P hP
                  rw [Finset.mem_filter] at hP
                  rw [hfree_eq]
                  intro j hjP
                  rw [Finset.mem_erase]
                  exact ⟨fun hji => hP.2 (hji ▸ hjP), s.pools_sub P hP.1 hjP⟩
                pools_card := by
                  intro P hP
                  rw [Finset.mem_filter] at hP
                  exact s.pools_card P hP.1
              }
              have hsub : ∀ x : Fin d → Fin 3, s'.Admissible x → s.Admissible x := by
                intro x hx
                rcases hx with ⟨h0, h1, hp, hb, hu⟩
                refine ⟨fun j hj => h0 j (Finset.mem_insert_of_mem hj), h1, ?_, hb, hu⟩
                intro P hP
                by_cases hiP : i ∈ P
                · exact ⟨i, hiP, h0 i (Finset.mem_insert_self i s.zeros)⟩
                · exact hp P (Finset.mem_filter.mpr ⟨hP, hiP⟩)
              have hno : ∀ x : Fin d → Fin 3, s'.Admissible x → ¬ (∀ k : Fin d, a k ≤ x k) := by
                intro x hx hle
                have hxi : x i = 0 := hx.1 i (Finset.mem_insert_self i s.zeros)
                have h10 : (1 : Fin 3) ≤ 0 := by
                  have hi := hle i
                  rw [hai, hxi] at hi
                  exact hi
                exact (by decide : ¬ ((1 : Fin 3) ≤ 0)) h10
              have hcorr' : ∀ x : Fin d → Fin 3, s'.Admissible x → no.eval x = x := by
                intro x hx
                have h := hcorr x (hsub x hx)
                dsimp only [DecisionTree.eval] at h
                rw [if_neg (hno x hx)] at h
                exact h
              obtain ⟨x, hx, hbound⟩ := ihno s' hcorr'
              refine ⟨x, hsub x hx, ?_⟩
              have hdep : (DecisionTree.node a yes no).depth x = 1 + no.depth x := by
                dsimp only [DecisionTree.depth]
                rw [if_neg (hno x hx)]
              have hpools_lt : (s.pools.filter (fun P => i ∉ P)).card + 1 ≤ s.pools.card := by
                obtain ⟨P0, hP0, hiP0⟩ := hpool
                have hsub_p : s.pools.filter (fun P => i ∉ P) ⊆ s.pools.erase P0 := by
                  intro Q hQ
                  rw [Finset.mem_filter] at hQ
                  rw [Finset.mem_erase]
                  exact ⟨fun hQP => hQ.2 (hQP ▸ hiP0), hQ.1⟩
                have hle_p := Finset.card_le_card hsub_p
                have he_p := Finset.card_erase_of_mem hP0
                have hpos_p : 0 < s.pools.card := Finset.card_pos.mpr ⟨P0, hP0⟩
                omega
              have hcompl : (Finset.univ \ (s.zeros ∪ s.blocked)).card ≤
                  (Finset.univ \ (insert i s.zeros ∪ s.blocked)).card + 1 := by
                have hiu : insert i s.zeros ∪ s.blocked = insert i (s.zeros ∪ s.blocked) := by
                  ext j
                  simp only [Finset.mem_union, Finset.mem_insert]
                  tauto
                rw [hiu]
                exact card_compl_insert_le (s.zeros ∪ s.blocked) i
              change (Finset.univ \ (insert i s.zeros ∪ s.ones)).card +
                  (Finset.univ \ (insert i s.zeros ∪ s.blocked)).card ≤
                  no.depth x + (s.pools.filter (fun P => i ∉ P)).card at hbound
              rw [hfree_eq] at hbound
              omega
            · -- Case 6: `i` occurs in no recorded pool; assign `x_i = 1` and answer yes.
              have hno_pool : ∀ P ∈ s.pools, i ∉ P := fun P hP hiP => hpool ⟨P, hP, hiP⟩
              have hfree_eq : Finset.univ \ (s.zeros ∪ insert i s.ones) = s.free.erase i := by
                ext j
                simp only [AdvState.free, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
                  Finset.mem_erase, Finset.mem_univ, true_and]
                tauto
              let s' : AdvState d := {
                zeros := s.zeros
                ones := insert i s.ones
                pools := s.pools
                blocked := s.blocked
                disj := by
                  rw [Finset.disjoint_left]
                  intro j hjz hjo
                  rw [Finset.mem_insert] at hjo
                  rcases hjo with rfl | hjo
                  · exact hi_not_zeros hjz
                  · exact Finset.disjoint_left.mp s.disj hjz hjo
                pools_sub := by
                  intro P hP
                  rw [hfree_eq]
                  intro j hjP
                  rw [Finset.mem_erase]
                  exact ⟨fun hji => hno_pool P hP (hji ▸ hjP), s.pools_sub P hP hjP⟩
                pools_card := s.pools_card
              }
              have hsub : ∀ x : Fin d → Fin 3, s'.Admissible x → s.Admissible x := by
                intro x hx
                rcases hx with ⟨h0, h1, hp, hb, hu⟩
                exact ⟨h0, fun j hj => h1 j (Finset.mem_insert_of_mem hj), hp, hb, hu⟩
              have hyes : ∀ x : Fin d → Fin 3, s'.Admissible x → ∀ k : Fin d, a k ≤ x k := by
                intro x hx k
                rcases fin3_eq_zero_or_one_of_le_one (ha_le_one k) with h0 | h1
                · rw [h0]
                  exact fin3_zero_le (x k)
                · rw [h1]
                  have hkz : k ∉ s.zeros := fun h => ha_zeros k h h1
                  have hko' : k ∈ insert i s.ones := by
                    by_cases hkf : k ∈ s.free
                    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hkf, h1⟩
                      rw [hSi, Finset.mem_singleton] at hkS
                      rw [hkS]
                      exact Finset.mem_insert_self i s.ones
                    · have hko : k ∈ s.ones := by
                        by_contra hko
                        apply hkf
                        rw [AdvState.free, Finset.mem_sdiff, Finset.mem_union]
                        exact ⟨Finset.mem_univ k, fun h => h.elim hkz hko⟩
                      exact Finset.mem_insert_of_mem hko
                  exact hx.2.1 k hko'
              have hcorr' : ∀ x : Fin d → Fin 3, s'.Admissible x → yes.eval x = x := by
                intro x hx
                have h := hcorr x (hsub x hx)
                dsimp only [DecisionTree.eval] at h
                rw [if_pos (hyes x hx)] at h
                exact h
              obtain ⟨x, hx, hbound⟩ := ihyes s' hcorr'
              refine ⟨x, hsub x hx, ?_⟩
              have hdep : (DecisionTree.node a yes no).depth x = 1 + yes.depth x := by
                dsimp only [DecisionTree.depth]
                rw [if_pos (hyes x hx)]
              change (Finset.univ \ (s.zeros ∪ insert i s.ones)).card +
                  (Finset.univ \ (s.zeros ∪ s.blocked)).card ≤
                  yes.depth x + s.pools.card at hbound
              rw [hfree_eq] at hbound
              omega

/-- Adaptive path-depth lower bound: every correct decision tree asks at least `2 * d`
coordinatewise threshold queries on some ternary input vector `x : Fin d → Fin 3`. -/
theorem ternary_lower_bound_depth (d : ℕ) (t : DecisionTree d) (ht : t.Correct) :
    ∃ x : Fin d → Fin 3, 2 * d ≤ t.depth x := by
  obtain ⟨x, _, hbound⟩ := lower_bound_depth_aux t (AdvState.init d) (fun y _ => ht y)
  refine ⟨x, ?_⟩
  have hfree : (AdvState.init d).free = Finset.univ := by
    change Finset.univ \ ((∅ : Finset (Fin d)) ∪ ∅) = Finset.univ
    simp
  have hunbl : Finset.univ \ ((AdvState.init d).zeros ∪ (AdvState.init d).blocked) = Finset.univ := by
    change Finset.univ \ ((∅ : Finset (Fin d)) ∪ ∅) = Finset.univ
    simp
  have hpools : (AdvState.init d).pools = ∅ := rfl
  rw [hfree, hunbl, hpools, Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hbound
  omega

#print axioms ternary_lower_bound_depth

/-- Full adaptive lower bound: every correct deterministic strategy on `{0, 1, 2}^d`
has worst-case query height at least `2 * d`. -/
theorem ternary_lower_bound (d : ℕ) (t : DecisionTree d) (ht : t.Correct) :
    2 * d ≤ t.height := by
  obtain ⟨x, hx⟩ := ternary_lower_bound_depth d t ht
  exact le_trans hx (t.depth_le_height x)

#print axioms ternary_lower_bound

/-! ### Matching upper bound (`T_3(d) ≤ 2 * d`) -/

/-- Coordinate-by-coordinate search tree determining the first `k` coordinates of `x`
while assuming coordinates `≥ k` already match `acc`. -/
def buildTree {d : ℕ} : (k : ℕ) → k ≤ d → (Fin d → Fin 3) → DecisionTree d
  | 0, _, acc => .leaf acc
  | k + 1, hk, acc =>
    let i : Fin d := ⟨k, hk⟩
    let hk' : k ≤ d := Nat.le_of_succ_le hk
    .node (singleQuery i 1)
      (.node (singleQuery i 2)
        (buildTree k hk' (setCoord acc i 2))
        (buildTree k hk' (setCoord acc i 1)))
      (buildTree k hk' (setCoord acc i 0))

private lemma buildTree_eval {d : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ d) (acc x : Fin d → Fin 3),
      (∀ j : Fin d, k ≤ j.val → acc j = x j) →
      (buildTree k hk acc).eval x = x
  | 0, _, acc, x, hacc => by
    dsimp only [buildTree, DecisionTree.eval]
    funext j
    exact hacc j (Nat.zero_le j.val)
  | k + 1, hk, acc, x, hacc => by
    let i : Fin d := ⟨k, hk⟩
    have hk' : k ≤ d := Nat.le_of_succ_le hk
    have hstep : ∀ v : Fin 3, x i = v →
        (∀ j : Fin d, k ≤ j.val → setCoord acc i v j = x j) := by
      intro v hv j hkj
      by_cases hji : j = i
      · rw [hji, setCoord, if_pos rfl, hv]
      · rw [setCoord, if_neg hji]
        have hne : j.val ≠ k := fun h => hji (Fin.ext h)
        exact hacc j (by omega)
    dsimp only [buildTree, DecisionTree.eval]
    by_cases h1 : ∀ j : Fin d, singleQuery i 1 j ≤ x j
    · rw [if_pos h1]
      have h1' : (1 : Fin 3) ≤ x i := (forall_singleQuery_le i 1 x).mp h1

      by_cases h2 : ∀ j : Fin d, singleQuery i 2 j ≤ x j
      · rw [if_pos h2]
        have h2' : (2 : Fin 3) ≤ x i := (forall_singleQuery_le i 2 x).mp h2
        exact buildTree_eval k hk' (setCoord acc i 2) x
          (hstep 2 (fin3_eq_two_of_two_le h2'))
      · rw [if_neg h2]
        have h2' : ¬ ((2 : Fin 3) ≤ x i) := fun h => h2 ((forall_singleQuery_le i 2 x).mpr h)
        exact buildTree_eval k hk' (setCoord acc i 1) x
          (hstep 1 (fin3_eq_one_of_one_le_not_two_le h1' h2'))
    · rw [if_neg h1]
      have h1' : ¬ ((1 : Fin 3) ≤ x i) := fun h => h1 ((forall_singleQuery_le i 1 x).mpr h)
      exact buildTree_eval k hk' (setCoord acc i 0) x
        (hstep 0 (fin3_eq_zero_of_not_one_le h1'))

private lemma buildTree_height_le {d : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ d) (acc : Fin d → Fin 3),
      (buildTree k hk acc).height ≤ 2 * k
  | 0, _, _ => le_rfl
  | k + 1, hk, acc => by
    let i : Fin d := ⟨k, hk⟩
    have hk' : k ≤ d := Nat.le_of_succ_le hk
    dsimp only [buildTree, DecisionTree.height]
    have h2 := buildTree_height_le k hk' (setCoord acc i 2)
    have h1 := buildTree_height_le k hk' (setCoord acc i 1)
    have h0 := buildTree_height_le k hk' (setCoord acc i 0)
    have hm1 : max (buildTree k hk' (setCoord acc i 2)).height
                   (buildTree k hk' (setCoord acc i 1)).height ≤ 2 * k := max_le h2 h1
    have hm2 : max (1 + max (buildTree k hk' (setCoord acc i 2)).height
                            (buildTree k hk' (setCoord acc i 1)).height)
                   (buildTree k hk' (setCoord acc i 0)).height ≤ 1 + 2 * k :=
      max_le (by omega) (by omega)
    exact le_trans (Nat.add_le_add (le_refl 1) hm2) (by omega)

/-- Explicit optimal decision tree on `{0, 1, 2}^d` that queries each coordinate in turn. -/
def upperTree (d : ℕ) : DecisionTree d :=
  buildTree d le_rfl (fun _ => 0)

theorem upperTree_correct (d : ℕ) : (upperTree d).Correct := by
  intro x
  apply buildTree_eval d le_rfl (fun _ => 0) x
  intro j hj
  exfalso
  have hlt : j.val < d := j.isLt
  omega

#print axioms upperTree_correct

theorem upperTree_height_le (d : ℕ) : (upperTree d).height ≤ 2 * d :=
  buildTree_height_le d le_rfl (fun _ => 0)

theorem upperTree_height (d : ℕ) : (upperTree d).height = 2 * d :=
  le_antisymm (upperTree_height_le d) (ternary_lower_bound d (upperTree d) (upperTree_correct d))

#print axioms upperTree_height

/-- Matching upper bound: there exists a correct decision tree on `{0, 1, 2}^d` of height `2 * d`. -/
theorem ternary_upper_bound (d : ℕ) :
    ∃ t : DecisionTree d, t.Correct ∧ t.height = 2 * d :=
  ⟨upperTree d, upperTree_correct d, upperTree_height d⟩

#print axioms ternary_upper_bound

/-! ### Exact value `T_3(d) = 2 * d` -/

/-- `T3 d` is the least worst-case number of deterministic adaptive coordinatewise threshold
queries needed to identify an arbitrary vector in `{0, 1, 2}^d`. -/
noncomputable def T3 (d : ℕ) : ℕ :=
  sInf { h : ℕ | ∃ t : DecisionTree d, t.Correct ∧ t.height = h }

theorem T3_le (d : ℕ) : T3 d ≤ 2 * d := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro a _
    exact Nat.zero_le a
  · exact ternary_upper_bound d

theorem T3_ge (d : ℕ) : 2 * d ≤ T3 d := by
  apply le_csInf
  · exact ⟨2 * d, ternary_upper_bound d⟩
  · intro h hh
    obtain ⟨t, ht, rfl⟩ := hh
    exact ternary_lower_bound d t ht

/-- Main theorem (equation (3) of the manuscript): `T_3(d) = 2 * d` for every `d`. -/
theorem T3_eq (d : ℕ) : T3 d = 2 * d :=
  le_antisymm (T3_le d) (T3_ge d)

#print axioms T3_eq

end Ternary
