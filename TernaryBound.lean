import Mathlib
import PascalOracle
import DigitEncoding

/-!
# General Ternary Adversary Lower Bound (`T_3(d) = 2d`) and Mixed Extension (`2d + e`)

This file proves Equation (3) of the manuscript and its mixed ternary-binary extension
against actual adaptive decision trees (`QueryTree`) querying the true Pascal binomial
oracle `Nat.choose n k % 3 ≠ 0` with allowed columns `k < 3 ^ (d + e)`.

Main results:
1. General base-`p` digit vector bijection (`digitsOf`, `ofDigits`, `ofDigits_lt`,
   `digitsOf_ofDigits`, `choose_ofDigits_iff`).
2. Unified adversary lower bound for `d` ternary and `e` binary coordinates embedded in
   `{0, ..., 3 ^ (d + e) - 1}` (`mixed_ternary_binary_lower_bound`: `2 * d + e ≤ t.depth`)
   and matching adaptive upper bound (`mixed_ternary_binary_upper_bound`: `t.depth ≤ 2 * d + e`).
3. Equation (3): `ternary_lower_bound` (`2 * d ≤ t.depth`), `ternary_upper_bound`
   (`∃ t, t.Solves 3 d ∧ t.depth ≤ 2 * d`), and `pascalCost_three : pascalCost 3 d = 2 * d`.
-/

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

/-! ## Section 2: Unified Ternary-Binary Adversary Lower Bound -/

private lemma prime_three : Nat.Prime 3 := by norm_num

private lemma list_length_filter_le {α : Type*} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length ≤ L.length
  | [] => le_refl 0
  | a :: L => by
      have ih := list_length_filter_le p L
      simp only [List.filter_cons]
      split_ifs <;> simp only [List.length_cons] <;> omega

private lemma list_length_filter_lt_of_exists_false {α : Type*} (p : α → Bool) :
    ∀ L : List α, (∃ x ∈ L, p x = false) → (L.filter p).length + 1 ≤ L.length
  | [], ⟨_, hx, _⟩ => by simp at hx
  | a :: L, ⟨x, hx, hpx⟩ => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxL
      · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hle := list_length_filter_le p L
        omega
      · have ih := list_length_filter_lt_of_exists_false p L ⟨x, hxL, hpx⟩
        simp only [List.filter_cons]
        split_ifs <;> simp only [List.length_cons] <;> omega

private lemma card_insert_eq_succ {α : Type*} [DecidableEq α] (a : α) (s : Finset α)
    (ha : a ∉ s) : (insert a s).card = s.card + 1 := by
  have hdisj : Disjoint ({a} : Finset α) s := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_singleton] at hx1
    subst hx1
    exact ha hx2
  have hunion : ({a} : Finset α) ∪ s = insert a s := by
    ext x
    simp
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  omega

private lemma exists_mem_ne {α : Type*} [DecidableEq α] {R : Finset α}
    (hcard : 2 ≤ R.card) (i : α) : ∃ l ∈ R, l ≠ i := by
  by_contra hall
  push Not at hall
  have hsub : R ⊆ {i} := fun l hl => Finset.mem_singleton.mpr (hall l hl)
  have hle : R.card ≤ ({i} : Finset α).card := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hle
  omega

/-- The `i`-th ternary digit (`0 ≤ i < d`) of a query `k : Fin (3 ^ (d + e))`. -/
private def tDigit {d e : ℕ} (k : Fin (3 ^ (d + e))) (i : Fin d) : ℕ :=
  k.val / 3 ^ i.val % 3

/-- The `j`-th binary-coordinate threshold (`0 ≤ j < e`) of a query `k : Fin (3 ^ (d + e))`. -/
private def bDigit {d e : ℕ} (k : Fin (3 ^ (d + e))) (j : Fin e) : ℕ :=
  k.val / 3 ^ (d + j.val) % 3

private lemma tDigit_lt {d e : ℕ} (k : Fin (3 ^ (d + e))) (i : Fin d) : tDigit k i < 3 :=
  Nat.mod_lt _ (by omega)

private lemma bDigit_lt {d e : ℕ} (k : Fin (3 ^ (d + e))) (j : Fin e) : bDigit k j < 3 :=
  Nat.mod_lt _ (by omega)

/-- Adversary state along a root-to-leaf path in a tree on `{0,1,2}^d × {0,1}^e`. -/
private structure MixedAdvState (d e : ℕ) where
  assign : Fin d → Option Bool
  reqs : List (Finset (Fin d))
  qNonTwo : ℕ
  qSetAside : ℕ
  qTwoSolo : Finset (Fin d)
  qBinSolo : Finset (Fin e)
  hist : List (Fin (3 ^ (d + e)) × Bool)

private def MixedAdvState.assignedSet {d e : ℕ} (s : MixedAdvState d e) : Finset (Fin d) :=
  Finset.univ.filter (fun i => (s.assign i).isSome)

private def MixedAdvState.zeroSet {d e : ℕ} (s : MixedAdvState d e) : Finset (Fin d) :=
  Finset.univ.filter (fun i => s.assign i = some false)

private def MixedAdvState.oneSet {d e : ℕ} (s : MixedAdvState d e) : Finset (Fin d) :=
  Finset.univ.filter (fun i => s.assign i = some true)

private lemma MixedAdvState.card_assignedSet {d e : ℕ} (s : MixedAdvState d e) :
    s.assignedSet.card = s.zeroSet.card + s.oneSet.card := by
  have hdisj : Disjoint s.zeroSet s.oneSet := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    simp only [MixedAdvState.zeroSet, MixedAdvState.oneSet, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi0 hi1
    rw [hi0] at hi1
    cases hi1
  have hunion : s.zeroSet ∪ s.oneSet = s.assignedSet := by
    ext i
    simp only [MixedAdvState.zeroSet, MixedAdvState.oneSet, MixedAdvState.assignedSet,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : s.assign i with
    | none => simp
    | some b => cases b <;> simp
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

private def Consistent {d e : ℕ} (hist : List (Fin (3 ^ (d + e)) × Bool))
    (x : Fin (d + e) → Fin 3) : Prop :=
  ∀ p ∈ hist, ((ofDigits 3 (d + e) x).choose p.1.val % 3 ≠ 0) ↔ p.2 = true

private def MatchesState {d e : ℕ} (s : MixedAdvState d e)
    (x : Fin (d + e) → Fin 3) : Prop :=
  (∀ i : Fin d, (x ⟨i.val, by omega⟩).val ≤ 1) ∧
  (∀ j : Fin e, (x ⟨d + j.val, by omega⟩).val = 0) ∧
  (∀ i : Fin d, s.assign i = some false → (x ⟨i.val, by omega⟩).val = 0) ∧
  (∀ i : Fin d, s.assign i = some true → (x ⟨i.val, by omega⟩).val = 1) ∧
  (∀ R ∈ s.reqs, ∃ i ∈ R, (x ⟨i.val, by omega⟩).val = 0)

private def isSetAside {d e : ℕ} (k : Fin (3 ^ (d + e))) : Prop :=
  (∃ i : Fin d, tDigit k i = 2) ∨ (∃ j : Fin e, 1 ≤ bDigit k j)

private def Inv {d e : ℕ} (s : MixedAdvState d e) : Prop :=
  (∀ R ∈ s.reqs, (∀ i ∈ R, s.assign i = none) ∧ 2 ≤ R.card) ∧
  (s.assignedSet.card + s.zeroSet.card + s.reqs.length ≤ s.qNonTwo) ∧
  (s.qTwoSolo.card + s.qBinSolo.card ≤ s.qSetAside) ∧
  (s.qNonTwo + s.qSetAside = s.hist.length) ∧
  (∀ x : Fin (d + e) → Fin 3, MatchesState s x → Consistent s.hist x) ∧
  (∀ p ∈ s.hist, isSetAside p.1 →
    p.2 = false ∧
    (∀ i : Fin d, tDigit p.1 i = 2 →
      (∀ i' : Fin d, i' ≠ i → tDigit p.1 i' ≤ 1) →
      (∀ j : Fin e, bDigit p.1 j = 0) → i ∈ s.qTwoSolo) ∧
    (∀ j : Fin e, bDigit p.1 j = 1 →
      (∀ j' : Fin e, j' ≠ j → bDigit p.1 j' = 0) →
      (∀ i : Fin d, tDigit p.1 i ≤ 1) → j ∈ s.qBinSolo))

private def initAdvState (d e : ℕ) : MixedAdvState d e :=
  { assign := fun _ => none
    reqs := []
    qNonTwo := 0
    qSetAside := 0
    qTwoSolo := ∅
    qBinSolo := ∅
    hist := [] }

private lemma inv_init (d e : ℕ) : Inv (initAdvState d e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR; simp [initAdvState] at hR
  · simp [initAdvState, MixedAdvState.assignedSet, MixedAdvState.zeroSet]
  · simp [initAdvState]
  · simp [initAdvState]
  · intro x _ p hp; simp [initAdvState] at hp
  · intro p hp; simp [initAdvState] at hp

private lemma choose_ofDigits_three_iff {d e : ℕ}
    (x : Fin (d + e) → Fin 3) (k : Fin (3 ^ (d + e))) :
    (ofDigits 3 (d + e) x).choose k.val % 3 ≠ 0 ↔
      (∀ i : Fin d, tDigit k i ≤ (x ⟨i.val, by omega⟩).val) ∧
      (∀ j : Fin e, bDigit k j ≤ (x ⟨d + j.val, by omega⟩).val) := by
  rw [choose_ofDigits_iff prime_three x k]
  constructor
  · intro h
    refine ⟨fun i => h ⟨i.val, by omega⟩, fun j => h ⟨d + j.val, by omega⟩⟩
  · rintro ⟨ht, hb⟩ l
    by_cases hl : l.val < d
    · simpa [tDigit, digitsOf] using ht ⟨l.val, hl⟩
    · have hj : l.val - d < e := by omega
      have hval : d + (l.val - d) = l.val := by omega
      have heq : (⟨d + (l.val - d), by omega⟩ : Fin (d + e)) = l := Fin.ext hval
      have h' : k.val / 3 ^ (d + (l.val - d)) % 3 ≤ (x l).val := by
        simpa [bDigit, heq] using hb ⟨l.val - d, hj⟩
      rw [hval] at h'
      simpa [digitsOf] using h'

/-- Single adversary step preserving `Inv` and recording `(k, ans)` in `hist`. -/
private lemma adv_step {d e : ℕ} (s : MixedAdvState d e) (hs : Inv s)
    (k : Fin (3 ^ (d + e))) :
    ∃ (ans : Bool) (s' : MixedAdvState d e),
      Inv s' ∧ s'.hist = (k, ans) :: s.hist := by
  rcases hs with ⟨hreqs, hnon2, hset, hlen, hcons, htrack⟩
  by_cases hsa : isSetAside k
  · -- Branch 1: set-aside query (threshold 2 on ternary or ≥ 1 on binary). Answer `false`.
    let twos : Finset (Fin d) := Finset.univ.filter (fun i => tDigit k i = 2)
    let posBins : Finset (Fin e) := Finset.univ.filter (fun j => 1 ≤ bDigit k j)
    let oneBins : Finset (Fin e) := Finset.univ.filter (fun j => bDigit k j = 1)
    let qTwoSolo' : Finset (Fin d) :=
      if twos.card = 1 ∧ posBins = ∅ then s.qTwoSolo ∪ twos else s.qTwoSolo
    let qBinSolo' : Finset (Fin e) :=
      if twos = ∅ ∧ posBins.card = 1 ∧ oneBins = posBins then s.qBinSolo ∪ oneBins else s.qBinSolo
    let s' : MixedAdvState d e :=
      { s with
        qSetAside := s.qSetAside + 1
        qTwoSolo := qTwoSolo'
        qBinSolo := qBinSolo'
        hist := (k, false) :: s.hist }
    refine ⟨false, s', ⟨hreqs, hnon2, ?_, ?_, ?_, ?_⟩, rfl⟩
    · -- setAside_bound
      dsimp only [s', qTwoSolo', qBinSolo']
      by_cases hc1 : twos.card = 1 ∧ posBins = ∅
      · have hnotc2 : ¬ (twos = ∅ ∧ posBins.card = 1 ∧ oneBins = posBins) := by
          intro hc2
          rw [hc2.1, Finset.card_empty] at hc1
          omega
        rw [if_pos hc1, if_neg hnotc2]
        have hle : (s.qTwoSolo ∪ twos).card ≤ s.qTwoSolo.card + twos.card :=
          Finset.card_union_le s.qTwoSolo twos
        have htwos1 : twos.card = 1 := hc1.1
        omega
      · rw [if_neg hc1]
        by_cases hc2 : twos = ∅ ∧ posBins.card = 1 ∧ oneBins = posBins
        · rw [if_pos hc2]
          have hle : (s.qBinSolo ∪ oneBins).card ≤ s.qBinSolo.card + oneBins.card :=
            Finset.card_union_le s.qBinSolo oneBins
          have hone1 : oneBins.card = 1 := by rw [hc2.2.2, hc2.2.1]
          omega
        · rw [if_neg hc2]
          omega
    · -- hist_len
      simp only [s', List.length_cons]
      omega
    · -- consistent_of_matches
      intro x hx p hp
      have hx' : MatchesState s x := hx
      simp only [s', List.mem_cons] at hp
      rcases hp with rfl | hpold
      · simp only [Bool.false_eq_true, iff_false]
        rw [choose_ofDigits_three_iff]
        rintro ⟨ht, hb⟩
        rcases hsa with ⟨i, hi⟩ | ⟨j, hj⟩
        · have h1 := ht i
          have h2 := hx'.1 i
          omega
        · have h1 := hb j
          have h2 := hx'.2.1 j
          omega
      · exact hcons x hx' p hpold
    · -- setAside_track
      intro p hp hp_sa
      simp only [s', List.mem_cons] at hp
      rcases hp with rfl | hpold
      · dsimp only [s']
        refine ⟨rfl, ?_, ?_⟩
        · intro i hi hother hbin
          have htwos : twos = {i} := by
            ext l
            simp only [twos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hl
              by_contra hne
              have := hother l hne
              omega
            · rintro rfl; exact hi
          have hpos : posBins = ∅ := by
            ext j
            simp only [posBins, Finset.mem_filter, Finset.mem_univ, true_and]
            have := hbin j
            simp
            omega
          have hc1 : twos.card = 1 ∧ posBins = ∅ := ⟨by rw [htwos, Finset.card_singleton], hpos⟩
          dsimp only [qTwoSolo']
          rw [if_pos hc1, Finset.mem_union]
          right
          rw [htwos]
          exact Finset.mem_singleton_self i
        · intro j hj hother htern
          have htwos : twos = ∅ := by
            ext i
            simp only [twos, Finset.mem_filter, Finset.mem_univ, true_and]
            have := htern i
            simp
            omega
          have hpos : posBins = {j} := by
            ext j'
            simp only [posBins, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hj'
              by_contra hne
              have := hother j' hne
              omega
            · rintro rfl; omega
          have hone : oneBins = posBins := by
            ext j'
            simp only [oneBins, hpos, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · intro hj'
              by_contra hne
              have := hother j' hne
              omega
            · rintro rfl; exact hj
          have hc2 : twos = ∅ ∧ posBins.card = 1 ∧ oneBins = posBins :=
            ⟨htwos, by rw [hpos, Finset.card_singleton], hone⟩
          dsimp only [qBinSolo']
          rw [if_pos hc2, Finset.mem_union]
          right
          rw [hone, hpos]
          exact Finset.mem_singleton_self j
      · rcases htrack p hpold hp_sa with ⟨hfalse, htwo, hbin⟩
        refine ⟨hfalse, ?_, ?_⟩
        · intro i hi hother hb0
          have hmem := htwo i hi hother hb0
          dsimp only [s', qTwoSolo']
          split_ifs
          · exact Finset.mem_union.mpr (Or.inl hmem)
          · exact hmem
        · intro j hj hother ht1
          have hmem := hbin j hj hother ht1
          dsimp only [s', qBinSolo']
          split_ifs
          · exact Finset.mem_union.mpr (Or.inl hmem)
          · exact hmem
  · -- Branch 2: non-set-aside query (all ternary digits ≤ 1, all binary digits = 0).
    have htle : ∀ i : Fin d, tDigit k i ≤ 1 := by
      intro i
      have hlt := tDigit_lt k i
      by_contra hgt
      exact hsa (Or.inl ⟨i, by omega⟩)
    have hb0 : ∀ j : Fin e, bDigit k j = 0 := by
      intro j
      by_contra hne
      exact hsa (Or.inr ⟨j, by omega⟩)
    let Q : Finset (Fin d) := Finset.univ.filter (fun i => tDigit k i = 1)
    by_cases hzero : ∃ i ∈ Q, s.assign i = some false
    · -- Subcase 2A: some tested coordinate is already assigned 0. Answer `false`.
      let s' : MixedAdvState d e :=
        { s with
          qNonTwo := s.qNonTwo + 1
          hist := (k, false) :: s.hist }
      refine ⟨false, s', ⟨hreqs, ?_, hset, ?_, ?_, ?_⟩, rfl⟩
      · change s.assignedSet.card + s.zeroSet.card + s.reqs.length ≤ s.qNonTwo + 1
        omega
      · simp only [s', List.length_cons]
        omega
      · intro x hx p hp
        have hx' : MatchesState s x := hx
        simp only [s', List.mem_cons] at hp
        rcases hp with rfl | hpold
        · simp only [Bool.false_eq_true, iff_false]
          rw [choose_ofDigits_three_iff]
          rintro ⟨ht, _⟩
          rcases hzero with ⟨i, hiQ, hi0⟩
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hiQ
          have h1 := ht i
          have h2 := hx'.2.2.1 i hi0
          omega
        · exact hcons x hx' p hpold
      · intro p hp hp_sa
        simp only [s', List.mem_cons] at hp
        rcases hp with rfl | hpold
        · exact absurd hp_sa hsa
        · exact htrack p hpold hp_sa
    · -- Subcase 2B: no tested coordinate is assigned 0.
      have hno0 : ∀ i ∈ Q, s.assign i ≠ some false := by
        intro i hiQ hi0
        exact hzero ⟨i, hiQ, hi0⟩
      let S : Finset (Fin d) := Q.filter (fun i => s.assign i = none)
      by_cases hS0 : S.card = 0
      · -- Subcase 2B1: `S = ∅`. Every tested coordinate is already assigned 1. Answer `true`.
        have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
        let s' : MixedAdvState d e :=
          { s with
            qNonTwo := s.qNonTwo + 1
            hist := (k, true) :: s.hist }
        refine ⟨true, s', ⟨hreqs, ?_, hset, ?_, ?_, ?_⟩, rfl⟩
        · change s.assignedSet.card + s.zeroSet.card + s.reqs.length ≤ s.qNonTwo + 1
          omega
        · simp only [s', List.length_cons]
          omega
        · intro x hx p hp
          have hx' : MatchesState s x := hx
          simp only [s', List.mem_cons] at hp
          rcases hp with rfl | hpold
          · simp only [iff_true]
            rw [choose_ofDigits_three_iff]
            refine ⟨?_, fun j => by rw [hb0 j]; exact Nat.zero_le _⟩
            intro i
            have hi := htle i
            by_cases hi1 : tDigit k i = 1
            · have hiQ : i ∈ Q := by simp [Q, hi1]
              have hnotnone : s.assign i ≠ none := by
                intro hnone
                have : i ∈ S := by simp [S, hiQ, hnone]
                rw [hSempty] at this
                simp at this
              have hnot0 : s.assign i ≠ some false := hno0 i hiQ
              have htrue : s.assign i = some true := by
                cases ha : s.assign i with
                | none => exact absurd ha hnotnone
                | some b =>
                  cases b with
                  | false => exact absurd ha hnot0
                  | true => rfl
              have hx1 := hx'.2.2.2.1 i htrue
              omega
            · omega
          · exact hcons x hx' p hpold
        · intro p hp hp_sa
          simp only [s', List.mem_cons] at hp
          rcases hp with rfl | hpold
          · exact absurd hp_sa hsa
          · exact htrack p hpold hp_sa
      · by_cases hS1 : S.card = 1
        · -- Subcase 2B3/2B4: `S = {i}` is a singleton.
          rcases Finset.card_eq_one.mp hS1 with ⟨i, hiS⟩
          have hi_in_S : i ∈ S := by rw [hiS]; exact Finset.mem_singleton_self i
          have hiQ : i ∈ Q := (Finset.mem_filter.mp hi_in_S).1
          have hi_none : s.assign i = none := (Finset.mem_filter.mp hi_in_S).2
          have hi_dig : tDigit k i = 1 := (Finset.mem_filter.mp hiQ).2
          by_cases hinReq : ∃ R ∈ s.reqs, i ∈ R
          · -- Subcase 2B3: `i` occurs in a recorded requirement. Assign `x_i = 0`, answer `false`,
            -- and erase all recorded sets containing `i`.
            let s' : MixedAdvState d e :=
              { s with
                assign := fun l => if l = i then some false else s.assign l
                reqs := s.reqs.filter (fun R => decide (i ∉ R))
                qNonTwo := s.qNonTwo + 1
                hist := (k, false) :: s.hist }
            refine ⟨false, s', ⟨?_, ?_, hset, ?_, ?_, ?_⟩, rfl⟩
            · -- reqs_valid
              intro R hR
              simp only [s', List.mem_filter, decide_eq_true_eq] at hR
              rcases hreqs R hR.1 with ⟨hfree, hcard⟩
              refine ⟨?_, hcard⟩
              intro l hl
              have hne : l ≠ i := fun heq => hR.2 (heq ▸ hl)
              simp only [s', hne, ↓reduceIte]
              exact hfree l hl
            · -- nonTwo_bound
              have hass_eq : s'.assignedSet = insert i s.assignedSet := by
                ext l
                simp only [s', MixedAdvState.assignedSet, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_insert]
                by_cases hli : l = i
                · subst hli; simp
                · simp [hli]
              have hi_not_ass : i ∉ s.assignedSet := by
                simp [MixedAdvState.assignedSet, hi_none]
              have hzero_eq : s'.zeroSet = insert i s.zeroSet := by
                ext l
                simp only [s', MixedAdvState.zeroSet, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_insert]
                by_cases hli : l = i
                · subst hli; simp
                · simp [hli]
              have hi_not_zero : i ∉ s.zeroSet := by
                simp [MixedAdvState.zeroSet, hi_none]
              have hcard_ass : s'.assignedSet.card = s.assignedSet.card + 1 := by
                rw [hass_eq, card_insert_eq_succ i s.assignedSet hi_not_ass]
              have hcard_zero : s'.zeroSet.card = s.zeroSet.card + 1 := by
                rw [hzero_eq, card_insert_eq_succ i s.zeroSet hi_not_zero]
              have hdrop : s'.reqs.length + 1 ≤ s.reqs.length := by
                apply list_length_filter_lt_of_exists_false
                rcases hinReq with ⟨R, hR, hiR⟩
                exact ⟨R, hR, decide_eq_false (not_not.mpr hiR)⟩
              dsimp only [s'] at hcard_ass hcard_zero hdrop ⊢
              omega
            · -- hist_len
              simp only [s', List.length_cons]
              omega
            · -- consistent_of_matches
              intro x hx p hp
              have hxi0 : (x ⟨i.val, by omega⟩).val = 0 := by
                apply hx.2.2.1 i
                simp [s']
              have hxold : MatchesState s x := by
                refine ⟨hx.1, hx.2.1, ?_, ?_, ?_⟩
                · intro l hl
                  have hne : l ≠ i := fun heq => by rw [heq, hi_none] at hl; cases hl
                  apply hx.2.2.1 l
                  simpa [s', hne] using hl
                · intro l hl
                  have hne : l ≠ i := fun heq => by rw [heq, hi_none] at hl; cases hl
                  apply hx.2.2.2.1 l
                  simpa [s', hne] using hl
                · intro R hR
                  by_cases hiR : i ∈ R
                  · exact ⟨i, hiR, hxi0⟩
                  · apply hx.2.2.2.2 R
                    simp [s', List.mem_filter, hR, hiR]
              simp only [s', List.mem_cons] at hp
              rcases hp with rfl | hpold
              · simp only [Bool.false_eq_true, iff_false]
                rw [choose_ofDigits_three_iff]
                rintro ⟨ht, _⟩
                have := ht i
                omega
              · exact hcons x hxold p hpold
            · -- setAside_track
              intro p hp hp_sa
              simp only [s', List.mem_cons] at hp
              rcases hp with rfl | hpold
              · exact absurd hp_sa hsa
              · exact htrack p hpold hp_sa
          · -- Subcase 2B4: `i` occurs in no recorded requirement. Assign `x_i = 1`, answer `true`.
            have hnotinReq : ∀ R ∈ s.reqs, i ∉ R := fun R hR hiR => hinReq ⟨R, hR, hiR⟩
            let s' : MixedAdvState d e :=
              { s with
                assign := fun l => if l = i then some true else s.assign l
                qNonTwo := s.qNonTwo + 1
                hist := (k, true) :: s.hist }
            refine ⟨true, s', ⟨?_, ?_, hset, ?_, ?_, ?_⟩, rfl⟩
            · -- reqs_valid
              intro R hR
              rcases hreqs R hR with ⟨hfree, hcard⟩
              refine ⟨?_, hcard⟩
              intro l hl
              have hne : l ≠ i := fun heq => hnotinReq R hR (heq ▸ hl)
              simp only [s', hne, ↓reduceIte]
              exact hfree l hl
            · -- nonTwo_bound
              have hass_eq : s'.assignedSet = insert i s.assignedSet := by
                ext l
                simp only [s', MixedAdvState.assignedSet, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_insert]
                by_cases hli : l = i
                · subst hli; simp
                · simp [hli]
              have hi_not_ass : i ∉ s.assignedSet := by
                simp [MixedAdvState.assignedSet, hi_none]
              have hzero_eq : s'.zeroSet = s.zeroSet := by
                ext l
                simp only [s', MixedAdvState.zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hli : l = i
                · subst hli; simp [hi_none]
                · simp [hli]
              have hcard_ass : s'.assignedSet.card = s.assignedSet.card + 1 := by
                rw [hass_eq, card_insert_eq_succ i s.assignedSet hi_not_ass]
              rw [hcard_ass, hzero_eq]
              dsimp only [s']
              omega
            · -- hist_len
              simp only [s', List.length_cons]
              omega
            · -- consistent_of_matches
              intro x hx p hp
              have hxold : MatchesState s x := by
                refine ⟨hx.1, hx.2.1, ?_, ?_, hx.2.2.2.2⟩
                · intro l hl
                  have hne : l ≠ i := fun heq => by rw [heq, hi_none] at hl; cases hl
                  apply hx.2.2.1 l
                  simpa [s', hne] using hl
                · intro l hl
                  have hne : l ≠ i := fun heq => by rw [heq, hi_none] at hl; cases hl
                  apply hx.2.2.2.1 l
                  simpa [s', hne] using hl
              simp only [s', List.mem_cons] at hp
              rcases hp with rfl | hpold
              · simp only [iff_true]
                rw [choose_ofDigits_three_iff]
                refine ⟨?_, fun j => by rw [hb0 j]; exact Nat.zero_le _⟩
                intro l
                have hl := htle l
                by_cases hl1 : tDigit k l = 1
                · have hlQ : l ∈ Q := by simp [Q, hl1]
                  by_cases hli : l = i
                  · subst hli
                    have hx1 : (x ⟨l.val, by omega⟩).val = 1 := by
                      apply hx.2.2.2.1 l
                      simp [s']
                    omega
                  · have hnotnone : s.assign l ≠ none := by
                      intro hnone
                      have : l ∈ S := by simp [S, hlQ, hnone]
                      rw [hiS, Finset.mem_singleton] at this
                      exact hli this
                    have hnot0 : s.assign l ≠ some false := hno0 l hlQ
                    have htrue : s.assign l = some true := by
                      cases ha : s.assign l with
                      | none => exact absurd ha hnotnone
                      | some b =>
                        cases b with
                        | false => exact absurd ha hnot0
                        | true => rfl
                    have hx1 := hxold.2.2.2.1 l htrue
                    omega
                · omega
              · exact hcons x hxold p hpold
            · -- setAside_track
              intro p hp hp_sa
              simp only [s', List.mem_cons] at hp
              rcases hp with rfl | hpold
              · exact absurd hp_sa hsa
              · exact htrack p hpold hp_sa
        · -- Subcase 2B2: `2 ≤ S.card`. Answer `false` and record `S`.
          have hSge2 : 2 ≤ S.card := by omega
          let s' : MixedAdvState d e :=
            { s with
              reqs := S :: s.reqs
              qNonTwo := s.qNonTwo + 1
              hist := (k, false) :: s.hist }
          refine ⟨false, s', ⟨?_, ?_, hset, ?_, ?_, ?_⟩, rfl⟩
          · -- reqs_valid
            intro R hR
            simp only [s', List.mem_cons] at hR
            rcases hR with rfl | hRold
            · refine ⟨fun l hl => (Finset.mem_filter.mp hl).2, hSge2⟩
            · exact hreqs R hRold
          · -- nonTwo_bound
            change s.assignedSet.card + s.zeroSet.card + (S :: s.reqs).length ≤ s.qNonTwo + 1
            simp only [List.length_cons]
            omega
          · -- hist_len
            simp only [s', List.length_cons]
            omega
          · -- consistent_of_matches
            intro x hx p hp
            have hxold : MatchesState s x :=
              ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
                fun R hR => hx.2.2.2.2 R (List.mem_cons.mpr (Or.inr hR))⟩
            simp only [s', List.mem_cons] at hp
            rcases hp with rfl | hpold
            · simp only [Bool.false_eq_true, iff_false]
              rw [choose_ofDigits_three_iff]
              rintro ⟨ht, _⟩
              rcases hx.2.2.2.2 S (List.mem_cons.mpr (Or.inl rfl)) with ⟨i, hiS, hxi0⟩
              have hiQ : i ∈ Q := (Finset.mem_filter.mp hiS).1
              have hi1 : tDigit k i = 1 := (Finset.mem_filter.mp hiQ).2
              have := ht i
              omega
            · exact hcons x hxold p hpold
          · -- setAside_track
            intro p hp hp_sa
            simp only [s', List.mem_cons] at hp
            rcases hp with rfl | hpold
            · exact absurd hp_sa hsa
            · exact htrack p hpold hp_sa

/-- Walk the adversary down an arbitrary adaptive decision tree `t` to a leaf. -/
private lemma adv_walk {d e : ℕ} :
    ∀ (t : QueryTree (3 ^ (d + e))) (s : MixedAdvState d e), Inv s →
      ∃ (s' : MixedAdvState d e) (ans : ℕ),
        Inv s' ∧
        s'.hist.length ≤ s.hist.length + t.depth ∧
        (∀ x : Fin (d + e) → Fin 3, Consistent s'.hist x →
          Consistent s.hist x ∧ t.eval 3 (ofDigits 3 (d + e) x) = ans)
  | .leaf ans, s, hs =>
      ⟨s, ans, hs, by simp [QueryTree.depth], fun _ hx => ⟨hx, rfl⟩⟩
  | .ask k yes no, s, hs => by
      rcases adv_step s hs k with ⟨b, s₁, hs₁, hhist₁⟩
      cases b with
      | true =>
        rcases adv_walk yes s₁ hs₁ with ⟨s', ans, hs', hlen', heval'⟩
        refine ⟨s', ans, hs', ?_, ?_⟩
        · rw [hhist₁, List.length_cons] at hlen'
          simp only [QueryTree.depth]
          omega
        · intro x hx
          rcases heval' x hx with ⟨hx₁, hyes⟩
          rw [hhist₁] at hx₁
          have hk : (ofDigits 3 (d + e) x).choose k.val % 3 ≠ 0 :=
            (hx₁ (k, true) (List.mem_cons.mpr (Or.inl rfl))).mpr rfl
          refine ⟨fun p hp => hx₁ p (List.mem_cons.mpr (Or.inr hp)), ?_⟩
          rw [QueryTree.eval, if_pos hk, hyes]
      | false =>
        rcases adv_walk no s₁ hs₁ with ⟨s', ans, hs', hlen', heval'⟩
        refine ⟨s', ans, hs', ?_, ?_⟩
        · rw [hhist₁, List.length_cons] at hlen'
          simp only [QueryTree.depth]
          omega
        · intro x hx
          rcases heval' x hx with ⟨hx₁, hno⟩
          rw [hhist₁] at hx₁
          have hk : ¬ ((ofDigits 3 (d + e) x).choose k.val % 3 ≠ 0) := by
            intro hc
            have hfalse := (hx₁ (k, false) (List.mem_cons.mpr (Or.inl rfl))).mp hc
            cases hfalse
          refine ⟨fun p hp => hx₁ p (List.mem_cons.mpr (Or.inr hp)), ?_⟩
          simp only [QueryTree.eval, hk, ↓reduceIte, hno]

/-- A tree `t : QueryTree (3 ^ (d + e))` solves the mixed product `{0,1,2}^d × {0,1}^e`
    if it correctly identifies every row `n < 3 ^ (d + e)` whose last `e` ternary digits
    lie in `{0, 1}`. -/
def SolvesMixed (d e : ℕ) (t : QueryTree (3 ^ (d + e))) : Prop :=
  ∀ n : ℕ, n < 3 ^ (d + e) → (∀ j : Fin e, n / 3 ^ (d + j.val) % 3 ≤ 1) → t.eval 3 n = n

/-- Unified lower bound: every adaptive binomial-oracle decision tree solving
    `{0,1,2}^d × {0,1}^e` has depth at least `2 * d + e`. -/
theorem mixed_ternary_binary_lower_bound (d e : ℕ) (t : QueryTree (3 ^ (d + e)))
    (ht : SolvesMixed d e t) : 2 * d + e ≤ t.depth := by
  rcases adv_walk t (initAdvState d e) (inv_init d e) with ⟨s, ans, hs, hlen, heval⟩
  rcases hs with ⟨hreqs, hnon2, hset, hhistlen, hcons, htrack⟩
  have hdepth_ge : s.hist.length ≤ t.depth := by
    simpa [initAdvState] using hlen
  -- Helper: any consistent mixed vector x must have `ofDigits 3 (d + e) x = ans`.
  have huniq : ∀ x : Fin (d + e) → Fin 3,
      (∀ j : Fin e, (x ⟨d + j.val, by omega⟩).val ≤ 1) →
      Consistent s.hist x → ofDigits 3 (d + e) x = ans := by
    intro x hbin hxcons
    have hev := (heval x hxcons).2
    have hlt := ofDigits_lt (p := 3) (d := d + e) (by omega) x
    have hdig : ∀ j : Fin e, ofDigits 3 (d + e) x / 3 ^ (d + j.val) % 3 ≤ 1 := by
      intro j
      have h' : ofDigits 3 (d + e) x / 3 ^ (d + j.val) % 3 = (x ⟨d + j.val, by omega⟩).val :=
        congrArg Fin.val (congrFun (digitsOf_ofDigits (p := 3) (by omega) x)
          ⟨d + j.val, by omega⟩)
      rw [h']
      exact hbin j
    rw [← ht (ofDigits 3 (d + e) x) hlt hdig, hev]
  -- Base binary completion: assigned ones get 1, everything else gets 0.
  let x₀ : Fin (d + e) → Fin 3 := fun l =>
    if hl : l.val < d then
      if s.assign ⟨l.val, hl⟩ = some true then ⟨1, by omega⟩ else ⟨0, by omega⟩
    else ⟨0, by omega⟩
  have hx₀_matches : MatchesState s x₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [x₀, i.isLt, ↓reduceDIte]
      split_ifs <;> dsimp only <;> omega
    · intro j
      have hnot : ¬ (d + j.val < d) := by omega
      simp [x₀, hnot]
    · intro i hi0
      simp [x₀, i.isLt, hi0]
    · intro i hi1
      simp [x₀, i.isLt, hi1]
    · intro R hR
      rcases hreqs R hR with ⟨hfree, hcard⟩
      have hne : R.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨i, hiR⟩
      refine ⟨i, hiR, ?_⟩
      simp [x₀, i.isLt, hfree i hiR]
  have hx₀_cons : Consistent s.hist x₀ := hcons x₀ hx₀_matches
  have hx₀_ans : ofDigits 3 (d + e) x₀ = ans :=
    huniq x₀ (fun j => by have := hx₀_matches.2.1 j; omega) hx₀_cons
  -- Claim 1: All `d` ternary coordinates are assigned in `s`.
  have hall_assigned : ∀ i : Fin d, (s.assign i).isSome := by
    intro i
    by_contra hnot
    have hnone : s.assign i = none := by
      cases h : s.assign i with
      | none => rfl
      | some b => simp [h] at hnot
    let x₁ : Fin (d + e) → Fin 3 := fun l =>
      if l.val = i.val then ⟨1, by omega⟩ else x₀ l
    have hx₁_matches : MatchesState s x₁ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro l
        dsimp only [x₁]
        split_ifs
        · dsimp only; omega
        · exact hx₀_matches.1 l
      · intro j
        have hne : d + j.val ≠ i.val := by omega
        simpa [x₁, hne] using hx₀_matches.2.1 j
      · intro l hl0
        have hne : l.val ≠ i.val := by
          intro heq
          have : l = i := Fin.ext heq
          rw [this, hnone] at hl0
          cases hl0
        simpa [x₁, hne] using hx₀_matches.2.2.1 l hl0
      · intro l hl1
        have hne : l.val ≠ i.val := by
          intro heq
          have : l = i := Fin.ext heq
          rw [this, hnone] at hl1
          cases hl1
        simpa [x₁, hne] using hx₀_matches.2.2.2.1 l hl1
      · intro R hR
        rcases hreqs R hR with ⟨hfree, hcard⟩
        rcases exists_mem_ne hcard i with ⟨l, hlR, hne⟩
        refine ⟨l, hlR, ?_⟩
        have hne_val : l.val ≠ i.val := fun heq => hne (Fin.ext heq)
        simp [x₁, hne_val, x₀, l.isLt, hfree l hlR]
    have hx₁_ans : ofDigits 3 (d + e) x₁ = ans :=
      huniq x₁ (fun j => by have := hx₁_matches.2.1 j; omega) (hcons x₁ hx₁_matches)
    have hx_eq : x₁ = x₀ := ofDigits_injective (by omega) (hx₁_ans.trans hx₀_ans.symm)
    have hval := congrArg (fun f : Fin (d + e) → Fin 3 => (f ⟨i.val, by omega⟩).val) hx_eq
    dsimp only [x₁, x₀] at hval
    simp [i.isLt, hnone] at hval
  have hcard_ass : s.assignedSet.card = d := by
    have huniv : s.assignedSet = Finset.univ := by
      ext i
      simp [MixedAdvState.assignedSet, hall_assigned i]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  -- Claim 2a: Every ternary coordinate assigned `1` must belong to `s.qTwoSolo`.
  have hones_sub : s.oneSet ⊆ s.qTwoSolo := by
    intro i hi1
    simp only [MixedAdvState.oneSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi1
    by_contra hnot
    let x₂ : Fin (d + e) → Fin 3 := fun l =>
      if l.val = i.val then ⟨2, by omega⟩ else x₀ l
    have hx₂_cons : Consistent s.hist x₂ := by
      intro p hp
      by_cases hsa : isSetAside p.1
      · rcases htrack p hp hsa with ⟨hfalse, htwo, _⟩
        rw [hfalse]
        simp only [Bool.false_eq_true, iff_false]
        rw [choose_ofDigits_three_iff]
        rintro ⟨ht', hb'⟩
        rcases hsa with ⟨l, hl2⟩ | ⟨j, hj1⟩
        · by_cases hli : l = i
          · subst hli
            by_cases hall_other : (∀ i' : Fin d, i' ≠ l → tDigit p.1 i' ≤ 1) ∧
                (∀ j : Fin e, bDigit p.1 j = 0)
            · exact hnot (htwo l hl2 hall_other.1 hall_other.2)
            · by_cases hother : ∀ i' : Fin d, i' ≠ l → tDigit p.1 i' ≤ 1
              · have hnotbin : ¬ ∀ j : Fin e, bDigit p.1 j = 0 := fun h => hall_other ⟨hother, h⟩
                push Not at hnotbin
                rcases hnotbin with ⟨j, hjne⟩
                have h1 := hb' j
                have hne : d + j.val ≠ l.val := by omega
                have h2 : (x₂ ⟨d + j.val, by omega⟩).val = 0 := by
                  simpa [x₂, hne] using hx₀_matches.2.1 j
                omega
              · push Not at hother
                rcases hother with ⟨i', hne', hi'gt⟩
                have h1 := ht' i'
                have hne_val : i'.val ≠ l.val := fun heq => hne' (Fin.ext heq)
                have h2 : (x₂ ⟨i'.val, by omega⟩).val ≤ 1 := by
                  simpa [x₂, hne_val] using hx₀_matches.1 i'
                omega
          · have h1 := ht' l
            have hne_val : l.val ≠ i.val := fun heq => hli (Fin.ext heq)
            have h2 : (x₂ ⟨l.val, by omega⟩).val ≤ 1 := by
              simpa [x₂, hne_val] using hx₀_matches.1 l
            omega
        · have h1 := hb' j
          have hne : d + j.val ≠ i.val := by omega
          have h2 : (x₂ ⟨d + j.val, by omega⟩).val = 0 := by
            simpa [x₂, hne] using hx₀_matches.2.1 j
          omega
      · have htle : ∀ l : Fin d, tDigit p.1 l ≤ 1 := by
          intro l; have := tDigit_lt p.1 l; by_contra h; exact hsa (Or.inl ⟨l, by omega⟩)
        have hb0 : ∀ j : Fin e, bDigit p.1 j = 0 := by
          intro j; by_contra h; exact hsa (Or.inr ⟨j, by omega⟩)
        rw [← hx₀_cons p hp, choose_ofDigits_three_iff, choose_ofDigits_three_iff]
        constructor
        · rintro ⟨ht', hb'⟩
          refine ⟨?_, fun j => by rw [hb0 j]; exact Nat.zero_le _⟩
          intro l
          by_cases hli : l = i
          · subst hli
            have hx0i : (x₀ ⟨l.val, by omega⟩).val = 1 := hx₀_matches.2.2.2.1 l hi1
            have := htle l
            omega
          · have hne_val : l.val ≠ i.val := fun heq => hli (Fin.ext heq)
            simpa [x₂, hne_val] using ht' l
        · rintro ⟨ht', hb'⟩
          refine ⟨?_, fun j => by rw [hb0 j]; exact Nat.zero_le _⟩
          intro l
          by_cases hli : l = i
          · subst hli
            have := htle l
            dsimp only [x₂]
            rw [if_pos rfl]
            dsimp only
            omega
          · have hne_val : l.val ≠ i.val := fun heq => hli (Fin.ext heq)
            simpa [x₂, hne_val] using ht' l
    have hx₂_ans : ofDigits 3 (d + e) x₂ = ans := by
      apply huniq x₂ _ hx₂_cons
      intro j
      have hne : d + j.val ≠ i.val := by omega
      have h0 : (x₂ ⟨d + j.val, by omega⟩).val = 0 := by
        simpa [x₂, hne] using hx₀_matches.2.1 j
      omega
    have hx_eq : x₂ = x₀ := ofDigits_injective (by omega) (hx₂_ans.trans hx₀_ans.symm)
    have hval := congrArg (fun f : Fin (d + e) → Fin 3 => (f ⟨i.val, by omega⟩).val) hx_eq
    have hx0i : (x₀ ⟨i.val, by omega⟩).val = 1 := hx₀_matches.2.2.2.1 i hi1
    dsimp only [x₂] at hval
    rw [if_pos rfl] at hval
    dsimp only at hval
    omega
  -- Claim 2b: Every binary coordinate `j : Fin e` must belong to `s.qBinSolo`.
  have hbin_all : ∀ j : Fin e, j ∈ s.qBinSolo := by
    intro j
    by_contra hnot
    let x₃ : Fin (d + e) → Fin 3 := fun l =>
      if l.val = d + j.val then ⟨1, by omega⟩ else x₀ l
    have hx₃_cons : Consistent s.hist x₃ := by
      intro p hp
      by_cases hsa : isSetAside p.1
      · rcases htrack p hp hsa with ⟨hfalse, _, hbin⟩
        rw [hfalse]
        simp only [Bool.false_eq_true, iff_false]
        rw [choose_ofDigits_three_iff]
        rintro ⟨ht', hb'⟩
        rcases hsa with ⟨i, hi2⟩ | ⟨j', hj'1⟩
        · have h1 := ht' i
          have hne : i.val ≠ d + j.val := by omega
          have h2 : (x₃ ⟨i.val, by omega⟩).val ≤ 1 := by
            simpa [x₃, hne] using hx₀_matches.1 i
          omega
        · by_cases hjj : j' = j
          · subst hjj
            by_cases hbj1 : bDigit p.1 j' = 1
            · by_cases hall_other : (∀ j'' : Fin e, j'' ≠ j' → bDigit p.1 j'' = 0) ∧
                  (∀ i : Fin d, tDigit p.1 i ≤ 1)
              · exact hnot (hbin j' hbj1 hall_other.1 hall_other.2)
              · by_cases hother : ∀ j'' : Fin e, j'' ≠ j' → bDigit p.1 j'' = 0
                · have hnottern : ¬ ∀ i : Fin d, tDigit p.1 i ≤ 1 := fun h => hall_other ⟨hother, h⟩
                  push Not at hnottern
                  rcases hnottern with ⟨i, higt⟩
                  have h1 := ht' i
                  have hne : i.val ≠ d + j'.val := by omega
                  have h2 : (x₃ ⟨i.val, by omega⟩).val ≤ 1 := by
                    simpa [x₃, hne] using hx₀_matches.1 i
                  omega
                · push Not at hother
                  rcases hother with ⟨j'', hne'', hj''ne⟩
                  have h1 := hb' j''
                  have hne_val : d + j''.val ≠ d + j'.val := by
                    intro heq; exact hne'' (Fin.ext (by omega))
                  have h2 : (x₃ ⟨d + j''.val, by omega⟩).val = 0 := by
                    dsimp only [x₃]
                    rw [if_neg hne_val]
                    exact hx₀_matches.2.1 j''
                  omega
            · have h1 := hb' j'
              have hlt := bDigit_lt p.1 j'
              dsimp only [x₃] at h1
              rw [if_pos rfl] at h1
              dsimp only at h1
              omega
          · have h1 := hb' j'
            have hne_val : d + j'.val ≠ d + j.val := by
              intro heq; exact hjj (Fin.ext (by omega))
            have h2 : (x₃ ⟨d + j'.val, by omega⟩).val = 0 := by
              dsimp only [x₃]
              rw [if_neg hne_val]
              exact hx₀_matches.2.1 j'
            omega
      · have hb0 : ∀ j' : Fin e, bDigit p.1 j' = 0 := by
          intro j'; by_contra h; exact hsa (Or.inr ⟨j', by omega⟩)
        rw [← hx₀_cons p hp, choose_ofDigits_three_iff, choose_ofDigits_three_iff]
        constructor
        · rintro ⟨ht', _⟩
          refine ⟨?_, fun j' => by rw [hb0 j']; exact Nat.zero_le _⟩
          intro i
          have hne : i.val ≠ d + j.val := by omega
          simpa [x₃, hne] using ht' i
        · rintro ⟨ht', _⟩
          refine ⟨?_, fun j' => by rw [hb0 j']; exact Nat.zero_le _⟩
          intro i
          have hne : i.val ≠ d + j.val := by omega
          simpa [x₃, hne] using ht' i
    have hx₃_ans : ofDigits 3 (d + e) x₃ = ans := by
      apply huniq x₃ _ hx₃_cons
      intro j'
      dsimp only [x₃]
      split_ifs
      · dsimp only; omega
      · have := hx₀_matches.2.1 j'; omega
    have hx_eq : x₃ = x₀ := ofDigits_injective (by omega) (hx₃_ans.trans hx₀_ans.symm)
    have hval := congrArg (fun f : Fin (d + e) → Fin 3 => (f ⟨d + j.val, by omega⟩).val) hx_eq
    have hx0j : (x₀ ⟨d + j.val, by omega⟩).val = 0 := hx₀_matches.2.1 j
    dsimp only [x₃] at hval
    rw [if_pos rfl] at hval
    dsimp only at hval
    omega
  have hcard_one : s.oneSet.card ≤ s.qTwoSolo.card := Finset.card_le_card hones_sub
  have hcard_bin : e ≤ s.qBinSolo.card := by
    have huniv : s.qBinSolo = Finset.univ := by
      ext j
      simp [hbin_all j]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hsplit := s.card_assignedSet
  omega

/-! ## Section 3: Matching Upper Bounds and Equation (3) (`T_3(d) = 2d`) -/

/-- Single binary coordinate embedded in `{0, 1} ⊆ Fin 3`, identified in 1 query. -/
private def binInTernary1 : QueryTree (3 ^ 1) :=
  .ask ⟨1, by omega⟩ (.leaf 1) (.leaf 0)

private lemma binInTernary1_depth : binInTernary1.depth = 1 := rfl

private lemma binInTernary1_eval (n : ℕ) (hn : n ≤ 1) : binInTernary1.eval 3 n = n := by
  interval_cases n <;> decide

/-- `e` binary coordinates embedded in `{0, 1} ^ e ⊆ Fin (3 ^ e)`, identified in `e` queries. -/
private def binInTernary : (e : ℕ) → QueryTree (3 ^ e)
  | 0 => .leaf 0
  | e + 1 => composeTree 3 e 1 (by omega) (binInTernary e) binInTernary1

private lemma binInTernary_depth : ∀ e : ℕ, (binInTernary e).depth = e
  | 0 => rfl
  | e + 1 => by
      simp only [binInTernary, composeTree_depth, binInTernary_depth e, binInTernary1_depth]

private lemma binInTernary_eval :
    ∀ (e n : ℕ), n < 3 ^ e → (∀ j : Fin e, n / 3 ^ j.val % 3 ≤ 1) →
      (binInTernary e).eval 3 n = n
  | 0, n, hn, _ => by
      simp only [pow_zero] at hn
      simp only [binInTernary, QueryTree.eval]
      omega
  | e + 1, n, hn, hbin => by
      simp only [binInTernary]
      rw [composeTree_eval prime_three]
      have hmodlt : n % 3 ^ e < 3 ^ e := Nat.mod_lt n (Nat.pow_pos (by omega))
      have hdivlt : n / 3 ^ e < 3 := by
        rw [Nat.pow_succ] at hn
        by_contra hge
        have hle : 3 ≤ n / 3 ^ e := Nat.le_of_not_lt hge
        have hmul : 3 ^ e * 3 ≤ 3 ^ e * (n / 3 ^ e) := Nat.mul_le_mul_left (3 ^ e) hle
        have hdm : 3 ^ e * (n / 3 ^ e) + n % 3 ^ e = n := Nat.div_add_mod n (3 ^ e)
        omega
      have hdiv1 : n / 3 ^ e ≤ 1 := by
        have hlast := hbin ⟨e, Nat.lt_succ_self e⟩
        rwa [Nat.mod_eq_of_lt hdivlt] at hlast
      have hmod_bin : ∀ j : Fin e, (n % 3 ^ e) / 3 ^ j.val % 3 ≤ 1 := by
        intro j
        have hj := hbin ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        have hsplit : e = j.val + (e - j.val - 1 + 1) := by omega
        let q := 3 * 3 ^ (e - j.val - 1)
        have hpow : 3 ^ e = 3 ^ j.val * q := by
          calc
            3 ^ e = 3 ^ (j.val + (e - j.val - 1 + 1)) := congrArg (fun k : ℕ => 3 ^ k) hsplit
            _ = 3 ^ j.val * 3 ^ (e - j.val - 1 + 1) := Nat.pow_add 3 _ _
            _ = 3 ^ j.val * (3 * 3 ^ (e - j.val - 1)) := by rw [pow_succ']
        let m := n % 3 ^ e
        have hdm_n : 3 ^ e * (n / 3 ^ e) + m = n := Nat.div_add_mod n (3 ^ e)
        have hdm_m : 3 ^ j.val * (m / 3 ^ j.val) + m % 3 ^ j.val = m := Nat.div_add_mod m (3 ^ j.val)
        have hlt_m : m % 3 ^ j.val < 3 ^ j.val := Nat.mod_lt m (Nat.pow_pos (by omega))
        have hEq : 3 ^ j.val * (m / 3 ^ j.val + q * (n / 3 ^ e)) + m % 3 ^ j.val = n := by
          calc
            3 ^ j.val * (m / 3 ^ j.val + q * (n / 3 ^ e)) + m % 3 ^ j.val
                = (3 ^ j.val * q) * (n / 3 ^ e) + (3 ^ j.val * (m / 3 ^ j.val) + m % 3 ^ j.val) := by ring
            _ = 3 ^ e * (n / 3 ^ e) + m := by rw [← hpow, hdm_m]
            _ = n := hdm_n
        have hdiv_eq := (div_mod_unique' (Nat.pow_pos (by omega : 0 < 3)) hlt_m hEq).1
        have hmod_eq : n / 3 ^ j.val % 3 = m / 3 ^ j.val % 3 := by
          rw [hdiv_eq]
          have hassoc : m / 3 ^ j.val + q * (n / 3 ^ e) =
              m / 3 ^ j.val + 3 * (3 ^ (e - j.val - 1) * (n / 3 ^ e)) := by
            dsimp only [q]; ring
          rw [hassoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right 3 _),
              Nat.add_zero, Nat.mod_mod]
        rw [← hmod_eq]
        exact hj
      rw [binInTernary_eval e (n % 3 ^ e) hmodlt hmod_bin, binInTernary1_eval (n / 3 ^ e) hdiv1]
      have hdm : 3 ^ e * (n / 3 ^ e) + n % 3 ^ e = n := Nat.div_add_mod n (3 ^ e)
      calc
        n % 3 ^ e + n / 3 ^ e * 3 ^ e = 3 ^ e * (n / 3 ^ e) + n % 3 ^ e := by ring
        _ = n := hdm

/-- Matching adaptive upper bound for `{0,1,2}^d × {0,1}^e`: `2 * d + e` queries suffice. -/
theorem mixed_ternary_binary_upper_bound (d e : ℕ) :
    ∃ t : QueryTree (3 ^ (d + e)), SolvesMixed d e t ∧ t.depth ≤ 2 * d + e := by
  rcases exists_tree_coord_binsearch prime_three d with ⟨td, htd, hdd⟩
  have hclog3 : Nat.clog 2 3 ≤ 2 :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (by norm_num)
  have hdd' : td.depth ≤ 2 * d := by
    have : d * Nat.clog 2 3 ≤ d * 2 := Nat.mul_le_mul_left d hclog3
    omega
  refine ⟨composeTree 3 d e (by omega) td (binInTernary e), ?_, ?_⟩
  · intro n hn hbin
    rw [composeTree_eval prime_three]
    have hmodlt : n % 3 ^ d < 3 ^ d := Nat.mod_lt n (Nat.pow_pos (by omega))
    have hdivlt : n / 3 ^ d < 3 ^ e := by
      rw [Nat.pow_add] at hn
      by_contra hge
      have hle : 3 ^ e ≤ n / 3 ^ d := Nat.le_of_not_lt hge
      have hmul : 3 ^ d * 3 ^ e ≤ 3 ^ d * (n / 3 ^ d) := Nat.mul_le_mul_left (3 ^ d) hle
      have hdm : 3 ^ d * (n / 3 ^ d) + n % 3 ^ d = n := Nat.div_add_mod n (3 ^ d)
      omega
    have hdiv_bin : ∀ j : Fin e, (n / 3 ^ d) / 3 ^ j.val % 3 ≤ 1 := by
      intro j
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      exact hbin j
    rw [htd (n % 3 ^ d) hmodlt, binInTernary_eval e (n / 3 ^ d) hdivlt hdiv_bin]
    have hdm : 3 ^ d * (n / 3 ^ d) + n % 3 ^ d = n := Nat.div_add_mod n (3 ^ d)
    calc
      n % 3 ^ d + n / 3 ^ d * 3 ^ d = 3 ^ d * (n / 3 ^ d) + n % 3 ^ d := by ring
      _ = n := hdm
  · rw [composeTree_depth, binInTernary_depth]
    omega

/-- General ternary lower bound (Equation (3)): every adaptive decision tree solving
    all `3 ^ d` rows modulo `3` using `Nat.choose` queries has depth at least `2 * d`. -/
theorem ternary_lower_bound (d : ℕ) (t : QueryTree (3 ^ d)) (ht : t.Solves 3 d) :
    2 * d ≤ t.depth := by
  have h := mixed_ternary_binary_lower_bound d 0 t (fun n hn _ => ht n hn)
  simpa using h

/-- General ternary matching upper bound: `2 * d` queries suffice for all `3 ^ d` rows mod `3`. -/
theorem ternary_upper_bound (d : ℕ) :
    ∃ t : QueryTree (3 ^ d), t.Solves 3 d ∧ t.depth ≤ 2 * d := by
  rcases mixed_ternary_binary_upper_bound d 0 with ⟨t, ht, hd⟩
  exact ⟨t, fun n hn => ht n hn (fun j => Fin.elim0 j), by simpa using hd⟩

/-- Equation (3) of the manuscript: for every `d : ℕ`, `T_3(d) = 2 * d`. -/
theorem pascalCost_three (d : ℕ) : pascalCost 3 d = 2 * d := by
  apply le_antisymm
  · rcases ternary_upper_bound d with ⟨t, ht, hd⟩
    exact pascalCost_le t ht hd
  · exact le_pascalCost prime_three (ternary_lower_bound d)

#print axioms mixed_ternary_binary_lower_bound
#print axioms mixed_ternary_binary_upper_bound
#print axioms ternary_lower_bound
#print axioms ternary_upper_bound
#print axioms pascalCost_three

end PascalOracle
