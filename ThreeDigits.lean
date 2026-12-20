import Mathlib
import PascalOracle
import DigitEncoding
import PascalTrees

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PascalOracle

private lemma prime_five' : Nat.Prime 5 := by norm_num

/-! ## Section 1: Surviving Boxes, Inclusion-Exclusion, and Equation (5) -/

/-- Surviving points in `{0,...,4}^d` above lower bound `m` and not dominating any `h ∈ H`. -/
def survivingBox (d : ℕ) (m : Fin d → Fin 5) (H : List (Fin d → Fin 5)) :
    Finset (Fin d → Fin 5) :=
  Finset.univ.filter (fun x => (∀ l : Fin d, m l ≤ x l) ∧ ∀ h ∈ H, ¬ (∀ l : Fin d, h l ≤ x l))

/-- Recursive inclusion-exclusion count of `survivingBox d m H`. -/
def V_aux (d : ℕ) (m : Fin d → Fin 5) : List (Fin d → Fin 5) → ℤ
  | [] => ∏ l : Fin d, ((5 - (m l).val : ℕ) : ℤ)
  | h :: rest => V_aux d m rest - V_aux d (fun l => max (m l) (h l)) rest

private lemma card_fin5_ge (a : Fin 5) :
    (Finset.univ.filter (fun v : Fin 5 => a ≤ v)).card = 5 - a.val := by
  fin_cases a <;> decide

/-- Exact cardinality of `survivingBox d m H` equals `V_aux d m H`. -/
theorem card_survivingBox (d : ℕ) :
    ∀ (H : List (Fin d → Fin 5)) (m : Fin d → Fin 5),
      ((survivingBox d m H).card : ℤ) = V_aux d m H
  | [], m => by
      let I : Fin d → Finset (Fin 5) := fun l => Finset.univ.filter (fun v : Fin 5 => m l ≤ v)
      have heq : survivingBox d m [] = Fintype.piFinset I := by
        ext x
        simp [survivingBox, Fintype.mem_piFinset, I]
      rw [heq, Fintype.card_piFinset]
      have hprod : (∏ l : Fin d, (I l).card) = ∏ l : Fin d, (5 - (m l).val) := by
        apply Finset.prod_congr rfl
        intro l _
        exact card_fin5_ge (m l)
      rw [hprod, V_aux, Nat.cast_prod]
  | h :: rest, m => by
      let A := survivingBox d m (h :: rest)
      let B := survivingBox d (fun l => max (m l) (h l)) rest
      let C := survivingBox d m rest
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, B, survivingBox, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
        have hnot := hxA.2 h (List.mem_cons.mpr (Or.inl rfl))
        exact hnot (fun l => le_trans (le_max_right (m l) (h l)) (hxB.1 l))
      have hunion : A ∪ B = C := by
        ext x
        simp only [A, B, C, survivingBox, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, List.mem_cons]
        constructor
        · rintro (⟨hm, hhall⟩ | ⟨hmax, hrest⟩)
          · exact ⟨hm, fun h' hh' => hhall h' (Or.inr hh')⟩
          · exact ⟨fun l => le_trans (le_max_left (m l) (h l)) (hmax l), hrest⟩
        · rintro ⟨hm, hrest⟩
          by_cases hh : ∀ l : Fin d, h l ≤ x l
          · right
            exact ⟨fun l => max_le (hm l) (hh l), hrest⟩
          · left
            refine ⟨hm, ?_⟩
            intro h' hh'
            rcases hh' with rfl | hh'
            · exact hh
            · exact hrest h' hh'
      have hcard : A.card + B.card = C.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hcardZ : (A.card : ℤ) + (B.card : ℤ) = (C.card : ℤ) := by
        exact_mod_cast hcard
      have ih1 := card_survivingBox d rest m
      have ih2 := card_survivingBox d rest (fun l => max (m l) (h l))
      simp only [V_aux]
      change (A.card : ℤ) = V_aux d m rest - V_aux d (fun l => max (m l) (h l)) rest
      rw [← ih1, ← ih2]
      linarith

/-- Explicit alternating-sum inclusion-exclusion expression (Equation (5) of the manuscript). -/
noncomputable def V_inclExcl {d j : ℕ} (m : Fin d → Fin 5) (H : Fin j → Fin d → Fin 5) : ℤ :=
  ∑ I ∈ (Finset.univ : Finset (Fin j)).powerset,
    (-1 : ℤ) ^ I.card *
      ∏ l : Fin d, ((5 - (max (m l) (I.sup (fun i => H i l))).val : ℕ) : ℤ)

private lemma V_inclExcl_eq_V_aux {d : ℕ} :
    ∀ (j : ℕ) (m : Fin d → Fin 5) (H : Fin j → Fin d → Fin 5),
      V_inclExcl m H = V_aux d m (List.ofFn H)
  | 0, m, H => by
      have hp : (Finset.univ : Finset (Fin 0)).powerset = {∅} := by
        ext I
        simp only [Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · intro _
          ext i
          exact Fin.elim0 i
        · rintro rfl
          exact Finset.empty_subset _
      simp only [V_inclExcl, hp, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
        Finset.sup_empty, List.ofFn_zero, V_aux]
      apply Finset.prod_congr rfl
      intro l _
      have hbot : max (m l) (⊥ : Fin 5) = m l := max_eq_left bot_le
      rw [hbot]
  | j + 1, m, H => by
      let P := (Finset.univ : Finset (Fin (j + 1))).powerset
      let P0 := P.filter (fun I => (0 : Fin (j + 1)) ∉ I)
      let P1 := P.filter (fun I => (0 : Fin (j + 1)) ∈ I)
      let F : Finset (Fin (j + 1)) → ℤ := fun I =>
        (-1 : ℤ) ^ I.card *
          ∏ l : Fin d, ((5 - (max (m l) (I.sup (fun i => H i l))).val : ℕ) : ℤ)
      have hdisj : Disjoint P0 P1 := by
        rw [Finset.disjoint_left]
        intro I hI0 hI1
        simp only [P0, P1, Finset.mem_filter] at hI0 hI1
        exact hI0.2 hI1.2
      have hunion : P0 ∪ P1 = P := by
        ext I
        simp only [P0, P1, Finset.mem_union, Finset.mem_filter]
        tauto
      have hsplit : ∑ I ∈ P, F I = (∑ I ∈ P0, F I) + ∑ I ∈ P1, F I := by
        rw [← hunion, Finset.sum_union hdisj]
      let Psub := (Finset.univ : Finset (Fin j)).powerset
      let emb : Finset (Fin j) → Finset (Fin (j + 1)) := fun J => J.image Fin.succ
      have hsum0 : ∑ I ∈ P0, F I = V_inclExcl m (fun i => H i.succ) := by
        unfold V_inclExcl
        symm
        apply Finset.sum_bij (fun J _ => emb J)
        · intro J _
          simp only [P0, P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            emb, Finset.mem_image]
          rintro ⟨i, _, hi⟩
          exact Fin.succ_ne_zero i hi
        · intro J₁ _ J₂ _ heq
          ext i
          have hmem : Fin.succ i ∈ emb J₁ ↔ Fin.succ i ∈ emb J₂ := by rw [heq]
          simpa [emb, Fin.succ_inj] using hmem
        · intro I hI
          simp only [P0, Finset.mem_filter] at hI
          let J : Finset (Fin j) := Finset.univ.filter (fun i => i.succ ∈ I)
          refine ⟨J, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          ext x
          refine Fin.cases ?_ ?_ x
          · simp only [emb, Finset.mem_image]
            constructor
            · rintro ⟨i, _, hi⟩; exact absurd hi (Fin.succ_ne_zero i)
            · intro h0; exact absurd h0 hI.2
          · intro i
            simp [emb, J, Fin.succ_inj]
        · intro J _
          simp only [F, emb]
          have hcard : (J.image Fin.succ).card = J.card :=
            Finset.card_image_of_injective J (Fin.succ_injective j)
          rw [hcard]
          congr 1
          apply Finset.prod_congr rfl
          intro l _
          rw [Finset.sup_image]
          rfl
      have hsum1 : ∑ I ∈ P1, F I = - V_inclExcl (fun l => max (m l) (H 0 l)) (fun i => H i.succ) := by
        unfold V_inclExcl
        rw [← Finset.sum_neg_distrib]
        symm
        apply Finset.sum_bij (fun J _ => insert 0 (emb J))
        · intro J _
          simp only [P1, P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.mem_insert, true_or]
        · intro J₁ _ J₂ _ heq
          ext i
          have hmem : Fin.succ i ∈ insert (0 : Fin (j + 1)) (emb J₁) ↔
              Fin.succ i ∈ insert (0 : Fin (j + 1)) (emb J₂) := by rw [heq]
          simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, emb, Finset.mem_image,
            Fin.succ_inj, exists_eq_right] at hmem
          exact hmem
        · intro I hI
          simp only [P1, Finset.mem_filter] at hI
          let J : Finset (Fin j) := Finset.univ.filter (fun i => i.succ ∈ I)
          refine ⟨J, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          ext x
          refine Fin.cases ?_ ?_ x
          · simp [hI.2]
          · intro i
            simp [emb, J, Fin.succ_ne_zero, Fin.succ_inj]
        · intro J _
          have h0not : (0 : Fin (j + 1)) ∉ emb J := by
            simp only [emb, Finset.mem_image]
            rintro ⟨i, _, hi⟩
            exact Fin.succ_ne_zero i hi
          have hdisj0 : Disjoint ({(0 : Fin (j + 1))} : Finset (Fin (j + 1))) (emb J) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_singleton] at hx1
            subst hx1
            exact h0not hx2
          have hcard : (insert (0 : Fin (j + 1)) (emb J)).card = J.card + 1 := by
            have hu : ({(0 : Fin (j + 1))} : Finset (Fin (j + 1))) ∪ emb J = insert 0 (emb J) := by
              ext x; simp
            rw [← hu, Finset.card_union_of_disjoint hdisj0, Finset.card_singleton,
                Finset.card_image_of_injective J (Fin.succ_injective j)]
            omega
          simp only [F, hcard, pow_succ]
          have hprod :
              (∏ l : Fin d,
                ((5 - (max (m l) ((insert 0 (emb J)).sup (fun i => H i l))).val : ℕ) : ℤ)) =
              (∏ l : Fin d,
                ((5 - (max (max (m l) (H 0 l)) (J.sup (fun i => H i.succ l))).val : ℕ) : ℤ)) := by
            apply Finset.prod_congr rfl
            intro l _
            rw [Finset.sup_insert, Finset.sup_image]
            refine congrArg (fun x : Fin 5 => ((5 - x.val : ℕ) : ℤ)) ?_
            change m l ⊔ (H 0 l ⊔ J.sup (fun i => H i.succ l)) =
              (m l ⊔ H 0 l) ⊔ J.sup (fun i => H i.succ l)
            exact (sup_assoc _ _ _).symm
          rw [hprod]
          ring
      change ∑ I ∈ P, F I = V_aux d m (List.ofFn H)
      rw [hsplit, hsum0, hsum1, V_inclExcl_eq_V_aux j m _, V_inclExcl_eq_V_aux j _ _,
          List.ofFn_succ, V_aux]
      ring

/-- Equation (5) of the manuscript: after `j` `no` answers with thresholds `H : Fin j → Fin d → Fin 5`,
    the number of surviving points in `{0,...,4}^d` equals
    `∑ I ⊆ {0,...,j-1}, (-1)^|I| * ∏ l, (5 - max_{i ∈ I} H i l)`. -/
theorem card_survivingBox_eq_inclExcl {d j : ℕ} (H : Fin j → Fin d → Fin 5) :
    ((survivingBox d 0 (List.ofFn H)).card : ℤ) =
      ∑ I ∈ (Finset.univ : Finset (Fin j)).powerset,
        (-1 : ℤ) ^ I.card *
          ∏ l : Fin d, ((5 - (I.sup (fun i => H i l)).val : ℕ) : ℤ) := by
  rw [card_survivingBox, ← V_inclExcl_eq_V_aux]
  unfold V_inclExcl
  apply Finset.sum_congr rfl
  intro I _
  congr 1

#print axioms card_survivingBox
#print axioms card_survivingBox_eq_inclExcl

/-! ## Section 2: General Split-and-Permute Infrastructure for `p = 5` -/

/-- `t` distinguishes all digit vectors in `S ⊆ {0,...,4}^d` on the true mod-5 binomial oracle. -/
private def InjectiveOnVec (d : ℕ) (S : Finset (Fin d → Fin 5)) (t : QueryTree (5 ^ d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, t.eval 5 (ofDigits 5 d x) = t.eval 5 (ofDigits 5 d y) → x = y

private lemma card_le_two_pow_depth_vec {d : ℕ} (S : Finset (Fin d → Fin 5))
    (t : QueryTree (5 ^ d)) (ht : InjectiveOnVec d S t) :
    S.card ≤ 2 ^ t.depth := by
  have hcard : (S.image (ofDigits 5 d)).card = S.card :=
    Finset.card_image_of_injective S (ofDigits_injective (by omega))
  rw [← hcard]
  apply QueryTree.card_le_two_pow_depth_of_injective_on (p := 5)
  intro n₁ hn₁ n₂ hn₂ hev
  rw [Finset.mem_image] at hn₁ hn₂
  rcases hn₁ with ⟨x, hx, rfl⟩
  rcases hn₂ with ⟨y, hy, rfl⟩
  rw [ht x hx y hy hev]

private lemma V_aux_le_two_pow_of_injective {d : ℕ} {m : Fin d → Fin 5}
    {H : List (Fin d → Fin 5)} {t : QueryTree (5 ^ d)} {u : ℕ}
    (ht : InjectiveOnVec d (survivingBox d m H) t) (hd : t.depth ≤ u) :
    V_aux d m H ≤ (2 ^ u : ℤ) := by
  rw [← card_survivingBox]
  have h1 : (survivingBox d m H).card ≤ 2 ^ t.depth := card_le_two_pow_depth_vec _ t ht
  have h2 : 2 ^ t.depth ≤ 2 ^ u := Nat.pow_le_pow_right (by omega : 0 < 2) hd
  have h3 : (survivingBox d m H).card ≤ 2 ^ u := le_trans h1 h2
  exact_mod_cast h3

/-- Permute the base-5 digit positions of every query in `t : QueryTree (5 ^ d)` by `σ`. -/
private def permTree {d : ℕ} (σ : Equiv.Perm (Fin d)) : QueryTree (5 ^ d) → QueryTree (5 ^ d)
  | .leaf ans => .leaf ans
  | .ask k yes no =>
    let k' : Fin (5 ^ d) :=
      ⟨ofDigits 5 d (fun i => digitsOf 5 d (by omega) k.val (σ i)),
       ofDigits_lt (by omega) _⟩
    .ask k' (permTree σ yes) (permTree σ no)

private lemma permTree_depth {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    ∀ t : QueryTree (5 ^ d), (permTree σ t).depth = t.depth
  | .leaf _ => rfl
  | .ask _ yes no => by
      simp [permTree, QueryTree.depth, permTree_depth σ yes, permTree_depth σ no]

private lemma permTree_eval {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin 5) :
    ∀ t : QueryTree (5 ^ d),
      (permTree σ t).eval 5 (ofDigits 5 d (x ∘ σ)) = t.eval 5 (ofDigits 5 d x)
  | .leaf _ => rfl
  | .ask k yes no => by
      simp only [permTree, QueryTree.eval]
      let k' : Fin (5 ^ d) :=
        ⟨ofDigits 5 d (fun i => digitsOf 5 d (by omega) k.val (σ i)),
         ofDigits_lt (by omega) _⟩
      have hiff :
          (ofDigits 5 d (x ∘ σ)).choose k'.val % 5 ≠ 0 ↔
            (ofDigits 5 d x).choose k.val % 5 ≠ 0 := by
        rw [choose_ofDigits_iff prime_five' (x ∘ σ) k', choose_ofDigits_iff prime_five' x k]
        have hdig : ∀ i : Fin d, digitsOf 5 d (by omega) k'.val i =
            digitsOf 5 d (by omega) k.val (σ i) := by
          intro i
          exact congrFun (digitsOf_ofDigits (p := 5) (by omega)
            (fun j => digitsOf 5 d (by omega) k.val (σ j))) i
        constructor
        · intro h j
          have hj := h (σ.symm j)
          rw [hdig (σ.symm j)] at hj
          simpa [Function.comp] using hj
        · intro h i
          rw [hdig i]
          exact h (σ i)
      by_cases hc : (ofDigits 5 d x).choose k.val % 5 ≠ 0
      · have hc' : (ofDigits 5 d (x ∘ σ)).choose
            (ofDigits 5 d (fun i => digitsOf 5 d (by omega) k.val (σ i))) % 5 ≠ 0 :=
          hiff.mpr hc
        rw [if_pos hc', if_pos hc]
        exact permTree_eval σ x yes
      · have hc' : ¬ ((ofDigits 5 d (x ∘ σ)).choose
            (ofDigits 5 d (fun i => digitsOf 5 d (by omega) k.val (σ i))) % 5 ≠ 0) :=
          fun h => hc (hiff.mp h)
        rw [if_neg hc', if_neg hc]
        exact permTree_eval σ x no

/-- Splitting a tree solving `survivingBox d 0 H` with depth `≤ u + 1` yields a query vector `a`
    and child trees solving the yes- and no-branches with depth `≤ u`. -/
private lemma split_step_vec {d u : ℕ} {H : List (Fin d → Fin 5)} {t : QueryTree (5 ^ d)}
    (ht : InjectiveOnVec d (survivingBox d 0 H) t) (hd : t.depth ≤ u + 1)
    (hcard : 2 ≤ V_aux d 0 H) :
    ∃ (a : Fin d → Fin 5) (yes no : QueryTree (5 ^ d)),
      yes.depth ≤ u ∧ no.depth ≤ u ∧
      InjectiveOnVec d (survivingBox d a H) yes ∧
      InjectiveOnVec d (survivingBox d 0 (a :: H)) no := by
  cases t with
  | leaf ans =>
      have hle1 : (survivingBox d 0 H).card ≤ 1 := by
        have h := card_le_two_pow_depth_vec _ (.leaf ans) ht
        simpa [QueryTree.depth] using h
      have hV := card_survivingBox d H 0
      omega
  | ask k yes no =>
      have hy : yes.depth ≤ u := by simp [QueryTree.depth] at hd; omega
      have hn : no.depth ≤ u := by simp [QueryTree.depth] at hd; omega
      let a : Fin d → Fin 5 := digitsOf 5 d (by omega) k.val
      refine ⟨a, yes, no, hy, hn, ?_, ?_⟩
      · intro x hx y hy' hev
        have hx0 : x ∈ survivingBox d 0 H := by
          simp only [survivingBox, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨fun l => Fin.zero_le _, hx.2⟩
        have hy0 : y ∈ survivingBox d 0 H := by
          simp only [survivingBox, Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
          exact ⟨fun l => Fin.zero_le _, hy'.2⟩
        have hcx : (ofDigits 5 d x).choose k.val % 5 ≠ 0 := by
          rw [choose_ofDigits_iff prime_five' x k]
          simp only [survivingBox, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact fun l => hx.1 l
        have hcy : (ofDigits 5 d y).choose k.val % 5 ≠ 0 := by
          rw [choose_ofDigits_iff prime_five' y k]
          simp only [survivingBox, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
          exact fun l => hy'.1 l
        apply ht x hx0 y hy0
        simp only [QueryTree.eval]
        rw [if_pos hcx, if_pos hcy]
        exact hev
      · intro x hx y hy' hev
        have hx0 : x ∈ survivingBox d 0 H := by
          simp only [survivingBox, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1, fun h hh => hx.2 h (List.mem_cons.mpr (Or.inr hh))⟩
        have hy0 : y ∈ survivingBox d 0 H := by
          simp only [survivingBox, Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
          exact ⟨hy'.1, fun h hh => hy'.2 h (List.mem_cons.mpr (Or.inr hh))⟩
        have hcx : ¬ ((ofDigits 5 d x).choose k.val % 5 ≠ 0) := by
          rw [choose_ofDigits_iff prime_five' x k]
          simp only [survivingBox, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hx.2 a (List.mem_cons.mpr (Or.inl rfl))
        have hcy : ¬ ((ofDigits 5 d y).choose k.val % 5 ≠ 0) := by
          rw [choose_ofDigits_iff prime_five' y k]
          simp only [survivingBox, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
          exact hy'.2 a (List.mem_cons.mpr (Or.inl rfl))
        apply ht x hx0 y hy0
        simp only [QueryTree.eval, hcx, hcy, ↓reduceIte, hev]

/-- Applying any coordinate permutation `σ` fixing every vector in `H` transports the child
    trees to `a ∘ σ`. -/
private lemma perm_branches {d u : ℕ} {H : List (Fin d → Fin 5)} {a : Fin d → Fin 5}
    {yes no : QueryTree (5 ^ d)} (σ : Equiv.Perm (Fin d))
    (hfix : ∀ h ∈ H, h ∘ σ = h)
    (hy_d : yes.depth ≤ u) (hn_d : no.depth ≤ u)
    (hy : InjectiveOnVec d (survivingBox d a H) yes)
    (hn : InjectiveOnVec d (survivingBox d 0 (a :: H)) no) :
    (permTree σ yes).depth ≤ u ∧ (permTree σ no).depth ≤ u ∧
    InjectiveOnVec d (survivingBox d (a ∘ σ) H) (permTree σ yes) ∧
    InjectiveOnVec d (survivingBox d 0 ((a ∘ σ) :: H)) (permTree σ no) := by
  refine ⟨by rwa [permTree_depth], by rwa [permTree_depth], ?_, ?_⟩
  · intro x hx y hy' hev
    have hmem : ∀ z ∈ survivingBox d (a ∘ σ) H, z ∘ σ.symm ∈ survivingBox d a H := by
      intro z hz
      simp only [survivingBox, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine ⟨?_, ?_⟩
      · intro j
        have hj := hz.1 (σ.symm j)
        simpa [Function.comp] using hj
      · intro h hh hle
        apply hz.2 h hh
        intro i
        have hi := hle (σ i)
        have hhi : h (σ i) = h i := congrFun (hfix h hh) i
        simpa [Function.comp, hhi] using hi
    have hcomp : ∀ z : Fin d → Fin 5, (z ∘ σ.symm) ∘ σ = z := fun z => by
      funext i; simp [Function.comp]
    have hev' : yes.eval 5 (ofDigits 5 d (x ∘ σ.symm)) = yes.eval 5 (ofDigits 5 d (y ∘ σ.symm)) := by
      rw [← permTree_eval σ (x ∘ σ.symm) yes, ← permTree_eval σ (y ∘ σ.symm) yes,
          hcomp x, hcomp y]
      exact hev
    have hxy := hy (x ∘ σ.symm) (hmem x hx) (y ∘ σ.symm) (hmem y hy') hev'
    calc
      x = (x ∘ σ.symm) ∘ σ := (hcomp x).symm
      _ = (y ∘ σ.symm) ∘ σ := by rw [hxy]
      _ = y := hcomp y
  · intro x hx y hy' hev
    have hmem : ∀ z ∈ survivingBox d 0 ((a ∘ σ) :: H), z ∘ σ.symm ∈ survivingBox d 0 (a :: H) := by
      intro z hz
      simp only [survivingBox, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hz ⊢
      refine ⟨fun _ => Fin.zero_le _, ?_⟩
      intro h hh hle
      rcases hh with heq | hh
      · rw [heq] at hle
        apply hz.2 (a ∘ σ) (Or.inl rfl)
        intro i
        have hi := hle (σ i)
        simpa [Function.comp] using hi
      · apply hz.2 h (Or.inr hh)
        intro i
        have hi := hle (σ i)
        have hhi : h (σ i) = h i := congrFun (hfix h hh) i
        simpa [Function.comp, hhi] using hi
    have hcomp : ∀ z : Fin d → Fin 5, (z ∘ σ.symm) ∘ σ = z := fun z => by
      funext i; simp [Function.comp]
    have hev' : no.eval 5 (ofDigits 5 d (x ∘ σ.symm)) = no.eval 5 (ofDigits 5 d (y ∘ σ.symm)) := by
      rw [← permTree_eval σ (x ∘ σ.symm) no, ← permTree_eval σ (y ∘ σ.symm) no,
          hcomp x, hcomp y]
      exact hev
    have hxy := hn (x ∘ σ.symm) (hmem x hx) (y ∘ σ.symm) (hmem y hy') hev'
    calc
      x = (x ∘ σ.symm) ∘ σ := (hcomp x).symm
      _ = (y ∘ σ.symm) ∘ σ := by rw [hxy]
      _ = y := hcomp y

/-! ### Selection Sort on Coordinate Blocks -/

private lemma exists_min_in_list {α : Type*} (f : α → Fin 5) :
    ∀ (x : α) (L : List α), ∃ m ∈ x :: L, ∀ y ∈ x :: L, f m ≤ f y
  | x, [] => ⟨x, List.mem_cons.mpr (Or.inl rfl), fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact le_refl _⟩
  | x, y :: L => by
      rcases exists_min_in_list f y L with ⟨m, hm, hmin⟩
      by_cases hxm : f x ≤ f m
      · refine ⟨x, List.mem_cons.mpr (Or.inl rfl), fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_refl _
        · exact le_trans hxm (hmin z hz')
      · refine ⟨m, List.mem_cons.mpr (Or.inr hm), fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_of_lt (lt_of_not_ge hxm)
        · exact hmin z hz'

private lemma exists_perm_sorted_on {d : ℕ} :
    ∀ (L : List (Fin d)), L.Nodup → ∀ (a : Fin d → Fin 5),
      ∃ σ : Equiv.Perm (Fin d),
        (∀ x : Fin d, x ∉ L → σ x = x) ∧
        (L.map (fun i => a (σ i))).Pairwise (· ≤ ·)
  | [], _, _ => ⟨Equiv.refl _, fun _ _ => rfl, List.Pairwise.nil⟩
  | i :: rest, hnd, a => by
      have hi_notin : i ∉ rest := (List.nodup_cons.mp hnd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      rcases exists_min_in_list a i rest with ⟨m, hm, hmin⟩
      let τ : Equiv.Perm (Fin d) := Equiv.swap i m
      have hτ_fix : ∀ x : Fin d, x ∉ i :: rest → τ x = x := by
        intro x hx
        have hxi : x ≠ i := fun h => hx (List.mem_cons.mpr (Or.inl h))
        have hxm : x ≠ m := fun h => hx (h ▸ hm)
        exact Equiv.swap_apply_of_ne_of_ne hxi hxm
      rcases exists_perm_sorted_on rest hrest_nd (a ∘ τ) with ⟨σ₁, hσ₁_fix, hσ₁_sorted⟩
      let σ : Equiv.Perm (Fin d) := σ₁.trans τ
      refine ⟨σ, ?_, ?_⟩
      · intro x hx
        have hxrest : x ∉ rest := fun h => hx (List.mem_cons.mpr (Or.inr h))
        simp only [σ, Equiv.trans_apply, hσ₁_fix x hxrest, hτ_fix x hx]
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [List.mem_map] at hv
          rcases hv with ⟨j, hj, rfl⟩
          have hσ₁i : σ₁ i = i := hσ₁_fix i hi_notin
          have hσ₁j_mem : σ₁ j ∈ rest := by
            by_contra hnot
            have hfix := hσ₁_fix (σ₁ j) hnot
            have heq : σ₁ j = j := σ₁.injective hfix
            rw [heq] at hnot
            exact hnot hj
          have hτ_mem : τ (σ₁ j) ∈ i :: rest := by
            by_cases h1 : σ₁ j = i
            · rw [h1]; simpa [τ] using hm
            · by_cases h2 : σ₁ j = m
              · rw [h2]; simp [τ]
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                exact List.mem_cons.mpr (Or.inr hσ₁j_mem)
          simp only [σ, Equiv.trans_apply, hσ₁i, τ, Equiv.swap_apply_left]
          exact hmin (τ (σ₁ j)) hτ_mem
        · simpa [σ, Function.comp] using hσ₁_sorted

private lemma comp_perm_eq_of_const_on {d : ℕ} {L : List (Fin d)}
    {σ : Equiv.Perm (Fin d)} (hfix : ∀ x, x ∉ L → σ x = x)
    {h : Fin d → Fin 5} (hconst : ∀ i ∈ L, ∀ j ∈ L, h i = h j) :
    h ∘ σ = h := by
  funext x
  by_cases hx : x ∈ L
  · have hσx : σ x ∈ L := by
      by_contra hnot
      have heq : σ x = x := σ.injective (hfix (σ x) hnot)
      rw [heq] at hnot
      exact hnot hx
    exact hconst (σ x) hσx x hx
  · simp [hfix x hx]

private lemma pairwise_le_pair {α : Type*} [LE α] {x y : α}
    (h : ([x, y] : List α).Pairwise (· ≤ ·)) : x ≤ y := by
  rcases List.pairwise_cons.mp h with ⟨h1, _⟩
  exact h1 y (List.mem_cons.mpr (Or.inl rfl))

private lemma pairwise_le_triple {α : Type*} [LE α] {x y z : α}
    (h : ([x, y, z] : List α).Pairwise (· ≤ ·)) : x ≤ y ∧ y ≤ z := by
  rcases List.pairwise_cons.mp h with ⟨h1, h2⟩
  exact ⟨h1 y (List.mem_cons.mpr (Or.inl rfl)), pairwise_le_pair h2⟩

private lemma pairwise_le_six {α : Type*} [LE α] {x0 x1 x2 x3 x4 x5 : α}
    (h : ([x0, x1, x2, x3, x4, x5] : List α).Pairwise (· ≤ ·)) :
    x0 ≤ x1 ∧ x1 ≤ x2 ∧ x2 ≤ x3 ∧ x3 ≤ x4 ∧ x4 ≤ x5 := by
  rcases List.pairwise_cons.mp h with ⟨h0, r1⟩
  rcases List.pairwise_cons.mp r1 with ⟨h1, r2⟩
  rcases List.pairwise_cons.mp r2 with ⟨h2, r3⟩
  have h345 := pairwise_le_triple r3
  exact ⟨h0 x1 (List.mem_cons.mpr (Or.inl rfl)),
         h1 x2 (List.mem_cons.mpr (Or.inl rfl)),
         h2 x3 (List.mem_cons.mpr (Or.inl rfl)),
         h345.1, h345.2⟩

/-! ## Section 3: Three Digits Modulo 5 (`T_5(3) = 8`) -/

private lemma fin5_max_val (a b : Fin 5) : (max a b).val = max a.val b.val := by
  revert a b; decide

private lemma fin5_val_one : (1 : Fin 5).val = 1 := rfl
private lemma fin5_val_two : (2 : Fin 5).val = 2 := rfl

private lemma fin5_max_zero (a : Fin 5) : max a (0 : Fin 5) = a := by
  revert a; decide

private lemma fin5_max_one_one (a : Fin 5) : max (max a (1 : Fin 5)) (1 : Fin 5) = max a 1 := by
  revert a; decide

private lemma fin5_max_one_two (a : Fin 5) : max (max a (1 : Fin 5)) (2 : Fin 5) = max a 2 := by
  revert a; decide

private lemma fin5_max_two_one (a : Fin 5) : max (max a (2 : Fin 5)) (1 : Fin 5) = max a 2 := by
  revert a; decide

private lemma prod_fin3 {α : Type*} [CommMonoid α] (f : Fin 3 → α) :
    ∏ i : Fin 3, f i = f 0 * f 1 * f 2 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
  change f 0 * (f 1 * (f 2 * 1)) = f 0 * f 1 * f 2
  simp only [mul_one, mul_assoc]

private lemma prod_fin6 {α : Type*} [CommMonoid α] (f : Fin 6 → α) :
    ∏ i : Fin 6, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
  change f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * 1))))) =
    f 0 * f 1 * f 2 * f 3 * f 4 * f 5
  simp only [mul_one, mul_assoc]

private def P3 (u v w : Fin 5) : ℤ :=
  ((5 - u.val : ℕ) : ℤ) * ((5 - v.val : ℕ) : ℤ) * ((5 - w.val : ℕ) : ℤ)

private def B3 (u v w : Fin 5) : ℤ :=
  ((5 - u.val : ℕ) : ℤ) * ((5 - v.val : ℕ) : ℤ) * ((5 - w.val : ℕ) : ℤ) -
  ((5 - max u.val 1 : ℕ) : ℤ) * ((5 - max v.val 1 : ℕ) : ℤ) * ((5 - max w.val 1 : ℕ) : ℤ)

private lemma P3_step1_three_digits (u v w : Fin 5) :
    61 ≤ P3 u v w → P3 u v w ≤ 64 → u = 1 ∧ v = 1 ∧ w = 1 := by
  revert u v w; decide +kernel

private lemma B3_no_step2_three_digits (u v w : Fin 5) :
    ¬ (29 ≤ B3 u v w ∧ B3 u v w ≤ 32) := by
  revert u v w; decide +kernel

private lemma V_aux3_nil (a : Fin 3 → Fin 5) : V_aux 3 a [] = P3 (a 0) (a 1) (a 2) := by
  rw [V_aux, prod_fin3]
  rfl

private lemma V_aux3_ones (a : Fin 3 → Fin 5) :
    V_aux 3 a [fun _ => (1 : Fin 5)] = B3 (a 0) (a 1) (a 2) := by
  simp only [V_aux, B3, fin5_max_val, fin5_val_one]
  rw [prod_fin3, prod_fin3]

private lemma V_aux_step_no {d : ℕ} {H : List (Fin d → Fin 5)} (a : Fin d → Fin 5) :
    V_aux d 0 (a :: H) = V_aux d 0 H - V_aux d a H := by
  change V_aux d 0 H - V_aux d (fun l => max ((0 : Fin d → Fin 5) l) (a l)) H =
    V_aux d 0 H - V_aux d a H
  congr 2

/-- Lower bound for three digits modulo 5: every adaptive tree needs at least 8 queries. -/
theorem five_three_lower_bound (t : QueryTree (5 ^ 3)) (ht : t.Solves 5 3) :
    8 ≤ t.depth := by
  by_contra hlt
  have hd : t.depth ≤ 7 := by omega
  have hinj0 : InjectiveOnVec 3 (survivingBox 3 0 []) t := by
    intro x _ y _ hev
    have hx := ht (ofDigits 5 3 x) (ofDigits_lt (by omega) x)
    have hy := ht (ofDigits 5 3 y) (ofDigits_lt (by omega) y)
    exact ofDigits_injective (by omega) (hx.symm.trans (hev.trans hy))
  have hV0 : V_aux 3 0 [] = 125 := by rw [V_aux3_nil]; simp only [Pi.zero_apply]; decide
  rcases split_step_vec hinj0 hd (by omega) with ⟨a₁, yes₁, no₁, hy₁, hn₁, hinjY₁, hinjN₁⟩
  have hY₁ : V_aux 3 a₁ [] ≤ 64 := V_aux_le_two_pow_of_injective hinjY₁ hy₁
  have hN₁ : V_aux 3 0 [a₁] ≤ 64 := V_aux_le_two_pow_of_injective hinjN₁ hn₁
  rw [V_aux_step_no, hV0] at hN₁
  rw [V_aux3_nil] at hY₁ hN₁
  have ha₁_parts := P3_step1_three_digits (a₁ 0) (a₁ 1) (a₁ 2) (by omega) hY₁
  have ha₁ : a₁ = fun _ => (1 : Fin 5) := by
    funext l
    fin_cases l
    · exact ha₁_parts.1
    · exact ha₁_parts.2.1
    · exact ha₁_parts.2.2
  subst ha₁
  have hV1 : V_aux 3 0 [fun _ => (1 : Fin 5)] = 61 := by
    rw [V_aux3_ones]; simp only [Pi.zero_apply]; decide
  rcases split_step_vec hinjN₁ hn₁ (by omega) with ⟨a₂, yes₂, no₂, hy₂, hn₂, hinjY₂, hinjN₂⟩
  have hY₂ : V_aux 3 a₂ [fun _ => (1 : Fin 5)] ≤ 32 := V_aux_le_two_pow_of_injective hinjY₂ hy₂
  have hN₂ : V_aux 3 0 [a₂, fun _ => (1 : Fin 5)] ≤ 32 := V_aux_le_two_pow_of_injective hinjN₂ hn₂
  rw [V_aux_step_no, hV1] at hN₂
  rw [V_aux3_ones] at hY₂ hN₂
  exact B3_no_step2_three_digits (a₂ 0) (a₂ 1) (a₂ 2) ⟨by omega, hY₂⟩

/-- Exact three-digit complexity modulo 5: `T_5(3) = 8`. -/
theorem pascalCost_five_three : pascalCost 5 3 = 8 := by
  apply le_antisymm
  · have h := pascalCost_five_le_two_blocks 3
    simpa using h
  · exact le_pascalCost prime_five' five_three_lower_bound

#print axioms five_three_lower_bound
#print axioms pascalCost_five_three


end PascalOracle
