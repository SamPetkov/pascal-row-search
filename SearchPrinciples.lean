import Mathlib
import PascalOracle
import DigitEncoding
import PascalTrees

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PascalOracle

private lemma prime_five' : Nat.Prime 5 := by norm_num

/-! ## Section 6: Non-Adaptive Separating Family Complexity (`d * (p - 1)`) -/

/-- A non-adaptive query family `qs : Fin m → Fin (p ^ d)` identifies every row `< p ^ d`
    from the true binomial oracle `Nat.choose n k % p ≠ 0`. -/
def NonAdaptiveSolves (p d m : ℕ) (qs : Fin m → Fin (p ^ d)) : Prop :=
  ∀ n₁ < p ^ d, ∀ n₂ < p ^ d,
    (∀ i : Fin m, (n₁.choose (qs i).val % p ≠ 0 ↔ n₂.choose (qs i).val % p ≠ 0)) → n₁ = n₂

private lemma ofDigits_digitsOf {p d : ℕ} (hp : 0 < p) :
    ∀ n : ℕ, n < p ^ d → ofDigits p d (digitsOf p d hp n) = n := by
  induction d with
  | zero =>
      intro n hn
      simp only [pow_zero] at hn
      simp [ofDigits]
      omega
  | succ d ih =>
      intro n hn
      have hdiv_lt : n / p < p ^ d := by
        rw [pow_succ'] at hn
        by_contra hge
        have hle : p ^ d ≤ n / p := Nat.le_of_not_lt hge
        have hmul : p * p ^ d ≤ p * (n / p) := Nat.mul_le_mul_left p hle
        have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
        omega
      have hsucc : ofDigits p (d + 1) (digitsOf p (d + 1) hp n) =
          p * ofDigits p d (digitsOf p d hp (n / p)) + n % p := by
        unfold ofDigits
        rw [Fin.sum_univ_succ]
        have hsum :
            (∑ i : Fin d, (digitsOf p (d + 1) hp n i.succ).val * p ^ (i.succ : Fin (d + 1)).val) =
              p * ∑ i : Fin d, (digitsOf p d hp (n / p) i).val * p ^ i.val := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [digitsOf, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
          ring
        rw [hsum]
        simp only [digitsOf, Fin.val_zero, pow_zero, Nat.div_one, Nat.mul_one]
        omega
      rw [hsucc, ih (n / p) hdiv_lt, Nat.div_add_mod]

/-- Non-adaptive upper bound: `d * (p - 1)` single-digit threshold queries separate all `p ^ d` rows. -/
theorem nonAdaptive_upper_bound {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ∃ qs : Fin (d * (p - 1)) → Fin (p ^ d), NonAdaptiveSolves p d (d * (p - 1)) qs := by
  have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
  let qs : Fin (d * (p - 1)) → Fin (p ^ d) := fun idx =>
    let pos := idx.val / (p - 1)
    let thr := idx.val % (p - 1) + 1
    have hpos : pos < d := by
      have hlt := idx.isLt
      by_contra hge
      have hle : d ≤ pos := Nat.le_of_not_lt hge
      have hmul : (p - 1) * d ≤ (p - 1) * pos := Nat.mul_le_mul_left (p - 1) hle
      have hdm : (p - 1) * pos + idx.val % (p - 1) = idx.val := Nat.div_add_mod idx.val (p - 1)
      have hcomm : (p - 1) * d = d * (p - 1) := Nat.mul_comm _ _
      omega
    have hthr : thr < p := by
      have hmod : idx.val % (p - 1) < p - 1 := Nat.mod_lt idx.val hp1_pos
      have := hp.two_le
      omega
    have hk : thr * p ^ pos < p ^ d := by
      have hsplit : d = pos + 1 + (d - pos - 1) := by omega
      calc
        thr * p ^ pos < p * p ^ pos := Nat.mul_lt_mul_of_pos_right hthr (Nat.pow_pos hp.pos)
        _ = p ^ (pos + 1) := (pow_succ' p pos).symm
        _ ≤ p ^ d := Nat.pow_le_pow_right hp.pos (by omega)
    ⟨thr * p ^ pos, hk⟩
  refine ⟨qs, ?_⟩
  intro n₁ hn₁ n₂ hn₂ hsep
  have hdigs : digitsOf p d hp.pos n₁ = digitsOf p d hp.pos n₂ := by
    funext l
    apply Fin.ext
    have hthr_iff : ∀ t : ℕ, 1 ≤ t → t < p →
        (t ≤ n₁ / p ^ l.val % p ↔ t ≤ n₂ / p ^ l.val % p) := by
      intro t ht1 htp
      have hidx_lt : l.val * (p - 1) + (t - 1) < d * (p - 1) := by
        have h1 : l.val + 1 ≤ d := l.isLt
        have h2 : (l.val + 1) * (p - 1) ≤ d * (p - 1) := Nat.mul_le_mul_right (p - 1) h1
        rw [Nat.add_mul, Nat.one_mul] at h2
        omega
      let idx : Fin (d * (p - 1)) := ⟨l.val * (p - 1) + (t - 1), hidx_lt⟩
      have hdiv_mod : idx.val / (p - 1) = l.val ∧ idx.val % (p - 1) = t - 1 := by
        have hdm_eq : (p - 1) * l.val + (t - 1) = idx.val := by
          dsimp only [idx]; rw [Nat.mul_comm]
        have hdm : (p - 1) * (idx.val / (p - 1)) + idx.val % (p - 1) = idx.val :=
          Nat.div_add_mod idx.val (p - 1)
        have hlt : idx.val % (p - 1) < p - 1 := Nat.mod_lt idx.val hp1_pos
        have hq : idx.val / (p - 1) = l.val := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · have hmul : (p - 1) * (idx.val / (p - 1) + 1) ≤ (p - 1) * l.val :=
              Nat.mul_le_mul_left (p - 1) h
            rw [Nat.mul_add, Nat.mul_one] at hmul; omega
          · have hmul : (p - 1) * (l.val + 1) ≤ (p - 1) * (idx.val / (p - 1)) :=
              Nat.mul_le_mul_left (p - 1) h
            rw [Nat.mul_add, Nat.mul_one] at hmul; omega
        rw [hq] at hdm
        exact ⟨hq, by omega⟩
      have hqs_val : (qs idx).val = t * p ^ l.val := by
        simp only [qs, hdiv_mod.1, hdiv_mod.2]
        have : t - 1 + 1 = t := by omega
        rw [this]
      have hsingle : ∀ n : ℕ, n < p ^ d →
          (n.choose (t * p ^ l.val) % p ≠ 0 ↔ t ≤ n / p ^ l.val % p) := by
        intro n hn
        have hklt : t * p ^ l.val < p ^ d := by
          rw [← hqs_val]; exact (qs idx).isLt
        rw [choose_mod_prime_ne_zero_iff_digits_le hp d n (t * p ^ l.val) hn hklt]
        have hdigit_k : ∀ i < d, (t * p ^ l.val) / p ^ i % p = if i = l.val then t else 0 := by
          intro i hi
          by_cases hil : i = l.val
          · rw [hil, if_pos rfl]
            have hdiv : t * p ^ l.val / p ^ l.val = t := by
              rw [Nat.mul_comm t (p ^ l.val), Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
            rw [hdiv, Nat.mod_eq_of_lt htp]
          · rw [if_neg hil]
            rcases Nat.lt_or_gt_of_ne hil with hlt | hgt
            · have hsplit : l.val = i + (l.val - i - 1 + 1) := by omega
              have hEq : p ^ i * (p * (t * p ^ (l.val - i - 1))) = t * p ^ l.val := by
                calc
                  p ^ i * (p * (t * p ^ (l.val - i - 1)))
                      = t * (p ^ i * (p ^ (l.val - i - 1) * p)) := by ring
                  _ = t * (p ^ i * p ^ (l.val - i - 1 + 1)) := by rw [← Nat.pow_succ]
                  _ = t * p ^ (i + (l.val - i - 1 + 1)) := by rw [← Nat.pow_add]
                  _ = t * p ^ l.val := by rw [← hsplit]
              have hdiv : t * p ^ l.val / p ^ i = p * (t * p ^ (l.val - i - 1)) := by
                rw [← hEq, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
              rw [hdiv, Nat.mod_eq_zero_of_dvd (dvd_mul_right p _)]
            · have hlt_k : t * p ^ l.val < p ^ i := by
                calc
                  t * p ^ l.val < p * p ^ l.val :=
                    Nat.mul_lt_mul_of_pos_right htp (Nat.pow_pos hp.pos)
                  _ = p ^ (l.val + 1) := (pow_succ' p l.val).symm
                  _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hgt
              rw [Nat.div_eq_of_lt hlt_k, Nat.zero_mod]
        constructor
        · intro hall
          have hl := hall l.val l.isLt
          rwa [hdigit_k l.val l.isLt, if_pos rfl] at hl
        · intro hle i hi
          rw [hdigit_k i hi]
          split_ifs with heq
          · subst heq; exact hle
          · exact Nat.zero_le _
      have hsep_idx := hsep idx
      rw [hqs_val, hsingle n₁ hn₁, hsingle n₂ hn₂] at hsep_idx
      exact hsep_idx
    have hlt1 : n₁ / p ^ l.val % p < p := Nat.mod_lt _ hp.pos
    have hlt2 : n₂ / p ^ l.val % p < p := Nat.mod_lt _ hp.pos
    dsimp only [digitsOf]
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (hthr_iff (n₂ / p ^ l.val % p) (by omega) hlt2).mpr (le_refl _)
      omega
    · have h2 := (hthr_iff (n₁ / p ^ l.val % p) (by omega) hlt1).mp (le_refl _)
      omega
  rw [← ofDigits_digitsOf hp.pos n₁ hn₁, ← ofDigits_digitsOf hp.pos n₂ hn₂, hdigs]

/-- Non-adaptive lower bound via a maximal increasing chain of length `d * (p - 1) + 1`:
    every non-adaptive separating family requires at least `d * (p - 1)` queries. -/
theorem nonAdaptive_lower_bound {p : ℕ} (hp : p.Prime) (d m : ℕ)
    (qs : Fin m → Fin (p ^ d)) (h : NonAdaptiveSolves p d m qs) :
    d * (p - 1) ≤ m := by
  have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
  let chain : Fin (d * (p - 1) + 1) → (Fin d → Fin p) := fun t l =>
    if h1 : t.val ≤ l.val * (p - 1) then ⟨0, hp.pos⟩
    else if h2 : t.val < (l.val + 1) * (p - 1) then
      ⟨t.val - l.val * (p - 1), by
        have hmul : (l.val + 1) * (p - 1) = l.val * (p - 1) + (p - 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have := hp.two_le; omega⟩
    else ⟨p - 1, by have := hp.two_le; omega⟩
  have hmono : ∀ t₁ t₂ : Fin (d * (p - 1) + 1), t₁.val ≤ t₂.val →
      ∀ l : Fin d, (chain t₁ l).val ≤ (chain t₂ l).val := by
    intro t₁ t₂ ht l
    have hmul : (l.val + 1) * (p - 1) = l.val * (p - 1) + (p - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    dsimp only [chain]
    split_ifs
    all_goals
      try dsimp only
      omega
  have hstep_ne : ∀ s : Fin (d * (p - 1)),
      ofDigits p d (chain ⟨s.val, by omega⟩) ≠ ofDigits p d (chain ⟨s.val + 1, by omega⟩) := by
    intro s heq
    have hvec := ofDigits_injective hp.pos heq
    have hl_lt : s.val / (p - 1) < d := by
      have hlt := s.isLt
      by_contra hge
      have hle : d ≤ s.val / (p - 1) := Nat.le_of_not_lt hge
      have hmul : (p - 1) * d ≤ (p - 1) * (s.val / (p - 1)) := Nat.mul_le_mul_left (p - 1) hle
      have hdm : (p - 1) * (s.val / (p - 1)) + s.val % (p - 1) = s.val :=
        Nat.div_add_mod s.val (p - 1)
      have hcomm : (p - 1) * d = d * (p - 1) := Nat.mul_comm _ _
      omega
    let l : Fin d := ⟨s.val / (p - 1), hl_lt⟩
    have hval := congrArg (fun f : Fin d → Fin p => (f l).val) hvec
    have hdm : (p - 1) * l.val + s.val % (p - 1) = s.val := Nat.div_add_mod s.val (p - 1)
    have hcomm : (p - 1) * l.val = l.val * (p - 1) := Nat.mul_comm _ _
    have hmodlt : s.val % (p - 1) < p - 1 := Nat.mod_lt s.val hp1_pos
    have hmul : (l.val + 1) * (p - 1) = l.val * (p - 1) + (p - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    dsimp only [chain] at hval
    split_ifs at hval
    all_goals
      try dsimp only at hval
      omega
  let P : Fin m → Fin (d * (p - 1) + 1) → Prop :=
    fun i t => (ofDigits p d (chain t)).choose (qs i).val % p ≠ 0
  have hP_mono : ∀ i t₁ t₂, t₁.val ≤ t₂.val → P i t₁ → P i t₂ := by
    intro i t₁ t₂ ht hP1
    simp only [P] at hP1 ⊢
    rw [choose_ofDigits_iff hp] at hP1 ⊢
    intro l
    exact le_trans (hP1 l) (hmono t₁ t₂ ht l)
  have hex_sep : ∀ s : Fin (d * (p - 1)),
      ∃ i : Fin m, ¬ P i ⟨s.val, by omega⟩ ∧ P i ⟨s.val + 1, by omega⟩ := by
    intro s
    by_contra hall
    push Not at hall
    apply hstep_ne s
    apply h _ (ofDigits_lt hp.pos _) _ (ofDigits_lt hp.pos _)
    intro i
    constructor
    · exact hP_mono i ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩ (by dsimp only; omega)
    · intro h2
      by_contra h1
      exact hall i (fun hc => hc h1) h2
  let f : Fin (d * (p - 1)) → Fin m := fun s => Classical.choose (hex_sep s)
  have hf_spec : ∀ s, ¬ P (f s) ⟨s.val, by omega⟩ ∧ P (f s) ⟨s.val + 1, by omega⟩ :=
    fun s => Classical.choose_spec (hex_sep s)
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have h1 := (hf_spec s₁).2
      have h2 := (hf_spec s₂).1
      rw [heq] at h1
      exact h2 (hP_mono (f s₂) ⟨s₁.val + 1, by omega⟩ ⟨s₂.val, by omega⟩ (by dsimp only; omega) h1)
    · have h1 := (hf_spec s₂).2
      have h2 := (hf_spec s₁).1
      rw [← heq] at h1
      exact h2 (hP_mono (f s₁) ⟨s₂.val + 1, by omega⟩ ⟨s₁.val, by omega⟩ (by dsimp only; omega) h1)
  have hcard := Fintype.card_le_of_injective f hf_inj
  simpa [Fintype.card_fin] using hcard

#print axioms nonAdaptive_upper_bound
#print axioms nonAdaptive_lower_bound

/-! ## Section 7: Optimal Remaining Depth DP Recurrence (Equation (6)) -/

/-- A query tree `t` identifies all rows in a finite set `S ⊆ Fin (p ^ d)`. -/
def SolvesOn (p d : ℕ) (S : Finset (Fin (p ^ d))) (t : QueryTree (p ^ d)) : Prop :=
  ∀ x ∈ S, t.eval p x.val = x.val

/-- Optimal remaining worst-case depth `C(S)` for a finite set `S ⊆ Fin (p ^ d)`. -/
noncomputable def optDepth (p d : ℕ) (S : Finset (Fin (p ^ d))) : ℕ :=
  sInf {m : ℕ | ∃ t : QueryTree (p ^ d), SolvesOn p d S t ∧ t.depth ≤ m}

/-- The subset `S_k` of points in `S` answering `yes` to column `k`. -/
def yesBranch (p d : ℕ) (S : Finset (Fin (p ^ d))) (k : Fin (p ^ d)) : Finset (Fin (p ^ d)) :=
  S.filter (fun x => x.val.choose k.val % p ≠ 0)

/-- The subset `S \ S_k` of points in `S` answering `no` to column `k`. -/
def noBranch (p d : ℕ) (S : Finset (Fin (p ^ d))) (k : Fin (p ^ d)) : Finset (Fin (p ^ d)) :=
  S.filter (fun x => ¬ (x.val.choose k.val % p ≠ 0))

private lemma optDepth_set_nonempty {p d : ℕ} (hp : p.Prime) (S : Finset (Fin (p ^ d))) :
    {m : ℕ | ∃ t : QueryTree (p ^ d), SolvesOn p d S t ∧ t.depth ≤ m}.Nonempty := by
  rcases exists_tree_coord_binsearch hp d with ⟨t, ht, hd⟩
  exact ⟨d * Nat.clog 2 p, t, fun x _ => ht x.val x.isLt, hd⟩

/-- `C(S) = 0` on empty sets and singletons. -/
theorem optDepth_of_card_le_one (p d : ℕ) (S : Finset (Fin (p ^ d))) (hS : S.card ≤ 1) :
    optDepth p d S = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csInf_le (OrderBot.bddBelow _)
  by_cases h0 : S.card = 0
  · have hemp : S = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨.leaf 0, fun x hx => by rw [hemp] at hx; simp at hx, le_refl 0⟩
  · have h1 : S.card = 1 := by omega
    rcases Finset.card_eq_one.mp h1 with ⟨x₀, hx₀⟩
    refine ⟨.leaf x₀.val, fun x hx => ?_, le_refl 0⟩
    rw [hx₀, Finset.mem_singleton] at hx
    subst hx; rfl

private lemma strip_redundant {p d : ℕ} (S : Finset (Fin (p ^ d))) (hS : 2 ≤ S.card) :
    ∀ t : QueryTree (p ^ d), SolvesOn p d S t →
      ∃ k : Fin (p ^ d),
        (yesBranch p d S k).Nonempty ∧ (noBranch p d S k).Nonempty ∧
        1 + max (optDepth p d (yesBranch p d S k)) (optDepth p d (noBranch p d S k)) ≤ t.depth
  | .leaf ans, hsol => by
      rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨x, hx, y, hy, hne⟩
      have hx' : ans = x.val := hsol x hx
      have hy' : ans = y.val := hsol y hy
      exact absurd (Fin.ext (hx'.symm.trans hy')) hne
  | .ask k yes no, hsol => by
      by_cases hy_ne : (yesBranch p d S k).Nonempty
      · by_cases hn_ne : (noBranch p d S k).Nonempty
        · refine ⟨k, hy_ne, hn_ne, ?_⟩
          have hy_sol : SolvesOn p d (yesBranch p d S k) yes := by
            intro x hx
            simp only [yesBranch, Finset.mem_filter] at hx
            have h := hsol x hx.1
            simpa [QueryTree.eval, hx.2] using h
          have hn_sol : SolvesOn p d (noBranch p d S k) no := by
            intro x hx
            simp only [noBranch, Finset.mem_filter] at hx
            have h := hsol x hx.1
            simpa [QueryTree.eval, hx.2] using h
          have hy_le : optDepth p d (yesBranch p d S k) ≤ yes.depth :=
            csInf_le (OrderBot.bddBelow _) ⟨yes, hy_sol, le_refl _⟩
          have hn_le : optDepth p d (noBranch p d S k) ≤ no.depth :=
            csInf_le (OrderBot.bddBelow _) ⟨no, hn_sol, le_refl _⟩
          simp only [QueryTree.depth]
          omega
        · have hy_sol : SolvesOn p d S yes := by
            intro x hx
            have hcond : x.val.choose k.val % p ≠ 0 := by
              by_contra hnot
              exact hn_ne ⟨x, Finset.mem_filter.mpr ⟨hx, fun hc => hc hnot⟩⟩
            have h := hsol x hx
            simpa [QueryTree.eval, hcond] using h
          rcases strip_redundant S hS yes hy_sol with ⟨k', h1, h2, h3⟩
          refine ⟨k', h1, h2, ?_⟩
          simp only [QueryTree.depth]
          omega
      · have hn_sol : SolvesOn p d S no := by
          intro x hx
          have hcond : ¬ (x.val.choose k.val % p ≠ 0) := by
            intro hc
            exact hy_ne ⟨x, Finset.mem_filter.mpr ⟨hx, hc⟩⟩
          have h := hsol x hx
          simpa [QueryTree.eval, hcond] using h
        rcases strip_redundant S hS no hn_sol with ⟨k', h1, h2, h3⟩
        refine ⟨k', h1, h2, ?_⟩
        simp only [QueryTree.depth]
        omega

/-- Equation (6) of the manuscript: for `|S| ≥ 2`,
    `C(S) = 1 + min_k max { C(S_k), C(S \ S_k) }` over nontrivial splits `k`. -/
theorem optDepth_rec {p d : ℕ} (hp : p.Prime) (S : Finset (Fin (p ^ d))) (hS : 2 ≤ S.card) :
    optDepth p d S =
      1 + sInf {m : ℕ | ∃ k : Fin (p ^ d),
        (yesBranch p d S k).Nonempty ∧ (noBranch p d S k).Nonempty ∧
        max (optDepth p d (yesBranch p d S k)) (optDepth p d (noBranch p d S k)) = m} := by
  let M : Set ℕ := {m : ℕ | ∃ k : Fin (p ^ d),
    (yesBranch p d S k).Nonempty ∧ (noBranch p d S k).Nonempty ∧
    max (optDepth p d (yesBranch p d S k)) (optDepth p d (noBranch p d S k)) = m}
  change optDepth p d S = 1 + sInf M
  have hM_ne : M.Nonempty := by
    rcases optDepth_set_nonempty hp S with ⟨_, t, ht, _⟩
    rcases strip_redundant S hS t ht with ⟨k, h1, h2, _⟩
    exact ⟨_, k, h1, h2, rfl⟩
  apply le_antisymm
  · have hle : optDepth p d S - 1 ≤ sInf M := by
      apply le_csInf hM_ne
      rintro m ⟨k, _, _, rfl⟩
      rcases Nat.sInf_mem (optDepth_set_nonempty hp (yesBranch p d S k)) with ⟨ty, hty, hdy⟩
      rcases Nat.sInf_mem (optDepth_set_nonempty hp (noBranch p d S k)) with ⟨tn, htn, hdn⟩
      have hdy' : ty.depth ≤ optDepth p d (yesBranch p d S k) := hdy
      have hdn' : tn.depth ≤ optDepth p d (noBranch p d S k) := hdn
      have hsol : SolvesOn p d S (.ask k ty tn) := by
        intro x hx
        simp only [QueryTree.eval]
        by_cases hc : x.val.choose k.val % p ≠ 0
        · rw [if_pos hc]
          exact hty x (Finset.mem_filter.mpr ⟨hx, hc⟩)
        · rw [if_neg hc]
          exact htn x (Finset.mem_filter.mpr ⟨hx, hc⟩)
      have hcost : optDepth p d S ≤ 1 + max (optDepth p d (yesBranch p d S k))
          (optDepth p d (noBranch p d S k)) := by
        apply csInf_le (OrderBot.bddBelow _)
        refine ⟨.ask k ty tn, hsol, ?_⟩
        simp only [QueryTree.depth]
        omega
      omega
    omega
  · apply le_csInf (optDepth_set_nonempty hp S)
    rintro m ⟨t, ht, htm⟩
    rcases strip_redundant S hS t ht with ⟨k, h1, h2, h3⟩
    have hmem : max (optDepth p d (yesBranch p d S k)) (optDepth p d (noBranch p d S k)) ∈ M :=
      ⟨k, h1, h2, rfl⟩
    have hinf : sInf M ≤ max (optDepth p d (yesBranch p d S k)) (optDepth p d (noBranch p d S k)) :=
      csInf_le (OrderBot.bddBelow _) hmem
    omega

#print axioms optDepth_of_card_le_one
#print axioms optDepth_rec

end PascalOracle
