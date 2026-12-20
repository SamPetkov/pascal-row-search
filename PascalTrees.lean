import Mathlib
import PascalOracle
import FiveDigits
import PascalRows

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PascalOracle

private lemma div_mod_unique {p a b n : ℕ} (hp : 0 < p) (hb : b < p) (hn : p * a + b = n) :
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

private lemma div_lt_of_lt_mul_left {m p q : ℕ} (h : m < p * q) : m / p < q := by
  by_contra hge
  have hle : q ≤ m / p := Nat.le_of_not_lt hge
  have hmul : p * q ≤ p * (m / p) := Nat.mul_le_mul_left p hle
  have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
  omega

/-! ## Section 4: Bridging `FiveDigits.lean` to the True Binomial Oracle (`T_5(5) = 12`) -/

private lemma prime_five : Nat.Prime 5 := by norm_num

/-- Check that every column queried in a `FiveDigits.Plan` is strictly below `bound`. -/
def fivePlanBounded (bound : ℕ) : FiveDigits.Plan → Bool
  | .leaf _ => true
  | .ask k y n => decide (k < bound) && (fivePlanBounded bound y && fivePlanBounded bound n)

/-- Every column queried in `FiveDigits.tree` is an allowed column `k < 5 ^ 5 = 3125`. -/
theorem fiveTree_bounded : fivePlanBounded (5 ^ 5) FiveDigits.tree = true := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 3200000 in
      decide +kernel

/-- Translate a bounded `FiveDigits.Plan` into a `QueryTree (5 ^ 5)` using allowed queries. -/
def fivePlanToQueryTree : (p : FiveDigits.Plan) →
    fivePlanBounded (5 ^ 5) p = true → QueryTree (5 ^ 5)
  | .leaf ans, _ => .leaf ans
  | .ask k y n, h =>
    have h' : k < 5 ^ 5 ∧ fivePlanBounded (5 ^ 5) y = true ∧ fivePlanBounded (5 ^ 5) n = true := by
      simpa [fivePlanBounded, Bool.and_eq_true] using h
    .ask ⟨k, h'.1⟩ (fivePlanToQueryTree y h'.2.1) (fivePlanToQueryTree n h'.2.2)

lemma fivePlanToQueryTree_depth : ∀ (p : FiveDigits.Plan) (hp : fivePlanBounded (5 ^ 5) p = true),
    (fivePlanToQueryTree p hp).depth = FiveDigits.depth p
  | .leaf _, _ => rfl
  | .ask k y n, h => by
      have h' : k < 5 ^ 5 ∧ fivePlanBounded (5 ^ 5) y = true ∧ fivePlanBounded (5 ^ 5) n = true := by
        simpa [fivePlanBounded, Bool.and_eq_true] using h
      simp only [fivePlanToQueryTree, QueryTree.depth, FiveDigits.depth,
        fivePlanToQueryTree_depth y h'.2.1, fivePlanToQueryTree_depth n h'.2.2]

private lemma five_digits_cond_iff {x k : ℕ} (hx : x < 5 ^ 5) (hk : k < 5 ^ 5) :
    x.choose k % 5 ≠ 0 ↔
      (k % 5 ≤ x % 5 ∧ k / 5 % 5 ≤ x / 5 % 5 ∧ k / 25 % 5 ≤ x / 25 % 5 ∧
        k / 125 % 5 ≤ x / 125 % 5 ∧ k / 625 ≤ x / 625) := by
  rw [choose_mod_prime_ne_zero_iff_digits_le prime_five 5 x k hx hk]
  constructor
  · intro hall
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    have h2 := hall 2 (by omega)
    have h3 := hall 3 (by omega)
    have h4 := hall 4 (by omega)
    simp only [pow_zero, Nat.div_one, pow_one] at h0 h1
    norm_num at h2 h3 h4 hx hk
    exact ⟨h0, h1, h2, h3, by rw [Nat.mod_eq_of_lt (by omega : k / 625 < 5), Nat.mod_eq_of_lt (by omega : x / 625 < 5)] at h4; exact h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi
    norm_num at hx hk
    interval_cases i
    · simpa using h0
    · simpa using h1
    · exact h2
    · exact h3
    · change k / 625 % 5 ≤ x / 625 % 5
      rw [Nat.mod_eq_of_lt (by omega : k / 625 < 5), Nat.mod_eq_of_lt (by omega : x / 625 < 5)]; exact h4

lemma fivePlanToQueryTree_eval (x : ℕ) (hx : x < 5 ^ 5) :
    ∀ (p : FiveDigits.Plan) (hp : fivePlanBounded (5 ^ 5) p = true),
      (fivePlanToQueryTree p hp).eval 5 x = FiveDigits.run x p
  | .leaf _, _ => rfl
  | .ask k y n, h => by
      have h' : k < 5 ^ 5 ∧ fivePlanBounded (5 ^ 5) y = true ∧ fivePlanBounded (5 ^ 5) n = true := by
        simpa [fivePlanBounded, Bool.and_eq_true] using h
      simp only [fivePlanToQueryTree, QueryTree.eval, FiveDigits.run]
      by_cases hc : x.choose k % 5 ≠ 0
      · have hc' := (five_digits_cond_iff hx h'.1).mp hc
        rw [if_pos hc, if_pos hc']
        exact fivePlanToQueryTree_eval x hx y h'.2.1
      · have hc' : ¬ (k % 5 ≤ x % 5 ∧ k / 5 % 5 ≤ x / 5 % 5 ∧ k / 25 % 5 ≤ x / 25 % 5 ∧
            k / 125 % 5 ≤ x / 125 % 5 ∧ k / 625 ≤ x / 625) :=
          fun hcond => hc ((five_digits_cond_iff hx h'.1).mpr hcond)
        simp only [hc, hc', ↓reduceIte]
        exact fivePlanToQueryTree_eval x hx n h'.2.2

/-- The 5-digit depth-12 tree on the true `Nat.choose n k % 5 ≠ 0` oracle. -/
def treeFiveDigits : QueryTree (5 ^ 5) :=
  fivePlanToQueryTree FiveDigits.tree fiveTree_bounded

/-- Transport of `FiveDigits.depth_ok` to the true binomial oracle tree. -/
theorem treeFiveDigits_depth : treeFiveDigits.depth = 12 := by
  rw [treeFiveDigits, fivePlanToQueryTree_depth, FiveDigits.depth_ok]

/-- Transport of `FiveDigits.all_rows` to the true `Nat.choose n k % 5 ≠ 0` oracle. -/
theorem treeFiveDigits_solves : treeFiveDigits.Solves 5 5 := by
  intro x hx
  rw [treeFiveDigits, fivePlanToQueryTree_eval x hx FiveDigits.tree fiveTree_bounded]
  exact FiveDigits.all_rows x (by norm_num at hx; exact hx)

/-- The 3125-leaf lower bound by injective transcript: every adaptive tree solving
    all `5 ^ 5 = 3125` rows modulo `5` has depth at least `12`. -/
theorem five_digits_lower_bound (t : QueryTree (5 ^ 5)) (ht : t.Solves 5 5) :
    12 ≤ t.depth := by
  have h := QueryTree.pow_le_two_pow_depth t ht
  by_contra hlt
  have hle : t.depth ≤ 11 := by omega
  have hpow : 2 ^ t.depth ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega : 0 < 2) hle
  norm_num at h hpow
  omega

/-- Exact five-digit complexity modulo 5: `T_5(5) = 12`. -/
theorem pascalCost_five_five : pascalCost 5 5 = 12 := by
  apply le_antisymm
  · exact pascalCost_le treeFiveDigits treeFiveDigits_solves (le_of_eq treeFiveDigits_depth)
  · exact le_pascalCost prime_five five_digits_lower_bound

#print axioms fiveTree_bounded
#print axioms treeFiveDigits_depth
#print axioms treeFiveDigits_solves
#print axioms five_digits_lower_bound
#print axioms pascalCost_five_five

/-! ## Section 5: Bridging `PascalRows.lean` (`T_5(2) = 5`, `T_11(2) = 7`, and Scaling Eq. (4)) -/

private lemma prime_eleven : Nat.Prime 11 := by norm_num

/-- Check that every threshold pair `(i, j)` in a `PascalRows.Plan` satisfies `i < p ∧ j < p`. -/
def plan2Bounded (p : ℕ) : PascalRows.Plan → Bool
  | .leaf _ _ => true
  | .ask i j y n =>
    decide (i < p) && (decide (j < p) && (plan2Bounded p y && plan2Bounded p n))

theorem tree5_bounded : plan2Bounded 5 PascalRows.tree5 = true := by
  decide +kernel

theorem tree11_bounded : plan2Bounded 11 PascalRows.tree11 = true := by
  decide +kernel

/-- Convert a bounded 2-digit `PascalRows.Plan` into a `QueryTree (p ^ 2)`
    querying columns `i + p * j < p ^ 2`. -/
def plan2ToQueryTree (p : ℕ) : (t : PascalRows.Plan) →
    plan2Bounded p t = true → QueryTree (p ^ 2)
  | .leaf x y, _ => .leaf (x + p * y)
  | .ask i j y n, h =>
    have h' : i < p ∧ j < p ∧ plan2Bounded p y = true ∧ plan2Bounded p n = true := by
      simpa [plan2Bounded, Bool.and_eq_true] using h
    have hk : i + p * j < p ^ 2 := by
      rw [sq]
      have h1 : j + 1 ≤ p := h'.2.1
      have h2 : p * (j + 1) ≤ p * p := Nat.mul_le_mul_left p h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    .ask ⟨i + p * j, hk⟩ (plan2ToQueryTree p y h'.2.2.1) (plan2ToQueryTree p n h'.2.2.2)

lemma plan2ToQueryTree_depth (p : ℕ) :
    ∀ (t : PascalRows.Plan) (ht : plan2Bounded p t = true),
      (plan2ToQueryTree p t ht).depth = PascalRows.depth t
  | .leaf _ _, _ => rfl
  | .ask i j y n, h => by
      have h' : i < p ∧ j < p ∧ plan2Bounded p y = true ∧ plan2Bounded p n = true := by
        simpa [plan2Bounded, Bool.and_eq_true] using h
      simp only [plan2ToQueryTree, QueryTree.depth, PascalRows.depth,
        plan2ToQueryTree_depth p y h'.2.2.1, plan2ToQueryTree_depth p n h'.2.2.2]

private lemma two_digits_choose_iff {p : ℕ} (hp : p.Prime) {n i j : ℕ}
    (hn : n < p ^ 2) (hi : i < p) (hj : j < p) :
    n.choose (i + p * j) % p ≠ 0 ↔ (i ≤ n % p ∧ j ≤ n / p) := by
  have hk : i + p * j < p ^ 2 := by
    rw [sq]
    have h1 : j + 1 ≤ p := hj
    have h2 : p * (j + 1) ≤ p * p := Nat.mul_le_mul_left p h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have ⟨hkdiv, hkmod⟩ := div_mod_unique hp.pos hi (by omega : p * j + i = i + p * j)
  have hndiv : n / p < p := div_lt_of_lt_mul_left (by rwa [sq] at hn)
  rw [choose_mod_prime_ne_zero_iff_digits_le hp 2 n (i + p * j) hn hk]
  constructor
  · intro hall
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    simp only [pow_zero, Nat.div_one, pow_one, hkmod, hkdiv] at h0 h1
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hndiv] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ l hl
    interval_cases l
    · simpa [hkmod] using h0
    · simp only [pow_one, hkdiv]
      rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hndiv]
      exact h1

lemma plan2ToQueryTree_eval {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n < p ^ 2) :
    ∀ (t : PascalRows.Plan) (ht : plan2Bounded p t = true),
      (plan2ToQueryTree p t ht).eval p n =
        (PascalRows.run (n % p) (n / p) t).1 + p * (PascalRows.run (n % p) (n / p) t).2
  | .leaf _ _, _ => rfl
  | .ask i j y n', h => by
      have h' : i < p ∧ j < p ∧ plan2Bounded p y = true ∧ plan2Bounded p n' = true := by
        simpa [plan2Bounded, Bool.and_eq_true] using h
      simp only [plan2ToQueryTree, QueryTree.eval, PascalRows.run]
      by_cases hc : n.choose (i + p * j) % p ≠ 0
      · have hc' := (two_digits_choose_iff hp hn h'.1 h'.2.1).mp hc
        rw [if_pos hc, if_pos hc']
        exact plan2ToQueryTree_eval hp n hn y h'.2.2.1
      · have hc' : ¬ (i ≤ n % p ∧ j ≤ n / p) :=
          fun hcond => hc ((two_digits_choose_iff hp hn h'.1 h'.2.1).mpr hcond)
        simp only [hc, hc', ↓reduceIte]
        exact plan2ToQueryTree_eval hp n hn n' h'.2.2.2

/-- The 2-digit depth-5 tree modulo 5 on the true binomial oracle. -/
def tree5x5 : QueryTree (5 ^ 2) :=
  plan2ToQueryTree 5 PascalRows.tree5 tree5_bounded

theorem tree5x5_depth : tree5x5.depth = 5 := by
  rw [tree5x5, plan2ToQueryTree_depth, PascalRows.verify5.1]

theorem tree5x5_solves : tree5x5.Solves 5 2 := by
  intro n hn
  rw [tree5x5, plan2ToQueryTree_eval prime_five n hn PascalRows.tree5 tree5_bounded]
  have hx : n % 5 < 5 := Nat.mod_lt n (by omega)
  have hy : n / 5 < 5 := div_lt_of_lt_mul_left (by norm_num at hn; omega)
  have hrun := PascalRows.verify5.2 ⟨n % 5, hx⟩ ⟨n / 5, hy⟩
  rw [hrun]
  have hdm : 5 * (n / 5) + n % 5 = n := Nat.div_add_mod n 5
  exact Nat.mod_add_div n 5

theorem five_two_lower_bound (t : QueryTree (5 ^ 2)) (ht : t.Solves 5 2) :
    5 ≤ t.depth := by
  have h := QueryTree.pow_le_two_pow_depth t ht
  by_contra hlt
  have hle : t.depth ≤ 4 := by omega
  have hpow : 2 ^ t.depth ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega : 0 < 2) hle
  norm_num at h hpow
  omega

/-- Exact two-digit complexity modulo 5: `T_5(2) = 5`. -/
theorem pascalCost_five_two : pascalCost 5 2 = 5 := by
  apply le_antisymm
  · exact pascalCost_le tree5x5 tree5x5_solves (le_of_eq tree5x5_depth)
  · exact le_pascalCost prime_five five_two_lower_bound

/-- The 2-digit depth-7 tree modulo 11 on the true binomial oracle. -/
def tree11x11 : QueryTree (11 ^ 2) :=
  plan2ToQueryTree 11 PascalRows.tree11 tree11_bounded

theorem tree11x11_depth : tree11x11.depth = 7 := by
  rw [tree11x11, plan2ToQueryTree_depth, PascalRows.verify11.1]

theorem tree11x11_solves : tree11x11.Solves 11 2 := by
  intro n hn
  rw [tree11x11, plan2ToQueryTree_eval prime_eleven n hn PascalRows.tree11 tree11_bounded]
  have hx : n % 11 < 11 := Nat.mod_lt n (by omega)
  have hy : n / 11 < 11 := div_lt_of_lt_mul_left (by norm_num at hn; omega)
  have hrun := PascalRows.verify11.2 ⟨n % 11, hx⟩ ⟨n / 11, hy⟩
  rw [hrun]
  have hdm : 11 * (n / 11) + n % 11 = n := Nat.div_add_mod n 11
  exact Nat.mod_add_div n 11

theorem eleven_two_lower_bound (t : QueryTree (11 ^ 2)) (ht : t.Solves 11 2) :
    7 ≤ t.depth := by
  have h := QueryTree.pow_le_two_pow_depth t ht
  by_contra hlt
  have hle : t.depth ≤ 6 := by omega
  have hpow : 2 ^ t.depth ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega : 0 < 2) hle
  norm_num at h hpow
  omega

/-- Exact two-digit complexity modulo 11: `T_11(2) = 7`. -/
theorem pascalCost_eleven_two : pascalCost 11 2 = 7 := by
  apply le_antisymm
  · exact pascalCost_le tree11x11 tree11x11_solves (le_of_eq tree11x11_depth)
  · exact le_pascalCost prime_eleven eleven_two_lower_bound

#print axioms tree5x5_depth
#print axioms tree5x5_solves
#print axioms pascalCost_five_two
#print axioms tree11x11_depth
#print axioms tree11x11_solves
#print axioms pascalCost_eleven_two

/-! ### Large Prime Scaling (Equation (4): `T_p(2) = 7 + 2j` for `8 * 2^j < p ≤ 11 * 2^j`) -/

/-- Binary search of depth `≤ s` for a coordinate in `[lo, lo + 2 ^ s)` at multiplier `step`
    (`1` for digit 0, `p` for digit 1), skipping thresholds `≥ p`, then continuing with `cont`. -/
def binSearchDigit (p step : ℕ) (hstep : ∀ t < p, t * step < p ^ 2)
    (cont : ℕ → QueryTree (p ^ 2)) : (s lo : ℕ) → QueryTree (p ^ 2)
  | 0, lo => cont lo
  | s + 1, lo =>
    let mid := lo + 2 ^ s
    if hmid : mid < p then
      .ask ⟨mid * step, hstep mid hmid⟩
        (binSearchDigit p step hstep cont s mid)
        (binSearchDigit p step hstep cont s lo)
    else
      binSearchDigit p step hstep cont s lo

lemma binSearchDigit_depth (p step : ℕ) (hstep : ∀ t < p, t * step < p ^ 2)
    (cont : ℕ → QueryTree (p ^ 2)) (D : ℕ) (hD : ∀ v, (cont v).depth ≤ D) :
    ∀ s lo : ℕ, (binSearchDigit p step hstep cont s lo).depth ≤ s + D
  | 0, lo => by simpa [binSearchDigit] using hD lo
  | s + 1, lo => by
      simp only [binSearchDigit]
      split_ifs
      · simp only [QueryTree.depth]
        have h1 := binSearchDigit_depth p step hstep cont D hD s (lo + 2 ^ s)
        have h2 := binSearchDigit_depth p step hstep cont D hD s lo
        omega
      · have h2 := binSearchDigit_depth p step hstep cont D hD s lo
        omega

lemma binSearchDigit0_eval {p : ℕ} (hp : p.Prime)
    (hstep : ∀ t < p, t * 1 < p ^ 2)
    (cont : ℕ → QueryTree (p ^ 2)) (n : ℕ) (hn : n < p ^ 2) :
    ∀ s lo : ℕ, lo ≤ n % p → n % p < lo + 2 ^ s →
      (binSearchDigit p 1 hstep cont s lo).eval p n = (cont (n % p)).eval p n
  | 0, lo, hlo, hhi => by
      have heq : lo = n % p := by omega
      simp [binSearchDigit, heq]
  | s + 1, lo, hlo, hhi => by
      have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
      have hmodlt : n % p < p := Nat.mod_lt n hp.pos
      simp only [binSearchDigit]
      split_ifs with hmid
      · simp only [QueryTree.eval]
        have hiff : n.choose ((lo + 2 ^ s) * 1) % p ≠ 0 ↔ lo + 2 ^ s ≤ n % p := by
          have h2 := two_digits_choose_iff hp hn hmid hp.pos
          simpa using h2
        by_cases hc : lo + 2 ^ s ≤ n % p
        · have hc' := hiff.mpr hc
          rw [if_pos hc']
          exact binSearchDigit0_eval hp hstep cont n hn s (lo + 2 ^ s) hc (by omega)
        · have hc' : ¬ (n.choose ((lo + 2 ^ s) * 1) % p ≠ 0) := fun h => hc (hiff.mp h)
          simp only [hc', ↓reduceIte]
          exact binSearchDigit0_eval hp hstep cont n hn s lo hlo (by omega)
      · exact binSearchDigit0_eval hp hstep cont n hn s lo hlo (by omega)

lemma binSearchDigit1_eval {p : ℕ} (hp : p.Prime)
    (hstep : ∀ t < p, t * p < p ^ 2)
    (cont : ℕ → QueryTree (p ^ 2)) (n : ℕ) (hn : n < p ^ 2) :
    ∀ s lo : ℕ, lo ≤ n / p → n / p < lo + 2 ^ s →
      (binSearchDigit p p hstep cont s lo).eval p n = (cont (n / p)).eval p n
  | 0, lo, hlo, hhi => by
      have heq : lo = n / p := by omega
      simp [binSearchDigit, heq]
  | s + 1, lo, hlo, hhi => by
      have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
      have hdivlt : n / p < p := div_lt_of_lt_mul_left (by rwa [sq] at hn)
      simp only [binSearchDigit]
      split_ifs with hmid
      · simp only [QueryTree.eval]
        have hiff : n.choose ((lo + 2 ^ s) * p) % p ≠ 0 ↔ lo + 2 ^ s ≤ n / p := by
          have h2 := two_digits_choose_iff hp hn hp.pos hmid
          simpa [Nat.mul_comm] using h2
        by_cases hc : lo + 2 ^ s ≤ n / p
        · have hc' := hiff.mpr hc
          rw [if_pos hc']
          exact binSearchDigit1_eval hp hstep cont n hn s (lo + 2 ^ s) hc (by omega)
        · have hc' : ¬ (n.choose ((lo + 2 ^ s) * p) % p ≠ 0) := fun h => hc (hiff.mp h)
          simp only [hc', ↓reduceIte]
          exact binSearchDigit1_eval hp hstep cont n hn s lo hlo (by omega)
      · exact binSearchDigit1_eval hp hstep cont n hn s lo hlo (by omega)

/-- Coarse-to-fine scaled tree from a `PascalRows.Plan` using scale `m = 2 ^ j`
    and skipping out-of-range thresholds. -/
def scaledPlanToQueryTree (p j : ℕ) (hp : p.Prime) :
    PascalRows.Plan → QueryTree (p ^ 2)
  | .leaf qx qy =>
    binSearchDigit p 1
      (fun t ht => by
        rw [Nat.mul_one, sq]
        exact lt_of_lt_of_le ht (Nat.le_mul_of_pos_right p hp.pos))
      (fun x =>
        binSearchDigit p p
          (fun t ht => by rw [sq]; exact Nat.mul_lt_mul_of_pos_right ht hp.pos)
          (fun y => .leaf (x + p * y))
          j (qy * 2 ^ j))
      j (qx * 2 ^ j)
  | .ask a b yes no =>
    let m := 2 ^ j
    if h : a * m < p ∧ b * m < p then
      have hk : a * m + p * (b * m) < p ^ 2 := by
        rw [sq]
        have h1 : b * m + 1 ≤ p := h.2
        have h2 : p * (b * m + 1) ≤ p * p := Nat.mul_le_mul_left p h1
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      .ask ⟨a * m + p * (b * m), hk⟩
        (scaledPlanToQueryTree p j hp yes)
        (scaledPlanToQueryTree p j hp no)
    else
      scaledPlanToQueryTree p j hp no

lemma scaledPlanToQueryTree_depth (p j : ℕ) (hp : p.Prime) :
    ∀ t : PascalRows.Plan,
      (scaledPlanToQueryTree p j hp t).depth ≤ PascalRows.depth t + 2 * j
  | .leaf qx qy => by
      have hinner : ∀ x : ℕ,
          (binSearchDigit p p
            (fun t ht => by rw [sq]; exact Nat.mul_lt_mul_of_pos_right ht hp.pos)
            (fun y => .leaf (x + p * y)) j (qy * 2 ^ j)).depth ≤ j + 0 := fun x =>
        binSearchDigit_depth p p _ _ 0 (fun _ => le_refl 0) j (qy * 2 ^ j)
      have houter := binSearchDigit_depth p 1 (fun t ht => by rw [Nat.mul_one, sq]; exact lt_of_lt_of_le ht (Nat.le_mul_of_pos_right p hp.pos)) (fun x => binSearchDigit p p (fun t ht => by rw [sq]; exact Nat.mul_lt_mul_of_pos_right ht hp.pos) (fun y => .leaf (x + p * y)) j (qy * 2 ^ j)) j (fun x => by simpa using hinner x) j (qx * 2 ^ j)
      simpa [scaledPlanToQueryTree, PascalRows.depth, two_mul] using houter
  | .ask a b yes no => by
      simp only [scaledPlanToQueryTree, PascalRows.depth]
      split_ifs
      · simp only [QueryTree.depth]
        have hy := scaledPlanToQueryTree_depth p j hp yes
        have hn := scaledPlanToQueryTree_depth p j hp no
        omega
      · have hn := scaledPlanToQueryTree_depth p j hp no
        omega

lemma scaledPlanToQueryTree_eval {p j : ℕ} (hp : p.Prime) (n : ℕ) (hn : n < p ^ 2) :
    ∀ t : PascalRows.Plan,
      PascalRows.run (n % p / 2 ^ j) (n / p / 2 ^ j) t = (n % p / 2 ^ j, n / p / 2 ^ j) →
      (scaledPlanToQueryTree p j hp t).eval p n = n
  | .leaf qx qy, hrun => by
      simp only [PascalRows.run, Prod.mk.injEq] at hrun
      rcases hrun with ⟨hqx, hqy⟩
      subst hqx; subst hqy
      have hmpos : 0 < 2 ^ j := Nat.pow_pos (by omega : 0 < 2)
      have hxlo : n % p / 2 ^ j * 2 ^ j ≤ n % p := by
        have hdm := Nat.div_add_mod (n % p) (2 ^ j)
        rw [Nat.mul_comm] at hdm
        omega
      have hxhi : n % p < n % p / 2 ^ j * 2 ^ j + 2 ^ j := by
        have hdm := Nat.div_add_mod (n % p) (2 ^ j)
        have hlt := Nat.mod_lt (n % p) hmpos
        rw [Nat.mul_comm] at hdm
        omega
      have hylo : n / p / 2 ^ j * 2 ^ j ≤ n / p := by
        have hdm := Nat.div_add_mod (n / p) (2 ^ j)
        rw [Nat.mul_comm] at hdm
        omega
      have hyhi : n / p < n / p / 2 ^ j * 2 ^ j + 2 ^ j := by
        have hdm := Nat.div_add_mod (n / p) (2 ^ j)
        have hlt := Nat.mod_lt (n / p) hmpos
        rw [Nat.mul_comm] at hdm
        omega
      simp only [scaledPlanToQueryTree]
      rw [binSearchDigit0_eval hp _ _ n hn j _ hxlo hxhi,
          binSearchDigit1_eval hp _ _ n hn j _ hylo hyhi]
      simp only [QueryTree.eval]
      have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
      omega
  | .ask a b yes no, hrun => by
      have hmpos : 0 < 2 ^ j := Nat.pow_pos (by omega : 0 < 2)
      have hscale := PascalRows.scale (n % p) (n / p) a b (2 ^ j) hmpos
      have hmodlt : n % p < p := Nat.mod_lt n hp.pos
      have hdivlt : n / p < p := div_lt_of_lt_mul_left (by rwa [sq] at hn)
      simp only [scaledPlanToQueryTree]
      split_ifs with hlt
      · simp only [QueryTree.eval]
        have hiff :
            n.choose (a * 2 ^ j + p * (b * 2 ^ j)) % p ≠ 0 ↔
              (a ≤ n % p / 2 ^ j ∧ b ≤ n / p / 2 ^ j) := by
          rw [two_digits_choose_iff hp hn hlt.1 hlt.2, ← hscale]
        by_cases hc : a ≤ n % p / 2 ^ j ∧ b ≤ n / p / 2 ^ j
        · have hc' := hiff.mpr hc
          rw [if_pos hc']
          simp only [PascalRows.run, hc, ↓reduceIte] at hrun
          exact scaledPlanToQueryTree_eval hp n hn yes hrun
        · have hc' : ¬ (n.choose (a * 2 ^ j + p * (b * 2 ^ j)) % p ≠ 0) :=
            fun h => hc (hiff.mp h)
          simp only [hc', ↓reduceIte]
          simp only [PascalRows.run, hc, ↓reduceIte] at hrun
          exact scaledPlanToQueryTree_eval hp n hn no hrun
      · have hnot : ¬ (a ≤ n % p / 2 ^ j ∧ b ≤ n / p / 2 ^ j) := by
          rw [hscale]
          omega
        simp only [PascalRows.run, hnot, ↓reduceIte] at hrun
        exact scaledPlanToQueryTree_eval hp n hn no hrun

/-- Equation (4) of the manuscript: for every `j ≥ 0` and every prime `p`
    with `8 * 2 ^ j < p ≤ 11 * 2 ^ j`, `T_p(2) = 7 + 2 * j`. -/
theorem pascalCost_prime_two_scale {p j : ℕ} (hp : p.Prime)
    (hlo : 8 * 2 ^ j < p) (hhi : p ≤ 11 * 2 ^ j) :
    pascalCost p 2 = 7 + 2 * j := by
  apply le_antisymm
  · let t := scaledPlanToQueryTree p j hp PascalRows.tree11
    have hdepth : t.depth ≤ 7 + 2 * j := by
      have h := scaledPlanToQueryTree_depth p j hp PascalRows.tree11
      rwa [PascalRows.verify11.1] at h
    have hsolves : t.Solves p 2 := by
      intro n hn
      have hmodlt : n % p < p := Nat.mod_lt n hp.pos
      have hdivlt : n / p < p := div_lt_of_lt_mul_left (by rwa [sq] at hn)
      have hx11 : n % p / 2 ^ j < 11 := by
        apply div_lt_of_lt_mul_left
        rw [Nat.mul_comm]
        exact lt_of_lt_of_le hmodlt hhi
      have hy11 : n / p / 2 ^ j < 11 := by
        apply div_lt_of_lt_mul_left
        rw [Nat.mul_comm]
        exact lt_of_lt_of_le hdivlt hhi
      exact scaledPlanToQueryTree_eval hp n hn PascalRows.tree11
        (PascalRows.verify11.2 ⟨n % p / 2 ^ j, hx11⟩ ⟨n / p / 2 ^ j, hy11⟩)
    exact pascalCost_le t hsolves hdepth
  · apply le_pascalCost hp
    intro t ht
    have hleaf := QueryTree.pow_le_two_pow_depth t ht
    have hpow : 2 ^ (6 + 2 * j) < p ^ 2 := by
      have hEq : (8 * 2 ^ j) ^ 2 = 2 ^ (6 + 2 * j) := by
        calc
          (8 * 2 ^ j) ^ 2 = (2 ^ 3 * 2 ^ j) ^ 2 := by norm_num
          _ = (2 ^ (3 + j)) ^ 2 := by rw [← Nat.pow_add]
          _ = 2 ^ ((3 + j) * 2) := by rw [← Nat.pow_mul]
          _ = 2 ^ (6 + 2 * j) := by congr 1; ring
      rw [← hEq]
      nlinarith
    have hlt : 2 ^ (6 + 2 * j) < 2 ^ t.depth := lt_of_lt_of_le hpow hleaf
    by_contra hge
    have hle : t.depth ≤ 6 + 2 * j := by omega
    have hmono : 2 ^ t.depth ≤ 2 ^ (6 + 2 * j) := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    omega

#print axioms pascalCost_prime_two_scale

/-! ## Section 6: Immediate Exact Values for `p = 5` (`d = 1, 4, 7`) and Block Upper Bounds -/

/-- `T_5(1) = 3`. -/
theorem pascalCost_five_one : pascalCost 5 1 = 3 := by
  apply le_antisymm
  · have h := (eq2_bounds prime_five 1).2
    have hclog : Nat.clog 2 5 ≤ 3 :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (by norm_num)
    omega
  · apply le_pascalCost prime_five
    intro t ht
    have h := QueryTree.pow_le_two_pow_depth t ht
    by_contra hlt
    have hle : t.depth ≤ 2 := by omega
    have hpow : 2 ^ t.depth ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    norm_num at h hpow
    omega

/-- Two-digit block upper bound: `T_5(d) ≤ 5 * (d / 2) + 3 * (d % 2)`. -/
theorem pascalCost_five_le_two_blocks : ∀ d : ℕ,
    pascalCost 5 d ≤ 5 * (d / 2) + 3 * (d % 2)
  | 0 => by
      have h := (eq2_bounds prime_five 0).2
      simpa using h
  | 1 => by
      rw [pascalCost_five_one]
  | d + 2 => by
      have ih := pascalCost_five_le_two_blocks d
      have hsub := pascalCost_subadditive prime_five d 2
      rw [pascalCost_five_two] at hsub
      have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
      have hmod : (d + 2) % 2 = d % 2 := by omega
      omega

/-- `T_5(4) = 10`. -/
theorem pascalCost_five_four : pascalCost 5 4 = 10 := by
  apply le_antisymm
  · have h := pascalCost_five_le_two_blocks 4
    simpa using h
  · apply le_pascalCost prime_five
    intro t ht
    have h := QueryTree.pow_le_two_pow_depth t ht
    by_contra hlt
    have hle : t.depth ≤ 9 := by omega
    have hpow : 2 ^ t.depth ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    norm_num at h hpow
    omega

/-- `T_5(7) = 17`. -/
theorem pascalCost_five_seven : pascalCost 5 7 = 17 := by
  apply le_antisymm
  · have hsub := pascalCost_subadditive prime_five 5 2
    rw [pascalCost_five_five, pascalCost_five_two] at hsub
    exact hsub
  · apply le_pascalCost prime_five
    intro t ht
    have h := QueryTree.pow_le_two_pow_depth t ht
    by_contra hlt
    have hle : t.depth ≤ 16 := by omega
    have hpow : 2 ^ t.depth ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    norm_num at h hpow
    omega

#print axioms pascalCost_five_one
#print axioms pascalCost_five_le_two_blocks
#print axioms pascalCost_five_four
#print axioms pascalCost_five_seven

end PascalOracle
