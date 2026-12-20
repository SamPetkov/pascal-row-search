import Mathlib
import PascalRows
import FiveDigits

/-!
# True Pascal Binomial Oracle and Decision Trees

This file defines adaptive trees for the Pascal binomial oracle querying whether
`Nat.choose n k % p ≠ 0` using allowed columns `k < p ^ d`.

Main results:
1. Self-contained Lucas's theorem (`choose_mod_prime_step`,
   `choose_mod_prime_eq_prod_range`) and the nonzero-iff-digitwise-order lemma
   (`choose_mod_prime_ne_zero_iff_digits_le`, `choose_mod_prime_ne_zero_iff`),
   plus Fine's formula (`fine_formula`).
2. General deterministic adaptive decision trees (`QueryTree`) against the actual
   `Nat.choose n k % p ≠ 0` oracle with allowed columns `k : Fin (p ^ d)`.
3. Injective binary transcript lower bound (`pow_le_two_pow_depth`,
   `card_le_two_pow_depth_of_injective_on`, `clog_le_depth`), block composition /
   subadditivity (`composeTree`, `pascalCost_subadditive`), and coordinatewise binary
   search upper bound (`eq2_bounds`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PascalOracle

/-! ## Section 1: Elementary Lucas's Theorem and Digitwise Order Lemma -/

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

private lemma add_mul_mod_eq (p a b : ℕ) : (a + p * b) % p = a % p := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right p b), Nat.add_zero, Nat.mod_mod]

private lemma div_lt_of_lt_mul_left {m p q : ℕ} (h : m < p * q) : m / p < q := by
  by_contra hge
  have hle : q ≤ m / p := Nat.le_of_not_lt hge
  have hmul : p * q ≤ p * (m / p) := Nat.mul_le_mul_left p hle
  have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
  omega

private lemma succ_mul_choose_eq : ∀ n k : ℕ,
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
      simp
  | n + 1, 0 => by simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
      have ih1 := succ_mul_choose_eq n k
      have ih2 := succ_mul_choose_eq n (k + 1)
      rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.choose_succ_succ n k]
      calc
        (n + 2) * (n.choose k + n.choose (k + 1))
            = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) +
              (n.choose k + n.choose (k + 1)) := by ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
              (n + 1).choose (k + 1) := by
              rw [ih1, ih2, ← Nat.choose_succ_succ n k]
        _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by ring

private lemma prime_dvd_choose_self {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ p.choose k := by
  cases p with
  | zero => exact absurd hp.pos (by omega)
  | succ p' =>
    cases k with
    | zero => exact absurd hk0 (by omega)
    | succ k' =>
      have hEq : (p' + 1) * p'.choose k' = (p' + 1).choose (k' + 1) * (k' + 1) :=
        succ_mul_choose_eq p' k'
      have hdvd : (p' + 1) ∣ (p' + 1).choose (k' + 1) * (k' + 1) := by
        rw [← hEq]
        exact dvd_mul_right _ _
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact h1
      · have hle : p' + 1 ≤ k' + 1 := Nat.le_of_dvd hk0 h2
        omega

private lemma prime_not_dvd_choose_of_le_lt {p : ℕ} (hp : p.Prime) :
    ∀ a b : ℕ, a ≤ b → b < p → ¬ p ∣ b.choose a
  | 0, b, _, _ => by
      simp only [Nat.choose_zero_right]
      intro hdvd
      have hle : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
      have htwo : 2 ≤ p := hp.two_le
      omega
  | a + 1, 0, hab, _ => by omega
  | a + 1, b + 1, hab, hbp => by
      intro hdvd
      have hEq : (b + 1) * b.choose a = (b + 1).choose (a + 1) * (a + 1) :=
        succ_mul_choose_eq b a
      have hdvd' : p ∣ (b + 1) * b.choose a := by
        rw [hEq]
        exact dvd_mul_of_dvd_left hdvd (a + 1)
      rcases hp.dvd_mul.mp hdvd' with h1 | h2
      · have hle : p ≤ b + 1 := Nat.le_of_dvd (Nat.succ_pos b) h1
        omega
      · exact prime_not_dvd_choose_of_le_lt hp a b (by omega) (by omega) h2

private lemma div_mod_succ_of_mod_add_one_lt {p m : ℕ} (hp : 0 < p) (h : m % p + 1 < p) :
    (m + 1) / p = m / p ∧ (m + 1) % p = m % p + 1 := by
  apply div_mod_unique hp h
  have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
  omega

private lemma div_mod_succ_of_mod_add_one_eq {p m : ℕ} (hp : 0 < p) (h : m % p + 1 = p) :
    (m + 1) / p = m / p + 1 ∧ (m + 1) % p = 0 := by
  apply div_mod_unique hp hp
  have hdm : p * (m / p) + m % p = m := Nat.div_add_mod m p
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Single-digit reduction step of Lucas's theorem modulo a prime `p`. -/
theorem choose_mod_prime_step {p : ℕ} (hp : p.Prime) :
    ∀ n k : ℕ, n.choose k % p = ((n / p).choose (k / p) * (n % p).choose (k % p)) % p
  | 0, 0 => by simp
  | 0, k + 1 => by
      rw [Nat.choose_zero_succ, Nat.zero_mod]
      have hdm : p * ((k + 1) / p) + (k + 1) % p = k + 1 := Nat.div_add_mod (k + 1) p
      by_cases hq : (k + 1) / p = 0
      · have hr : 0 < (k + 1) % p := by rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; omega
        rw [Nat.choose_eq_zero_of_lt hr, Nat.mul_zero, Nat.zero_mod]
      · have hqpos : 0 < (k + 1) / p := Nat.pos_of_ne_zero hq
        rw [Nat.zero_div, Nat.choose_eq_zero_of_lt hqpos, Nat.zero_mul, Nat.zero_mod]
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
      have ih1 := choose_mod_prime_step hp n k
      have ih2 := choose_mod_prime_step hp n (k + 1)
      have hstep :
          (n + 1).choose (k + 1) % p =
            ((n / p).choose (k / p) * (n % p).choose (k % p) +
              (n / p).choose ((k + 1) / p) * (n % p).choose ((k + 1) % p)) % p := by
        rw [Nat.choose_succ_succ n k, Nat.add_mod, ih1, ih2, ← Nat.add_mod]
      rw [hstep]
      have hnlt : n % p < p := Nat.mod_lt n hp.pos
      have hklt : k % p < p := Nat.mod_lt k hp.pos
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hnlt) with hn_lt | hn_eq
      · have ⟨hndiv, hnmod⟩ := div_mod_succ_of_mod_add_one_lt hp.pos hn_lt
        rw [hndiv, hnmod]
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hklt) with hk_lt | hk_eq
        · have ⟨hkdiv, hkmod⟩ := div_mod_succ_of_mod_add_one_lt hp.pos hk_lt
          rw [hkdiv, hkmod, ← Nat.mul_add, ← Nat.choose_succ_succ (n % p) (k % p)]
        · have ⟨hkdiv, hkmod⟩ := div_mod_succ_of_mod_add_one_eq hp.pos hk_eq
          rw [hkdiv, hkmod]
          have hzero : (n % p).choose (k % p) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          rw [hzero, Nat.mul_zero, Nat.zero_add, Nat.choose_zero_right, Nat.choose_zero_right]
      · have ⟨hndiv, hnmod⟩ := div_mod_succ_of_mod_add_one_eq hp.pos hn_eq
        rw [hndiv, hnmod]
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hklt) with hk_lt | hk_eq
        · have ⟨hkdiv, hkmod⟩ := div_mod_succ_of_mod_add_one_lt hp.pos hk_lt
          rw [hkdiv, hkmod, ← Nat.mul_add, ← Nat.choose_succ_succ (n % p) (k % p), hn_eq]
          have hdvd : p ∣ (n / p).choose (k / p) * p.choose (k % p + 1) :=
            dvd_mul_of_dvd_right (prime_dvd_choose_self hp (Nat.succ_pos _) hk_lt) _
          rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.choose_zero_succ, Nat.mul_zero, Nat.zero_mod]
        · have ⟨hkdiv, hkmod⟩ := div_mod_succ_of_mod_add_one_eq hp.pos hk_eq
          rw [hkdiv, hkmod]
          have hsame : n % p = k % p := by omega
          rw [← hsame, Nat.choose_self, Nat.choose_zero_right, Nat.choose_zero_right,
              Nat.mul_one, Nat.mul_one, Nat.mul_one, ← Nat.choose_succ_succ (n / p) (k / p)]

/-- Lucas's theorem in product form over the `d` base-`p` digits. -/
theorem choose_mod_prime_eq_prod_range {p : ℕ} (hp : p.Prime) :
    ∀ (d n k : ℕ), n < p ^ d → k < p ^ d →
      n.choose k % p =
        (∏ i ∈ Finset.range d, (n / p ^ i % p).choose (k / p ^ i % p)) % p
  | 0, n, k, hn, hk => by
      have hn0 : n = 0 := by simpa using hn
      have hk0 : k = 0 := by simpa using hk
      subst hn0; subst hk0
      simp
  | d + 1, n, k, hn, hk => by
      have hnp : n / p < p ^ d := div_lt_of_lt_mul_left (by rwa [pow_succ'] at hn)
      have hkp : k / p < p ^ d := div_lt_of_lt_mul_left (by rwa [pow_succ'] at hk)
      have ih := choose_mod_prime_eq_prod_range hp d (n / p) (k / p) hnp hkp
      rw [choose_mod_prime_step hp n k, Nat.mul_mod, ih, ← Nat.mul_mod]
      rw [Finset.prod_range_succ']
      have hprod :
          (∏ i ∈ Finset.range d, (n / p / p ^ i % p).choose (k / p / p ^ i % p)) =
            (∏ i ∈ Finset.range d, (n / p ^ (i + 1) % p).choose (k / p ^ (i + 1) % p)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hprod]
      simp

private lemma choose_mod_prime_ne_zero_step {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    n.choose k % p ≠ 0 ↔ (n / p).choose (k / p) % p ≠ 0 ∧ k % p ≤ n % p := by
  rw [choose_mod_prime_step hp n k]
  have hmul :
      ((n / p).choose (k / p) * (n % p).choose (k % p)) % p ≠ 0 ↔
        (n / p).choose (k / p) % p ≠ 0 ∧ (n % p).choose (k % p) % p ≠ 0 := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro h1
        apply h
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h1) _)
      · intro h2
        apply h
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h2) _)
    · rintro ⟨h1, h2⟩ h0
      rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with hd1 | hd2
      · exact h1 (Nat.mod_eq_zero_of_dvd hd1)
      · exact h2 (Nat.mod_eq_zero_of_dvd hd2)
  rw [hmul]
  have hdigit : (n % p).choose (k % p) % p ≠ 0 ↔ k % p ≤ n % p := by
    constructor
    · intro hne
      by_contra hgt
      have hlt : n % p < k % p := Nat.lt_of_not_le hgt
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.zero_mod] at hne
      exact hne rfl
    · intro hle h0
      exact prime_not_dvd_choose_of_le_lt hp (k % p) (n % p) hle (Nat.mod_lt n hp.pos)
        (Nat.dvd_of_mod_eq_zero h0)
  rw [hdigit]

/-- Equation (1) of the manuscript: for `0 ≤ n, k < p ^ d`,
    `Nat.choose n k % p ≠ 0` iff every base-`p` digit of `k` is `≤` the corresponding
    base-`p` digit of `n`. -/
theorem choose_mod_prime_ne_zero_iff_digits_le {p : ℕ} (hp : p.Prime) :
    ∀ (d n k : ℕ), n < p ^ d → k < p ^ d →
      (n.choose k % p ≠ 0 ↔ ∀ i < d, k / p ^ i % p ≤ n / p ^ i % p)
  | 0, n, k, hn, hk => by
      have hn0 : n = 0 := by simpa using hn
      have hk0 : k = 0 := by simpa using hk
      subst hn0; subst hk0
      have h1 : (1 : ℕ) % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt hp.one_lt]
        exact Nat.one_ne_zero
      simp [h1]
  | d + 1, n, k, hn, hk => by
      have hnp : n / p < p ^ d := div_lt_of_lt_mul_left (by rwa [pow_succ'] at hn)
      have hkp : k / p < p ^ d := div_lt_of_lt_mul_left (by rwa [pow_succ'] at hk)
      rw [choose_mod_prime_ne_zero_step hp n k,
          choose_mod_prime_ne_zero_iff_digits_le hp d (n / p) (k / p) hnp hkp]
      constructor
      · rintro ⟨hhi, hlo⟩ i hi
        cases i with
        | zero => simpa using hlo
        | succ j =>
          have hj := hhi j (by omega)
          rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ'] at hj
      · intro hall
        refine ⟨?_, ?_⟩
        · intro j hj
          have h := hall (j + 1) (by omega)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
        · simpa using hall 0 (Nat.succ_pos d)

private lemma lt_two_pow : ∀ m : ℕ, m < 2 ^ m
  | 0 => by omega
  | m + 1 => by
      have ih := lt_two_pow m
      rw [Nat.pow_succ]
      omega

private lemma lt_pow_of_prime {p : ℕ} (hp : p.Prime) (m : ℕ) : m < p ^ m := by
  calc
    m < 2 ^ m := lt_two_pow m
    _ ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m

/-- Unbounded form of Lucas's nonzero criterion for all `n, k : ℕ`. -/
theorem choose_mod_prime_ne_zero_iff {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    n.choose k % p ≠ 0 ↔ ∀ i : ℕ, k / p ^ i % p ≤ n / p ^ i % p := by
  let d := max n k + 1
  have hn : n < p ^ d := lt_of_lt_of_le (by omega : n < d) (Nat.le_of_lt (lt_pow_of_prime hp d))
  have hk : k < p ^ d := lt_of_lt_of_le (by omega : k < d) (Nat.le_of_lt (lt_pow_of_prime hp d))
  rw [choose_mod_prime_ne_zero_iff_digits_le hp d n k hn hk]
  constructor
  · intro hall i
    by_cases hi : i < d
    · exact hall i hi
    · have hle : p ^ d ≤ p ^ i := Nat.pow_le_pow_right hp.pos (Nat.le_of_not_lt hi)
      have hk0 : k / p ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hk hle)
      rw [hk0, Nat.zero_mod]
      exact Nat.zero_le _
  · intro hall i _
    exact hall i

/-- Fine's formula: the number of nonzero entries modulo `p` in row `n < p ^ d`
    is `∏ i < d, (1 + x_i)`. -/
theorem fine_formula {p : ℕ} (hp : p.Prime) :
    ∀ (d n : ℕ), n < p ^ d →
      ((Finset.range (p ^ d)).filter (fun k => n.choose k % p ≠ 0)).card =
        ∏ i ∈ Finset.range d, (1 + n / p ^ i % p)
  | 0, n, hn => by
      have hn0 : n = 0 := by simpa using hn
      subst hn0
      have h1 : (1 : ℕ) % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt hp.one_lt]
        exact Nat.one_ne_zero
      simp [Finset.range_one, Finset.filter_singleton, h1]
  | d + 1, n, hn => by
      have hnp : n / p < p ^ d := div_lt_of_lt_mul_left (by rwa [pow_succ'] at hn)
      let S := (Finset.range (p ^ (d + 1))).filter (fun k => n.choose k % p ≠ 0)
      let Shi := (Finset.range (p ^ d)).filter (fun q => (n / p).choose q % p ≠ 0)
      let Slo := Finset.range (1 + n % p)
      have hbij : (Shi ×ˢ Slo).card = S.card := by
        apply Finset.card_bij (fun (qr : ℕ × ℕ) _ => p * qr.1 + qr.2)
        · intro qr hqr
          simp only [Finset.mem_product, Shi, Slo, Finset.mem_filter, Finset.mem_range] at hqr
          rcases hqr with ⟨⟨hqlt, hqnz⟩, hrlt⟩
          have hrp : qr.2 < p := by
            have hmod : n % p < p := Nat.mod_lt n hp.pos
            omega
          have hlt : p * qr.1 + qr.2 < p ^ (d + 1) := by
            rw [pow_succ']
            have h1 : qr.1 + 1 ≤ p ^ d := hqlt
            have h2 : p * (qr.1 + 1) ≤ p * p ^ d := Nat.mul_le_mul_left p h1
            rw [Nat.mul_add, Nat.mul_one] at h2
            omega
          have ⟨hdiv, hmod⟩ := div_mod_unique (a := qr.1) hp.pos hrp rfl
          simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨hlt, ?_⟩
          rw [choose_mod_prime_ne_zero_step hp n (p * qr.1 + qr.2), hdiv, hmod]
          exact ⟨hqnz, by omega⟩
        · intro qr1 hqr1 qr2 hqr2 heq
          simp only [Finset.mem_product, Slo, Finset.mem_range] at hqr1 hqr2
          have hmod : n % p < p := Nat.mod_lt n hp.pos
          have hr1 : qr1.2 < p := by omega
          have hr2 : qr2.2 < p := by omega
          have ⟨hd1, hm1⟩ := div_mod_unique (a := qr1.1) hp.pos hr1 rfl
          have ⟨hd2, hm2⟩ := div_mod_unique hp.pos hr2 heq.symm
          exact Prod.ext (hd1.symm.trans hd2) (hm1.symm.trans hm2)
        · intro k hk
          simp only [S, Finset.mem_filter, Finset.mem_range] at hk
          rcases hk with ⟨hklt, hknz⟩
          rw [choose_mod_prime_ne_zero_step hp n k] at hknz
          refine ⟨(k / p, k % p), ?_, Nat.div_add_mod k p⟩
          simp only [Finset.mem_product, Shi, Slo, Finset.mem_filter, Finset.mem_range]
          refine ⟨⟨div_lt_of_lt_mul_left (by rwa [pow_succ'] at hklt), hknz.1⟩, ?_⟩
          omega
      have ih := fine_formula hp d (n / p) hnp
      calc
        S.card = (Shi ×ˢ Slo).card := hbij.symm
        _ = Shi.card * Slo.card := Finset.card_product Shi Slo
        _ = (∏ i ∈ Finset.range d, (1 + n / p / p ^ i % p)) * (1 + n % p) := by
              rw [ih, Finset.card_range]
        _ = (∏ i ∈ Finset.range d, (1 + n / p ^ (i + 1) % p)) * (1 + n / p ^ 0 % p) := by
              have hcongr :
                  (∏ i ∈ Finset.range d, (1 + n / p / p ^ i % p)) =
                    (∏ i ∈ Finset.range d, (1 + n / p ^ (i + 1) % p)) := by
                apply Finset.prod_congr rfl
                intro i _
                rw [Nat.div_div_eq_div_mul, ← pow_succ']
              rw [hcongr]
              simp
        _ = ∏ i ∈ Finset.range (d + 1), (1 + n / p ^ i % p) := by
              rw [Finset.prod_range_succ']

#print axioms choose_mod_prime_eq_prod_range
#print axioms choose_mod_prime_ne_zero_iff_digits_le
#print axioms choose_mod_prime_ne_zero_iff
#print axioms fine_formula

/-! ## Section 2: Adaptive Query Trees on the True Binomial Oracle -/

/-- A deterministic adaptive binary decision tree querying allowed columns `k : Fin N`
    and outputting a row index `ans : ℕ`. -/
inductive QueryTree (N : ℕ) where
  | leaf (ans : ℕ)
  | ask (k : Fin N) (yes no : QueryTree N)

namespace QueryTree

/-- Evaluate a query tree against the true Pascal binomial oracle modulo `p`:
    each internal node `ask k yes no` tests `Nat.choose n k.val % p ≠ 0`. -/
def eval {N : ℕ} (p n : ℕ) : QueryTree N → ℕ
  | .leaf ans => ans
  | .ask k yes no =>
    if n.choose k.val % p ≠ 0 then yes.eval p n else no.eval p n

/-- Worst-case query depth of a decision tree. -/
def depth {N : ℕ} : QueryTree N → ℕ
  | .leaf _ => 0
  | .ask _ yes no => 1 + max yes.depth no.depth

/-- `t` solves the `(p, d)` Pascal row identification problem if it correctly
    identifies every row `n < p ^ d` using allowed column queries `k < p ^ d`. -/
def Solves (p d : ℕ) (t : QueryTree (p ^ d)) : Prop :=
  ∀ n : ℕ, n < p ^ d → t.eval p n = n

/-- Padded binary transcript of length `m` produced by running `t` on row `n` mod `p`. -/
def transcript {N : ℕ} (p n : ℕ) : (t : QueryTree N) → (m : ℕ) → Fin m → Bool
  | .leaf _, _ => fun _ => false
  | .ask _ _ _, 0 => fun i => Fin.elim0 i
  | .ask k yes no, m + 1 =>
    let b : Bool := decide (n.choose k.val % p ≠ 0)
    let rest : Fin m → Bool :=
      if n.choose k.val % p ≠ 0 then yes.transcript p n m else no.transcript p n m
    fun i => if _ : i.val = 0 then b else rest ⟨i.val - 1, by omega⟩

/-- Two inputs producing the same padded transcript of length `m ≥ t.depth`
    reach the same leaf answer. -/
theorem eval_eq_of_transcript_eq {N : ℕ} {p n₁ n₂ : ℕ} :
    ∀ (t : QueryTree N) (m : ℕ), t.depth ≤ m →
      t.transcript p n₁ m = t.transcript p n₂ m → t.eval p n₁ = t.eval p n₂
  | .leaf ans, _, _, _ => rfl
  | .ask k yes no, 0, hm, _ => by
      simp [depth] at hm
  | .ask k yes no, m + 1, hm, htr => by
      have hy : yes.depth ≤ m := by simp [depth] at hm; omega
      have hn : no.depth ≤ m := by simp [depth] at hm; omega
      have hb : decide (n₁.choose k.val % p ≠ 0) = decide (n₂.choose k.val % p ≠ 0) := by
        have h0 := congrFun htr ⟨0, Nat.succ_pos m⟩
        simpa [transcript] using h0
      have hrest :
          (if n₁.choose k.val % p ≠ 0 then yes.transcript p n₁ m else no.transcript p n₁ m) =
          (if n₂.choose k.val % p ≠ 0 then yes.transcript p n₂ m else no.transcript p n₂ m) := by
        funext i
        have hi := congrFun htr ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        simpa [transcript, Fin.eta] using hi
      by_cases h1 : n₁.choose k.val % p ≠ 0
      · have h2 : n₂.choose k.val % p ≠ 0 := by
          have hb' : decide (n₂.choose k.val % p ≠ 0) = true := by
            rw [← hb, decide_eq_true_eq]
            exact h1
          exact of_decide_eq_true hb'
        have htr_yes : yes.transcript p n₁ m = yes.transcript p n₂ m := by
          simpa [h1, h2] using hrest
        rw [eval, eval, if_pos h1, if_pos h2]
        exact eval_eq_of_transcript_eq yes m hy htr_yes
      · have h2 : ¬ (n₂.choose k.val % p ≠ 0) := by
          have hb' : decide (n₂.choose k.val % p ≠ 0) = false := by
            rw [← hb, decide_eq_false_iff_not]
            exact h1
          exact of_decide_eq_false hb'
        have htr_no : no.transcript p n₁ m = no.transcript p n₂ m := by
          simpa [h1, h2] using hrest
        simp only [eval, h1, h2, ↓reduceIte]
        exact eval_eq_of_transcript_eq no m hn htr_no

/-- General subset leaf lower bound via an injective transcript:
    if `t` distinguishes all rows in a finite set `S : Finset ℕ`, then `S.card ≤ 2 ^ t.depth`. -/
theorem card_le_two_pow_depth_of_injective_on {N : ℕ} {p : ℕ}
    (S : Finset ℕ) (t : QueryTree N)
    (hinj : ∀ n₁ ∈ S, ∀ n₂ ∈ S, t.eval p n₁ = t.eval p n₂ → n₁ = n₂) :
    S.card ≤ 2 ^ t.depth := by
  let f : {n : ℕ // n ∈ S} → (Fin t.depth → Bool) := fun x => t.transcript p x.val t.depth
  have hf : Function.Injective f := by
    intro x y hxy
    have hev : t.eval p x.val = t.eval p y.val :=
      eval_eq_of_transcript_eq t t.depth (le_refl _) hxy
    exact Subtype.ext (hinj x.val x.property y.val y.property hev)
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard

/-- General information-theoretic leaf lower bound via an injective transcript:
    any decision tree solving `(p, d)` satisfies `p ^ d ≤ 2 ^ t.depth`. -/
theorem pow_le_two_pow_depth {p d : ℕ} (t : QueryTree (p ^ d)) (ht : t.Solves p d) :
    p ^ d ≤ 2 ^ t.depth := by
  have h := card_le_two_pow_depth_of_injective_on (p := p) (Finset.range (p ^ d)) t (by
    intro n₁ hn₁ n₂ hn₂ hev
    rw [Finset.mem_range] at hn₁ hn₂
    rw [← ht n₁ hn₁, ← ht n₂ hn₂, hev])
  rwa [Finset.card_range] at h

/-- Lower bound of Equation (2): `⌈d log₂ p⌉ = Nat.clog 2 (p ^ d) ≤ t.depth`. -/
theorem clog_le_depth {p d : ℕ} (t : QueryTree (p ^ d)) (ht : t.Solves p d) :
    Nat.clog 2 (p ^ d) ≤ t.depth := by
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  exact pow_le_two_pow_depth t ht

end QueryTree

#print axioms QueryTree.card_le_two_pow_depth_of_injective_on
#print axioms QueryTree.pow_le_two_pow_depth
#print axioms QueryTree.clog_le_depth

/-! ## Section 3: Block Composition (Subadditivity), 1D Binary Search, and `pascalCost` -/

private lemma div_pow_mul_pow_eq (a p d j : ℕ) (hp : 0 < p) :
    a * p ^ d / p ^ (d + j) = a / p ^ j := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  have hdm : p ^ d * a + 0 = a * p ^ d := by ring
  have hdiv := (div_mod_unique (Nat.pow_pos hp) (Nat.pow_pos hp) hdm).1
  rw [hdiv]

private lemma choose_mul_pow_iff {p : ℕ} (hp : p.Prime) (d₁ n k₂ : ℕ) :
    n.choose (k₂ * p ^ d₁) % p ≠ 0 ↔ (n / p ^ d₁).choose k₂ % p ≠ 0 := by
  rw [choose_mod_prime_ne_zero_iff hp, choose_mod_prime_ne_zero_iff hp]
  constructor
  · intro h j
    have hj := h (d₁ + j)
    rw [div_pow_mul_pow_eq k₂ p d₁ j hp.pos] at hj
    rwa [Nat.pow_add, ← Nat.div_div_eq_div_mul] at hj
  · intro h i
    by_cases hi : i < d₁
    · have hsplit : d₁ = i + (d₁ - i - 1 + 1) := by omega
      have hdiv_eq : k₂ * p ^ d₁ / p ^ i = p * (k₂ * p ^ (d₁ - i - 1)) := by
        have hEq : p ^ i * (p * (k₂ * p ^ (d₁ - i - 1))) + 0 = k₂ * p ^ d₁ := by
          calc
            p ^ i * (p * (k₂ * p ^ (d₁ - i - 1))) + 0
                = k₂ * (p ^ i * (p ^ (d₁ - i - 1) * p)) := by ring
            _ = k₂ * (p ^ i * p ^ (d₁ - i - 1 + 1)) := by rw [← Nat.pow_succ]
            _ = k₂ * p ^ (i + (d₁ - i - 1 + 1)) := by rw [← Nat.pow_add]
            _ = k₂ * p ^ d₁ := by rw [← hsplit]
        exact (div_mod_unique (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) hEq).1
      rw [hdiv_eq, Nat.mod_eq_zero_of_dvd (dvd_mul_right p _)]
      exact Nat.zero_le _
    · have hge : d₁ ≤ i := Nat.le_of_not_lt hi
      have heq : d₁ + (i - d₁) = i := by omega
      have hj := h (i - d₁)
      rw [← div_pow_mul_pow_eq k₂ p d₁ (i - d₁) hp.pos, heq] at hj
      rwa [Nat.div_div_eq_div_mul, ← Nat.pow_add, heq] at hj

private lemma choose_mod_pow_iff {p : ℕ} (hp : p.Prime) (d₁ n k₁ : ℕ) (hk₁ : k₁ < p ^ d₁) :
    n.choose k₁ % p ≠ 0 ↔ (n % p ^ d₁).choose k₁ % p ≠ 0 := by
  rw [choose_mod_prime_ne_zero_iff hp, choose_mod_prime_ne_zero_iff hp]
  have hdigit_eq : ∀ i < d₁, n / p ^ i % p = (n % p ^ d₁) / p ^ i % p := by
    intro i hi
    have hsplit : d₁ = i + (d₁ - i - 1 + 1) := by omega
    let q := p * p ^ (d₁ - i - 1)
    have hpow : p ^ d₁ = p ^ i * q := by
      calc
        p ^ d₁ = p ^ (i + (d₁ - i - 1 + 1)) := by rw [← hsplit]
        _ = p ^ i * p ^ (d₁ - i - 1 + 1) := Nat.pow_add p i _
        _ = p ^ i * (p * p ^ (d₁ - i - 1)) := by rw [pow_succ']
    let m := n % p ^ d₁
    have hdm_n : p ^ d₁ * (n / p ^ d₁) + m = n := Nat.div_add_mod n (p ^ d₁)
    have hdm_m : p ^ i * (m / p ^ i) + m % p ^ i = m := Nat.div_add_mod m (p ^ i)
    have hlt_m : m % p ^ i < p ^ i := Nat.mod_lt m (Nat.pow_pos hp.pos)
    have hEq : p ^ i * (m / p ^ i + q * (n / p ^ d₁)) + m % p ^ i = n := by
      calc
        p ^ i * (m / p ^ i + q * (n / p ^ d₁)) + m % p ^ i
            = (p ^ i * q) * (n / p ^ d₁) + (p ^ i * (m / p ^ i) + m % p ^ i) := by ring
        _ = p ^ d₁ * (n / p ^ d₁) + m := by rw [← hpow, hdm_m]
        _ = n := hdm_n
    have hdiv := (div_mod_unique (Nat.pow_pos hp.pos) hlt_m hEq).1
    rw [hdiv]
    have hq_assoc : m / p ^ i + q * (n / p ^ d₁) = m / p ^ i + p * (p ^ (d₁ - i - 1) * (n / p ^ d₁)) := by
      dsimp only [q]
      ring
    rw [hq_assoc, add_mul_mod_eq]
  constructor
  · intro h i
    by_cases hi : i < d₁
    · rw [← hdigit_eq i hi]
      exact h i
    · have hle : p ^ d₁ ≤ p ^ i := Nat.pow_le_pow_right hp.pos (Nat.le_of_not_lt hi)
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hk₁ hle), Nat.zero_mod]
      exact Nat.zero_le _
  · intro h i
    by_cases hi : i < d₁
    · rw [hdigit_eq i hi]
      exact h i
    · have hle : p ^ d₁ ≤ p ^ i := Nat.pow_le_pow_right hp.pos (Nat.le_of_not_lt hi)
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hk₁ hle), Nat.zero_mod]
      exact Nat.zero_le _

/-- Shift a `d₂`-digit tree to act on the upper `d₂` digits of a `(d₁ + d₂)`-digit row,
    combining its output with a known lower block `a₁`. -/
def shiftTree (p d₁ d₂ : ℕ) (hp : 0 < p) (a₁ : ℕ) :
    QueryTree (p ^ d₂) → QueryTree (p ^ (d₁ + d₂))
  | .leaf a₂ => .leaf (a₁ + a₂ * p ^ d₁)
  | .ask k yes no =>
    have hk : k.val * p ^ d₁ < p ^ (d₁ + d₂) := by
      rw [Nat.pow_add, Nat.mul_comm (p ^ d₁) (p ^ d₂)]
      exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pow_pos hp)
    .ask ⟨k.val * p ^ d₁, hk⟩ (shiftTree p d₁ d₂ hp a₁ yes) (shiftTree p d₁ d₂ hp a₁ no)

lemma shiftTree_depth (p d₁ d₂ : ℕ) (hp : 0 < p) (a₁ : ℕ) (t₂ : QueryTree (p ^ d₂)) :
    (shiftTree p d₁ d₂ hp a₁ t₂).depth = t₂.depth := by
  induction t₂ with
  | leaf a₂ => rfl
  | ask k yes no ihy ihn => simp [shiftTree, QueryTree.depth, ihy, ihn]

lemma shiftTree_eval {p : ℕ} (hp : p.Prime) (d₁ d₂ a₁ n : ℕ) (t₂ : QueryTree (p ^ d₂)) :
    (shiftTree p d₁ d₂ hp.pos a₁ t₂).eval p n = a₁ + t₂.eval p (n / p ^ d₁) * p ^ d₁ := by
  induction t₂ with
  | leaf a₂ => rfl
  | ask k yes no ihy ihn =>
      simp only [shiftTree, QueryTree.eval]
      by_cases h : (n / p ^ d₁).choose k.val % p ≠ 0
      · have h' : n.choose (k.val * p ^ d₁) % p ≠ 0 := (choose_mul_pow_iff hp d₁ n k.val).mpr h
        rw [if_pos h', if_pos h, ihy]
      · have h' : ¬ (n.choose (k.val * p ^ d₁) % p ≠ 0) := by
          intro hc; exact h ((choose_mul_pow_iff hp d₁ n k.val).mp hc)
        simp only [h, h', ↓reduceIte, ihn]

/-- Compose a `d₁`-digit tree and a `d₂`-digit tree on independent digit blocks
    into a `(d₁ + d₂)`-digit tree. -/
def composeTree (p d₁ d₂ : ℕ) (hp : 0 < p) :
    QueryTree (p ^ d₁) → QueryTree (p ^ d₂) → QueryTree (p ^ (d₁ + d₂))
  | .leaf a₁, t₂ => shiftTree p d₁ d₂ hp a₁ t₂
  | .ask k yes no, t₂ =>
    have hk : k.val < p ^ (d₁ + d₂) := by
      rw [Nat.pow_add]
      exact lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_right (p ^ d₁) (Nat.pow_pos hp))
    .ask ⟨k.val, hk⟩ (composeTree p d₁ d₂ hp yes t₂) (composeTree p d₁ d₂ hp no t₂)

theorem composeTree_depth (p d₁ d₂ : ℕ) (hp : 0 < p)
    (t₁ : QueryTree (p ^ d₁)) (t₂ : QueryTree (p ^ d₂)) :
    (composeTree p d₁ d₂ hp t₁ t₂).depth = t₁.depth + t₂.depth := by
  induction t₁ with
  | leaf a₁ => simp [composeTree, QueryTree.depth, shiftTree_depth]
  | ask k yes no ihy ihn =>
      simp only [composeTree, QueryTree.depth, ihy, ihn]
      omega

theorem composeTree_eval {p : ℕ} (hp : p.Prime) (d₁ d₂ n : ℕ)
    (t₁ : QueryTree (p ^ d₁)) (t₂ : QueryTree (p ^ d₂)) :
    (composeTree p d₁ d₂ hp.pos t₁ t₂).eval p n =
      t₁.eval p (n % p ^ d₁) + t₂.eval p (n / p ^ d₁) * p ^ d₁ := by
  induction t₁ with
  | leaf a₁ =>
      simp only [composeTree, QueryTree.eval, shiftTree_eval hp]
  | ask k yes no ihy ihn =>
      simp only [composeTree, QueryTree.eval]
      by_cases h : (n % p ^ d₁).choose k.val % p ≠ 0
      · have h' : n.choose k.val % p ≠ 0 := (choose_mod_pow_iff hp d₁ n k.val k.isLt).mpr h
        rw [if_pos h', if_pos h, ihy]
      · have h' : ¬ (n.choose k.val % p ≠ 0) := by
          intro hc; exact h ((choose_mod_pow_iff hp d₁ n k.val k.isLt).mp hc)
        simp only [h, h', ↓reduceIte, ihn]

theorem composeTree_solves {p : ℕ} (hp : p.Prime) {d₁ d₂ : ℕ}
    {t₁ : QueryTree (p ^ d₁)} {t₂ : QueryTree (p ^ d₂)}
    (h₁ : t₁.Solves p d₁) (h₂ : t₂.Solves p d₂) :
    (composeTree p d₁ d₂ hp.pos t₁ t₂).Solves p (d₁ + d₂) := by
  intro n hn
  rw [composeTree_eval hp]
  have hmod : n % p ^ d₁ < p ^ d₁ := Nat.mod_lt n (Nat.pow_pos hp.pos)
  have hdiv : n / p ^ d₁ < p ^ d₂ := div_lt_of_lt_mul_left (by rwa [Nat.pow_add] at hn)
  rw [h₁ _ hmod, h₂ _ hdiv]
  have hdm : p ^ d₁ * (n / p ^ d₁) + n % p ^ d₁ = n := Nat.div_add_mod n (p ^ d₁)
  calc
    n % p ^ d₁ + n / p ^ d₁ * p ^ d₁ = p ^ d₁ * (n / p ^ d₁) + n % p ^ d₁ := by ring
    _ = n := hdm

/-- Binary search decision tree of depth `≤ s` for a single base-`p` digit in `[lo, lo + 2 ^ s)`. -/
def binSearch1D (p : ℕ) : (s lo : ℕ) → QueryTree (p ^ 1)
  | 0, lo => .leaf lo
  | s + 1, lo =>
    let mid := lo + 2 ^ s
    if hmid : mid < p ^ 1 then
      .ask ⟨mid, hmid⟩ (binSearch1D p s mid) (binSearch1D p s lo)
    else
      binSearch1D p s lo

lemma binSearch1D_depth (p : ℕ) : ∀ s lo : ℕ, (binSearch1D p s lo).depth ≤ s
  | 0, _ => le_refl 0
  | s + 1, lo => by
      simp only [binSearch1D]
      split_ifs
      · simp only [QueryTree.depth]
        have h1 := binSearch1D_depth p s (lo + 2 ^ s)
        have h2 := binSearch1D_depth p s lo
        omega
      · exact le_trans (binSearch1D_depth p s lo) (Nat.le_succ s)

lemma binSearch1D_eval {p : ℕ} (hp : p.Prime) :
    ∀ (s lo n : ℕ), n < p ^ 1 → lo ≤ n → n < lo + 2 ^ s →
      (binSearch1D p s lo).eval p n = n
  | 0, lo, n, _, hlo, hhi => by
      simp only [binSearch1D, QueryTree.eval]
      omega
  | s + 1, lo, n, hn, hlo, hhi => by
      have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
      simp only [binSearch1D]
      split_ifs with hmid
      · simp only [QueryTree.eval]
        have hiff : n.choose (lo + 2 ^ s) % p ≠ 0 ↔ lo + 2 ^ s ≤ n := by
          rw [choose_mod_prime_ne_zero_iff_digits_le hp 1 n (lo + 2 ^ s) hn hmid]
          have hnp : n < p := by simpa using hn
          have hmp : lo + 2 ^ s < p := by simpa using hmid
          constructor
          · intro h
            have h0 := h 0 (by omega)
            simpa [Nat.mod_eq_of_lt hnp, Nat.mod_eq_of_lt hmp] using h0
          · intro hle i hi
            have hi0 : i = 0 := by omega
            subst hi0
            simpa [Nat.mod_eq_of_lt hnp, Nat.mod_eq_of_lt hmp] using hle
        by_cases hc : lo + 2 ^ s ≤ n
        · have hc' : n.choose (lo + 2 ^ s) % p ≠ 0 := hiff.mpr hc
          rw [if_pos hc']
          exact binSearch1D_eval hp s (lo + 2 ^ s) n hn hc (by omega)
        · have hc' : ¬ (n.choose (lo + 2 ^ s) % p ≠ 0) := fun h => hc (hiff.mp h)
          simp only [hc', ↓reduceIte]
          exact binSearch1D_eval hp s lo n hn hlo (by omega)
      · exact binSearch1D_eval hp s lo n hn hlo (by omega)

/-- Single-digit binary search solves `(p, 1)` in at most `⌈log₂ p⌉ = Nat.clog 2 p` queries. -/
theorem exists_tree_one_digit {p : ℕ} (hp : p.Prime) :
    ∃ t : QueryTree (p ^ 1), t.Solves p 1 ∧ t.depth ≤ Nat.clog 2 p := by
  refine ⟨binSearch1D p (Nat.clog 2 p) 0, ?_, binSearch1D_depth p _ 0⟩
  intro n hn
  have hle : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by omega : 1 < 2) p
  exact binSearch1D_eval hp (Nat.clog 2 p) 0 n hn (Nat.zero_le n) (by simp at hn; omega)

/-- Coordinatewise binary search solves `(p, d)` in at most `d * Nat.clog 2 p` queries
    (upper bound of Equation (2)). -/
theorem exists_tree_coord_binsearch {p : ℕ} (hp : p.Prime) :
    ∀ d : ℕ, ∃ t : QueryTree (p ^ d), t.Solves p d ∧ t.depth ≤ d * Nat.clog 2 p
  | 0 => ⟨.leaf 0, fun n hn => by simp only [pow_zero] at hn; simp [QueryTree.eval]; omega,
          by simp [QueryTree.depth]⟩
  | d + 1 => by
      rcases exists_tree_coord_binsearch hp d with ⟨td, htd, hdd⟩
      rcases exists_tree_one_digit hp with ⟨t1, ht1, hd1⟩
      refine ⟨composeTree p d 1 hp.pos td t1, composeTree_solves hp htd ht1, ?_⟩
      rw [composeTree_depth, Nat.add_mul, Nat.one_mul]
      omega

/-- `pascalCost p d` is `T_p(d)`: the least worst-case number of deterministic adaptive
    binomial-oracle queries needed to identify any row `n < p ^ d`. -/
noncomputable def pascalCost (p d : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ t : QueryTree (p ^ d), t.Solves p d ∧ t.depth ≤ m}

theorem pascalCost_le {p d m : ℕ} (t : QueryTree (p ^ d)) (ht : t.Solves p d)
    (hd : t.depth ≤ m) : pascalCost p d ≤ m :=
  csInf_le (OrderBot.bddBelow _) ⟨t, ht, hd⟩

theorem le_pascalCost {p d m : ℕ} (hp : p.Prime)
    (h : ∀ t : QueryTree (p ^ d), t.Solves p d → m ≤ t.depth) :
    m ≤ pascalCost p d := by
  rcases exists_tree_coord_binsearch hp d with ⟨t0, ht0, hd0⟩
  exact le_csInf ⟨d * Nat.clog 2 p, t0, ht0, hd0⟩ (by
    rintro k ⟨t, ht, htk⟩
    exact le_trans (h t ht) htk)

/-- Equation (2) of the manuscript: `⌈d log₂ p⌉ ≤ T_p(d) ≤ d ⌈log₂ p⌉`. -/
theorem eq2_bounds {p : ℕ} (hp : p.Prime) (d : ℕ) :
    Nat.clog 2 (p ^ d) ≤ pascalCost p d ∧ pascalCost p d ≤ d * Nat.clog 2 p := by
  refine ⟨le_pascalCost hp (fun t ht => QueryTree.clog_le_depth t ht), ?_⟩
  rcases exists_tree_coord_binsearch hp d with ⟨t, ht, hd⟩
  exact pascalCost_le t ht hd

/-- Subadditivity of `T_p(d)`: `T_p(d₁ + d₂) ≤ T_p(d₁) + T_p(d₂)`. -/
theorem pascalCost_subadditive {p : ℕ} (hp : p.Prime) (d₁ d₂ : ℕ) :
    pascalCost p (d₁ + d₂) ≤ pascalCost p d₁ + pascalCost p d₂ := by
  rcases exists_tree_coord_binsearch hp d₁ with ⟨t₁0, ht₁0, hd₁0⟩
  rcases exists_tree_coord_binsearch hp d₂ with ⟨t₂0, ht₂0, hd₂0⟩
  have hne₁ : {m : ℕ | ∃ t : QueryTree (p ^ d₁), t.Solves p d₁ ∧ t.depth ≤ m}.Nonempty :=
    ⟨_, t₁0, ht₁0, hd₁0⟩
  have hne₂ : {m : ℕ | ∃ t : QueryTree (p ^ d₂), t.Solves p d₂ ∧ t.depth ≤ m}.Nonempty :=
    ⟨_, t₂0, ht₂0, hd₂0⟩
  have hstep1 : ∀ m₁ ∈ {m : ℕ | ∃ t : QueryTree (p ^ d₁), t.Solves p d₁ ∧ t.depth ≤ m},
      pascalCost p (d₁ + d₂) - m₁ ≤ pascalCost p d₂ := by
    rintro m₁ ⟨t₁, ht₁, hm₁⟩
    apply le_csInf hne₂
    rintro m₂ ⟨t₂, ht₂, hm₂⟩
    have hcomp : pascalCost p (d₁ + d₂) ≤ m₁ + m₂ := by
      apply pascalCost_le (composeTree p d₁ d₂ hp.pos t₁ t₂) (composeTree_solves hp ht₁ ht₂)
      rw [composeTree_depth]
      omega
    omega
  have hstep2 : pascalCost p (d₁ + d₂) - pascalCost p d₂ ≤ pascalCost p d₁ := by
    apply le_csInf hne₁
    intro m₁ hm₁
    have h1 := hstep1 m₁ hm₁
    omega
  omega

#print axioms composeTree_solves
#print axioms eq2_bounds
#print axioms pascalCost_subadditive

end PascalOracle
