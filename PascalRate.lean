import Mathlib
import PascalOracle
import DigitEncoding
import PascalTrees

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PascalOracle

private lemma prime_five' : Nat.Prime 5 := by norm_num

/-! ## Section 5: Asymptotic Rate (`log₂ 5 ≤ lim_{d → ∞} T_5(d) / d ≤ 12 / 5`) -/

private lemma subadd_mul_le {f : ℕ → ℕ} (hsub : ∀ a b, f (a + b) ≤ f a + f b)
    (h0 : f 0 = 0) (m : ℕ) : ∀ q : ℕ, f (m * q) ≤ q * f m
  | 0 => by simp [h0]
  | q + 1 => by
      have ih := subadd_mul_le hsub h0 m q
      have hstep := hsub (m * q) m
      have heq : m * (q + 1) = m * q + m := by ring
      rw [heq]
      calc
        f (m * q + m) ≤ f (m * q) + f m := hstep
        _ ≤ q * f m + f m := by omega
        _ = (q + 1) * f m := by ring

/-- Fekete's subadditive limit theorem for nonnegative sequences `f : ℕ → ℕ` with `f 0 = 0`. -/
private theorem fekete_limit {f : ℕ → ℕ} (hsub : ∀ a b, f (a + b) ≤ f a + f b)
    (h0 : f 0 = 0) :
    let L : ℝ := sInf (Set.range (fun k : ℕ => (f (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ)))
    Filter.Tendsto (fun d : ℕ => (f d : ℝ) / (d : ℝ)) Filter.atTop (nhds L) := by
  intro L
  let S : Set ℝ := Set.range (fun k : ℕ => (f (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ))
  have hS_ne : S.Nonempty := ⟨(f 1 : ℝ) / (1 : ℕ), 0, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  have hL_le : ∀ n : ℕ, 1 ≤ n → L ≤ (f n : ℝ) / (n : ℝ) := by
    intro n hn
    have hmem : (f n : ℝ) / (n : ℝ) ∈ S := ⟨n - 1, by
      have heq : n - 1 + 1 = n := by omega
      dsimp only
      rw [heq]⟩
    exact csInf_le hS_bdd hmem
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ m : ℕ, (f (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) < L + ε / 2 := by
    by_contra hall
    push Not at hall
    have hle : L + ε / 2 ≤ L := le_csInf hS_ne (by
      rintro _ ⟨k, rfl⟩
      exact hall k)
    linarith
  rcases hex with ⟨m, hm⟩
  let m' : ℕ := m + 1
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast Nat.succ_pos m
  let M : ℝ := ∑ r ∈ Finset.range m', (f r : ℝ)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun r _ => Nat.cast_nonneg _)
  have hfr_le : ∀ r < m', (f r : ℝ) ≤ M := by
    intro r hr
    exact Finset.single_le_sum (fun i _ => Nat.cast_nonneg (f i)) (Finset.mem_range.mpr hr)
  rcases exists_nat_gt (2 * M / ε) with ⟨N₀, hN₀⟩
  let N : ℕ := max 1 N₀
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlow : L ≤ (f n : ℝ) / (n : ℝ) := hL_le n hn1
  let q : ℕ := n / m'
  let r : ℕ := n % m'
  have hrlt : r < m' := Nat.mod_lt n (Nat.succ_pos m)
  have hdm : m' * q + r = n := Nat.div_add_mod n m'
  have hfn_nat : f n ≤ q * f m' + f r := by
    rw [← hdm]
    exact le_trans (hsub (m' * q) r) (Nat.add_le_add_right (subadd_mul_le hsub h0 m' q) (f r))
  have hfn_real : (f n : ℝ) ≤ (q : ℝ) * (f m' : ℝ) + (f r : ℝ) := by exact_mod_cast hfn_nat
  have hqm_le : (q : ℝ) * (m' : ℝ) ≤ (n : ℝ) := by
    have : m' * q ≤ n := by omega
    have : (m' : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hq_div : (q : ℝ) * (f m' : ℝ) / (n : ℝ) ≤ (f m' : ℝ) / (m' : ℝ) := by
    rw [div_le_div_iff₀ hn_pos hm'_pos]
    have hf_nn : (0 : ℝ) ≤ (f m' : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hr_div : (f r : ℝ) / (n : ℝ) < ε / 2 := by
    have h1 : (f r : ℝ) / (n : ℝ) ≤ M / (n : ℝ) :=
      div_le_div_of_nonneg_right (hfr_le r hrlt) (le_of_lt hn_pos)
    have h2 : 2 * M / ε < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN₀)
    have h3 : 2 * M < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h2
    have h4 : M / (n : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact lt_of_le_of_lt h1 h4
  have hhigh : (f n : ℝ) / (n : ℝ) < L + ε := by
    have hdiv : (f n : ℝ) / (n : ℝ) ≤ (q : ℝ) * (f m' : ℝ) / (n : ℝ) + (f r : ℝ) / (n : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hfn_real (le_of_lt hn_pos)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Asymptotic rate of `T_5(d) / d`: the limit `L = lim_{d → ∞} T_5(d) / d` exists and
    satisfies `log₂ 5 ≤ L ≤ 12 / 5`. -/
theorem pascalCost_five_asymptotic :
    ∃ L : ℝ,
      Filter.Tendsto (fun d : ℕ => (pascalCost 5 d : ℝ) / (d : ℝ)) Filter.atTop (nhds L) ∧
      Real.logb 2 5 ≤ L ∧ L ≤ 12 / 5 := by
  have h0 : pascalCost 5 0 = 0 := by
    have h := (eq2_bounds prime_five' 0).2
    simpa using h
  let S : Set ℝ := Set.range (fun k : ℕ => (pascalCost 5 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ))
  let L : ℝ := sInf S
  have hS_ne : S.Nonempty := ⟨(pascalCost 5 1 : ℝ) / (1 : ℕ), 0, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  refine ⟨L, fekete_limit (pascalCost_subadditive prime_five') h0, ?_, ?_⟩
  · -- Lower bound: `Real.logb 2 5 ≤ L`.
    apply le_csInf hS_ne
    rintro _ ⟨k, rfl⟩
    have hpow_nat : 5 ^ (k + 1) ≤ 2 ^ pascalCost 5 (k + 1) := by
      have hclog := (eq2_bounds prime_five' (k + 1)).1
      exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mp hclog
    have hpow_real : ((5 : ℝ) ^ (k + 1)) ≤ ((2 : ℝ) ^ pascalCost 5 (k + 1)) := by
      exact_mod_cast hpow_nat
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (5 : ℝ) ^ (k + 1)) hpow_real
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    rw [Real.logb, div_le_div_iff₀ hlog2_pos hk_pos, mul_comm (Real.log 5)]
    exact hlog
  · -- Upper bound: `L ≤ 12 / 5`.
    have hmem : (pascalCost 5 5 : ℝ) / ((5 : ℕ) : ℝ) ∈ S := ⟨4, rfl⟩
    have hle := csInf_le hS_bdd hmem
    rw [pascalCost_five_five] at hle
    norm_num at hle ⊢
    exact hle

#print axioms pascalCost_five_asymptotic


end PascalOracle
