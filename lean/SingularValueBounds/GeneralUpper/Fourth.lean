import SingularValueBounds.KL.Lower.Moments

/-!
# Fourth moments for the general upper tail

Two applications of the logarithmic tangent inequality suffice to solve
the implicit scalar bound at the intermediate slope 1.113.
-/

open MeasureTheory ProbabilityTheory
namespace SingularValueBounds.KL.GeneralUpper

private theorem log_left : Real.log 23.5 ≤ 3.1575 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 23.5)).2
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3.1575) 11)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem log_right : (2.7 : ℝ) ≤ Real.log 15 := by
  have he : Real.exp 27 ≤ (15 : ℝ)^10 := by
    have heq : Real.exp 27 = Real.exp 1 ^ 27 := by
      norm_num [← Real.exp_nat_mul]
    rw [heq]
    exact (pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le 27).trans (by norm_num)
  have h := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, Real.log_pow] at h
  norm_num at h
  linarith

theorem fourth_implicit {m K : ℝ} (hK : 1 ≤ K) (hm : 0 < m)
    (hi : m / (2 * K ^ 2) ≤ Real.log (2 * m)) :
    m ≤ 1 + 4 * 1.113 ^ 2 * K ^ 2 * logParameter K := by
  have hK0 : 0 < K := by linarith
  have ha := Real.log_le_sub_one_of_pos
    (show 0 < 2 * m / (23.5 * K ^ 2) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (show (23.5 : ℝ) ≠ 0 by norm_num) (by positivity), Real.log_pow] at ha
  have hb := Real.log_le_sub_one_of_pos (show 0 < 15 / K ^ 2 by positivity)
  rw [Real.log_div (by norm_num) (by positivity), Real.log_pow] at hb
  norm_num only [Nat.cast_ofNat] at ha hb
  have h₁ : m / (2 * K ^ 2) - (3.1575 + 2 * Real.log K) ≤
      2 * m / (23.5 * K ^ 2) - 1 := by linarith [log_left]
  have h₂ : 2.7 - 2 * Real.log K ≤ 15 / K ^ 2 - 1 := by linarith [log_right]
  field_simp at h₁ h₂
  unfold logParameter
  linarith only [h₁, h₂, sq_nonneg K, mul_nonneg (sq_nonneg K) (Real.log_nonneg hK)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem scalar_fourth {Y : Ω → ℝ} {K : ℝ}
    (h : HasSubgaussianMGF Y ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hK : 1 ≤ K) (hmean : (∫ ω, Y ω ^ 2 ∂μ) = 1) :
    (∫ ω, Y ω ^ 4 ∂μ) ≤ 1 + 4 * 1.113 ^ 2 * K ^ 2 * logParameter K := by
  have hi : ∀ n : ℕ, Integrable (fun ω => Y ω ^ n) μ :=
    fun n => integrable_pow_of_integrable_exp_mul (by norm_num : (1 : ℝ) ≠ 0)
      (h.integrable_exp_mul 1) (h.integrable_exp_mul (-1)) n
  have hm := scalar_one_le_fourth_moment (hi 2) (hi 4) hmean
  exact fourth_implicit hK (zero_lt_one.trans_le hm)
    (scalar_fourth_implicit h (zero_lt_one.trans_le hK) hmean)

end SingularValueBounds.KL.GeneralUpper
