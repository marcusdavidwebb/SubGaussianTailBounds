import SingularValueBounds.Optimality.Column
import SingularValueBounds.Optimality.Scalar
import SingularValueBounds.Optimality.Statement

/-! A zero column rules out smaller lower-tail slopes in both regimes. -/

open MeasureTheory Real

namespace SubGaussian.Optimality

universe u

/-- Take `N²` rows and test at `t = rN`. The first strict inequality lets
the threshold reach zero for any fixed intercept. The second makes the
probability of a zero column exceed the proposed bound. -/
private theorem zero_column {K z b r : ℝ} (hK : 1 ≤ K) (hz : 1 < z) (hr : 0 < r)
    (hmgf : ∀ t : ℝ, 1 + (cosh (t * √z) - 1) / z ≤ exp (K ^ 2 * t ^ 2 / 2))
    (hslope : b * K * √(1 + log K) * r < 1) (hrate : log (z / (z - 1)) < r ^ 2 / 2)
    {α β γ δ : ℝ} (hβ : β ≤ b) : ¬ TailBoundAt.{u} K α β γ δ := by
  intro h
  let L := 1 + log K
  have hK' : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hg : 0 < 1 - b * K * √L * r := sub_pos.mpr hslope
  obtain ⟨N, hn⟩ := exists_nat_gt (max 0 ((K + α * K * L) / (1 - b * K * √L * r)))
  obtain ⟨hN, hlarge⟩ := max_lt_iff.mp hn
  have hN' : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hN.ne')
  have hthreshold : 0 ≤ (N : ℝ) - K - α * K * L - β * K * √L * (r * N) := by
    have hmono := mul_le_mul_of_nonneg_right hβ (show 0 ≤ K * √L * (r * N) by positivity)
    linarith only [hmono, (div_lt_iff₀ hg).mp hlarge]
  have hprob : exp (-((r * N) ^ 2) / 2) < (1 - 1 / z) ^ (N ^ 2) := by
    have hmass : 0 < 1 - 1 / z := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < z)).mpr
      (by simpa using hz))
    apply (log_lt_log_iff (exp_pos _) (by positivity)).mp
    rw [log_exp, log_pow, Nat.cast_pow, show 1 - 1 / z = (z / (z - 1))⁻¹ by
      rw [inv_div, sub_div, div_self (by linarith : z ≠ 0)], log_inv]
    linarith only [mul_lt_mul_of_pos_left hrate (show 0 < (N : ℝ) ^ 2 by positivity)]
  obtain ⟨Ω, _, _, _, μ, _, R, _, _, hzero, _, htail⟩ :=
    sparse_column hz hmgf h (N ^ 2) (one_le_pow₀ hN')
  have hlower := (htail (r * N) (by positivity)).1
  rw [log_mul (exp_pos _).ne' hK'.ne', log_exp, Nat.cast_pow, sqrt_sq hN.le] at hlower
  apply hprob.not_ge
  rw [← hzero]
  refine le_trans (measureReal_mono ?_) hlower
  intro ω hω
  exact (show R ω = 0 from hω).le.trans hthreshold

/-- At unit proxy take the three-point law with mass two thirds at zero. -/
theorem unitLower : UnitLowerObstruction.{u} := by
  intro α β γ δ hβ
  refine zero_column (r := 0.9007) (K := 1) (z := 3) le_rfl (by norm_num)
    (by norm_num) unit_mgf ?_ ?_ hβ
  · norm_num
  · rw [show (3 : ℝ) - 1 = 2 by norm_num]
    linarith [log_three_halves]

/-- A single fixed proxy suffices to obstruct a uniform lower-tail bound. -/
theorem generalLowerAt (α β γ δ : ℝ) (hβ : β ≤ 1.57) :
    ¬ TailBoundAt.{u} 3.57 α β γ δ := by
  refine zero_column (r := 0.1183) (z := 144) (by norm_num) (by norm_num)
    (by norm_num) general_mgf ?_ ?_ hβ
  · have hs : √(1 + log 3.57) < 1.508 :=
      (sqrt_lt' (by norm_num)).mpr (by linarith [log_proxy])
    linarith
  · exact lt_of_le_of_lt (log_le_sub_one_of_pos (by norm_num)) (by norm_num)

/-- No slope at or below 1.57 works uniformly over all proxies. -/
theorem generalLower : GeneralLowerObstruction.{u} := by
  intro α β γ δ hβ h
  exact generalLowerAt α β γ δ hβ (h 3.57 (by norm_num))

end SubGaussian.Optimality
