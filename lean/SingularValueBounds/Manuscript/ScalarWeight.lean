import SingularValueBounds.Manuscript.Scalar

/-!
# §3.3. The weighted exponential estimate at s = 0
-/

open MeasureTheory Real

noncomputable section
namespace SubGaussian.Manuscript

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {K L C C₀ F p : ℝ}

/-- Cauchy–Schwarz with positive upper bounds on the two L² norms.
Use the rescaled quadratic proof, so that integrability of the product
and its expectation bound follow from the same pointwise inequality. -/
private theorem scalar_cauchy {W Y : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : AEMeasurable W μ) (hn : ∀ ω, 0 ≤ W ω) (hy : ∀ ω, 0 ≤ Y ω)
    (hi : Integrable (fun ω => W ω ^ 2) μ) (hj : Integrable (fun ω => Y ω ^ 2) μ)
    (hx : (∫ ω, W ω ^ 2 ∂μ) ≤ a ^ 2) (hz : (∫ ω, Y ω ^ 2 ∂μ) ≤ b ^ 2) :
    Integrable (fun ω => W ω * Y ω) μ ∧ (∫ ω, W ω * Y ω ∂μ) ≤ a * b := by
  have hm : AEMeasurable Y μ := by
    simpa only [Real.sqrt_sq (hy _)] using hj.aemeasurable.sqrt
  have hu : ∀ ω, W ω * Y ω ≤ b / (2 * a) * W ω ^ 2 + a / (2 * b) * Y ω ^ 2 := by
    intro ω
    field_simp
    nlinarith only [sq_nonneg (b * W ω - a * Y ω)]
  have hj' := (hi.const_mul (b / (2 * a))).add (hj.const_mul (a / (2 * b)))
  have hk := hj'.mono' (hw.mul hm).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg (hn ω) (hy ω))]
      exact hu ω)
  refine ⟨hk, (integral_mono hk hj' hu).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ b / (2 * a)))
    (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ a / (2 * b)))).trans_eq
      (by field_simp; ring)

/-- A threshold for the weight, independent of K and the underlying law. -/
def weightThreshold (C : ℝ) := 27 + 24 * C

private theorem scalar_weight_cost (hK : 1 ≤ K) (hL : L = log (exp 1 * K)) (hc : 0 < C)
    (hC : weightThreshold C ≤ C₀) :
    2 * (C * K ^ 2) * exp ((3 - C₀ * L) / 12) ≤ 1 := by
  have hk : 0 < K := by linarith
  have hl := scalar_log_ge_one hK hL
  have hlog : L = 1 + log K := by rw [hL, log_mul (exp_pos _).ne' hk.ne', log_exp]
  have heq : K ^ 2 = exp (log K + log K) := by rw [exp_add, exp_log hk, sq]
  rw [← mul_assoc 2 C, heq]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 2 * C ≤ exp (2 * C) by linarith [add_one_le_exp (2 * C)])
      (exp_pos _).le) (exp_pos _).le) ?_
  rw [← exp_add, ← exp_add, exp_le_one_iff]
  unfold weightThreshold at hC
  nlinarith [mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ L)]

/-- Equation weighted-V-mgf. Dependence between W and V is unrestricted. -/
theorem weighted_V_mgf {W V : Ω → ℝ}
    (hK : 1 ≤ K) (hL : L = log (exp 1 * K)) (hc : 0 < C) (hC : weightThreshold C ≤ C₀)
    (hw : PsiScale μ W (C * K ^ 2)) (hn : ∀ ω, 0 ≤ W ω)
    (hv : Integrable (fun ω => exp ((1 / F + 0 / 2) * (V ω - p) / (6 * K ^ 2))) μ ∧
      (∫ ω, exp ((1 / F + 0 / 2) * (V ω - p) / (6 * K ^ 2)) ∂μ) ≤ exp ((3 - C₀ * L) / 6)) :
    let η := 1 / (12 * K ^ 2 * F)
    Integrable (fun ω => W ω * exp (η * (V ω - p))) μ ∧
      (∫ ω, W ω * exp (η * (V ω - p)) ∂μ) ≤ 2 * (C * K ^ 2) * exp ((3 - C₀ * L) / 12) ∧
      2 * (C * K ^ 2) * exp ((3 - C₀ * L) / 12) ≤ 1 := by
  intro η
  let Y := fun ω => exp (η * (V ω - p))
  have he : (fun ω => Y ω ^ 2) =
      (fun ω => exp ((1 / F + 0 / 2) * (V ω - p) / (6 * K ^ 2))) := by
    funext ω
    dsimp [Y, η]
    rw [sq, ← exp_add]
    congr 1
    ring
  have hy : (∫ ω, Y ω ^ 2 ∂μ) ≤ exp ((3 - C₀ * L) / 12) ^ 2 := by
    rw [he, sq (exp _), ← exp_add]
    exact hv.2.trans_eq (by congr 1; ring)
  obtain ⟨hi, hx⟩ := hw.second_moment
  obtain ⟨hj, hb⟩ := scalar_cauchy (show 0 < 2 * (C * K ^ 2) by positivity) (exp_pos _)
    hw.meas hn (show ∀ ω, 0 ≤ Y ω from fun ω => (exp_pos _).le) hi (he.symm ▸ hv.1)
    (hx.trans_eq (by ring)) hy
  exact ⟨hj, hb, scalar_weight_cost hK hL hc hC⟩

end SubGaussian.Manuscript
