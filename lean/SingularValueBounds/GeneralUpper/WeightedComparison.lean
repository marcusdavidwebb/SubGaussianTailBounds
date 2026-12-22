import SingularValueBounds.GeneralUpper.Weighted

/-! Transfer of the weighted exponential bound to a sub-Gaussian row. -/

open MeasureTheory ProbabilityTheory Real Filter
namespace SingularValueBounds.KL.GeneralUpper
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option maxHeartbeats 900000 in
/-- Transfer before choosing a bound on the positive part of the Gaussian weight. -/
theorem weighted_comparison_integral {X : Ω → ι → ℝ} {K : ℝ} (hsg : SubGaussianMGF μ X K)
    (hm : Measurable X) {a s b : ι → ℝ} (ha : ∀ i, K^2 * (a i)^2 / 2 = s i)
    (hb : ∀ i, 0 ≤ b i)
    (hvi : Integrable (fun g => max (weight b g) 0 * exp (∑ i, s i * g i^2))
      (standardGaussian ι)) :
    let F := fun ω => (∑ i, b i * (a i * X ω i)^2) * exp ((∑ i, (a i * X ω i)^2)/2)
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ ∫ g, max (weight b g) 0 *
      exp (∑ i, s i * g i^2) ∂standardGaussian ι := by
  intro F
  let P (ω : Ω) (g : ι → ℝ) :=
    max (weight b g) 0 * exp (∑ i, a i * X ω i * g i)
  let V (g : ι → ℝ) :=
    max (weight b g) 0 * exp (∑ i, s i * g i^2)
  have hP : Measurable (Function.uncurry P) := by unfold P Function.uncurry weight; fun_prop
  have hp (ω : Ω) (g : ι → ℝ) : 0 ≤ P ω g :=
    mul_nonneg (le_max_right _ _) (exp_nonneg _)
  have hv (g : ι → ℝ) : 0 ≤ V g := mul_nonneg (le_max_right _ _) (exp_nonneg _)
  have hf (ω : Ω) : 0 ≤ F ω :=
    mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (sq_nonneg _)) (exp_nonneg _)
  have houter (ω : Ω) : ENNReal.ofReal (F ω) ≤
      ∫⁻ g, ENNReal.ofReal (P ω g) ∂standardGaussian ι := by
    have h := weighted_gaussian_lower (fun i => a i * X ω i) b
    rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Eventually.of_forall (hp ω))]
    exact ENNReal.ofReal_le_ofReal h.2
  have hinner (g : ι → ℝ) : (∫⁻ ω, ENNReal.ofReal (P ω g) ∂μ) ≤ ENNReal.ofReal (V g) := by
    let y (i : ι) := a i * g i
    have heq : (fun ω => P ω g) = fun ω => max (weight b g) 0 * exp (1 * (y ⬝ᵥ X ω)) := by
      ext ω
      unfold P y dotProduct
      simp only [mul_right_comm (a _) (X _ _) _, one_mul]
    have hi : Integrable (fun ω => P ω g) μ :=
      heq.symm ▸ (hsg.integrable_exp y 1).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun ω => hp ω g))]
    apply ENNReal.ofReal_le_ofReal
    rw [heq, integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
    refine (hsg.mgf_bound y 1).trans (le_of_eq ?_)
    congr 1
    simp only [dotProduct, y, one_pow, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ha]
    ring
  have hbound : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) ≤ ENNReal.ofReal (∫ g, V g ∂standardGaussian ι) :=
    calc
      _ ≤ ∫⁻ ω, ∫⁻ g, ENNReal.ofReal (P ω g) ∂standardGaussian ι ∂μ := lintegral_mono houter
      _ = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (P ω g) ∂μ ∂standardGaussian ι :=
        lintegral_lintegral_swap hP.ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ g, ENNReal.ofReal (V g) ∂standardGaussian ι := lintegral_mono hinner
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hvi (Eventually.of_forall hv)).symm
  have hfi : Integrable F μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (show Measurable F by unfold F; fun_prop).aestronglyMeasurable
      (Eventually.of_forall hf)).mp (ne_of_lt (hbound.trans_lt ENNReal.ofReal_lt_top))
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf)] at hbound
  exact ⟨hfi, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hv)).mp hbound⟩

theorem weighted_comparison {X : Ω → ι → ℝ} {K : ℝ} (hsg : SubGaussianMGF μ X K)
    (hm : Measurable X) {a s b : ι → ℝ} (ha : ∀ i, K^2 * (a i)^2 / 2 = s i)
    (hs : ∀ i, 0 < 1 - 2*s i) (hb : ∀ i, 0 ≤ b i) {l : ℝ} (hl : 0 < l) :
    let F := fun ω => (∑ i, b i * (a i * X ω i)^2) * exp ((∑ i, (a i * X ω i)^2)/2)
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ weightedBound s b l := by
  obtain ⟨hvi, hvb⟩ := weighted_gaussian_upper hs hb hl
  obtain ⟨hi, he⟩ := weighted_comparison_integral hsg hm ha hb hvi
  exact ⟨hi, he.trans hvb⟩

end SingularValueBounds.KL.GeneralUpper
