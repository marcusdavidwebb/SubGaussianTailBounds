import MainTheoremStatement
import Mathlib
import NLAlib.Probability.SubGaussianVector.Norm

/-! # Gaussian comparison for diagonal quadratic forms

Hsu, Kakade and Zhang (2012), Remark 2.3 and equations (2.2), (2.4).
The public linear and quadratic Gaussian transforms suffice. The comparison
below keeps the Gaussian and the original law on separate probability spaces.
-/

open MeasureTheory ProbabilityTheory NLAlib Real
open scoped NNReal

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → ℝ} {c : ℝ≥0} {w : Fin n → ℝ}

private def dilate (w v : Fin n → ℝ) (i : Fin n) := √(2 * w i) * v i

private lemma dilate_norm (hw : ∀ i, 0 ≤ w i) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (dilate w v)‖ ^ 2 = 2 * ∑ i, w i * v i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (√(2 * w i) * v i) ^ 2 = _
  rw [mul_pow, sq_sqrt (by have := hw i; positivity), mul_assoc]

omit [IsProbabilityMeasure μ] in
private lemma linear_compare (ha : IsSubgaussianVector a c μ)
    (hw : ∀ i, 0 ≤ w i) (g : Fin n → ℝ) :
    (∫⁻ ω, ENNReal.ofReal (exp (1 * (dilate w (a ω) ⬝ᵥ g))) ∂μ)
      ≤ ENNReal.ofReal (exp (∑ i, c * w i * g i ^ 2)) := by
  have hd (v : Fin n → ℝ) : dilate w v ⬝ᵥ g = dilate w g ⬝ᵥ v :=
    Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  have h := ha.hasSubgaussianMGF (dilate w g)
  simp only [RCLike.re_to_real] at h
  simp only [hd]
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul 1)
    (ae_of_all _ fun _ => (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ((h.mgf_le 1).trans (exp_le_exp.mpr ?_))
  rw [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, dilate_norm hw]
  simp_rw [mul_assoc (c : ℝ), ← Finset.mul_sum]
  exact le_of_eq (by ring)

set_option maxHeartbeats 700000 in
/-- Linearise the quadratic form, apply Tonelli and evaluate the remaining
Gaussian integral. The finite product also certifies integrability. -/
theorem gaussian_comparison (ha : IsSubgaussianVector a c μ)
    (hw : ∀ i, 0 ≤ w i) (hsmall : ∀ i, 2 * (c * w i) < 1) :
    Integrable (fun ω => exp (∑ i, w i * a ω i ^ 2)) μ ∧
    (∫ ω, exp (∑ i, w i * a ω i ^ 2) ∂μ) ≤ ∏ i, (1 - 2 * (c * w i)) ^ (-(1 / 2 : ℝ)) := by
  let ν := gaussianVector (Fin n)
  let f (v g : Fin n → ℝ) := ENNReal.ofReal (exp (1 * (dilate w v ⬝ᵥ g)))
  have hf : AEMeasurable (Function.uncurry fun ω g => f (a ω) g) (μ.prod ν) := by
    have hm : AEMeasurable (fun p : Ω × (Fin n → ℝ) => a p.1) (μ.prod ν) :=
      ha.aemeasurable.comp_fst
    change AEMeasurable (fun p : Ω × (Fin n → ℝ) =>
      ENNReal.ofReal (exp (1 * (dilate w (a p.1) ⬝ᵥ p.2)))) (μ.prod ν)
    apply AEMeasurable.ennreal_ofReal
    apply Real.measurable_exp.comp_aemeasurable
    apply AEMeasurable.const_mul
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      ((aemeasurable_pi_iff.mp hm i).const_mul (√(2 * w i))).mul
        ((measurable_pi_apply i).comp measurable_snd).aemeasurable
  have hf' (v : Fin n → ℝ) :
      (∫⁻ g, f v g ∂ν) = ENNReal.ofReal (exp (∑ i, w i * v i ^ 2)) := by
    unfold ν f
    rw [lintegral_exp_mul_dotProduct_gaussianVector, dilate_norm hw]
    ring_nf
  let Z (g : Fin n → ℝ) := exp (∑ i, c * w i * g i ^ 2)
  let p := ∏ i, (1 - 2 * (c * w i)) ^ (-(1 / 2 : ℝ))
  have hZ : (∫ g, Z g ∂ν) = p :=
    integral_exp_sum_mul_sq_of_hasLaw_gaussianVector (HasLaw.id (μ := ν))
      (θ := fun i => c * w i) hsmall
  have hp : 0 < p := Finset.prod_pos fun i _ => rpow_pos_of_pos (sub_pos.mpr (hsmall i)) _
  have hZi : Integrable Z ν := Integrable.of_integral_ne_zero (hZ.symm ▸ hp.ne')
  have hb : (∫⁻ ω, ENNReal.ofReal (exp (∑ i, w i * a ω i ^ 2)) ∂μ) ≤ ENNReal.ofReal p := by
    simp_rw [← hf']
    rw [lintegral_lintegral_swap hf, ← hZ,
      ofReal_integral_eq_lintegral_ofReal hZi (ae_of_all _ fun _ => (exp_pos _).le)]
    exact lintegral_mono (linear_compare ha hw)
  have hi : Integrable (fun ω => exp (∑ i, w i * a ω i ^ 2)) μ := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (exp_pos _).le)).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩
    have hc : Continuous fun v : Fin n → ℝ => exp (∑ i, w i * v i ^ 2) := by fun_prop
    exact hc.comp_aestronglyMeasurable ha.aemeasurable.aestronglyMeasurable
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)] at hb
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hp.le).mp hb⟩

private lemma gaussian_factor {x y : ℝ} (hx : 0 ≤ x) (hxy : 2 * x ≤ y) (hy : y < 1) :
    (1 - 2 * x) ^ (-(1 / 2 : ℝ)) ≤ exp (x + x ^ 2 / (1 - y)) := by
  have h := Real.neg_log_one_sub_le (show 0 ≤ 2 * x by positivity) (hxy.trans_lt hy)
  rw [rpow_def_of_pos (sub_pos.mpr (hxy.trans_lt hy)), exp_le_exp]
  have hb := div_le_div_of_nonneg_left (sq_nonneg (2 * x))
    (show 0 < 2 * (1 - y) by linarith) (show 2 * (1 - y) ≤ 2 * (1 - 2 * x) by linarith)
  rw [show (2 * x)^2 / (2 * (1 - y)) = 2 * (x^2 / (1 - y)) by rw [← div_div]; ring] at hb
  linarith

/-- Diagonal form of Lemma 3.2, with scaled weights. -/
theorem diagonal_mgf (ha : IsSubgaussianVector a c μ) (hw : ∀ i, 0 ≤ w i)
    {y : ℝ} (hxy : ∀ i, 2 * (c * w i) ≤ y) (hy : y < 1) :
    Integrable (fun ω => exp (∑ i, w i * a ω i ^ 2)) μ ∧
    (∫ ω, exp (∑ i, w i * a ω i ^ 2) ∂μ) ≤
      exp (∑ i, (c * w i + (c * w i) ^ 2 / (1 - y))) := by
  obtain ⟨hi,hb⟩ := gaussian_comparison ha hw (fun i => (hxy i).trans_lt hy)
  refine ⟨hi, hb.trans ?_⟩
  rw [exp_sum]
  exact Finset.prod_le_prod
    (fun i _ => Real.rpow_nonneg (sub_nonneg.mpr ((hxy i).trans hy.le)) _)
    (fun i _ => gaussian_factor (mul_nonneg c.2 (hw i)) (hxy i) hy)

end SubGaussian.Manuscript
