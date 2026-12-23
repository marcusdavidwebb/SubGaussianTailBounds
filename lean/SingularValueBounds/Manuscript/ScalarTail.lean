import SingularValueBounds.Manuscript.Scale

/-!
# Two scalar tail conversions for §3.5
-/

open MeasureTheory Real

noncomputable section
namespace SubGaussian.Manuscript

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {X : Ω → ℝ} {b : ℝ}

/-- Exponential Markov inequality with a general prefactor. -/
theorem scalar_markov {A : Set Ω} {a c : ℝ}
    (hi : Integrable (fun ω => exp (X ω)) μ)
    (he : (∫ ω, exp (X ω) ∂μ) ≤ c) (h : ∀ ω ∈ A, a ≤ X ω) :
    μ.real A ≤ c * exp (-a) := by
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun _ => (exp_pos _).le))
    hi (exp a)
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos a).le) (hm.trans he)
  exact fun ω hω => exp_le_exp.mpr (h ω hω)

/-- Integrate the strict tail of `Y` with weight `exp`. The finite upper
bound also proves integrability, before using the real-valued expectation. -/
private theorem scalar_layercake {Y : Ω → ℝ}
    (hy : AEMeasurable Y μ) (hn : ∀ ω, 0 ≤ Y ω)
    (ht : ∀ t : ℝ, 0 < t → μ.real {ω | t < Y ω} ≤ 3 * exp (-4 * t)) :
    Integrable (fun ω => exp (Y ω)) μ ∧ (∫ ω, exp (Y ω) ∂μ) ≤ 2 := by
  have hcomp := lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all μ hn) hy
    (g := exp) (fun t _ => continuous_exp.intervalIntegrable 0 t)
    (ae_of_all _ fun _ => (exp_pos _).le)
  simp only [integral_exp, exp_zero] at hcomp
  have hi : Integrable (fun t : ℝ => 3 * exp (-3 * t)) (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (a := -3) (by norm_num) 0).const_mul 3
  have hl : (∫⁻ ω, ENNReal.ofReal (exp (Y ω) - 1) ∂μ) ≤ 1 := by
    rw [hcomp]
    refine le_trans (b := ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (3 * exp (-3 * t))) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (ht t ht') (exp_pos t).le).trans_eq ?_)
      rw [mul_assoc, ← exp_add]
      ring_nf
    · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity),
        integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
      norm_num
  have hnn : 0 ≤ᵐ[μ] fun ω => exp (Y ω) - 1 :=
    ae_of_all μ fun ω => sub_nonneg.mpr (one_le_exp_iff.mpr (hn ω))
  have hj : Integrable (fun ω => exp (Y ω) - 1) μ :=
    ⟨(hy.exp.sub aemeasurable_const).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (hl.trans_lt (by norm_num))⟩
  have he : Integrable (fun ω => exp (Y ω)) μ := by
    have hsum : Integrable (fun ω => exp (Y ω) - 1 + 1) μ :=
      hj.add (integrable_const (μ := μ) (1 : ℝ))
    simpa using hsum
  rw [← ofReal_integral_eq_lintegral_ofReal hj hnn, integral_sub he (integrable_const _)] at hl
  have hm := ENNReal.toReal_mono (by norm_num : (1 : ENNReal) ≠ ⊤) hl
  have hpos := integral_nonneg_of_ae hnn
  rw [integral_sub he (integrable_const _)] at hpos
  rw [ENNReal.toReal_ofReal hpos] at hm
  simp at hm
  exact ⟨he, by linarith⟩

/-- A strict upper tail with prefactor three yields scale four times the decay length. -/
theorem PsiScale.of_tail (hx : AEMeasurable X μ) (hn : ∀ ω, 0 ≤ X ω) (hb : 0 < b)
    (ht : ∀ t : ℝ, 0 < t → μ.real {ω | t < X ω} ≤ 3 * exp (-(t / b))) :
    PsiScale μ X (4 * b) := by
  have ha : ∀ t : ℝ, 0 < t → μ.real {ω | t < |X ω| / (4 * b)} ≤ 3 * exp (-4 * t) := by
    intro t ht'
    have h := ht (t * (4 * b)) (by positivity)
    simp_rw [lt_div_iff₀ (by positivity : 0 < 4 * b), abs_of_nonneg (hn _)]
    rwa [show -(t * (4 * b) / b) = -4 * t by field_simp] at h
  obtain ⟨hi, hu⟩ := scalar_layercake (hx.abs.div_const (4 * b)) (fun ω => by positivity) ha
  exact ⟨by positivity, hx, hi, hu⟩

end SubGaussian.Manuscript
