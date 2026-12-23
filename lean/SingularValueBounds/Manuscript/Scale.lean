import Mathlib
import MainTheoremStatement

/-!
# Exponential scales used throughout §3

Work directly at a positive witness, including integrability. In particular
the integral in the bound cannot vanish by totalisation.
-/

open MeasureTheory Real

noncomputable section
namespace SubGaussian.Manuscript

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The exponential-integrability formulation of a ψ₁ bound at scale `b`. -/
structure PsiScale (μ : Measure Ω) (X : Ω → ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  meas : AEMeasurable X μ
  integ : Integrable (fun ω => exp (|X ω| / b)) μ
  bound : (∫ ω, exp (|X ω| / b) ∂μ) ≤ 2

variable {X Y : Ω → ℝ} {b c : ℝ}

/-- Carry both conclusions through domination by an integrable majorant. -/
theorem scalarExp_le {f g : Ω → ℝ} (hf : AEMeasurable f μ)
    (hg : Integrable g μ) (hle : ∀ ω, exp (f ω) ≤ g ω) (hb : (∫ ω, g ω ∂μ) ≤ c) :
    Integrable (fun ω => exp (f ω)) μ ∧ (∫ ω, exp (f ω) ∂μ) ≤ c := by
  have hi := hg.mono' hf.exp.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle ω)
  exact ⟨hi, (integral_mono hi hg hle).trans hb⟩

/-- Monotonicity under pointwise comparison of the normalised magnitudes. -/
theorem PsiScale.of_le (h : PsiScale μ X b) (hc : 0 < c) (hy : AEMeasurable Y μ)
    (hle : ∀ ω, |Y ω| / c ≤ |X ω| / b) : PsiScale μ Y c := by
  obtain ⟨hi, hb⟩ := scalarExp_le (hy.abs.div_const c) h.integ
    (fun ω => exp_le_exp.mpr (hle ω)) h.bound
  exact ⟨hc, hy, hi, hb⟩

theorem PsiScale.mono (h : PsiScale μ X b) (hc : b ≤ c) : PsiScale μ X c :=
  h.of_le (h.pos.trans_le hc) h.meas fun _ =>
    div_le_div_of_nonneg_left (abs_nonneg _) h.pos hc

theorem PsiScale.integrable (h : PsiScale μ X b) : Integrable X μ := by
  refine (h.integ.const_mul b).mono' h.meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, mul_comm, ← div_le_iff₀ h.pos]
  linarith only [Real.add_one_le_exp (|X ω| / b)]

theorem scalar_sq_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 2 * exp x := by
  have h := sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- The second moment estimate for §3.3, including finiteness. -/
theorem PsiScale.second_moment (h : PsiScale μ X b) :
    Integrable (fun ω => X ω ^ 2) μ ∧ (∫ ω, X ω ^ 2 ∂μ) ≤ 4 * b ^ 2 := by
  have hl : ∀ ω, X ω ^ 2 ≤ 2 * b ^ 2 * exp (|X ω| / b) := by
    intro ω
    have hb := h.pos
    have ha := scalar_sq_exp (div_nonneg (abs_nonneg (X ω)) hb.le)
    rw [div_pow, sq_abs, div_le_iff₀ (by positivity)] at ha
    linarith
  have hi := h.integ.const_mul (2 * b ^ 2)
  have hj := hi.mono' (h.meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hl ω)
  refine ⟨hj, (integral_mono hj hi hl).trans ?_⟩
  rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left h.bound (sq_nonneg b)]

variable [IsProbabilityMeasure μ]

/-- Jensen at the mean, followed by convexity at the midpoint. -/
theorem PsiScale.center (h : PsiScale μ X b) :
    PsiScale μ (fun ω => X ω - ∫ a, X a ∂μ) (2 * b) := by
  have hb := h.pos
  let m := ∫ ω, X ω ∂μ
  have hm : exp (|m| / b) ≤ 2 := by
    have hj := convexOn_exp.map_integral_le continuousOn_exp isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) (h.integrable.abs.div_const b) h.integ
    rw [integral_div] at hj
    refine (exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hb.le)).trans (hj.trans h.bound)
    simpa [m, Real.norm_eq_abs] using norm_integral_le_integral_norm X (μ := μ)
  have hmeas : AEMeasurable (fun ω => X ω - m) μ := h.meas.sub aemeasurable_const
  have hi := (h.integ.add (integrable_const (μ := μ) (exp (|m| / b)))).div_const 2
  have hl : ∀ ω, exp (|X ω - m| / (2 * b)) ≤ (exp (|X ω| / b) + exp (|m| / b)) / 2 := by
    intro ω
    have hj := convexOn_exp.2 (Set.mem_univ (|X ω| / b)) (Set.mem_univ (|m| / b))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hj
    refine (exp_le_exp.mpr ?_).trans (hj.trans (le_of_eq (by ring)))
    field_simp
    linarith [abs_sub (X ω) m]
  have hu : (∫ ω, (exp (|X ω| / b) + exp (|m| / b)) / 2 ∂μ) ≤ 2 := by
    rw [integral_div, integral_add h.integ (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [h.bound]
  obtain ⟨ha, hc⟩ := scalarExp_le (hmeas.abs.div_const (2 * b)) hi hl hu
  exact ⟨by positivity, hmeas, ha, hc⟩

end SubGaussian.Manuscript
