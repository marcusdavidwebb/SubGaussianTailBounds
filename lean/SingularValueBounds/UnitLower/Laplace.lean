import SingularValueBounds.KL.Lower.Laplace

/-!
# One-row transform for the unit lower barrier

Two quadratic tangents implement the weighted Cauchy–Schwarz estimates
without dividing by a random variable which might vanish. Only the
second moments of the numerator and denominator and their mixed moment
appear in the resulting bound.
-/

namespace SubGaussian.UnitLower

open MeasureTheory Real

private lemma one_row_cost {u b y l m : ℝ}
    (hu : 0 ≤ u) (hb : 0 < b) (hu' : u ≤ b*y) (hl : 0 < l) (hm : 0 ≤ m) :
    l*u^2 ≤ (1-Real.exp (-l*y)) *
      (l*u^2 + (1+l*m/2)⁻¹^2 * (u*b) + (l*m^2/2 * (1+l*m/2)⁻¹^2) * b^2) := by
  let s := 1+l*m/2
  let g := s⁻¹^2 * (u*b) + (l*m^2/2 * s⁻¹^2) * b^2
  have hs : 0 < s := by unfold s; positivity
  have hg : 0 ≤ g := by unfold g; positivity
  have he : 1 + l*u/b + (l*u/b)^2/2 ≤ Real.exp (l*y) :=
    (Real.quadratic_le_exp_of_nonneg (by positivity)).trans (Real.exp_le_exp.mpr
      ((div_le_iff₀ hb).mpr (by linarith only [mul_le_mul_of_nonneg_left hu' hl.le])))
  have ht : l*u^2 ≤ (l*u/b + (l*u/b)^2/2) * g := by
    have hid : (l*u/b + (l*u/b)^2/2) * g - l*u^2 =
        l^2 * u * (u-m*b)^2 / (2*b*s^2) := by
      unfold g
      field_simp
      unfold s
      ring
    exact sub_nonneg.mp (hid.symm ▸ (by positivity : 0 ≤ l^2 * u * (u-m*b)^2 / (2*b*s^2)))
  rw [add_assoc, neg_mul, Real.exp_neg]
  change _ ≤ (1 - (Real.exp (l*y))⁻¹) * (l*u^2 + g)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (l*y))
  rw [← mul_assoc (Real.exp _) (1 - _), mul_sub, mul_one, mul_inv_cancel₀ (Real.exp_pos _).ne']
  linarith only [ht, mul_le_mul_of_nonneg_right he hg]

private lemma exp_tangent {u b y l m t : ℝ}
    (hu : 0 ≤ u) (hb : 0 < b) (hy : 0 ≤ y) (hu' : u ≤ b*y)
    (hl : 0 < l) (hm : 0 ≤ m) (ht : 0 < t) :
    Real.exp (-l*y) ≤ 1 - (2*l/t)*u + (l/t^2) *
      (l*u^2 + (1+l*m/2)⁻¹^2 * (u*b) + (l*m^2/2 * (1+l*m/2)⁻¹^2) * b^2) := by
  let C := l*u^2 + (1+l*m/2)⁻¹^2 * (u*b) + (l*m^2/2 * (1+l*m/2)⁻¹^2) * b^2
  let p := Real.exp (-l*y)
  have hp : p ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hC : 0 ≤ C := by unfold C; positivity
  have h : l*u^2 ≤ (1-p)*C := one_row_cost hu hb hu' hl hm
  change p ≤ 1 - (2*l/t)*u + (l/t^2) * C
  field_simp
  rcases hp.eq_or_lt with he | he
  · rw [he] at h ⊢
    have hu₀ : u = 0 := by
      by_contra hn
      linarith only [h, mul_pos hl (sq_pos_of_ne_zero hn)]
    rw [hu₀]
    linarith only [mul_nonneg hl.le hC]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    linarith only [mul_le_mul_of_nonneg_left h hl.le, sq_nonneg ((1-p)*t-l*u)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The rational transform estimate, useful also for large Laplace parameters. -/
theorem transform {U B Y : Ω → ℝ} {l m h : ℝ}
    (hU : MemLp U 2 μ) (hB : MemLp B 2 μ) (hY : AEMeasurable Y μ)
    (hU₀ : ∀ ω, 0 ≤ U ω) (hB₀ : ∀ ω, 0 < B ω) (hY₀ : ∀ ω, 0 ≤ Y ω)
    (hcomp : ∀ ω, U ω ≤ B ω * Y ω)
    (hmean : (∫ ω, U ω ∂μ) = 1)
    (hsecond : (∫ ω, U ω^2 ∂μ) ≤ 1+2*h)
    (hcost : (∫ ω, U ω * B ω ∂μ) ≤ m)
    (hvar : (∫ ω, B ω^2 ∂μ) ≤ 1)
    (hh : 0 ≤ h) (hl : 0 < l) :
    Integrable (fun ω => Real.exp (-l*Y ω)) μ ∧
    (∫ ω, Real.exp (-l*Y ω) ∂μ) ≤ 1 - l / ((1+2*h)*l + m/(1+l*m/2)) := by
  have hm : 0 ≤ m := (integral_nonneg fun ω => mul_nonneg (hU₀ ω) (hB₀ ω).le).trans hcost
  let t := (1+2*h)*l + m/(1+l*m/2)
  let a := (1+l*m/2)⁻¹^2
  let b := l*m^2/2 * a
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have he : Integrable (fun ω => Real.exp (-l*Y ω)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hY.aestronglyMeasurable.const_mul _))
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (hY₀ ω)
  have hi := (hU.integrable (by norm_num)).const_mul (2*l/t)
  have hi₁ := hU.integrable_sq.const_mul l
  have hi₂ := (hU.integrable_mul hB).const_mul a
  have hi₃ := hB.integrable_sq.const_mul b
  have hc := ((hi₁.add hi₂).add hi₃).const_mul (l/t^2)
  have hr := integral_mono he (((integrable_const (1 : ℝ)).sub hi).add hc)
    (fun ω => exp_tangent (hU₀ ω) (hB₀ ω) (hY₀ ω) (hcomp ω) hl hm ht)
  rw [integral_add' ((integrable_const (1 : ℝ)).sub hi) hc, integral_sub' (integrable_const (1 : ℝ)) hi,
    integral_const_mul, integral_const_mul, integral_add' (hi₁.add hi₂) hi₃, integral_add' hi₁ hi₂,
    integral_const_mul, integral_const_mul, integral_const_mul, hmean] at hr
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, Pi.mul_apply] at hr
  refine ⟨he, hr.trans ?_⟩
  have heq : l*(1+2*h) + a*m + b = t := by
    unfold t b a
    field_simp
    ring
  have hle : l*(∫ ω, U ω^2 ∂μ) + a*(∫ ω, U ω * B ω ∂μ) + b*(∫ ω, B ω^2 ∂μ) ≤ t := by
    linarith only [heq, mul_le_mul_of_nonneg_left hsecond hl.le,
      mul_le_mul_of_nonneg_left hcost ha, mul_le_mul_of_nonneg_left hvar hb]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ l/t^2))).trans ?_
  change 1 - 2*l/t + l/t^2*t ≤ 1 - l/t
  field_simp
  linarith

/-- Convert the rational bound to an exponential using the diagonal Padé bound. -/
theorem transform_exp {l h m : ℝ} (hl : 0 < l) (hh : 0 ≤ h) (hm : 0 ≤ m) :
    1 - l / ((1+2*h)*l + m/(1+l*m/2)) ≤
      Real.exp (-l / ((1/2+2*h)*l + m/(1+l*m/2))) := by
  let d := (1/2+2*h)*l + m/(1+l*m/2)
  have hd : 0 < d := by unfold d; positivity
  have he : (1+2*h)*l + m/(1+l*m/2) = d + l/2 := by unfold d; ring
  rw [he, neg_div]
  refine le_trans ?_ (SingularValueBounds.KL.exp_neg_pade_lower (div_nonneg hl.le hd.le))
  apply le_of_eq
  change 1-l/(d+l/2) = (2-l/d)/(2+l/d)
  field_simp
  ring

end SubGaussian.UnitLower
