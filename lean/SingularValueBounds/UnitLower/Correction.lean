import SingularValueBounds.UnitLower.Denominator
import SingularValueBounds.UnitLower.Mixed
import SingularValueBounds.UnitLower.Uniform

/-!
# Paying for the correction in expectation

Two estimates use it differently. A quadratic tangent bounds the mixed
moment via the mean of the remainder. At large trace, Cauchy–Schwarz
instead controls the fluctuations of the remainder and excess.
-/

namespace SubGaussian.UnitLower

open SingularValueBounds MeasureTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U D Y : Ω → ℝ} {b : ℝ}

structure Row (μ : Measure Ω) (U D Y : Ω → ℝ) (b : ℝ) : Prop where
  hu : MemLp U 2 μ
  hd : MemLp D 2 μ
  hy : MemLp Y 2 μ
  hu₀ : ∀ ω, 0 ≤ U ω
  hy₀ : ∀ ω, 0 < Y ω
  hsize : ∀ ω, Y ω+b*U ω ≤ D ω
  hb : 0 ≤ b

def denom (U D Y : Ω → ℝ) (b : ℝ) (ω : Ω) : ℝ := corrected b (U ω) (D ω) (Y ω)

private lemma correction_tangent {u d y b r : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hy : 0 ≤ y) :
    u*corrected b u d y ≤ (1-2*b*r)*(u*d) + (2*b*r)*(u*(d-y)) + (b*r^2)*(d*y) := by
  unfold corrected
  field_simp
  linarith only [mul_nonneg (mul_nonneg hb hy) (sq_nonneg (u-r*d))]

namespace Row

variable (h : Row μ U D Y b) {s x u L ρ y : ℝ}

include h

omit [IsProbabilityMeasure μ] in
lemma d_pos (ω : Ω) : 0 < D ω :=
  (add_pos_of_pos_of_nonneg (h.hy₀ ω) (mul_nonneg h.hb (h.hu₀ ω))).trans_le (h.hsize ω)

omit [IsProbabilityMeasure μ] in
lemma bounds (ω : Ω) :
    0 < denom U D Y b ω ∧ denom U D Y b ω ≤ D ω ∧
    (denom U D Y b ω)^2 ≤ D ω ^ 2 - 7/4*b*U ω*Y ω :=
  corrected_bounds h.hb (h.hu₀ ω) (h.hy₀ ω) (h.hsize ω)

omit [IsProbabilityMeasure μ] in
lemma mem : MemLp (denom U D Y b) 2 μ := by
  have ha := h.hu.aemeasurable
  have hd := h.hd.aemeasurable
  have hy := h.hy.aemeasurable
  refine h.hd.mono' (hd.sub (((ha.const_mul b).mul hy).div hd)).aestronglyMeasurable ?_
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_pos (h.bounds ω).1]
  exact (h.bounds ω).2.1

omit [IsProbabilityMeasure μ] in
lemma mixed_le :
    (∫ ω, U ω*denom U D Y b ω ∂μ) ≤ ∫ ω, U ω*D ω ∂μ :=
  integral_mono (h.hu.integrable_mul h.mem) (h.hu.integrable_mul h.hd)
    fun ω => mul_le_mul_of_nonneg_left (h.bounds ω).2.1 (h.hu₀ ω)

omit [IsProbabilityMeasure μ] in
lemma second_le :
    (∫ ω, denom U D Y b ω ^ 2 ∂μ) ≤ ∫ ω, D ω ^ 2 ∂μ :=
  integral_mono h.mem.integrable_sq h.hd.integrable_sq fun ω =>
    pow_le_pow_left₀ (h.bounds ω).1.le (h.bounds ω).2.1 2

omit [IsProbabilityMeasure μ] in
lemma second_corrected :
    (∫ ω, denom U D Y b ω ^ 2 ∂μ) ≤
      (∫ ω, D ω ^ 2 ∂μ) - 7/4*b*(∫ ω, U ω*Y ω ∂μ) := by
  have hi := (h.hu.integrable_mul h.hy).const_mul (7/4*b)
  have ht := integral_mono h.mem.integrable_sq (h.hd.integrable_sq.sub hi)
    (fun ω => by simpa only [Pi.sub_apply, Pi.mul_apply, mul_assoc] using (h.bounds ω).2.2)
  rw [integral_sub' h.hd.integrable_sq hi, integral_const_mul] at ht
  exact ht

omit [IsProbabilityMeasure μ] in
private lemma tangent_integral {k H : ℝ} (hH : 0 < H) (hy : 0 < y) (hk : 2*b*y ≤ H)
    (hud : (∫ ω, U ω*D ω ∂μ) ≤ k) (huz : (∫ ω, U ω*(D ω-Y ω) ∂μ) ≤ k-y)
    (hdy : (∫ ω, D ω*Y ω ∂μ) ≤ H) :
    (∫ ω, U ω*denom U D Y b ω ∂μ) ≤ k-b*y^2/H := by
  let r := y/H
  have hb := h.hb
  have hr : 0 ≤ r := by unfold r; positivity
  have hp : 0 ≤ 1-2*b*r := by
    unfold r
    rw [sub_nonneg, ← mul_div_assoc, div_le_one hH]
    exact hk
  have h₁ := (h.hu.integrable_mul h.hd).const_mul (1-2*b*r)
  have h₂ := (h.hu.integrable_mul (h.hd.sub h.hy)).const_mul (2*b*r)
  have h₃ := (h.hd.integrable_mul h.hy).const_mul (b*r^2)
  have hi := integral_mono (h.hu.integrable_mul h.mem) ((h₁.add h₂).add h₃)
    (fun ω => correction_tangent (r := r) (u := U ω) hb (h.d_pos ω) (h.hy₀ ω).le)
  rw [integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul] at hi
  refine hi.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hud hp)
    (mul_le_mul_of_nonneg_left huz (by positivity))) (mul_le_mul_of_nonneg_left hdy
      (by positivity))).trans_eq ?_)
  unfold r
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
theorem mixed_short (hs : Shape s x u L b) (hρ : 0 < ρ)
    (hy : 0 < y) (he : b*y = b*(ρ-u)-L)
    (hud : (∫ ω, U ω*D ω ∂μ) ≤ ρ+b+mixedCost x b)
    (huz : (∫ ω, U ω*(D ω-Y ω) ∂μ) ≤ ρ+b+mixedCost x b-y)
    (hdy : (∫ ω, D ω*Y ω ∂μ) ≤ y*(ρ+b-u)+joint L b) :
    (∫ ω, U ω*denom U D Y b ω ∂μ) ≤
      ρ + halfRoot*(retained x - imbalance x^2) + 1.1*retained x/ρ := by
  rcases h.hb.eq_or_lt with hb | hb
  · linarith only [h.mixed_le, hud, hb, hs.cost_bound,
      mul_nonneg halfRoot_nonneg hs.R_nonneg,
      div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.1) hs.p_pos.le) hρ.le]
  have hH : 2*b*y ≤ y*(ρ+b-u)+joint L b := by
    have h' : 2*b ≤ ρ+b-u := by
      apply le_of_mul_le_mul_left _ hb
      linarith only [he, hs.hL₀, mul_pos hb hy]
    linarith only [mul_le_mul_of_nonneg_left h' hy.le, hs.joint_nonneg]
  exact hs.corrected_mixed hρ hy he hb
    (h.tangent_integral ((by positivity : 0 < 2*b*y).trans_le hH) hy hH hud huz hdy)

end Row
end
end SubGaussian.UnitLower
