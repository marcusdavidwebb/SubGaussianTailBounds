import SingularValueBounds.UnitLower.Correction

/-! # The large-trace refinement -/

namespace SubGaussian.UnitLower

open SingularValueBounds MeasureTheory

private theorem fluctuation {u d y b v y₀ z₀ d₀ A : ℝ}
    (hd : 0 < d) (hy : 0 ≤ y) (hy' : y ≤ d)
    (hb : 0 ≤ b) (he : d₀ = y₀+z₀) (ha : b*z₀=A) (hv : v = d-b*u) :
    d₀*(u*corrected b u d y) ≤ d₀*(u*v) + A*u^2 +
      b*(u^2*Real.sqrt ((y-y₀)^2+((d-y)-z₀)^2)) := by
  let W := Real.sqrt ((y-y₀)^2+((d-y)-z₀)^2)
  have hw : W^2 = (y-y₀)^2+((d-y)-z₀)^2 := Real.sq_sqrt (by positivity)
  have hcs : y*((d-y)-z₀) - (d-y)*(y-y₀) ≤ d*W := by
    apply le_of_sq_le_sq _ (mul_nonneg hd.le (Real.sqrt_nonneg _))
    rw [mul_pow, hw]
    linarith only [sq_nonneg (y*(y-y₀)+(d-y)*(d-y-z₀)),
      mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy'))
        (add_nonneg (sq_nonneg (y-y₀)) (sq_nonneg (d-y-z₀)))]
  rw [hv, ← ha, he, corrected]
  field_simp
  unfold W at hcs
  linarith only [mul_le_mul_of_nonneg_left hcs (mul_nonneg hb (sq_nonneg u))]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U D Y : Ω → ℝ} {b : ℝ}

namespace Row

/-- Control the ratio of the excess to the total without demanding a
lower bound on the random denominator uniform over all rows. -/
theorem mixed_large (h : Row μ U D Y b) {s x u L ρ y : ℝ}
    (hs : Shape s x u L b) (hρ : 20 ≤ ρ) (he : b*y=b*(ρ-u)-L)
    (h₂ : (∫ ω, U ω^2 ∂μ) ≤ 1+2*x^2)
    (h₄ : MemLp (fun ω => U ω^2) 2 μ)
    (h₄' : (∫ ω, (U ω^2)^2 ∂μ) ≤ 150/8+1050/8*x^2)
    (huv : (∫ ω, U ω*(D ω-b*U ω) ∂μ) ≤ ρ+x*Real.sqrt (1-x^2)-x^3)
    (hvar : (∫ ω, (Y ω-y)^2 ∂μ) +
      (∫ ω, (D ω-Y ω-(ρ+b-u-y))^2 ∂μ) ≤ 2*(L+b^2))
    [IsProbabilityMeasure μ] :
    (∫ ω, U ω*denom U D Y b ω ∂μ) ≤ ρ + (0.315+12/ρ) - slack (imbalance x) := by
  let d := ρ+b-u
  let A := L+b^2
  let W := fun ω => Real.sqrt ((Y ω-y)^2 + (D ω-Y ω-(d-y))^2)
  have hW (ω : Ω) : (W ω)^2 = (Y ω-y)^2 + (D ω-Y ω-(d-y))^2 :=
    Real.sq_sqrt (by positivity)
  have h₁ := (h.hy.sub (memLp_const y)).integrable_sq
  have h₃ := ((h.hd.sub h.hy).sub (memLp_const (d-y))).integrable_sq
  have hwi : MemLp W 2 μ := by
    have hw : AEMeasurable W μ := by
      have hm := h.hy.aemeasurable
      have hd := h.hd.aemeasurable
      unfold W
      fun_prop
    rw [memLp_two_iff_integrable_sq hw.aestronglyMeasurable]
    simp_rw [hW]
    exact h₁.add h₃
  have hwv : (∫ ω, (W ω)^2 ∂μ) ≤ 2*A := by
    simp_rw [hW]
    simp only [Pi.sub_apply] at h₁ h₃
    rw [integral_add h₁ h₃]
    exact hvar
  have ha := add_nonneg hs.L_nonneg (sq_nonneg b)
  have hb := hs.hb
  have hcost : b*(∫ ω, U ω^2*W ω ∂μ) ≤ 9.2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow]
    have hcs := integral_mul_sq_le h₄ hwi
    have hhi := hcs.trans (mul_le_mul h₄' hwv
      (integral_nonneg fun _ => sq_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hhi (sq_nonneg b)).trans
      (by unfold A; linarith only [hs.variance_scale.2])
  have he' : b*(d-y) = A := by unfold d A; linarith
  have h₅ := (h.hu.integrable_mul h.mem).const_mul d
  have h₆ := (h.hu.integrable_mul (h.hd.sub (h.hu.const_mul b))).const_mul d
  have h₇ := h.hu.integrable_sq.const_mul A
  have h₈ := (h₄.integrable_mul hwi).const_mul b
  have hbound := integral_mono h₅ ((h₆.add h₇).add h₈) (fun ω =>
    fluctuation (u := U ω) (y₀ := y) (h.d_pos ω) (h.hy₀ ω).le
      (by linarith only [h.hsize ω, mul_nonneg hb (h.hu₀ ω)]) hb
      (show d = y+(d-y) by ring) he' rfl)
  rw [integral_const_mul, integral_add' (h₆.add h₇) h₈,
    integral_add' h₆ h₇, integral_const_mul, integral_const_mul, integral_const_mul] at hbound
  simp only [Pi.mul_apply, Pi.sub_apply] at hbound
  have hρ' : 0 < ρ := by linarith
  have hd : ρ-1 ≤ d := by unfold d; linarith [hs.u_le]
  have hd' : 0 < d := by linarith
  have hsmall : 11.2 ≤ d*(12/ρ) := by
    rw [← mul_div_assoc, le_div_iff₀ hρ']
    linarith
  have hscaled : A*(∫ ω, U ω^2 ∂μ) ≤ 2 :=
    (mul_le_mul_of_nonneg_left h₂ ha).trans (by linarith only [hs.variance_scale.1])
  apply le_of_mul_le_mul_left _ hd'
  linarith only [hbound, hcost, hscaled, hsmall, mul_le_mul_of_nonneg_left huv hd'.le,
    mul_le_mul_of_nonneg_left hs.centred_cost hd'.le]

end Row
end SubGaussian.UnitLower
