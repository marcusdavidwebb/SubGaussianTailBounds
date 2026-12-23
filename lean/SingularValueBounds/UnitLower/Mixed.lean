import SingularValueBounds.UnitLower.Rational
import SingularValueBounds.UnitLower.ScalarShape

/-! # The mixed moment correction and its spectral envelope -/

namespace SubGaussian.UnitLower

noncomputable section

def joint (L b : ℝ) : ℝ :=
  (L-b^2) + Real.sqrt (L+b^2)*Real.sqrt (L-b^2)

namespace Shape

variable {s x u L b : ℝ} (h : Shape s x u L b)

include h

lemma joint_nonneg : 0 ≤ joint L b :=
  add_nonneg (sub_nonneg.mpr h.hL₀) (by positivity)

lemma scaled_A : L+b^2 ≤ retained x * (1+(1-x^2-b^2)/3) := by
  rcases le_total x halfRoot with hx | hx
  · simpa only [retained, h.small hx, zero_div, sub_zero, one_mul] using h.total
  have h₁ : L+b^2 ≤ retained x := by
    rw [retained, large hx]
    linarith only [h.A_bounds.2, halfRoot_sq, pow_le_pow_left₀ halfRoot_nonneg hx 2]
  exact h₁.trans (le_mul_of_one_le_right h.p_pos.le (by linarith [h.R_nonneg]))

lemma scaled_C : L+b*u ≤ retained x * (1+(1-x^2-b^2)/6) := by
  rcases le_total x halfRoot with hx | hx
  · simp only [retained, h.small hx, zero_div, sub_zero, one_mul]
    linarith only [sq_nonneg (b-u), h.total, h.L_le, pow_le_pow_left₀ h.hu h.hux 2]
  have h₁ : L+b*u ≤ retained x := by
    rw [retained, large hx]
    linarith only [sq_nonneg (b-u), h.R_nonneg, h.L_le, pow_le_pow_left₀ h.hu h.hux 2]
  exact h₁.trans (le_mul_of_one_le_right h.p_pos.le (by linarith [h.R_nonneg]))

lemma scaled_b : b^2 ≤ (retained x)^2 * (1/2-(1-x^2-b^2)/3) := by
  rcases le_total x halfRoot with hx | hx
  · simp only [retained, h.small hx, zero_div, sub_zero, one_pow, one_mul]
    linarith only [h.hbx]
  have ht : 0 ≤ 1/2-(1-x^2-b^2)/3 := by nlinarith [sq_nonneg x, sq_nonneg b]
  have hq := h.q_bounds.2
  rw [large hx] at hq
  rw [retained, large hx]
  linarith only [mul_nonneg (sq_nonneg (2*x^2-1)) ht,
    mul_nonneg (by linarith only [halfRoot_sq, pow_le_pow_left₀ halfRoot_nonneg hx 2] :
      0 ≤ x^2-1/2) h.R_nonneg, h.R_nonneg]

lemma scaled_W :
    b^2*joint L b ≤ (retained x)^2*(0.65*Real.sqrt (1-x^2-b^2)) := by
  let R := 1-x^2-b^2
  let r := Real.sqrt R
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = R := Real.sq_sqrt h.R_nonneg
  have hs : Real.sqrt (L+b^2) ≤ 1+R/6 :=
    (Real.sqrt_le_iff.mpr ⟨by linarith [show 0 ≤ R from h.R_nonneg],
      by nlinarith only [show L+b^2 ≤ 1+R/3 from h.total, sq_nonneg R]⟩)
  have hJ : joint L b ≤ r^2 + (1+r^2/6)*r := by
    rw [he]
    exact add_le_add (by unfold R; linarith only [h.L_le])
      (mul_le_mul hs (Real.sqrt_le_sqrt (by unfold R; linarith only [h.L_le]))
        (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hs))
  have hc : (1/2-r^2/3)*(r^2 + (1+r^2/6)*r) ≤ 0.65*r := by
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg (r-1/2)) hr)
      (show 0 ≤ r/3+7/12 by positivity), show 0 ≤ r^5 by positivity, hr]
  have hb : b^2 ≤ (retained x)^2 * (1/2-r^2/3) := by rw [he]; exact h.scaled_b
  exact (mul_le_mul hb hJ h.joint_nonneg ((sq_nonneg _).trans hb)).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc (sq_nonneg _))

lemma corrected_mixed {ρ y E : ℝ} (hρ : 0 < ρ) (hy : 0 < y)
    (he : b*y = b*(ρ-u) - L)
    (hb : 0 < b)
    (hE : E ≤ ρ+b+mixedCost x b -
      b*y^2 / (y*(ρ+b-u)+joint L b)) :
    E ≤ ρ + halfRoot*(retained x - imbalance x^2) + 1.1*retained x/ρ := by
  let H := y*(ρ+b-u)+joint L b
  have ht : 0 < ρ+b-u := by
    apply pos_of_mul_pos_right _ hb.le
    linarith only [he, mul_pos hb hy, h.L_nonneg, sq_nonneg b]
  have hH : 0 < H := add_pos_of_pos_of_nonneg (mul_pos hy ht) h.joint_nonneg
  have hc : b*ρ ≤ b*y + retained x * (1+(1-x^2-b^2)/6) := by
    linarith only [he, h.scaled_C]
  have hd : b^2*H ≤ (b*y)^2 + retained x*(1+(1-x^2-b^2)/3)*b*y +
      (retained x)^2*(0.65*Real.sqrt (1-x^2-b^2)) := by
    unfold H
    linarith only [h.scaled_W, mul_le_mul_of_nonneg_right h.scaled_A (mul_pos hb hy).le,
      congrArg (fun z => z*b*y) he]
  have hf := mixed_fraction h.R_nonneg hb hy hρ h.p_pos hH hc hd
  rw [mul_sub, mul_sub, ← mul_div_assoc] at hf
  unfold H at hf
  linarith only [hE, hf, h.cost_bound, mul_le_mul_of_nonneg_right h.b_le h.R_nonneg]

end Shape
end
end SubGaussian.UnitLower
