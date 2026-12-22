import SingularValueBounds.UnitLower.Laplace

/-!
# An algebraic rate for large displacements

The Padé approximation to the negative exponential suffices at the
published slope. In particular, no numerical logarithm bound is needed
at the rank-loss endpoint.
-/

namespace SubGaussian.UnitLower

private lemma gain_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    0.4+0.15*min (1/2) (1-r) ≤ 1/2-r/(2*(16-12*r+r^2)) := by
  have hd : 0 < 2*(16-12*r+r^2) := by nlinarith
  rw [le_sub_comm, div_le_iff₀ hd]
  rcases le_total r (1/2) with h | h
  · rw [min_eq_left (by linarith)]
    linarith only [h, sq_nonneg r]
  · rw [min_eq_right (by linarith)]
    have h₁ : 0 ≤ 0.1-0.15*(1-r) := by linarith
    linarith only [mul_nonneg (sq_nonneg (1-r)) h₁,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr'.le)]

private lemma required_rate {r z : ℝ} (hr' : r < 1) (hz : 0 ≤ z)
    (hle : z ≤ r+0.087*min r (1-r)) :
    0.3986*z^2 ≤ r^2*(0.4+0.15*min (1/2) (1-r)) := by
  rcases le_total r (1/2) with h | h
  · rw [min_eq_left (by linarith)] at hle ⊢
    linarith only [pow_le_pow_left₀ hz hle 2, sq_nonneg r]
  rw [min_eq_right (by linarith)] at hle ⊢
  have h₁ : z ≤ r*(1+0.174*(1-r)) := by
    linarith only [hle, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr'.le)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz h₁ 2) (by norm_num : (0 : ℝ) ≤ 0.3986)).trans ?_
  rw [mul_pow, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr'.le), hr']

noncomputable def rowRate (l : ℝ) := -l / ((1/2+2)*l + 1/(1+l*1/2))

lemma rate_of_rational {l : ℝ} (hl : 0 < l) :
    1-l/(3*l+1/(1+l/2)) ≤ Real.exp (rowRate l) := by
  simpa only [rowRate, mul_one, show (1:ℝ)+2=3 by norm_num] using transform_exp hl (show (0 : ℝ) ≤ 1 by norm_num) zero_le_one

lemma rate_comparison {M X z : ℝ} (hM : 0 < M) (hX : 0 < X) (hXM : X < M)
    (hz : 0 ≤ z) (hle : z ≤ M-X+0.087*min (M-X) X) :
    let l := (M-X)/(2*X)
    l*X^2 + M^2*rowRate l ≤ -0.3986*z^2 := by
  intro l
  let r := (M-X)/M
  have hr : 0 < r := div_pos (sub_pos.mpr hXM) hM
  have hr' : r < 1 := (div_lt_one hM).mpr (by linarith)
  have hx : X/M = 1-r := by unfold r; field_simp; ring
  have hn : z/M ≤ r+0.087*min r (1-r) := by
    rw [← hx, show r = (M-X)/M from rfl, min_div_div_right hM.le,
      ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hle hM.le
  have ht := (required_rate hr' (div_nonneg hz hM.le) hn).trans
    (mul_le_mul_of_nonneg_left (gain_bound hr hr') (sq_nonneg _))
  have hl : l = r/(2*(1-r)) := by rw [← hx]; unfold r l; field_simp
  have hr₀ : 0 < 1-r := sub_pos.mpr hr'
  have hd : 0 < 16-12*r+r^2 := by nlinarith
  have he : -(l*(X/M)^2 + rowRate l) = r^2*(1/2-r/(2*(16-12*r+r^2))) := by
    rw [hx, hl, rowRate]
    field_simp
    ring_nf
    have hd' : 0 < 16-r*12+r^2 := by linarith
    field_simp
    ring
  rw [← he] at ht
  field_simp at ht
  linarith

end SubGaussian.UnitLower
