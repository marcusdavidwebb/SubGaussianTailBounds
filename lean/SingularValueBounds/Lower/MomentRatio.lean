import SingularValueBounds.Lower.Higher

/-!
# Using the second power sum in a Gaussian moment ratio

Bounding every coefficient by its maximum discards a nonnegative
correction. The Gaussian recurrence gives a lower bound for that
correction from the preceding moment, at each order.
-/

namespace SingularValueBounds.KL.GaussianPower
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] {d : ι → ℝ}

lemma moment_nonneg (hd : ∀ i, 0 ≤ d i) (k : ℕ) : 0 ≤ moment d k := by
  rw [moment_eq]
  exact MeasureTheory.integral_nonneg fun g => pow_nonneg (form_nonneg hd g) _

lemma term_lower (hd : ∀ i, 0 ≤ d i) (k : ℕ) (i : ι) :
    d i * moment d k ≤ term d i k := by
  cases k with
  | zero => rw [term_zero, moment_zero, mul_one]
  | succ k =>
    rw [term_succ]
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (hd i)) (by positivity)) (term_nonneg hd k i))

lemma corrected_step (hd : ∀ i, 0 ≤ d i) {D : ℝ} (hm : ∀ i, d i ≤ D) (k : ℕ) :
    moment d (k+2) ≤ ((∑ i, d i) + 2*(k+1:ℝ)*D)*moment d (k+1) -
      2*(k+1:ℝ)*(D*(∑ i, d i) - ∑ i, d i^2)*moment d k := by
  have h (i) : term d i (k+1) ≤ d i * moment d (k+1) +
      2*(k+1:ℝ)*D * term d i k - 2*(k+1:ℝ)*(D*d i-d i^2)*moment d k := by
    rw [term_succ]
    have hz := mul_nonneg (show 0 ≤ 2*(k+1:ℝ) by positivity)
      (mul_nonneg (sub_nonneg.mpr (hm i)) (sub_nonneg.mpr (term_lower hd k i)))
    linarith only [hz]
  have hl := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
    ← sum_mul, ← mul_sum, sum_sub_distrib, ← mul_sum, ← moment_succ, ← moment_succ] at hl
  rw [add_mul]
  exact hl

/-- A single rational ratio step. Use c = 0 when the trace enclosure
does not yield a positive improvement. -/
theorem ratio_step (hd : ∀ i, 0 ≤ d i) {a D c r r' : ℝ}
    (ha : ∑ i, d i ≤ a) (hm : ∀ i, d i ≤ D)
    (hc0 : 0 ≤ c) (hc : c ≤ D*(∑ i, d i) - ∑ i, d i^2)
    {k : ℕ} (hr : 0 < r) (hprev : moment d (k+1) ≤ r*moment d k)
    (hnext : (a+2*(k+1:ℝ)*D-r')*r ≤ 2*(k+1:ℝ)*c) :
    moment d (k+2) ≤ r'*moment d (k+1) := by
  have h1 := mul_le_mul_of_nonneg_right ha (moment_nonneg hd (k+1))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(k+1:ℝ) by positivity)) (moment_nonneg hd k)
  have h3 : (a+2*(k+1:ℝ)*D-r') * moment d (k+1) ≤ 2*(k+1:ℝ)*c * moment d k := by
    apply (mul_le_mul_iff_left₀ hr).mp
    have h4 := mul_le_mul_of_nonneg_right hnext (moment_nonneg hd (k+1))
    have h5 := mul_le_mul_of_nonneg_left hprev (show 0 ≤ 2*(k+1:ℝ)*c by positivity)
    linarith only [h4,h5]
  linarith only [h1,h2,h3,corrected_step hd hm k]

end
end SingularValueBounds.KL.GaussianPower
