import MainTheoremStatement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Scalar estimates for the three-point examples

For nonzero mass `1/z` split equally between `±√z`, the MGF at `t` is
`1 + (cosh (t * √z) - 1) / z`. We use `z = 144` at proxy parameter `3.57`
and `z = 3` at parameter `1`.
-/

open Real
open scoped Nat

namespace SubGaussian.Optimality

private lemma exp_six_bound : exp 6 ≤ 403.44 := by
  rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
  exact le_trans (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 6) (by norm_num)

private lemma exp_quartic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ exp x := by
  simpa [Finset.sum_range_succ, Nat.factorial] using sum_le_exp_of_nonneg hx 5

/-- With `u = 12 |t|`, the target exponent is `a u²` for `a = 3.57² / 288`.
Multiplying the MGF inequality by `288 exp (6 - u)` and bounding `exp (-u)` by one
leaves this comparison. We need only a lower bound `x` on the shifted exponent
and an integer lower bound `n` on `u - 6`. -/
private lemma endpoint {u x : ℝ} (n : ℕ)
    (hu : 6 + n ≤ u) (hx : 0 ≤ x)
    (hq : x ≤ 6 + 0.044253125 * u ^ 2 - u)
    (h : 403.44 + 287 / 2.718 ^ n ≤ 288 * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) :
    exp 6 + 287 * exp (6 - u) ≤ 288 * exp (6 + 0.044253125 * u ^ 2 - u) := by
  have hn : exp (6 - u) ≤ 1 / 2.718 ^ n := by
    calc
      _ ≤ exp (-(n * (1 : ℝ))) := exp_le_exp.mpr (by linarith)
      _ = 1 / exp 1 ^ n := by rw [exp_neg, exp_nat_mul, one_div]
      _ ≤ _ := by
        have h1 : (2.718 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
        gcongr
  calc
    _ ≤ 403.44 + 287 / 2.718 ^ n := by
      apply add_le_add exp_six_bound
      simpa only [← mul_div_assoc, mul_one] using
        mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ 287 by norm_num)
    _ ≤ _ := h
    _ ≤ _ := by gcongr; exact (exp_quartic hx).trans (exp_le_exp.mpr hq)

private lemma large_argument {u : ℝ} (hu : 6 ≤ u) :
    1 + (cosh u - 1) / 144 ≤ exp (0.044253125 * u ^ 2) := by
  -- Use tangent lines at the three right endpoints, then the global minimum.
  have h : exp 6 + 287 * exp (6 - u) ≤ 288 * exp (6 + 0.044253125 * u ^ 2 - u) := by
    rcases le_total u 7 with h7 | h7
    · apply endpoint (x := 1) 0 (by norm_num; linarith) (by norm_num)
      · nlinarith [sq_nonneg (u - 7)]
      · norm_num
    rcases le_total u 9 with h9 | h9
    · apply endpoint (x := 0.58) 1 (by norm_num; linarith) (by norm_num)
      · nlinarith [sq_nonneg (u - 9)]
      · norm_num
    rcases le_total u 10 with h10 | h10
    · apply endpoint (x := 0.4) 3 (by norm_num; linarith) (by norm_num)
      · nlinarith [sq_nonneg (u - 10)]
      · norm_num
    apply endpoint (x := 0.3506) 4 (by norm_num; linarith) (by norm_num)
    · nlinarith [sq_nonneg (u - 160000 / 14161)]
    · norm_num
  rw [show (6 + 0.044253125 * u ^ 2 - u) = 6 - u + 0.044253125 * u ^ 2 by ring, exp_add,
      show exp 6 = exp (6 - u) * exp u by rw [← exp_add, sub_add_cancel]] at h
  have h' : exp u + 287 ≤ 288 * exp (0.044253125 * u ^ 2) := by
    apply le_of_mul_le_mul_left _ (exp_pos (6 - u))
    linarith
  rw [cosh_eq]
  linarith [exp_le_one_iff.mpr (show -u ≤ 0 by linarith)]

private lemma cosh_tail (u : ℝ) :
    HasSum (fun n : ℕ ↦ u ^ (2 * (n + 1)) / ↑(2 * (n + 1))!) (cosh u - 1) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (hasSum_cosh u)

private lemma small_argument {u : ℝ} (h₀ : 0 ≤ u) (hu : u ≤ 6) :
    1 + (cosh u - 1) / 144 ≤ exp (0.044253125 * u ^ 2) := by
  -- Compare (cosh u - 1) / u² term by term, clearing denominators to include u = 0.
  have h : 36 * (cosh u - 1) ≤ u ^ 2 * (cosh 6 - 1) := by
    refine hasSum_le (fun n ↦ ?_) ((cosh_tail u).mul_left 36) ((cosh_tail 6).mul_left (u ^ 2))
    simp only [← mul_div_assoc, Nat.mul_add, Nat.mul_one, pow_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := pow_le_pow_left₀ h₀ hu (2 * n)
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg u)]
  have hc : cosh 6 ≤ 203 := by
    rw [cosh_eq]
    linarith [exp_six_bound, exp_le_one_iff.mpr (show (-6 : ℝ) ≤ 0 by norm_num)]
  linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg u), sq_nonneg u,
    add_one_le_exp (0.044253125 * u ^ 2)]

/-- The three-point law supported on 0 and ±12 with total nonzero mass 1/144. -/
theorem general_mgf (t : ℝ) :
    1 + (cosh (t * √144) - 1) / 144 ≤ exp (3.57 ^ 2 * t ^ 2 / 2) := by
  rw [← cosh_abs, show 3.57 ^ 2 * t ^ 2 / 2 = 0.044253125 * |t * √144| ^ 2 by
    rw [sq_abs, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 144)]; ring]
  exact (le_total _ 6).elim (small_argument (abs_nonneg _)) large_argument

theorem log_three_halves : log (3 / 2) < 0.4055 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.4055) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_proxy : log 3.57 < 1.273 := by
  rw [log_lt_iff_lt_exp (by norm_num), show (1.273 : ℝ) = 1 + 0.273 by norm_num, exp_add]
  have h := mul_le_mul exp_one_gt_d9.le (exp_quartic (by norm_num : (0 : ℝ) ≤ 0.273))
    (by norm_num) (exp_pos 1).le
  exact lt_of_lt_of_le (by norm_num) h

/-- After removing the constant terms, the coefficient comparison for the unit MGF
reduces to `6^k k! ≤ 3 (2k)!` for positive `k`. -/
private lemma moment_coeff (n : ℕ) : 6 ^ (n + 1) * (n + 1)! ≤ 3 * (2 * (n + 1))! := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 by omega,
      Nat.factorial_succ (2 * (n + 1) + 1), Nat.factorial_succ (2 * (n + 1)),
      Nat.factorial_succ (n + 1), pow_succ]
    calc
      _ = 6 ^ (n + 1) * (n + 1)! * (6 * (n + 1 + 1)) := by ring
      _ ≤ 3 * (2 * (n + 1))! * ((2 * (n + 1) + 2) * (2 * (n + 1) + 1)) := by
        exact Nat.mul_le_mul ih (by nlinarith)
      _ = _ := by ring

private lemma exp_tail (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ↑(n + 1)!) (exp x - 1) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp x
  rw [← exp_eq_exp_ℝ] at hs
  simpa using (hasSum_nat_add_iff' 1).mpr hs

/-- The three-point law supported on 0 and ±√3 with total nonzero mass 1/3. -/
theorem unit_mgf (t : ℝ) :
    1 + (cosh (t * √3) - 1) / 3 ≤ exp (1 ^ 2 * t ^ 2 / 2) := by
  simp only [one_pow, one_mul]
  rw [add_comm, ← le_sub_iff_add_le]
  refine hasSum_le (fun n ↦ ?_) ((cosh_tail (t * √3)).div_const 3) (exp_tail (t ^ 2 / 2))
  rw [pow_mul, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      show t ^ 2 * 3 = (t ^ 2 / 2) * 6 by ring, mul_pow, div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_comm _ 3]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast moment_coeff n

end SubGaussian.Optimality
