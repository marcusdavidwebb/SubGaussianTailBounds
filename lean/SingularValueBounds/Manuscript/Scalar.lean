import SingularValueBounds.Manuscript.Scale

/-!
# §3.1. Centred sub-exponential variables

The dependence in Jeong–Li–Plan–Yılmaz (2022), (2.4) and Remark 2.2,
via a direct truncation of the exponential remainder. We use `L = log (e K)`
so that no separate small-K argument is needed.
-/

open MeasureTheory Real

noncomputable section
namespace SubGaussian.Manuscript

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {K L C C₀ t : ℝ}

/-- The threshold in Lemma 3.1 depends only on the scale coefficient. -/
def centeredThreshold (C : ℝ) := 32 * C + 128 * C ^ 2

theorem scalar_log_ge_one (hK : 1 ≤ K) (hL : L = log (exp 1 * K)) : 1 ≤ L := by
  rw [hL, log_mul (exp_pos _).ne' (by linarith : K ≠ 0), log_exp]
  exact le_add_of_nonneg_right (log_nonneg hK)

private theorem scalar_remainder (z : ℝ) :
    exp z - 1 - z ≤ 2 * z ^ 2 * exp |z| := by
  have he := add_one_le_exp |z|
  have hp := abs_nonneg z
  rcases le_or_gt |z| 1 with h | h
  · refine ((le_abs_self _).trans (abs_exp_sub_one_sub_id_le h)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ exp |z| by linarith) (sq_nonneg z),
      sq_nonneg z]
  · have hs : 1 ≤ z ^ 2 := by nlinarith [sq_abs z]
    linarith [exp_le_exp.mpr (le_abs_self z), neg_le_abs z,
      mul_le_mul_of_nonneg_right hs (exp_pos |z|).le]

/-- Above the cutoff, a quarter of the exponential absorbs the square
and half of it supplies the factor `exp (-2 * L)`. -/
private theorem scalar_remainder_large {x M : ℝ} (hx : 0 ≤ x) (hM : 0 < M)
    (hlarge : 8 * M * L ≤ x) (ht : |t| ≤ 1 / (4 * M)) :
    2 * x ^ 2 * exp (|t| * x) ≤ 64 * M ^ 2 * exp (-2 * L) * exp (x / M) := by
  have hs : x ^ 2 ≤ 32 * M ^ 2 * exp (x / (4 * M)) := by
    have he := scalar_sq_exp (show 0 ≤ x / (4 * M) by positivity)
    rw [div_pow, div_le_iff₀ (by positivity)] at he
    linarith
  have he : x / (4 * M) + |t| * x ≤ -2 * L + x / M := by
    have ha : |t| * x ≤ x / (4 * M) :=
      (mul_le_mul_of_nonneg_right ht hx).trans_eq (by ring)
    have hb : 8 * L ≤ x / M := (le_div_iff₀ hM).mpr (by linarith)
    rw [show x / (4 * M) = (x / M) / 4 by ring] at ha ⊢
    linarith [div_nonneg hx hM.le]
  calc
    _ ≤ 2 * (32 * M ^ 2 * exp (x / (4 * M))) * exp (|t| * x) := by gcongr
    _ = 64 * M ^ 2 * exp (x / (4 * M) + |t| * x) := by rw [exp_add]; ring
    _ ≤ 64 * M ^ 2 * exp (-2 * L + x / M) := by gcongr
    _ = _ := by rw [exp_add]; ring

private theorem scalar_majorant {M : ℝ} (hM : 0 < M) (hl : 1 ≤ L)
    (ht : |t| * (8 * M * L) ≤ 1) (y : ℝ) :
    exp (t * y) ≤ (1 + t * y) + t ^ 2 * ((8 * M * L) * |y| +
      (64 * M ^ 2 * exp (-2 * L)) * exp (|y| / M)) := by
  have hL : 0 < L := by linarith
  by_cases hy : |y| ≤ 8 * M * L
  · have hz : |t * y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hy (abs_nonneg t)).trans ht
    have hsmall := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hz)
    have hs : y ^ 2 ≤ 8 * M * L * |y| := by
      simpa [← sq] using mul_le_mul_of_nonneg_right hy (abs_nonneg y)
    linarith only [hsmall, mul_le_mul_of_nonneg_left hs (sq_nonneg t),
      show 0 ≤ t ^ 2 * ((64 * M ^ 2 * exp (-2 * L)) * exp (|y| / M)) by positivity]
  · have hq : |t| ≤ 1 / (4 * M) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (by nlinarith : 4 * M ≤ 8 * M * L)
        (abs_nonneg t)).trans ht
    have hlarge := scalar_remainder_large (abs_nonneg y) hM (le_of_not_ge hy) hq
    rw [sq_abs] at hlarge
    have hz := scalar_remainder (t * y)
    rw [abs_mul] at hz
    linarith only [hz, mul_le_mul_of_nonneg_left hlarge (sq_nonneg t),
      show 0 ≤ t ^ 2 * (8 * M * L * |y|) by positivity]

/-- The logarithmic cutoff cancels a square of K in the far tail. -/
private theorem scalar_cost (hK : 1 ≤ K) (hL : L = log (exp 1 * K))
    (hC : centeredThreshold C ≤ C₀) :
    (8 * (C * K ^ 2) * L) * 4 + (64 * (C * K ^ 2) ^ 2 * exp (-2 * L)) * 2 ≤
      C₀ * K ^ 2 * L := by
  have hk : 0 < K := by linarith
  have hl := scalar_log_ge_one hK hL
  have hlog : L = 1 + log K := by rw [hL, log_mul (exp_pos _).ne' hk.ne', log_exp]
  have he : K ^ 2 * exp (-2 * L) ≤ L := by
    have heq : K ^ 2 = exp (log K + log K) := by rw [exp_add, exp_log hk, sq]
    rw [heq, ← exp_add]
    exact (exp_le_one_iff.mpr (by linarith)).trans hl
  unfold centeredThreshold at hC
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 128 * C ^ 2 * K ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hC (show 0 ≤ K ^ 2 * L by positivity)]

/-- Lemma 3.1, in both exponential and logarithmic forms. -/
theorem centered_scalar_mgf {Y : Ω → ℝ} (hK : 1 ≤ K) (hL : L = log (exp 1 * K))
    (hc : 0 < C) (hC : centeredThreshold C ≤ C₀) (hY : PsiScale μ Y (C * K ^ 2))
    (hmean : (∫ ω, Y ω ∂μ) = 0) (habs : (∫ ω, |Y ω| ∂μ) ≤ 4)
    (ht : |t| ≤ 1 / (C₀ * K ^ 2 * L)) :
    Integrable (fun ω => exp (t * Y ω)) μ ∧
      (∫ ω, exp (t * Y ω) ∂μ) ≤ exp (C₀ * K ^ 2 * L * t ^ 2) ∧
      log (∫ ω, exp (t * Y ω) ∂μ) ≤ C₀ * K ^ 2 * L * t ^ 2 := by
  let M := C * K ^ 2
  let T := 8 * M * L
  let B := 64 * M ^ 2 * exp (-2 * L)
  have hl := scalar_log_ge_one hK hL
  have hM : 0 < M := hY.pos
  have hT : 0 < T := by unfold T; positivity
  have hB : 0 < B := by unfold B; positivity
  have hle : T ≤ C₀ * K ^ 2 * L := by
    have hcc : 8 * C ≤ C₀ := by unfold centeredThreshold at hC; nlinarith
    unfold T M
    rw [← mul_assoc 8 C]
    gcongr
  have ht' : |t| * T ≤ 1 :=
    (mul_le_mul_of_nonneg_left hle (abs_nonneg t)).trans
      ((le_div_iff₀ (hT.trans_le hle)).mp ht)
  have hi := hY.integrable
  have hj := (integrable_const (μ := μ) (1 : ℝ)).add (hi.const_mul t)
  have ha := hi.abs.const_mul T
  have hb := hY.integ.const_mul B
  have hdom := hj.add ((ha.add hb).const_mul (t ^ 2))
  have hu : (∫ ω, (1 + t * Y ω) + t ^ 2 *
      (T * |Y ω| + B * exp (|Y ω| / M)) ∂μ) ≤ exp (C₀ * K ^ 2 * L * t ^ 2) := by
    erw [integral_add hj ((ha.add hb).const_mul (t ^ 2)), integral_const_mul,
      integral_add ha hb, integral_const_mul, integral_const_mul,
      integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, hmean]
    simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
    have hcost : T * (∫ ω, |Y ω| ∂μ) + B * (∫ ω, exp (|Y ω| / M) ∂μ) ≤ C₀ * K ^ 2 * L :=
      (add_le_add (mul_le_mul_of_nonneg_left habs hT.le)
        (mul_le_mul_of_nonneg_left hY.bound hB.le)).trans (scalar_cost hK hL hC)
    linarith only [mul_le_mul_of_nonneg_left hcost (sq_nonneg t),
      add_one_le_exp (C₀ * K ^ 2 * L * t ^ 2)]
  obtain ⟨he, hr⟩ := scalarExp_le (hY.meas.const_mul t) hdom
    (fun ω => scalar_majorant hM hl ht' (Y ω)) hu
  exact ⟨he, hr, (log_le_iff_le_exp (ProbabilityTheory.mgf_pos he)).mpr hr⟩

end SubGaussian.Manuscript
