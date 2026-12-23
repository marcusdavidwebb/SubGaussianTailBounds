import MainTheoremStatement

/-! A tail estimate for a column with finitely many possible lengths bounds its
exponential square moment. For the sparse law with z = 144 the moment grows
strictly faster, even after paying for every possible length. -/

open MeasureTheory Real Finset
namespace SubGaussian.Optimality

private theorem moment_gap :
    0.000010007148 < log (1 + (exp (144 * 0.00001) - 1) / 144) := by
  have h := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 144 * 0.00001 by norm_num)
  refine lt_of_lt_of_le ?_ (log_le_log (by norm_num : (0 : ℝ) < 1 + 0.0000100072) (by linarith))
  exact lt_of_lt_of_le (by norm_num) (le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.0000100072))

/-- The slack between the two quadratic rates absorbs any fixed shift and
the logarithm of the support size. -/
private theorem large_square (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : ℕ, 1 ≤ N ∧
      ((N : ℝ) ^ 2 + 1) * exp (0.000010007145 * (N + C) ^ 2) <
        (1 + (exp (144 * 0.00001) - 1) / 144) ^ (N ^ 2) := by
  let p : ℝ := 0.000010007145
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 + 2 * p * C + p * C ^ 2) / 0.000000000003)
  have hp : 0 < p := by unfold p; norm_num
  have hn : 0 < (N : ℝ) := lt_trans (by positivity) hN
  have hn' : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hn.ne')
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hn'
  refine ⟨N, hn', ?_⟩
  have hlog : log ((N : ℝ) ^ 2 + 1) ≤ 2 * N := by
    calc
      _ ≤ log (((N : ℝ) + 1) ^ 2) := log_le_log (by positivity) (by nlinarith)
      _ ≤ 2 * N := by
        rw [log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ) + 1)]
  have hpos : 0 < 1 + (exp (144 * 0.00001) - 1) / 144 := by
    linarith [exp_pos (144 * 0.00001)]
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow]
  push_cast
  have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by norm_num)).mp hN) hn
  have h₂ := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ p * C ^ 2 by positivity)
  have h₃ := mul_lt_mul_of_pos_left moment_gap (show 0 < (N : ℝ) ^ 2 by positivity)
  unfold p at h₁ h₂
  linarith only [hlog, h₁, h₂, h₃]

/-- Complete the square for a single atom. The slope 5.9745 bounds
1.11 K √L at the chosen proxy. -/
private theorem atom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (R : Ω → ℝ) (A r : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (tail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | R ω ≥ A + 5.9745 * t} ≤ exp (-(t ^ 2) / 2)) :
    μ.real {ω | R ω = r} * exp (0.00001 * r ^ 2) ≤ exp (0.000010007145 * A ^ 2) := by
  rcases le_total r A with h | h
  · refine (mul_le_of_le_one_left (exp_pos _).le measureReal_le_one).trans (exp_le_exp.mpr ?_)
    nlinarith [sq_le_sq₀ hr hA |>.mpr h]
  let t := (r - A) / 5.9745
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) (by norm_num)
  have he : A + 5.9745 * t = r := by unfold t; ring
  have hprob : μ.real {ω | R ω = r} ≤ exp (-(t ^ 2) / 2) := by
    apply le_trans (measureReal_mono ?_) (tail t ht)
    intro ω hω
    change A + 5.9745 * t ≤ R ω
    exact he.le.trans (show R ω = r from hω).ge
  refine (mul_le_mul_of_nonneg_right hprob (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, ← he]
  -- The maximum is at t = 2 θ b A / (1 - 2 θ b²).
  linarith only [sq_nonneg (t - (2 * 0.00001 * 5.9745 / (1 - 2 * 0.00001 * 5.9745 ^ 2)) * A),
    sq_nonneg A]

private theorem moment_le {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → ℝ) {m : ℕ} (hR : ∀ ω, 0 ≤ R ω)
    (hs : ∀ ω, ∃ k : ℕ, k ≤ m ∧ R ω ^ 2 = 144 * k)
    (A : ℝ) (hA : 0 ≤ A)
    (tail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | R ω ≥ A + 5.9745 * t} ≤ exp (-(t ^ 2) / 2)) :
    (∫ ω, exp (0.00001 * R ω ^ 2) ∂μ) ≤ ((m : ℝ) + 1) * exp (0.000010007145 * A ^ 2) := by
  classical
  let r (k : ℕ) := √(144 * (k : ℝ))
  let s (k : ℕ) := {ω | R ω = r k}
  let f (k : ℕ) := (s k).indicator (fun _ => exp (0.00001 * (r k) ^ 2))
  have hm (k : ℕ) : MeasurableSet (s k) := (s k).toFinite.measurableSet
  have hi (k : ℕ) (_ : k ∈ range (m+1)) : Integrable (f k) μ :=
    (integrable_const _).indicator (hm k)
  calc
    _ ≤ ∫ ω, ∑ k ∈ range (m+1), f k ω ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => (exp_pos _).le)
        (integrable_finsetSum _ hi)
      refine Filter.Eventually.of_forall fun ω => ?_
      obtain ⟨k, hk, he⟩ := hs ω
      have hr : R ω = r k := by unfold r; rw [← he, sqrt_sq (hR ω)]
      refine le_trans ?_ (single_le_sum (f := fun j => f j ω)
        (fun j _ => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) ω)
        (mem_range.mpr (Nat.lt_succ_of_le hk)))
      change exp (0.00001 * R ω ^ 2) ≤ (s k).indicator _ ω
      rw [Set.indicator_of_mem (show ω ∈ s k from hr), hr]
    _ ≤ ∑ _k ∈ range (m+1), exp (0.000010007145 * A ^ 2) := by
      rw [integral_finsetSum _ hi]
      refine sum_le_sum fun k _ => ?_
      unfold f
      rw [integral_indicator_const _ (hm k), smul_eq_mul]
      exact atom R A (r k) hA (sqrt_nonneg _) tail
    _ = _ := by simp

/-- An upper tail at this slope fails for some square number of rows,
regardless of the nonnegative additive correction. -/
theorem moment_obstruction (C : ℝ) (hC : 0 ≤ C) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
      [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (R : Ω → ℝ), (∀ ω, 0 ≤ R ω) →
      (∀ ω, ∃ k : ℕ, k ≤ m ∧ R ω ^ 2 = 144 * k) →
      (∫ ω, exp (0.00001 * R ω ^ 2) ∂μ) = (1 + (exp (144 * 0.00001) - 1) / 144) ^ m →
      ¬ ∀ t : ℝ, 0 ≤ t → μ.real {ω | R ω ≥ √m + C + 5.9745 * t} ≤ exp (-(t ^ 2) / 2) := by
  obtain ⟨N, hn, h⟩ := large_square C hC
  refine ⟨N ^ 2, one_le_pow₀ hn, ?_⟩
  intro Ω _ _ _ μ _ R hR hs he tail
  have hbound := moment_le μ R hR hs (√(↑(N ^ 2) : ℝ) + C) (by positivity) tail
  rw [he, Nat.cast_pow, sqrt_sq (Nat.cast_nonneg _)] at hbound
  exact h.not_ge hbound

end SubGaussian.Optimality
