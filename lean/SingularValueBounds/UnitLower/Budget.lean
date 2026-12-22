import SingularValueBounds.UnitLower.Envelope
import SingularValueBounds.Lower.Gap

/-! # Explicit integrated budgets for the analytic ranges -/

namespace SubGaussian.UnitLower

open SingularValueBounds.KL Set Real MeasureTheory

noncomputable section

def reciprocalProfile (N a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : LowerProfile N where
  height s := a+b/s
  continuous := continuousOn_const.add (continuousOn_const.div continuousOn_id
    fun _ hs => (zero_lt_one.trans_le hs.1).ne')
  nonneg := fun _ hs => add_nonneg ha (div_nonneg hb (zero_le_one.trans hs.1))
  ratio := by
    intro s hs t ht hst
    have hs' := zero_lt_one.trans_le hs.1
    have ht' := zero_lt_one.trans_le ht.1
    exact div_le_div₀ (by positivity) (add_le_add le_rfl (div_le_div_of_nonneg_left hb hs' hst))
      hs' hst

def standard (N : ℝ) := reciprocalProfile N 0.708 1.1 (by norm_num) (by norm_num)

def wide (N : ℝ) : LowerProfile N where
  height s := min (0.708+1.1/s) (0.315+12/s)
  continuous := (standard N).continuous.inf
    (reciprocalProfile N 0.315 12 (by norm_num) (by norm_num)).continuous
  nonneg := fun _ hs => le_min ((standard N).nonneg _ hs)
    ((reciprocalProfile N 0.315 12 (by norm_num) (by norm_num)).nonneg _ hs)
  ratio := by
    intro s hs t ht hst
    dsimp only
    rw [← min_div_div_right (zero_le_one.trans hs.1), ← min_div_div_right (zero_le_one.trans ht.1)]
    exact min_le_min ((standard N).ratio hs ht hst)
      ((reciprocalProfile N 0.315 12 (by norm_num) (by norm_num)).ratio hs ht hst)

private lemma reciprocal_integrable {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) (a b : ℝ) :
    IntervalIntegrable (fun s => a+b/s) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hv]
  exact continuousOn_const.add (continuousOn_const.div continuousOn_id
    fun _ hs => (hu.trans_le hs.1).ne')

private lemma reciprocal_integral {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) (a b : ℝ) :
    (∫ s in u..v, a+b/s) = a*(v-u)+b*log (v/u) := by
  have hi : IntervalIntegrable (fun s => b/s) volume u v := by
    simpa only [zero_add] using reciprocal_integrable hu hv 0 b
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (v-u)]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hu (hu.trans_le hv), div_eq_mul_inv]

lemma reciprocal_budget {N : ℝ} (hN : 1 ≤ N) (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (reciprocalProfile N a b ha hb).budget 1 n =
      n-1+2*(a*(N-1)+b*log N) := by
  unfold LowerProfile.budget reciprocalProfile
  dsimp only
  rw [reciprocal_integral zero_lt_one hN, div_one, one_mul]

private lemma log_tangent {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    log x ≤ log t + x/t - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hx ht)
  rw [log_div hx.ne' ht.ne'] at h
  linarith

private lemma log_bounds :
    log 4 ≤ 1.39 ∧ log 8 ≤ 2.08 ∧ log 11 ≤ 2.398 ∧ log 20 ≤ 3 ∧ log 30 ≤ 3.5 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    rw [log_le_iff_le_exp (by norm_num)] <;>
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12) <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma standard_budget {N : ℝ} {n : ℕ} (hN : 1 ≤ N) (hn : N^2 = n) :
    (standard N).budget 1 n ≤ (N+0.81)^2 ∧
      (standard N).budget 1 n ≤ ((N+0.42)/0.93)^2 := by
  have hp := zero_lt_one.trans_le hN
  obtain ⟨h₄, _, h₁₁, _, _⟩ := log_bounds
  unfold standard
  rw [reciprocal_budget hN, ← hn]
  constructor
  · linarith only [log_tangent hp (by norm_num : (0 : ℝ)<11), h₁₁, hN]
  · rw [div_pow, le_div_iff₀ (by norm_num : 0 < (0.93:ℝ)^2)]
    linarith only [log_tangent hp (by norm_num : (0 : ℝ)<4), h₄,
      sq_nonneg (N-4301967/1351000)]

private lemma wide_budget {N : ℝ} {n : ℕ} (hN : 600 ≤ N) (hn : N^2 = n) :
    (wide N).budget 1 n ≤ (N+0.42)^2 := by
  have hN' : 20 ≤ N := by linarith
  have hk {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v) (hv' : v ≤ N) :
      IntervalIntegrable (wide N).height volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hv]
    exact (wide N).continuous.mono (Icc_subset_Icc hu hv')
  have h₁ := hk le_rfl (by norm_num : (1 : ℝ) ≤ 20) hN'
  have h₂ := hk (by norm_num) hN' le_rfl
  have ha := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 20) h₁
    (reciprocal_integrable zero_lt_one (by norm_num) 0.708 1.1) (fun _ _ => min_le_left _ _)
  have hb := intervalIntegral.integral_mono_on hN' h₂
    (reciprocal_integrable (by norm_num) hN' 0.315 12) (fun _ _ => min_le_right _ _)
  rw [reciprocal_integral zero_lt_one (by norm_num), div_one] at ha
  rw [reciprocal_integral (by norm_num) hN'] at hb
  unfold LowerProfile.budget
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, ← hn]
  obtain ⟨_,_,_, h₂₀, h₃₀⟩ := log_bounds
  linarith only [hN, ha, hb, h₂₀, h₃₀, log_tangent
    (by linarith : 0 < N/20) (by norm_num : (0 : ℝ) < 30)]

lemma standard_dominates {N θ s : ℝ} (hθ : θ ≤ 1) (hs : 1 ≤ s) :
    envelope θ s ≤ (standard N).height s :=
  (min_le_right _ _).trans ((min_le_left _ _).trans
    (add_le_add halfRoot_bounds.2 (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) hθ) (zero_le_one.trans hs))))

/-- In each of the three outer ranges the full budget fits below d². -/
lemma small_budget {N θ : ℝ} {n : ℕ} (hN : 1 ≤ N) (hn : N^2 = n) (hθ : θ ≤ 1)
    (h : n ≤ 4 ∨ 600 ≤ N ∨ θ ≤ 0.063) :
    ∃ k : LowerProfile N, k.budget 1 n ≤ (N+0.42)^2 ∧
      ∀ s ∈ Icc (1:ℝ) N, envelope θ s ≤ k.height s := by
  rcases h with h | h | h
  · refine ⟨reciprocalProfile N 1.416 0 (by norm_num) le_rfl, ?_, fun s _ => ?_⟩
    · rw [reciprocal_budget hN, ← hn]
      have h₁ : N ≤ 2 := le_of_sq_le_sq (by rw [hn]; norm_num; exact_mod_cast h) (by norm_num)
      linarith
    · change _ ≤ 1.416+0/s
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (by
        rw [zero_div]; linarith only [halfRoot_bounds.2]))
  · refine ⟨wide N, wide_budget h hn, fun s hs => le_min (standard_dominates (N := N) hθ hs.1) ?_⟩
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hθ)
        (zero_le_one.trans hs.1))))
  · refine ⟨reciprocalProfile N 0.315 0.76 (by norm_num) (by norm_num), ?_, fun s hs => ?_⟩
    · rw [reciprocal_budget hN, ← hn]
      linarith only [hN, log_bounds.2.1, log_tangent (zero_lt_one.trans_le hN)
        (by norm_num : (0:ℝ)<8)]
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right (by linarith) (zero_le_one.trans hs.1))))

end
end SubGaussian.UnitLower
