import SingularValueBounds.Manuscript.Lemma

/-! # Theorem 1.1

First derive the §2 bound for any positive constant satisfying Lemma 2.1.
Then apply §3 once, before quantifying over the problem data.
-/

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace SubGaussian.Manuscript

universe u

/-- §2, conclusion. Bounding d by completing the square. -/
theorem edge_le (n : ℕ) {K C L : ℝ} (hK : 0 < K) (hc : 0 < C * L) :
    edge n K (C * L) ≤ K * √n + C * K * L := by
  unfold edge
  have h : √((n : ℝ) + 2 * (C * L) * √n) ≤ √n + C * L := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), sq_nonneg (C * L)]
  linarith [mul_le_mul_of_nonneg_left h hK.le]

/-- The common exponent and both fluctuation slopes. -/
theorem slopes {K C L t : ℝ} (hK : 0 < K) (hC : 0 < C) (hL : 0 < L) :
    let r := K * √(C * L / 2) * t;
    -(r^2) / (C * K^2 * L) = -(t^2) / 2 ∧
    2 * r = √(2*C) * K * √L * t ∧ r = √(C/2) * K * √L * t := by
  dsimp only
  have he : √(C * L / 2) = √(C/2) * √L := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    ring
  have h2 : √(2*C) = 2 * √(C/2) := by
    rw [show 2*C = 2^2 * (C/2) by ring, sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    field_simp
  · rw [he, h2]; ring
  · rw [he]; ring

/-- §2 as an implication, preserving all row assumptions and the inclusive events. -/
theorem of_shift_bound {C : ℝ} (hC : 0 < C) (hs : ShiftBound.{u} C) :
    SubGaussian.GeneralSingularValueTailBound.{u} C (√(2*C)) C (√(C/2)) := by
  intro K hK Ω _ μ _ m n A hn hnm hi hiso hsg t ht
  let _ : NeZero n := ⟨by omega⟩
  let L := log (exp 1 * K)
  let r := K * √(C * L / 2) * t
  let d := edge n K (C * L)
  have hk : 0 < K := by linarith
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one (scalar_log_ge_one hK rfl)
  have hc := mul_pos hC hl
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d := by unfold d edge; positivity
  have hD : 0 < C * K^2 * L := by positivity
  rcases ht.eq_or_lt with h | h
  · subst t
    constructor <;> simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, exp_zero] <;>
      exact measureReal_le_one
  have hr : 0 < r := by unfold r; positivity
  have hb := process_bound hs hc hi hiso hsg hK (show L = _ from rfl)
  obtain ⟨hexp, hminus, hplus⟩ := slopes (t := t) hk hC hl
  have hd' := edge_le n hk hc
  have hlo := lower_tail hm hD hd hr
    (fun ω => NLAlib.singularValues_nonneg (A ω) (n-1)) (hb false)
  have hup := upper_tail hm hD hd hr (hb true)
  change -(r^2) / (C * K^2 * L) = _ at hexp
  rw [hexp] at hlo hup
  constructor
  · refine le_trans (measureReal_mono ?_) hlo
    intro ω hω
    change NLAlib.singularValues (A ω) (n-1) ≤
      √m - K * √n - C * K * L - √(2*C) * K * √L * t at hω
    change NLAlib.singularValues (A ω) (n-1) ≤ √m - edge n K (C * L) - 2 * r
    change 2 * r = _ at hminus
    linarith
  · refine le_trans (measureReal_mono ?_) hup
    intro ω hω
    change √m + K * √n + C * K * L + √(C/2) * K * √L * t ≤
      NLAlib.singularValues (A ω) 0 at hω
    change √m + edge n K (C * L) + r ≤ NLAlib.singularValues (A ω) 0
    change r = _ at hplus
    linarith

/-- The four coefficients in §2 use one and the same positive universal constant. -/
theorem symbolic : ∃ C₀ : ℝ, 0 < C₀ ∧
    SubGaussian.GeneralSingularValueTailBound.{u}
      C₀ (Real.sqrt (2 * C₀)) C₀ (Real.sqrt (C₀ / 2)) := by
  obtain ⟨C, hC, hs⟩ := shift_lemma.{u}
  exact ⟨C, hC, of_shift_bound hC hs⟩

/-- The existential formulation of Theorem 1.1, with all four signs explicit. -/
theorem main : ∃ α β γ δ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧
    SubGaussian.GeneralSingularValueTailBound.{u} α β γ δ := by
  obtain ⟨C, hC, h⟩ := symbolic.{u}
  exact ⟨C, √(2*C), C, √(C/2), hC.le, sqrt_nonneg _, hC.le, sqrt_nonneg _, h⟩

end SubGaussian.Manuscript
