import SingularValueBounds.Lower.Ramps
import SingularValueBounds.Lower.Transfer

/-! # An affine certificate covers the entire dimension half-line -/
open MeasureTheory Set Real
namespace SingularValueBounds.Lower.Levels
open KL
noncomputable section
set_option maxHeartbeats 1400000

def profile (N K L : ℝ) (hL : 0 < L) (base step : ℕ) (ls : List Line) : LowerProfile N where
  height s := K^2*L/scale * (base + step * total N L ls s)
  continuous := (continuous_const.mul (continuous_const.add
    (continuous_const.mul (total_continuous N L ls)))).continuousOn
  nonneg s _ := by
    have := total_nonneg N L ls s
    positivity
  ratio := by
    intro x hx y hy hxy
    have hx0 := zero_lt_one.trans_le hx.1
    have := total_nonneg N L ls x
    refine div_le_div₀ (by positivity) ?_ hx0 hxy
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (total_anti N hL ls hxy) (Nat.cast_nonneg step)) _) (by positivity)

theorem mass_bound {N K L : ℝ} (hN : 1 ≤ N) (hL : 0 < L)
    (base step : ℕ) (ls : List Line) :
    (∫ s in (1:ℝ)..N, (profile N K L hL base step ls).height s) ≤
      K^2*L/scale * (base*(N-1) + step *
        ((((ls.map Line.a).sum:ℝ)*(N-1) + L*((ls.map (fun l => (l.b+10:ℕ))).sum:ℝ))/scale)) := by
  have hi := (total_continuous N L ls).intervalIntegrable (μ:=volume) 1 N
  dsimp only [profile]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (N-1),
    intervalIntegral.integral_const_mul]
  gcongr
  exact total_integral hN hL ls

private theorem budget_algebra {S K L N A B b d u : ℝ}
    (hS : 0 < S) (hL : 0 < L) (hN : 1 ≤ N) (hu : 0 ≤ u) (hul : u*L ≤ S)
    (h₁ : b*S + d*A ≤ 2.45*S^2) (h₂ : 2*d*B ≤ (2.45*S+u)^2) :
    K^2*(N^2-1) + 2*(K^2*L/S * (b*(N-1) + d*((A*(N-1)+L*B)/S))) ≤
      (K*N+2.45*K*L)^2 := by
  have h₃ := pow_le_pow_left₀
    (show 0 ≤ (2.45*S+u)*L by positivity)
    (show (2.45*S+u)*L ≤ (2.45*L+1)*S by linarith only [hul]) 2
  have h₄ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ 2*L*(N-1) by have := sub_nonneg.mpr hN; positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg L)
  have h : (N^2-1)*S^2 + 2*L*(S*b*(N-1)+d*(A*(N-1)+L*B)) ≤
      (N+2.45*L)^2*S^2 := by linarith only [h₃,h₄,h₅]
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg K)
  field_simp
  linarith only [hh]

theorem rule_budget {base step top u : ℕ} {t : Tree}
    (hr : ruleCheck base step top u t = true)
    {n : ℕ} {N K L : ℝ} (hn : N^2 = n) (hN : 1 ≤ N) (hL : 0 < L)
    (hu : (u:ℝ)*L ≤ scale) :
    (profile N K L hL base step t.lines).budget (K^2) n ≤ (K*N+2.45*K*L)^2 := by
  simp only [ruleCheck, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨_,ha,hb⟩ := hr.2
  have h1 := (Nat.cast_le (α:=ℝ)).mpr ha
  have h2 := (Nat.cast_le (α:=ℝ)).mpr hb
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h1 h2
  have he : (2450000:ℝ) = 2.45 * scale := by norm_num [scale]
  rw [he, mul_assoc (2.45:ℝ), ← sq] at h1
  rw [he] at h2
  unfold LowerProfile.budget
  rw [← hn]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (mass_bound (K:=K) hN hL base step t.lines) (by norm_num : (0:ℝ) ≤ 2)) _).trans ?_
  exact budget_algebra scale_pos hL hN (Nat.cast_nonneg u) hu h1 h2

theorem rule_bound {base step top u : ℕ} {t : Tree} (hr : ruleCheck base step top u t = true)
    {s N K L e : ℝ} (hL : 0 < L)
    (ht : (scale:ℝ)*e ≤ top)
    (hc : ∀ l ∈ t.lines, Controls l (coord L s) (coord L N) (scale*e)) :
    K^2 * L * e ≤ (profile N K L hL base step t.lines).height s := by
  simp only [ruleCheck, Bool.and_eq_true] at hr
  have h := level_bound hr.1.2 ht hc (fun l => ramp N L l s)
    (fun l => ramp_nonneg _ _ l _) (fun l => ramp_one hL l)
  have hS := scale_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ K^2*L/scale by positivity))
  exact le_of_eq (by field_simp)

end
end SingularValueBounds.Lower.Levels
