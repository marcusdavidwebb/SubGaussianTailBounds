import SingularValueBounds.UnitLower.SurvivalCells
import SingularValueBounds.Lower.Early

/-! # Upper entropy and lower multiplicity witnesses -/

namespace SubGaussian.UnitLower.Check

open Q Set Real

structure Gain where
  root : Q
  logBound : Q
  lower : Q

def logArgument (b L h : Q) : Q :=
  L*(h+L*(1+2*b^2))/(2*b*(h+b*(2+L^2)))

def gainTest (b L : Q) (g : Gain) : Bool :=
  le 0 g.lower && if lt (2*b) L then
    lt 0 g.root && le (g.root^2) (L^2+4*b^2*(1+L^2)) &&
    logCheck (logArgument b L g.root) g.logBound &&
    le g.lower ((L-2*b)/(1+b*L)-4*b^2/g.root*g.logBound)
  else le g.lower 0

private lemma argument_antitone {b L t h : ℝ} (hb : 0 < b) (hb' : b ≤ 0.45)
    (hL : 2*b < L) (hL' : L ≤ 1) (ht : 0 < t) (he : t ≤ h) :
    L*(h+L*(1+2*b^2))/(2*b*(h+b*(2+L^2))) ≤
      L*(t+L*(1+2*b^2))/(2*b*(t+b*(2+L^2))) := by
  have hp := ht.trans_le he
  have hl : 0 < L := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₀ : 0 ≤ L*(1+2*b^2)-b*(2+L^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hL.le)
      (sub_nonneg.mpr (mul_le_one₀ (by linarith only [hb'] : b ≤ 1) hl.le hL'))]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hb.le hl.le) h₀) (sub_nonneg.mpr he)]

lemma gain_sound {b L : Q} {g : Gain} (hb : 0 < b.val) (hb' : b.val ≤ 0.45)
    (hL : L.val ∈ Icc (0:ℝ) 1) (h : gainTest b L g) :
    0 ≤ g.lower.val ∧ g.lower.val ≤ earlyIntegral b.val L.val := by
  rw [gainTest, Bool.and_eq_true, le_spec, val0] at h
  refine ⟨h.1, ?_⟩
  have hh := h.2
  unfold earlyIntegral
  split
  · rename_i h₀
    have ht : lt (2*b) L := by simpa only [lt_spec, val_mul, val2] using h₀
    rw [if_pos ht] at hh
    simp only [Bool.and_eq_true, lt_spec, le_spec, val_add, val_sub, val_mul, val_div,
      val_pow, val0, val1, val2, val4] at hh
    obtain ⟨⟨⟨hr, hr'⟩, hlog⟩, hd⟩ := hh
    let z := Real.sqrt (L.val^2+4*b.val^2*(1+L.val^2))
    have hroot : g.root.val ≤ z := Real.le_sqrt_of_sq_le hr'
    have hpos : 0 < L.val := by linarith
    have harg : 0 < (logArgument b L g.root).val := by
      simp only [logArgument, val_mul, val_add, val1, val2, val_div, val_pow]
      positivity
    have hlog' := logCheck_sound harg hlog
    have hlog₀ : 0 ≤ g.logBound.val := by
      rw [logCheck, Bool.and_eq_true, le_spec, val0] at hlog
      exact hlog.1
    simp only [logArgument, val_add, val_mul, val_div, val1, val2, val_pow] at hlog'
    refine hd.trans (sub_le_sub le_rfl ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
        (show 0 ≤ 4*b.val^2 by positivity) hr hroot) hlog₀)
    exact (Real.log_le_log (by have := hr.trans_le hroot; positivity)
      (argument_antitone hb hb' h₀ hL.2 hr hroot)).trans hlog'
  · rename_i h₀
    have ht : ¬ lt (2*b) L := by simpa only [lt_spec, val_mul, val2] using h₀
    rw [if_neg ht, le_spec, val0] at hh
    exact hh

/-- The bound at the upper endpoint controls the whole rectangle.
Use a tangent to the log at the endpoint. -/
lemma entropy_sound {ν : ℝ} {b h : Q}
    (hν : 0 < ν) (hνb : ν ≤ b.val)
    (hc : logCheck (1/b) h) :
    ν^2*(1+2*log (1/ν)) ≤ b.val^2*(1+2*h.val) := by
  have hp := hν.trans_le hνb
  have ht := logCheck_sound (by rw [val_div, val1]; positivity) hc
  rw [val_div, val1] at ht
  have h₀ := log_le_sub_one_of_pos (div_pos hp hν)
  have he : log (1/ν) ≤ h.val + b.val/ν - 1 := by
    rw [log_div hp.ne' hν.ne'] at h₀
    rw [log_div one_ne_zero hν.ne', log_one]
    rw [log_div one_ne_zero hp.ne', log_one] at ht
    linarith
  have hh : 0 ≤ h.val := by
    rw [logCheck, Bool.and_eq_true, le_spec, val0] at hc
    exact hc.1
  have hh' : ν * (b.val / ν) = b.val := mul_div_cancel₀ _ hν.ne'
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ν),
    congrArg (fun w => ν*w) hh', sq_nonneg (b.val-ν),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν.le hνb 2) hh]

end SubGaussian.UnitLower.Check
