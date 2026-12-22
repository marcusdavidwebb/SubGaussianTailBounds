import SingularValueBounds.GeneralUpper.MomTransfer
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1100000

/-- Scalar residual after lower bounding the target moment logarithm. -/
def momentResidual (A B C D E V W : ℝ) (L : ℝ) : ℝ :=
  A+B*L-C*(D+E*Real.log (V*L+W))

theorem momentResidual_le_of_endpoints {A B C D E V W lo hi : ℝ}
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hp0 : 0 < V*lo+W) (hp1 : 0 < V*hi+W)
    (hlo : momentResidual A B C D E V W lo ≤ 0)
    (hhi : momentResidual A B C D E V W hi ≤ 0)
    {L : ℝ} (hL : L ∈ Icc lo hi) :
    momentResidual A B C D E V W L ≤ 0 := by
  rcases (hL.1.trans hL.2).eq_or_lt with hh | hh
  · have he : L = lo := le_antisymm (hL.2.trans hh.ge) hL.1
    simpa only [he] using hlo
  let a := (hi-L)/(hi-lo)
  let b := (L-lo)/(hi-lo)
  have hh0 : 0 < hi-lo := sub_pos.mpr hh
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hL.2) hh0.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hL.1) hh0.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hLa : a*lo+b*hi=L := by dsimp [a,b]; field_simp; ring
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (show V*lo+W ∈ Ioi 0 from hp0) (show V*hi+W ∈ Ioi 0 from hp1) ha hb hab
  change a*Real.log (V*lo+W)+b*Real.log (V*hi+W) ≤
      Real.log (a*(V*lo+W)+b*(V*hi+W)) at hl
  have harg : a*(V*lo+W)+b*(V*hi+W)=V*L+W := by
    linear_combination V*hLa+W*hab
  rw [harg] at hl
  have hm := mul_le_mul_of_nonneg_left hl (mul_nonneg hC hE)
  have h0 := mul_nonpos_of_nonneg_of_nonpos ha hlo
  have h1 := mul_nonpos_of_nonneg_of_nonpos hb hhi
  unfold momentResidual at h0 h1 ⊢
  nlinarith only [hm,h0,h1, congrArg (fun x : ℝ => (A-C*D)*x) hab,
    congrArg (fun x : ℝ => B*x) hLa]

theorem momentResidual_le_of_ray {A B C D E V W lo : ℝ}
    (hB : B ≤ 0) (hC : 0 ≤ C) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hp0 : 0 < V*lo+W)
    (hlo : momentResidual A B C D E V W lo ≤ 0)
    {L : ℝ} (hL : lo ≤ L) :
    momentResidual A B C D E V W L ≤ 0 := by
  have hlog := Real.log_le_log hp0 (add_le_add_left (mul_le_mul_of_nonneg_left hL hV) _)
  have hb := mul_le_mul_of_nonpos_left hL hB
  have hc := mul_le_mul_of_nonneg_left hlog (mul_nonneg hC hE)
  unfold momentResidual at hlo ⊢
  linarith only [hlo,hb,hc]

def momentTarget (j : ℕ) (L p : ℝ) : ℝ :=
  if j=2 then p*(p+2*slopeScale L) else p*(j.factorial:ℝ)*slopeScale L^(j-1)

lemma momentTarget_pos (j : ℕ) {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    0 < momentTarget j L p := by
  have hB := scale_pos hL
  unfold momentTarget
  split <;> positivity

lemma momentTarget_log_second {L p : ℝ} (hL : 1 ≤ L) (hp : p = Real.exp (2-2*L))
    (early : Bool) :
    2-2*L + Real.log ((if early then 2.94 else 4.94)*L+(if early then 3 else 0))
      ≤ Real.log (momentTarget 2 L p) := by
  have hL0 := zero_lt_one.trans_le hL
  have hB := scale_ge hL0.le
  have hp0 : 0 < p := by rw [hp]; positivity
  have hBp : 0 < slopeScale L := scale_pos hL0
  simp only [momentTarget, if_true]
  rw [Real.log_mul hp0.ne' (by positivity), show Real.log p=2-2*L by rw [hp,Real.log_exp]]
  apply add_le_add_right
  cases early
  · simp only [Bool.false_eq_true, if_false, add_zero]
    exact Real.log_le_log (by positivity) (by linarith only [hB,hp0])
  · simp only [if_true]
    have h := Real.add_one_le_exp (2-2*L)
    rw [← hp] at h
    exact Real.log_le_log (by positivity) (by linarith only [h,hB])

lemma momentTarget_log_higher {j : ℕ} (hj : 3 ≤ j) {L p : ℝ} (hL : 0 < L)
    (hp : p = Real.exp (2-2*L)) :
    2-2*L+(Real.log ((j.factorial:ℝ)*(2.47:ℝ)^(j-1))+(j-1:ℕ)*Real.log L) ≤
      Real.log (momentTarget j L p) := by
  have hB := scale_ge hL.le
  have hp0 : 0 < p := by rw [hp]; positivity
  have hJf : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hT :
      p*((j.factorial:ℝ)*(2.47:ℝ)^(j-1))*L^(j-1) ≤ momentTarget j L p := by
    rw [momentTarget, if_neg (show j ≠ 2 by omega)]
    have he : p*((j.factorial:ℝ)*(2.47:ℝ)^(j-1))*L^(j-1) =
      p*(j.factorial:ℝ)*(2.47*L)^(j-1) := by
      rw [mul_pow]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB _) (by positivity)
  have hm := Real.log_le_log (by positivity) hT
  rw [Real.log_mul (by positivity) (pow_ne_zero _ hL.ne'), Real.log_mul hp0.ne'
    (by positivity), Real.log_pow, show Real.log p=2-2*L by rw [hp,Real.log_exp]] at hm
  exact (by linarith only [hm])

end
end SingularValueBounds.KL.GeneralUpper
