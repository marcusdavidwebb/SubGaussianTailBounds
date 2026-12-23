import SingularValueBounds.UnitLower.GainCells
import SingularValueBounds.UnitLower.AreaCells

/-! # The continuous transform comparison on one box -/

namespace SubGaussian.UnitLower.Check

open Q Set Real

structure Witness where
  floor : Q
  cost : Q
  entropy : Q
  gain : Gain
  pieces : List Piece

def Witness.test (B : Box) (w : Witness) : Bool :=
  le 0 w.floor && le w.floor 1 && le 0 w.cost &&
  logCheck (1/B.b) w.entropy && gainTest B.b w.floor w.gain &&
  costTest B w.floor w.cost w.pieces

def intervalTest (B : Box) (w : Witness) (γ v z Z : Q) : Bool :=
  let A := 1+α*B.a
  let y := B.t*B.a*z/A
  let Y := B.T*B.b*Z/(1+α*B.b)
  let β := B.t/(1+B.b*(α+B.t*Z))
  let H := B.b^2*(1+2*w.entropy)
  let p := γ*(v+γ*Y/4-β^2*big 0 (v-2*H))
  let U := β^2*w.gain.lower/(1+γ*Y/2)^2
  let q := rate/γ
  le 0 p && le (q*p) 1 && le (p+q) 2 &&
    le (2*w.cost*(1+p*Y-U*B.a*B.t))
      (z*A*(2-p-q+y*(1-q*p))+A^2*U*(1+q*y))

def Comparison (ν θ z γ v η L C : ℝ) : Prop :=
  let A := 1+0.42*ν
  let y := θ*ν*z/A
  let β := ratio ν θ z
  let H := ν^2*(1+2*log (1/ν))
  let p := γ*(v+γ*y/4-β^2*max 0 (v-2*H))
  let U := β^2*earlyIntegral η L/(1+γ*y/2)^2
  let q := 0.3986/γ
  2*C*(1+p*y-U*ν*θ) ≤ z*A*(2-p-q+y*(1-q*p))+A^2*U*(1+q*y)

def Passes (ν θ z γ v : ℝ) : Prop :=
  ∃ η T L C : ℝ, ν ≤ η ∧ η ≤ 0.45 ∧ θ ≤ T ∧ T ≤ 1 ∧ L ∈ Icc (0:ℝ) 1 ∧
    ν*((∫ s in (1:ℝ)..(1/ν), height T L s) - (1+0.42^2)/2) - 0.42 ≤ C ∧
    Comparison ν θ z γ v η L C

private lemma y_mono {a b t T z Z : ℝ} (ha : 0 < a) (ht : 0 < t) (hz : 0 ≤ z)
    (hab : a ≤ b) (htT : t ≤ T) (hzZ : z ≤ Z) :
    t*a*z/(1+0.42*a) ≤ T*b*Z/(1+0.42*b) := by
  have hb := ha.trans_le hab
  have hT := ht.trans_le htT
  have hZ := hz.trans hzZ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : a*(1+0.42*b) ≤ b*(1+0.42*a) := by linarith only [hab]
  linarith only [mul_le_mul (mul_le_mul htT hzZ hz hT.le) hc
    (show 0 ≤ a*(1+0.42*b) by positivity) (show 0 ≤ T*Z by positivity)]

private lemma compare_mono {a ν t θ z Z A A' y Y Y' p P U U' q C : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hz : 0 ≤ z) (hA : 0 < A) (hy : 0 ≤ y)
    (hu : 0 ≤ U) (hq : 0 ≤ q) (hc : 0 ≤ C)
    (hν : a ≤ ν) (hθ : t ≤ θ) (hz' : z ≤ Z) (hA' : A ≤ A')
    (hY : y ≤ Y) (hY' : Y ≤ Y') (hp : p ≤ P) (hU : U ≤ U')
    (hP : 0 ≤ P) (hqP : q*P ≤ 1) (hPq : P+q ≤ 2)
    (he : 2*C*(1+P*Y'-U*a*t) ≤ z*A*(2-P-q+y*(1-q*P))+A^2*U*(1+q*y)) :
    2*C*(1+p*Y-U'*ν*θ) ≤ Z*A'*(2-p-q+Y*(1-q*p))+A'^2*U'*(1+q*Y) := by
  have hY₀ := hy.trans hY
  have hν₀ := ha.trans_le hν
  have hθ₀ := ht.trans_le hθ
  have hZ₀ := hz.trans hz'
  have hA₀ := hA.trans_le hA'
  have hU₀ := hu.trans hU
  have h₁ : p*Y ≤ P*Y' := mul_le_mul hp hY' hY₀ hP
  have h₂ : U*a*t ≤ U'*ν*θ := by gcongr
  have h₃ : 0 ≤ 2-P-q := by linarith
  have h₄ := sub_nonneg.mpr hqP
  have h₅ : 1-q*P ≤ 1-q*p := sub_le_sub_left (mul_le_mul_of_nonneg_left hp hq) _
  refine le_trans (mul_le_mul_of_nonneg_left
    (show 1+p*Y-U'*ν*θ ≤ 1+P*Y'-U*a*t by linarith) (by positivity)) (he.trans ?_)
  have h₆ : 2-P-q+y*(1-q*P) ≤ 2-p-q+Y*(1-q*p) :=
    add_le_add (by linarith) (mul_le_mul hY h₅ h₄ hY₀)
  exact add_le_add (mul_le_mul (by gcongr) h₆ (by positivity) (by positivity)) (by gcongr)

set_option maxHeartbeats 700000 in
lemma interval_sound {B : Box} {ν θ z : ℝ} (hB : InBox B ν θ)
    {w : Witness} {g v u V : Q} (hg : 0 < g.val) (hu : 0 ≤ u.val)
    (hz : z ∈ Icc u.val V.val) (hw : w.test B) (h : intervalTest B w g v u V) :
    Passes ν θ z g.val v.val := by
  simp only [Witness.test, Bool.and_eq_true, le_spec, val0, val1] at hw
  obtain ⟨⟨⟨⟨⟨hL,hL'⟩,hc⟩,hh⟩,hj⟩,hk⟩ := hw
  have hν := hB.ν_pos
  have hθ := hB.θ_pos
  have h₀ := hu.trans hz.1
  have hcost := cost_sound hB ⟨hL,hL'⟩ hk (show ν*(1/ν) = 1 by field_simp)
  refine ⟨B.b.val,B.T.val,w.floor.val,w.cost.val,hB.high,hB.width,hB.right,hB.top,
    ⟨hL,hL'⟩,hcost,?_⟩
  obtain ⟨hj₀,hj'⟩ := gain_sound hB.b_pos hB.width ⟨hL,hL'⟩ hj
  have hh' := entropy_sound hν hB.high hh
  have hy := y_mono hB.lo hB.small hu hB.low hB.left hz.1
  have hY := y_mono hν hθ h₀ hB.high hB.right hz.2
  have hβ := ratio_order hν hB.small h₀ hB.high hB.left hz.2
  have hβ₀ := ratio_pos hB.b_pos hB.small (h₀.trans hz.2)
  have hβ' := hβ₀.trans_le hβ
  have ha := hB.lo
  have ht := hB.small
  have hY₀ : 0 ≤ θ*ν*z/(1+0.42*ν) := by positivity
  have hY₁ := hY₀.trans hY
  simp only [intervalTest, Bool.and_eq_true, le_spec, val_add, val_sub, val_mul, val_pow,
    val_div, val0, val1, val2, val4, alpha_val, rate_val, big_spec] at h
  obtain ⟨⟨⟨hP,hqP⟩,hPq⟩,he⟩ := h
  unfold ratio at hβ hβ₀ hβ'
  unfold Comparison ratio
  dsimp only
  refine compare_mono ha ht hu (by positivity) (by positivity) (by positivity)
    (by positivity) hc hB.low hB.left hz.1 (by gcongr; exact hB.low)
    hy hY ?_ ?_ hP hqP hPq he
  · gcongr
  · apply div_le_div₀ (by have := hj₀.trans hj'; positivity) _ (by positivity)
    · gcongr
    · gcongr

end SubGaussian.UnitLower.Check
