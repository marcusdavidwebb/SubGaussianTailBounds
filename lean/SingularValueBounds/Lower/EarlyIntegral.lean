import SingularValueBounds.Lower.Early
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Closed form of the integrated first-row gain -/
open Set Real MeasureTheory
namespace SubGaussian.UnitLower
noncomputable section
set_option maxHeartbeats 1300000

def gainWidth (η L : ℝ) := (L-2*η)/(1+η*L)

lemma gainWidth_mem {η L : ℝ} (hη : 0 < η) (hL : 2*η < L) (h1 : L ≤ 1) :
    gainWidth η L ∈ Icc (0:ℝ) 1 := by
  have hL0 : 0 < L := by linarith
  unfold gainWidth
  refine ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr ?_⟩
  nlinarith

lemma gainQuadratic_end {η L : ℝ} (hη : 0 < η) (hL : 0 < L) :
    gainQuadratic η L (gainWidth η L) = 4*η^2 := by
  unfold gainQuadratic gainWidth
  field_simp
  ring

lemma gainQuadratic_pos {η L w : ℝ} (hη : 0 < η) (hη1 : η ≤ 0.45)
    (hL : 2*η < L) (h1 : L ≤ 1) (hw : w ∈ Icc 0 (gainWidth η L)) :
    0 < gainQuadratic η L w := by
  have hL0 : 0 < L := by linarith
  have hW := gainWidth_mem hη hL h1
  have hy : 0 ≤ 1-η*gainWidth η L := by nlinarith only [hW.2,hη1,mul_le_of_le_one_right hη.le hW.2]
  have he := mul_le_mul_of_nonneg_left hw.2 hη.le
  have hs := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy (sub_le_sub_left he 1) 2) (sq_nonneg L)
  have hend := gainQuadratic_end hη hL0
  unfold gainQuadratic at hend ⊢
  linarith only [hend, hs, he, pow_le_pow_left₀ hw.1 hw.2 2, sq_pos_of_pos hη]

theorem earlyIntegral_eq {η L : ℝ} (hη : 0 < η) (hη1 : η ≤ 0.45)
    (hL : 2*η < L) (h1 : L ≤ 1) :
    earlyIntegral η L = ∫ w in (0:ℝ)..gainWidth η L, 1-4*η^2/gainQuadratic η L w := by
  let W := gainWidth η L
  let b := η*(2+L^2)
  let h := √(L^2+4*η^2*(1+L^2))
  let A := fun w : ℝ => L^2+(h-b)*w
  let B := fun w : ℝ => L^2-(h+b)*w
  have hL0 : 0 < L := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hh : 0 < h := by unfold h; positivity
  have hh2 : h^2 = L^2+4*η^2*(1+L^2) := Real.sq_sqrt (by positivity)
  have hhb : b ≤ h := by
    have hsq : 0 ≤ L^2*(1-η^2*L^2) := mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (mul_le_one₀ (pow_le_one₀ hη.le (by linarith)) (sq_nonneg _)
        (pow_le_one₀ hL0.le h1)))
    unfold b
    nlinarith only [hh2,hsq,hh]
  have hW : W ∈ Icc (0:ℝ) 1 := gainWidth_mem hη hL h1
  have hprod (w) : A w * B w = L^2 * gainQuadratic η L w := by
    unfold A B b gainQuadratic
    linear_combination -w^2 * hh2
  have ha {w} (hw : w ∈ Icc 0 W) : 0 < A w :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hL0) (mul_nonneg (sub_nonneg.mpr hhb) hw.1)
  have hB {w} (hw : w ∈ Icc 0 W) : 0 < B w := by
    have hp := (hprod w).trans_gt (mul_pos (sq_pos_of_pos hL0)
      (gainQuadratic_pos hη hη1 hL h1 hw))
    exact pos_of_mul_pos_right hp (ha hw).le
  let F (w : ℝ) := w - (2*η^2/h)*(log (A w) - log (B w))
  have he : (∫ w in (0:ℝ)..W, 1-4*η^2/gainQuadratic η L w) = F W - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro w hw
      rw [uIcc_of_le hW.1] at hw
      have hA' : HasDerivAt A (h-b) w := by
        simpa only [mul_one] using! ((hasDerivAt_id' w).const_mul (h-b)).const_add (L^2)
      have hB' : HasDerivAt B (-(h+b)) w := by
        simpa using! ((hasDerivAt_id' w).const_mul (h+b)).const_sub (L^2)
      have d := (hasDerivAt_id' w).sub
        (((hA'.log (ha hw).ne').sub (hB'.log (hB hw).ne')).const_mul (2*η^2/h))
      convert! d using 1
      have hq := gainQuadratic_pos hη hη1 hL h1 hw
      have hAw := ha hw
      have hBw := hB hw
      have ht : (h-b)*B w+(h+b)*A w = 2*h*L^2 := by unfold A B; ring
      field_simp
      linear_combination 2*η^2*gainQuadratic η L w * ht - 4*η^2*h * hprod w
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hW.1]
      apply continuousOn_const.sub
      exact continuousOn_const.div (by unfold gainQuadratic; fun_prop)
        fun _ hw => (gainQuadratic_pos hη hη1 hL h1 hw).ne'
  have hend : A W * B W = (2*η*L)^2 := by
    rw [hprod, gainQuadratic_end hη hL0]
    ring
  have href : A W / (2*η*L) = L*(h+L*(1+2*η^2))/(2*η*(h+b)) := by
    have he : (L^2*(1+η*L)+(h-b)*(L-2*η))*(h+b) =
        L^2*(h+L*(1+2*η^2))*(1+η*L) := by
      unfold b
      linear_combination (L-2*η)*hh2
    unfold A W gainWidth
    field_simp
    linarith only [he]
  have hAw := ha (show W ∈ Icc 0 W from ⟨hW.1,le_rfl⟩)
  have hBw := hB (show W ∈ Icc 0 W from ⟨hW.1,le_rfl⟩)
  have hlog : log (A W) - log (B W) =
      2 * log (L*(h+L*(1+2*η^2))/(2*η*(h+b))) := by
    rw [← href, ← Real.log_div hAw.ne' hBw.ne']
    have hx : A W / B W = (A W / (2*η*L))^2 := by
      rw [div_pow, ← hend, sq (A W)]
      field_simp
    rw [hx, Real.log_pow]
    norm_num
  rw [he, earlyIntegral, if_pos hL]
  change W - 4*η^2/h * log (L*(h+L*(1+2*η^2))/(2*η*(h+b))) = _
  have hf0 : F 0 = 0 := by simp [F,A,B]
  rw [hf0]
  dsimp only [F]
  rw [hlog]
  ring

end
end SubGaussian.UnitLower
