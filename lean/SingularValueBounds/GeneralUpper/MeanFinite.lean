import SingularValueBounds.GeneralUpper.MeanTangent
import SingularValueBounds.GeneralUpper.Frac

/-! Rational witnesses for the two tangent inequalities. -/
open Real
namespace SingularValueBounds.KL.GeneralUpper
open Fr (nat)

def upperExp (x y : Fr) := Fr.lt 0 y && Fr.certExp 128 (-x) (1/y)

lemma upperExp_sound {x y : Fr} (h : upperExp x y = true) : exp x.val ≤ y.val := by
  rw [upperExp, Bool.and_eq_true, Fr.lt_iff, Fr.val_zero] at h
  have hh := Fr.certExp_sound (by norm_num) h.2
  rw [Fr.val_div, Fr.val_one, Fr.val_neg, one_div, Real.exp_neg] at hh
  exact (inv_le_inv₀ h.1 (Real.exp_pos _)).mp hh

def upperLog (x y : Fr) := Fr.lt 0 x && Fr.certLog 128 (1/x) (-y)

lemma upperLog_sound {x y : Fr} (h : upperLog x y = true) : log x.val ≤ y.val := by
  rw [upperLog, Bool.and_eq_true] at h
  have hh := Fr.certLog_sound (by norm_num) h.2
  rw [Fr.val_div,Fr.val_one,one_div,log_inv,Fr.val_neg] at hh
  exact neg_le_neg_iff.mp hh

def lineCheck (a b δ t z : Fr) :=
  b.le (1+δ*(z-1+a*((t-1)*z+1)/t^2)) &&
    Fr.le 0 (a+δ*((1-t)*z-1+a*((nat 2-t)*z-nat 2-t)/t))

private lemma lines_sound {a b δ t z : Fr} (h : lineCheck a b δ t z = true) :
    Lines a.val b.val δ.val t.val z.val := by
  simpa [lineCheck, Lines] using h

set_option maxHeartbeats 700000 in
private lemma lines_between {a b δ t lo hi z : ℝ} (h0 : Lines a b δ t lo)
    (h1 : Lines a b δ t hi) (hz : z ∈ Set.Icc lo hi) : Lines a b δ t z := by
  rw [← segment_eq_Icc (hz.1.trans hz.2)] at hz
  obtain ⟨u,v,hu,hv,hs,he⟩ := hz
  simp only [smul_eq_mul] at he
  subst z
  constructor
  · have h := add_le_add (mul_le_mul_of_nonneg_left h0.1 hu) (mul_le_mul_of_nonneg_left h1.1 hv)
    conv at h => lhs; rw [← add_mul, hs, one_mul]
    apply h.trans
    apply le_of_eq
    linear_combination (1+δ*(-1+a/t^2)) * hs
  · have h := add_le_add (mul_le_mul_of_nonneg_left h0.2 hu) (mul_le_mul_of_nonneg_left h1.2 hv)
    simp only [mul_zero, zero_add] at h
    apply h.trans
    apply le_of_eq
    linear_combination (a+δ*(-1+a*(-2-t)/t)) * hs

structure Tangent where
  t : Fr
  δ : Fr
  b : Fr
  lo : Fr
  hi : Fr

def checkPass (A B Z : Fr) (e : Tangent) :=
  Fr.le 0 A && Fr.le 0 e.δ && Fr.lt 0 e.t &&
  upperExp B e.b && upperExp Z (1-e.δ) && Fr.certExp 128 e.t e.lo &&
  upperExp e.t e.hi && lineCheck A e.b e.δ e.t e.lo && lineCheck A e.b e.δ e.t e.hi

theorem checkPass_sound {A B Z : Fr} {e : Tangent} (h : checkPass A B Z e = true) :
    Pass A.val (exp B.val) (exp Z.val) := by
  simp only [checkPass, Bool.and_eq_true, Fr.lt_iff, Fr.le_iff, Fr.val_zero] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA,hd⟩,ht⟩,hb⟩,hz⟩,hl⟩,hh⟩,h0⟩,h1⟩ := h
  have hζ := upperExp_sound hz
  rw [Fr.val_sub, Fr.val_one] at hζ
  have hline := lines_between (lines_sound h0) (lines_sound h1)
    ⟨Fr.certExp_sound (by norm_num) hl, upperExp_sound hh⟩
  exact pass_of_lines hA hd ht (by linarith) ⟨(upperExp_sound hb).trans hline.1,hline.2⟩

def parameter (s g ν P H L : Fr) (e : Tangent) :=
  let c := nat 2+(s*g-nat 2)*L
  checkPass (s*(g*L+ν)) (H-c) (P-c) e

theorem parameter_sound {s g ν P H L : Fr} {e : Tangent}
    (h : parameter s g ν P H L e = true) : Success s.val g.val ν.val P.val H.val L.val := by
  unfold parameter at h
  simpa [charge,Success] using checkPass_sound h

end SingularValueBounds.KL.GeneralUpper
