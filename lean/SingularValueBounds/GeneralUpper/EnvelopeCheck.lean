import SingularValueBounds.GeneralUpper.CurveEvidence
import SingularValueBounds.GeneralUpper.Envelope

/-! Reading the scalar curve certificates as constraints on the spectral sums. -/
open Set Real
namespace SingularValueBounds.KL.GeneralUpper
noncomputable section

structure Piece where
  left : Curve.Evidence
  right : Curve.Evidence

end
open Fr (nat)

def supportCurve (s α j h y l a m B d z : Fr) (small : Bool) : Curve Fr :=
  ⟨0, j*s, B-d*a+z*((if small then 0 else 1)-m),
    d+(if small then nat 8*z else 0), if small then -(nat 16*z) else 0,
    nat 2*s, nat 2*(s*a+α), -(nat 4*s), j/nat 2, h, y/nat 2, nat 2*l,
    !(y.le 0)⟩

def checkSupport (s α j h y l r a m B d z : Fr) (e : Piece) :=
  Fr.le 0 y && Fr.le 0 z &&
  (supportCurve s α j h y l a m B d z true).verify 0 (1/nat 4) e.left &&
  (supportCurve s α j h y l a m B d z false).verify (1/nat 4) r e.right

private lemma scores {s α j h y l x a m B d z : ℝ} {f : Curve ℝ}
    (hx : 0 < x) (ht : f.T x = x^2*(B+d*(x-a)+z*(phi x-m))+j*s*x)
    (hd : f.D x = 1-tilt s α a x) (hj : f.j = j/2) (hh : f.h = h) (hy : f.y = y/2)
    (hl : f.k = 2*l) (hr : y = 0 ∨ x*f.R x = tilt s α a x)
    (hv : f.ValidAt x) :
    tilt s α a x < 1 ∧ (y = 0 ∨ 0 < tilt s α a x) ∧
      price s j h y l x (tilt s α a x) ≤ x^2*(B+d*(x-a)+z*(phi x-m)) := by
  obtain ⟨hD,hR,hN,hscore⟩ := hv
  rw [Curve.score, ht, hj, hh, hy, hl, hd] at hscore
  refine ⟨by linarith,?_,?_⟩
  · rcases hr with h|h
    · exact Or.inl h
    exact Or.inr (h ▸ mul_pos hx hR)
  unfold price
  rcases hr with h|h
  · rw [h] at hscore ⊢
    simp only [div_eq_mul_inv] at hscore ⊢
    linarith only [hscore]
  have he : residualCost (2*l*x^2) (tilt s α a x) =
      2*l*x/f.R x - log (f.N x/(f.R x*(1-tilt s α a x))) := by
    have heq : 2*l*x^2 / tilt s α a x = 2*l*x/f.R x := by
      rw [← h]; field_simp
    unfold residualCost jointCost
    rw [heq, ← hd, Curve.N, hl,
      Real.log_div (by rw [← hl]; exact hN.ne')
        (mul_pos hR hD).ne', Real.log_mul hR.ne' hD.ne',
      show f.D x + 2*l*x/f.R x = (f.D x*f.R x+2*l*x)/f.R x by field_simp,
      Real.log_div (by rw [← hl]; exact hN.ne') hR.ne']
    ring
  rw [he]
  simp only [div_eq_mul_inv] at hscore ⊢
  linarith only [hscore]

set_option maxHeartbeats 1000000 in
theorem checkSupport_sound {s α j h y l r a m B d z : Fr} {e : Piece}
    (hc : checkSupport s α j h y l r a m B d z e = true) :
    0 ≤ z.val ∧ support s.val α.val j.val h.val y.val l.val r.val a.val m.val
      B.val d.val z.val := by
  simp only [checkSupport, Bool.and_eq_true, Fr.le_iff, Fr.val_zero] at hc
  obtain ⟨⟨⟨hy,hz⟩,h0⟩,h1⟩ := hc
  refine ⟨hz,?_⟩
  intro x hx hr
  obtain ⟨small,hx',hvalid⟩ : ∃ small : Bool,
      (if small then x ≤ 1/4 else 1/4 ≤ x) ∧
        ((supportCurve s α j h y l a m B d z small).map Fr.val).ValidAt x := by
    rcases le_total x (1/4) with h|h
    · exact ⟨true,h,Curve.verify_sound h0 x (by norm_num; exact ⟨hx.le,h⟩)⟩
    · exact ⟨false,h,Curve.verify_sound h1 x (by norm_num; exact ⟨h,hr⟩)⟩
  apply scores hx _ _ _ _ _ _ _ hvalid
  · cases small
    · simp only [Bool.false_eq_true,↓reduceIte] at hx'
      have hh : max (1-4*x) 0 = 0 := max_eq_right (by linarith)
      simp [supportCurve, Curve.map, Curve.T, phi, hh]
      ring
    · simp only [↓reduceIte] at hx'
      have hh : max (1-4*x) 0 = 1-4*x := max_eq_left (by linarith)
      simp [supportCurve, Curve.map, Curve.T, phi, hh]
      ring
  · simp [supportCurve,Curve.map,Curve.D,Curve.E,tilt]
    ring
  · norm_num [supportCurve,Curve.map]
  · rfl
  · norm_num [supportCurve,Curve.map]
  · norm_num [supportCurve,Curve.map]
  · by_cases h0 : y.val = 0
    · exact Or.inl h0
    right
    have h : y.le 0 = false := Bool.eq_false_iff.mpr (by
      rw [Ne,Fr.le_iff,Fr.val_zero]; exact not_le.mpr (lt_of_le_of_ne hy (Ne.symm h0)))
    simp [supportCurve, Curve.map, Curve.R, Curve.E, h, tilt]
    ring

end SingularValueBounds.KL.GeneralUpper
