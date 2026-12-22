import SingularValueBounds.GeneralUpper.CurvePack

/-! Enclosure of the logarithms at a selected endpoint of a spectral interval. -/
open Real Set
namespace SingularValueBounds.KL.GeneralUpper.Curve
open Pack

def frac (G : Grid) (p : Curve ℤ) := p.map (rational G)

def valueAt (p : Curve Fr) (x l r : Fr) :=
  p.T x + p.j*l - p.h*x*x/p.D x + p.y*(r-p.k*x/p.R x)

def endpoint (p : Curve Fr) (x l r : Fr) :=
  Fr.le 0 p.j && Fr.le 0 p.y &&
    Fr.certLog 128 (p.D x) l &&
    (Fr.le 0 (-p.y) || Fr.certLog 128 (p.N x/(p.R x*p.D x)) r)

private lemma val_T (p : Curve Fr) (x : Fr) : (p.T x).val = (p.map Fr.val).T x.val := by
  simp [map,T]

private lemma val_D (p : Curve Fr) (x : Fr) : (p.D x).val = (p.map Fr.val).D x.val := by
  simp [map,D,E]

private lemma val_R (p : Curve Fr) (x : Fr) : (p.R x).val = (p.map Fr.val).R x.val := by
  simp [map,R,E,apply_ite Fr.val]
  rfl

private lemma val_N (p : Curve Fr) (x : Fr) : (p.N x).val = (p.map Fr.val).N x.val := by
  simp [N,val_D,val_R,map]

theorem frac_real {G : Grid} (p : Curve ℤ) (hs : 0 < G.scale) :
    (p.frac G).map Fr.val = p.real G := by
  simp [frac, real, map, rational, Fr.val_mk _ hs]

theorem endpoint_sound {p : Curve Fr} {x l r : Fr} (h : endpoint p x l r = true) :
    (p.valueAt x l r).val ≤ (p.map Fr.val).score x.val := by
  simp only [endpoint, Bool.and_eq_true, Bool.or_eq_true, Fr.le_iff, Fr.val_zero,
    Fr.val_neg] at h
  obtain ⟨⟨⟨hj,hy⟩,hd⟩,hr⟩ := h
  have h₁ := Fr.certLog_sound (by decide) hd
  rw [val_D] at h₁
  simp only [valueAt, Fr.val_add, Fr.val_mul, Fr.val_sub, Fr.val_div, val_T, val_D,
    val_R, score, ← mul_assoc, sq]
  apply add_le_add
  · apply sub_le_sub
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hj)
    · exact le_rfl
  rcases hr with h₀|hr
  · change p.y.val*_ ≤ p.y.val*_
    rw [show p.y.val=0 by linarith, zero_mul, zero_mul]
  have h₂ := Fr.certLog_sound (by decide) hr
  rw [Fr.val_div, Fr.val_mul, val_N, val_R, val_D] at h₂
  exact mul_le_mul_of_nonneg_left (sub_le_sub h₂ le_rfl) hy

def gapCheck (p : Curve Fr) (b : Fr) :=
  Fr.lt 0 (p.D b) && Fr.lt 0 (p.R b)

theorem gapCheck_sound {p : Curve Fr} {b : Fr} (h : gapCheck p b = true) :
    0 < (p.map Fr.val).D b.val ∧ 0 < (p.map Fr.val).R b.val := by
  simpa only [gapCheck, Bool.and_eq_true, Fr.lt_iff, Fr.val_zero, val_D, val_R] using h

end SingularValueBounds.KL.GeneralUpper.Curve
