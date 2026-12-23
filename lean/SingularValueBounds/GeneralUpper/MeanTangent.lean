import SingularValueBounds.GeneralUpper.MeanTest

/-!
# Supporting lines for the mean test

The expression (exp w - 1 - w) / w is the integral of exp (v w) - 1
over 0 ≤ v ≤ 1. We compare its primitive directly with the primitive of
the tangent. This leaves two finite inequalities at a positive test point.
-/

open Real Set
namespace SingularValueBounds.KL.GeneralUpper

noncomputable def psi (w : ℝ) := (exp w-1-w)/w

lemma psi_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ psi w :=
  div_nonneg (by linarith [Real.add_one_le_exp w]) hw.le

set_option maxHeartbeats 800000 in
private lemma psi_line {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    ((2-t)*exp t-2-t)/t + w*((t-1)*exp t + 1)/t^2 ≤ psi w := by
  let f (v : ℝ) := t^2*(exp (w*v)-1) - t*w*(exp (t*v)-1) -
    w*(w-t)*((t*v-1)*exp (t*v)+1)
  have hd (v : ℝ) : HasDerivAt f
      (w*t^2*(exp (w*v)-exp (t*v)*(1+v*(w-t)))) v := by
    have hv := hasDerivAt_id' v
    have he := (hv.const_mul t).exp
    have h₁ := (((hv.const_mul w).exp.sub_const 1).const_mul (t^2)).sub
      ((he.sub_const 1).const_mul (t*w))
    have h₂ := (((((hv.const_mul t).sub_const 1).mul he).add_const 1).const_mul (w*(w-t)))
    convert! h₁.sub h₂ using 1
    ring
  have hm := monotone_of_hasDerivAt_nonneg hd (by
    intro v
    change 0 ≤ w*t^2*(exp (w*v)-exp (t*v)*(1+v*(w-t)))
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, show w*v=t*v+v*(w-t) by ring, exp_add, add_comm 1]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_nonneg _))
  have h := hm (show (0:ℝ) ≤ 1 by norm_num)
  simp only [f,mul_zero,mul_one,exp_zero] at h
  unfold psi
  field_simp
  linarith only [h]

def Pass (A B Z : ℝ) : Prop :=
  Z ≤ 1 ∧ ∀ w : ℝ, 0 < w → w*B ≤ (w+A)*(1+(1-Z)*psi w)

def Lines (A B δ t z : ℝ) : Prop :=
  B ≤ 1+δ*(z-1+A*((t-1)*z+1)/t^2) ∧
  0 ≤ A+δ*((1-t)*z-1+A*((2-t)*z-2-t)/t)

lemma pass_of_lines {A B Z δ t : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (ht : 0 < t)
    (hz : δ ≤ 1-Z) (h : Lines A B δ t (exp t)) : Pass A B Z := by
  refine ⟨by linarith, ?_⟩
  intro w hw
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w-t)) (Real.exp_nonneg t)
  rw [← Real.exp_add, show t+(w-t)=w by ring] at he
  have hψ := psi_line hw ht
  have hid : w*psi w = exp w-1-w := mul_div_cancel₀ _ hw.ne'
  obtain ⟨h1,h2⟩ := h
  simp only [div_eq_mul_inv] at h1 h2 hψ
  linarith only [mul_le_mul_of_nonneg_left h1 hw.le, h2,
    mul_le_mul_of_nonneg_left he hδ, mul_le_mul_of_nonneg_left hψ (mul_nonneg hδ hA),
    congrArg (fun z => δ*z) hid,
    mul_le_mul_of_nonneg_right hz (mul_nonneg (add_nonneg hw.le hA) (psi_nonneg hw))]

lemma Pass.mono {A B Z A' B' Z' : ℝ} (h : Pass A B Z)
    (ha : 0 ≤ A) (hA : A ≤ A') (hB : B' ≤ B) (hZ : Z' ≤ Z) : Pass A' B' Z' := by
  refine ⟨hZ.trans h.1, ?_⟩
  intro w hw
  have := psi_nonneg hw
  have := sub_nonneg.mpr h.1
  refine le_trans (mul_le_mul_of_nonneg_left hB hw.le) ((h.2 w hw).trans ?_)
  gcongr
  linarith

noncomputable def charge (s g L : ℝ) := 2+(s*g-2)*L
def Success (s g ν P H L : ℝ) :=
  Pass (s*(g*L+ν)) (exp (H-charge s g L)) (exp (P-charge s g L))

private lemma exp_chord_mean {a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (s g C : ℝ) :
    exp (C-charge s g (u*a+v*b)) ≤ u*exp (C-charge s g a)+v*exp (C-charge s g b) := by
  have h := convexOn_exp.2 (mem_univ (C-charge s g a)) (mem_univ (C-charge s g b)) hu hv hs
  simp only [smul_eq_mul] at h
  rw [show u*(C-charge s g a)+v*(C-charge s g b) = C-charge s g (u*a+v*b) by
    unfold charge; linarith only [congrArg (fun z => z*(C-2)) hs]] at h
  exact h

lemma Success.right {s g ν P H a L : ℝ} (h : Success s g ν P H a)
    (hs : 0 < s) (hg : 0 < g) (hν : 0 ≤ ν) (ha : 0 < a)
    (hsg : 2 ≤ s*g) (hl : a ≤ L) : Success s g ν P H L := by
  have hc : charge s g a ≤ charge s g L :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hsg))
  exact Pass.mono h (by positivity) (by gcongr) (by gcongr) (by gcongr)

set_option maxHeartbeats 1000000 in
lemma Success.between {s g ν P H a b L : ℝ} (h : Success s g ν P H a)
    (h' : Success s g ν P H b) (hs : 0 < s) (hg : 0 < g) (hν : 0 ≤ ν)
    (ha : 0 < a) (hl : L ∈ Icc a b) : Success s g ν P H L := by
  rcases le_total 2 (s*g) with hx|hx
  · exact h.right hs hg hν ha hx hl.1
  have hab := hl.1.trans hl.2
  rw [← segment_eq_Icc hab] at hl
  obtain ⟨u,v,hu,hv,hsum,he⟩ := hl
  simp only [smul_eq_mul] at he
  subst L
  have hz := exp_chord_mean (a:=a) (b:=b) hu hv hsum s g P
  have hb := exp_chord_mean (a:=a) (b:=b) hu hv hsum s g H
  have hle : exp (P-charge s g a) ≤ exp (P-charge s g b) := by
    apply exp_le_exp.mpr
    unfold charge
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab)]
  refine ⟨hz.trans (by linarith only [mul_le_mul_of_nonneg_left h.1 hu,
    mul_le_mul_of_nonneg_left h'.1 hv,hsum]),?_⟩
  intro w hw
  have hp := psi_nonneg hw
  let F (t : ℝ) := w+s*(g*t+ν)
  have hf : 0 ≤ F (u*a+v*b) := by
    have := ha.trans_le hab
    unfold F
    positivity
  have hdiff : F a ≤ F b := by unfold F; gcongr
  have hlin : F (u*a+v*b) = u*F a+v*F b := by
    unfold F
    linarith only [congrArg (fun z => z*(w+s*ν)) hsum]
  have hcross : (u*F a+v*F b)*(u*exp (P-charge s g a)+v*exp (P-charge s g b)) ≤
      u*F a*exp (P-charge s g a)+v*F b*exp (P-charge s g b) := by
    linarith only [mul_nonneg (mul_nonneg hu hv)
      (mul_nonneg (sub_nonneg.mpr hdiff) (sub_nonneg.mpr hle)),
      congrArg (fun z => z*(u*F a*exp (P-charge s g a)+v*F b*exp (P-charge s g b))) hsum]
  have hcomb := (mul_le_mul_of_nonneg_left hz hf).trans (hlin.symm ▸ hcross)
  unfold F at hlin hcomb
  linarith only [mul_le_mul_of_nonneg_left hb hw.le,
    mul_le_mul_of_nonneg_left (h.2 w hw) hu, mul_le_mul_of_nonneg_left (h'.2 w hw) hv,
    mul_le_mul_of_nonneg_left hcomb hp, congrArg (fun z => z*(1+psi w)) hlin, hsum,
    congrArg (fun z => z*w) hsum]

end SingularValueBounds.KL.GeneralUpper
