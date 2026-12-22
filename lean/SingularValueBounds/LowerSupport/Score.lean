import SingularValueBounds.LowerSupport.Basic
import SingularValueBounds.GeneralUpper.CurveEvidence

/-!
# A derivative check for an affine support

The logarithm occurs only in the test at an endpoint. The derivative
has the positive denominator D in the ordinary case and D³ E³ in the
weighted case, where D = 1 − x E.
-/
open Real Set
namespace SingularValueBounds.LowerSupport
open KL.GeneralUpper

structure Form (A : Type) where
  s : A
  u : A
  v : A
  w : A
  e : A
  h : A
  c : A

namespace Form
variable {A B : Type}

def map (f : A → B) (p : Form A) : Form B :=
  ⟨f p.s, f p.u, f p.v, f p.w, f p.e, f p.h, f p.c⟩

section
variable [Add A] [Sub A] [Mul A] [One A] [Zero A] (p : Form A) (x : A)

def T := x*(p.s+x*(p.u+x*(p.v-x*p.w)))
def E := p.s+p.s+x*(p.e-x*(p.s+p.s+(p.s+p.s)))
def D := 1-x*p.E x
def T' := p.s+x*(p.u+p.u+x*(p.v+p.v+p.v-x*(p.w+p.w+(p.w+p.w))))
def E' := p.e-x*((p.s+p.s+(p.s+p.s))+(p.s+p.s+(p.s+p.s)))
def D' := 0-(p.E x+x*p.E' x)

def plain (m : A) :=
  let g := (p.T' x-m)*p.D x
  g+g+p.D' x

def weighted (m : A) :=
  let D := p.D x
  let E := p.E x
  let D' := p.D' x
  let L := p.h*x*(D+D-x*D')
  let R := p.c*x*((D-x*D')*(E*E+(1+1))*E-(x+x)*D*p.E' x)
  ((p.plain x m)*D-(L+L))*D*E*E*E - (R+R+(R+R))

end

noncomputable section
def score (p : Form ℝ) (x : ℝ) :=
  p.T x + log (p.D x)/2 - p.h*x^2/p.D x -
    p.c*x^2*(1+2/(p.E x)^2)/(p.D x)^2

def slope (p : Form ℝ) (x : ℝ) :=
  p.T' x + p.D' x/p.D x/2 -
    p.h*(2*x*p.D x-x^2*p.D' x)/p.D x^2 -
    p.c*((2*x*(1+2/p.E x^2)-4*x^2*p.E' x/p.E x^3)*p.D x -
      2*x^2*(1+2/p.E x^2)*p.D' x)/p.D x^3

variable {p : Form ℝ} {x : ℝ}

lemma deriv_T (p : Form ℝ) (x : ℝ) : HasDerivAt p.T (p.T' x) x := by
  have h := hasDerivAt_id' x
  have h₀ := (h.mul_const p.w).const_sub p.v
  convert! h.mul ((h.mul ((h.mul h₀).const_add p.u)).const_add p.s) using 1
  simp only [T',Pi.mul_apply]
  ring

lemma deriv_E (p : Form ℝ) (x : ℝ) : HasDerivAt p.E (p.E' x) x := by
  have h := hasDerivAt_id' x
  convert! (h.mul ((h.mul_const (p.s+p.s+(p.s+p.s))).const_sub p.e)).const_add (p.s+p.s) using 1
  unfold E'
  ring

lemma deriv_D (p : Form ℝ) (x : ℝ) : HasDerivAt p.D (p.D' x) x := by
  simpa only [D',zero_sub,one_mul] using!
    ((hasDerivAt_id' x).mul (deriv_E p x)).const_sub 1

set_option maxHeartbeats 1000000 in
lemma deriv_score (hD : 0 < p.D x) (hE : 0 < p.E x ∨ p.c = 0) :
    HasDerivAt p.score (p.slope x) x := by
  have hx := hasDerivAt_id' x
  have hd := p.deriv_D x
  have he := p.deriv_E x
  have hl := ((p.deriv_T x).add ((hd.log hD.ne').div_const 2)).sub
    (((hx.pow 2).const_mul p.h).div hd hD.ne')
  rcases hE with hE|h
  · have hr := (hasDerivAt_const x 2).div (he.pow 2) (pow_ne_zero 2 hE.ne')
    have hh := (((hx.pow 2).const_mul p.c).mul (hr.const_add 1)).div (hd.pow 2)
      (pow_ne_zero 2 hD.ne')
    convert! hl.sub hh using 1
    simp only [slope, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    field_simp
    ring
  · unfold score slope
    simp only [h,zero_mul,zero_div,sub_zero]
    convert! hl using 1
    simp only [Pi.pow_apply]
    ring

lemma plain_derivative {m : ℝ} (hh : p.h = 0) (hc : p.c = 0) (hD : 0 < p.D x) :
    p.plain x m = (p.slope x-m)*(2*p.D x) := by
  simp only [plain,slope,hh,hc,zero_mul,zero_div,sub_zero]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma weighted_derivative {m : ℝ} (hD : 0 < p.D x) (hE : 0 < p.E x) :
    p.weighted x m = (p.slope x-m)*(2*p.D x^3*p.E x^3) := by
  unfold weighted plain slope
  field_simp
  ring

end
end Form
end SingularValueBounds.LowerSupport
