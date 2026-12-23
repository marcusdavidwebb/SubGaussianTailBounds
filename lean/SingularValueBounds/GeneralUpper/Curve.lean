import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# A common family of scalar inequalities for the determinant bounds

Write D = 1 - x E(x), N = D R(x) + k x. The weighted case takes R = E
and the unweighted case R = 1. The derivative of the score has positive
denominator D² R² N on the certified interval.
-/
open Real
namespace SingularValueBounds.KL.GeneralUpper

structure Curve (A : Type) where
  a : A
  b : A
  c : A
  d : A
  e : A
  u : A
  v : A
  w : A
  j : A
  h : A
  y : A
  k : A
  weighted : Bool

namespace Curve
variable {A B : Type}
def map (f : A → B) (p : Curve A) : Curve B :=
  ⟨f p.a, f p.b, f p.c, f p.d, f p.e, f p.u, f p.v, f p.w,
    f p.j, f p.h, f p.y, f p.k, p.weighted⟩

section
variable [Add A] [Sub A] [Mul A] [One A] [Zero A] (p : Curve A) (x : A)

def T := p.a + x*(p.b + x*(p.c + x*(p.d + x*p.e)))
def T' := p.b + x*((p.c+p.c)+x*((p.d+p.d+p.d)+x*(p.e+p.e+(p.e+p.e))))
def E := p.u + x*(p.v+x*p.w)
def E' := p.v+x*(p.w+p.w)
def D := 1 - x*p.E x
def D' := 0 - (p.E x+x*p.E' x)
def R := if p.weighted then p.E x else 1
def R' := if p.weighted then p.E' x else 0
def N := p.D x*p.R x+p.k*x
def N' := p.D' x*p.R x+p.D x*p.R' x+p.k

def numerator (m : A) :=
  let D := p.D x
  let R := p.R x
  let N := p.N x
  let D' := p.D' x
  let R' := p.R' x
  let N' := p.N' x
  ((p.T' x-m)*D*D + (p.j-p.y)*D'*D - p.h*x*((D+D)-x*D')) * R*R*N +
    p.y*D*D*(N'*R*R - N*(R'*R+p.k*(R-x*R')))

end

noncomputable def score (p : Curve ℝ) (x : ℝ) :=
  p.T x + p.j*log (p.D x) - p.h*x^2/p.D x +
    p.y*(log (p.N x / (p.R x*p.D x)) - p.k*x/p.R x)

noncomputable def slope (p : Curve ℝ) (x : ℝ) :=
  p.T' x + p.j*(p.D' x/p.D x) -
    (2*x*p.h*p.D x-p.h*x^2*p.D' x)/(p.D x)^2 +
    p.y*(p.N' x/p.N x-p.R' x/p.R x-p.D' x/p.D x -
      (p.k*p.R x-p.k*x*p.R' x)/(p.R x)^2)

variable {p : Curve ℝ} {x : ℝ}

lemma deriv_T (p : Curve ℝ) (x : ℝ) : HasDerivAt p.T (p.T' x) x := by
  have hx := hasDerivAt_id' x
  have h := (hx.mul_const p.e).const_add p.d
  convert! (hx.mul ((hx.mul ((hx.mul h).const_add p.c)).const_add p.b)).const_add p.a using 1
  simp only [T', Pi.mul_apply]
  ring

lemma deriv_E (p : Curve ℝ) (x : ℝ) : HasDerivAt p.E (p.E' x) x := by
  have hx := hasDerivAt_id' x
  convert! (hx.mul ((hx.mul_const p.w).const_add p.v)).const_add p.u using 1
  unfold E'
  ring

lemma deriv_D (p : Curve ℝ) (x : ℝ) : HasDerivAt p.D (p.D' x) x := by
  simpa only [D', one_mul, zero_sub] using!
    ((hasDerivAt_id' x).mul (p.deriv_E x)).const_sub 1

lemma deriv_R (p : Curve ℝ) (x : ℝ) : HasDerivAt p.R (p.R' x) x := by
  unfold R R'
  cases hw : p.weighted
  · simpa only [Bool.false_eq_true, ↓reduceIte] using! hasDerivAt_const x (1:ℝ)
  · simpa only [↓reduceIte] using! p.deriv_E x

lemma deriv_N (p : Curve ℝ) (x : ℝ) : HasDerivAt p.N (p.N' x) x := by
  simpa only [N', mul_one] using! ((p.deriv_D x).mul (p.deriv_R x)).add
    ((hasDerivAt_id' x).const_mul p.k)

set_option maxHeartbeats 800000 in
lemma deriv_score (hD : 0 < p.D x) (hR : 0 < p.R x) (hN : 0 < p.N x) :
    HasDerivAt p.score (p.slope x) x := by
  have hx := hasDerivAt_id' x
  have h₁ := ((p.deriv_T x).add (((p.deriv_D x).log hD.ne').const_mul p.j)).sub
    ((((hx.pow 2).const_mul p.h).div (p.deriv_D x) hD.ne'))
  have h₂ := ((p.deriv_N x).div ((p.deriv_R x).mul (p.deriv_D x)) (mul_pos hR hD).ne').log
    (div_pos hN (mul_pos hR hD)).ne'
  have h₃ := (hx.const_mul p.k).div (p.deriv_R x) hR.ne'
  convert! h₁.add ((h₂.sub h₃).const_mul p.y) using 1
  simp only [slope, Pi.mul_apply, Pi.pow_apply, Pi.div_apply]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma numerator_eq (m : ℝ) (hD : 0 < p.D x) (hR : 0 < p.R x) (hN : 0 < p.N x) :
    p.numerator x m = (p.slope x-m) * ((p.D x)^2*(p.R x)^2*p.N x) := by
  unfold numerator slope
  field_simp
  ring

end Curve
end SingularValueBounds.KL.GeneralUpper
