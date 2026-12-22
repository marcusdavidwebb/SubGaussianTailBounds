import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Interpolation in the cubic spectral mean for weighted Gaussian integrals. -/
open Real Set
namespace SingularValueBounds.KL.GeneralUpper
noncomputable section

def jointCost (c x : ℝ) := c/x - log (1-x+c/x)
def residualCost (c x : ℝ) := jointCost c x + log (1-x)

private def slopeJ (c x : ℝ) := -c/x^2 + (1+c/x^2)/(1-x+c/x)
private def secondJ (c x : ℝ) :=
  (2*c*(c-x^2)^2 + 3*c^2*x + x^5)/(x^3*(c+x-x^2)^2)
private def slopeR (c x : ℝ) :=
  -(c*(c*(1-x)+x^3))/((1-x)*x^2*(c+x-x^2))

variable {c x : ℝ}

private lemma aux_pos (hc : 0 ≤ c) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < 1-x+c/x ∧ 0 < c+x-x^2 :=
  ⟨add_pos_of_pos_of_nonneg (sub_pos.mpr hx.2) (div_nonneg hc hx.1.le),
   by linarith [mul_pos hx.1 (sub_pos.mpr hx.2)]⟩

private lemma deriv_joint (hc : 0 ≤ c) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (jointCost c) (slopeJ c x) x := by
  have hi := hasDerivAt_id' x
  have h := (hasDerivAt_const x c).div hi hx.1.ne'
  convert! h.sub ((((hi.const_sub 1).add h).log (aux_pos hc hx).1.ne')) using 1
  simp only [slopeJ, Pi.add_apply, Pi.div_apply]
  ring

set_option maxHeartbeats 1000000 in
private lemma deriv_slopeJ (hc : 0 ≤ c) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (slopeJ c) (secondJ c x) x := by
  have hi := hasDerivAt_id' x
  obtain ⟨h1,h2⟩ := aux_pos hc hx
  have h0 := hx.1
  have ht := (hasDerivAt_const x c).div (hi.pow 2) (pow_ne_zero 2 hx.1.ne')
  have h := (hi.const_sub 1).add ((hasDerivAt_const x c).div hi hx.1.ne')
  convert! ((hasDerivAt_const x (-c)).div (hi.pow 2) (pow_ne_zero 2 hx.1.ne')).add
    ((ht.const_add 1).div h h1.ne') using 1
  simp only [secondJ, Pi.add_apply, Pi.div_apply, Pi.pow_apply]
  rw [show 1-x+c/x = (c+x-x^2)/x by field_simp; ring]
  field_simp
  ring

private lemma deriv_residual (hc : 0 ≤ c) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (residualCost c) (slopeR c x) x := by
  have h0 := hx.1
  have h1 := sub_pos.mpr hx.2
  have h2 := (aux_pos hc hx).2
  convert! (deriv_joint hc hx).add (((hasDerivAt_id' x).const_sub 1).log h1.ne') using 1
  unfold slopeJ slopeR
  rw [show 1-x+c/x = (c+x-x^2)/x by field_simp; ring]
  field_simp
  ring

theorem convex_joint (hc : 0 ≤ c) : ConvexOn ℝ (Ioo (0:ℝ) 1) (jointCost c) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo _ _)
    (fun _ hx => (deriv_joint hc hx).continuousAt.continuousWithinAt)
    (fun _ hx => (deriv_joint hc (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => (deriv_slopeJ hc (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have h : 0 < x := (show x ∈ Ioo (0:ℝ) 1 from interior_subset hx).1
  unfold secondJ
  positivity

theorem antitone_residual (hc : 0 ≤ c) :
    AntitoneOn (residualCost c) (Ioo (0:ℝ) 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
    (fun _ hx => (deriv_residual hc hx).continuousAt.continuousWithinAt)
    (fun _ hx => (deriv_residual hc (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hh : x ∈ Ioo (0:ℝ) 1 := interior_subset hx
  have h0 := hh.1
  have h1 := sub_pos.mpr hh.2
  have h2 := (aux_pos hc hh).2
  rw [slopeR, neg_div, neg_nonpos]
  positivity

lemma chord_inv {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (ha : 0 < a) (hb : 0 < b) : 1/(u*a+v*b) ≤ u*(1/a)+v*(1/b) := by
  have hpos : 0 < u*a+v*b := by
    rcases hu.eq_or_lt with h|h
    · have h' : 0 < v := by linarith
      positivity
    · positivity
  field_simp
  linarith only [congrArg (fun z : ℝ => z^2 * a*b) hs, mul_nonneg (mul_nonneg hu hv)
    (sq_nonneg (a-b))]

end
end SingularValueBounds.KL.GeneralUpper
