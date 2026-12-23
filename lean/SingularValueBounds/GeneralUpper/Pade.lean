import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A rational lower bound for the exponential

The [3/4] Padé approximant has a simple signed derivative after division
by the exponential. Subdivision of the argument gives inexpensive exact
one-sided certificates for logarithms and exponentials.
-/
open Real Set
namespace SingularValueBounds.KL.GeneralUpper.Pade
noncomputable section

def P (x : ℝ) := 4*(210+90*x+15*x^2+x^3)
def Q (x : ℝ) := 840-480*x+120*x^2-16*x^3+x^4

lemma Q_pos (x : ℝ) : 0 < Q x := by
  rw [show Q x = 56 + 16*(x-5)^2 + 8*(x-4)^2 + (x-4)^4 by unfold Q; ring]
  positivity

private def F (x : ℝ) := P x / Q x * exp (-x)

set_option maxHeartbeats 600000 in
private lemma deriv_F (x : ℝ) :
    HasDerivAt F (-4*x^7 / (Q x)^2 * exp (-x)) x := by
  have h := hasDerivAt_id' x
  have hP := (((((h.const_mul 90).const_add 210).add ((h.pow 2).const_mul 15)).add
    (h.pow 3)).const_mul 4)
  have hQ := (((((h.const_mul 480).const_sub 840).add ((h.pow 2).const_mul 120)).sub
    ((h.pow 3).const_mul 16)).add (h.pow 4))
  convert! (hP.div hQ (Q_pos x).ne').mul h.neg.exp using 1
  simp only [Q, Pi.pow_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  have hq := (Q_pos x).ne'
  unfold Q at hq
  field_simp
  ring

lemma lower (x : ℝ) : P x / Q x ≤ exp x := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (deriv_F x).continuousAt)
  have hf : Differentiable ℝ F := fun x => (deriv_F x).differentiableAt
  have hmax : F x ≤ F 0 := by
    rcases le_total x 0 with h|h
    · have hh : MonotoneOn F (Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic _) hc.continuousOn hf.differentiableOn
        intro u hu
        have hu' : u ≤ 0 := mem_Iic.mp (interior_subset hu)
        rw [(deriv_F u).deriv, show -4*u^7 = 4*(-u)^7 by ring]
        have := neg_nonneg.mpr hu'
        positivity
      exact hh h (mem_Iic.mpr le_rfl) h
    · have hh : AntitoneOn F (Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn hf.differentiableOn
        intro u hu
        have hu' : 0 ≤ u := interior_subset hu
        rw [(deriv_F u).deriv, neg_mul, neg_div, neg_mul, neg_nonpos]
        positivity
      exact hh (mem_Ici.mpr le_rfl) h h
  rw [show F 0 = 1 by norm_num [F,P,Q], F, exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _), one_mul] at hmax
  exact hmax

theorem scaled {x : ℝ} (n : ℕ) (hp : 0 ≤ P x) :
    P x ^ n / Q x ^ n ≤ exp (n*x) := by
  rw [← div_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (div_nonneg hp (Q_pos _).le) (lower _) _

end
end SingularValueBounds.KL.GeneralUpper.Pade
