import SingularValueBounds.Scalar.CauchySchwarz

/-!
# Exponential bounds on clipped observables

A pointwise exponential tangent gives both the ordinary entropy bound
and its version with a floor. The ordinary test first moves a quadratic
weight outside the exponential by Cauchy–Schwarz. The weighted Gaussian
test has already absorbed that weight.
-/

namespace SingularValueBounds.LowerEntropy

open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U V : Ω → ℝ} {a d : ℝ}

/-- Exponential comparison after weighting by a mean-one density. -/
structure Test (μ : Measure Ω) (U V : Ω → ℝ) (a d : ℝ) : Prop where
  positive : 0 < d
  integrable : Integrable (fun ω => U ω*exp (V ω/d)) μ
  bound : (∫ ω, U ω*exp (V ω/d) ∂μ) ≤ exp (a/d)

lemma ordinary_test {M θ J : ℝ} (hθ : 0 < θ) (hM : 0 < M)
    (hU : MemLp U 2 μ) (h₂ : (∫ ω, U ω^2 ∂μ) ≤ M)
    (hi : Integrable (fun ω => exp (θ*V ω)) μ)
    (he : (∫ ω, exp (θ*V ω) ∂μ) ≤ exp J)
    (hc : J + log M ≤ θ*a) :
    Test μ U V a (2/θ) := by
  let Y := fun ω => exp (V ω/(2/θ))
  have heq (ω : Ω) : Y ω ^ 2 = exp (θ*V ω) := by
    unfold Y
    rw [sq, ← exp_add]
    congr 1
    field_simp
    ring
  have hmeas : AEMeasurable Y μ := by
    have h : AEMeasurable V μ := by
      have hh := hi.aemeasurable.log.div_const θ
      simpa only [log_exp, mul_div_cancel_left₀ _ hθ.ne'] using hh
    exact (h.div_const _).exp
  have hy : MemLp Y 2 μ := by
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    simp_rw [heq]
    exact hi
  refine ⟨by positivity, hU.integrable_mul hy, ?_⟩
  have hs := integral_mul_sq_le hU hy
  simp_rw [heq] at hs
  have hb := hs.trans (mul_le_mul h₂ he (integral_nonneg fun _ => exp_nonneg _) hM.le)
  refine le_of_sq_le_sq (hb.trans ?_) (exp_nonneg _)
  rw [sq, ← exp_add, mul_comm M, ← exp_log hM, ← exp_add, exp_le_exp]
  simpa only [show a/(2/θ)+a/(2/θ) = θ*a by field_simp; ring] using hc

private lemma hinge {d : ℝ} (hd : 0 < d) (a u v : ℝ) :
    max v (a-u*d) ≤ a-u*d + d*exp (u-1-a/d)*exp (v/d) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (u-1-a/d+v/d)) hd.le
  rw [exp_add (u-1-a/d)] at h
  have he : d*(u-1-a/d+v/d+1) = v-(a-u*d) := by field_simp; ring
  rw [he] at h
  exact max_le (by linarith) (le_add_of_nonneg_right (by positivity))

namespace Test

variable (h : Test μ U V a d) (h₀ : ∀ ω, 0 ≤ U ω) (hU : Integrable U μ)
    (hm : (∫ ω, U ω ∂μ) = 1)

include h h₀ hU hm

/-- The clipped observable need only be integrable after weighting. -/
lemma clipped (u : ℝ) (hi : Integrable (fun ω => U ω*max (V ω) (a-u*d)) μ) :
    (∫ ω, U ω*max (V ω) (a-u*d) ∂μ) ≤ a+d*(exp (u-1)-u) := by
  let p := d*exp (u-1-a/d)
  have hi₁ := hU.mul_const (a-u*d)
  have hi₂ := h.integrable.const_mul p
  have ht := integral_mono hi (hi₁.add hi₂) (fun ω => by
    simp only [Pi.add_apply, p]
    linarith only [mul_le_mul_of_nonneg_left (hinge h.positive a u (V ω)) (h₀ ω)])
  rw [integral_add' hi₁ hi₂, integral_mul_const, integral_const_mul, hm] at ht
  have hp : 0 ≤ p := mul_nonneg h.positive.le (exp_nonneg _)
  refine ht.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h.bound hp)).trans_eq ?_)
  rw [show p = d*exp (u-1-a/d) from rfl, mul_assoc, ← exp_add, sub_add_cancel]
  ring

lemma mean (hi : Integrable (fun ω => U ω*V ω) μ) :
    (∫ ω, U ω*V ω ∂μ) ≤ a := by
  have hi₁ := hU.mul_const (a-1*d)
  have hi₂ := h.integrable.const_mul (d*exp (1-1-a/d))
  have ht := integral_mono hi (hi₁.add hi₂) (fun ω => by
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (hinge h.positive a 1 (V ω))) (h₀ ω)])
  rw [integral_add' hi₁ hi₂, integral_mul_const, integral_const_mul, hm] at ht
  refine ht.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h.bound
    (mul_nonneg h.positive.le (exp_nonneg _)))).trans_eq ?_)
  rw [mul_assoc d, ← exp_add, sub_add_cancel, sub_self, exp_zero]
  ring

end Test

lemma floor_round : exp ((0.6:ℝ)-1)-0.6 ≤ 0.071 := by
  rw [show (0.6:ℝ)-1 = -0.4 by norm_num, exp_neg]
  have ht := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.4 by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

end SingularValueBounds.LowerEntropy
