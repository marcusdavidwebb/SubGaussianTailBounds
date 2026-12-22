import SingularValueBounds.QuadraticForms.GaussianMoments
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Gaussian moments of arbitrary even order -/
open MeasureTheory ProbabilityTheory Filter Topology
namespace SingularValueBounds.KL
noncomputable section

theorem iteratedDeriv_linear_factor {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    iteratedDeriv (k+1) (fun t => t * f t) 0 = (k+1 : ℝ) * iteratedDeriv k f 0 := by
  induction k generalizing f with
  | zero =>
    simpa using! ((hasDerivAt_id' (0:ℝ)).mul hf.differentiableAt.hasDerivAt).deriv
  | succ k ih =>
    have he : deriv (fun t => t * f t) =ᶠ[𝓝 (0:ℝ)] (fun t => f t + t * deriv f t) := by
      filter_upwards [hf.eventually_analyticAt] with x hx
      simpa using! ((hasDerivAt_id' x).mul hx.differentiableAt.hasDerivAt).deriv
    have hdiff : AnalyticAt ℝ (fun t => t * deriv f t) 0 := analyticAt_id.mul hf.deriv
    rw [iteratedDeriv_succ', (he.iteratedDeriv (k+1)).eq_of_nhds,
      iteratedDeriv_fun_add hf.contDiffAt hdiff.contDiffAt, ih hf.deriv, iteratedDeriv_succ']
    push_cast
    ring

def oddProduct : ℕ → ℝ
  | 0 => 1
  | k+1 => (2*(k:ℝ)+1)*oddProduct k

lemma oddProduct_pos (k : ℕ) : 0 < oddProduct k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => rw [oddProduct]; positivity

lemma gaussian_exp_derivative (v : ℝ) (k : ℕ) :
    iteratedDeriv (2*k) (fun t : ℝ => Real.exp (v * t^2 / 2)) 0 =
      oddProduct k * v ^ k := by
  let f (t : ℝ) := Real.exp (v * t^2 / 2)
  have hf : AnalyticAt ℝ f 0 := by unfold f; fun_prop
  have hder : deriv f = fun t => v * (t * f t) := by
    funext t
    convert! ((((hasDerivAt_id' t).pow 2).const_mul v).div_const 2).exp.deriv using 1
    simp only [f, Pi.pow_apply]
    ring
  change iteratedDeriv (2*k) f 0 = _
  induction k with
  | zero => simp [f, oddProduct]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, iteratedDeriv_succ', hder,
      iteratedDeriv_const_mul_field v (fun t => t * f t), iteratedDeriv_linear_factor hf, ih,
      oddProduct, pow_succ]
    push_cast
    ring

theorem gaussian_linear_even {ι : Type*} [Fintype ι] (a : ι → ℝ) (k : ℕ) :
    (∫ g, (∑ i, a i * g i) ^ (2*k) ∂standardGaussian ι) =
      oddProduct k * (∑ i, a i ^ 2)^k := by
  let Y := fun g : ι → ℝ => ∑ i, a i * g i
  have hz : 0 ∈ interior (integrableExpSet Y (standardGaussian ι)) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Eventually.of_forall
    intro t
    change Integrable (fun g => Real.exp (t * Y g)) (standardGaussian ι)
    simpa only [Y, Finset.mul_sum, mul_assoc] using
      standardGaussian_integrable_exp_sum (fun i => t * a i)
  have heq : mgf Y (standardGaussian ι) =
      fun t => Real.exp ((∑ i, a i ^ 2) * t ^ 2 / 2) := by
    funext t
    unfold mgf Y
    rw [show (fun g : ι → ℝ => Real.exp (t * ∑ i, a i * g i)) =
        (fun g => Real.exp (∑ i, t * a i * g i)) by simp only [Finset.mul_sum, mul_assoc],
        standardGaussian_integral_exp_sum]
    simp only [mul_pow, Finset.sum_mul, mul_comm (t^2)]
  have h := iteratedDeriv_mgf_zero hz (2*k)
  rw [heq, gaussian_exp_derivative] at h
  exact h.symm

end
end SingularValueBounds.KL
