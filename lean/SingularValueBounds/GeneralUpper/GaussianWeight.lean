import SingularValueBounds.QuadraticForms.GaussianComparison
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A quadratic weight under a Gaussian exponential tilt
-/
open MeasureTheory ProbabilityTheory Real Set Filter Topology
namespace SingularValueBounds.KL.GeneralUpper
noncomputable section

lemma gaussian_linear (t : ℝ) :
    (∫ x : ℝ, x^2 * exp (t*x) ∂gaussianReal 0 1) =
      (1+t^2) * (∫ x : ℝ, exp (t*x) ∂gaussianReal 0 1) := by
  let f (s : ℝ) := exp (s^2/2)
  have hmgf : mgf (fun x : ℝ => x) (gaussianReal 0 1) = f :=
    funext standardGaussian_integral_exp
  have h₁ : deriv f = fun s => s * f s := by
    funext s
    apply HasDerivAt.deriv
    convert! (((hasDerivAt_id' s).pow 2).div_const 2).exp using 1
    simp only [f, Pi.pow_apply]
    ring
  have h₂ : deriv (fun s => s * f s) t = (1+t^2) * f t := by
    apply HasDerivAt.deriv
    convert! (hasDerivAt_id' t).mul (((hasDerivAt_id' t).pow 2).div_const 2).exp using 1
    simp only [f, Pi.pow_apply]
    ring
  have h : t ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1)) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Eventually.of_forall standardGaussian_integrable_exp
  have he := iteratedDeriv_mgf h 2
  simp only [hmgf, iteratedDeriv_succ, iteratedDeriv_zero, h₁, h₂] at he
  rw [standardGaussian_integral_exp]
  exact he.symm

lemma gaussian_quadratic (t : ℝ) (ht : 0 < 1-2*t) :
    (∫ x : ℝ, x^2 * exp (t*x^2) ∂gaussianReal 0 1) =
      (1-2*t)⁻¹ * (∫ x : ℝ, exp (t*x^2) ∂gaussianReal 0 1) := by
  let f (s : ℝ) := (√(1-2*s))⁻¹
  have hn : ∀ᶠ s in 𝓝 t, 0 < 1-2*s :=
    (show Continuous (fun s : ℝ => 1-2*s) by fun_prop).continuousAt.eventually (lt_mem_nhds ht)
  have h : t ∈ interior (integrableExpSet (fun x : ℝ => x^2) (gaussianReal 0 1)) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hn] with s hs
    change Integrable (fun x : ℝ => exp (s*x^2)) (gaussianReal 0 1)
    apply Integrable.of_integral_ne_zero
    rw [standardGaussian_integral_exp_sq s hs]
    positivity
  have hf : mgf (fun x : ℝ => x^2) (gaussianReal 0 1) =ᶠ[𝓝 t] f :=
    hn.mono (fun s hs => standardGaussian_integral_exp_sq s hs)
  have hd : HasDerivAt f ((1-2*t)⁻¹ * f t) t := by
    convert! ((((hasDerivAt_id' t).const_mul 2).const_sub 1).sqrt ht.ne').inv
      (Real.sqrt_pos.2 ht).ne' using 1
    unfold f
    rw [Real.sq_sqrt ht.le]
    field_simp
  rw [standardGaussian_integral_exp_sq t ht]
  exact (hasDerivAt_mgf h).unique (hd.congr_of_eventuallyEq hf)

variable {ι : Type*} [Fintype ι]

def weight (b g : ι → ℝ) : ℝ := ∑ i, b i * ((g i)^2-1)

lemma integral_weight (b : ι → ℝ) (f : ι → ℝ → ℝ) (s : ι → ℝ)
    (hs : ∀ i, 0 < s i) (hf : ∀ i, 0 < ∫ x, f i x ∂gaussianReal 0 1)
    (hv : ∀ i, (∫ x, x^2 * f i x ∂gaussianReal 0 1) =
      s i * (∫ x, f i x ∂gaussianReal 0 1)) :
    Integrable (fun g => weight b g * ∏ i, f i (g i)) (standardGaussian ι) ∧
      (∫ g, weight b g * ∏ i, f i (g i) ∂standardGaussian ι) =
        (∑ i, b i * (s i-1)) * (∫ g, ∏ i, f i (g i) ∂standardGaussian ι) := by
  classical
  let F (g : ι → ℝ) := ∏ i, f i (g i)
  have hF : 0 < ∫ g, F g ∂standardGaussian ι := by
    unfold F
    rw [standardGaussian_integral_prod]
    exact Finset.prod_pos (fun i _ => hf i)
  have hi := Integrable.of_integral_ne_zero hF.ne'
  have hcoord (i : ι) : (∫ g, (g i)^2 * F g ∂standardGaussian ι) =
      s i * (∫ g, F g ∂standardGaussian ι) := by
    let l (k : ι) (x : ℝ) := (if k=i then x^2 else 1) * f k x
    have hp (g : ι → ℝ) : (∏ k, l k (g k)) = (g i)^2 * F g := by
      unfold l
      rw [Finset.prod_mul_distrib]
      simp [F]
    have he := standardGaussian_integral_prod l
    have hv' (k : ι) : (∫ x, l k x ∂gaussianReal 0 1) =
        (if k=i then s i else 1) * (∫ x, f k x ∂gaussianReal 0 1) := by
      by_cases hk : k=i
      · subst k
        simpa [l] using hv i
      · simp [l,hk]
    simp_rw [hp,hv'] at he
    rw [he]
    rw [Finset.prod_mul_distrib]
    simp [F, standardGaussian_integral_prod]
  have hgi (i : ι) : Integrable (fun g => (g i)^2 * F g) (standardGaussian ι) :=
    Integrable.of_integral_ne_zero (by rw [hcoord]; exact (mul_pos (hs i) hF).ne')
  have hg (i : ι) : Integrable (fun g => b i * ((g i)^2-1) * F g) (standardGaussian ι) := by
    simpa only [Pi.sub_def, sub_mul, one_mul, mul_assoc] using ((hgi i).sub hi).const_mul (b i)
  unfold weight
  simp_rw [Finset.sum_mul]
  refine ⟨integrable_finsetSum _ (fun i _ => hg i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hg i)]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ g, b i * ((g i)^2-1) * F g ∂standardGaussian ι) = _
  simp_rw [mul_assoc, sub_mul, one_mul]
  rw [integral_const_mul, integral_sub (hgi i) hi, hcoord]

end
end SingularValueBounds.KL.GeneralUpper
