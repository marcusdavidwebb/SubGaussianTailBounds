import SingularValueBounds.GeneralUpper.Weighted
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The centered Gaussian weight under the quadratic tilt

Differentiating the log moment-generating function at zero gives both
moments, including the cross terms in the second moment. The tilted
measure need not be normalized.
-/

namespace SingularValueBounds.LowerEntropy

open MeasureTheory ProbabilityTheory Real Filter Topology Finset KL.GeneralUpper

noncomputable section

variable {ι : Type*} [Fintype ι]

def tilt (s : ι → ℝ) : Measure (ι → ℝ) := (standardGaussian ι).withDensity
  (fun g => ENNReal.ofReal (exp (∑ i, s i*(g i)^2)))

lemma tilted_integral (s : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    (∫ g, f g ∂tilt s) = ∫ g, f g * exp (∑ i, s i*(g i)^2) ∂standardGaussian ι := by
  unfold tilt
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

lemma tilted_integrable (s : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    Integrable f (tilt s) ↔
      Integrable (fun g => f g * exp (∑ i, s i*(g i)^2)) (standardGaussian ι) := by
  unfold tilt
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

private def cumulant (s b : ι → ℝ) (t : ℝ) :=
  ∑ i, (-t*b i - log (1-2*(s i+t*b i))/2)

private def mean (s b : ι → ℝ) (t : ℝ) :=
  ∑ i, b i*((1-2*(s i+t*b i))⁻¹-1)

private lemma tilted_mgf {s b : ι → ℝ} {t : ℝ} (hs : ∀ i, 0 < 1-2*(s i+t*b i)) :
    mgf (weight b) (tilt s) t = exp (cumulant s b t) := by
  have he (g : ι → ℝ) : exp (t*weight b g)*exp (∑ i, s i*(g i)^2) =
      exp (∑ i, -t*b i) * exp (∑ i, (s i+t*b i)*(g i)^2) := by
    rw [← exp_add, ← exp_add, weight, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  unfold mgf
  rw [tilted_integral]
  simp_rw [he]
  rw [integral_const_mul, standardGaussian_integral_exp_sum_sq _ hs, cumulant,
    sum_sub_distrib, exp_sub, exp_sum (s := univ) (f := fun i => log (1-2*(s i+t*b i))/2),
    div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [← log_sqrt (hs i).le, exp_log (sqrt_pos.mpr (hs i))]

private lemma cumulant_deriv {s b : ι → ℝ} {t : ℝ}
    (hs : ∀ i, 0 < 1-2*(s i+t*b i)) :
    HasDerivAt (cumulant s b) (mean s b t) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have hd := (((hasDerivAt_id' t).mul_const (b i)).const_add (s i) |>.const_mul 2).const_sub 1
  convert! (((hasDerivAt_id' t).neg.mul_const (b i)).sub ((hd.log (hs i).ne').div_const 2))
    using 1
  ring

private lemma mean_deriv {s : ι → ℝ} (hs : ∀ i, 0 < 1-2*s i) (b : ι → ℝ) :
    HasDerivAt (mean s b) (∑ i, 2*(b i)^2/(1-2*s i)^2) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have hd := (((hasDerivAt_id' (0:ℝ)).mul_const (b i)).const_add (s i) |>.const_mul 2).const_sub 1
  convert! ((hd.inv (by simpa using (hs i).ne')).sub_const 1).const_mul (b i) using 1
  simp only [zero_mul, add_zero]
  ring

theorem tilted_moments {s : ι → ℝ} (hs : ∀ i, 0 < 1-2*s i) (b : ι → ℝ) :
    let D := exp (∑ i, -log (1-2*s i)/2)
    let m := ∑ i, b i*((1-2*s i)⁻¹-1)
    let v := ∑ i, 2*(b i)^2/(1-2*s i)^2
    Integrable (weight b) (tilt s) ∧ Integrable (fun g => weight b g ^ 2) (tilt s) ∧
    (∫ _g, (1 : ℝ) ∂tilt s) = D ∧ (∫ g, weight b g ∂tilt s) = m*D ∧
    (∫ g, weight b g^2 ∂tilt s) = (v+m^2)*D := by
  intro D m v
  have hopen : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1-2*(s i+t*b i) := by
    rw [Filter.eventually_all]
    intro i
    exact (show Continuous (fun t => 1-2*(s i+t*b i)) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hs i))
  have hmgf : mgf (weight b) (tilt s) =ᶠ[𝓝 0] fun t => exp (cumulant s b t) :=
    hopen.mono fun _ h => tilted_mgf h
  have h₀ : 0 ∈ interior (integrableExpSet (weight b) (tilt s)) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hmgf] with t ht
    exact Integrable.of_integral_ne_zero (ht.trans_ne (exp_pos _).ne')
  have hD : mgf (weight b) (tilt s) 0 = D := by
    simpa [cumulant, D, neg_div] using hmgf.eq_of_nhds
  have hp : 0 < D := exp_pos _
  have hc : cgf (weight b) (tilt s) =ᶠ[𝓝 0] cumulant s b := by
    filter_upwards [hmgf] with t ht
    rw [cgf, ht, log_exp]
  have h₁ : deriv (cgf (weight b) (tilt s)) =ᶠ[𝓝 0] mean s b := by
    filter_upwards [hc.deriv, hopen] with t ht ht'
    exact ht.trans (cumulant_deriv ht').deriv
  have hd : deriv (cgf (weight b) (tilt s)) 0 = m := by simpa [mean, m] using h₁.eq_of_nhds
  have hv : iteratedDeriv 2 (cgf (weight b) (tilt s)) 0 = v := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h₁.deriv_eq.trans (mean_deriv hs b).deriv
  have hfirst := deriv_cgf h₀
  have hsecond := iteratedDeriv_two_cgf h₀
  simp only [zero_mul, exp_zero, mul_one, hD, hd, hv] at hfirst hsecond
  refine ⟨?_, ?_, ?_, (eq_div_iff hp.ne').mp hfirst |>.symm, ?_⟩
  · have hi := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h₀ 1
    simpa using hi
  · simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h₀ 2
  · simpa [mgf] using hD
  · exact (div_eq_iff hp.ne').mp (by linarith)

end
end SingularValueBounds.LowerEntropy
