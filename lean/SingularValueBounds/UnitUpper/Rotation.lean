import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import SingularValueBounds.UnitUpper.Density
import SingularValueBounds.UnitUpper.Directions

/-! # The variance inequality for even functions on the sphere -/

namespace SubGaussian.UpperTails

section Wirtinger

open MeasureTheory Real Set Filter
open scoped Topology

variable {f g : ℝ → ℝ}

/-- Complete the square with a tangent whose poles lie outside the interval.
Taking the limit avoids singular boundary terms. -/
private lemma dirichlet_interval (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (a : ℝ) (ha : f a = 0) (hb : f (a + π/2) = 0) :
    4 * (∫ t in a..a + π/2, f t ^ 2) ≤ ∫ t in a..a + π/2, g t ^ 2 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hab : a ≤ a + π/2 := le_add_of_nonneg_right (by positivity)
  have ht : Tendsto (fun k : ℝ => k ^ 2 * (∫ t in a..a + π/2, f t ^ 2))
      (𝓝[<] 2) (𝓝 (4 * (∫ t in a..a + π/2, f t ^ 2))) := by
    have h : Tendsto (fun k : ℝ => k) (𝓝[<] 2) (𝓝 2) := nhdsWithin_le_nhds
    simpa [show (2:ℝ)^2 = 4 by norm_num] using (h.pow 2).mul_const (∫ t in a..a + π/2, f t ^ 2)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 2 by norm_num))] with k hk hk₀
  change k < 2 at hk
  change 0 < k at hk₀
  let u := fun t => k * (t - (a + π/4))
  let b := fun t => k * tan (u t)
  let G := fun t => b t * (f t)^2
  let D := fun t => (k^2 + (b t)^2) * (f t)^2 + b t * (2*f t*g t)
  have hcos (t : ℝ) (h : t ∈ Icc a (a+π/2)) : cos (u t) ≠ 0 := by
    apply (cos_pos_of_mem_Ioo _).ne'
    unfold u
    constructor <;> nlinarith [h.1, h.2, mul_lt_mul_of_pos_right hk pi_pos]
  have hder (t : ℝ) (h : t ∈ Icc a (a+π/2)) :
      HasDerivAt b (k^2 + (b t)^2) t := by
    have hu := ((hasDerivAt_id' t).sub_const (a+π/4)).const_mul k
    convert! ((hasDerivAt_tan (hcos t h)).comp t hu).const_mul k using 1
    change k^2 + (k * tan (u t))^2 = _
    rw [one_div, ← inv_one_add_tan_sq (hcos t h), inv_inv]
    ring
  have hb' : ContinuousOn b (Icc a (a+π/2)) :=
    fun t h => (hder t h).continuousAt.continuousWithinAt
  have hD : ContinuousOn D (Icc a (a+π/2)) := by unfold D; fun_prop
  have hi := hD.intervalIntegrable_of_Icc hab (μ := volume)
  have he : (∫ t in a..a+π/2, D t) = 0 := by
    have hdiff (t) (h : t ∈ Icc a (a+π/2)) : HasDerivAt G (D t) t := by
      have h' := (hder t h).mul ((hf t).pow 2)
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply] at h'
      exact h'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G)
      (by rwa [uIcc_of_le hab]) hi]
    simp [G, ha, hb]
  have hfg := intervalIntegral.integral_mono_on hab
    (((hc.pow 2).intervalIntegrable _ _).const_mul (k^2))
    (((hg.pow 2).intervalIntegrable _ _).add hi) (fun t _ => by
      simp only [Pi.pow_apply, D]
      linarith only [sq_nonneg (g t + b t * f t)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hg.pow 2).intervalIntegrable _ _) hi, he, add_zero] at hfg
  exact hfg

/-- A real antiperiodic function has a zero. Translate the interval so
that the two endpoints are zeros and apply the Dirichlet estimate. -/
theorem wirtinger_anti (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hper : ∀ t, f (t + π/2) = -f t) :
    4 * (∫ t in (0 : ℝ)..π/2, f t ^ 2) ≤ ∫ t in (0 : ℝ)..π/2, g t ^ 2 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hper' (t) : g (t + π/2) = -g t := by
    have h := (hf (t+π/2)).comp t ((hasDerivAt_id' t).add_const (π/2))
    rw [show f ∘ (fun x => x + π/2) = (fun x => -f x) from funext hper, mul_one] at h
    exact h.unique (hf t).neg
  have hsq : Function.Periodic (fun t => f t ^ 2) (π/2) := fun t => by simp [hper]
  have hsq' : Function.Periodic (fun t => g t ^ 2) (π/2) := fun t => by simp [hper']
  have he : ∃ a, f a = 0 := by
    have h : f (π/2) = -f 0 := by simpa using hper 0
    rcases le_total (f 0) 0 with h₀ | h₀
    · obtain ⟨a, _, ha⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ π/2)
        hc.continuousOn (show (0:ℝ) ∈ Icc (f 0) (f (π/2)) from ⟨h₀, by linarith⟩)
      exact ⟨a,ha⟩
    · obtain ⟨a, _, ha⟩ := intermediate_value_Icc' (by positivity : (0:ℝ) ≤ π/2)
        hc.continuousOn (show (0:ℝ) ∈ Icc (f (π/2)) (f 0) from ⟨by linarith, h₀⟩)
      exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := he
  have h := dirichlet_interval hf hg a ha (by rw [hper, ha, neg_zero])
  rw [hsq.intervalIntegral_add_eq a 0, hsq'.intervalIntegral_add_eq a 0, zero_add] at h
  exact h

end Wirtinger

section GaussianRotation

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rotation in the two samples, with the velocity as the second component. -/
def rotatePair (t : ℝ) : E × E →L[ℝ] E × E :=
  let X := ContinuousLinearMap.fst ℝ E E
  let Y := ContinuousLinearMap.snd ℝ E E
  (cos t • X + sin t • Y).prod ((-sin t) • X + cos t • Y)

lemma rotatePair_apply (t : ℝ) (p : E × E) :
    rotatePair t p = (cos t • p.1 + sin t • p.2, (-sin t) • p.1 + cos t • p.2) := rfl

lemma rotatePair_shift (t : ℝ) (p : E × E) :
    rotatePair (t+π/2) p = ((rotatePair t p).2, -(rotatePair t p).1) := by
  rw [rotatePair_apply, rotatePair_apply, sin_add_pi_div_two, cos_add_pi_div_two]
  simp [add_comm]

lemma rotatePair_deriv (t : ℝ) (p : E × E) :
    HasDerivAt (fun s => (rotatePair s p).1) (rotatePair t p).2 t ∧
    HasDerivAt (fun s => (rotatePair s p).2) (-(rotatePair t p).1) t := by
  have hc := hasDerivAt_cos t
  have hs := hasDerivAt_sin t
  constructor
  · exact (hc.smul_const p.1).add (hs.smul_const p.2)
  · simp only [rotatePair_apply, neg_add, neg_smul]
    simpa only [Pi.add_def, Pi.neg_apply, neg_smul] using (hs.neg.smul_const p.1).add (hc.smul_const p.2)

lemma rotatePair_continuous (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (fun p : ℝ × (E × E) => rotatePair p.1 p.2) := by
  simp only [rotatePair_apply]
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Two independent standard Gaussians are invariant under the rotation. -/
theorem rotatePair_preserving (t : ℝ) :
    MeasurePreserving (rotatePair (E := E) t)
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  let T := rotatePair (E := E) t
  refine ⟨T.continuous.measurable, Measure.ext_of_charFunDual ?_⟩
  funext L
  let X := ContinuousLinearMap.inl ℝ E E
  let Y := ContinuousLinearMap.inr ℝ E E
  let U := L.comp X
  let V := L.comp Y
  have hX : (L.comp T).comp X = cos t • U + (-sin t) • V := by
    ext x
    change L (T (x,0)) = cos t * L (x,0) + (-sin t) * L (0,x)
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp [T, rotatePair_apply]
  have hY : (L.comp T).comp Y = sin t • U + cos t • V := by
    ext x
    change L (T (0,x)) = sin t * L (x,0) + cos t * L (0,x)
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp [T, rotatePair_apply]
  have normSum : ‖cos t • U + (-sin t) • V‖^2 + ‖sin t • U + cos t • V‖^2 =
      ‖U‖^2 + ‖V‖^2 := by
    let R := (InnerProductSpace.toDual ℝ E).symm
    rw [← R.norm_map (cos t • U + _), ← R.norm_map (sin t • U + _),
      ← R.norm_map U, ← R.norm_map V]
    simp only [map_add, map_smulₛₗ, starRingEnd_apply, star_trivial, norm_add_sq_real,
      real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, neg_sq]
    linarith only [congrArg (fun r => r * (‖R U‖^2 + ‖R V‖^2)) (sin_sq_add_cos_sq t)]
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod,
    charFunDual_stdGaussian, charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, ← Complex.exp_add, ← Complex.exp_add]
  change Complex.exp (- (‖(L.comp T).comp X‖ : ℂ) ^ 2 / 2 +
    - (‖(L.comp T).comp Y‖ : ℂ) ^ 2 / 2) = _
  rw [hX, hY]
  congr 1
  have h := congrArg Complex.ofReal normSum
  push_cast at h
  change _ = -(‖U‖ : ℂ)^2/2 + -(‖V‖ : ℂ)^2/2
  linear_combination (-1/2 : ℂ) * h

end

end GaussianRotation

section RotationAverage

open MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "G" => Measure.prod (stdGaussian E) (stdGaussian E)

private lemma rotate_average {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (R : ℝ → X → X) (hR : Measurable (Function.uncurry R))
    (hpres : ∀ t, MeasurePreserving (R t) μ μ) (f : X → ℝ) (hf : Integrable f μ) (hm : Measurable f) (a : ℝ) :
    Integrable (fun p => ∫ t in (0:ℝ)..π/2, f (R (t+a) p)) μ ∧
    (∫ p, ∫ t in (0:ℝ)..π/2, f (R (t+a) p) ∂volume ∂μ) =
      π/2 * ∫ p, f p ∂μ := by
  let ν := volume.restrict (Ioc (0 : ℝ) (π/2))
  let g (t : ℝ) (p : X) := f (R (t+a) p)
  have hg' : Measurable (fun p : ℝ × (X) => (p.1 + a,p.2)) := by fun_prop
  have hmg : Measurable (Function.uncurry g) :=
    hm.comp (hR.comp hg')
  have he (t : ℝ) (b : X → ℝ) (hb : Measurable b) :
      (∫ p, b (R (t+a) p) ∂μ) = ∫ p, b p ∂μ := by
    have h := hpres (t+a)
    rw [← integral_map h.measurable.aemeasurable hb.aestronglyMeasurable, h.map_eq]
  have hfi : Integrable (Function.uncurry g) (ν.prod μ) := by
    apply (integrable_prod_iff hmg.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => (hpres (t+a)).integrable_comp_of_integrable hf, ?_⟩
    have he' (t : ℝ) : (∫ p, ‖Function.uncurry g (t,p)‖ ∂μ) = ∫ p, ‖f p‖ ∂μ :=
      he t (fun p => ‖f p‖) hm.norm
    simp_rw [he']
    exact integrableOn_const (measure_Ioc_lt_top.ne)
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ π/2)]
  refine ⟨hfi.integral_prod_right, ?_⟩
  change (∫ p, ∫ t, g t p ∂ν ∂μ) = _
  rw [← integral_integral_swap hfi]
  have hg (t : ℝ) : (∫ p, g t p ∂μ) = ∫ p, f p ∂μ := he t f hm
  simp_rw [hg]
  unfold ν
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity), sub_zero]

private lemma independent_difference {f : E → ℝ} (hf : MemLp f 2 γ) :
    Integrable (fun p : E × E => (f p.1 - f p.2)^2) G ∧
    (∫ p : E × E, (f p.1 - f p.2)^2 ∂G) =
      2 * ∫ x, (f x - ∫ y, f y ∂γ)^2 ∂γ := by
  have hi := hf.integrable (by norm_num)
  have hs := hf.integrable_sq
  have h₁ : Integrable (fun p : E × E => f p.1 ^ 2) G := hs.comp_fst _
  have h₂ : Integrable (fun p : E × E => f p.2 ^ 2) G := hs.comp_snd _
  have h₃ : Integrable (fun p : E × E => 2 * f p.1 * f p.2) G :=
    (hi.const_mul 2).mul_prod hi
  simp_rw [sub_sq]
  refine ⟨(h₁.sub h₃).add h₂, ?_⟩
  have hi' := (hi.const_mul 2).mul_const (∫ x, f x ∂γ)
  have hl : Integrable (fun p : E × E => f p.1 ^ 2 - 2 * f p.1 * f p.2) G := h₁.sub h₃
  have hr : Integrable (fun x => f x ^ 2 - 2*f x*∫ y, f y ∂γ) γ := hs.sub hi'
  rw [integral_add hl h₂, integral_sub h₁ h₃,
    integral_add hr (integrable_const _), integral_sub hs hi',
    integral_fun_fst (fun x => f x^2), integral_fun_snd (fun x => f x^2),
    integral_prod_mul (fun x => 2*f x) f, integral_mul_const,
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Rotate the two independent samples through a quarter turn. The
difference is antiperiodic since f is even. -/
private lemma path_bound {f : E → ℝ} (he : ∀ x, f (-x) = f x)
    {D : E × E → ℝ} (p : E × E)
    (hd : ∀ t, HasDerivAt (fun s => f (rotatePair s p).1) (D (rotatePair t p)) t)
    (hc : Continuous (fun t => D (rotatePair t p))) :
    4 * (∫ t in (0:ℝ)..π/2, (f (rotatePair t p).1 - f (rotatePair t p).2)^2) ≤
      2 * (∫ t in (0:ℝ)..π/2, D (rotatePair t p)^2) +
      2 * (∫ t in (0:ℝ)..π/2, D (rotatePair (t+π/2) p)^2) := by
  let h := fun s => f (rotatePair s p).1 - f (rotatePair s p).2
  let g := fun s => D (rotatePair s p) - D (rotatePair (s+π/2) p)
  have hd' (t : ℝ) : HasDerivAt h (g t) t := by
    have ht := (hd (t+π/2)).comp t ((hasDerivAt_id' t).add_const (π/2))
    simp only [Function.comp_def, mul_one, rotatePair_shift] at ht
    unfold h g
    rw [rotatePair_shift]
    exact (hd t).sub ht
  have hc' : Continuous (fun t => D (rotatePair (t+π/2) p)) :=
    hc.comp (continuous_id.add continuous_const)
  have hg : Continuous g := hc.sub hc'
  have hanti (t : ℝ) : h (t+π/2) = -h t := by simp [h, rotatePair_shift, he]
  refine (wirtinger_anti hd' hg hanti).trans ?_
  have h₁ : IntervalIntegrable (fun t => 2 * D (rotatePair t p)^2) volume 0 (π/2) :=
    ((hc.pow 2).intervalIntegrable _ _).const_mul _
  have h₂ : IntervalIntegrable (fun t => 2 * D (rotatePair (t+π/2) p)^2) volume 0 (π/2) :=
    ((hc'.pow 2).intervalIntegrable _ _).const_mul _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h₁ h₂]
  apply intervalIntegral.integral_mono_on (by positivity) ((hg.pow 2).intervalIntegrable _ _) (h₁.add h₂)
  intro t _
  simp only [g, Pi.pow_apply]
  linarith only [sq_nonneg (D (rotatePair t p) + D (rotatePair (t+π/2) p))]

/-- The even Gaussian Poincaré estimate from antiperiodic rotations. -/
theorem rotation_variance {f : E → ℝ} (hf : MemLp f 2 γ) (hm : Measurable f)
    (he : ∀ x, f (-x) = f x) {D : E × E → ℝ} (hdm : Measurable D)
    (hdi : Integrable (fun p => D p ^ 2) G)
    (hpath : ∀ᵐ p ∂G, (∀ t, HasDerivAt (fun s => f (rotatePair s p).1) (D (rotatePair t p)) t)
      ∧ Continuous (fun t => D (rotatePair t p))) :
    2 * (∫ x, (f x - ∫ y, f y ∂γ)^2 ∂γ) ≤ ∫ p, D p ^ 2 ∂G := by
  let R := fun (t : ℝ) (p : E × E) => rotatePair t p
  have hR : Measurable (Function.uncurry R) := (rotatePair_continuous E).measurable
  have h := independent_difference hf
  have hfm : Measurable (fun p : E × E => (f p.1 - f p.2)^2) :=
    ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).pow_const 2
  have a := rotate_average R hR rotatePair_preserving _ h.1 hfm 0
  have b := rotate_average R hR rotatePair_preserving _ hdi (hdm.pow_const 2) 0
  have c := rotate_average R hR rotatePair_preserving _ hdi (hdm.pow_const 2) (π/2)
  simp only [add_zero] at a b
  have hineq := integral_mono_ae (a.1.const_mul 4) ((b.1.const_mul 2).fun_add (c.1.const_mul 2))
    (hpath.mono fun p hp => path_bound he p hp.1 hp.2)
  rw [integral_const_mul, integral_add (b.1.const_mul 2) (c.1.const_mul 2),
    integral_const_mul, integral_const_mul, a.2, b.2, c.2, h.2] at hineq
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hineq]

end RotationAverage

section DirectionGaussian

open MeasureTheory ProbabilityTheory NLAlib Real Set
open NormedSpace (normalize)
open scoped ENNReal

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ}

/-- The Gaussian density depends only on squared radius. The angular
factor in the polar decomposition is therefore unchanged. -/
private lemma gaussian_polar (hn : 1 ≤ n) :
    let γ := stdGaussian (E (Fin n))
    γ.map polar = (γ.map (fun x => ‖x‖^2)).prod (directionLaw n) := by
  intro γ
  let f (x : ℝ) := ENNReal.ofReal ((√(2*π))⁻¹ ^ n * exp (-x/2))
  let R := (radial n).withDensity f
  have hf : Measurable f := by unfold f; fun_prop
  have hmap : γ.map polar = R.prod (directionLaw n) := by
    have hγ : γ = (gaussianVector (Fin n)).map (WithLp.toLp 2) := map_pi_eq_stdGaussian.symm
    let P := polar (n := n) ∘ WithLp.toLp 2
    have hm := PiLp.volume_preserving_toLp (Fin n)
    have hp : Measurable P := (polar_measurable n).comp hm.measurable
    have hV : volume.map P = (radial n).prod (directionLaw n) := by
      rw [← polar_map hn, ← hm.map_eq, Measure.map_map (polar_measurable n) hm.measurable]
    unfold R
    rw [hγ, Measure.map_map (polar_measurable n) hm.measurable, gaussian_density,
      prod_withDensity_left hf, ← hV]
    ext S hS
    rw [Measure.map_apply hp hS, withDensity_apply _ (hp hS), withDensity_apply _ hS,
      setLIntegral_map hS
        (show Measurable (fun z : ℝ × E (Fin n) => f z.1) from hf.comp measurable_fst) hp]
    rfl
  have hr : γ.map (fun x => ‖x‖^2) = R := by
    calc
      _ = (γ.map polar).map Prod.fst := by rw [Measure.map_map measurable_fst (polar_measurable n)]; rfl
      _ = R := by rw [hmap, Measure.map_fst_prod, measure_univ, one_smul]
  exact hmap.trans (by rw [hr])

theorem measurePreserving_normalize (hn : 2 < n) :
    MeasurePreserving (normalize : E (Fin n) → E (Fin n)) (stdGaussian (E (Fin n)))
      (directionLaw n) := by
  refine ⟨measurable_normalize n, ?_⟩
  let γ := stdGaussian (E (Fin n))
  have hm : Measurable (fun x : E (Fin n) => ‖x‖^2) := by fun_prop
  have : IsProbabilityMeasure (γ.map (fun x => ‖x‖^2)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  calc
    _ = (γ.map polar).map Prod.snd := by rw [Measure.map_map measurable_snd (polar_measurable n)]; rfl
    _ = _ := by
      rw [gaussian_polar (by omega : 1 ≤ n), Measure.map_snd_prod, measure_univ, one_smul]

private lemma radial_inv (hn : 2 < n) :
    let R := (stdGaussian (E (Fin n))).map (fun x => ‖x‖^2)
    (∫ y : ℝ, y⁻¹ ∂R) = 1 / ((n:ℝ)-2) := by
  have hG : HasLaw id (gaussianVector (Fin n)) (gaussianVector (Fin n)) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have h := integral_norm_sq_inv_of_hasLaw_gaussianVector hG (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h
  intro R
  unfold R
  rw [integral_map (by fun_prop) (by fun_prop), ← map_pi_eq_stdGaussian,
    integral_map (by fun_prop) (by fun_prop)]
  exact h

/-- Integrating an angular observable with inverse squared Gaussian radius
multiplies its spherical average by precisely 1/(n-2). -/
theorem gaussian_radial_shift (hn : 2 < n) {G : E (Fin n) → ℝ}
    (hG : Integrable G (directionLaw n)) (hm : Measurable G) :
    Integrable (fun x => G (normalize x) / ‖x‖^2) (stdGaussian (E (Fin n))) ∧
      (∫ x, G (normalize x) / ‖x‖^2 ∂stdGaussian (E (Fin n))) =
        (∫ v, G v ∂directionLaw n) / ((n:ℝ)-2) := by
  let γ := stdGaussian (E (Fin n))
  let R := γ.map (fun x => ‖x‖^2)
  have hR : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map (by fun_prop)
  have hn' : (2:ℝ) < n := by exact_mod_cast hn
  have hi : Integrable (fun y : ℝ => y⁻¹) R := Integrable.of_integral_ne_zero
    ((radial_inv hn).trans_ne (by have := sub_pos.mpr hn'; positivity))
  let F := fun z : ℝ × E (Fin n) => z.1⁻¹ * G z.2
  have hF : Measurable F := by unfold F; fun_prop
  have hp : γ.map polar = R.prod (directionLaw n) := gaussian_polar (by omega : 1 ≤ n)
  have hi' : Integrable F (γ.map polar) := by rw [hp]; exact hi.mul_prod hG
  have he (x : E (Fin n)) : G (normalize x) / ‖x‖^2 = F (polar x) := div_eq_inv_mul _ _
  simp_rw [he]
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable
    (polar_measurable n).aemeasurable).mp hi', ?_⟩
  change (∫ x, F (polar x) ∂γ) = _
  rw [← integral_map (polar_measurable n).aemeasurable hF.aestronglyMeasurable, hp]
  unfold F
  rw [integral_prod_mul (fun y : ℝ => y⁻¹) G, show (∫ y : ℝ, y⁻¹ ∂R) = _ from radial_inv hn]
  ring

end DirectionGaussian

section EvenGaussian

open MeasureTheory ProbabilityTheory Real

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))
local notation "G" => Measure.prod γ γ

private lemma linear_ae_ne {L : StrongDual ℝ E} (hL : L ≠ 0) : ∀ᵐ x ∂γ, L x ≠ 0 := by
  have hm : Measure.map L γ = gaussianReal 0 (‖L‖^2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, integral_strongDual_stdGaussian]
  have hv := nullSingletonClass_gaussianReal (μ := 0)
    (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hL))).ne'
  rw [ae_iff]
  simp only [not_not]
  change γ (L ⁻¹' {0}) = 0
  rw [← Measure.map_apply L.measurable (measurableSet_singleton _), hm, measure_singleton]

/-- A random rotation path avoids the origin at all times, almost surely.
Only the first two coordinates are needed to exclude collinearity. -/
lemma rotate_ae_ne (hn : 2 ≤ n) : ∀ᵐ p ∂G, ∀ t, (rotatePair t p).1 ≠ 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hp : (EuclideanSpace.proj i : StrongDual ℝ E) ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h (EuclideanSpace.single i 1)
    simp at he
  have hsep : ∀ᵐ p : E × E ∂G, p.1 i * p.2 j - p.1 j * p.2 i ≠ 0 := by
    rw [Measure.ae_prod_iff_ae_ae (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet]
    filter_upwards [linear_ae_ne hp] with x hx
    let L : StrongDual ℝ E := x i • EuclideanSpace.proj j - x j • EuclideanSpace.proj i
    have hl : L ≠ 0 := by
      intro h
      have he := DFunLike.congr_fun h (EuclideanSpace.single j 1)
      simp [L, hij] at he
      exact hx he
    exact linear_ae_ne hl
  filter_upwards [hsep] with p hp'
  intro t h
  have he (k : Fin n) : cos t * p.1 k + sin t * p.2 k = 0 := by
    have he := congrArg (fun v : E => v k) h
    simpa [rotatePair_apply] using he
  have hs : sin t = 0 := by
    apply (mul_eq_zero.mp (show sin t * (p.1 i * p.2 j - p.1 j * p.2 i) = 0 by
      linear_combination p.1 i * he j - p.1 j * he i)).resolve_right hp'
  have hc : cos t = 0 := by
    apply (mul_eq_zero.mp (show cos t * (p.1 i * p.2 j - p.1 j * p.2 i) = 0 by
      linear_combination p.2 j * he i - p.2 i * he j)).resolve_right hp'
  simpa [hs,hc] using sin_sq_add_cos_sq t

/-- Gaussian Poincaré with the factor two for even functions that are C¹
off the origin. The derivative norm is the Euclidean operator norm. -/
theorem even_gaussian (hn : 2 ≤ n) {f : E → ℝ} (hf : MemLp f 2 γ) (hm : Measurable f)
    (he : ∀ x, f (-x) = f x) (hc : ∀ x ≠ 0, ContDiffAt ℝ 1 f x)
    (hgrad : Integrable (fun x => ‖fderiv ℝ f x‖^2) γ) :
    2 * (∫ x, (f x - ∫ y, f y ∂γ)^2 ∂γ) ≤ ∫ x, ‖fderiv ℝ f x‖^2 ∂γ := by
  let D := fun p : E × E => fderiv ℝ f p.1 p.2
  have hd : Measurable D := by
    have happ : Continuous (fun p : StrongDual ℝ E × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact happ.measurable.comp (((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd)
  have hdi (x : E) : MemLp (fderiv ℝ f x) 2 γ :=
    (fderiv ℝ f x).comp_memLp' IsGaussian.memLp_two_id
  have hsq (x : E) : (∫ y, D (x,y)^2 ∂γ) = ‖fderiv ℝ f x‖^2 := by
    have h := variance_eq_sub (hdi x)
    rw [variance_dual_stdGaussian, integral_strongDual_stdGaussian, zero_pow (by decide), sub_zero] at h
    exact h.symm
  have hint : Integrable (fun p => D p ^ 2) G := by
    refine (integrable_prod_iff (hd.pow_const 2).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (hdi x).integrable_sq, ?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _), hsq]
    exact hgrad
  have hpath : ∀ᵐ p ∂G, (∀ t, HasDerivAt (fun s => f (rotatePair s p).1) (D (rotatePair t p)) t)
      ∧ Continuous (fun t => D (rotatePair t p)) := by
    filter_upwards [rotate_ae_ne hn] with p hp
    constructor
    · intro t
      exact ((hc _ (hp t)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        (rotatePair_deriv t p).1
    · apply continuous_iff_continuousAt.mpr
      intro t
      have h := rotatePair_deriv t p
      have hk : ContinuousAt (fun s => fderiv ℝ f (rotatePair s p).1) t :=
        ((hc _ (hp t)).continuousAt_fderiv one_ne_zero).comp
          (f := fun s => (rotatePair s p).1) h.1.continuousAt
      exact hk.clm_apply h.2.continuousAt
  refine (rotation_variance hf hm he hd hint hpath).trans_eq ?_
  rw [integral_prod _ hint]
  simp_rw [hsq]

end EvenGaussian

section DirectionGradient

open MeasureTheory ProbabilityTheory Real Set Filter
open NormedSpace (norm_smul_normalize)
open scoped RealInnerProductSpace Topology

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {F H : E (Fin n) → ℝ}

private lemma normalize_smooth {x : E (Fin n)} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 NormedSpace.normalize x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem normalized_contDiffAt (hF : ∀ v, ‖v‖ = 1 → ContDiffAt ℝ 1 F v)
    {x : E (Fin n)} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (fun y => F (NormedSpace.normalize y)) x :=
  (hF (NormedSpace.normalize x) (NormedSpace.norm_normalize hx)).comp x (normalize_smooth hx)

/-- Differentiating the identities for the direction and the radius shows
that the derivative of normalization is tangential and contracts by 1/‖x‖. -/
private lemma normalize_tangent {x : E (Fin n)} (hx : x ≠ 0) (u : E (Fin n)) :
    let v := NormedSpace.normalize x
    let d := fderiv ℝ NormedSpace.normalize x u
    ⟪v,d⟫ = 0 ∧ ‖x‖ * ‖d‖ ≤ ‖u‖ := by
  intro v d
  have hD := ((normalize_smooth hx).differentiableAt one_ne_zero).hasFDerivAt
  have he : (fun y : E (Fin n) => ‖NormedSpace.normalize y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [NormedSpace.norm_normalize hy, one_pow]
  have h₁ := hD.norm_sq.unique ((hasFDerivAt_const (1:ℝ) x).congr_of_eventuallyEq he)
  have h₂ := DFunLike.congr_fun h₁ u
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h₂
  change (2:ℝ) * ⟪v,d⟫ = 0 at h₂
  have ho := (mul_eq_zero.mp h₂).resolve_left two_ne_zero
  refine ⟨ho, ?_⟩
  have hnorm : ContDiffAt ℝ 1 norm x := contDiffAt_norm ℝ hx
  have hs := (hnorm.differentiableAt one_ne_zero).hasFDerivAt.smul hD
  have heq : ((norm : E (Fin n) → ℝ) •
      (NormedSpace.normalize : E (Fin n) → E (Fin n))) = id := by
    funext y
    exact norm_smul_normalize y
  rw [heq] at hs
  have hsum := DFunLike.congr_fun (hs.unique (hasFDerivAt_id (𝕜 := ℝ) x)) u
  let c := fderiv ℝ norm x u
  change ‖x‖ • d + c • v = u at hsum
  have h := congrArg (fun y : E (Fin n) => ‖y‖ ^ 2) hsum
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm v d, ho,
    norm_smul, Real.norm_of_nonneg (norm_nonneg x)] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [h, sq_nonneg ‖c • v‖]

private lemma tangent_norm_bound {v u : E (Fin n)} {M : ℝ} (L : E (Fin n) →L[ℝ] ℝ)
    (hM : 0 ≤ M) (h : ∀ w, ⟪v,w⟫ = 0 → ‖w‖ = 1 → (L w)^2 ≤ M)
    (hu : ⟪v,u⟫ = 0) : ‖L u‖ ≤ √M * ‖u‖ := by
  by_cases h₀ : u = 0
  · simp [h₀]
  have ho : ⟪v, NormedSpace.normalize u⟫ = 0 := by
    unfold NormedSpace.normalize
    rw [real_inner_smul_right, hu, mul_zero]
  have h₁ : ‖L (NormedSpace.normalize u)‖ ≤ √M := by
    rw [le_sqrt (norm_nonneg _) hM, Real.norm_eq_abs, sq_abs]
    exact h _ ho (NormedSpace.norm_normalize h₀)
  calc
    _ = ‖L (‖u‖ • NormedSpace.normalize u)‖ := by rw [norm_smul_normalize]
    _ = ‖L (NormedSpace.normalize u)‖ * ‖u‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)

private lemma normalized_bound (hF : ∀ v, ‖v‖ = 1 → ContDiffAt ℝ 1 F v)
    {x : E (Fin n)} (hx : x ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u : E (Fin n), ⟪NormedSpace.normalize x,u⟫ = 0 → ‖u‖ = 1 →
      (fderiv ℝ F (NormedSpace.normalize x) u)^2 ≤ M) :
    ‖fderiv ℝ (fun y => F (NormedSpace.normalize y)) x‖^2 ≤ M / ‖x‖^2 := by
  have hp := norm_pos_iff.mpr hx
  have h : ‖fderiv ℝ (F ∘ NormedSpace.normalize) x‖ ≤ √M/‖x‖ := by
    rw [fderiv_comp x ((hF _ (NormedSpace.norm_normalize hx)).differentiableAt one_ne_zero)
      ((normalize_smooth hx).differentiableAt one_ne_zero)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro u
    obtain ⟨ho, hlu⟩ := normalize_tangent hx u
    rw [ContinuousLinearMap.comp_apply]
    refine (tangent_norm_bound _ hM hbound ho).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hlu (sqrt_nonneg M)]
  simpa only [div_pow, sq_sqrt hM] using! pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Transfer a squared directional derivative bound from the sphere
to the Gaussian squared gradient, retaining the exact radial factor. -/
theorem direction_gradient (hn : 2 < n) (hF : ∀ v, ‖v‖ = 1 → ContDiffAt ℝ 1 F v)
    (hH : Integrable H (directionLaw n)) (hm : Measurable H)
    (hpos : ∀ᵐ v ∂directionLaw n, 0 ≤ H v)
    (hbound : ∀ᵐ v ∂directionLaw n, ∀ u : E (Fin n), ⟪v,u⟫ = 0 → ‖u‖ = 1 →
      (fderiv ℝ F v u)^2 ≤ H v) :
    let f := fun x => F (NormedSpace.normalize x)
    Integrable (fun x => ‖fderiv ℝ f x‖^2) (stdGaussian (E (Fin n))) ∧
      (∫ x, ‖fderiv ℝ f x‖^2 ∂stdGaussian (E (Fin n))) ≤
        (∫ v, H v ∂directionLaw n) / ((n:ℝ)-2) := by
  intro f
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hx := (measurePreserving_normalize hn).quasiMeasurePreserving
  have he : ∀ᵐ x ∂stdGaussian (E (Fin n)),
      ‖fderiv ℝ f x‖^2 ≤ H (NormedSpace.normalize x) / ‖x‖^2 := by
    filter_upwards [hx.ae directionLaw_unit, hx.ae hpos, hx.ae hbound] with x h₁ h₂ h₃
    exact normalized_bound hF (NormedSpace.norm_normalize_eq_one_iff.mp h₁) h₂ h₃
  obtain ⟨hint, h⟩ := gaussian_radial_shift hn hH hm
  have hi : Integrable (fun x => ‖fderiv ℝ f x‖^2) (stdGaussian (E (Fin n))) := by
    refine hint.mono_nonneg ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) he
  exact ⟨hi, (integral_mono_ae hi hint he).trans_eq h⟩

end DirectionGradient

end SubGaussian.UpperTails
