import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import SingularValueBounds.UnitUpper.Directions
import SingularValueBounds.UnitUpper.Variation

/-! # Gaussian shells and the density at the mean -/

namespace SubGaussian.UpperTails

section DensityMoment

open MeasureTheory ProbabilityTheory NLAlib Set Real

variable {ι : Type*} [Fintype ι]

/-- Weighted squared norm of independent standard Gaussian coordinates. -/
noncomputable def weightedNormSq (u g : ι → ℝ) : ℝ := ∑ i, u i * g i ^ 2

theorem measurable_weightedNormSq (u : ι → ℝ) : Measurable (weightedNormSq u) := by
  unfold weightedNormSq
  fun_prop

private lemma gaussian_central :
    (∫ t in Ioc (-1 : ℝ) 1, (1 - t ^ 2) ∂gaussianReal 0 1) =
      2 / √(2 * π * Real.exp 1) := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x * Real.exp (-(x ^ 2) / 2))
      (Real.exp (-(t ^ 2) / 2) * (1 - t ^ 2)) t := by
    convert! (hasDerivAt_id' t).fun_mul (((hasDerivAt_id' t).pow 2).neg.div_const 2).exp using 1
    simp only [Pi.neg_apply, Pi.pow_apply]
    ring
  have he : √(Real.exp 1) = Real.exp (1 / 2) := by
    rw [← Real.sqrt_sq (Real.exp_pos (1 / 2)).le, sq, ← Real.exp_add]
    norm_num
  rw [← integral_indicator measurableSet_Ioc, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, ← Set.indicator_mul_right _ (gaussianPDFReal 0 1)]
  rw [integral_indicator measurableSet_Ioc]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc (√(2 * π))⁻¹]
  rw [integral_const_mul,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    Real.sqrt_mul (show 0 ≤ 2 * π by positivity), he]
  norm_num [← neg_div, Real.exp_neg]
  ring

private lemma gaussian_id_law :
    HasLaw (id : (ι → ℝ) → ι → ℝ) (gaussianVector ι) (gaussianVector ι) :=
  ⟨aemeasurable_id, Measure.map_id⟩

theorem integrable_weightedNormSq (u : ι → ℝ) :
    Integrable (weightedNormSq u) (gaussianVector ι) := by
  classical
  have hi := isIsotropic_of_hasLaw_gaussianVector (gaussian_id_law (ι := ι))
  exact integrable_finsetSum _ fun i _ => (hi.memLp i).integrable_sq.const_mul (u i)

theorem integral_weightedNormSq (u : ι → ℝ) :
    (∫ g, weightedNormSq u g ∂gaussianVector ι) = ∑ i, u i := by
  classical
  have hg := gaussian_id_law (ι := ι)
  have hi := isIsotropic_of_hasLaw_gaussianVector hg
  unfold weightedNormSq
  have hint (i : ι) : Integrable (fun g : ι → ℝ => u i * g i ^ 2) (gaussianVector ι) :=
    (hi.memLp i).integrable_sq.const_mul (u i)
  rw [integral_finsetSum _ (fun i _ => hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  simpa using congrArg (fun r : ℝ => u i * r) (integral_sq_of_hasLaw_gaussianReal (hg.eval i))

/-- Restrict to a central interval of one coordinate. Independence makes
the other centred terms vanish, giving the lower bound without conditioning. -/
theorem gaussian_deficit_lower {u : ι → ℝ} (hsum : ∑ i, u i = 1) (j : ι) :
    u j * (2 / √(2 * π * Real.exp 1)) ≤
      ∫ g in {g | weightedNormSq u g ≤ 1}, (1 - weightedNormSq u g) ∂gaussianVector ι := by
  classical
  let μ := gaussianVector ι
  let S := {g : ι → ℝ | g j ∈ Ioc (-1 : ℝ) 1}
  have hS : MeasurableSet S := measurableSet_Ioc.preimage (measurable_pi_apply j)
  have hg := gaussian_id_law (ι := ι)
  have hi := isIsotropic_of_hasLaw_gaussianVector hg
  have hint (i : ι) : Integrable (fun g : ι → ℝ => 1 - g i ^ 2) μ :=
    (integrable_const _).sub (hi.memLp i).integrable_sq
  have hi0 (i : ι) (hij : i ≠ j) : (∫ g in S, (1 - g i ^ 2) ∂μ) = 0 := by
    let w := (Ioc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
    have hw : Measurable w := measurable_const.indicator measurableSet_Ioc
    have hind := (hg.iIndepFun_eval.indepFun hij).comp
      (φ := fun x : ℝ => 1 - x ^ 2) (ψ := w) (by fun_prop) hw
    have heq (g : ι → ℝ) : S.indicator (fun g => 1 - g i ^ 2) g = (1 - g i ^ 2) * w (g j) := by
      by_cases h : g j ∈ Ioc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem (show g ∈ S from h), show w (g j) = 1 from Set.indicator_of_mem h _, mul_one]
      · rw [Set.indicator_of_notMem (show g ∉ S from h), show w (g j) = 0 from Set.indicator_of_notMem h _, mul_zero]
    rw [← integral_indicator hS]
    simp_rw [heq]
    have hz : (∫ g, (1 - id g i ^ 2) ∂gaussianVector ι) = 0 := by
      rw [integral_sub (integrable_const _) (hi.memLp i).integrable_sq,
        integral_const, probReal_univ, one_smul, integral_sq_of_hasLaw_gaussianReal (hg.eval i)]
      simp
    have h := hind.integral_fun_mul_eq_mul_integral (hint i).aestronglyMeasurable
      (hw.comp (measurable_pi_apply j)).aestronglyMeasurable
    simp only [Function.comp_apply, hz, zero_mul] at h
    exact h
  have hj : (∫ g in S, (1 - g j ^ 2) ∂μ) = 2 / √(2 * π * Real.exp 1) := by
    have h := (hg.eval j).map_eq
    rw [← gaussian_central, ← h, setIntegral_map measurableSet_Ioc (by fun_prop) (hg.eval j).aemeasurable]
    rfl
  have hsum' (g : ι → ℝ) : 1 - weightedNormSq u g = ∑ i, u i * (1 - g i ^ 2) := by
    simp only [weightedNormSq, mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  calc
    _ = ∫ g in S, (1 - weightedNormSq u g) ∂μ := by
      simp_rw [hsum']
      rw [integral_finsetSum _ (fun i _ => ((hint i).const_mul (u i)).integrableOn)]
      simp_rw [integral_const_mul]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ hij => by rw [hi0 i hij, mul_zero]), hj]
    _ ≤ _ := by
      have hD : MeasurableSet {g | weightedNormSq u g ≤ 1} :=
        measurableSet_le (measurable_weightedNormSq u) measurable_const
      have hI := (integrable_const (μ := μ) (1 : ℝ)).sub (integrable_weightedNormSq u)
      rw [← integral_indicator hS, ← integral_indicator hD]
      apply integral_mono (hI.indicator hS) (hI.indicator hD)
      intro g
      simp only [Set.indicator, Set.mem_ofPred_eq, Pi.sub_apply]
      split_ifs <;> linarith

end DensityMoment

section DensityTilt

open MeasureTheory ProbabilityTheory NLAlib Set Real

/-- Density of a standard normal divided by c relative to the original law. -/
private noncomputable def scaleWeight (c x : ℝ) : ℝ :=
  c * Real.exp (-(c ^ 2 - 1) * x ^ 2 / 2)

private lemma scale_pos {c : ℝ} (hc : 1 ≤ c) (x : ℝ) : 0 ≤ scaleWeight c x :=
  mul_nonneg (by linarith) (Real.exp_pos _).le

private lemma scale_integrable {c : ℝ} (hc : 1 ≤ c) :
    Integrable (scaleWeight c) (gaussianReal 0 1) := by
  refine (integrable_const c).mono' (by unfold scaleWeight; fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (scale_pos hc x)]
  apply mul_le_of_le_one_right (by linarith)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg x)) (by norm_num)

private lemma scale_measure {c : ℝ} (hc : 1 ≤ c) {S : Set ℝ} (hS : MeasurableSet S) :
    ((gaussianReal 0 1).map (fun x => c⁻¹ * x)) S =
      ENNReal.ofReal (∫ x in S, scaleWeight c x ∂gaussianReal 0 1) := by
  have hcp : 0 < c := by linarith
  let v := NNReal.mk (c⁻¹ ^ 2) (sq_nonneg _)
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (by rw [show (v : ℝ) = c⁻¹ ^ 2 by rfl]; positivity)
  have hp (x : ℝ) : gaussianPDFReal 0 v x = gaussianPDFReal 0 1 x * scaleWeight c x := by
    have h := gaussianPDFReal_inv_mul (μ := 0) (v := 1) (inv_pos.mpr hcp).ne' x
    rw [inv_inv, abs_of_pos (inv_pos.mpr hcp), mul_zero, mul_one] at h
    have he : gaussianPDFReal 0 v x = c * gaussianPDFReal 0 1 (c * x) := by
      rw [h, mul_inv_cancel_left₀ hcp.ne']
    rw [he]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, scaleWeight]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    ring_nf
  rw [gaussianReal_map_const_mul, mul_zero, mul_one,
    gaussianReal_apply_eq_integral _ hv, ← integral_indicator hS (f := scaleWeight c),
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, ← Set.indicator_mul_right _ (gaussianPDFReal 0 1), hp,
    integral_indicator hS]

variable {ι : Type*} [Fintype ι]

private lemma scale_pi {c : ι → ℝ} (hc : ∀ i, 1 ≤ c i) :
    (gaussianVector ι).map (fun g i => (c i)⁻¹ * g i) =
      (gaussianVector ι).withDensity (fun g => ENNReal.ofReal (∏ i, scaleWeight (c i) (g i))) := by
  let f (i : ι) (x : ℝ) := (c i)⁻¹ * x
  have hmap := Measure.pi_map_pi (f := f) (μ := fun _ => gaussianReal 0 1) (by
    intro i; unfold f; fun_prop)
  refine hmap.trans (Measure.pi_eq fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  unfold gaussianVector
  rw [Measure.restrict_pi_pi]
  have hi := Integrable.fintype_prod (f := fun i => scaleWeight (c i))
    (μ := fun i => (gaussianReal 0 1).restrict (s i))
    (fun i => (scale_integrable (hc i)).integrableOn)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun g => Finset.prod_nonneg fun i _ => scale_pos (hc i) (g i)),
    integral_fintype_prod_eq_prod (fun i => scaleWeight (c i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (scale_pos (hc i)))]
  exact Finset.prod_congr rfl fun i _ => (scale_measure (hc i) (hs i)).symm

/-- Scaling the coordinates down changes the probability of a set by
a tractable exponential weight. -/
theorem scale_gaussian {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {t : ℝ} (ht : 0 ≤ t)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    (gaussianVector ι).real {g | (fun i => (√(1 + t * u i))⁻¹ * g i) ∈ S} =
      (∏ i, √(1 + t * u i)) *
        ∫ g in S, Real.exp (-t * weightedNormSq u g / 2) ∂gaussianVector ι := by
  let c (i : ι) := √(1 + t * u i)
  have hc (i : ι) : 1 ≤ c i := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg ht (hu i)))
  let F (g : ι → ℝ) (i : ι) := (c i)⁻¹ * g i
  have hF : Measurable F := by unfold F; fun_prop
  have hi : Integrable (fun g : ι → ℝ => ∏ i, scaleWeight (c i) (g i)) (gaussianVector ι) :=
    Integrable.fintype_prod (fun i => scale_integrable (hc i))
  have hp (g : ι → ℝ) : 0 ≤ ∏ i, scaleWeight (c i) (g i) :=
    Finset.prod_nonneg fun i _ => scale_pos (hc i) _
  change (gaussianVector ι).real (F ⁻¹' S) = _
  rw [measureReal_def, ← Measure.map_apply hF hS, scale_pi hc, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hp),
    ENNReal.toReal_ofReal (integral_nonneg hp), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with g
  have hc2 (i : ι) : c i ^ 2 = 1 + t * u i :=
    Real.sq_sqrt (by have := hu i; positivity)
  simp only [scaleWeight, hc2, Finset.prod_mul_distrib, ← Real.exp_sum, weightedNormSq,
    Finset.mul_sum, Finset.sum_div]
  refine congrArg ((∏ i, c i) * ·) (congrArg Real.exp (Finset.sum_congr rfl ?_))
  intro i _
  ring

end DensityTilt

section Density

open MeasureTheory ProbabilityTheory NLAlib Real Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {u : ι → ℝ}

private lemma scale_product (hu : ∀ i, 0 ≤ u i) (hsum : ∑ i, u i = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    √(1 + t) ≤ ∏ i, √(1 + t * u i) := by
  rw [← Real.sqrt_prod _ (fun i _ => by have := hu i; positivity)]
  apply Real.sqrt_le_sqrt
  have h (s : Finset ι) : 1 + ∑ i ∈ s, t * u i ≤ ∏ i ∈ s, (1 + t * u i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have h₁ := mul_nonneg ht (hu i)
      have h₂ := Finset.sum_nonneg (s := s) fun k _ => mul_nonneg ht (hu k)
      nlinarith only [ih, mul_nonneg h₁ h₂, mul_le_mul_of_nonneg_left ih h₁]
  simpa only [← Finset.mul_sum, hsum, mul_one] using h Finset.univ

private lemma weight_lower {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1 - t ^ 2) + t / 2 * (1 - r) ≤ √(1 + t) * Real.exp (-t * r / 2) := by
  have h1 : 1 ≤ √(1 + t) := Real.one_le_sqrt.mpr (by linarith)
  have h2 : √(1 + t) ≤ 1 + t := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h3 := pow_le_pow_left₀ (sub_nonneg.mpr h1)
    (show √(1 + t) - 1 ≤ t by linarith) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  linarith only [h3, Real.sq_sqrt (show 0 ≤ 1 + t by positivity),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg ht hr),
    mul_le_mul_of_nonneg_left hr' (sq_nonneg t)]

/-- Shrinking coordinate i by a factor `1 / √(1+t uᵢ)` moves a point into
the unit ellipsoid only from the enlarged ellipsoid. The density change
therefore bounds the expected deficit by the probability of a thin shell. -/
theorem gaussian_deficit_shell (hu : ∀ i, 0 ≤ u i) (hsum : ∑ i, u i = 1)
    {a : ℝ} (ha : ∀ i, u i ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    t / 2 * (∫ g in {g | weightedNormSq u g ≤ 1}, (1 - weightedNormSq u g) ∂gaussianVector ι) ≤
      (gaussianVector ι).real {g | 1 < weightedNormSq u g ∧ weightedNormSq u g ≤ 1 + t * a} + t ^ 2 := by
  let μ := gaussianVector ι
  let S := {g | weightedNormSq u g ≤ 1}
  let D := {g | 1 < weightedNormSq u g ∧ weightedNormSq u g ≤ 1 + t * a}
  let c := ∏ i, √(1 + t * u i)
  have hS : MeasurableSet S := measurableSet_le (measurable_weightedNormSq u) measurable_const
  have hR (g : ι → ℝ) : 0 ≤ weightedNormSq u g :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (sq_nonneg _)
  have hsub : {g | (fun i => (√(1 + t * u i))⁻¹ * g i) ∈ S} ⊆ S ∪ D := by
    intro g hg
    by_cases h : weightedNormSq u g ≤ 1
    · exact Or.inl h
    refine Or.inr ⟨lt_of_not_ge h, ?_⟩
    have hapos : 0 ≤ a := by
      by_contra! ha'
      have := Finset.sum_nonpos (s := Finset.univ) fun i _ => (ha i).trans ha'.le
      linarith
    refine le_trans ?_ (mul_le_of_le_one_right (show 0 ≤ 1 + t * a by positivity) hg)
    unfold weightedNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : 0 < 1 + t * u i := by have := hu i; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 1 + t * u i ≤ 1 + t * a by gcongr; exact ha i)
      (mul_nonneg (hu i) (sq_nonneg _)))
    rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le]
    rw [mul_left_comm (1 + t * u i), ← mul_assoc (1 + t * u i),
      mul_inv_cancel₀ hpos.ne', one_mul]
  have hW : Integrable (fun g => Real.exp (-t * weightedNormSq u g / 2)) μ := by
    refine (integrable_const 1).mono' (by
      apply Measurable.aestronglyMeasurable
      unfold weightedNormSq
      fun_prop)
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hR g])
  have hI : Integrable (fun g => 1 - weightedNormSq u g) μ :=
    (integrable_const _).sub (integrable_weightedNormSq u)
  have hbound : (μ.real S * (1 - t ^ 2) + t / 2 * (∫ g in S, (1 - weightedNormSq u g) ∂μ)) ≤
      μ.real S + μ.real D := by
    calc
      _ = ∫ g in S, (1 - t ^ 2) + t / 2 * (1 - weightedNormSq u g) ∂μ := by
        rw [integral_add (integrable_const _) (hI.const_mul _).integrableOn,
          setIntegral_const, smul_eq_mul, integral_const_mul]
      _ ≤ ∫ g in S, c * Real.exp (-t * weightedNormSq u g / 2) ∂μ := by
        apply setIntegral_mono_on ((integrable_const _).fun_add (hI.const_mul _)).integrableOn
          (hW.const_mul _).integrableOn hS
        exact fun g hg => (weight_lower ht (hR g) hg).trans
          (mul_le_mul_of_nonneg_right (scale_product hu hsum ht) (Real.exp_pos _).le)
      _ = μ.real {g | (fun i => (√(1 + t * u i))⁻¹ * g i) ∈ S} := by
        rw [integral_const_mul, scale_gaussian hu ht hS]
      _ ≤ _ := (measureReal_mono hsub).trans (measureReal_union_le S D)
  change t / 2 * (∫ g in S, (1 - weightedNormSq u g) ∂μ) ≤ μ.real D + t ^ 2
  linarith only [hbound, mul_le_of_le_one_left (sq_nonneg t) (measureReal_le_one (μ := μ) (s := S))]

/-- A right density at the mean of a weighted chi-square with total weight
one is at least the density of a single squared standard normal there. -/
theorem density_lower [Nonempty ι] (hu : ∀ i, 0 ≤ u i) (hsum : ∑ i, u i = 1)
    {f : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (gaussianVector ι).real {g | 1 < weightedNormSq u g ∧ weightedNormSq u g ≤ 1 + t} ≤
        (f + ε) * t) :
    1 / √(2 * π * Real.exp 1) ≤ f := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hmax (i : ι) : u i ≤ u j := hj i (Finset.mem_univ _)
  have hp : 0 < u j := by
    by_contra! hj'
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => (hmax i).trans hj'
    linarith
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hm : Tendsto (fun t : ℝ => t * u j) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.mul_const (u j), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact mul_pos ht' hp
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_mul_le_mul_left _ hp
  have hlim : Tendsto (fun t : ℝ => u j * (f + ε) + t) (𝓝[>] 0) (𝓝 (u j * (f + ε))) := by
    simpa using ht.const_add (u j * (f + ε))
  refine ge_of_tendsto hlim ?_
  filter_upwards [hm.eventually (h ε hε), self_mem_nhdsWithin] with t hshell ht'
  have ht0 : 0 < t := ht'
  have h1 := mul_le_mul_of_nonneg_left (gaussian_deficit_lower hsum j)
    (show 0 ≤ t / 2 by positivity)
  have h2 := gaussian_deficit_shell hu hsum hmax ht0.le
  apply le_of_mul_le_mul_left _ ht0
  rw [show 2 / √(2 * π * Real.exp 1) = 2 * (1 / √(2 * π * Real.exp 1)) by ring] at h1
  linarith only [h1, h2, hshell]

end Density

section GaussianShell

open MeasureTheory ProbabilityTheory NLAlib Real Metric
open scoped Matrix ENNReal

variable {n m : ℕ}

lemma gaussian_density (n : ℕ) :
    gaussianVector (Fin n) = volume.withDensity (fun v : Fin n → ℝ =>
      ENNReal.ofReal ((√(2*π))⁻¹ ^ n * exp (-‖WithLp.toLp 2 v‖ ^ 2 / 2))) := by
  have hp (v : Fin n → ℝ) : (∏ i, gaussianPDFReal 0 1 (v i)) =
      (√(2*π))⁻¹ ^ n * exp (-‖WithLp.toLp 2 v‖ ^ 2 / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_sum,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Finset.sum_div]
  simp only [← hp]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hi := Integrable.fintype_prod (f := fun _ : Fin n => gaussianPDFReal 0 1)
    (μ := fun i => volume.restrict (s i)) (fun _ => (integrable_gaussianPDFReal 0 1).integrableOn)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun g => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _),
    integral_fintype_prod_eq_prod (fun _ : Fin n => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

/-- Linear change of variables in the standard Gaussian probability of a set. -/
lemma gaussian_change (C : Matrix (Fin n) (Fin n) ℝ) (hc : C.det ≠ 0)
    (S : Set (Fin n → ℝ)) (hS : MeasurableSet S) :
    (gaussianVector (Fin n)).real S =
      |C.det| * (√(2*π))⁻¹ ^ n *
      ∫ v in (fun v => C *ᵥ v) ⁻¹' S, exp (-‖WithLp.toLp 2 (C *ᵥ v)‖ ^ 2 / 2) := by
  let f := fun v : Fin n → ℝ => exp (-‖WithLp.toLp 2 v‖ ^ 2 / 2)
  have hf : Measurable f := by unfold f; fun_prop
  have hd : LinearMap.det C.mulVecLin ≠ 0 := by
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
    exact hc
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [← Matrix.toLin'_apply', LinearMap.det_toLin', Matrix.toLin'_apply'] at hmap
  have hcv := integral_map C.mulVecLin.continuous_of_finiteDimensional.measurable.aemeasurable
    (μ := volume) (hf.indicator hS).aestronglyMeasurable
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
    abs_inv, integral_indicator hS] at hcv
  have hcv' : |C.det|⁻¹ * (∫ v in S, f v) = ∫ v in (fun v => C *ᵥ v) ⁻¹' S, f (C *ᵥ v) := by
    have hm : Measurable (fun v => C *ᵥ v) := C.mulVecLin.continuous_of_finiteDimensional.measurable
    rw [← integral_indicator (hS.preimage hm)]
    exact hcv
  have hdens := gaussian_density n
  have hprob : (gaussianVector (Fin n)).real S =
      (√(2*π))⁻¹ ^ n * ∫ v in S, f v := by
    rw [Measure.real, hdens, withDensity_apply _ hS, ← integral_const_mul]
    let g := fun v => (√(2*π))⁻¹ ^ n * f v
    have hnn : 0 ≤ᵐ[volume.restrict S] g := ae_of_all _ fun v => by
      change 0 ≤ (√(2*π))⁻¹ ^ n * f v
      unfold f
      positivity
    have hg : Integrable g (volume.restrict S) := by
      apply (lintegral_ofReal_ne_top_iff_integrable
        (show AEStronglyMeasurable g (volume.restrict S) from
          (measurable_const.mul hf).aestronglyMeasurable) hnn).mp
      rw [← withDensity_apply _ hS]
      exact hdens ▸ measure_ne_top (gaussianVector (Fin n)) S
    rw [← ofReal_integral_eq_lintegral_ofReal hg hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  rw [hprob, ← hcv']
  field_simp

end GaussianShell

section ShellBound

open MeasureTheory ProbabilityTheory NLAlib Metric Real Filter
open scoped Matrix Topology
open NormedSpace (normalize norm_smul_normalize)

variable {n m : ℕ}

private lemma weight_on_ball (B : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ v, ‖sphericalWeight β B (normalize v)‖ ≤ exp (β * specNorm B ^ 2 / 2) := by
  intro v
  have hv : ‖normalize v‖ ≤ 1 := by
    by_cases h : v = 0
    · simp [h]
    · exact (NormedSpace.norm_normalize h).le
  have hu := norm_toLp_mulVec_le B (normalize v).ofLp
  rw [WithLp.toLp_ofLp] at hu
  have hm := hu.trans (mul_le_of_le_one_right (specNorm_nonneg _) hv)
  rw [sphericalWeight, Real.norm_of_nonneg (exp_pos _).le]
  gcongr

private lemma weight_measurable (B : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) :
    Measurable (sphericalWeight β B) := by
  unfold sphericalWeight
  simp only [EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec, dotProduct]
  fun_prop

private lemma weight_dominates (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) {z β : ℝ}
    (hc : ∀ v, ‖WithLp.toLp 2 (C *ᵥ v)‖^2 =
      β * (z * ‖WithLp.toLp 2 v‖^2 - ‖WithLp.toLp 2 (B *ᵥ v)‖^2))
    (v : EuclideanSpace ℝ (Fin n)) (hv : 1 < ‖v‖) :
    exp (-‖WithLp.toLp 2 (C *ᵥ v.ofLp)‖^2 / 2) ≤
      exp (-β*z/2) * sphericalWeight β B (normalize v) := by
  have hnorm : ‖WithLp.toLp 2 (C *ᵥ v.ofLp)‖ =
      ‖v‖ * ‖WithLp.toLp 2 (C *ᵥ (normalize v).ofLp)‖ := by
    calc
      _ = ‖WithLp.toLp 2 (C *ᵥ (‖v‖ • normalize v).ofLp)‖ := by rw [norm_smul_normalize]
      _ = _ := by
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg
          (norm_nonneg _)]
  have hp := pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left
    (norm_nonneg (WithLp.toLp 2 (C *ᵥ (normalize v).ofLp))) hv.le) 2
  rw [← hnorm, hc (normalize v).ofLp, WithLp.toLp_ofLp,
    NormedSpace.norm_normalize (norm_pos_iff.mp (zero_lt_one.trans hv))] at hp
  rw [sphericalWeight, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hp])

/-- Integrate over a shell and bound the decreasing radial exponential
by its value on the inner boundary. -/
theorem shell_bound (B : Matrix (Fin m) (Fin n) ℝ) {β z t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) (C : Matrix (Fin n) (Fin n) ℝ) (hc : C.det ≠ 0)
    (u : Fin n → ℝ) (hu : ∀ v, weightedNormSq u (C *ᵥ v) = ‖WithLp.toLp 2 v‖^2)
    (hquad : ∀ v, ‖WithLp.toLp 2 (C *ᵥ v)‖^2 =
      β * (z * ‖WithLp.toLp 2 v‖^2 - ‖WithLp.toLp 2 (B *ᵥ v)‖^2)) :
    (gaussianVector (Fin n)).real {g | 1 < weightedNormSq u g ∧ weightedNormSq u g ≤ 1+t} ≤
      |C.det| * (√(2*π))⁻¹ ^ n * (exp (-β*z/2) * (((√(1+t))^n - 1) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
        spherical (directionLaw n) β B)) := by
  let R := √(1+t)
  let S := closedBall (0 : EuclideanSpace ℝ (Fin n)) R \ closedBall 0 1
  have hR : 1 ≤ R := one_le_sqrt.mpr (by linarith)
  have hm := measurable_weightedNormSq u
  rw [gaussian_change C hc {g | 1 < weightedNormSq u g ∧ weightedNormSq u g ≤ 1+t}
    ((measurableSet_lt measurable_const hm).inter
    (measurableSet_le hm measurable_const))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let G := fun v : EuclideanSpace ℝ (Fin n) => exp (-‖WithLp.toLp 2 (C *ᵥ v.ofLp)‖^2 / 2)
  have hG : Measurable G := by
    simp only [G, EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec, dotProduct]
    fun_prop
  have hS : MeasurableSet S := measurableSet_closedBall.diff measurableSet_closedBall
  have hmap := PiLp.volume_preserving_toLp (Fin n)
  have he : (fun v => C *ᵥ v) ⁻¹' {g | 1 < weightedNormSq u g ∧ weightedNormSq u g ≤ 1+t} =
      (WithLp.toLp 2) ⁻¹' S := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hu, S, Set.mem_sdiff, mem_closedBall_zero_iff,
      not_le, R, le_sqrt (norm_nonneg _) (by positivity : 0 ≤ 1+t)]
    rw [and_comm, one_lt_sq_iff₀ (norm_nonneg _)]
  have hi : (∫ v in WithLp.toLp 2 ⁻¹' S, exp (-‖WithLp.toLp 2 (C *ᵥ v)‖^2 / 2)) =
      ∫ v in S, G v := by
    rw [← integral_indicator hS, ← integral_indicator (hS.preimage hmap.measurable)]
    exact (integral_map hmap.measurable.aemeasurable
      (hG.indicator hS).aestronglyMeasurable).symm.trans (by rw [hmap.map_eq])
  rw [he, hi, spherical, ← shell_direction _ (weight_measurable B β) (weight_on_ball B hβ) hR,
    ← integral_const_mul]
  have hI : IntegrableOn G S volume :=
    (integrableOn_const (C := (1:ℝ)) (measure_ne_top_of_subset Set.sdiff_subset
      measure_closedBall_lt_top.ne)).mono' hG.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (by dsimp [G]; linarith [sq_nonneg ‖WithLp.toLp 2 (C *ᵥ v.ofLp)‖]))
  have hF : IntegrableOn (fun v => sphericalWeight β B (normalize v)) S volume :=
    (integrableOn_const (C := exp (β * specNorm B ^ 2 / 2))
      (measure_ne_top_of_subset Set.sdiff_subset measure_closedBall_lt_top.ne)).mono'
      ((weight_measurable B β).comp (measurable_normalize n)).aestronglyMeasurable
      (ae_of_all _ (weight_on_ball B hβ))
  refine integral_mono_ae hI (hF.const_mul _) ?_
  filter_upwards [ae_restrict_mem hS] with v hv
  exact weight_dominates B C hquad v (lt_of_not_ge (fun h => hv.2 (mem_closedBall_zero_iff.mpr h)))

/-- The derivative of shell volume at the unit radius, with t the increase
in squared radius. -/
private lemma shell_slope (n : ℕ) (K : ℝ) :
    Tendsto (fun t : ℝ => K * (√(1+t) ^ n - 1) / t) (𝓝[>] 0) (𝓝 (K * (n/2))) := by
  have hd : HasDerivAt (fun t : ℝ => K * (√(1+t) ^ n - 1)) (K * (n/2)) 0 := by
    have h := (((((hasDerivAt_id' (0 : ℝ)).const_add 1).sqrt (by norm_num)).pow n).sub_const 1).const_mul K
    convert! h using 1
    simp only [add_zero, Real.sqrt_one, one_pow]
    ring
  have ht := hd.tendsto_slope_zero_right
  simpa [div_eq_inv_mul] using ht

/-- The density lower bound with the geometric normalisation of the shell. -/
lemma stationary_shell [Nonempty (Fin n)] (B : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ (z d : ℝ), (singularValues B 0)^2 < z ∧ d^2 = β^n * (Bᵀ * B).charpoly.eval z ∧
      1 / √(2 * π * exp 1) ≤ d * (√(2*π))⁻¹ ^ n * exp (-β*z/2) *
        volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
        spherical (directionLaw n) β B * (n/2) := by
  obtain ⟨z, hz, u, C, hu, hsum, hc, hd, he, hq⟩ := stationary_matrix B hβ
  refine ⟨z, |C.det|, hz, by rw [sq_abs, hd], density_lower (fun i => (hu i).le) hsum ?_⟩
  intro ε hε
  let K := |C.det| * (√(2*π))⁻¹ ^ n * exp (-β*z/2) *
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) * spherical (directionLaw n) β B
  filter_upwards [(shell_slope n K).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
    self_mem_nhdsWithin] with t ht ht₀
  have ht' := (div_lt_iff₀ (show 0 < t from ht₀)).mp ht
  refine (shell_bound B hβ ht₀ C hc u he hq).trans ?_
  refine le_trans (le_of_eq ?_) ht'.le
  unfold K
  ring

/-- A deterministic spherical lower bound at the stationary point. The
parameter z need not be chosen measurably as B varies. -/
theorem spherical_lower [Nonempty (Fin n)] (B : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ z : ℝ, (singularValues B 0)^2 < z ∧
      1 ≤ (2 * π * exp 1) * (√(β / 2)) ^ (2 * n) / (Gamma ((n : ℝ) / 2)) ^ 2 *
        (spherical (directionLaw n) β B)^2 * ((Bᵀ * B).charpoly.eval z * exp (-β * z)) := by
  obtain ⟨z, d, hz, hd, hi⟩ := stationary_shell B hβ
  refine ⟨z, hz, ?_⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Fin.pos_iff_nonempty.mpr inferInstance)
  have hg := Gamma_pos_of_pos (show 0 < (n:ℝ) / 2 by positivity)
  have hvol : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      √π ^ n / (n/2 * Gamma (n/2)) := by
    rw [Measure.real, EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_one,
      one_pow, one_mul, Gamma_add_one (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [hvol] at hi
  have hi' := pow_le_pow_left₀ (by positivity) hi 2
  have he : exp (-β*z/2)^2 = exp (-β*z) := by rw [sq, ← exp_add, add_halves]
  rw [div_pow, one_pow, sq_sqrt (by positivity), one_div, inv_le_iff_one_le_mul₀ (by positivity)]
    at hi'
  refine hi'.trans_eq ?_
  have hπ : ((√(2*π))⁻¹ ^ n)^2 * (√π ^ n)^2 = (2:ℝ)⁻¹ ^ n := by
    rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_pow, inv_pow,
      sq_sqrt (by positivity), sq_sqrt pi_pos.le]
    congr 1
    field_simp
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hd, he, div_pow, pow_mul (√(β/2)),
    sq_sqrt (by positivity), div_pow, mul_pow]
  rw [div_pow β, div_eq_mul_inv (β^n), ← inv_pow, ← hπ]
  field_simp

end ShellBound

end SubGaussian.UpperTails
