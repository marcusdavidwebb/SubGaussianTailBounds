import SingularValueBounds.UnitUpper.Directions
import SingularValueBounds.UnitUpper.NearEdge
import SingularValueBounds.UnitUpper.Stopping

/-! # The Gaussian integral and the reduction to tilted moments -/

namespace SubGaussian.UpperTails

section GaussianRadius

open MeasureTheory Real Set Polynomial NLAlib
open scoped Matrix ENNReal

local notation "E" => EuclideanSpace ℝ

variable {m n : ℕ} {x : ℝ}

/-- The integrand in the single-vector Gaussian representation, using the
unnormalised Gram determinant and squared radial coordinate. -/
noncomputable def gaussianRadial (x y : ℝ) (v : E (Fin n)) (B : Matrix (Fin m) (Fin n) ℝ) :=
  y ^ ((n:ℝ)/2-1) * exp (-x*y/2) *
    (sphericalWeight y B v * (Bᵀ * B).charpoly.eval x)

private lemma radial_direction (hn : 1 ≤ n) (B : Matrix (Fin m) (Fin n) ℝ)
    (hM : (Matrix.scalar _ x - Bᵀ * B).PosDef)
    (v : E (Fin n)) (hv : ‖v‖ = 1) :
    let q := quadForm (Matrix.scalar _ x - Bᵀ * B) v.ofLp
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (gaussianRadial x y v B)) =
      ENNReal.ofReal (((2:ℝ)^((n:ℝ)/2) * Gamma ((n:ℝ)/2) * (Bᵀ * B).charpoly.eval x) *
        q ^ (-(n:ℝ)/2)) := by
  intro q
  let d := (n:ℝ)/2
  have hd : 0 < d := by unfold d; positivity
  have hq : 0 < q := hM.quadForm_pos (by
    intro he
    have hz : v = 0 := by rw [← WithLp.toLp_ofLp 2 v, he]; rfl
    simp [hz] at hv)
  have hp : 0 < (Bᵀ * B).charpoly.eval x := by rw [Matrix.eval_charpoly]; exact hM.det_pos
  have hq' : q = x - ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2 := by
    unfold q
    rw [show Matrix.scalar (Fin n) x = x • (1 : Matrix (Fin n) (Fin n) ℝ) from
      Algebra.algebraMap_eq_smul_one x, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      quadForm_sub_left, quadForm_smul_left, quadForm_one, quadForm_conjTranspose_mul_self,
      WithLp.toLp_ofLp, hv, one_pow]
    simp
  let F := fun y : ℝ => y ^ (d-1) * exp (-(q/2*y))
  have hi := integral_rpow_mul_exp_neg_mul_Ioi hd (show 0 < q/2 by positivity)
  have hI : IntegrableOn F (Ioi (0:ℝ)) :=
    Integrable.of_integral_ne_zero (hi.symm ▸
      (mul_pos (rpow_pos_of_pos (by positivity) d) (Gamma_pos_of_pos hd)).ne')
  have he (y : ℝ) : gaussianRadial x y v B = F y * (Bᵀ * B).charpoly.eval x := by
    unfold gaussianRadial F sphericalWeight d
    rw [← mul_assoc, mul_assoc (y ^ _), ← exp_add, hq']
    ring_nf
  simp_rw [he]
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => F y * (Bᵀ * B).charpoly.eval x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    change 0 ≤ F y * _
    unfold F
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.mul_const _) hnon, integral_mul_const]
  change (∫ y in Ioi (0:ℝ), F y) = (1 / (q/2)) ^ d * Gamma d at hi
  rw [hi, show 1/(q/2) = 2/q by field_simp, Real.div_rpow (by norm_num) hq.le,
    neg_div, Real.rpow_neg hq.le]
  unfold d
  congr 1
  ring

theorem gaussian_radial (hn : 1 ≤ n) (B : Matrix (Fin m) (Fin n) ℝ)
    (hM : (Matrix.scalar _ x - Bᵀ * B).PosDef) :
    (∫⁻ v, ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (gaussianRadial x y v B) ∂volume ∂directionLaw n) =
      ENNReal.ofReal ((2:ℝ)^((n:ℝ)/2) * Gamma ((n:ℝ)/2) * √((Bᵀ * B).charpoly.eval x)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let M := Matrix.scalar _ x - Bᵀ * B
  let q := fun v : E (Fin n) => quadForm M v.ofLp
  let K := (2:ℝ)^((n:ℝ)/2) * Gamma ((n:ℝ)/2)
  have hg := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 by positivity)
  have hK : 0 < K := by unfold K; positivity
  have hp : 0 < (Bᵀ * B).charpoly.eval x := by rw [Matrix.eval_charpoly]; exact hM.det_pos
  obtain ⟨hi, ht⟩ := angular_power hn hM
  let H := fun v => K * (Bᵀ * B).charpoly.eval x * q v ^ (-(n:ℝ)/2)
  have hnn : 0 ≤ᵐ[directionLaw n] H := by
    refine ae_of_all _ fun v => ?_
    have hq : 0 ≤ q v := hM.posSemidef.quadForm_nonneg _
    change 0 ≤ K * _ * _
    positivity
  refine Eq.trans (b := ∫⁻ v, ENNReal.ofReal (H v) ∂directionLaw n)
    (lintegral_congr_ae ((directionLaw_unit (n := n)).mono fun v hv => radial_direction hn B hM v hv)) ?_
  have hint : Integrable H (directionLaw n) := hi.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  unfold H q M
  rw [integral_const_mul, ht, ← Matrix.eval_charpoly]
  change ENNReal.ofReal (K * _ * _) = ENNReal.ofReal (K * _)
  congr 1
  rw [mul_assoc, ← div_eq_mul_inv]
  congr 1
  rw [div_eq_iff (sqrt_pos.mpr hp).ne', ← sq, sq_sqrt hp.le]

end GaussianRadius

section RadialExpectation

open MeasureTheory ProbabilityTheory Real Set Polynomial NLAlib
open scoped Matrix ENNReal

local notation "E" => EuclideanSpace ℝ

private lemma le_positive_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℝ) :
    ENNReal.ofReal (∫ ω, f ω ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ := by
  by_cases h : Integrable f μ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ENNReal.ofReal_toReal_le
  · rw [integral_undef h, ENNReal.ofReal_zero]
    exact bot_le

private lemma radial_fubini {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {a : Measure X} {b : Measure Y} {c : Measure Z}
    [SFinite a] [SFinite b] [SFinite c] (f : X → Y → Z → ℝ)
    (hf : Measurable (fun p : X × Y × Z => f p.1 p.2.1 p.2.2))
    (lb : X → ℝ) (h : ∀ᵐ x ∂a, lb x ≤ ∫ y, ∫ z, f x y z ∂c ∂b) :
    ENNReal.ofReal (∫ x, lb x ∂a) ≤
      ∫⁻ z, ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f x y z) ∂a ∂b ∂c := by
  let F := fun x y z => ENNReal.ofReal (f x y z)
  have h₁ : Measurable (fun p : X × Y => ∫⁻ z, F p.1 p.2 z ∂c) :=
    (show Measurable (fun p : (X × Y) × Z => F p.1.1 p.1.2 p.2) from
      hf.ennreal_ofReal.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
  have h₂ : Measurable (fun p : Y × Z => ∫⁻ x, F x p.1 p.2 ∂a) :=
    (show Measurable (fun p : (Y × Z) × X => F p.2 p.1.1 p.1.2) from
      hf.ennreal_ofReal.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ∫⁻ z, F x y z ∂c ∂b ∂a := by
      refine (le_positive_integral _).trans (lintegral_mono_ae ?_)
      filter_upwards [h] with x hx
      exact ((ENNReal.ofReal_le_ofReal hx).trans (le_positive_integral _)).trans
        (lintegral_mono fun _ => le_positive_integral _)
    _ = ∫⁻ y, ∫⁻ x, ∫⁻ z, F x y z ∂c ∂a ∂b :=
      lintegral_lintegral_swap (f := fun x y => ∫⁻ z, F x y z ∂c) h₁.aemeasurable
    _ = ∫⁻ y, ∫⁻ z, ∫⁻ x, F x y z ∂a ∂c ∂b :=
      lintegral_congr fun y => lintegral_lintegral_swap (f := fun x z => F x y z)
        ((hf.ennreal_ofReal.comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable)
    _ = _ := lintegral_lintegral_swap (f := fun y z => ∫⁻ x, F x y z ∂a) h₂.aemeasurable

variable {m n : ℕ} {x s : ℝ}

lemma measurable_gaussianRadial (m n : ℕ) (x : ℝ) :
    Measurable (fun p : ℝ × E (Fin n) × Matrix (Fin m) (Fin n) ℝ =>
      gaussianRadial x p.1 p.2.1 p.2.2) := by
  have hd : Measurable (fun B : Matrix (Fin m) (Fin n) ℝ => (Bᵀ * B).charpoly.eval x) :=
    (measurable_evolve_eval n 0 x).comp (measurable_id.matrix_transpose.matrix_mul measurable_id)
  have hw : Measurable (fun p : ℝ × E (Fin n) × Matrix (Fin m) (Fin n) ℝ =>
      sphericalWeight p.1 p.2.2 p.2.1) := by
    simp only [sphericalWeight, EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec, dotProduct]
    fun_prop
  have hd' : Measurable (fun p : ℝ × E (Fin n) × Matrix (Fin m) (Fin n) ℝ =>
      (p.2.2ᵀ * p.2.2).charpoly.eval x) := hd.comp measurable_snd.snd
  unfold gaussianRadial
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ}

/-- The radial lower bound only needs the pointwise estimates on a selected
interval of positive squared radii. -/
theorem gaussian_radial_expectation (hn : 1 ≤ n)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hs : 0 < s) {I : Set ℝ} (hI : I ⊆ Ioi (0:ℝ)) (hIm : MeasurableSet I)
    (lb : ℝ → ℝ)
    (h : ∀ y ∈ I, lb y ≤ ∫ v, ∫ ω in below A s,
      gaussianRadial ((√m+√n+s)^2) y v (A ω) ∂μ ∂directionLaw n) :
    let x := (√m+√n+s)^2
    (∫ y in I, lb y) ≤ (2:ℝ)^((n:ℝ)/2) * Gamma ((n:ℝ)/2) *
      ∫ ω in below A s, √(((A ω)ᵀ * A ω).charpoly.eval x) ∂μ := by
  intro x
  let K := (2:ℝ)^((n:ℝ)/2) * Gamma ((n:ℝ)/2)
  let S := below A s
  have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ fun i => (hsg i).aemeasurable
  have hS : NullMeasurableSet S μ := by
    simp only [S, below, singularValues_zero_eq_specNorm]
    exact nullMeasurableSet_lt (continuous_specNorm.measurable.comp_aemeasurable hA) aemeasurable_const
  have hg := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 by positivity)
  have hK : 0 < K := by unfold K; positivity
  have hm := measurable_gaussianRadial m n x
  have hlow : ∀ᵐ y ∂volume.restrict I, lb y ≤
      ∫ v, ∫ B, gaussianRadial x y v B ∂(μ.restrict S).map A ∂directionLaw n := by
    filter_upwards [ae_restrict_mem hIm] with y hy
    refine (h y hy).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [] with v
    have hmv : Measurable (gaussianRadial x y v (m := m)) :=
      hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact (integral_map hA.restrict hmv.aestronglyMeasurable).symm
  have := Measure.isFiniteMeasure_map (μ := μ.restrict S) (f := A)
  have hh := radial_fubini (gaussianRadial (m := m) (n := n) x) hm lb hlow
  let G := fun ω => √(((A ω)ᵀ * A ω).charpoly.eval x)
  have hint : Integrable G (μ.restrict S) := by
    have hdet := det_memLp hsg x
    have hG : MemLp G 2 μ := by
      apply (memLp_two_iff_integrable_sq hdet.aemeasurable.sqrt.aestronglyMeasurable).2
      simp only [Real.sq_sqrt']
      exact hdet.pos_part.integrable (by norm_num)
    exact (hG.integrable (by norm_num)).integrableOn
  have hnn : 0 ≤ᵐ[μ.restrict S] (fun ω => K * G ω) :=
    ae_of_all _ fun _ => mul_nonneg hK.le (sqrt_nonneg _)
  have hmf : Measurable (fun B : Matrix (Fin m) (Fin n) ℝ =>
      ∫⁻ v, ∫⁻ y in I, ENNReal.ofReal (gaussianRadial x y v B) ∂volume ∂directionLaw n) :=
    (show Measurable (fun p : (Matrix (Fin m) (Fin n) ℝ × E (Fin n)) × ℝ =>
      ENNReal.ofReal (gaussianRadial x p.2 p.1.2 p.1.1)) from
      hm.ennreal_ofReal.comp (measurable_snd.prodMk
        (measurable_fst.snd.prodMk measurable_fst.fst))).lintegral_prod_right'.lintegral_prod_right'
  rw [lintegral_map' hmf.aemeasurable hA.restrict] at hh
  change _ ≤ K * ∫ ω in S, G ω ∂μ
  rw [← integral_const_mul, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn),
    ofReal_integral_eq_lintegral_ofReal (hint.const_mul K) hnn]
  refine hh.trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem₀ hS] with ω hω
  have hM := (posDef_sub_gram_iff (A ω) (by positivity : 0 < √m + √n + s)).mpr hω
  exact (lintegral_mono fun _ => lintegral_mono_set hI).trans_eq (gaussian_radial hn (A ω) hM)

end RadialExpectation

section RadialReduction

open MeasureTheory ProbabilityTheory NLAlib Polynomial Real Set
open scoped Matrix

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s : ℝ}

/-- The radius interval used for the one-vector integral. -/
noncomputable def radii (m n : ℕ) : Set ℝ :=
  let k := √((n:ℝ)/m)
  let h := ((√m + √n) / (√m * √n)) ^ (2/3 : ℝ)
  let β := k/(1+k)
  Ioo (β * (1 - 12*h/(5*(1+k)))) β

/-- The tilted bound expressed under the original probability measure.
The row-wise change of measure cancels against its normalising factors. -/
def TiltedEstimate (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ) (s y : ℝ) : Prop :=
  let x := (√m+√n+s)^2
  let k := √((n:ℝ)/m)
  let Q := (evolve m (X^n)).eval x
  exp (-1) * Q * (1 - y/((1-y)*k) * sharpRatio m n x) ≤
    (1-y)^((m:ℝ)/2) * ∫ v, ∫ ω in below A s,
      sphericalWeight y (A ω) v * ((A ω)ᵀ * A ω).charpoly.eval x ∂μ ∂directionLaw n

lemma radii_bounds (hn : 1 ≤ n) (hnm : n ≤ m) (hnear : NearRegime m n s)
    {y : ℝ} (hy : y ∈ radii m n) :
    let k := √((n:ℝ)/m)
    0 < y ∧ y < 1/2 ∧ 0.88 ≤ y/((1-y)*k) ∧ y/((1-y)*k) ≤ 1 := by
  intro k
  let h := ((√m + √n) / (√m * √n)) ^ (2/3 : ℝ)
  have hu : h < 0.05 := hnear.scale
  have hm := hn.trans hnm
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1 := sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm))
  have hy₀ : k/(1+k) * (1-12*h/(5*(1+k))) < y := hy.1
  have hy' : y < k/(1+k) := hy.2
  have hy₁ : y < 1/2 := hy'.trans_le (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hl : 0.88*k/(1+0.88*k) ≤ y := by
    refine le_trans ?_ hy₀.le
    field_simp
    linarith only [hu, mul_lt_mul_of_pos_right hu hk, sq_nonneg k, hk]
  have hpos : 0 < y := lt_of_lt_of_le (by positivity) hl
  have hv : 0 < (1-y)*k := mul_pos (by linarith) hk
  rw [div_le_iff₀ (by positivity)] at hl
  rw [lt_div_iff₀ (by positivity)] at hy'
  exact ⟨hpos, hy₁, (le_div_iff₀ hv).mpr (by linarith), (div_le_iff₀ hv).mpr (by linarith)⟩

private lemma weight_factor (m n : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    y ^ ((n:ℝ)/2-1) * exp (-x*y/2) =
    exp (-(abelF m n y x)/2) / y * (1-y)^((m:ℝ)/2) := by
  rw [rpow_def_of_pos hy, rpow_def_of_pos (sub_pos.mpr hy'), ← exp_add,
    div_mul_eq_mul_div, ← exp_add]
  rw [eq_div_iff hy.ne']
  conv_lhs => rhs; rw [← exp_log hy]
  rw [← exp_add]
  unfold abelF
  ring_nf

theorem radial_of_tilted (hn : 1 ≤ n) (hnm : n ≤ m)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hnear : NearRegime m n s) (ht : ∀ y ∈ radii m n, TiltedEstimate μ A s y) :
    radialLower m n s ≤ ∫ ω in below A s, √(detRatio A ((√m+√n+s)^2) ω) ∂μ := by
  have hs := hnear.positive
  let x := (√m+√n+s)^2
  let k := √((n:ℝ)/m)
  let Q := (evolve m (X^n)).eval x
  let K := (2:ℝ)^((n:ℝ)/2) * Gamma ((n:ℝ)/2)
  have hg := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 by positivity)
  have hK : 0 < K := by unfold K; positivity
  have hQ : 0 < Q := evolve_X_pow_pos hn hnm le_rfl
    (pow_lt_pow_left₀ (lt_add_of_pos_right _ hs) (by positivity) (by decide))
  have hI : radii m n ⊆ Ioi (0:ℝ) := fun _ hy => (radii_bounds hn hnm hnear hy).1
  have h := gaussian_radial_expectation hn hsg hs hI measurableSet_Ioo
    (fun y => exp (-1) * Q * radialKernel m n x k y) (by
      intro y hy
      obtain ⟨hy₀, hy', _⟩ := radii_bounds hn hnm hnear hy
      have hty := ht y hy
      simp only [gaussianRadial, integral_const_mul]
      rw [weight_factor m n _ hy₀ (by linarith)]
      conv_rhs => rw [mul_assoc]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left hty (show 0 ≤ exp (-(abelF m n y x)/2) / y by positivity))
      unfold Q k radialKernel x
      ring)
  let P := fun ω => ((A ω)ᵀ * A ω).charpoly.eval x
  have hi : exp (-1)*Q*(∫ y in radii m n, radialKernel m n x k y) ≤
      K * ∫ ω in below A s, √(P ω) ∂μ := by
    rw [← integral_const_mul]
    exact h
  change exp (-1) * √Q / K * (∫ y in radii m n, radialKernel m n x k y) ≤
    ∫ ω in below A s, √(P ω / Q) ∂μ
  have he (a : ℝ) : √(a/Q) = √a / √Q := by
    rw [div_eq_mul_inv, Real.sqrt_mul' _ (inv_pos.mpr hQ).le, Real.sqrt_inv, div_eq_mul_inv]
  simp_rw [he, integral_div]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hK (sqrt_pos.mpr hQ)]
  linarith only [hi, congrArg (fun b => exp (-1)*b *
    (∫ y in radii m n, radialKernel m n x k y)) (Real.sq_sqrt hQ.le)]

/-- The tilted determinant estimate, with all radius and dimension
conditions supplied by the preceding parts of the proof. -/
def TiltedEstimateAtEdge : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m n : ℕ) (A : Ω → Matrix (Fin m) (Fin n) ℝ),
    1 ≤ n → n ≤ m →
    iIndepFun (fun i ω => A ω i) μ →
    (∀ i, IsIsotropic (fun ω => A ω i) μ) →
    (∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ) →
    ∀ s : ℝ, NearRegime m n s → ∀ y ∈ radii m n, TiltedEstimate μ A s y

private lemma unit_proxy : (⟨(1 : ℝ)^2, sq_nonneg 1⟩ : NNReal) = 1 :=
  Subtype.ext (one_pow 2)

/-- A violation must lie in the near-edge regime, where the radial integral
and tilted estimate yield a contradiction. -/
theorem sharp_of_tilted (ht : TiltedEstimateAtEdge.{u})
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m n : ℕ) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i)
      ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ μ)
    (s : ℝ) (hs : 0 ≤ s) :
    (μ {ω | NLAlib.singularValues (A ω) 0 ≥ √m + √n + s}).toReal ≤
      Real.exp (-(s^2)/2) := by
  rw [unit_proxy] at hsg
  suffices μ.real (exceeds A s) ≤ Real.exp (-(s^2)/2) by
    simpa [Measure.real, exceeds] using this
  by_contra! hp
  have hnear := violation_near hn hnm hi hiso hsg hs hp
  have hM := radial_of_tilted hn hnm hsg hnear (ht μ m n A hn hnm hi hiso hsg s hnear)
  apply hp.not_ge
  have hs' : s < 1 := hnear.small.trans (by norm_num)
  exact near_of_radial hn hnm hi hiso hsg hnear.positive hs' hnear.near
    (fun _ _ => near_of_integral hn hnm hnear.positive hnear.scale.le hnear.location hM)

end RadialReduction

end SubGaussian.UpperTails
