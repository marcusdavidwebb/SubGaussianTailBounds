import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import SingularValueBounds.UnitUpper.SphericalMoments

/-! # The tilted law and the directional second moments -/

namespace SubGaussian.UpperTails

section TiltedRow

open MeasureTheory ProbabilityTheory NLAlib Real
open scoped Matrix RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

noncomputable def rowLambda (a : Ω → Fin n → ℝ) (β : ℝ) (v : E (Fin n)) (ω : Ω) : ℝ :=
  β * (v.ofLp ⬝ᵥ a ω) ^ 2 / 2

noncomputable def rowDensity (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β : ℝ)
    (v : E (Fin n)) (ω : Ω) : ℝ :=
  exp (rowLambda a β v ω) / ∫ x, exp (rowLambda a β v x) ∂μ

/-- Exponential change of the row law. The normalisation is built into
Mathlib's tilted measure. -/
noncomputable def tiltedRow (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β : ℝ)
    (v : E (Fin n)) : Measure Ω :=
  μ.tilted (rowLambda a β v)

noncomputable def tiltedMoment (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β : ℝ)
    (v : E (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, a ω i * a ω j ∂tiltedRow μ a β v

noncomputable def rowLoss (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β : ℝ)
    (v : E (Fin n)) : ℝ := -Real.log (rowFactor μ a β v)

noncomputable def rowTraceShift (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β : ℝ)
    (v : E (Fin n)) : ℝ :=
  √(1-β) * ∫ ω, (‖WithLp.toLp 2 (a ω)‖^2 - n) * exp (rowLambda a β v ω) ∂μ

theorem tiltedRow_eq_withDensity (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β : ℝ) (v : E (Fin n)) :
    tiltedRow μ a β v = μ.withDensity (fun ω => ENNReal.ofReal (rowDensity μ a β v ω)) :=
  rfl

theorem integral_tiltedRow (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β : ℝ) (v : E (Fin n))
    (f : Ω → ℝ) :
    (∫ ω, f ω ∂tiltedRow μ a β v) =
      (∫ ω, f ω * exp (rowLambda a β v ω) ∂μ) / ∫ ω, exp (rowLambda a β v ω) ∂μ := by
  rw [tiltedRow, integral_tilted, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm]

variable {μ : Measure Ω} {a : Ω → Fin n → ℝ} {β : ℝ} {v : E (Fin n)}

theorem row_lambda_integrable (hsg : IsSubgaussianVector a 1 μ) (hβ : β < 1) (hv : ‖v‖ = 1) :
    Integrable (fun ω => exp (rowLambda a β v ω)) μ := by
  have hnorm : ‖WithLp.toLp 2 v.ofLp‖₊ = 1 := by
    rw [← NNReal.coe_eq_one, coe_nnnorm, WithLp.toLp_ofLp, hv]
  have hx := hsg.hasSubgaussianMGF v.ofLp
  simp only [hnorm, one_pow, mul_one, RCLike.re_to_real] at hx
  have ht : 2 * (β / 2) * ((1 : NNReal) : ℝ) < 1 := by rw [NNReal.coe_one]; linarith
  simpa only [rowLambda, div_mul_eq_mul_div] using hx.integrable_exp_mul_sq ht

theorem tiltedRow_probability [IsProbabilityMeasure μ] (hsg : IsSubgaussianVector a 1 μ)
    (hβ : β < 1) (hv : ‖v‖ = 1) : IsProbabilityMeasure (tiltedRow μ a β v) :=
  isProbabilityMeasure_tilted (row_lambda_integrable hsg hβ hv)

/-- An exponential bound with a slightly larger exponent gives integrable
second moments after tilting, including at β = 1/2. -/
theorem tilted_norm_integrable (hsg : IsSubgaussianVector a 1 μ)
    (hβ : β ≤ 1/2) (hv : ‖v‖ = 1) :
    Integrable (fun ω => ‖WithLp.toLp 2 (a ω)‖^2) (tiltedRow μ a β v) := by
  let Z (ω : Ω) := ‖WithLp.toLp 2 (a ω)‖^2
  have hZ : AEMeasurable Z μ := by
    have hm : Measurable (fun z : Fin n → ℝ => ‖WithLp.toLp 2 z‖^2) := by
      simp only [EuclideanSpace.norm_toLp_sq_eq_sum_sq]
      fun_prop
    exact hm.comp_aemeasurable hsg.aemeasurable
  have hi := row_lambda_integrable hsg (show β < 1 by linarith) hv
  have hθ : 2 * (3 / 8 : ℝ) * ((1 : NNReal) : ℝ) < 1 := by norm_num
  rw [tiltedRow, integrable_tilted_iff hi]
  refine ((hsg.integrable_exp_mul_norm_sq hθ).const_mul 8).mono'
    (hi.aestronglyMeasurable.mul hZ.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  have h0 : 0 ≤ Z ω := sq_nonneg _
  have hb : (v.ofLp ⬝ᵥ a ω) ^ 2 ≤ Z ω := by
    have h := abs_real_inner_le_norm (WithLp.toLp 2 (a ω)) v
    rw [hv, mul_one, ← WithLp.toLp_ofLp 2 v, EuclideanSpace.inner_toLp_toLp,
      star_trivial] at h
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  have hx : rowLambda a β v ω ≤ Z ω / 4 := by
    unfold rowLambda
    linarith only [mul_le_mul_of_nonneg_right hβ (sq_nonneg (v.ofLp ⬝ᵥ a ω)), hb]
  change ‖exp (rowLambda a β v ω) * Z ω‖ ≤ 8 * exp (3/8 * Z ω)
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le h0)]
  calc
    _ ≤ exp (Z ω / 4) * (8 * exp (Z ω / 8)) :=
      mul_le_mul (exp_le_exp.mpr hx) (by linarith only [add_one_le_exp (Z ω / 8)]) h0 (exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← exp_add]; ring_nf

theorem tilted_memLp (hsg : IsSubgaussianVector a 1 μ)
    (hβ : β ≤ 1/2) (hv : ‖v‖ = 1) (i : Fin n) :
    MemLp (fun ω => a ω i) 2 (tiltedRow μ a β v) := by
  have hm := (hsg.memLp_apply i 2).aestronglyMeasurable.mono_ac
    (tilted_absolutelyContinuous μ (rowLambda a β v))
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (tilted_norm_integrable hsg hβ hv).mono' (hm.pow 2)
  filter_upwards [] with ω
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_toLp_sq_eq_sum_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (a ω j)) (Finset.mem_univ i)

end TiltedRow

section TiltTrace

open MeasureTheory ProbabilityTheory NLAlib Real Finset
open scoped Matrix

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {a : Ω → Fin n → ℝ} {β : ℝ} {v : E (Fin n)}

theorem tilted_quadForm (hsg : IsSubgaussianVector a 1 μ)
    (hβ : β ≤ 1/2) (hv : ‖v‖ = 1) (u : Fin n → ℝ) :
    quadForm (tiltedMoment μ a β v) u =
      ∫ ω, (u ⬝ᵥ a ω) ^ 2 ∂tiltedRow μ a β v := by
  have hi (i j : Fin n) : Integrable (fun ω => u i * u j * (a ω i * a ω j)) (tiltedRow μ a β v) :=
    ((tilted_memLp hsg hβ hv i).integrable_mul (tilted_memLp hsg hβ hv j)).const_mul _
  have he (ω : Ω) : (u ⬝ᵥ a ω) ^ 2 = ∑ i, ∑ j, u i * u j * (a ω i * a ω j) := by
    rw [sq, dotProduct, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [integral_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => hi i j))]
  simp only [quadForm, star_trivial, dotProduct, Matrix.mulVec, tiltedMoment, Matrix.of_apply,
    mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul]; ring

theorem tilted_trace (hsg : IsSubgaussianVector a 1 μ)
    (hβ : β ≤ 1/2) (hv : ‖v‖ = 1) :
    (tiltedMoment μ a β v).trace =
      ∫ ω, ‖WithLp.toLp 2 (a ω)‖ ^ 2 ∂tiltedRow μ a β v := by
  simp only [Matrix.trace, Matrix.diag_apply, tiltedMoment, Matrix.of_apply,
    EuclideanSpace.norm_toLp_sq_eq_sum_sq]
  rw [integral_finsetSum _ (fun i _ => (tilted_memLp hsg hβ hv i).integrable_sq)]
  simp only [sq]

variable [IsProbabilityMeasure μ]

/-- Trace change transverse to v, separated into the radial and directional terms. -/
theorem tilt_trace_identity (hsg : IsSubgaussianVector a 1 μ)
    (hβ : β ≤ 1/2) (hv : ‖v‖ = 1) (t : ℝ) :
    let R := tiltedMoment μ a β v
    let Q := 1 - Matrix.vecMulVec v.ofLp v.ofLp
    (Q * (R - 1)).trace = rowTraceShift μ a β v / rowFactor μ a β v - t +
      (1 + t - quadForm R v.ofLp) := by
  intro R Q
  have hb : β < 1 := by linarith
  have := tiltedRow_probability hsg hb hv
  have htr : R.trace - n = rowTraceShift μ a β v / rowFactor μ a β v := by
    rw [show R.trace = _ from tilted_trace hsg hβ hv]
    have he (c : ℝ) : (∫ _ : Ω, c ∂tiltedRow μ a β v) = c := by simp
    conv_lhs => rhs; rw [← he n]
    rw [← integral_sub (tilted_norm_integrable hsg hβ hv) (integrable_const _),
      integral_tiltedRow, rowTraceShift, rowFactor, mul_div_mul_left _ _
        (Real.sqrt_pos.mpr (sub_pos.mpr hb)).ne']
    rfl
  have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    simpa only [star_trivial, RCLike.re_to_real, WithLp.toLp_ofLp, hv, one_pow] using
      (EuclideanSpace.norm_toLp_sq_eq_re_star_dotProduct v.ofLp).symm
  unfold Q
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_one, Fintype.card_fin, htr,
    Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hvv, quadForm, star_trivial]
  ring

private lemma exp_cubic {x : ℝ} (hx : 0 ≤ x) : 1 + x + x^2/2 + x^3/6 ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

theorem row_factor_sharp (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hv : ‖v‖ = 1) : 0.907 ≤ rowFactor μ a β v := by
  have h₁ : (∫ ω, (v.ofLp ⬝ᵥ a ω)^2 ∂μ) = 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, WithLp.toLp_ofLp, hv, one_pow]
      using hiso.integral_norm_dotProduct_sq v.ofLp
  have hi : Integrable (rowLambda a β v) μ := by
    have h := (hsg.hasSubgaussianMGF v.ofLp).memLp 2
    simp only [RCLike.re_to_real, ENNReal.coe_ofNat] at h
    exact (h.integrable_sq.const_mul β).div_const 2
  have he := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hi (row_lambda_integrable hsg (by linarith : β < 1) hv)
  unfold rowLambda at he
  rw [integral_div, integral_const_mul, h₁, mul_one] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (1-β)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by linarith), sq (exp _), ← exp_add, add_halves]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_cubic hβ) (by linarith))
  linarith only [pow_le_pow_left₀ hβ hβ' 2, pow_le_pow_left₀ hβ hβ' 3,
    pow_le_pow_left₀ hβ hβ' 4]

theorem row_loss_bounds (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) (hv : ‖v‖ = 1) :
    0 ≤ rowLoss μ a β v ∧ rowLoss μ a β v ≤ 1.05 * (1 - rowFactor μ a β v) := by
  let c := rowFactor μ a β v
  have hc : 0.907 ≤ c := row_factor_sharp hiso hsg hβ hβ' hv
  have hc' : c ≤ 1 := (row_factor_bounds hiso hsg hβ hβ' hv).2
  have hp : 0 < c := by linarith
  refine ⟨neg_nonneg.mpr (log_nonpos hp.le hc'), ?_⟩
  change -log c ≤ 1.05 * (1 - c)
  rw [← log_inv, log_le_iff_le_exp (inv_pos.mpr hp), ← one_div, div_le_iff₀ hp]
  let d := 1 - c
  have hd : 0 ≤ d := sub_nonneg.mpr hc'
  have hd' : d ≤ 0.093 := by unfold d; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_cubic (show 0 ≤ 1.05 * d by positivity)) hp.le)
  rw [show c = 1 - d by unfold d; ring]
  linarith only [hd, mul_le_mul_of_nonneg_right hd' hd,
    mul_le_mul_of_nonneg_right hd' (sq_nonneg d), mul_le_mul_of_nonneg_right hd' (pow_nonneg hd 3)]

end TiltTrace

section TiltDeficit

open MeasureTheory ProbabilityTheory Real Set

/-- The second derivative of the Gaussian MGF, with variance b. -/
private lemma gaussian_second_mgf {b : NNReal} (hb : 0 < b) (x : ℝ) :
    (∫ z, gaussianPDFReal 0 b z * z ^ 2 * exp (z * x)) =
      (b + b ^ 2 * x ^ 2) * exp (b * x ^ 2 / 2) := by
  have h := iteratedDeriv_mgf (X := id) (μ := gaussianReal 0 b) (t := x) (by simp) 2
  rw [integral_gaussianReal_eq_integral_smul hb.ne', mgf_id_gaussianReal,
    iteratedDeriv_succ, iteratedDeriv_one] at h
  simp only [smul_eq_mul, id_eq, zero_mul, zero_add, ← mul_assoc, mul_comm x] at h
  have he : deriv (fun t : ℝ => exp ((b : ℝ) * t ^ 2 / 2)) =
      fun t => b * t * exp (b * t ^ 2 / 2) := by
    ext t
    rw [_root_.deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
      Nat.cast_ofNat, DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const',
      zero_mul, deriv_fun_pow, deriv_id'', mul_one, zero_add]
    ring
  rw [← h, he, deriv_fun_mul (by fun_prop) (by fun_prop), he, deriv_fun_mul
    (by fun_prop) (by fun_prop), deriv_const', deriv_id'']
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ}

private lemma linearisation_second (hx : HasSubgaussianMGF X 1 μ) {b : NNReal}
    (hb : 0 < b) (hb' : (b : ℝ) < 1) :
    let F := fun ω => exp (b * X ω ^ 2 / 2)
    Integrable (fun z => gaussianPDFReal 0 b z * z ^ 2 * mgf X μ z) ∧
    (∫ z, gaussianPDFReal 0 b z * z ^ 2 * mgf X μ z) =
      b * (∫ ω, F ω ∂μ) + (b : ℝ) ^ 2 * (∫ ω, X ω ^ 2 * F ω ∂μ) := by
  intro F
  have hmem : (b : ℝ) / 2 ∈ interior (integrableExpSet (fun ω => X ω ^ 2) μ) := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Iio_mem_nhds (show (b : ℝ)/2 < 1/2 by linarith)) ?_)
    intro y hy
    exact hx.integrable_exp_mul_sq (by rw [NNReal.coe_one]; linarith [mem_Iio.mp hy])
  have hF : Integrable F μ := by
    simpa only [F, div_mul_eq_mul_div, pow_zero, one_mul] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 0
  have hX : Integrable (fun ω => X ω ^ 2 * F ω) μ := by
    simpa only [F, div_mul_eq_mul_div, pow_one] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 1
  let f (ω : Ω) (z : ℝ) := gaussianPDFReal 0 b z * z ^ 2 * exp (z * X ω)
  have hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod volume) := by
    have hg : Measurable (fun p : Ω × ℝ => gaussianPDFReal 0 b p.2 * p.2 ^ 2) :=
      ((measurable_gaussianPDFReal 0 b).comp measurable_snd).mul (measurable_snd.pow_const _)
    exact (hg.aemeasurable.mul (Real.measurable_exp.comp_aemeasurable
      (measurable_snd.aemeasurable.mul hx.aemeasurable.comp_fst))).aestronglyMeasurable
  have hpos (ω : Ω) (z : ℝ) : 0 ≤ f ω z := mul_nonneg
    (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _)) (exp_pos _).le
  have he (ω : Ω) : (∫ z, f ω z) = b * F ω + (b : ℝ) ^ 2 * (X ω ^ 2 * F ω) := by
    unfold f F
    rw [gaussian_second_mgf hb]
    ring
  have hi : Integrable (Function.uncurry f) (μ.prod volume) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · refine ae_of_all _ fun ω => Integrable.of_integral_ne_zero ?_
      change (∫ z, f ω z) ≠ 0
      rw [he]
      unfold F
      positivity
    · simp only [Function.uncurry_apply_pair, norm_of_nonneg (hpos _ _), he]
      exact (hF.const_mul _).fun_add (hX.const_mul _)
  have hmgf (z : ℝ) : (∫ ω, f ω z ∂μ) = gaussianPDFReal 0 b z * z ^ 2 * mgf X μ z :=
    integral_const_mul _ _
  simp_rw [← hmgf]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  simp_rw [he]
  rw [integral_add (hF.const_mul _) (hX.const_mul _), integral_const_mul, integral_const_mul]

/-- Exact directional second moment in terms of the MGF deficit. -/
theorem weighted_deficit (hx : HasSubgaussianMGF X 1 μ)
    {t : NNReal} (ht : 0 < (t : ℝ)) :
    let b := (t : ℝ) / (1 + t)
    let D := fun z : ℝ => 1 - exp (-(z ^ 2) / 2) * mgf X μ z
    let F := fun ω => exp (b * X ω ^ 2 / 2)
    let c := √(1-b) * ∫ ω, F ω ∂μ
    let R := (∫ ω, X ω ^ 2 * F ω ∂μ) / (∫ ω, F ω ∂μ)
    Integrable (fun z => gaussianPDFReal 0 t z * z ^ 2 * D z) ∧
    (∫ z, gaussianPDFReal 0 t z * z ^ 2 * D z) =
      t * (1-c) + b ^ 2 * c * (1 + t - R) := by
  intro b D F c R
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := by unfold b; rw [div_lt_iff₀ (by positivity)]; linarith
  let B : NNReal := ⟨b, hb.le⟩
  obtain ⟨hi, he⟩ := linearisation_second hx (b := B) (NNReal.coe_pos.mp hb) hb'
  have hz : (∫ z, gaussianPDFReal 0 t z * z ^ 2) = (t : ℝ) := by
    simpa only [mul_zero, zero_div, exp_zero, mul_one, add_zero, zero_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, NNReal.coe_pow] using
      gaussian_second_mgf (NNReal.coe_pos.mp ht) 0
  have hi₀ := Integrable.of_integral_ne_zero (hz.trans_ne ht.ne')
  have hid (z : ℝ) : gaussianPDFReal 0 t z * z ^ 2 * D z =
      gaussianPDFReal 0 t z * z ^ 2 - √(1-b) * (gaussianPDFReal 0 B z * z ^ 2 * mgf X μ z) := by
    have hpdf : √(1 - b) * gaussianPDFReal 0 B z =
        gaussianPDFReal 0 t z * exp (-(z ^ 2) / 2) := pdf_identity (b := B) ht rfl z
    rw [← mul_assoc (√(1-b)), ← mul_assoc (√(1-b)), hpdf]
    unfold D
    ring
  simp_rw [hid]
  refine ⟨hi₀.sub (hi.const_mul _), ?_⟩
  rw [integral_sub hi₀ (hi.const_mul _), hz, integral_const_mul, he]
  have hF : 0 < ∫ ω, F ω ∂μ := by
    have hi' := hx.integrable_exp_mul_sq (θ := b/2) (by rw [NNReal.coe_one]; linarith)
    simpa only [F, div_mul_eq_mul_div] using integral_exp_pos hi'
  change (t : ℝ) - √(1-b) * (b * (∫ ω, F ω ∂μ) + b ^ 2 * (∫ ω, X ω ^ 2 * F ω ∂μ)) = _
  have hbt : b + b^2 * (1+(t:ℝ)) = t := by unfold b; field_simp
  unfold c R
  field_simp
  linear_combination -√(1-b) * (∫ ω, F ω ∂μ) * hbt

end TiltDeficit

section TiltParallel

open MeasureTheory ProbabilityTheory NLAlib Real

/-- Absorb a factor z² by increasing the variance of the Gaussian by half.
The elementary estimate used here is x exp(−x) ≤ 1/e. -/
private lemma pdf_widen {t T : NNReal} (ht : 0 < (t : ℝ))
    (hT : (T : ℝ) = 3/2 * t) (z : ℝ) :
    gaussianPDFReal 0 t z * z ^ 2 ≤ 3 * (t : ℝ) * gaussianPDFReal 0 T z := by
  have hT₀ : 0 < (T : ℝ) := hT.symm ▸ (by positivity)
  let a := z ^ 2 / (6 * (t : ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  have he : exp (-a) * a ≤ 2/5 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - 1)) (exp_pos (-a)).le
    rw [sub_add_cancel, ← exp_add, show -a + (a - 1) = -1 by ring,
      exp_neg 1, ← one_div] at h
    have hh : (1 : ℝ) / exp 1 ≤ 2/5 := by
      rw [div_le_iff₀ (exp_pos _)]
      linarith [exp_one_gt_d9]
    exact h.trans hh
  have hs : √(2 * π * T) ≤ 5/4 * √(2 * π * t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), hT]
    linarith only [show 0 ≤ π * (t : ℝ) by positivity]
  have h₁ : (√(2 * π * t))⁻¹ ≤ 5/4 * (√(2 * π * T))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
      div_le_iff₀ (by positivity)]
    exact hs
  have hx : -z ^ 2 / (2 * (t : ℝ)) = -z ^ 2 / (2 * (T : ℝ)) + -a := by
    unfold a
    rw [hT]
    field_simp
    ring
  simp only [gaussianPDFReal, sub_zero, hx, exp_add]
  nth_rw 2 [show z^2 = 6 * (t : ℝ) * a by unfold a; field_simp]
  have h₂ := mul_le_mul h₁ he (mul_nonneg (exp_pos _).le ha) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ 6 * (t : ℝ) * exp (-z ^ 2 / (2 * T)) by positivity)]

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → ℝ} {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}

private lemma directional_gap {X : Ω → ℝ} (hx : HasSubgaussianMGF X 1 μ) (ht : 0 < t) :
    let b := t / (1+t)
    let b' := 3/2*t / (1+3/2*t)
    let c (y : ℝ) := √(1-y) * ∫ ω, exp (y * X ω ^ 2 / 2) ∂μ
    let R := (∫ ω, X ω ^ 2 * exp (b * X ω ^ 2 / 2) ∂μ) / (∫ ω, exp (b * X ω ^ 2 / 2) ∂μ)
    let I := t * (1-c b) + b^2 * c b * (1+t-R)
    0 ≤ I ∧ I ≤ 3*t * (1-c b') := by
  intro b b' c R I
  let u : NNReal := ⟨t, ht.le⟩
  let U : NNReal := ⟨3/2*t, by positivity⟩
  let D := fun z : ℝ => 1 - exp (-(z ^ 2) / 2) * mgf X μ z
  have hD (z) : 0 ≤ D z := by
    have h := hx.mgf_le z
    rw [NNReal.coe_one, one_mul] at h
    refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_)
    rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
  have hU : 0 < (U : ℝ) := show 0 < 3/2*t by positivity
  obtain ⟨hi, he⟩ := weighted_deficit hx (t := u) ht
  obtain ⟨hi', he'⟩ := deficit_integral hx (t := U) hU
  change (∫ z, gaussianPDFReal 0 u z * z ^ 2 * D z) = I at he
  change (∫ z, gaussianPDFReal 0 U z * D z) = 1 - c b' at he'
  rw [← he, ← he', ← integral_const_mul]
  refine ⟨integral_nonneg fun z => mul_nonneg
    (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _)) (hD z), ?_⟩
  refine integral_mono hi (hi'.const_mul _) fun z => ?_
  exact (mul_le_mul_of_nonneg_right (pdf_widen (t := u) (T := U) ht rfl z) (hD z)).trans_eq
    (mul_assoc _ _ _)

/-- Pointwise bounds in both directions for the tilted second moment along v.
The lower estimate uses the normalisation at a larger variance. -/
theorem tilted_parallel_bounds (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (ht : 0 < t) (ht' : t ≤ 1) (hv : ‖v‖ = 1) :
    let β := t / (1+t)
    let β' := 3/2*t / (1+3/2*t)
    let R := tiltedMoment μ a β v
    max (quadForm R v.ofLp - 1 - t) 0 ≤ (1+t)^2 * rowLoss μ a β v / (t * 0.907) ∧
    max (1 + t - quadForm R v.ofLp) 0 ≤ 14/t * (1 - rowFactor μ a β' v) := by
  intro β β' R
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1/2 := by
    unfold β; rw [div_le_iff₀ (by positivity)]; linarith
  have hx : HasSubgaussianMGF (fun ω => v.ofLp ⬝ᵥ a ω) 1 μ := by
    have hnorm : ‖WithLp.toLp 2 v.ofLp‖₊ = 1 := by
      rw [← NNReal.coe_eq_one, coe_nnnorm, WithLp.toLp_ofLp, hv]
    simpa only [RCLike.re_to_real, hnorm, one_pow, mul_one] using hsg.hasSubgaussianMGF v.ofLp
  let c := rowFactor μ a β v
  let d := 1 - rowFactor μ a β' v
  have hc : 0.907 ≤ c := row_factor_sharp hiso hsg hb.le hb' hv
  have hc' : c ≤ 1 := (row_factor_bounds hiso hsg hb.le hb' hv).2
  have hp : 0 < c := by linarith only [hc]
  have hl : 1-c ≤ rowLoss μ a β v := neg_le_neg (log_le_sub_one_of_pos hp) |>.trans_eq'
    (by ring)
  have h₀ : 0 ≤ rowLoss μ a β v := (sub_nonneg.mpr hc').trans hl
  let z := quadForm R v.ofLp
  have h : 0 ≤ t * (1-c) + β^2 * c * (1+t-z) ∧
      t * (1-c) + β^2 * c * (1+t-z) ≤ 3*t*d := by
    unfold z R
    rw [tilted_quadForm hsg hb' hv, integral_tiltedRow]
    exact directional_gap hx ht
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_right (h.1.trans h.2) (by positivity)
  have he : β^2 * (1+t)^2 = t^2 := by unfold β; field_simp
  constructor
  · apply max_le _ (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < β^2 * c by positivity)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h₁ : β^2*c*(z-1-t) ≤ t * rowLoss μ a β v := by
      linarith only [h.1, mul_le_mul_of_nonneg_left hl ht.le]
    change β^2*c*(z-1-t)*(t*0.907) ≤ β^2*c*((1+t)^2 * rowLoss μ a β v)
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ t*0.907 by positivity),
      mul_le_mul_of_nonneg_right hc (show 0 ≤ t^2 * rowLoss μ a β v by positivity),
      congrArg (fun y => y * c * rowLoss μ a β v) he]
  · refine max_le ?_ (mul_nonneg (by positivity) hd)
    have hh : t^2 * (1+t-z) * c ≤ 3*t*d*(1+t)^2 := by
      rw [← he]
      linarith only [mul_le_mul_of_nonneg_right h.2 (sq_nonneg (1+t)),
        mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hc')) (sq_nonneg (1+t))]
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    apply le_of_mul_le_mul_left _ (show 0 < t*c by positivity)
    change t*c*((1+t-z)*t) ≤ t*c*(14*d)
    have h4 : (1+t)^2 ≤ 4 := by nlinarith
    linarith only [hh, mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3*t*d by positivity),
      mul_le_mul_of_nonneg_left hc (mul_nonneg ht.le hd), mul_nonneg ht.le hd]

end TiltParallel

section CrossScalar

open Real

variable {t β c X : ℝ}

private lemma gaussian_remainder {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    1 / √(1-x) ≤ 1 + x/2 + 2/3*x^2 := by
  have hp : 0 < 1-x := by linarith
  rw [div_le_iff₀ (sqrt_pos.mpr hp)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt hp.le]
  have h : 0 ≤ 7/12 - 11/12*x - 2/9*x^2 - 4/9*x^3 := by
    linarith only [hx', pow_le_pow_left₀ hx hx' 2, pow_le_pow_left₀ hx hx' 3]
  linarith only [mul_nonneg (sq_nonneg x) h]

private lemma deficit_small (ht : 0 < t) (he : β = t/(1+t))
    (hc : √(1-β)*exp (β/2) ≤ c) (hc₀ : 0.9 ≤ c) (hc₁ : c ≤ 1) :
    1 - c ≤ t^2 / 3 := by
  have hb : 0 ≤ β := by rw [he]; positivity
  have hb' : 0 ≤ 1-β := by
    rw [he, sub_nonneg, div_le_one (by positivity)]
    linarith
  have hs := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow, sq_sqrt hb', sq (exp _), ← exp_add, add_halves] at hs
  have hβt : β^2 * (1+β) ≤ t^2 := by
    rw [he]
    field_simp
    nlinarith [sq_nonneg t, pow_nonneg ht.le 3]
  linarith only [hs, hβt, mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hb) hb',
    mul_nonneg (sub_nonneg.mpr hc₁) (show 0 ≤ c-1/2 by linarith)]

private lemma curvature_lower (ht : 0 < t) (ht' : t ≤ 1) (he : β = t/(1+t)) :
    t - 3/2*t^2 ≤ √(1-β)*β := by
  have hs : 1-t/2 ≤ √(1-β) := by
    apply Real.le_sqrt_of_sq_le
    rw [he]
    field_simp
    nlinarith only [mul_le_of_le_one_right (sq_nonneg t) ht', sq_nonneg t]
  have hb : t - t^2 ≤ β := by
    rw [he, le_div_iff₀ (by positivity)]
    linarith only [pow_nonneg ht.le 3]
  refine le_trans ?_ (mul_le_mul hs hb (by nlinarith) (sqrt_nonneg _))
  linarith only [pow_nonneg ht.le 3]

/-- Optimise the directional perturbation. The centered exponential
contributes its isotropic quadratic term even when the deficit vanishes. -/
theorem cross_scalar (ht : 0 < t) (ht' : t ≤ 1) (he : β = t/(1+t))
    (hc : √(1-β)*exp (β/2) ≤ c) (hc₀ : 0.9 ≤ c) (hc₁ : c ≤ 1) (hX : 0 ≤ X)
    (h : ∀ s : ℝ, 0 < s → s^2 ≤ 1/3 →
      c + s * β*c*X + √(1-β)*β*s^2/2 ≤ 1 / √(1-t*s^2)) :
    X^2 ≤ 3*1.33*(1+t)^2*(1-c)/c^2 := by
  have hδ := deficit_small ht he hc hc₀ hc₁
  have hδ₀ := sub_nonneg.mpr hc₁
  have hcurv := curvature_lower ht ht' he
  let p := β*c*X
  have hb : 0 < β := by rw [he]; positivity
  have hc' : 0 < c := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hbound (s : ℝ) (hs : 0 < s) (hs' : s^2 ≤ 1/3) :
      s * p ≤ 1-c + 35/36 * t^2 * s^2 := by
    have h₁ := (h s hs hs').trans (gaussian_remainder (by positivity)
      ((mul_le_of_le_one_left (sq_nonneg s) ht').trans hs'))
    unfold p
    linarith only [h₁, mul_le_mul_of_nonneg_right hcurv (sq_nonneg s),
      mul_le_mul_of_nonneg_left hs' (show 0 ≤ t^2*s^2 by positivity)]
  have hopt : p ≤ 71/36 * t * √(1-c) := by
    rcases hδ₀.eq_or_lt with hzero | hpos
    · rw [← hzero, sqrt_zero, mul_zero]
      apply le_of_forall_pos_le_add
      intro ε hε
      let s := min ε (1/2 : ℝ)
      have hs : 0 < s := lt_min hε (by norm_num)
      have hs' : s^2 ≤ 1/3 := (pow_le_pow_left₀ hs.le (min_le_right _ (1/2 : ℝ)) 2).trans
        (by norm_num)
      have h₁ := hbound s hs hs'
      rw [← hzero] at h₁
      apply le_of_mul_le_mul_left _ hs
      linarith only [h₁, mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht' (n := 2)) (sq_nonneg s),
        sq_nonneg s, mul_le_mul_of_nonneg_left (show s ≤ ε from min_le_left _ _) hs.le]
    · let s := √(1-c)/t
      have hs : 0 < s := by unfold s; positivity
      have heq : s^2 = (1-c)/t^2 := by unfold s; rw [div_pow, sq_sqrt hpos.le]
      have hs' : s^2 ≤ 1/3 := by rw [heq, div_le_iff₀ (by positivity)]; linarith
      have h₁ := hbound s hs hs'
      rw [heq, mul_assoc (35/36:ℝ), mul_div_cancel₀ _ (by positivity : t^2 ≠ 0)] at h₁
      apply le_of_mul_le_mul_left _ hs
      rw [show s * (71/36 * t * √(1-c)) = 71/36 * (1-c) by
        unfold s; field_simp; rw [sq_sqrt hpos.le]]
      linarith only [h₁]
  have hsq := pow_le_pow_left₀ hp hopt 2
  rw [mul_pow _ (√(1-c)), sq_sqrt hδ₀] at hsq
  unfold p at hsq
  rw [he] at hsq
  field_simp at hsq ⊢
  linarith only [hsq, mul_nonneg (sq_nonneg (1+t)) hδ₀]

end CrossScalar

section TiltCross

open MeasureTheory ProbabilityTheory NLAlib Real Finset
open scoped Matrix RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {a : Ω → Fin n → ℝ} {β t : ℝ} {v u : E (Fin n)}

theorem tilted_mixed (hsg : IsSubgaussianVector a 1 μ)
    (hβ : β ≤ 1/2) (hv : ‖v‖ = 1) (z y : Fin n → ℝ) :
    z ⬝ᵥ (tiltedMoment μ a β v *ᵥ y) =
      ∫ ω, (z ⬝ᵥ a ω) * (y ⬝ᵥ a ω) ∂tiltedRow μ a β v := by
  have hi (i j : Fin n) : Integrable (fun ω => z i * y j * (a ω i * a ω j)) (tiltedRow μ a β v) :=
    ((tilted_memLp hsg hβ hv i).integrable_mul (tilted_memLp hsg hβ hv j)).const_mul _
  have he (ω : Ω) : (z ⬝ᵥ a ω) * (y ⬝ᵥ a ω) = ∑ i, ∑ j, z i * y j * (a ω i * a ω j) := by
    rw [dotProduct, dotProduct, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [integral_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => hi i j))]
  simp only [dotProduct, Matrix.mulVec, tiltedMoment, Matrix.of_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul]; ring

theorem tilted_dot_memLp (hsg : IsSubgaussianVector a 1 μ)
    (hβ : β ≤ 1/2) (hv : ‖v‖ = 1) (z : Fin n → ℝ) :
    MemLp (fun ω => z ⬝ᵥ a ω) 2 (tiltedRow μ a β v) :=
  memLp_finsetSum _ fun i _ => (tilted_memLp hsg hβ hv i).const_mul (z i)

private lemma exp_perturb {β : ℝ} (hβ : 0 ≤ β) (x y s : ℝ) :
    exp (β*x^2/2) + s*β*(y*x*exp (β*x^2/2)) + β*s^2/2*y^2 ≤ exp (β*(x+s*y)^2/2) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (β*(x+s*y)^2/2 - β*x^2/2))
    (exp_pos (β*x^2/2)).le
  rw [← exp_add, sub_add_cancel] at h
  linarith only [h, le_mul_of_one_le_right (show 0 ≤ β*s^2/2*y^2 by positivity)
    (one_le_exp (show 0 ≤ β*x^2/2 by positivity))]

variable [IsProbabilityMeasure μ]

lemma row_jensen (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hβ : β < 1) (hv : ‖v‖ = 1) :
    √(1-β)*exp (β/2) ≤ rowFactor μ a β v := by
  have hs : (∫ ω, (v.ofLp ⬝ᵥ a ω)^2 ∂μ) = 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, WithLp.toLp_ofLp, hv, one_pow]
      using hiso.integral_norm_dotProduct_sq v.ofLp
  have hi : Integrable (rowLambda a β v) μ := by
    have h := Integrable.of_integral_ne_zero (hs.trans_ne one_ne_zero)
    exact (h.const_mul β).div_const 2
  have he := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hi (row_lambda_integrable hsg hβ hv)
  unfold rowLambda at he
  rw [integral_div, integral_const_mul, hs, mul_one] at he
  exact mul_le_mul_of_nonneg_left he (sqrt_nonneg _)

private lemma row_perturb (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hβ : 0 < β) (hβ' : β ≤ 1/2) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (ho : ⟪v,u⟫ = 0)
    (s : ℝ) (hlt : β * (1 + s^2) < 1) :
    let c := rowFactor μ a β v
    let R := tiltedMoment μ a β v
    c + s*β*c*(u.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) + √(1-β)*β*s^2/2 ≤
      √(1-β) / √(1-β*(1+s^2)) := by
  let z := v + s • u
  have hzn : ‖z‖ ^ 2 = 1 + s^2 := by
    unfold z
    rw [norm_add_sq_real, real_inner_smul_right, ho, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hv, hu]
    ring
  have hX := hsg.hasSubgaussianMGF z.ofLp
  simp only [one_mul, WithLp.toLp_ofLp, RCLike.re_to_real] at hX
  have ht : 2 * (β/2) * ((‖z‖₊ ^ 2 : NNReal) : ℝ) = β * (1+s^2) := by
    rw [NNReal.coe_pow, coe_nnnorm, hzn]; ring
  have htop := hX.integral_exp_mul_sq_le (by positivity) (ht.trans_lt hlt)
  have hti := hX.integrable_exp_mul_sq (ht.trans_lt hlt)
  rw [ht] at htop
  let X (ω) := v.ofLp ⬝ᵥ a ω
  let Y (ω) := u.ofLp ⬝ᵥ a ω
  let F (ω) := exp (rowLambda a β v ω)
  have hY : (∫ ω, Y ω ^ 2 ∂μ) = 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, WithLp.toLp_ofLp, hu, one_pow]
      using hiso.integral_norm_dotProduct_sq u.ofLp
  have hiY := Integrable.of_integral_ne_zero (hY.trans_ne one_ne_zero)
  have hF := row_lambda_integrable hsg (by linarith : β < 1) hv
  have hp : 0 < ∫ ω, F ω ∂μ := integral_exp_pos hF
  have hi : Integrable (fun ω => Y ω * X ω * F ω) μ := by
    have h := (tilted_dot_memLp hsg hβ' hv u.ofLp).integrable_mul
      (tilted_dot_memLp hsg hβ' hv v.ofLp)
    rw [tiltedRow, integrable_tilted_iff hF] at h
    exact h.congr (ae_of_all _ fun _ => mul_comm _ _)
  have h := integral_mono ((hF.fun_add (hi.const_mul (s*β))).fun_add
    (hiY.const_mul (β*s^2/2))) hti (fun ω => by
      dsimp only [z]
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
        div_mul_eq_mul_div β 2]
      exact exp_perturb hβ.le (X ω) (Y ω) s)
  rw [integral_add (hF.fun_add (hi.const_mul _)) (hiY.const_mul _),
    integral_add hF (hi.const_mul _), integral_const_mul, integral_const_mul, hY] at h
  have hfinal := mul_le_mul_of_nonneg_left (h.trans htop) (sqrt_nonneg (1-β))
  dsimp only
  rw [tilted_mixed hsg hβ' hv, integral_tiltedRow]
  change √(1-β) * (∫ ω, F ω ∂μ) + s * β * (√(1-β) * (∫ ω, F ω ∂μ)) *
    ((∫ ω, Y ω * X ω * F ω ∂μ) / (∫ ω, F ω ∂μ)) + _ ≤ _
  rw [show s * β * (√(1-β) * (∫ ω, F ω ∂μ)) *
    ((∫ ω, Y ω * X ω * F ω ∂μ) / (∫ ω, F ω ∂μ)) =
      s * β * √(1-β) * (∫ ω, Y ω * X ω * F ω ∂μ) by field_simp]
  rw [mul_one_div] at hfinal
  exact le_trans (le_of_eq (by unfold F; ring)) hfinal

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private lemma projection_direction (hv : ‖v‖ = 1) (z : Fin n → ℝ) :
    let Q := 1 - Matrix.vecMulVec v.ofLp v.ofLp
    let y := WithLp.toLp 2 (Q *ᵥ z)
    y ≠ 0 → ∃ u : E (Fin n), ‖u‖ = 1 ∧ ⟪v,u⟫ = 0 ∧ u.ofLp ⬝ᵥ z = ‖y‖ := by
  intro Q y hy
  let u := NormedSpace.normalize y
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hy
  have he : y = WithLp.toLp 2 z - (v.ofLp ⬝ᵥ z) • v := by
    unfold y Q
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp]
  have ho : ⟪v,u⟫ = 0 := by
    unfold u NormedSpace.normalize
    rw [real_inner_smul_right, he, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, WithLp.ofLp_toLp, dotProduct_comm, sub_self, mul_zero]
  refine ⟨u, hu, ho, ?_⟩
  have hh : ⟪y,u⟫ = ‖y‖ := by
    calc
      _ = ⟪‖y‖ • u,u⟫ := by rw [show ‖y‖ • u = y from NormedSpace.norm_smul_normalize y]
      _ = _ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  conv_lhs at hh => lhs; rw [he]
  rw [inner_sub_left, real_inner_smul_left, ho, mul_zero, sub_zero,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp] at hh
  exact hh

/-- The cross term of the tilted second moment. Perturbing v directly
in the quadratic exponential retains the isotropic curvature term. -/
theorem tilted_cross (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (ht : 0 < t) (ht' : t ≤ 1) (hv : ‖v‖ = 1) :
    let β := t/(1+t)
    let c := rowFactor μ a β v
    let R := tiltedMoment μ a β v
    let Q := 1 - Matrix.vecMulVec v.ofLp v.ofLp
    ‖WithLp.toLp 2 (Q *ᵥ (R *ᵥ v.ofLp))‖ ^ 2 ≤
      3*1.33*(1+t)^2*(1-c)/c^2 := by
  intro β c R Q
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1/2 := by unfold β; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hc, hc'⟩ := row_factor_bounds hiso hsg hb.le hb' hv
  let y := WithLp.toLp 2 (Q *ᵥ (R *ᵥ v.ofLp))
  by_cases hy : y = 0
  · change ‖y‖^2 ≤ _
    rw [hy, norm_zero, zero_pow (by decide)]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hc')) (sq_nonneg _)
  obtain ⟨u, hu, ho, he⟩ := projection_direction hv (R *ᵥ v.ofLp) hy
  refine cross_scalar ht ht' rfl (row_jensen hiso hsg (by linarith : β < 1) hv)
    hc hc' (norm_nonneg _) ?_
  intro s hs hs'
  have hp : 0 < 1 - t*s^2 :=
    sub_pos.mpr ((mul_le_of_le_one_left (sq_nonneg s) ht').trans_lt (by linarith))
  have hβ : 0 < 1 - β := by linarith
  have hfactor : 1 - β * (1+s^2) = (1-β)*(1-t*s^2) := by
    unfold β
    field_simp
    ring
  have hlt := sub_pos.mp (hfactor.symm ▸ mul_pos hβ hp : 0 < 1 - β*(1+s^2))
  have h := row_perturb hiso hsg hb hb' hv hu ho s hlt
  rw [hfactor, Real.sqrt_mul hβ.le, ← div_div, div_self (sqrt_pos.mpr hβ).ne'] at h
  rw [← he]
  exact h

end TiltCross

section JointTilt

open MeasureTheory ProbabilityTheory NLAlib Real
open scoped Matrix

local notation "E" => EuclideanSpace ℝ
variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {v : E (Fin n)} {y : ℝ}

noncomputable def jointLambda (A : Ω → Matrix (Fin m) (Fin n) ℝ) (y : ℝ) (v : E (Fin n))
    (ω : Ω) : ℝ := ∑ i, rowLambda (fun ω => A ω i) y v ω

noncomputable def jointTilt (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (y : ℝ) (v : E (Fin n)) : Measure Ω :=
  μ.tilted (jointLambda A y v)

omit [MeasurableSpace Ω] in
lemma joint_weight (A : Ω → Matrix (Fin m) (Fin n) ℝ) (y : ℝ) (v : E (Fin n)) (ω : Ω) :
    exp (jointLambda A y v ω) = sphericalWeight y (A ω) v := by
  simp only [jointLambda, rowLambda, ← Finset.sum_div, ← Finset.mul_sum, sphericalWeight,
    EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec, dotProduct_comm v.ofLp]

variable (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hy : y < 1) (hv : ‖v‖ = 1)

include hi hsg

omit [IsProbabilityMeasure μ] in
lemma joint_normalizer (y : ℝ) (v : E (Fin n)) :
    (∫ ω, exp (jointLambda A y v ω) ∂μ) =
      ∏ i, ∫ ω, exp (rowLambda (fun ω => A ω i) y v ω) ∂μ := by
  let f (_ : Fin m) (a : Fin n → ℝ) := exp (y * (v.ofLp ⬝ᵥ a) ^ 2 / 2)
  have hf (i : Fin m) : Measurable (f i) := by unfold f dotProduct; fun_prop
  simp_rw [jointLambda, exp_sum]
  exact hi.integral_fun_prod_comp (f := f) (fun i => (hsg i).aemeasurable)
    (fun i => (hf i).aestronglyMeasurable)

include hy hv

theorem joint_weight_integrable :
    Integrable (fun ω => exp (jointLambda A y v ω)) μ := by
  apply Integrable.of_integral_ne_zero
  rw [joint_normalizer hi hsg]
  exact (Finset.prod_pos fun i _ => integral_exp_pos (row_lambda_integrable (hsg i) hy hv)).ne'

theorem jointTilt_probability : IsProbabilityMeasure (jointTilt μ A y v) :=
  isProbabilityMeasure_tilted (joint_weight_integrable hi hsg hy hv)

/-- Under the joint tilt the rows have the product of their separately
tilted laws. This follows by testing on measurable rectangles. -/
theorem jointTilt_law :
    HasLaw (fun ω i => A ω i)
      (Measure.pi fun i => (tiltedRow μ (fun ω => A ω i) y v).map (fun ω => A ω i))
      (jointTilt μ A y v) := by
  let X := fun i (ω : Ω) => A ω i
  let ν := fun i => tiltedRow μ (X i) y v
  have hX : ∀ i, AEMeasurable (X i) μ := fun i => (hsg i).aemeasurable
  have hX' (i) : AEMeasurable (X i) (ν i) := (hX i).mono_ac (tilted_absolutelyContinuous _ _)
  have hν (i) : IsProbabilityMeasure (ν i) := tiltedRow_probability (hsg i) hy hv
  have hm (i) : IsProbabilityMeasure ((ν i).map (X i)) := Measure.isProbabilityMeasure_map (hX' i)
  have hA : AEMeasurable (fun ω i => A ω i) μ := aemeasurable_pi_lambda _ hX
  have ht : AEMeasurable (fun ω i => A ω i) (jointTilt μ A y v) :=
    hA.mono_ac (tilted_absolutelyContinuous _ _)
  refine ⟨ht, (Measure.pi_eq (μ := fun i => (ν i).map (X i)) ?_).symm⟩
  intro s hs
  let Y (ω) := fun i => A ω i
  let S := Y ⁻¹' (Set.univ.pi s)
  have hS : NullMeasurableSet S μ := hA.nullMeasurableSet_preimage (.univ_pi hs)
  let f (i : Fin m) : (Fin n → ℝ) → ℝ := (s i).indicator
    (fun a => exp (y * (v.ofLp ⬝ᵥ a)^2 / 2))
  have hf (i : Fin m) : Measurable (f i) := by
    apply Measurable.indicator _ (hs i)
    unfold dotProduct
    fun_prop
  have he (ω) : S.indicator (fun ω => exp (jointLambda A y v ω)) ω =
      ∏ i, f i (X i ω) := by
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h, jointLambda, exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold f
      rw [Set.indicator_of_mem (show X i ω ∈ s i from h i (Set.mem_univ i))]
      rfl
    · rw [Set.indicator_of_notMem h]
      simp only [S, Y, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hn (i) : (∫ ω, f i (X i ω) ∂μ) =
      ∫ ω in (X i) ⁻¹' s i, exp (rowLambda (X i) y v ω) ∂μ := by
    rw [← integral_indicator₀ ((hX i).nullMeasurableSet_preimage (hs i))]
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases h : X i ω ∈ s i
    · unfold f
      rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]
      rfl
    · exact (Set.indicator_of_notMem h _).trans
        (Set.indicator_of_notMem (mt Set.mem_preimage.mp h) _).symm
  rw [Measure.map_apply_of_aemeasurable ht (.univ_pi hs), jointTilt,
    tilted_apply_eq_ofReal_integral, integral_div, joint_normalizer hi hsg, ← integral_indicator₀ hS]
  simp_rw [he]
  rw [hi.integral_fun_prod_comp (f := f) hX (fun i => (hf i).aestronglyMeasurable),
    ← Finset.prod_div_distrib]
  change ENNReal.ofReal (∏ i, (∫ ω, f i (X i ω) ∂μ) /
    (∫ ω, exp (rowLambda (X i) y v ω) ∂μ)) = _
  simp_rw [hn]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    div_nonneg (integral_nonneg fun _ => (exp_pos _).le) (integral_nonneg fun _ => (exp_pos _).le))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.map_apply_of_aemeasurable (hX' i) (hs i)]
  unfold ν tiltedRow
  rw [tilted_apply_eq_ofReal_integral, integral_div]

/-- The normalising factors of the individual rows cancel the joint
change of measure up to the prescribed factor (1−y)^(m/2). -/
theorem joint_change_of_measure (S : Set Ω) (P : Ω → ℝ) :
    exp (-(∑ i, rowLoss μ (fun ω => A ω i) y v)) *
      (∫ ω in S, P ω ∂jointTilt μ A y v) =
    (1-y)^((m:ℝ)/2) * ∫ ω in S, sphericalWeight y (A ω) v * P ω ∂μ := by
  have hp := sub_pos.mpr hy
  have he : exp (-(∑ i, rowLoss μ (fun ω => A ω i) y v)) =
      (1-y)^((m:ℝ)/2) * ∫ ω, exp (jointLambda A y v ω) ∂μ := by
    have hc (i) : 0 < rowFactor μ (fun ω => A ω i) y v :=
      mul_pos (sqrt_pos.mpr hp) (integral_exp_pos (row_lambda_integrable (hsg i) hy hv))
    simp only [rowLoss, Finset.sum_neg_distrib, neg_neg, exp_sum, exp_log (hc _)]
    unfold rowFactor
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      sqrt_eq_rpow, ← rpow_mul_natCast hp.le, show 1/2 * (m:ℝ) = m/2 by ring,
      joint_normalizer hi hsg]
    rfl
  rw [he, jointTilt, setIntegral_tilted, mul_assoc, ← integral_const_mul]
  apply congrArg
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _
    (integral_exp_pos (joint_weight_integrable hi hsg hy hv)).ne', joint_weight]

omit hy in
theorem jointTilt_rows (hy' : y ≤ 1/2) :
    let ν := jointTilt μ A y v
    iIndepFun (fun i ω => A ω i) ν ∧
    (∀ i j, MemLp (fun ω => A ω i j) 2 ν) ∧
    (∀ i, (Matrix.of fun j k => ∫ ω, A ω i j * A ω i k ∂ν) =
      tiltedMoment μ (fun ω => A ω i) y v) := by
  intro ν
  have hb : y < 1 := by linarith
  let R (i : Fin m) := tiltedRow μ (fun ω => A ω i) y v
  let p (i : Fin m) := (R i).map (fun ω => A ω i)
  have hR (i) : IsProbabilityMeasure (R i) := tiltedRow_probability (hsg i) hb hv
  have hrow (i) : HasLaw (fun ω => A ω i) (p i) (R i) :=
    ⟨(hsg i).aemeasurable.mono_ac (tilted_absolutelyContinuous _ _), rfl⟩
  have hp (i) : IsProbabilityMeasure (p i) := Measure.isProbabilityMeasure_map (hrow i).aemeasurable
  have hlaw : HasLaw (fun ω i => A ω i) (Measure.pi p) ν := jointTilt_law hi hsg hb hv
  refine ⟨hlaw.iIndepFun_eval, ?_, ?_⟩
  · intro i j
    have h := (measurable_pi_apply (X := fun _ : Fin n => ℝ) j).aestronglyMeasurable (μ := p i)
    exact ((hlaw.eval i).memLp_comp_iff h).mpr
      (((hrow i).memLp_comp_iff h).mp (tilted_memLp (hsg i) hy' hv j))
  · intro i
    ext j k
    have h : AEStronglyMeasurable (fun a : Fin n → ℝ => a j * a k) (p i) := by fun_prop
    exact ((hlaw.eval i).integral_comp h).trans ((hrow i).integral_comp h).symm

end JointTilt

end SubGaussian.UpperTails
