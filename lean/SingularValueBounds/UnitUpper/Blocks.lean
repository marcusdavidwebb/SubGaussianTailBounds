import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import NLAlib.Matrix.Functions.LogDet
import SingularValueBounds.UnitUpper.Radial
import SingularValueBounds.UnitUpper.Stopping
import SingularValueBounds.UnitUpper.TiltedRows
import SingularValueBounds.UnitUpper.Trace
import SingularValueBounds.UnitUpper.Variance
import SingularValueBounds.UnitUpper.Volumes
import SingularValueBounds.KL.Weighted.Gaussian

/-! # Block bounds and the common reference matrix -/

namespace SubGaussian.UpperTails

section TiltEntropy

open MeasureTheory ProbabilityTheory NLAlib Real Finset SingularValueBounds
open scoped Matrix MatrixOrder

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a : Ω → Fin n → ℝ} {β : ℝ} {v : E (Fin n)}

noncomputable def perpMatrix (v : E (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.vecMulVec v.ofLp v.ofLp

noncomputable def tiltBlock (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β k : ℝ)
    (v : E (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  k⁻¹ • (perpMatrix v * (tiltedMoment μ a β v - 1) * perpMatrix v)

lemma unit_dot (hv : ‖v‖ = 1) : v.ofLp ⬝ᵥ v.ofLp = 1 := by
  simpa only [star_trivial, RCLike.re_to_real, WithLp.toLp_ofLp, hv, one_pow] using
    (EuclideanSpace.norm_toLp_sq_eq_re_star_dotProduct v.ofLp).symm

lemma perp_projection (hv : ‖v‖ = 1) : IsStarProjection (perpMatrix v) := by
  apply IsStarProjection.one_sub
  constructor
  · rw [IsIdempotentElem, Matrix.mul_vecMulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, unit_dot hv, one_smul]
  · simp [IsSelfAdjoint, Matrix.star_eq_conjTranspose]

lemma perp_mulVec (hv : ‖v‖ = 1) : perpMatrix v *ᵥ v.ofLp = 0 := by
  rw [perpMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    unit_dot hv, one_smul, sub_self]

lemma tilted_hermitian (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β : ℝ) (v : E (Fin n)) :
    (tiltedMoment μ a β v).IsHermitian := by
  ext i j
  simp only [tiltedMoment, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
    mul_comm (a _ i)]

lemma tilted_quadratic (hsg : IsSubgaussianVector a 1 μ) (hb : β ≤ 1/2)
    (hv : ‖v‖ = 1) (M : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (quadraticForm M a) (tiltedRow μ a β v) ∧
      (∫ ω, quadraticForm M a ω ∂tiltedRow μ a β v) = (M * tiltedMoment μ a β v).trace := by
  have hi (i j : Fin n) : Integrable (fun ω => M i j * (a ω i * a ω j)) (tiltedRow μ a β v) :=
    ((tilted_memLp hsg hb hv i).integrable_mul (tilted_memLp hsg hb hv j)).const_mul _
  rw [show quadraticForm M a = _ from funext (quadraticForm_eq_sum M a)]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tiltedMoment, Matrix.of_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul]; simp_rw [mul_comm (a _ i) (a _ j)]

private lemma gap_factor {M : Matrix (Fin n) (Fin n) ℝ} (hM : (1-M).PosDef)
    (ho : M *ᵥ v.ofLp = 0) (hv : ‖v‖ = 1) (hb : 0 ≤ β) (hb' : β < 1) :
    let P := Matrix.vecMulVec v.ofLp v.ofLp
    (1 - (M + β • P)).PosDef ∧ (1 - (M + β • P)).det = (1-M).det * (1-β) := by
  intro P
  have hdet : (1 - (M + β • P)).det = (1-M).det * (1-β) := by
    have h : (1-M) * (1 - β • P) = 1 - (M + β • P) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
        show M * P = 0 by rw [show P = _ from rfl, Matrix.mul_vecMulVec, ho, Matrix.zero_vecMulVec]]
      simp [sub_add_eq_sub_sub]
    rw [← h, Matrix.det_mul]
    congr 1
    unfold P
    rw [sub_eq_add_neg, ← Matrix.smul_vecMulVec, ← Matrix.neg_vecMulVec,
      Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_neg,
      dotProduct_smul, unit_dot hv, smul_eq_mul, mul_one, sub_eq_add_neg]
  have hP : β • P = Matrix.vecMulVec (√β • v.ofLp) (√β • v.ofLp) := by
    rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, Real.mul_self_sqrt hb]
  refine ⟨?_, hdet⟩
  rw [sub_add_eq_sub_sub, hP]
  apply posDef_sub_row hM
  rw [← hP, ← sub_add_eq_sub_sub, hdet]
  exact mul_pos hM.det_pos (sub_pos.mpr hb')

variable [IsProbabilityMeasure μ]

/-- Quadratic Gaussian comparison with the canonical row assumptions. -/
theorem row_quadratic_exp (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hgap : (1-M).PosDef) :
    Integrable (fun ω => exp (1/2 * quadraticForm M a ω)) μ ∧
    (∫ ω, exp (1/2 * quadraticForm M a ω) ∂μ) ≤ (√(1-M).det)⁻¹ := by
  have := Measure.isProbabilityMeasure_map hsg.aemeasurable
  have h := KL.quadratic_exponential_det_bound (row_law hsg hiso).1 measurable_id M hM
    (1/2) (by norm_num) (by norm_num; exact hgap)
  norm_num only [one_pow, mul_one, show 2 * ((1:ℝ)/2) = 1 by norm_num, one_smul] at h
  obtain ⟨hi, hu⟩ := h
  rw [integral_map hsg.aemeasurable hi.aestronglyMeasurable] at hu
  exact ⟨hi.comp_aemeasurable hsg.aemeasurable, hu⟩

/-- The transverse entropy inequality. A test matrix annihilating v
contributes a separate determinant factor to the Gaussian bound. -/
theorem tilted_entropy (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hb : 0 ≤ β) (hb' : β ≤ 1/2) (hv : ‖v‖ = 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hgap : (1-M).PosDef)
    (ho : M *ᵥ v.ofLp = 0) :
    (M * tiltedMoment μ a β v).trace ≤ -log (1-M).det + 2 * rowLoss μ a β v := by
  have hβ : β < 1 := by linarith
  have hβ₀ := sub_pos.mpr hβ
  let P := Matrix.vecMulVec v.ofLp v.ofLp
  have hP : P.PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v.ofLp
  obtain ⟨hg, hd⟩ := gap_factor hgap ho hv hb hβ
  obtain ⟨hi, hu⟩ := row_quadratic_exp hiso hsg (hM.add (hP.smul hb)) hg
  let f (ω) := (1/2 : ℝ) * quadraticForm M a ω
  have he (ω) : 1/2 * quadraticForm (M + β • P) a ω = (rowLambda a β v + f) ω := by
    unfold quadraticForm P f rowLambda
    rw [Pi.add_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (a ω) v.ofLp]
    unfold quadraticForm
    ring
  simp_rw [he] at hi hu
  have hrow := row_lambda_integrable hsg hβ hv
  have hpos := integral_exp_pos hrow
  have := tiltedRow_probability hsg hβ hv
  obtain ⟨hf, hf'⟩ := tilted_quadratic hsg hb' hv M
  have hfi : Integrable f (tiltedRow μ a β v) := hf.const_mul _
  have hexp : Integrable (exp ∘ f) (tiltedRow μ a β v) := by
    rw [tiltedRow, integrable_tilted_iff hrow]
    simpa only [Pi.add_apply, exp_add, Function.comp_apply, smul_eq_mul] using hi
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hfi hexp
  have hj' := Real.log_le_log (exp_pos _) hj
  rw [log_exp, show (∫ ω, f ω ∂tiltedRow μ a β v) =
      1/2 * (M * tiltedMoment μ a β v).trace by unfold f; rw [integral_const_mul, hf'],
    tiltedRow, integral_exp_tilted, log_div (integral_exp_pos hi).ne' hpos.ne'] at hj'
  have hu' := Real.log_le_log (integral_exp_pos hi) hu
  rw [hd, log_inv, log_sqrt (mul_pos hgap.det_pos hβ₀).le, log_mul hgap.det_pos.ne' hβ₀.ne'] at hu'
  change _ ≤ -log (1-M).det + 2 * -log (√(1-β) * (∫ ω, exp (rowLambda a β v ω) ∂μ))
  rw [log_mul (sqrt_pos.mpr hβ₀).ne' hpos.ne', log_sqrt hβ₀.le]
  linarith only [hj', hu']

end TiltEntropy

section BlockEntropy

open MeasureTheory NLAlib Real
open scoped Matrix MatrixOrder

local notation "E" => EuclideanSpace ℝ
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a : Ω → Fin n → ℝ} {β k : ℝ} {v : E (Fin n)}

lemma tiltBlock_hermitian (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β k : ℝ)
    (hv : ‖v‖ = 1) : (tiltBlock μ a β k v).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by simp [IsSelfAdjoint])
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (perp_projection hv).conjTranspose_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (tilted_hermitian μ a β v).eq, Matrix.mul_assoc]

lemma tiltBlock_mulVec (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β k : ℝ) (hv : ‖v‖ = 1) :
    tiltBlock μ a β k v *ᵥ v.ofLp = 0 := by
  rw [tiltBlock, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, perp_mulVec hv,
    Matrix.mulVec_zero, smul_zero]

lemma posPart_mulVec_zero {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsHermitian)
    {x : Fin n → ℝ} (hx : D *ᵥ x = 0) : D⁺ *ᵥ x = 0 := by
  have hw : D * Matrix.replicateCol Unit x =
      Matrix.replicateCol Unit x * Matrix.diagonal (fun _ => (0:ℝ)) := by
    rw [← Matrix.replicateCol_mulVec, hx, Matrix.replicateCol_zero, Matrix.diagonal_zero,
      Matrix.mul_zero]
  have h := hD.cfc_mul_eq_mul_diagonal_of_mul_eq (d := fun _ : Unit => 0) hw (fun t => t⁺)
  rw [← cfcₙ_eq_cfc, ← CFC.posPart_def, ← Matrix.replicateCol_mulVec] at h
  ext j
  simpa using congrArg (fun B => B j ()) h

/-- Test the transverse entropy inequality at M = I − (I + k D⁺)⁻¹.
The identity D⁺D⁻ = 0 makes this test insensitive to the negative part. -/
theorem block_entropy [IsProbabilityMeasure μ]
    (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hb : 0 ≤ β) (hb' : β ≤ 1/2) (hk : 0 < k) (hv : ‖v‖ = 1) :
    let T := k • (tiltBlock μ a β k v)⁺
    T.trace - log (1 + T).det ≤ 2 * rowLoss μ a β v := by
  intro T
  let R := tiltedMoment μ a β v
  let D := tiltBlock μ a β k v
  let Q := perpMatrix v
  have hD : D.IsHermitian := tiltBlock_hermitian μ a β k hv
  have hT : T.PosSemidef := (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg D)).smul hk.le
  have hTv : T *ᵥ v.ofLp = 0 := by
    rw [show T = k • D⁺ by rfl, Matrix.smul_mulVec,
      posPart_mulVec_zero hD (tiltBlock_mulVec μ a β k hv), smul_zero]
  have hgap := Matrix.PosDef.one.add_posSemidef hT
  let M := 1 - (1 + T)⁻¹
  have hM : M.PosSemidef := by
    have h := Matrix.PosDef.one.inv_le_inv_of_le (le_add_of_nonneg_right hT.nonneg)
    exact Matrix.le_iff.mp (by simpa using h)
  have hgapM : (1 - M).PosDef := by rw [show 1-M = _ from sub_sub_cancel 1 _]; exact hgap.inv
  have htest : M * (1 + T) = T := by
    unfold M
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hgap.det_pos.ne')]
    abel
  have hM' : M = (1 + T)⁻¹ * T := by
    calc
      _ = (1 + T)⁻¹ * (1 + T) - (1+T)⁻¹ * 1 := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hgap.det_pos.ne'), Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_sub, add_sub_cancel_left]
  have hMv : M *ᵥ v.ofLp = 0 := by rw [hM', ← Matrix.mulVec_mulVec, hTv, Matrix.mulVec_zero]
  have hMQ : M * Q = M := by
    unfold Q perpMatrix
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hMv, Matrix.zero_vecMulVec, sub_zero]
  have hQM : Q * M = M := by
    have h := congrArg Matrix.conjTranspose hMQ
    rw [Matrix.conjTranspose_mul, hM.isHermitian.eq, (perp_projection hv).conjTranspose_eq] at h
    exact h
  have hneg : M * D⁻ = 0 := by
    rw [hM', Matrix.mul_assoc, show T = k • D⁺ by rfl, Matrix.smul_mul, CFC.posPart_mul_negPart,
      smul_zero, Matrix.mul_zero]
  have hMD : M * T = M * (R - 1) * Q := by
    calc
      _ = M * (k • D) := by
        rw [show T = k • D⁺ by rfl, Matrix.mul_smul, Matrix.mul_smul]
        congr 1
        conv_rhs => rhs; rw [← CFC.posPart_sub_negPart D hD.isSelfAdjoint]
        rw [Matrix.mul_sub, hneg, sub_zero]
      _ = _ := by
        unfold D tiltBlock
        rw [smul_inv_smul₀ hk.ne', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMQ]
  have htr : (M * R).trace = T.trace := by
    rw [Matrix.mul_add, Matrix.mul_one, hMD] at htest
    conv_rhs => rw [← htest]
    rw [Matrix.trace_add, Matrix.trace_mul_cycle, hQM, Matrix.mul_sub, Matrix.mul_one,
      Matrix.trace_sub (M*R) M]
    ring
  have h := tilted_entropy hiso hsg hb hb' hv hM hgapM hMv
  rw [htr, show 1-M = _ from sub_sub_cancel 1 _, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    Real.log_inv] at h
  linarith

end BlockEntropy

section EntropyBound

open SingularValueBounds NLAlib Real Finset
open scoped Matrix MatrixOrder

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}

private lemma entropy_scalar {x : ℝ} (hx : 0 ≤ x) :
    x^2 / (1+x) ≤ 2 * (x - log (1 + x)) := by
  have h := Real.neg_log_one_sub_le (show 0 ≤ x/(1+x) by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith))
  rw [show 1-x/(1+x) = (1+x)⁻¹ by field_simp; ring, log_inv, neg_neg] at h
  have he : x/(1+x)+(x/(1+x))^2/(2*(1+x)⁻¹) = x-x^2/(2*(1+x)) := by
    field_simp
    ring
  rw [he, mul_comm 2 (1+x), ← div_div] at h
  linarith only [h]

/-- Convert the log-determinant bound into a sum of nonnegative spectral costs. -/
theorem entropy_sum (hT : T.PosSemidef) (he : T.trace - log (1+T).det ≤ 2*L) :
    let u := hT.isHermitian.eigenvalues
    (∑ i, (u i)^2 / (1+u i)) ≤ 4*L := by
  intro u
  have hd := KL.det_one_sub_smul_eq_prod T hT.isHermitian (-1)
  simp only [neg_one_smul, sub_neg_eq_add, neg_one_mul] at hd
  have hpos (i : Fin n) : 0 < 1 + u i := add_pos_of_pos_of_nonneg one_pos (hT.eigenvalues_nonneg i)
  rw [real_spectral_trace hT.isHermitian, hd, log_prod (fun i _ => (hpos i).ne')] at he
  refine le_trans (sum_le_sum fun i _ => entropy_scalar (hT.eigenvalues_nonneg i)) ?_
  rw [← mul_sum, sum_sub_distrib]
  linarith only [he]

theorem entropy_trace (hn : 1 ≤ n) (hT : T.PosSemidef) (hL : 0 ≤ L)
    (he : T.trace - log (1+T).det ≤ 2*L) :
    T.trace ≤ 2 * √(n*L) + 4*L := by
  let u := hT.isHermitian.eigenvalues
  have hpos (i : Fin n) : 0 < 1 + u i := add_pos_of_pos_of_nonneg one_pos (hT.eigenvalues_nonneg i)
  have h := (sq_sum_div_le_sum_sq_div univ u (g := fun i => 1+u i)
    (fun i _ => hpos i)).trans (entropy_sum hT he)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    show ∑ i, u i = T.trace from (real_spectral_trace hT.isHermitian).symm] at h
  have ht := hT.trace_nonneg
  rw [div_le_iff₀ (by positivity)] at h
  by_contra! hg
  let s := 2 * √(n*L)
  have h₁ : s < T.trace := by unfold s; linarith
  have h₂ : s < T.trace - 4*L := by unfold s; linarith
  have hs : s^2 < T.trace * (T.trace - 4*L) := by
    rw [sq]
    have h₀ : 0 ≤ s := by unfold s; positivity
    exact mul_lt_mul_of_nonneg_of_pos h₁ h₂.le h₀ (h₀.trans_lt h₂)
  unfold s at hs
  rw [mul_pow, sq_sqrt (by positivity)] at hs
  linarith only [hs, h]

/-- At small entropy each eigenvalue is small, so the cost controls
the ordinary squared Frobenius norm. -/
theorem entropy_square (hT : T.PosSemidef) (hL : L ≤ 5/32000)
    (he : T.trace - log (1+T).det ≤ 2*L) :
    (T^2).trace ≤ 4*1.026*L := by
  let u := hT.isHermitian.eigenvalues
  have hu (i : Fin n) : 0 ≤ u i := hT.eigenvalues_nonneg i
  have hp (i : Fin n) : 0 < 1 + u i := by have := hu i; positivity
  have hc (i : Fin n) : u i ≤ 0.026 := by
    have h := (single_le_sum (f := fun j => u j ^ 2 / (1+u j))
      (fun j _ => div_nonneg (sq_nonneg _) (hp j).le) (mem_univ i)).trans (entropy_sum hT he)
    rw [div_le_iff₀ (hp i)] at h
    nlinarith only [h, mul_le_mul_of_nonneg_right hL (hp i).le, sq_nonneg (u i - 0.026)]
  rw [real_spectral_trace_square hT.isHermitian]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (entropy_sum hT he)
    (by norm_num : (0 : ℝ) ≤ 1.026)) (le_of_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc, le_div_iff₀ (hp i)]
  linarith only [mul_le_mul_of_nonneg_left (hc i) (sq_nonneg (u i))]

/-- Trace monotonicity for powers of the positive part follows from
eigenvalue monotonicity. No operator monotonicity of the positive part is used. -/
theorem posPart_trace_power_le {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsHermitian)
    (hT : T.PosSemidef) (hle : D ≤ T) (j : ℕ) :
    (D⁺ ^ j).trace ≤ (T ^ j).trace := by
  have h₁ := hD.re_trace_cfc (fun x : ℝ => x⁺ ^ j)
  have h₂ := hT.isHermitian.re_trace_cfc (fun x : ℝ => x ^ j)
  rw [cfc_pow _ _ _ (by fun_prop) hD.isSelfAdjoint, ← cfcₙ_eq_cfc, ← CFC.posPart_def,
    RCLike.re_to_real] at h₁
  rw [cfc_pow_id (R := ℝ) T j hT.isHermitian.isSelfAdjoint, RCLike.re_to_real] at h₂
  rw [h₁, h₂]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (posPart_nonneg _) ?_ _
  exact max_le (eigenvalue_le_eigenvalue_of_le hle hD i) (hT.eigenvalue_nonneg i)

/-- Average the entropy bounds using concavity of log det. -/
theorem entropy_average {m : ℕ} (hm : 1 ≤ m)
    {M : Fin m → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i, (M i).PosSemidef)
    {ℓ : Fin m → ℝ} (h : ∀ i, (M i).trace - log (1 + M i).det ≤ 2 * ℓ i) :
    let U := (m:ℝ)⁻¹ • (∑ i, M i)
    U.trace - log (1+U).det ≤ 2 * ((∑ i, ℓ i) / m) := by
  intro U
  have hsum : (∑ _ : Fin m, (m:ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have hj := (strictConcaveOn_log_re_det (𝕜 := ℝ) (n := Fin n)).concaveOn.le_map_sum
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg m)) hsum
    (p := fun i => 1 + M i) (fun i _ => Matrix.PosDef.one.add_posSemidef (hM i))
  have he : (∑ i, (m:ℝ)⁻¹ • (1 + M i)) = 1 + U := by
    simp only [smul_add, sum_add_distrib, ← sum_smul, hsum, one_smul, U, smul_sum]
  simp only [he, RCLike.re_to_real, smul_eq_mul, ← mul_sum] at hj
  have h₁ := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib, ← mul_sum] at h₁
  have ht : U.trace = (m:ℝ)⁻¹ * ∑ i, (M i).trace := by
    rw [show U = _ from rfl, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  rw [ht, div_eq_inv_mul]
  linarith only [hj, mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) m))]

end EntropyBound

section BlockBounds

open MeasureTheory NLAlib Real Finset
open scoped Matrix MatrixOrder

local notation "E" => EuclideanSpace ℝ
variable {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → ℝ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
  {t β k h : ℝ} {v : E (Fin n)}

/-- Positive excess of the tilted second moment along v, divided by k. -/
noncomputable def parallelExcess (μ : Measure Ω) (a : Ω → Fin n → ℝ) (t k : ℝ)
    (v : E (Fin n)) : ℝ :=
  max (quadForm (tiltedMoment μ a (t/(1+t)) v) v.ofLp - 1 - t) 0 / k

/-- Off-diagonal block of the tilted second moment, divided by k. -/
noncomputable def crossBlock (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β k : ℝ)
    (v : E (Fin n)) : Fin n → ℝ :=
  k⁻¹ • (perpMatrix v *ᵥ (tiltedMoment μ a β v *ᵥ v.ofLp))

theorem block_trace (hn : 8000 ≤ n) (hk : 0 < k) (hm : (m:ℝ)*k^2 = n)
    (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hb : 0 ≤ β) (hb' : β ≤ 1/2) (hv : ‖v‖ = 1) :
    (tiltBlock μ a β k v)⁺.trace ≤ 2.05 * √(m * rowLoss μ a β v) := by
  let ℓ := rowLoss μ a β v
  let D := tiltBlock μ a β k v
  have hT := (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg D)).smul hk.le
  obtain ⟨hℓ, hℓ'⟩ := row_loss_bounds hiso hsg hb hb' hv
  have hℓ₁ : ℓ ≤ 0.11 := by
    unfold ℓ
    linarith only [hℓ', row_factor_sharp hiso hsg hb hb' hv]
  have h := entropy_trace (by omega) hT hℓ (block_entropy hiso hsg hb hb' hk hv)
  rw [Matrix.trace_smul, smul_eq_mul] at h
  have hnr : (8000:ℝ) ≤ n := by exact_mod_cast hn
  have he : 4*ℓ ≤ 0.05*√(n*ℓ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow _ (√_), sq_sqrt (by unfold ℓ; positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show 16*ℓ ≤ 0.05^2*n by linarith) hℓ]
  have heq : √(n*ℓ) = k * √(m*ℓ) := by
    rw [← hm, mul_right_comm, sqrt_mul (by unfold ℓ; positivity), sqrt_sq hk.le, mul_comm]
  apply le_of_mul_le_mul_left _ hk
  change k * D⁺.trace ≤ 2 * √(n*ℓ) + 4*ℓ at h
  change k * D⁺.trace ≤ k * (2.05 * √(m*ℓ))
  linarith only [h, he, heq]

private lemma parallel_bound (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hk : 0 < k) (hk' : k ≤ 1) (ht : 0.88*k ≤ t) (ht' : t ≤ k) (hv : ‖v‖ = 1) :
    parallelExcess μ a t k v ≤ 1.30 * (1+k)^2 / k^2 * rowLoss μ a (t/(1+t)) v := by
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hb : t/(1+t) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hl := (row_loss_bounds hiso hsg (by positivity) hb hv).1
  have hx := (tilted_parallel_bounds hiso hsg ht₀ (ht'.trans hk') hv).1
  refine (div_le_div_of_nonneg_right hx hk.le).trans ?_
  rw [div_div]
  calc
    _ ≤ (1+k)^2 * rowLoss μ a (t/(1+t)) v / (0.88*k*0.907*k) := by gcongr
    _ ≤ _ := by
      field_simp
      linarith only [hl]

private lemma cross_bound (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hk : 0 < k) (hk' : k ≤ 1) (ht : 0 < t) (ht' : t ≤ k) (hv : ‖v‖ = 1) :
    ‖WithLp.toLp 2 (crossBlock μ a (t/(1+t)) k v)‖ ^ 2 ≤
      5 * (1+k)^2 / k^2 * rowLoss μ a (t/(1+t)) v := by
  let β := t/(1+t)
  let c := rowFactor μ a β v
  have hb : β ≤ 1/2 := by unfold β; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hc, hc'⟩ := row_factor_bounds hiso hsg (by unfold β; positivity) hb hv
  have hp : 0 < c := by unfold c; linarith
  have hl : 1-c ≤ rowLoss μ a β v := by
    change 1-c ≤ -log c
    linarith only [log_le_sub_one_of_pos hp]
  have hc₀ : 0.9 ≤ c := hc
  have hc₁ : 0 ≤ 1-c := sub_nonneg.mpr hc'
  rw [crossBlock, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ k⁻¹),
    mul_pow, inv_pow]
  refine (mul_le_mul_of_nonneg_left (tilted_cross hiso hsg ht (ht'.trans hk') hv)
    (by positivity : 0 ≤ (k^2)⁻¹)).trans ?_
  calc
    _ ≤ (k^2)⁻¹ * (3*1.33*(1+k)^2*(1-c)/0.9^2) := by
      change (k^2)⁻¹ * (3*1.33*(1+t)^2*(1-c)/c^2) ≤ _
      gcongr
    _ ≤ 5 * (1+k)^2 / k^2 * (1-c) := by
      field_simp
      linarith only [hc₁]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

variable (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hk : 0 < k) (hk' : k ≤ 1) (ht : 0.88*k ≤ t) (ht' : t ≤ k)
    (hv : ‖v‖ = 1)

include hiso hsg hk hk' ht ht' hv

theorem parallel_sum (hh : h^3 = (1+k)^2 / ((m:ℝ)*k^2)) :
    (∑ i, parallelExcess μ (fun ω => A ω i) t k v) / m ≤
      1.30 * h^3 * ∑ i, rowLoss μ (fun ω => A ω i) (t/(1+t)) v := by
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    parallel_bound (hiso i) (hsg i) hk hk' ht ht' hv
  rw [← mul_sum] at h₁
  rw [hh]
  exact (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg m)).trans_eq
    (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

theorem cross_sum (hh : h^3 = (1+k)^2 / ((m:ℝ)*k^2)) :
    (∑ i, ‖WithLp.toLp 2 (crossBlock μ (fun ω => A ω i) (t/(1+t)) k v)‖ ^ 2) / m ≤
      5 * h^3 * ∑ i, rowLoss μ (fun ω => A ω i) (t/(1+t)) v := by
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    cross_bound (hiso i) (hsg i) hk hk' (lt_of_lt_of_le (by positivity) ht) ht' hv
  rw [← mul_sum] at h₁
  rw [hh]
  exact (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg m)).trans_eq
    (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

omit hk' ht ht' in
/-- Bounds for the positive part of the average hold for any Hermitian
truncations dominated by the respective positive parts. -/
theorem blocks_average (hn : 8000 ≤ n) (hm : 32000 ≤ m) (hkm : (m:ℝ)*k^2 = n)
    (hb : 0 ≤ β) (hb' : β ≤ 1/2) {D : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ i, (D i).IsHermitian)
    (hle : ∀ i, D i ≤ (tiltBlock μ (fun ω => A ω i) β k v)⁺)
    (hL : (∑ i, rowLoss μ (fun ω => A ω i) β v) ≤ 5) :
    let L := ∑ i, rowLoss μ (fun ω => A ω i) β v
    let Dbar := (m:ℝ)⁻¹ • (∑ i, D i)
    Dbar⁺.trace ≤ 2.01 * √L ∧ ((Dbar⁺)^2).trace ≤ 4.2 * L / n := by
  intro L Dbar
  let T (i : Fin m) := k • (tiltBlock μ (fun ω => A ω i) β k v)⁺
  let U := (m:ℝ)⁻¹ • ∑ i, T i
  have hT (i) : (T i).PosSemidef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)).smul hk.le
  have hU : U.PosSemidef := (Matrix.posSemidef_sum _ (fun i _ => hT i)).smul (by positivity)
  have hDbar : Dbar.IsHermitian := by
    apply Matrix.IsHermitian.smul _ (by simp [IsSelfAdjoint])
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact sum_congr rfl fun i _ => (hD i).eq
  have hl : k • Dbar ≤ U := by
    unfold U Dbar
    rw [smul_comm, Finset.smul_sum]
    exact smul_le_smul_of_nonneg_left (sum_le_sum fun i _ =>
      smul_le_smul_of_nonneg_left (hle i) hk.le) (by positivity)
  have he : U.trace - log (1 + U).det ≤ 2 * (L / m) :=
    entropy_average (by omega) hT (fun i => block_entropy (hiso i) (hsg i) hb hb' hk hv)
  have hL₀ : 0 ≤ L := sum_nonneg fun i _ => (row_loss_bounds (hiso i) (hsg i) hb hb' hv).1
  have hpower (j : ℕ) : k^j * ((Dbar⁺)^j).trace ≤ (U^j).trace := by
    have h := posPart_trace_power_le (hDbar.smul (k := k) (by simp [IsSelfAdjoint])) hU hl j
    rwa [CFC.posPart_smul_of_nonneg hk.le, smul_pow, Matrix.trace_smul, smul_eq_mul] at h
  constructor
  · have h₁ := hpower 1
    rw [pow_one, pow_one, pow_one] at h₁
    have h₂ := entropy_trace (by omega) hU (by positivity) he
    have h₃ : √(n * (L/m)) = k * √L := by
      rw [← hkm, show m * k^2 * (L/m) = k^2 * L by field_simp, sqrt_mul (sq_nonneg _),
        sqrt_sq hk.le]
    have h₄ : 4 * (L/m) ≤ 0.01 * k * √L := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow _ (√_), sq_sqrt hL₀, mul_pow, mul_pow, div_pow]
      have hn₁ : (8000:ℝ) ≤ n := by exact_mod_cast hn
      have hm₁ : (32000:ℝ) ≤ m := by exact_mod_cast hm
      have hlow : 16 * L ≤ 0.01 ^ 2 * n * m := by
        change L ≤ 5 at hL
        linarith only [hL, mul_le_mul hn₁ hm₁ (by norm_num) (by positivity)]
      rw [← hkm] at hlow
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hlow hL₀]
    apply le_of_mul_le_mul_left _ hk
    linarith only [h₁, h₂, h₃, h₄]
  · have hL₁ : L / m ≤ 5/32000 := by
      change L ≤ 5 at hL
      have hm₁ : (32000:ℝ) ≤ m := by exact_mod_cast hm
      gcongr
    have h₁ := (hpower 2).trans (entropy_square hU hL₁ he)
    rw [le_div_iff₀ (by positivity), ← hkm]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) m)
    rw [mul_assoc (4*1.026:ℝ), div_mul_cancel₀ _ (by positivity)] at h₂
    linarith only [h₂, hL₀]

end BlockBounds

section TruncateBlock

open MeasureTheory NLAlib Real
open scoped Matrix MatrixOrder

local notation "E" => EuclideanSpace ℝ
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ} {v : E (Fin n)} {D : Mat n}

/-- Reduce only the negative part, stopping at trace −3. When D⁻ has
zero trace the scalar is immaterial. -/
noncomputable def truncateBlock (D : Mat n) : Mat n :=
  D⁺ - min 1 ((D⁺.trace + 3) / D⁻.trace) • D⁻

theorem truncate_bounds (hD : D.IsHermitian) :
    D ≤ truncateBlock D ∧ truncateBlock D ≤ D⁺ ∧
    (truncateBlock D).IsHermitian ∧ (truncateBlock D)⁺ = D⁺ ∧
    (truncateBlock D).trace = max D.trace (-3) := by
  let r := min 1 ((D⁺.trace + 3) / D⁻.trace)
  have hp := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg D)
  have hm := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg D)
  have hr : 0 ≤ r := le_min zero_le_one
    (div_nonneg (add_nonneg hp.trace_nonneg (by norm_num)) hm.trace_nonneg)
  have he : D⁺ - D⁻ = D := CFC.posPart_sub_negPart D hD.isSelfAdjoint
  have hsub : r • D⁻ ≤ D⁻ :=
    (smul_le_smul_of_nonneg_right (show r ≤ 1 from min_le_left _ _) hm.nonneg).trans_eq
      (one_smul ℝ _)
  refine ⟨he.symm.trans_le (sub_le_sub_left hsub _), sub_le_self _ (hm.smul hr).nonneg,
    hp.isHermitian.sub (hm.smul hr).isHermitian, ?_, ?_⟩
  · exact (CFC.posPart_negPart_unique (show truncateBlock D = D⁺ - r • D⁻ from rfl)
      (by rw [Matrix.mul_smul, CFC.posPart_mul_negPart, smul_zero]) hp.nonneg
        (hm.smul hr).nonneg).1
  · have htr := congrArg Matrix.trace he
    rw [Matrix.trace_sub] at htr
    rw [truncateBlock, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ← htr]
    rcases hm.trace_nonneg.eq_or_lt with hz | hz
    · rw [← hz, mul_zero, sub_zero, max_eq_left (by linarith [hp.trace_nonneg])]
    rcases le_total D⁻.trace (D⁺.trace + 3) with h | h
    · rw [min_eq_left ((one_le_div hz).mpr h), one_mul, max_eq_left (by linarith)]
    · rw [min_eq_right ((div_le_one hz).mpr h), div_mul_cancel₀ _ hz.ne',
        max_eq_right (by linarith)]
      ring

lemma truncate_mulVec (hD : D.IsHermitian) {x : Fin n → ℝ} (hx : D *ᵥ x = 0) :
    truncateBlock D *ᵥ x = 0 := by
  have hp := posPart_mulVec_zero hD hx
  have hm : D⁻ *ᵥ x = 0 := by
    rw [← CFC.posPart_neg]
    exact posPart_mulVec_zero hD.neg (by rw [Matrix.neg_mulVec, hx, neg_zero])
  rw [truncateBlock, Matrix.sub_mulVec, hp, Matrix.smul_mulVec, hm, smul_zero, sub_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → Fin n → ℝ} {β t k : ℝ}

lemma truncate_trace (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β k : ℝ) (hv : ‖v‖ = 1) :
    (truncateBlock (tiltBlock μ a β k v)).trace = clippedTrace μ a β k v := by
  rw [(truncate_bounds (tiltBlock_hermitian μ a β k hv)).2.2.2.2, tiltBlock, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_mul_cycle, (perp_projection hv).mul_self, ← div_eq_inv_mul]
  rfl

variable [IsProbabilityMeasure μ]

/-- The exponential tilt has density at least √(1−β) relative to the
original law. Thus no second moment can decrease by a larger factor. -/
lemma tilted_lower (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hb : 0 ≤ β) (hb' : β ≤ 1/2) (hv : ‖v‖ = 1) :
    √(1-β) • (1 : Mat n) ≤ tiltedMoment μ a β v := by
  have hβ : β < 1 := by linarith
  have hc := (row_factor_bounds hiso hsg hb hb' hv).2
  have hi := row_lambda_integrable hsg hβ hv
  have hp := integral_exp_pos hi
  rw [Matrix.le_iff, posSemidef_iff_quadForm_nonneg]
  refine ⟨(tilted_hermitian μ a β v).sub
    (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])), fun z => ?_⟩
  rw [quadForm_sub_left, quadForm_smul_left, quadForm_one, tilted_quadForm hsg hb' hv,
    sub_nonneg, integral_tiltedRow, le_div_iff₀ hp]
  have h₂ : (∫ ω, (z ⬝ᵥ a ω)^2 ∂μ) = ‖WithLp.toLp 2 z‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hiso.integral_norm_dotProduct_sq z
  have hm := (tilted_dot_memLp hsg hb' hv z).integrable_sq
  rw [tiltedRow, integrable_tilted_iff hi] at hm
  simp only [smul_eq_mul, mul_comm (exp _)] at hm
  have h₀ : MemLp (fun ω => z ⬝ᵥ a ω) 2 μ :=
    memLp_finsetSum _ fun i _ => (hiso.memLp i).const_mul (z i)
  refine le_trans ?_ (integral_mono h₀.integrable_sq hm (fun ω =>
    le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (by unfold rowLambda; positivity))))
  rw [h₂, mul_right_comm]
  exact mul_le_of_le_one_left (sq_nonneg _) hc

lemma tiltBlock_lower (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (ht : 0 < t) (ht' : t ≤ k) (hk : k ≤ 1) (hv : ‖v‖ = 1) :
    (-1/2:ℝ) • perpMatrix v ≤ tiltBlock μ a (t/(1+t)) k v := by
  let β := t/(1+t)
  have hk₀ := ht.trans_le ht'
  have hb : 0 ≤ β := by unfold β; positivity
  have hb' : β ≤ 1/2 := by unfold β; rw [div_le_iff₀ (by positivity)]; linarith
  have h : 1 - k/2 ≤ √(1-β) := by
    apply le_trans (b := 1 - t/2) (by linarith)
    apply Real.le_sqrt_of_sq_le
    unfold β
    field_simp
    linarith only [mul_le_of_le_one_right (sq_nonneg t) (ht'.trans hk), sq_nonneg t]
  have hR : (1-k/2) • (1 : Mat n) ≤ tiltedMoment μ a β v :=
    (smul_le_smul_of_nonneg_right h Matrix.PosSemidef.one.nonneg).trans
      (tilted_lower hiso hsg hb hb' hv)
  have hQ := perp_projection hv
  have hq := (Matrix.le_iff.mp hR).conjTranspose_mul_mul_same (perpMatrix v)
  rw [hQ.conjTranspose_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.smul_mul, hQ.mul_self] at hq
  rw [tiltBlock, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hQ.mul_self, Matrix.le_iff]
  convert! hq.smul (inv_nonneg.mpr hk₀.le) using 1
  rw [smul_sub, smul_sub, smul_smul, show k⁻¹ * (1-k/2) = k⁻¹ + -1/2 by field_simp; ring,
    add_smul, sub_add_eq_sub_sub]

theorem row_loss_upper (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (hb : 0 ≤ β) (hb' : β ≤ 1/2) (hv : ‖v‖ = 1) :
    rowLoss μ a β v < 0.097 := by
  have hp : 0 < 1-β := by linarith
  have h := Real.log_le_log (by positivity) (row_jensen hiso hsg (by linarith : β < 1) hv)
  rw [log_mul (by positivity) (by positivity), log_sqrt hp.le, log_exp] at h
  have hl := log_le_sub_one_of_pos (show 0 < (1/2:ℝ)/(1-β) by positivity)
  rw [log_div (by norm_num) hp.ne', log_div (by norm_num) (by norm_num), log_one] at hl
  have he : (1/2:ℝ)/(1-β) ≤ 1/2 + β := (div_le_iff₀ hp).mpr (by nlinarith)
  unfold rowLoss
  linarith only [h, hl, he, Real.log_two_lt_d9]

end TruncateBlock

section ShiftedRow

open MeasureTheory NLAlib Real Finset
open scoped Matrix MatrixOrder

local notation "E" => EuclideanSpace ℝ
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → Fin n → ℝ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : E (Fin n)} {t k β : ℝ}

/-- The adjusted second moment of one row. -/
noncomputable def shiftedRow (μ : Measure Ω) (a : Ω → Fin n → ℝ) (t k : ℝ)
    (v : E (Fin n)) : Mat n :=
  let β := t/(1+t)
  let c := crossBlock μ a β k v
  1 + (t + k * parallelExcess μ a t k v) • Matrix.vecMulVec v.ofLp v.ofLp +
    k • truncateBlock (tiltBlock μ a β k v) +
    k • (Matrix.vecMulVec v.ofLp c + Matrix.vecMulVec c v.ofLp)

noncomputable def averageBlock (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (β k : ℝ) (v : E (Fin n)) : Mat n :=
  (m:ℝ)⁻¹ • ∑ i, truncateBlock (tiltBlock μ (fun ω => A ω i) β k v)

/-- The common reference second moment. The distinguished variance is 1 + t. -/
noncomputable def referenceRow (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (t k : ℝ) (v : E (Fin n)) : Mat n :=
  1 + t • Matrix.vecMulVec v.ofLp v.ofLp + k • averageBlock μ A (t/(1+t)) k v

private lemma split_matrix (hv : ‖v‖ = 1) {R : Mat n} (hR : R.IsHermitian) :
    let P := Matrix.vecMulVec v.ofLp v.ofLp
    let Q := perpMatrix v
    let z := Q *ᵥ (R *ᵥ v.ofLp)
    R = 1 + (quadForm R v.ofLp - 1) • P + Q * (R-1) * Q +
      (Matrix.vecMulVec v.ofLp z + Matrix.vecMulVec z v.ofLp) := by
  intro P Q z
  have hQ : Q * Q = Q := (perp_projection hv).mul_self
  have hPQ : P + Q = 1 := by unfold Q perpMatrix P; abel
  have hP : P * R * P = quadForm R v.ofLp • P := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.smul_vecMulVec, quadForm, star_trivial]
  have hz : Q * R * P = Matrix.vecMulVec z v.ofLp := by
    unfold P z
    rw [Matrix.mul_vecMulVec, Matrix.mulVec_mulVec]
  have hz' : P * R * Q = Matrix.vecMulVec v.ofLp z := by
    have he := congrArg Matrix.conjTranspose hz
    have hPH : Pᴴ = P := by simp [P]
    have hQH : Qᴴ = Q := (perp_projection hv).conjTranspose_eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH, hQH, hR.eq, ← Matrix.mul_assoc] at he
    simpa using he
  have hsum : (P+Q) * R * (P+Q) = R := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hP, hz, hz'] at hsum
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hQ, sub_smul, one_smul]
  calc
    R = _ := hsum.symm
    _ = _ := by rw [show Q = 1 - P by rfl]; abel

theorem crossBlock_orthogonal (μ : Measure Ω) (a : Ω → Fin n → ℝ) (β k : ℝ)
    (hv : ‖v‖ = 1) : v.ofLp ⬝ᵥ crossBlock μ a β k v = 0 := by
  have hQ : (perpMatrix v)ᵀ = perpMatrix v :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans (perp_projection hv).conjTranspose_eq
  rw [crossBlock, dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ,
    perp_mulVec hv, zero_dotProduct, smul_zero]

theorem shiftedRow_dominates (μ : Measure Ω) (a : Ω → Fin n → ℝ) (t : ℝ)
    (hk : 0 < k) (hv : ‖v‖ = 1) :
    tiltedMoment μ a (t/(1+t)) v ≤ shiftedRow μ a t k v := by
  let β := t/(1+t)
  let R := tiltedMoment μ a β v
  let P := Matrix.vecMulVec v.ofLp v.ofLp
  let Q := perpMatrix v
  let D := tiltBlock μ a β k v
  let c := crossBlock μ a β k v
  let z := Q *ᵥ (R *ᵥ v.ofLp)
  have hP : P.PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v.ofLp
  have hp : quadForm R v.ofLp - 1 ≤ t + k * parallelExcess μ a t k v := by
    rw [parallelExcess, mul_div_cancel₀ _ hk.ne', ← sub_le_iff_le_add']
    exact le_max_left _ _
  have hd : Q * (R-1) * Q ≤ k • truncateBlock D := by
    have h := smul_le_smul_of_nonneg_left
      (truncate_bounds (tiltBlock_hermitian μ a β k hv)).1 hk.le
    simp only [tiltBlock, smul_inv_smul₀ hk.ne'] at h
    exact h
  have hc : k • (Matrix.vecMulVec v.ofLp c + Matrix.vecMulVec c v.ofLp) =
      Matrix.vecMulVec v.ofLp z + Matrix.vecMulVec z v.ofLp := by
    unfold c crossBlock z
    rw [smul_add, ← Matrix.vecMulVec_smul, ← Matrix.smul_vecMulVec, smul_inv_smul₀ hk.ne']
  have he := split_matrix hv (tilted_hermitian μ a β v)
  refine he.le.trans (add_le_add (add_le_add (add_le_add le_rfl
    (smul_le_smul_of_nonneg_right hp hP.nonneg)) hd) hc.ge)

lemma averageBlock_hermitian (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (β k : ℝ) (hv : ‖v‖ = 1) : (averageBlock μ A β k v).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by simp [IsSelfAdjoint])
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact sum_congr rfl fun i _ =>
    (truncate_bounds (tiltBlock_hermitian μ (fun ω => A ω i) β k hv)).2.2.1.eq

lemma averageBlock_mulVec (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (β k : ℝ) (hv : ‖v‖ = 1) : averageBlock μ A β k v *ᵥ v.ofLp = 0 := by
  rw [averageBlock, Matrix.smul_mulVec, Matrix.sum_mulVec,
    sum_eq_zero (fun i _ => truncate_mulVec
      (tiltBlock_hermitian μ (fun ω => A ω i) β k hv)
      (tiltBlock_mulVec μ (fun ω => A ω i) β k hv)), smul_zero]

lemma averageBlock_trace (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (β k : ℝ) (hv : ‖v‖ = 1) :
    (averageBlock μ A β k v).trace =
      (∑ i, clippedTrace μ (fun ω => A ω i) β k v) / m := by
  rw [averageBlock, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, div_eq_inv_mul]
  simp_rw [truncate_trace _ _ _ _ hv]

lemma referenceRow_mulVec (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (t k : ℝ) (hv : ‖v‖ = 1) :
    referenceRow μ A t k v *ᵥ v.ofLp = (1+t) • v.ofLp := by
  rw [referenceRow, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, unit_dot hv, one_smul,
    Matrix.smul_mulVec, averageBlock_mulVec μ A _ _ hv, smul_zero, add_zero, add_smul, one_smul]

variable [IsProbabilityMeasure μ]

theorem shiftedRow_posDef (hiso : IsIsotropic a μ) (hsg : IsSubgaussianVector a 1 μ)
    (ht : 0 < t) (ht' : t ≤ 1) (hk : 0 < k) (hv : ‖v‖ = 1) :
    (shiftedRow μ a t k v).PosDef := by
  have hb : t/(1+t) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h := (tilted_lower hiso hsg (by positivity) hb hv).trans (shiftedRow_dominates μ a t hk hv)
  have hp := Matrix.PosDef.one.smul (sqrt_pos.mpr (show 0 < 1 - t/(1+t) by linarith))
    (n := Fin n) (R := ℝ)
  exact (show _ = shiftedRow μ a t k v from add_sub_cancel _ _).symm ▸
    hp.add_posSemidef (Matrix.le_iff.mp h)

variable (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hiso hsg

theorem averageBlock_lower (hm : 1 ≤ m) (ht : 0 < t) (ht' : t ≤ k) (hk : k ≤ 1)
    (hv : ‖v‖ = 1) :
    (-1/2 : ℝ) • (1 : Mat n) ≤ averageBlock μ A (t/(1+t)) k v := by
  have hQ : perpMatrix v ≤ (1 : Mat n) := by
    refine sub_le_self _ ?_
    simpa only [star_trivial] using (Matrix.posSemidef_vecMulVec_self_star v.ofLp).nonneg
  have hneg : (-1/2:ℝ) • (1 : Mat n) ≤ (-1/2:ℝ) • perpMatrix v := by
    rw [neg_div, neg_smul, neg_smul]
    exact neg_le_neg (smul_le_smul_of_nonneg_left hQ (by norm_num))
  have h (i : Fin m) : (-1/2 : ℝ) • (1 : Mat n) ≤
      truncateBlock (tiltBlock μ (fun ω => A ω i) (t/(1+t)) k v) :=
    (hneg.trans (tiltBlock_lower (hiso i) (hsg i) ht ht' hk hv)).trans
      (truncate_bounds (tiltBlock_hermitian _ _ _ _ hv)).1
  have hu := smul_le_smul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => h i)
    (show 0 ≤ (m : ℝ)⁻¹ by positivity)
  rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity)] at hu
  exact hu

theorem referenceRow_posDef (hm : 1 ≤ m) (ht : 0 < t) (ht' : t ≤ k) (hk : k ≤ 1)
    (hv : ‖v‖ = 1) : (referenceRow μ A t k v).PosDef := by
  let D := averageBlock μ A (t/(1+t)) k v
  have hlo := smul_le_smul_of_nonneg_left (averageBlock_lower hiso hsg hm ht ht' hk hv)
    (ht.trans_le ht').le
  have hp : (Matrix.vecMulVec v.ofLp v.ofLp).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v.ofLp
  have h₀ : ((1-k/2) • (1 : Mat n)).PosDef :=
    Matrix.PosDef.one.smul (show (0:ℝ) < 1-k/2 by linarith)
  have h := (h₀.add_posSemidef (hp.smul ht.le)).add_posSemidef (Matrix.le_iff.mp hlo)
  rw [smul_smul, show k * (-1/2 : ℝ) = -(k/2) by ring, neg_smul, sub_neg_eq_add,
    sub_smul, one_smul] at h
  convert! h using 1
  unfold referenceRow
  abel

theorem averageBlock_bounds (hk : 0 < k) (hv : ‖v‖ = 1) (hn : 8000 ≤ n)
    (hm : 32000 ≤ m) (hkm : (m:ℝ)*k^2 = n) (hb : 0 ≤ β) (hb' : β ≤ 1/2)
    (hL : (∑ i, rowLoss μ (fun ω => A ω i) β v) ≤ 5) :
    let L := ∑ i, rowLoss μ (fun ω => A ω i) β v
    let D := averageBlock μ A β k v
    D⁺.trace ≤ 2.01 * √L ∧ ((D⁺)^2).trace ≤ 4.2 * L / n :=
  blocks_average hiso hsg hk hv hn hm hkm hb hb'
    (fun i => (truncate_bounds (tiltBlock_hermitian μ (fun ω => A ω i) β k hv)).2.2.1)
    (fun i => (truncate_bounds (tiltBlock_hermitian μ (fun ω => A ω i) β k hv)).2.1) hL

end ShiftedRow

section Tilt

open MeasureTheory Real

/-- The exponent Z in the average over directions, with T the trace of the
average change on the orthogonal complement of the direction. -/
noncomputable def tiltExponent (h d L T : ℝ) : ℝ :=
  L + d * T + 2.01 / 4 * √L +
    h^2 * (4.42 * L + 0.84 * (3 + 2.01 * √L)^2) + 0.02 + 0.055 * L

/-- Use the tangent to the square root at one to majorise the remainder
by an affine function of L. -/
private lemma tilt_bounds {h L : ℝ} (d T : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 0.05) (hL : 0 ≤ L) :
    L + d * T ≤ tiltExponent h d L T ∧
    tiltExponent h d L T ≤ L + d * T + (0.31 + 0.34 * L) := by
  let B := 4.42 * L + 0.84 * (3 + 2.01 * √L)^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hh' 2) hB
  have hm' := mul_nonneg (sq_nonneg h) hB
  unfold B at hm hm'
  unfold tiltExponent
  constructor
  · linarith only [hm', hL, sqrt_nonneg L]
  · linarith only [hm, hL, sq_nonneg (√L - 1), sq_sqrt hL]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L T D : Ω → ℝ} {h d : ℝ}
  (hh : 0 ≤ h) (hh' : h ≤ 0.05) (hd : 0.66 ≤ d)
  (hL : Integrable L μ) (hT : Integrable T μ) (hL₀ : ∀ᵐ v ∂μ, 0 ≤ L v)
  (hmean : (∫ v, L v ∂μ) ≤ 0.8)
  (htrace : (∫ v, L v + d * T v ∂μ) ≤ 0.8 - 0.6 * d)

include hh hh' hd hL hT hL₀ hmean htrace

/-- The two mean bounds control the average exponent, including directions
for which L exceeds five. -/
theorem integral_tiltExponent :
    Integrable (fun v => tiltExponent h d (L v) (T v)) μ ∧
    (∫ v, tiltExponent h d (L v) (T v) ∂μ) ≤ 1 := by
  let Z := fun v => tiltExponent h d (L v) (T v)
  let Y := fun v => L v + d * T v
  have hY : Integrable Y μ := hL.add (hT.const_mul d)
  have hZmeas : AEStronglyMeasurable Z μ := by
    have hLm := hL.aemeasurable
    have hTm := hT.aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    unfold Z tiltExponent
    fun_prop
  have hB : Integrable (fun v => 0.31 + 0.34 * L v) μ :=
    (integrable_const _).add (hL.const_mul _)
  have hdiff : Integrable (Z - Y) μ := by
    refine hB.mono_nonneg (hZmeas.sub hY.1) ?_ ?_
    · filter_upwards [hL₀] with v hv
      exact sub_nonneg.mpr (tilt_bounds d (T v) hh hh' hv).1
    · filter_upwards [hL₀] with v hv
      exact sub_le_iff_le_add'.mpr (tilt_bounds d (T v) hh hh' hv).2
  have hZ : Integrable Z μ := by simpa using hdiff.add hY
  refine ⟨hZ, (integral_mono_ae hZ (hY.add hB) ?_).trans ?_⟩
  · filter_upwards [hL₀] with v hv
    exact (tilt_bounds d (T v) hh hh' hv).2
  · rw [integral_add' hY hB, integral_add (integrable_const _) (hL.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    unfold Y
    linarith only [hmean, htrace, hd]

variable (hd' : d ≤ 0.75) (hT₀ : ∀ᵐ v ∂μ, -3 ≤ T v) (hD₀ : ∀ᵐ v ∂μ, 0 ≤ D v)
  (hdet : ∀ᵐ v ∂μ, L v ≤ 5 → exp (-(tiltExponent h d (L v) (T v))) ≤ D v)

include hd' hT₀ hD₀ hdet

/-- Average the normalised tilted determinant D. Its exponential lower
bound is only needed on directions with L ≤ 5. -/
theorem tilt_average (hD : Integrable D μ) : exp (-1) ≤ ∫ v, D v ∂μ := by
  obtain ⟨hZ, hz⟩ := integral_tiltExponent hh hh' hd hL hT hL₀ hmean htrace
  have ht := ((integrable_const (2 : ℝ)).sub hZ).const_mul (exp (-1))
  refine le_trans ?_ (integral_mono_ae ht hD ?_)
  · rw [integral_const_mul, integral_sub' (integrable_const _) hZ,
      integral_const, probReal_univ, one_smul]
    exact le_mul_of_one_le_right (exp_pos _).le (by linarith only [hz])
  · filter_upwards [hL₀, hT₀, hD₀, hdet] with v hl ht₀ h₀ hbound
    let Z := tiltExponent h d (L v) (T v)
    change exp (-1) * (2 - Z) ≤ D v
    by_cases hsmall : L v ≤ 5
    · refine le_trans ?_ (hbound hsmall)
      have he := mul_le_mul_of_nonneg_left (add_one_le_exp (1 - Z)) (exp_pos (-1)).le
      rw [← exp_add, show (-1 : ℝ) + (1 - Z) = -Z by ring] at he
      linarith only [he]
    · have hlarge : 2 ≤ Z := by
        refine le_trans ?_ (tilt_bounds d (T v) hh hh' hl).1
        linarith only [hsmall, hd', mul_le_mul_of_nonneg_left ht₀ (by linarith : 0 ≤ d)]
      exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hlarge)).trans h₀

/-- The same bound for a measurable nonnegative determinant, allowing an
infinite expectation. -/
theorem tilt_lintegral (hD : Measurable D) :
    ENNReal.ofReal (exp (-1)) ≤ ∫⁻ v, ENNReal.ofReal (D v) ∂μ := by
  by_cases hfin : (∫⁻ v, ENNReal.ofReal (D v) ∂μ) = ⊤
  · exact hfin.symm ▸ le_top
  · have hi := (lintegral_ofReal_ne_top_iff_integrable hD.aestronglyMeasurable hD₀).mp hfin
    rw [← ofReal_integral_eq_lintegral_ofReal hi hD₀]
    exact ENNReal.ofReal_le_ofReal
      (tilt_average hh hh' hd hL hT hL₀ hmean htrace hd' hT₀ hD₀ hdet hi)

end Tilt

section TiltedEstimate

open MeasureTheory ProbabilityTheory NLAlib Real Polynomial Finset
open scoped Matrix

local notation "E" => EuclideanSpace ℝ
variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s y k w d : ℝ}

/-- The determinant payoff restricted to the strict success event is
integrable in the direction. There the exponential factor is bounded
uniformly in both the matrix and the direction. -/
theorem direction_payoff (hn : 1 ≤ n) (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hs : 0 < s) (hy : 0 ≤ y) :
    let x := (√m+√n+s)^2
    let G := fun v : E (Fin n) => ∫ ω in below A s,
      sphericalWeight y (A ω) v * ((A ω)ᵀ * A ω).charpoly.eval x ∂μ
    Integrable G (directionLaw n) ∧ ∀ v, 0 ≤ G v := by
  intro x G
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let S := below A s
  let P := fun ω => ((A ω)ᵀ * A ω).charpoly.eval x
  let f := fun (v : E (Fin n)) (ω : Ω) => sphericalWeight y (A ω) v * P ω
  have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ fun i => (hsg i).aemeasurable
  have hS : NullMeasurableSet S μ := by
    simp only [S, below, singularValues_zero_eq_specNorm]
    exact nullMeasurableSet_lt (continuous_specNorm.measurable.comp_aemeasurable hA)
      aemeasurable_const
  have hP : Integrable P μ := (det_memLp hsg x).integrable (by norm_num)
  have hf : AEStronglyMeasurable (Function.uncurry f) ((directionLaw n).prod (μ.restrict S)) := by
    have hweight : Measurable (fun p : E (Fin n) × Matrix (Fin m) (Fin n) ℝ =>
        sphericalWeight y p.2 p.1) := by
      apply Continuous.measurable
      simp only [sphericalWeight, EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec, dotProduct]
      fun_prop
    have hmap : AEMeasurable (fun p : E (Fin n) × Ω => (p.1, A p.2))
        ((directionLaw n).prod (μ.restrict S)) :=
      measurable_fst.aemeasurable.prodMk hA.restrict.comp_snd
    exact ((hweight.comp_aemeasurable hmap).mul hP.aemeasurable.restrict.comp_snd).aestronglyMeasurable
  have hi : Integrable (Function.uncurry f) ((directionLaw n).prod (μ.restrict S)) := by
    have hm : Integrable P (μ.restrict S) := hP.integrableOn
    refine ((hm.norm.comp_snd (directionLaw n)).const_mul (exp (y*x/2))).mono' hf ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (directionLaw_unit (n := n)),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem₀ hS)] with p hv hω
    have hnorm := norm_toLp_mulVec_le (A p.2) p.1.ofLp
    rw [WithLp.toLp_ofLp, hv, mul_one, ← singularValues_zero_eq_specNorm] at hnorm
    have hx := pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans
      (le_of_lt (show singularValues (A p.2) 0 < √m + √n + s from hω))) 2
    change ‖sphericalWeight y (A p.2) p.1 * P p.2‖ ≤ _
    rw [sphericalWeight, norm_mul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hy) (by norm_num))) (norm_nonneg _)
  refine ⟨hi.integral_prod_left, fun v => integral_nonneg_of_ae ?_⟩
  filter_upwards [ae_restrict_mem₀ hS] with ω hω
  have hM := (posDef_sub_gram_iff (A ω) (by positivity : 0 < √m + √n + s)).mpr hω
  rw [Matrix.eval_charpoly]
  exact mul_nonneg (exp_pos _).le hM.det_pos.le

private lemma average_trace_sum (hn : 8000 ≤ n) (hm : 1 ≤ m) (hk : 0 < k) (hk' : k ≤ 1)
    (hkm : (m:ℝ)*k^2 = n) (hw : 0 < w) (hw' : w ≤ 1) (hy : y = k*w/(1+k*w))
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    let L := fun v => ∑ i, rowLoss μ (fun ω => A ω i) y v
    let T := fun v => (averageBlock μ A y k v).trace
    let ν := directionLaw n
    Integrable L ν ∧ Integrable T ν ∧ (∫ v, L v + d*T v ∂ν) ≤ 0.8 - 0.6*d := by
  intro L T ν
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let ℓ (i : Fin m) := rowLoss μ (fun ω => A ω i) y
  let C (i : Fin m) := clippedTrace μ (fun ω => A ω i) y k
  let f (i : Fin m) (v) := m * ℓ i v + d * C i v
  have hrow (i : Fin m) : Integrable (ℓ i) ν ∧ Integrable (C i) ν ∧
      (∫ v, f i v ∂ν) ≤ 0.8 - 0.6*d := by
    unfold f ℓ C
    rw [hy]
    exact tilt_trace hn hk hk' hkm hw hw' hd hd' (hiso i) (hsg i)
  have hT : T =ᵐ[ν] fun v => (∑ i, C i v) / m :=
    directionLaw_unit.mono fun _ hv => averageBlock_trace μ A y k hv
  have hsum : (fun v => L v + d * T v) =ᵐ[ν] fun v => (∑ i, f i v) / m := by
    filter_upwards [hT] with v hv
    rw [hv]
    unfold f
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_div,
      mul_div_assoc (m:ℝ), mul_div_cancel₀ _ (by positivity)]
    exact congrArg (L v + ·) (mul_div_assoc _ _ _).symm
  refine ⟨integrable_finsetSum _ (fun i _ => (hrow i).1),
    ((integrable_finsetSum _ fun i _ => (hrow i).2.1).div_const _).congr hT.symm, ?_⟩
  have hi (i) : Integrable (f i) ν :=
    ((hrow i).1.const_mul _).fun_add ((hrow i).2.1.const_mul _)
  rw [integral_congr_ae hsum, integral_div, integral_finsetSum _ fun i _ => hi i,
    div_le_iff₀ (by positivity)]
  exact (sum_le_sum (fun i _ => (hrow i).2.2)).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm])

/-- It suffices to prove the pointwise determinant estimate when the
sum of the row losses is at most five. The same d is used in every direction. -/
theorem tilted_estimate_of_pointwise (hn : 1 ≤ n) (hnm : n ≤ m)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hnear : NearRegime m n s) (hy : y ∈ radii m n) (hd : 0.66 ≤ d) (hd' : d ≤ 0.75)
    (hdet : let x := (√m+√n+s)^2
            let k := √((n:ℝ)/m)
            let h := ((√m + √n)/(√m * √n))^(2/3:ℝ)
            let q := (evolve m (X^n)).eval x
            let B := 1 - y/((1-y)*k)*sharpRatio m n x
            ∀ v : E (Fin n), ‖v‖ = 1 →
              let L := ∑ i, rowLoss μ (fun ω => A ω i) y v
              L ≤ 5 → exp (-(tiltExponent h d L (averageBlock μ A y k v).trace)) ≤
                ((1-y)^((m:ℝ)/2) * ∫ ω in below A s,
                  sphericalWeight y (A ω) v * ((A ω)ᵀ * A ω).charpoly.eval x ∂μ) / (q*B)) :
    TiltedEstimate μ A s y := by
  let x := (√m+√n+s)^2
  let k := √((n:ℝ)/m)
  let h := ((√m + √n)/(√m * √n))^(2/3:ℝ)
  let q := (evolve m (X^n)).eval x
  let w := y/((1-y)*k)
  let B := 1 - w * sharpRatio m n x
  let L := fun v => ∑ i, rowLoss μ (fun ω => A ω i) y v
  let T := fun v => (averageBlock μ A y k v).trace
  let G := fun v => ∫ ω in below A s,
    sphericalWeight y (A ω) v * ((A ω)ᵀ * A ω).charpoly.eval x ∂μ
  let D := fun v => ((1-y)^((m:ℝ)/2) * G v) / (q * B)
  let ν := directionLaw n
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm := hn.trans hnm
  obtain ⟨hy₀, hy₁, hw₀, hw'⟩ := radii_bounds hn hnm hnear hy
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1 := sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm))
  have hkm : (m:ℝ)*k^2 = n := by unfold k; rw [sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have hw : 0 < w := lt_of_lt_of_le (by norm_num) hw₀
  have hy' : 0 < 1-y := by linarith
  have he : y = k*w/(1+k*w) := by
    have hk₀ : k*w = y/(1-y) := by unfold w; field_simp
    rw [hk₀]
    field_simp
    ring
  obtain ⟨hL, hT, htrace⟩ := average_trace_sum hnear.columns hm hk hk' hkm hw hw' he
    hiso hsg (by linarith : 0 ≤ d) (by linarith)
  have hmean : (∫ v, L v ∂ν) ≤ 0.8 := by
    simpa only [zero_mul, add_zero, mul_zero, sub_zero] using
      (average_trace_sum hnear.columns hm hk hk' hkm hw hw' he hiso hsg le_rfl zero_le_one).2.2
  have hL₀ : ∀ᵐ v ∂ν, 0 ≤ L v := directionLaw_unit.mono fun v hv =>
    sum_nonneg fun i _ => (row_loss_bounds (hiso i) (hsg i) hy₀.le hy₁.le hv).1
  have hT₀ : ∀ᵐ v ∂ν, -3 ≤ T v := by
    filter_upwards [directionLaw_unit] with v hv
    unfold T
    rw [averageBlock_trace μ A y k hv, le_div_iff₀ (by positivity)]
    have ht := sum_le_sum (s := univ) fun i _ =>
      (show (-3:ℝ) ≤ clippedTrace μ (fun ω => A ω i) y k v from le_max_right _ _)
    simpa [sum_const, nsmul_eq_mul, mul_comm] using ht
  obtain ⟨hs, _, _, _, _, hh, hscale, _⟩ := hnear
  have hh₀ : 0 < h := by unfold h; positivity
  have hx : (√m+√n)^2 < x :=
    pow_lt_pow_left₀ (lt_add_of_pos_right _ hs) (by positivity) (by decide)
  have hq : 0 < q := evolve_X_pow_pos hn hnm le_rfl hx
  have hB : 0 < B := by
    have hl : w * sharpRatio m n x ≤ sharpRatio m n x :=
      mul_le_of_le_one_left (sharpRatio_bounds hnm hx.le).1 hw'
    change 0.60*h ≤ 1 - sharpRatio m n x at hscale
    unfold B
    linarith only [hscale, hh₀, hl]
  obtain ⟨hG, hg₀⟩ := direction_payoff hn hsg hs hy₀.le
  have hD : Integrable D ν := (hG.const_mul _).div_const _
  have hD₀ : ∀ᵐ v ∂ν, 0 ≤ D v := ae_of_all _ fun v => div_nonneg
    (mul_nonneg (rpow_nonneg hy'.le _) (hg₀ v)) (mul_pos hq hB).le
  have h := tilt_average hh₀.le hh.le hd hL hT hL₀ hmean htrace hd' hT₀ hD₀
    (directionLaw_unit.mono fun v hv => hdet v hv) hD
  unfold D at h
  rw [integral_div, integral_const_mul, le_div_iff₀ (mul_pos hq hB), ← mul_assoc] at h
  exact h

end TiltedEstimate

end SubGaussian.UpperTails
