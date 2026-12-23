import MainTheoremStatement
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NLAlib.ForMathlib.Analysis.Calculus.Deriv.Matrix
import SingularValueBounds.UnitUpper.Laguerre
import SingularValueBounds.Scalar.CauchySchwarz

/-! # The first crossing and the stopped determinant -/

namespace SubGaussian.UpperTails

section PositiveBarrier

open NLAlib
open scoped Matrix

/-- The strict success event is exactly positive definiteness of the barrier. -/
theorem posDef_sub_gram_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {t : ℝ} (ht : 0 < t) :
    (Matrix.scalar _ (t^2) - Aᵀ * A).PosDef ↔ singularValues A 0 < t := by
  have hs : Matrix.scalar (Fin n) (t^2) = t^2 • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Algebra.algebraMap_eq_smul_one (t^2)
  rw [hs, ← Matrix.conjTranspose_eq_transpose_of_trivial, singularValues_zero_eq_specNorm]
  have hq (w : Fin n → ℝ) : quadForm (t^2 • 1 - Aᴴ * A) w =
      (t * ‖WithLp.toLp 2 w‖)^2 - ‖WithLp.toLp 2 (A *ᵥ w)‖^2 := by
    rw [quadForm_sub_left, quadForm_smul_left, quadForm_one, quadForm_conjTranspose_mul_self,
      mul_pow]
    rfl
  constructor
  · intro h
    rcases isEmpty_or_nonempty (Fin n) with he | hn
    · rwa [Subsingleton.elim A 0, specNorm_zero]
    obtain ⟨w, hw, hAw⟩ := exists_norm_eq_one_and_norm_mulVec_eq_specNorm A
    have hw₀ : w ≠ 0 := by rintro rfl; simp at hw
    have hp := h.quadForm_pos hw₀
    rw [hq, hw, hAw, mul_one, sub_pos] at hp
    exact lt_of_pow_lt_pow_left₀ 2 ht.le hp
  · intro h
    rw [posDef_iff_quadForm_pos]
    refine ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (Matrix.isHermitian_conjTranspose_mul_self _), fun w hw => ?_⟩
    have hw₀ : 0 < ‖WithLp.toLp 2 w‖ := norm_pos_iff.mpr (by simpa using hw)
    rw [hq, sub_pos]
    exact pow_lt_pow_left₀ ((norm_toLp_mulVec_le A w).trans_lt
      (mul_lt_mul_of_pos_right h hw₀)) (norm_nonneg _) (by decide)

/-- A positive definite matrix is a positive semidefinite matrix with
nonzero determinant. Both tests are measurable. -/
theorem measurableSet_posDef (n : ℕ) (x : ℝ) :
    MeasurableSet {B : Matrix (Fin n) (Fin n) ℝ | (Matrix.scalar _ x - B).PosDef} := by
  have h : MeasurableSet {M : Matrix (Fin n) (Fin n) ℝ | M.PosDef} := by
    have he : {M : Matrix (Fin n) (Fin n) ℝ | M.PosDef} =
        {M | M.PosSemidef} ∩ {M | M.det ≠ 0} := by
      ext M
      exact ⟨fun hp => ⟨hp.posSemidef, hp.det_pos.ne'⟩,
        fun hp => hp.1.posDef_iff_det_ne_zero.mpr hp.2⟩
    rw [he]
    exact Matrix.isClosed_setOf_posSemidef.measurableSet.inter
      ((measurableSet_eq_fun measurable_id.matrix_det measurable_const).compl)
  exact h.preimage (measurable_const.sub measurable_id)

/-- A rank-one subtraction from a positive definite matrix preserves
positivity whenever the new determinant is positive. -/
theorem posDef_sub_row {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (v : Fin n → ℝ) (hd : 0 < (M - Matrix.vecMulVec v v).det) :
    (M - Matrix.vecMulVec v v).PosDef := by
  let y := M⁻¹ *ᵥ v
  have hy : M *ᵥ y = v := by
    unfold y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
      Matrix.one_mulVec]
  have hcoef : 0 < 1 - v ⬝ᵥ y := by
    have hfactor : M - Matrix.vecMulVec v v = M * (1 + Matrix.vecMulVec y (-v)) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, hy, Matrix.vecMulVec_neg,
        sub_eq_add_neg]
    rw [hfactor, Matrix.det_mul, Matrix.vecMulVec_eq Unit,
      Matrix.det_one_add_replicateCol_mul_replicateRow, neg_dotProduct, ← sub_eq_add_neg] at hd
    exact pos_of_mul_pos_right hd hM.det_pos.le
  suffices h : (M - Matrix.vecMulVec v v).PosSemidef from
    h.posDef_iff_det_ne_zero.mpr hd.ne'
  have hv : (Matrix.vecMulVec v v).IsHermitian := by
    simp [Matrix.IsHermitian]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hM.isHermitian.sub hv) fun w => ?_
  have hsym : Mᵀ = M := by simpa using hM.isHermitian.eq
  have hcross : y ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hy]
  have hsq := hM.posSemidef.dotProduct_mulVec_nonneg (w - (v ⬝ᵥ w) • y)
  rw [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, hy, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    hcross, dotProduct_comm w v, dotProduct_comm y v] at hsq
  rw [star_trivial, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_comm w v]
  simp only [smul_eq_mul] at hsq ⊢
  linarith only [hsq, mul_nonneg (sq_nonneg (v ⬝ᵥ w)) hcoef.le]

end PositiveBarrier

section Ratio

open Polynomial

noncomputable section

/-- The polynomial at `x - z`, viewed as a formal power series in `z`. -/
def reflected (p : Polynomial ℝ) (x : ℝ) : PowerSeries ℝ :=
  p.comp (C x - X)

/-- A nonnegative coefficient expansion of `q(x - z) / p(x - z)`.
The product identity avoids any convergence assumption. -/
def PositiveRatio (p q : Polynomial ℝ) (x : ℝ) : Prop :=
  ∃ g : PowerSeries ℝ, (∀ n, 0 ≤ PowerSeries.coeff n g) ∧ reflected p x * g = reflected q x

/-- Averaging over one additional isotropic row acts by `1 - ∂`. -/
def rowStep (p : Polynomial ℝ) : Polynomial ℝ := p - p.derivative

@[simp] theorem constantCoeff_reflected (p : Polynomial ℝ) (x : ℝ) :
    PowerSeries.constantCoeff (reflected p x) = p.eval x := by
  simp [reflected, coeff_zero_eq_eval_zero, eval_comp]

private lemma reflected_step (p : Polynomial ℝ) (x : ℝ) :
    reflected (rowStep p) x = reflected p x + PowerSeries.derivative ℝ (reflected p x) := by
  unfold rowStep reflected
  rw [sub_comp, coe_sub, PowerSeries.derivative_coe, derivative_comp]
  simp [sub_eq_add_neg]

private lemma inverse_coeff_nonneg {f : PowerSeries ℝ}
    (hf : 0 < PowerSeries.constantCoeff f)
    (hc : ∀ i ≠ 0, PowerSeries.coeff i f ≤ 0) (n : ℕ) :
    0 ≤ PowerSeries.coeff n f⁻¹ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [PowerSeries.coeff_inv]
    split
    · exact (inv_pos.mpr hf).le
    · refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_pos.mpr hf).le)
        (Finset.sum_nonpos fun ij hij => ?_)
      rw [Finset.mem_antidiagonal] at hij
      split
      · rename_i hj
        exact mul_nonpos_of_nonpos_of_nonneg (hc _ (by omega)) (ih _ hj)
      · exact le_rfl

variable {p q : Polynomial ℝ} {x : ℝ}

private lemma ratio_constant {g : PowerSeries ℝ} (hp : 0 < p.eval x)
    (hg : reflected p x * g = reflected q x) :
    q.eval x / p.eval x = PowerSeries.constantCoeff g := by
  have h := congrArg PowerSeries.constantCoeff hg
  rw [map_mul, constantCoeff_reflected, constantCoeff_reflected] at h
  rw [div_eq_iff hp.ne', mul_comm]
  exact h.symm

/-- If g and r are the reflected ratios q/p and p'/p, the updated ratio is
`g + (dg/dz) / (1 - r)`. Its correction has nonnegative coefficients. -/
private lemma step_ratio (hq : PositiveRatio p q x) (hd : PositiveRatio p p.derivative x)
    (hp : 0 < p.eval x) (hp' : 0 < (rowStep p).eval x) :
    PositiveRatio (rowStep p) (rowStep q) x ∧
    q.eval x / p.eval x ≤ (rowStep q).eval x / (rowStep p).eval x := by
  obtain ⟨g, hgn, hg⟩ := hq
  obtain ⟨r, hrn, hr⟩ := hd
  have hfactor : reflected (rowStep p) x = reflected p x * (1 - r) := by
    rw [mul_sub, mul_one, hr]
    unfold rowStep reflected
    rw [sub_comp, coe_sub]
  have h₀ : 0 < PowerSeries.constantCoeff (1 - r) := by
    rw [map_sub, map_one, ← ratio_constant hp hr, sub_pos, div_lt_one hp]
    simpa only [rowStep, eval_sub, sub_pos] using hp'
  let u := PowerSeries.derivative ℝ g * (1 - r)⁻¹
  have hu : ∀ n, 0 ≤ PowerSeries.coeff n u := by
    intro n
    unfold u
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun ij _ => mul_nonneg ?_ (inverse_coeff_nonneg h₀ ?_ _)
    · rw [PowerSeries.coeff_derivative]
      exact mul_nonneg (hgn _) (by positivity)
    · intro i hi
      rw [map_sub, PowerSeries.coeff_one, if_neg hi]
      exact sub_nonpos.mpr (hrn _)
  have hnew : reflected (rowStep p) x * (g + u) = reflected (rowStep q) x := by
    have hprod : reflected (rowStep p) x * u = reflected p x * PowerSeries.derivative ℝ g := by
      unfold u
      rw [hfactor, mul_mul_mul_comm, PowerSeries.mul_inv_cancel _ h₀.ne', mul_one]
    rw [mul_add, hprod, reflected_step, reflected_step, ← hg,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨⟨g + u, fun n => by rw [map_add]; exact add_nonneg (hgn n) (hu n), hnew⟩, ?_⟩
  rw [ratio_constant hp hg, ratio_constant hp' hnew, map_add]
  exact le_add_of_nonneg_right (by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hu 0)

theorem PositiveRatio.step (hq : PositiveRatio p q x) (hd : PositiveRatio p p.derivative x)
    (hp : 0 < p.eval x) (hp' : 0 < (rowStep p).eval x) :
    PositiveRatio (rowStep p) (rowStep q) x ∧
    PositiveRatio (rowStep p) (rowStep p).derivative x ∧
    q.eval x / p.eval x ≤ (rowStep q).eval x / (rowStep p).eval x := by
  obtain ⟨hq', hle⟩ := step_ratio hq hd hp hp'
  refine ⟨hq', ?_, hle⟩
  simpa only [rowStep, map_sub] using (step_ratio hd hd hp hp').1

/-- Successive applications of the row operator preserve both expansions
and increase the ratio at x as long as the denominators remain positive. -/
theorem PositiveRatio.iterate (hq : PositiveRatio p q x) (hd : PositiveRatio p p.derivative x)
    {k : ℕ} (hp : ∀ i ≤ k, 0 < (rowStep^[i] p).eval x) :
    PositiveRatio (rowStep^[k] p) (rowStep^[k] q) x ∧
    PositiveRatio (rowStep^[k] p) (rowStep^[k] p).derivative x ∧
    ∀ j ≤ k, (rowStep^[j] q).eval x / (rowStep^[j] p).eval x ≤
      (rowStep^[k] q).eval x / (rowStep^[k] p).eval x := by
  induction k with
  | zero => exact ⟨hq, hd, fun j hj => by rw [Nat.eq_zero_of_le_zero hj]⟩
  | succ k ih =>
    obtain ⟨hqk, hdk, hle⟩ := ih (fun i hi => hp i (Nat.le_succ_of_le hi))
    have hnext := hp (k+1) le_rfl
    rw [Function.iterate_succ_apply'] at hnext
    obtain ⟨hq', hd', hstep⟩ := hqk.step hdk (hp k (Nat.le_succ _)) hnext
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨hq', hd', fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl | hlt
    · simp only [Function.iterate_succ_apply', le_refl]
    · exact (hle j (Nat.le_of_lt_succ hlt)).trans hstep

theorem PositiveRatio.iterate_le (hq : PositiveRatio p q x) (hd : PositiveRatio p p.derivative x)
    {k : ℕ} (hp : ∀ i ≤ k, 0 < (rowStep^[i] p).eval x) (j : ℕ) (hj : j ≤ k) :
    (rowStep^[j] q).eval x / (rowStep^[j] p).eval x ≤
      (rowStep^[k] q).eval x / (rowStep^[k] p).eval x :=
  (hq.iterate hd hp).2.2 j hj

end

end Ratio

section DetStep

open MeasureTheory Polynomial
open scoped Matrix

variable {n : ℕ}

noncomputable def rowGram (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec v v

/-- Multiplication by the adjugate reduces this to the characteristic
polynomial of a rank-one matrix over an integral domain. -/
lemma det_sub_rank_one {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix (Fin n) (Fin n) R) (hM : M.det ≠ 0) (u v : Fin n → R) :
    (M - Matrix.vecMulVec u v).det = M.det - v ⬝ᵥ M.adjugate *ᵥ u := by
  cases n with
  | zero => simp [dotProduct]
  | succ n =>
    have h := Matrix.det_mul M.adjugate (M - Matrix.vecMulVec u v)
    rw [Matrix.mul_sub, Matrix.adjugate_mul, Matrix.mul_vecMulVec,
      Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply, ← Matrix.eval_charpoly,
      Matrix.charpoly_vecMulVec, Matrix.det_adjugate, Fintype.card_fin, Nat.add_sub_cancel,
      eval_sub, eval_pow, eval_smul, eval_pow, eval_X, smul_eq_mul, dotProduct_comm,
      pow_succ] at h
    apply mul_left_cancel₀ (pow_ne_zero n hM)
    rw [← h]
    ring

theorem charpoly_outer {K : Type*} [CommRing K] [IsDomain K]
    (B : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) :
    (B + Matrix.vecMulVec u v).charpoly =
      B.charpoly - ∑ i, ∑ j, (v i * u j) • B.charmatrix.adjugate i j := by
  have hcm : (B + Matrix.vecMulVec u v).charmatrix =
      B.charmatrix - Matrix.vecMulVec (C ∘ u) (C ∘ v) := by
    ext i j : 2
    simp only [Matrix.charmatrix_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Function.comp_apply, C_add, C_mul, sub_add_eq_sub_sub]
  rw [Matrix.charpoly, hcm, det_sub_rank_one _ B.charpoly_monic.ne_zero, Matrix.charpoly]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Function.comp_apply, smul_eq_C_mul,
    C_mul, mul_comm, mul_left_comm]

/-- The rank-one update is quadratic in the entries of the new row. -/
theorem charpoly_rowGram (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (B + rowGram v).charpoly =
      B.charpoly - ∑ i, ∑ j, (v i * v j) • B.charmatrix.adjugate i j :=
  charpoly_outer B v v

/-- Jacobi's formula applied to the matrix pencil xI − B. -/
theorem derivative_charpoly (B : Matrix (Fin n) (Fin n) ℝ) :
    derivative B.charpoly = B.charmatrix.adjugate.trace := by
  apply Polynomial.funext
  intro x
  have hd := B.charpoly.hasDerivAt x
  simp_rw [Matrix.eval_charpoly] at hd
  have hj := Matrix.hasDerivAt_det (A := fun t : ℝ => Matrix.scalar (Fin n) t - B)
    (A' := 1) (t := x) (by
      intro i j
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · simpa [hij] using (hasDerivAt_id' x).sub_const (B i j)
      · simpa [hij] using hasDerivAt_const x (-(B i j)))
  rw [Matrix.mul_one] at hj
  rw [hd.unique hj]
  have he : (evalRingHom x).mapMatrix B.charmatrix = Matrix.scalar (Fin n) x - B := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [← he, ← RingHom.map_adjugate]
  simp only [Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    ← coe_evalRingHom, map_sum]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → ℝ}

/-- Isotropy replaces the quadratic form in a new row by its trace.
This holds after applying any real linear functional on polynomials. -/
theorem row_linear_expectation (ha : NLAlib.IsIsotropic a μ)
    (B : Matrix (Fin n) (Fin n) ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) :
    Integrable (fun ω => L (B + rowGram (a ω)).charpoly) μ ∧
    (∫ ω, L (B + rowGram (a ω)).charpoly ∂μ) = L (B.charpoly - derivative B.charpoly) := by
  let D := B.charmatrix.adjugate.map L
  have hrow (v : Fin n → ℝ) :
      L (B + rowGram v).charpoly = L B.charpoly - NLAlib.quadForm D v := by
    rw [charpoly_rowGram]
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, NLAlib.quadForm, star_trivial,
      dotProduct, Matrix.mulVec, D, Matrix.map_apply, Finset.mul_sum, mul_assoc,
      mul_comm]
  simp_rw [hrow]
  refine ⟨(integrable_const _).sub (ha.integrable_quadForm D), ?_⟩
  rw [integral_sub (integrable_const _) (ha.integrable_quadForm D), integral_const,
    probReal_univ, one_smul, ha.integral_quadForm, derivative_charpoly, map_sub]
  simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]

/-- Exposing a single row in the conditional characteristic polynomial. -/
theorem row_expectation (ha : NLAlib.IsIsotropic a μ)
    (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x : ℝ) :
    Integrable (fun ω => (evolve k (B + rowGram (a ω)).charpoly).eval x) μ ∧
    (∫ ω, (evolve k (B + rowGram (a ω)).charpoly).eval x ∂μ) =
      (evolve (k + 1) B.charpoly).eval x := by
  let L : ℝ[X] →ₗ[ℝ] ℝ := (aeval x).toLinearMap.comp
    ((LinearMap.id - derivative : Module.End ℝ ℝ[X]) ^ k)
  have hL (p : ℝ[X]) : L p = (evolve k p).eval x := by
    unfold L
    rw [LinearMap.comp_apply, Module.End.pow_apply]
    rfl
  have h := row_linear_expectation ha B L
  simp_rw [hL] at h
  exact h

end DetStep

section Resolvent

open Matrix PowerSeries

noncomputable section

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {x : ℝ}

/-- The Taylor series of (M - z I)⁻¹. -/
private def resolventSeries (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (PowerSeries ℝ) :=
  Matrix.of fun i j => PowerSeries.mk fun k => (M⁻¹ ^ (k+1)) i j

private lemma inverse_series {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (M.map PowerSeries.C - (PowerSeries.X : PowerSeries ℝ) • 1) * resolventSeries M = 1 := by
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have hu := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  ext i j k
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum]
  simp only [Matrix.map_apply, coeff_C_mul, resolventSeries, Matrix.of_apply, coeff_mk]
  rw [← Matrix.mul_apply, pow_succ', ← Matrix.mul_assoc, hu, Matrix.one_mul]
  cases k with
  | zero =>
    simp [Matrix.one_apply, apply_ite (PowerSeries.coeff 0)]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_mk, sub_self]
    simp [Matrix.one_apply, apply_ite (PowerSeries.coeff (k+1))]

private def shiftHom (x : ℝ) : Polynomial ℝ →+* PowerSeries ℝ :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.compRingHom (Polynomial.C x - Polynomial.X))

private lemma shifted_charmatrix (B : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    (shiftHom x).mapMatrix B.charmatrix =
      (Matrix.scalar _ x - B).map PowerSeries.C - (PowerSeries.X : PowerSeries ℝ) • 1 := by
  ext i j k
  by_cases h : i = j
  · subst j
    simp [shiftHom, Matrix.charmatrix, Matrix.scalar_apply, sub_right_comm]
  · simp [shiftHom, Matrix.charmatrix, Matrix.scalar_apply, h]

private lemma reflected_adjugate (h : (Matrix.scalar _ x - B).PosDef) (i j : Fin n) :
    reflected B.charpoly x * resolventSeries (Matrix.scalar _ x - B) i j =
      reflected (B.charmatrix.adjugate i j) x := by
  let N := (shiftHom x).mapMatrix B.charmatrix
  have he : N * resolventSeries (Matrix.scalar _ x - B) = 1 := by
    unfold N
    rw [shifted_charmatrix, inverse_series h]
  have hid : N.det • resolventSeries (Matrix.scalar _ x - B) = N.adjugate := by
    have hi := congrArg (N.adjugate * ·) he
    rwa [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one] at hi
  unfold N at hid
  rw [← RingHom.map_det, ← RingHom.map_adjugate] at hid
  exact congrArg (fun D => D i j) hid

theorem resolvent_trace_ratio (h : (Matrix.scalar _ x - B).PosDef) :
    PositiveRatio B.charpoly B.charmatrix.adjugate.trace x := by
  refine ⟨∑ i, resolventSeries (Matrix.scalar _ x - B) i i, ?_, ?_⟩
  · intro k
    rw [map_sum]
    simp only [resolventSeries, of_apply, coeff_mk]
    exact Finset.sum_nonneg fun i _ => (h.inv.posSemidef.pow (k+1)).diag_nonneg
  · rw [Finset.mul_sum]
    change _ = shiftHom x (∑ i, B.charmatrix.adjugate i i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => reflected_adjugate h i i

theorem resolvent_row_ratio (h : (Matrix.scalar _ x - B).PosDef) (v : Fin n → ℝ) :
    PositiveRatio B.charpoly
      (∑ i, ∑ j, (v i * v j) • B.charmatrix.adjugate i j) x := by
  refine ⟨∑ i, ∑ j, C (v i * v j) * resolventSeries (Matrix.scalar _ x - B) i j, ?_, ?_⟩
  · intro k
    simp only [map_sum, coeff_C_mul, resolventSeries, of_apply, coeff_mk]
    have ht := (h.inv.posSemidef.pow (k+1)).dotProduct_mulVec_nonneg v
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at ht
    simpa only [mul_comm, mul_left_comm, mul_assoc] using ht
  · change _ = shiftHom x _
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, reflected_adjugate h, ← Polynomial.C_mul', map_mul (shiftHom x)]
    have he (a : ℝ) : shiftHom x (Polynomial.C a) = C a := by simp [shiftHom]
    rw [he]
    rfl

end

end Resolvent

section Crossing

open Polynomial

variable {n k : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {x : ℝ}

/-- When k rows are still to be averaged, we retain all k+1 signs.
This replaces root tracking for the isotropic stopping argument. -/
def survives (x : ℝ) (k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (Matrix.scalar _ x - B).PosDef ∧ ∀ j ≤ k, 0 < (evolve j B.charpoly).eval x

lemma evolve_sub (k : ℕ) (p q : Polynomial ℝ) :
    evolve k (p - q) = evolve k p - evolve k q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evolve_succ, ih, map_sub, evolve_succ, evolve_succ]; abel

/-- The relative loss due to a rank-one update increases with the number
of rows still to average. A positive value at k therefore gives all earlier
signs, including positivity of the unaveraged determinant. -/
theorem earlier_signs (h : survives x (k+1) B) (v : Fin n → ℝ)
    (hp : 0 < (evolve k (B + rowGram v).charpoly).eval x) :
    ∀ j ≤ k, 0 < (evolve j (B + rowGram v).charpoly).eval x := by
  let q := ∑ i, ∑ j, (v i * v j) • B.charmatrix.adjugate i j
  have hq : PositiveRatio B.charpoly q x := resolvent_row_ratio h.1 v
  have hd : PositiveRatio B.charpoly (derivative B.charpoly) x := by
    rw [derivative_charpoly]
    exact resolvent_trace_ratio h.1
  have hpos : ∀ j ≤ k, 0 < (evolve j B.charpoly).eval x :=
    fun j hj => h.2 j (Nat.le_succ_of_le hj)
  rw [charpoly_rowGram, evolve_sub, eval_sub] at hp
  have hk : (evolve k q).eval x / (evolve k B.charpoly).eval x < 1 :=
    (div_lt_one (hpos k le_rfl)).mpr (sub_pos.mp hp)
  intro j hj
  have hle : (evolve j q).eval x / (evolve j B.charpoly).eval x ≤
      (evolve k q).eval x / (evolve k B.charpoly).eval x :=
    hq.iterate_le hd (k := k) hpos j hj
  rw [charpoly_rowGram, evolve_sub, eval_sub]
  exact sub_pos.mpr ((div_lt_one (hpos j hj)).mp (hle.trans_lt hk))

theorem initial_survives {m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hx : (√m + √n)^2 ≤ x) : survives x m (0 : Matrix (Fin n) (Fin n) ℝ) := by
  constructor
  · rw [sub_zero, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.one.smul (lt_of_lt_of_le (by positivity) hx)
  · intro j hj
    rw [Matrix.charpoly_zero, Fintype.card_fin]
    exact (evolve_X_pow_bounds hn hnm hj hx).1

end Crossing

section DetMeasurable

open MeasureTheory Polynomial
open scoped Matrix

variable {Ω : Type*} {m n : ℕ}

private lemma sum_mem {ι : Type*} [Fintype ι] (R : Subalgebra ℝ (Ω → ℝ)) {f : ι → Ω → ℝ}
    (hf : ∀ i, f i ∈ R) : (fun ω => ∑ i, f i ω) ∈ R := by
  simpa only [Finset.sum_fn] using R.sum_mem (t := Finset.univ) (fun i _ => hf i)

/-- Every linear functional of the characteristic polynomial is a polynomial
in the entries. Use this both for measurability and for finite moments. -/
private lemma charpoly_mem (R : Subalgebra ℝ (Ω → ℝ)) {B : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, (fun ω => B ω i j) ∈ R) (L : ℝ[X] →ₗ[ℝ] ℝ) :
    (fun ω => L (B ω).charpoly) ∈ R := by
  have hprod (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (L : ℝ[X] →ₗ[ℝ] ℝ) :
      (fun ω => L (∏ i ∈ s, (B ω).charmatrix (σ i) i)) ∈ R := by
    induction s using Finset.induction_on generalizing L with
    | empty =>
      simp only [Finset.prod_empty]
      exact R.algebraMap_mem (L 1)
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Matrix.charmatrix_apply, sub_mul, C_mul', map_sub,
        map_smul, smul_eq_mul]
      exact R.sub_mem (ih (L.comp (LinearMap.mul ℝ _ (Matrix.diagonal (fun _ => X) (σ i) i))))
        (R.mul_mem (hB (σ i) i) (ih L))
  simp only [Matrix.charpoly, Matrix.det_apply', map_sum]
  apply sum_mem R
  intro σ
  exact hprod σ Finset.univ (L.comp (LinearMap.mul ℝ _ (Equiv.Perm.sign σ : ℤ)))

private lemma evolve_eval_mem (R : Subalgebra ℝ (Ω → ℝ)) {B : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, (fun ω => B ω i j) ∈ R) (k : ℕ) (x : ℝ) :
    (fun ω => (evolve k (B ω).charpoly).eval x) ∈ R := by
  let L : ℝ[X] →ₗ[ℝ] ℝ := (aeval x).toLinearMap.comp
    ((LinearMap.id - derivative : Module.End ℝ ℝ[X]) ^ k)
  have hL (p : ℝ[X]) : L p = (evolve k p).eval x := by
    unfold L
    rw [LinearMap.comp_apply, Module.End.pow_apply]
    rfl
  simp_rw [← hL]
  exact charpoly_mem R hB L

/-- The conditional polynomial at a fixed threshold is measurable in the
Gram matrix formed from the rows exposed so far. -/
theorem measurable_evolve_eval (n k : ℕ) (x : ℝ) :
    Measurable (fun B : Matrix (Fin n) (Fin n) ℝ => (evolve k B.charpoly).eval x) := by
  let R : Subalgebra ℝ (Matrix (Fin n) (Fin n) ℝ → ℝ) :=
    { carrier := {f | Measurable f}
      algebraMap_mem' := fun _ => measurable_const
      add_mem' := fun hf hg => Measurable.add hf hg
      mul_mem' := fun hf hg => Measurable.mul hf hg }
  exact evolve_eval_mem R (B := id) (fun i j => Matrix.measurable_apply i j) k x

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Hölder's inequality with exponents 2p and 2p closes the space of
random variables with all finite moments under multiplication. -/
def moments (μ : Measure Ω) [IsProbabilityMeasure μ] : Subalgebra ℝ (Ω → ℝ) where
  carrier := {f | ∀ p : NNReal, MemLp f p μ}
  algebraMap_mem' r _ := memLp_const r
  add_mem' hf hg p := (hf p).add (hg p)
  mul_mem' hf hg p := by
    have : ENNReal.HolderTriple ↑(2 * p) ↑(2 * p) ↑p := ⟨by
      rw [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.mul_inv (by simp) (by simp),
        ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
    exact (hg (2 * p)).mul (hf (2 * p))

theorem evolve_det_memLp {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ) (k : ℕ) (x : ℝ) :
    MemLp (fun ω => (evolve k ((A ω)ᵀ * A ω).charpoly).eval x) 2 μ := by
  have hentry (i : Fin m) (j : Fin n) : (fun ω => A ω i j) ∈ moments μ :=
    fun p => (hsg i).memLp_apply j p
  have hgram (j k : Fin n) : (fun ω => ((A ω)ᵀ * A ω) j k) ∈ moments μ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact sum_mem _ fun i => (moments μ).mul_mem (hentry i j) (hentry i k)
  have h := evolve_eval_mem (moments μ) (B := fun ω => (A ω)ᵀ * A ω) hgram k x
  rw [← ENNReal.coe_ofNat 2]
  exact h 2

theorem det_memLp {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ) (x : ℝ) :
    MemLp (fun ω => ((A ω)ᵀ * A ω).charpoly.eval x) 2 μ :=
  evolve_det_memLp hsg 0 x

end DetMeasurable

section Iterate

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Separate a new independent summand from the sum already observed. -/
lemma lintegral_indep_add {M : Type*} [MeasurableSpace M] [AddMonoid M]
    [MeasurableAdd₂ M] {X Y : Ω → M} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hi : IndepFun X Y μ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (X ω + Y ω) ∂μ) = ∫⁻ ω, ∫⁻ ω', f (X ω + Y ω') ∂μ ∂μ := by
  have hm : Measurable (fun x => ∫⁻ y, f (x + y) ∂μ.map Y) :=
    (hf.comp measurable_add).lintegral_prod_right'
  calc
    _ = ∫⁻ z, f z ∂μ.map (X + Y) := (lintegral_map' hf.aemeasurable (hX.add hY)).symm
    _ = ∫⁻ x, ∫⁻ y, f (x + y) ∂μ.map Y ∂μ.map X := by
      rw [hi.map_add_eq_map_conv_map₀ hX hY, Measure.lintegral_conv hf]
    _ = _ := by
      rw [lintegral_map' hm.aemeasurable hX]
      exact lintegral_congr fun ω =>
        lintegral_map' (hf.comp (measurable_const.add measurable_id)).aemeasurable hY

/-- Iterate a one-row expectation inequality from the zero matrix to the
full Gram matrix. All payoffs are nonnegative, so integrability is unnecessary. -/
theorem iterate_rows {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hi : iIndepFun (fun i ω => A ω i) μ)
    (hmeas : ∀ i, AEMeasurable (fun ω => A ω i) μ)
    (payoff : ℕ → Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞)
    (hpay : ∀ k, Measurable (payoff k))
    (hstep : ∀ (i : Fin m) (k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      payoff (k + 1) B ≤ ∫⁻ ω, payoff k (B + Matrix.vecMulVec (A ω i) (A ω i)) ∂μ) :
    payoff m 0 ≤ ∫⁻ ω, payoff 0 ((A ω)ᵀ * A ω) ∂μ := by
  let R := fun i (ω : Ω) => Matrix.vecMulVec (A ω i) (A ω i)
  have houter : Measurable (fun a : Fin n → ℝ => Matrix.vecMulVec a a) :=
    Matrix.measurable_iff.mpr fun j k => (measurable_pi_apply j).mul (measurable_pi_apply k)
  have hR : ∀ i, AEMeasurable (R i) μ := fun i => houter.comp_aemeasurable (hmeas i)
  have hind : iIndepFun R μ := hi.comp (fun _ a => Matrix.vecMulVec a a) (fun _ => houter)
  have h : ∀ (s : Finset (Fin m)) (k : ℕ),
      payoff (k + s.card) 0 ≤ ∫⁻ ω, payoff k ((∑ i ∈ s, R i) ω) ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi' ih =>
      intro k
      have hsum : AEMeasurable (∑ j ∈ s, R j) μ :=
        Finset.aemeasurable_sum _ fun j _ => hR j
      have hsep := hind.indepFun_finsetSum_of_notMem₀ hR hi'
      rw [Finset.card_insert_of_notMem hi', ← Nat.add_assoc k s.card 1,
        Nat.add_right_comm k s.card 1, Finset.sum_insert hi', add_comm (R i)]
      refine (ih (k + 1)).trans ?_
      simp only [Pi.add_apply]
      rw [lintegral_indep_add hsum (hR i) hsep (hpay k)]
      exact lintegral_mono fun ω => hstep i k _
  have hgram : ∀ ω, (∑ i, R i) ω = (A ω)ᵀ * A ω := by
    intro ω
    ext j k
    simp [R, Finset.sum_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMulVec]
  simpa only [hgram, Finset.card_univ, Fintype.card_fin, zero_add] using h Finset.univ 0

end Iterate

section NearEdge

/-- The Jensen lower bound in the near-edge argument, with `z = √X`. -/
noncomputable def nearBound (z : ℝ) : ℝ :=
  let l : ℝ := 12 / 5
  0.215 * Real.exp (-1 - z ^ 3 / 3) *
    (0.96 * z * l * Real.exp (0.6 * z ^ 2 - l ^ 3 / (4 * 5.25)) +
      0.85 * l ^ 2 / 2 * Real.exp (0.8 * z ^ 2 - 2 * l ^ 3 / (5 * 5.25)))

/-- Use the same tangent at `-log 4` for both exponentials. -/
private lemma quarter_tangent (x : ℝ) : (x + 2.386) / 4 ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x + Real.log 4)
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.log_four_eq] at h
  linarith only [h, Real.log_two_gt_d9]

theorem near_comparison {z : ℝ} (hz : 0 < z) (hz' : z ^ 2 ≤ 8 / 5) :
    (z ^ 4 / 8) ^ 3 < (1.85 * z) ^ 2 * (nearBound z) ^ 4 := by
  have hT : z ≤ 1.265 := by nlinarith only [hz']
  have hc := mul_le_mul_of_nonneg_right hT (sq_nonneg z)
  let l : ℝ := 12 / 5
  have h₁ : 0.199 * z ≤ Real.exp ((-1 - z ^ 3 / 3) + (0.6 * z ^ 2 - l ^ 3 / (4 * 5.25))) := by
    refine le_trans ?_ (quarter_tangent _)
    unfold l
    linarith only [hT, hc, sq_nonneg (z - 1.265)]
  have h₂ : 0.146 * z ^ 2 ≤ Real.exp ((-1 - z ^ 3 / 3) +
      (0.8 * z ^ 2 - 2 * l ^ 3 / (5 * 5.25))) := by
    refine le_trans ?_ (quarter_tangent _)
    unfold l
    linarith only [hz', hc]
  have hB : 0.175 * z ^ 2 ≤ nearBound z := by
    rw [Real.exp_add] at h₁ h₂
    unfold l at h₁ h₂
    unfold nearBound
    linarith only [mul_le_mul_of_nonneg_left h₁ hz.le, h₂, sq_nonneg z]
  calc
    _ = z ^ 2 / 512 * z ^ 10 := by ring
    _ < (1.85 ^ 2 * 0.175 ^ 4) * z ^ 10 :=
      mul_lt_mul_of_pos_right (by linarith only [hz']) (by positivity)
    _ = (1.85 * z) ^ 2 * (0.175 * z ^ 2) ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB 4) (sq_nonneg _)

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  {S : Set Ω} {P : Ω → ℝ}

/-- Two applications of Cauchy–Schwarz on the restricted measure.
The positive part handles possible negative values of the determinant. -/
theorem sqrt_integral_fourth_le (hP : MemLp P 2 μ) :
    (∫ ω in S, √(P ω) ∂μ) ^ 4 ≤ (μ.real S) ^ 3 * (∫ ω, P ω ^ 2 ∂μ) := by
  have hr : MemLp (fun ω => √(P ω)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      hP.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).2
    simp only [Real.sq_sqrt']
    exact hP.pos_part.integrable (by norm_num)
  have cs {f : Ω → ℝ} (hf : MemLp f 2 μ) :
      (∫ ω in S, f ω ∂μ) ^ 2 ≤ μ.real S * (∫ ω in S, f ω ^ 2 ∂μ) := by
    simpa only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] using
      SingularValueBounds.integral_mul_sq_le (memLp_const (1 : ℝ)) (hf.restrict S)
  have h₁ := cs hr
  simp only [Real.sq_sqrt'] at h₁
  have h₂ : (∫ ω in S, max (P ω) 0 ^ 2 ∂μ) ≤ ∫ ω, P ω ^ 2 ∂μ := by
    refine (setIntegral_le_integral hP.pos_part.integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _)).trans ?_
    refine integral_mono hP.pos_part.integrable_sq hP.integrable_sq fun ω => ?_
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  calc
    _ = ((∫ ω in S, √(P ω) ∂μ) ^ 2) ^ 2 := by ring
    _ ≤ (μ.real S * (∫ ω in S, max (P ω) 0 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ ≤ μ.real S ^ 2 * (μ.real S * (∫ ω, P ω ^ 2 ∂μ)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ((cs hP.pos_part).trans
        (mul_le_mul_of_nonneg_left h₂ measureReal_nonneg)) (sq_nonneg _)
    _ = _ := by ring

/-- Convert the first and second moment estimates into a lower bound
for the probability of the strict complementary event. -/
theorem near_probability (hP : MemLp P 2 μ) {h z : ℝ}
    (hh : 0 < h) (hz : 0 < z) (hz' : z ^ 2 ≤ 8 / 5)
    (hsecond : (1.85 * h * z) ^ 2 * (∫ ω, P ω ^ 2 ∂μ) ≤ 1)
    (hfirst : h * (nearBound z) ^ 4 ≤ (∫ ω in S, √(P ω) ∂μ) ^ 4) :
    h * z ^ 4 / 8 ≤ μ.real S := by
  have hmoment := hfirst.trans (sqrt_integral_fourth_le μ hP)
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) measureReal_nonneg
  calc
    _ = h ^ 3 * (z ^ 4 / 8) ^ 3 := by ring
    _ ≤ h ^ 3 * ((1.85 * z) ^ 2 * (nearBound z) ^ 4) :=
      mul_le_mul_of_nonneg_left (near_comparison hz hz').le (by positivity)
    _ = (1.85 * h * z) ^ 2 * (h * (nearBound z) ^ 4) := by ring
    _ ≤ (1.85 * h * z) ^ 2 * (μ.real S ^ 3 * (∫ ω, P ω ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left hmoment (sq_nonneg _)
    _ = μ.real S ^ 3 * ((1.85 * h * z) ^ 2 * (∫ ω, P ω ^ 2 ∂μ)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hsecond

end NearEdge

section NearScale

open Real MeasureTheory

/-- The dimensionless displacement J. -/
noncomputable def displacement (s r : ℝ) : ℝ := 8 * s ^ 2 * √r / (3 * (1 - r))

private lemma ratio_close {s r : ℝ} (hr : 0 < r) (hr' : r < 1) (hs : 0 < s)
    (hs' : s < 1) (hb : (1-r^2)^2 < s^2 / 2) (hj : displacement s r < 4/3) :
    0.93 < r := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr'
  have hh : (1-r) * (1+r)^2 * √r < 1 / 4 := by
    unfold displacement at hj
    rw [div_lt_iff₀ (by positivity)] at hj
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [hj, mul_lt_mul_of_pos_right hb (sqrt_pos.mpr hr)]
  have step (x y : ℝ) (hx : x ≤ r) (hy : y ^ 2 ≤ x) (hy₀ : 0 ≤ y)
      (hx₀ : 0 ≤ 1 + x) : (1-r) * ((1+x)^2 * y) < 1 / 4 := by
    rw [← mul_assoc]
    refine lt_of_le_of_lt ?_ hh
    have hy' : y ≤ √r := (le_sqrt hy₀ hr.le).mpr (hy.trans hx)
    gcongr
  have h₀ : 0.53 ≤ r := by
    have h : 0.29 < r^2 := by
      nlinarith only [hb, pow_le_pow_left₀ hs.le hs'.le 2, sq_nonneg (r^2 - 0.29)]
    nlinarith
  have h₁ : 0.85 ≤ r := by linarith only [step _ 0.72 h₀ (by norm_num) (by norm_num) (by norm_num)]
  have h₂ : 0.92 ≤ r := by linarith only [step _ 0.92 h₁ (by norm_num) (by norm_num) (by norm_num)]
  have h₃ : 0.928 ≤ r := by linarith only [step _ 0.95 h₂ (by norm_num) (by norm_num) (by norm_num)]
  linarith only [step _ 0.963 h₃ (by norm_num) (by norm_num) (by norm_num)]

/-- Near the edge, write `a = √m + √n`, `p = √m * √n`, `h = (a/p)^(2/3)`,
and `z = √X`. The small-displacement test controls both moments' scale factors. -/
theorem near_scale {a p s r h z : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hap : 4 * p ≤ a ^ 2)
    (hs : 0 < s) (hs' : s < 1) (hr : 0 < r) (hr' : r < 1)
    (hscale : p * (1-r)^2 = s * (2*a+s) * r)
    (hh : 0 < h) (hh₃ : h ^ 3 = (a/p)^2)
    (hz : 0 < z) (hzr : h * z * √r = 1-r)
    (hb : (1-r^2)^2 < s^2 / 2) (hj : displacement s r < 4/3) :
    z ^ 2 ≤ 1.59 ∧ 1.85 * h * z ≤ 1-r^2 ∧ s^2/2 ≤ h * z^4/8 := by
  have hl := ratio_close hr hr' hs hs' hb hj
  have h₁ := sub_pos.mpr hr'
  have hu : 0 < √r := sqrt_pos.mpr hr
  have hc : 2*a + s ≤ 2.002 * a := by
    have hsmall : 8*s*r ≤ a * (1-r)^2 := by
      apply le_of_mul_le_mul_left _ ha
      linarith only [mul_le_mul_of_nonneg_right hap (sq_nonneg (1-r)), hscale,
        mul_nonneg (sq_nonneg s) hr.le]
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le
      (show 1-r ≤ 0.07 by linarith) 2) ha.le
    linarith only [hsmall, hx, mul_le_mul_of_nonneg_left hl.le hs.le, ha]
  have hid : h * z^4 * a^2 = s^2 * (2*a + s)^2 := by
    have hsq : p * (h*z)^2 = s * (2*a+s) := by
      apply mul_right_cancel₀ hr.ne'
      rw [mul_assoc p, ← sq_sqrt hr.le, ← mul_pow, hzr, sq_sqrt hr.le]
      exact hscale
    have he : h^3 * p^2 = a^2 := by rw [hh₃, div_pow]; field_simp
    calc
      _ = h*z^4 * (h^3 * p^2) := by rw [he]
      _ = (p * (h*z)^2)^2 := by ring
      _ = _ := by rw [hsq, mul_pow]
  refine ⟨?_, ?_, ?_⟩
  · have ht : 2 * s^2 < h*z := by
      unfold displacement at hj
      rw [div_lt_iff₀ (by positivity), ← hzr] at hj
      apply lt_of_mul_lt_mul_right _ hu.le
      linarith only [hj]
    have hc₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 2*a + s) hc 2
    have hz₃ : z ^ 3 ≤ 2.0041 := by
      apply le_of_mul_le_mul_left _ (show 0 < h*z*a^2 by positivity)
      linarith only [hid, mul_le_mul_of_nonneg_left hc₂ (sq_nonneg s),
        mul_le_mul_of_nonneg_right ht.le (sq_nonneg a), mul_nonneg (sq_nonneg s) (sq_nonneg a)]
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num)
    linarith only [pow_le_pow_left₀ (by positivity) hz₃ 2]
  · have hw : 0.96 ≤ √r := (le_sqrt (by norm_num) hr.le).mpr (by linarith)
    have hv : 1.85 ≤ (1+r)*√r := by
      linarith only [mul_le_mul (show 1.93 ≤ 1+r by linarith) hw (by norm_num) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hv (mul_pos hh hz).le,
      congrArg (fun x : ℝ => x * (1+r)) hzr]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    linarith only [hid, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 2*a) (le_add_of_nonneg_right hs.le) 2)
      (sq_nonneg s)]

end NearScale

section Stopping

open MeasureTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

variable [IsFiniteMeasure μ]

/-- Apply Cauchy–Schwarz on the strict success event to the normalised
characteristic polynomial and the constant one. -/
theorem survival {S : Set Ω} {P : Ω → ℝ} (hP : MemLp P 2 μ) {b : ℝ}
    (hfirst : 1 ≤ ∫ ω in S, P ω ∂μ)
    (hsecond : b^2 * (∫ ω, P ω^2 ∂μ) ≤ 1) : b^2 ≤ μ.real S := by
  have hcs := SingularValueBounds.integral_mul_sq_le (hP.restrict (s := S))
    (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, setIntegral_const, smul_eq_mul] at hcs
  have hsq : 1 ≤ (∫ ω in S, P ω ∂μ)^2 := one_le_pow₀ hfirst
  have hint := setIntegral_le_integral (s := S) hP.integrable_sq
    (ae_of_all _ fun ω => sq_nonneg (P ω))
  calc
    _ ≤ b^2 * ((∫ ω in S, P ω^2 ∂μ) * μ.real S) :=
      le_mul_of_one_le_right (sq_nonneg _) (hsq.trans hcs)
    _ ≤ b^2 * (∫ ω, P ω^2 ∂μ) * μ.real S := by
      rw [← mul_assoc]
      gcongr
    _ ≤ _ := mul_le_of_le_one_left measureReal_nonneg hsecond

end Stopping

section Edge

open MeasureTheory NLAlib Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s : ℝ}

/-- The strict complementary event. In particular, mass at the threshold
belongs to the upper tail. -/
def below (A : Ω → Matrix (Fin m) (Fin n) ℝ) (s : ℝ) : Set Ω :=
  {ω | singularValues (A ω) 0 < √m + √n + s}

lemma upper_iff_below (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ) :
    (μ {ω | singularValues (A ω) 0 ≥ √m + √n + s}).toReal ≤ exp (-(s^2)/2) ↔
      1 - exp (-(s^2)/2) ≤ μ.real (below A s) := by
  have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ fun i => (hsg i).aemeasurable
  have hS : NullMeasurableSet (below A s) μ := by
    simp only [below, singularValues_zero_eq_specNorm]
    exact nullMeasurableSet_lt (continuous_specNorm.measurable.comp_aemeasurable hA)
      aemeasurable_const
  have he : {ω | singularValues (A ω) 0 ≥ √m + √n + s} = (below A s)ᶜ := by
    ext ω
    simp [below]
  rw [he]
  change μ.real (below A s)ᶜ ≤ _ ↔ _
  rw [probReal_compl_eq_one_sub₀ hS]
  exact sub_le_comm

/-- A determinant bound using first and second moments.
The square-root moment is needed only when the ordinary second moment
alone does not settle the bound. Here P is the normalised determinant. -/
theorem near_of_moments (hn : 1 ≤ n) (hnm : n ≤ m)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hs : 0 < s) (hs' : s < 1) (hj : displacement s (edgeRatio m n s) < 4/3)
    {P : Ω → ℝ} (hP : MemLp P 2 μ)
    (hfirst : 1 ≤ ∫ ω in below A s, P ω ∂μ)
    (hsecond : (1 - edgeRatio m n s ^ 2)^2 * (∫ ω, P ω ^ 2 ∂μ) ≤ 1)
    (hradial : let r := edgeRatio m n s
               let h := ((√m + √n) / (√m * √n)) ^ (2/3 : ℝ)
               let z := (1-r) / (h * √r)
               μ.real (below A s) < 1 - exp (-(s^2)/2) → z^2 ≤ 1.59 →
               h * (nearBound z)^4 ≤ (∫ ω in below A s, √(P ω) ∂μ)^4) :
    (μ {ω | singularValues (A ω) 0 ≥ √m + √n + s}).toReal ≤ exp (-(s^2)/2) := by
  rw [upper_iff_below hsg]
  have hm := hn.trans hnm
  let r := edgeRatio m n s
  have hb : (1-r^2)^2 ≤ μ.real (below A s) := survival hP hfirst hsecond
  by_contra! h
  have hq : 1 - exp (-(s^2)/2) ≤ s^2/2 := by linarith only [add_one_le_exp (-(s^2)/2)]
  let a := √m + √n
  let p := √m * √n
  let w := (a / p) ^ (2/3 : ℝ)
  let z := (1-r) / (w * √r)
  have ha : 0 < a := by unfold a; positivity
  have hp : 0 < p := by unfold p; positivity
  have hap : 4 * p ≤ a ^ 2 := by unfold a p; linarith only [sq_nonneg (√m - √n)]
  obtain ⟨hr, hr', he⟩ := edgeRatio_spec hn hnm hs
  have hw : 0 < w := by unfold w; positivity
  have hw₃ : w^3 = (a/p)^2 := by
    unfold w
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have hr₀ : 0 < √r := sqrt_pos.mpr hr
  have hz : 0 < z := div_pos (sub_pos.mpr hr') (by positivity)
  have hzr : w * z * √r = 1-r := by unfold z; field_simp
  obtain ⟨hz', hd, hsz⟩ := near_scale ha hp hap hs hs' hr hr' he hw hw₃ hz hzr
    (hb.trans_lt (h.trans_le hq)) hj
  have hi : 0 ≤ ∫ ω, P ω ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hsecond' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2)
    hi).trans hsecond
  exact h.not_ge ((hq.trans hsz).trans
    (near_probability μ hP hw hz (by linarith) hsecond' (hradial h hz')))

end Edge

section Determinant

open MeasureTheory ProbabilityTheory Polynomial
open scoped Matrix ENNReal

variable {m n : ℕ} {x : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Matrix (Fin m) (Fin n) ℝ}

/-- Keep the positive part of the conditional determinant only on the
surviving states. Dropping the other paths gives a one-step lower bound. -/
noncomputable def stopped (x : ℝ) (k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  {D | survives x k D}.indicator
    (fun D : Matrix (Fin n) (Fin n) ℝ => ENNReal.ofReal ((evolve k D.charpoly).eval x)) B

lemma measurable_stopped (n : ℕ) (x : ℝ) (k : ℕ) :
    Measurable (stopped (n := n) x k) := by
  have hs : MeasurableSet {B : Matrix (Fin n) (Fin n) ℝ | survives x k B} := by
    unfold survives
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine (measurableSet_posDef n x).inter (MeasurableSet.iInter fun j => ?_)
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_lt measurable_const
      (measurable_evolve_eval n j x)
  exact (measurable_evolve_eval n k x).ennreal_ofReal.indicator hs

/-- On a surviving state the step is exact after taking the positive part.
A positive updated polynomial forces the new state to survive. -/
lemma stopped_step {B : Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (h : survives x (k+1) B) (v : Fin n → ℝ) :
    stopped x k (B + rowGram v) = ENNReal.ofReal ((evolve k (B + rowGram v).charpoly).eval x) := by
  unfold stopped
  by_cases hp : 0 < (evolve k (B + rowGram v).charpoly).eval x
  · have hsigns := earlier_signs h v hp
    have hd := hsigns 0 (Nat.zero_le _)
    rw [evolve_zero, Matrix.eval_charpoly, ← sub_sub] at hd
    apply Set.indicator_of_mem
    exact ⟨by rw [← sub_sub]; exact posDef_sub_row h.1 v hd, hsigns⟩
  · rw [Set.indicator_of_notMem, ENNReal.ofReal_of_nonpos (le_of_not_gt hp)]
    exact fun h' => hp (h'.2 k le_rfl)

lemma stopped_step_le {a : Ω → Fin n → ℝ} (ha : NLAlib.IsIsotropic a μ)
    (k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    stopped x (k+1) B ≤ ∫⁻ ω, stopped x k (B + rowGram (a ω)) ∂μ := by
  by_cases h : survives x (k+1) B
  · have hh := row_expectation ha B k x
    simp_rw [stopped_step h]
    conv_lhs => unfold stopped; rw [Set.indicator_of_mem (show B ∈ {D | survives x (k+1) D} from h)]
    rw [← hh.2, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh.1]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ENNReal.ofReal_toReal_le
  · rw [stopped, Set.indicator_of_notMem (show B ∉ {D | survives x (k+1) D} from h)]
    exact bot_le

/-- The normalised characteristic polynomial of the Gram matrix. -/
noncomputable def detRatio (A : Ω → Matrix (Fin m) (Fin n) ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  ((A ω)ᵀ * A ω).charpoly.eval x / (evolve m (X ^ n)).eval x

lemma detRatio_memLp (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ) (x : ℝ) :
    MemLp (detRatio A x) 2 μ := by
  unfold detRatio
  simp only [div_eq_mul_inv]
  exact (det_memLp hsg x).mul_const _

/-- The stopped determinant inequality for isotropic rows, including s = 0. -/
theorem stopped_determinant (hn : 1 ≤ n) (hnm : n ≤ m)
    (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
    {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ ∫ ω in below A s, detRatio A ((√m + √n + s)^2) ω ∂μ := by
  let t := √m + √n + s
  let x := t ^ 2
  have ht : 0 < t := by unfold t; positivity
  have hx : (√m + √n)^2 ≤ x := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hs) 2
  have h₀ := initial_survives hn hnm hx
  have h := iterate_rows hi (fun i => (hsg i).aemeasurable)
    (stopped x) (measurable_stopped n x) (fun i => stopped_step_le (hiso i))
  conv_lhs at h =>
    unfold stopped
    rw [Set.indicator_of_mem (show (0 : Matrix (Fin n) (Fin n) ℝ) ∈
      {D | survives x m D} from h₀), Matrix.charpoly_zero, Fintype.card_fin]
  let D := fun ω => ((A ω)ᵀ * A ω).charpoly.eval x
  have hpos : ∀ ω ∈ below A s, 0 < D ω := by
    intro ω hω
    unfold D
    rw [Matrix.eval_charpoly]
    exact ((posDef_sub_gram_iff (A ω) ht).mpr hω).det_pos
  have heq : ∀ ω, stopped x 0 ((A ω)ᵀ * A ω) =
      (below A s).indicator (fun ω => ENNReal.ofReal (D ω)) ω := by
    intro ω
    by_cases hw : ω ∈ below A s
    · have hv : survives x 0 ((A ω)ᵀ * A ω) :=
        ⟨(posDef_sub_gram_iff (A ω) ht).mpr hw, fun j hj => by
          rw [Nat.eq_zero_of_le_zero hj]; exact hpos ω hw⟩
      rw [stopped, Set.indicator_of_mem (show (A ω)ᵀ * A ω ∈
        {D | survives x 0 D} from hv), Set.indicator_of_mem hw]
      rfl
    · rw [stopped, Set.indicator_of_notMem, Set.indicator_of_notMem hw]
      exact fun hv => hw ((posDef_sub_gram_iff (A ω) ht).mp hv.1)
  have hS : NullMeasurableSet (below A s) μ := by
    have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ fun i => (hsg i).aemeasurable
    simp only [below, NLAlib.singularValues_zero_eq_specNorm]
    exact nullMeasurableSet_lt (NLAlib.continuous_specNorm.measurable.comp_aemeasurable hA)
      aemeasurable_const
  have hD : Integrable D (μ.restrict (below A s)) :=
    ((det_memLp hsg x).integrable (by norm_num)).integrableOn
  have hD₀ : 0 ≤ᵐ[μ.restrict (below A s)] D :=
    (ae_restrict_mem₀ hS).mono fun ω hω => (hpos ω hω).le
  simp_rw [heq] at h
  rw [lintegral_indicator₀ hS, ← ofReal_integral_eq_lintegral_ofReal hD hD₀,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hD₀)] at h
  unfold detRatio
  rw [integral_div, le_div_iff₀ (evolve_X_pow_bounds hn hnm le_rfl hx).1, one_mul]
  exact h

end Determinant

end SubGaussian.UpperTails
