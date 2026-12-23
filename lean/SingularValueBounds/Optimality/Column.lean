import MainTheoremStatement
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic

/-!
# One-column tests

A one-column matrix has only one singular value, also when the column vanishes.
For independent three-point entries we compute its atom at zero, the support
of its square and the exponential moments of that square.
-/

open MeasureTheory ProbabilityTheory

namespace SubGaussian.Optimality

universe u

/-- In one column both queried singular values are the Euclidean length. -/
theorem singularValues_column {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℝ) :
    NLAlib.singularValues A 0 = Real.sqrt (∑ i, A i 0 ^ 2) := by
  have h := NLAlib.frobNorm_sq_eq_sum_singularValues_sq A
  simp [NLAlib.frobNorm_sq_eq_sum_sq] at h
  rw [h, Real.sqrt_sq (NLAlib.singularValues_nonneg _ _)]

section Scalar

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {K : ℝ} {X : Ω → ℝ}

theorem column_subgaussian (hX : HasSubgaussianMGF X ⟨K ^ 2, sq_nonneg K⟩ μ) :
    NLAlib.IsSubgaussianVector (fun ω (_ : Fin 1) => X ω) ⟨K ^ 2, sq_nonneg K⟩ μ :=
  NLAlib.IsSubgaussianVector.of_iIndepFun iIndepFun.of_subsingleton (fun _ => hX)

omit [IsProbabilityMeasure μ] in
theorem column_isotropic (hX : HasSubgaussianMGF X ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hsq : (∫ ω, X ω ^ 2 ∂μ) = 1) :
    NLAlib.IsIsotropic (fun ω (_ : Fin 1) => X ω) μ := by
  refine ⟨fun _ => ?_, fun i j => ?_⟩
  · simpa using hX.memLp 2
  · simpa [Subsingleton.elim i j, ← sq] using hsq

end Scalar

private abbrev Symbol₃ := ULift.{u} (Fin 3)

private noncomputable def law (z : ℝ) : Measure Symbol₃.{u} :=
  ENNReal.ofReal (1 - 1/z) • Measure.dirac ⟨0⟩ +
  ENNReal.ofReal (1/(2*z)) • Measure.dirac ⟨1⟩ +
  ENNReal.ofReal (1/(2*z)) • Measure.dirac ⟨2⟩

private noncomputable def entry (z : ℝ) (x : Symbol₃.{u}) : ℝ :=
  if x.down = 0 then 0 else if x.down = 1 then √z else -√z

private lemma mass_nonneg {z : ℝ} (hz : 1 < z) : 0 ≤ 1 - 1/z :=
  sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hz.le |>.trans (by simp))

private lemma probability_law {z : ℝ} (hz : 1 < z) : IsProbabilityMeasure (law.{u} z) := by
  have hz' : 0 < z := by linarith
  have hp : 0 ≤ 1/(2*z) := by positivity
  constructor
  simp only [law, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (mass_nonneg hz) hp,
    ← ENNReal.ofReal_add (add_nonneg (mass_nonneg hz) hp) hp]
  convert ENNReal.ofReal_one using 2
  field_simp
  ring

private lemma law_integral {z : ℝ} (hz : 1 < z) (f : ℝ → ℝ) :
    (∫ x, f (entry z x) ∂law.{u} z) =
      (1 - 1/z) * f 0 + (f (√z) + f (-√z)) / (2*z) := by
  have hz' : 0 < z := by linarith
  have hp : 0 ≤ 1/(2*z) := by positivity
  unfold law
  have hi (p : ℝ) (x : Symbol₃.{u}) :
      Integrable (fun a => f (entry z a)) (ENNReal.ofReal p • Measure.dirac x) :=
    Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (mass_nonneg hz),
    ENNReal.toReal_ofReal hp, integral_dirac, smul_eq_mul]
  simp [entry]
  ring

private lemma law_square {z : ℝ} (hz : 1 < z) :
    (∫ x, entry z x ^ 2 ∂law.{u} z) = 1 := by
  have hz' : 0 < z := by linarith
  rw [law_integral hz (fun x => x ^ 2), neg_sq, Real.sq_sqrt hz'.le]
  field_simp
  ring

private lemma law_exp {z : ℝ} (hz : 1 < z) (t : ℝ) :
    (∫ x, Real.exp (t * entry z x) ∂law.{u} z) =
      1 + (Real.cosh (t * √z) - 1) / z := by
  rw [law_integral hz (fun x => Real.exp (t * x)), Real.cosh_eq, mul_neg, mul_zero, Real.exp_zero]
  ring

private lemma law_exp_square {z : ℝ} (hz : 1 < z) (θ : ℝ) :
    (∫ x, Real.exp (θ * entry z x ^ 2) ∂law.{u} z) =
      1 + (Real.exp (z * θ) - 1) / z := by
  have hz' : 0 < z := by linarith
  rw [law_integral hz (fun x => Real.exp (θ * x ^ 2)), neg_sq, Real.sq_sqrt hz'.le,
    zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_comm θ z]
  ring

private lemma entry_eq_zero {z : ℝ} (hz : 1 < z) (x : Symbol₃.{u}) :
    entry z x = 0 ↔ x = ⟨0⟩ := by
  have hs : 0 < √z := Real.sqrt_pos.mpr (by linarith)
  rcases x with ⟨i⟩
  fin_cases i <;> simp [entry, hs.ne']

private lemma law_zero (z : ℝ) :
    law.{u} z {⟨0⟩} = ENNReal.ofReal (1 - 1/z) := by
  simp [law]

section Product

variable {z : ℝ} {m : ℕ}

private noncomputable def radius (z : ℝ) (ω : Fin m → Symbol₃.{u}) : ℝ :=
  √(∑ i, entry z (ω i) ^ 2)

private lemma radius_sq (ω : Fin m → Symbol₃.{u}) :
    radius z ω ^ 2 = ∑ i, entry z (ω i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The squared column length is determined by the number of nonzero entries. -/
private lemma radius_support (hz : 1 < z) (ω : Fin m → Symbol₃.{u}) :
    ∃ k : ℕ, k ≤ m ∧ radius z ω ^ 2 = z * k := by
  let s := Finset.univ.filter (fun i => (ω i).down ≠ 0)
  have hz' : 0 < z := by linarith
  refine ⟨s.card, by simpa using Finset.card_le_univ s, ?_⟩
  rw [radius_sq]
  calc
    _ = ∑ i ∈ s, z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold entry
      split_ifs <;> simp_all [Real.sq_sqrt hz'.le]
    _ = z * s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma radius_zero (hz : 1 < z) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => law.{u} z) {ω | radius z ω = 0}).toReal =
      (1 - 1/z)^m := by
  have := probability_law.{u} hz
  have he : {ω : Fin m → Symbol₃.{u} | radius z ω = 0} = {fun _ => ⟨0⟩} := by
    ext ω
    change radius z ω = 0 ↔ ω = _
    rw [← sq_eq_zero_iff, radius_sq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    simp [entry_eq_zero hz, funext_iff]
  rw [he, Measure.pi_singleton]
  simp only [law_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (mass_nonneg hz)]

private lemma radius_moment (hz : 1 < z) (m : ℕ) (θ : ℝ) :
    (∫ ω, Real.exp (θ * radius z ω ^ 2) ∂Measure.pi (fun _ : Fin m => law.{u} z)) =
      (1 + (Real.exp (z * θ) - 1) / z)^m := by
  have := probability_law.{u} hz
  simp_rw [radius_sq, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x => Real.exp (θ * entry z x ^ 2)),
    law_exp_square hz, Fintype.card_fin]

private lemma row_integral (hz : 1 < z) (i : Fin m) (f : ℝ → ℝ) :
    (∫ ω, f (entry z (ω i)) ∂Measure.pi (fun _ : Fin m => law.{u} z)) =
      ∫ x, f (entry z x) ∂law.{u} z := by
  have := probability_law.{u} hz
  exact integral_comp_eval (i := i) (f := fun x => f (entry z x))
    (μ := fun _ : Fin m => law.{u} z) Integrable.of_finite.aestronglyMeasurable

end Product

/-- Apply a proposed tail bound to independent three-point rows. The
masses at ±√z are equal and sum to `1 / z`. -/
theorem sparse_column {z K α β γ δ : ℝ} (hz : 1 < z)
    (hmgf : ∀ t : ℝ, 1 + (Real.cosh (t * Real.sqrt z) - 1) / z ≤ Real.exp (K ^ 2 * t ^ 2 / 2))
    (h : TailBoundAt.{u} K α β γ δ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (Ω : Type u) (_ : Fintype Ω) (_ : MeasurableSpace Ω) (_ : MeasurableSingletonClass Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (R : Ω → ℝ),
      (∀ ω, 0 ≤ R ω) ∧ (∀ ω, ∃ k : ℕ, k ≤ m ∧ R ω ^ 2 = z * k) ∧
      (μ {ω | R ω = 0}).toReal = (1 - 1/z)^m ∧
      (∀ θ : ℝ, (∫ ω, Real.exp (θ * R ω ^ 2) ∂μ) = (1 + (Real.exp (z * θ) - 1) / z)^m) ∧
      ∀ t : ℝ, 0 ≤ t →
        let L := Real.log (Real.exp 1 * K)
        (μ {ω | R ω ≤ Real.sqrt m - K - α*K*L - β*K*Real.sqrt L*t}).toReal ≤ Real.exp (-(t^2)/2) ∧
        (μ {ω | R ω ≥ Real.sqrt m + K + γ*K*L + δ*K*Real.sqrt L*t}).toReal ≤ Real.exp (-(t^2)/2) := by
  have := probability_law.{u} hz
  let μ := Measure.pi (fun _ : Fin m => law.{u} z)
  let A : (Fin m → Symbol₃.{u}) → Matrix (Fin m) (Fin 1) ℝ :=
    fun ω => Matrix.of fun i _ => entry z (ω i)
  have hind : iIndepFun (fun i ω => A ω i) μ :=
    iIndepFun_pi (μ := fun _ : Fin m => law.{u} z)
      (X := fun _ x (_ : Fin 1) => entry z x) (fun _ => (measurable_of_finite _).aemeasurable)
  have hmg (i : Fin m) : HasSubgaussianMGF (fun ω => entry z (ω i)) ⟨K ^ 2, sq_nonneg K⟩ μ := by
    refine ⟨fun _ => Integrable.of_finite, fun t => ?_⟩
    unfold mgf μ
    rw [row_integral hz i (fun x => Real.exp (t * x)), law_exp hz]
    exact hmgf t
  have hiso (i : Fin m) : NLAlib.IsIsotropic (fun ω => A ω i) μ := by
    apply column_isotropic (hmg i)
    unfold μ
    rw [row_integral hz i (fun x => x ^ 2), law_square hz]
  refine ⟨_, inferInstance, inferInstance, inferInstance, μ, inferInstance, radius z,
    fun _ => Real.sqrt_nonneg _, radius_support hz, radius_zero hz m, radius_moment hz m, ?_⟩
  intro t ht
  have ht' := h μ m 1 A le_rfl hm hind hiso (fun i => column_subgaussian (hmg i)) t ht
  simpa only [GaussianSingularValueTails, Nat.sub_self, singularValues_column,
    Nat.cast_one, Real.sqrt_one, mul_one, A, Matrix.of_apply, radius] using ht'

end SubGaussian.Optimality
