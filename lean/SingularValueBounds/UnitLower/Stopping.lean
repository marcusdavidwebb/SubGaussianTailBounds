import SingularValueBounds.UnitLower.Crossing
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Stopping the lower determinant before it changes sign -/

namespace SubGaussian.UnitLower

open MeasureTheory ProbabilityTheory Polynomial UpperTails Set TopologicalSpace
open scoped ENNReal Matrix

variable {m n : ℕ} {x : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Matrix (Fin m) (Fin n) ℝ}

private theorem measurableSet_positive {E : Type*} [MeasurableSpace E]
    (p : E → ℝ → ℝ) (hc : ∀ b, Continuous (p b))
    (hm : ∀ y, Measurable (fun b => p b y)) (x : ℝ) :
    MeasurableSet {b | ∀ y ≤ x, 0 < p b y} := by
  let I (i : ℕ) := Icc (x-i) x
  have (i : ℕ) : Nonempty (I i) :=
    ⟨⟨x, sub_le_self _ (Nat.cast_nonneg _), le_rfl⟩⟩
  have he : {b | ∀ y ≤ x, 0 < p b y} = ⋂ i : ℕ, ⋃ j : ℕ, ⋂ k : ℕ,
      {b | 1 / ((j : ℝ)+1) ≤ p b (denseSeq (I i) k)} := by
    ext b
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hb i
      obtain ⟨y, hy, hy'⟩ := isCompact_Icc.exists_isMinOn
        (show (I i).Nonempty from ⟨x, sub_le_self _ (Nat.cast_nonneg _), le_rfl⟩)
        (hc b).continuousOn
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (hb y hy.2)
      exact ⟨j, fun k => hj.le.trans (hy' (denseSeq (I i) k).property)⟩
    · intro hb y hy
      obtain ⟨i, hi⟩ := exists_nat_ge (x-y)
      obtain ⟨j, hj⟩ := hb i
      have hmem : y ∈ I i := ⟨by linarith, hy⟩
      have h := (denseRange_denseSeq (I i)).induction_on
        (p := fun z => 1 / ((j : ℝ)+1) ≤ p b z) ⟨y, hmem⟩
        (isClosed_le continuous_const ((hc b).comp continuous_subtype_val)) hj
      exact lt_of_lt_of_le (by positivity : 0 < 1 / ((j : ℝ)+1)) h
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iInter fun k => measurableSet_le measurable_const (hm _)

private theorem measurableSet_safe (n k : ℕ) (x : ℝ) :
    MeasurableSet {B : Matrix (Fin n) (Fin n) ℝ | safe x k B} := by
  have hh : MeasurableSet {B : Matrix (Fin n) (Fin n) ℝ | B.IsHermitian} := by
    simp only [Matrix.IsHermitian.ext_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact hh.inter (measurableSet_positive
    (fun B : Matrix (Fin n) (Fin n) ℝ => fun y => (-1 : ℝ)^n * (evolve k B.charpoly).eval y)
    (fun _ => continuous_const.mul (Polynomial.continuous _))
    (fun y => measurable_const.mul (measurable_evolve_eval n k y)) x)

private noncomputable def reward (x : ℝ) (k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  {D | safe x k D}.indicator (fun D : Matrix (Fin n) (Fin n) ℝ =>
    ENNReal.ofReal ((-1 : ℝ)^n * (evolve k D.charpoly).eval x)) B

private lemma reward_step {B : Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (h : safe x (k+1) B) (v : Fin n → ℝ) :
    reward x k (B + rowGram v) =
      ENNReal.ofReal ((-1 : ℝ)^n * (evolve k (B + rowGram v).charpoly).eval x) := by
  unfold reward
  by_cases hp : 0 < (-1 : ℝ)^n * (evolve k (B + rowGram v).charpoly).eval x
  · rw [Set.indicator_of_mem (show B + rowGram v ∈ {D | safe x k D} from safe_step h v hp)]
  · rw [Set.indicator_of_notMem, ENNReal.ofReal_of_nonpos (le_of_not_gt hp)]
    exact fun h' => hp (h'.2 x le_rfl)

private lemma reward_step_le {a : Ω → Fin n → ℝ} (ha : NLAlib.IsIsotropic a μ)
    (k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    reward x (k+1) B ≤ ∫⁻ ω, reward x k (B + rowGram (a ω)) ∂μ := by
  by_cases h : safe x (k+1) B
  · have hh := row_expectation ha B k x
    simp_rw [reward_step h]
    conv_lhs => unfold reward; rw [Set.indicator_of_mem (show B ∈ {D | safe x (k+1) D} from h)]
    rw [← hh.2, ← integral_const_mul, integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (hh.1.const_mul ((-1 : ℝ)^n))]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ENNReal.ofReal_toReal_le
  · rw [reward, Set.indicator_of_notMem (show B ∉ {D | safe x (k+1) D} from h)]
    exact bot_le

private lemma safe_least (hn : 1 ≤ n) (B : Matrix (Fin m) (Fin n) ℝ)
    (h : safe x 0 (Bᵀ * B)) : x < NLAlib.singularValues B (n-1) ^ 2 := by
  by_contra! hle
  have hp := h.2 _ hle
  rw [evolve_zero, NLAlib.singularValues_sq, ← Matrix.conjTranspose_eq_transpose_of_trivial] at hp
  have hs := (Matrix.isHermitian_conjTranspose_mul_self B).eigenvalue_mem_spectrum
    (k := n-1) (by rw [Fintype.card_fin]; omega)
  rw [(Matrix.mem_spectrum_iff_isRoot_charpoly.mp hs).eq_zero, mul_zero] at hp
  exact lt_irrefl _ hp

/-- The lower crossing gives the strict success event, including at zero. -/
theorem stopped_lower (hn : 1 ≤ n)
    (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hinit : ∀ y ≤ x, 0 < (-1 : ℝ)^n * (evolve m (X^n)).eval y)
    {b : ℝ} (hsecond : b^2 * (∫ ω, detRatio A x ω ^ 2 ∂μ) ≤ 1) :
    μ.real {ω | NLAlib.singularValues (A ω) (n-1) ^ 2 ≤ x} ≤ 1 - b^2 := by
  let G := fun ω => (A ω)ᵀ * A ω
  let S := {ω | safe x 0 (G ω)}
  have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ fun i => (hsg i).aemeasurable
  have hG : AEMeasurable G μ := by
    exact (show Measurable (fun M : Matrix (Fin m) (Fin n) ℝ => Mᵀ * M) by fun_prop).comp_aemeasurable hA
  have hS : NullMeasurableSet S μ := hG.nullMeasurableSet_preimage (measurableSet_safe n 0 x)
  have h₀ : safe x m (0 : Matrix (Fin n) (Fin n) ℝ) := by
    exact ⟨Matrix.isHermitian_zero, by simpa only [Matrix.charpoly_zero, Fintype.card_fin]⟩
  have h := iterate_rows hi (fun i => (hsg i).aemeasurable)
    (reward x) (fun k => (measurable_const.mul (measurable_evolve_eval n k x)).ennreal_ofReal.indicator
      (measurableSet_safe n k x)) (fun i => reward_step_le (hiso i))
  conv_lhs at h =>
    unfold reward
    rw [Set.indicator_of_mem (show (0 : Matrix (Fin n) (Fin n) ℝ) ∈
      {D | safe x m D} from h₀), Matrix.charpoly_zero, Fintype.card_fin]
  let D := fun ω => (-1 : ℝ)^n * (G ω).charpoly.eval x
  have heq : ∀ ω, reward x 0 (G ω) =
      S.indicator (fun ω => ENNReal.ofReal (D ω)) ω := by
    intro ω
    by_cases hw : ω ∈ S
    · rw [reward, Set.indicator_of_mem (show G ω ∈ {D | safe x 0 D} from hw),
        Set.indicator_of_mem hw]
      rfl
    · rw [reward, Set.indicator_of_notMem, Set.indicator_of_notMem hw]
      exact hw
  have hD : Integrable D (μ.restrict S) :=
    (((det_memLp hsg x).integrable (by norm_num)).const_mul _).integrableOn
  have hD₀ : 0 ≤ᵐ[μ.restrict S] D :=
    (ae_restrict_mem₀ hS).mono fun ω hω => (hω.2 x le_rfl).le
  change _ ≤ ∫⁻ ω, reward x 0 (G ω) ∂μ at h
  simp_rw [heq] at h
  rw [lintegral_indicator₀ hS, ← ofReal_integral_eq_lintegral_ofReal hD hD₀,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hD₀)] at h
  have hfirst : 1 ≤ ∫ ω in S, detRatio A x ω ∂μ := by
    have he : detRatio A x = fun ω => D ω / ((-1 : ℝ)^n * (evolve m (X^n)).eval x) := by
      funext ω
      exact (mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))).symm
    rw [he, integral_div, one_le_div (hinit x le_rfl)]
    exact h
  have hs := survival (detRatio_memLp hsg x) hfirst hsecond
  have hsub : {ω | NLAlib.singularValues (A ω) (n-1)^2 ≤ x} ⊆ Sᶜ :=
    fun ω hω hmem => (safe_least hn (A ω) hmem).not_ge hω
  refine (measureReal_mono hsub).trans ?_
  rw [probReal_compl_eq_one_sub₀ hS]
  exact sub_le_sub_left hs _

end SubGaussian.UnitLower
