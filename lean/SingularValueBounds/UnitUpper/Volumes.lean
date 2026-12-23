import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NLAlib.Matrix.Factorizations.ColumnVolume
import SingularValueBounds.UnitUpper.Laguerre
import SingularValueBounds.UnitUpper.Stopping
import SingularValueBounds.QuadraticForms.Bounds

/-! # Squared volumes and their orthogonal expansion -/

namespace SubGaussian.UpperTails

section FourthMoment

open MeasureTheory ProbabilityTheory SingularValueBounds
open scoped Matrix

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ι → ℝ}
  (hsg : NLAlib.IsSubgaussianVector a 1 μ) (hiso : NLAlib.IsIsotropic a μ)

include hsg hiso

/-- Work with the identity on the law of the row so that the quadratic-form
estimates apply even when the row is only almost everywhere measurable. -/
lemma row_law :
    SubGaussianMGF (μ.map a) id 1 ∧ CentredIsotropic (μ.map a) id := by
  have hlaw : HasLaw a (μ.map a) μ := ⟨hsg.aemeasurable, rfl⟩
  have := Measure.isProbabilityMeasure_map hsg.aemeasurable
  have hs := hlaw.isSubgaussianVector_iff.mp hsg
  have hi := hlaw.isIsotropic_iff.mp hiso
  have h : SubGaussianMGF (μ.map a) id 1 := by
    constructor
    · intro u t
      simpa only [RCLike.re_to_real] using (hs.hasSubgaussianMGF u).integrable_exp_mul t
    · intro u t
      simpa only [mgf, RCLike.re_to_real, one_mul, one_pow, mul_one, NNReal.coe_pow,
        coe_nnnorm, EuclideanSpace.norm_toLp_sq_eq_re_star_dotProduct, star_trivial,
        mul_comm] using (hs.hasSubgaussianMGF u).mgf_le t
  refine ⟨h, measurable_id, ?_, fun u => (h.directional u).integral_eq_zero,
    fun u => h.directional_integrable_pow u 2, ?_⟩
  · intro u
    simpa using h.directional_integrable_pow u 1
  · intro u
    simpa only [Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_toLp_sq_eq_re_star_dotProduct,
      RCLike.re_to_real, star_trivial] using hi.integral_norm_dotProduct_sq u

/-- Sharp directional fourth moment at unit MGF proxy. -/
theorem directional_fourth_le (v : ι → ℝ) :
    (∫ ω, (v ⬝ᵥ a ω) ^ 4 ∂μ) ≤ 3 * ‖WithLp.toLp 2 v‖ ^ 4 := by
  have := Measure.isProbabilityMeasure_map hsg.aemeasurable
  obtain ⟨hs, hi⟩ := row_law hsg hiso
  have h := directional_fourth hs hi le_rfl v
  rw [integral_map hsg.aemeasurable (hs.directional_integrable_pow v 4).aestronglyMeasurable] at h
  rw [show 4 = 2 * 2 from rfl, pow_mul, EuclideanSpace.norm_toLp_sq_eq_re_star_dotProduct]
  simpa [fourthMomentConstant] using h

/-- Sharp fourth moment of the projection of a row onto a fixed subspace. -/
theorem projected_fourth_le {P : Matrix ι ι ℝ} (hP : IsStarProjection P) :
    (∫ ω, ‖WithLp.toLp 2 (P *ᵥ a ω)‖ ^ 4 ∂μ) ≤ (P.rank : ℝ) * (P.rank + 2) := by
  have := Measure.isProbabilityMeasure_map hsg.aemeasurable
  obtain ⟨hs, hi⟩ := row_law hsg hiso
  have hgram : Pᴴ * P = P := by
    rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  have htrace : P.trace = (P.rank : ℝ) := by
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_apply']
    apply LinearMap.IsProj.trace (p := LinearMap.range P.mulVecLin)
    rw [LinearMap.isProj_range_iff_isIdempotentElem, IsIdempotentElem,
      Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hP.isIdempotentElem.eq]
  have h := quadratic_second_strong hs hi le_rfl (Pᴴ * P)
    (Matrix.posSemidef_conjTranspose_mul_self P)
  have heq (x : ι → ℝ) : quadraticForm (Pᴴ * P) id x ^ 2 =
      ‖WithLp.toLp 2 (P *ᵥ x)‖ ^ 4 := by
    have hq := NLAlib.quadForm_conjTranspose_mul_self P x
    simp only [NLAlib.quadForm, star_trivial, RCLike.ofReal_real_eq_id, id_eq] at hq
    rw [quadraticForm, id_eq, hq, ← pow_mul]
  simp_rw [heq] at h
  rw [integral_map hsg.aemeasurable (by fun_prop), hgram, sq P, hP.isIdempotentElem.eq,
    htrace] at h
  norm_num [fourthMomentConstant] at h
  linarith

theorem norm_fourth_le :
    (∫ ω, ‖WithLp.toLp 2 (a ω)‖ ^ 4 ∂μ) ≤ (Fintype.card ι : ℝ) * (Fintype.card ι + 2) := by
  simpa [Matrix.rank_one] using projected_fourth_le hsg hiso (IsStarProjection.one (Matrix ι ι ℝ))

end FourthMoment

section VolumeDef

open scoped Matrix

/-- Squared volume of the parallelepiped spanned by the rows indexed by T. -/
noncomputable def volumeSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (T : Finset (Fin m)) : ℝ :=
  (A.submatrix (fun i : T => i.val) id * (A.submatrix (fun i : T => i.val) id)ᵀ).det

end VolumeDef

section Volume

open NLAlib
open scoped Matrix

variable {m n : ℕ}

/-- Appending a row multiplies squared volume by its squared distance
to the span of the selected rows. -/
private lemma volumeSq_append (A : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin m))
    {i : Fin m} (hi : i ∉ T) (v : Fin n → ℝ) :
    volumeSq (A.updateRow i v) (insert i T) = volumeSq A T *
      ‖WithLp.toLp 2 ((1 - rangeProjector (A.submatrix (fun j : T => j.val) id)ᵀ) *ᵥ v)‖ ^ 2 := by
  let C := (A.submatrix (fun j : T => j.val) id)ᵀ
  let B := (A.updateRow i v).submatrix (fun j : ↥(insert i T) => j.val) id
  let e : (↥T ⊕ Unit) ≃ ↥(insert i T) :=
    (Equiv.Set.insert (s := (T : Set (Fin m))) (a := i) hi).symm.trans
      (Equiv.setCongr (Finset.coe_insert i T).symm)
  have hmat : (B.submatrix e id)ᵀ = Matrix.fromCols C (Matrix.replicateCol Unit v) := by
    ext j p
    cases p with
    | inl k =>
      change A.updateRow i v k.val j = A k.val j
      rw [Matrix.updateRow_ne (show k.val ≠ i from fun h => hi (h ▸ k.property))]
    | inr k =>
      change A.updateRow i v i j = v j
      rw [Matrix.updateRow_self]
  have h := re_det_conjTranspose_mul_self_fromCols C v
  rw [← hmat, RCLike.re_to_real, RCLike.re_to_real,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.conjTranspose_eq_transpose_of_trivial C] at h
  change (B * Bᵀ).det = _
  rw [← Matrix.det_submatrix_equiv_self e,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← Matrix.transpose_submatrix]
  exact h

/-- There is a projection of the specified rank independent of the new row.
For dependent old rows both volumes vanish, so any projection of that rank works. -/
theorem volumeSq_update (A : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin m))
    {i : Fin m} (hi : i ∉ T) (hT : T.card < n) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsStarProjection P ∧ P.rank = n - T.card ∧
      ∀ v : Fin n → ℝ, volumeSq (A.updateRow i v) (insert i T) =
        volumeSq A T * ‖WithLp.toLp 2 (P *ᵥ v)‖ ^ 2 := by
  let C := (A.submatrix (fun j : T => j.val) id)ᵀ
  by_cases hC : Function.Injective C.mulVec
  · refine ⟨_, isStarProjection_one_sub_rangeProjector C, ?_, volumeSq_append A T hi⟩
    have h := rank_one_sub_rangeProjector_add_rank C
    rw [mulVec_injective_iff_rank_eq.mp hC, Fintype.card_coe, Fintype.card_fin] at h
    omega
  · have hzero : volumeSq A T = 0 := by
      rw [← isUnit_conjTranspose_mul_self_iff, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, Matrix.conjTranspose_eq_transpose_of_trivial] at hC
      exact hC
    let D : Matrix (Fin n) (Fin T.card) ℝ := selectionMatrix (Fin.castLE hT.le)
    have hD : HasOrthonormalCols D :=
      hasOrthonormalCols_selectionMatrix (Fin.castLE_injective hT.le)
    refine ⟨_, isStarProjection_one_sub_rangeProjector D, ?_, ?_⟩
    · have h := rank_one_sub_rangeProjector_add_rank D
      rw [hD.rank_eq, Fintype.card_fin, Fintype.card_fin] at h
      omega
    · intro v
      rw [volumeSq_append A T hi, hzero, zero_mul, zero_mul]

end Volume

section VolumeMoment

open MeasureTheory
open scoped Matrix

variable {m n : ℕ}

theorem measurable_volumeSq (n : ℕ) (T : Finset (Fin m)) :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ => volumeSq A T) := by
  have h : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      A.submatrix (fun i : T => i.val) id) :=
    Matrix.measurable_iff.mpr (fun i j => Matrix.measurable_apply i.val j)
  exact (h.matrix_mul h.matrix_transpose).matrix_det

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Form the Gram determinant over the ring of real-valued random variables. -/
theorem volumeSq_memLp {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ) (T : Finset (Fin m)) :
    MemLp (fun ω => volumeSq (A ω) T) 2 μ := by
  let B : Matrix T (Fin n) (Ω → ℝ) := Matrix.of fun i j ω => A ω i.val j
  have hB (i : T) (j : Fin n) : B i j ∈ moments μ :=
    fun p => (hsg i.val).memLp_apply j p
  have hd : (B * Bᵀ).det ∈ moments μ := by
    rw [Matrix.det_apply']
    refine (moments μ).sum_mem fun σ _ =>
      (moments μ).mul_mem ((moments μ).intCast_mem _) ((moments μ).prod_mem fun i _ => ?_)
    rw [Matrix.mul_apply]
    exact (moments μ).sum_mem fun j _ => (moments μ).mul_mem (hB (σ i) j) (hB i j)
  have he : (B * Bᵀ).det = fun ω => volumeSq (A ω) T := by
    funext ω
    change Pi.evalRingHom (fun _ => ℝ) ω (B * Bᵀ).det = _
    rw [RingHom.map_det, volumeSq]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Pi.evalRingHom_apply,
      Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, Matrix.transpose_apply]
    rfl
  rw [← he, ← ENNReal.coe_ofNat 2]
  exact hd 2

/-- The first two moments of squared volume when one new row is random. -/
theorem volume_integrals {a : Ω → Fin n → ℝ}
    (hiso : NLAlib.IsIsotropic a μ) (hsg : NLAlib.IsSubgaussianVector a 1 μ)
    (B : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin m))
    {i : Fin m} (hi : i ∉ T) (hT : T.card < n) :
    let f := fun ω => volumeSq (B.updateRow i (a ω)) (insert i T)
    let d := ((n - T.card : ℕ) : ℝ)
    (∫ ω, f ω ∂μ) = d * volumeSq B T ∧
      (∫ ω, (f ω) ^ 2 ∂μ) ≤ d * (d + 2) * (volumeSq B T) ^ 2 := by
  obtain ⟨P, hP, hr, h⟩ := volumeSq_update B T hi hT
  dsimp only
  simp_rw [h]
  constructor
  · rw [integral_const_mul, hiso.integral_norm_mulVec_sq, hP.frobNorm_sq_eq_rank, hr, mul_comm]
  · simp_rw [mul_pow, ← pow_mul, integral_const_mul]
    have hfour := projected_fourth_le hsg hiso hP
    rw [hr] at hfour
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hfour (sq_nonneg _)

end VolumeMoment

section RowIntegral

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}

/-- Integrate out a single independent row, keeping all other rows fixed.
No measurable choice of the associated orthogonal projection is required. -/
theorem integrate_row (hi : iIndepFun (fun i ω => A ω i) μ)
    (hmeas : ∀ i, AEMeasurable (fun ω => A ω i) μ)
    (i : Fin m) {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => f (A ω)) μ) :
    Integrable (fun ω => ∫ ω', f ((A ω).updateRow i (A ω' i)) ∂μ) μ ∧
    (∫ ω, f (A ω) ∂μ) = ∫ ω, ∫ ω', f ((A ω).updateRow i (A ω' i)) ∂μ ∂μ := by
  let S := Finset.univ.erase i
  let U := fun (ω : Ω) (j : S) => A ω j
  let V := fun ω => A ω i
  have hU : AEMeasurable U μ := aemeasurable_pi_lambda _ (fun j => hmeas j)
  have hV : AEMeasurable V μ := hmeas i
  have hUV : IndepFun U V μ := by
    have h := hi.indepFun_finset₀ S {i}
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _)) hmeas
    exact h.comp measurable_id (measurable_pi_apply (⟨i, by simp⟩ : ({i} : Finset (Fin m))))
  let put := fun z : (S → Fin n → ℝ) × (Fin n → ℝ) =>
    Matrix.of fun j k => if h : j = i then z.2 k
      else z.1 ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩ k
  have hput : Measurable put := by
    apply Matrix.measurable_iff.mpr
    intro j k
    by_cases hj : j = i <;> simp only [put, Matrix.of_apply, hj, dite_true, dite_false] <;> fun_prop
  have hself (ω : Ω) : put (U ω, V ω) = A ω := by
    ext j k
    by_cases hj : j = i <;> simp [put, hj, V, U]
  have hreplace (ω ω' : Ω) : put (U ω, V ω') = (A ω).updateRow i (A ω' i) := by
    ext j k
    by_cases hj : j = i <;> simp [put, hj, V, U, Matrix.updateRow_apply]
  let g := f ∘ put
  have hg : StronglyMeasurable g := (hf.comp hput).stronglyMeasurable
  have hpair := hU.prodMk hV
  have hmap := hUV.map_prod_eq_prod_map_map hU hV
  have hi' : Integrable g ((μ.map U).prod (μ.map V)) := by
    rw [← hmap, integrable_map_measure hg.aestronglyMeasurable hpair]
    simpa only [g, Function.comp_def, hself] using hint
  have hinner := hg.integral_prod_right' (ν := μ.map V)
  have hfun (ω : Ω) : (∫ v, g (U ω, v) ∂μ.map V) =
      ∫ ω', f ((A ω).updateRow i (A ω' i)) ∂μ := by
    have hm : StronglyMeasurable (fun v => g (U ω, v)) :=
      hg.comp_measurable (measurable_const.prodMk measurable_id)
    rw [integral_map hV hm.aestronglyMeasurable]
    simp only [g, Function.comp_apply, hreplace]
  simp_rw [← hfun]
  refine ⟨hi'.integral_prod_left.comp_aemeasurable hU, ?_⟩
  rw [← integral_map hU hinner.aestronglyMeasurable, ← integral_prod g hi',
    ← hmap, integral_map hpair hg.aestronglyMeasurable]
  simp only [g, Function.comp_apply, hself]

end RowIntegral

section NormalVolume

/-- Squared row volume divided by its isotropic expectation. -/
noncomputable def normalVolume {Ω : Type*} {m n : ℕ} (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (T : Finset (Fin m)) (ω : Ω) : ℝ :=
  volumeSq (A ω) T / (n.descFactorial T.card : ℝ)

end NormalVolume

section VolumeAverage

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}

private lemma volume_unchanged (B : Matrix (Fin m) (Fin n) ℝ)
    {T : Finset (Fin m)} {i : Fin m} (hi : i ∉ T) (v : Fin n → ℝ) :
    volumeSq (B.updateRow i v) T = volumeSq B T := by
  have h : (B.updateRow i v).submatrix (fun j : T => j.val) id =
      B.submatrix (fun j : T => j.val) id := by
    ext j k
    have hji : j.val ≠ i := fun he => hi (he ▸ j.property)
    simp [Matrix.updateRow_apply, hji]
  unfold volumeSq
  rw [h]

variable (hi : iIndepFun (fun i ω => A ω i) μ)
  (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
  (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hsg in
lemma normalVolume_memLp (T : Finset (Fin m)) (_ : T.card ≤ n) :
    MemLp (normalVolume A T) 2 μ := by
  unfold normalVolume
  simp only [div_eq_mul_inv]
  exact (volumeSq_memLp hsg T).mul_const _

include hi hiso hsg

/-- Integrating over a row that occurs in just one of two volumes removes it
from the mixed moment after the falling-factorial normalisation. -/
theorem normalVolume_erase (T U : Finset (Fin m)) (ht : T.card ≤ n)
    (_ : U.card ≤ n) (i : Fin m) (hit : i ∈ T) (hiu : i ∉ U) :
    (∫ ω, normalVolume A T ω * normalVolume A U ω ∂μ) =
      ∫ ω, normalVolume A (T.erase i) ω * normalVolume A U ω ∂μ := by
  have h := integrate_row hi (fun j => (hsg j).aemeasurable) i
    (f := fun B => volumeSq B T * volumeSq B U)
    ((measurable_volumeSq n T).mul (measurable_volumeSq n U))
    ((volumeSq_memLp hsg T).integrable_mul (volumeSq_memLp hsg U))
  have hk := (card_erase_lt_of_mem hit).trans_le ht
  have he (ω : Ω) :
      (∫ ω', volumeSq ((A ω).updateRow i (A ω' i)) T *
        volumeSq ((A ω).updateRow i (A ω' i)) U ∂μ) =
      ((n - (T.erase i).card : ℕ) : ℝ) * volumeSq (A ω) (T.erase i) * volumeSq (A ω) U := by
    simp_rw [volume_unchanged _ hiu, integral_mul_const]
    have hh := (volume_integrals (hiso i) (hsg i) (A ω) (T.erase i) (notMem_erase i T) hk).1
    rw [insert_erase hit] at hh
    rw [hh]
  have hcard : n.descFactorial T.card =
      (n - (T.erase i).card) * n.descFactorial (T.erase i).card := by
    rw [← Nat.descFactorial_succ, card_erase_add_one hit]
  simp only [normalVolume, div_mul_div_comm, integral_div]
  rw [h.2]
  simp_rw [he, mul_assoc, integral_const_mul]
  rw [hcard, Nat.cast_mul, mul_assoc]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.sub_pos_of_lt hk).ne')

/-- Squared volume gains a factor of at most d(d+2) in its second moment
when the orthogonal complement has dimension d. -/
lemma volume_second (T : Finset (Fin m)) (ht : T.card ≤ n) :
    (∫ ω, volumeSq (A ω) T ^ 2 ∂μ) ≤
      (n.descFactorial T.card : ℝ) * ((n+2).descFactorial T.card : ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp [volumeSq]
  | @insert i T hit ih =>
    rw [card_insert_of_notMem hit] at ht ⊢
    have h := integrate_row hi (fun j => (hsg j).aemeasurable) i
      (f := fun B => volumeSq B (insert i T) ^ 2)
      ((measurable_volumeSq n (insert i T)).pow_const 2) (volumeSq_memLp hsg _).integrable_sq
    let d : ℝ := ↑(n-T.card)
    rw [h.2]
    refine (integral_mono h.1 ((volumeSq_memLp hsg T).integrable_sq.const_mul (d*(d+2)))
      (fun ω => (volume_integrals (hiso i) (hsg i) (A ω) T hit ht).2)).trans ?_
    rw [integral_const_mul]
    have hd : 0 ≤ d := by unfold d; positivity
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity : 0 ≤ d*(d+2))).trans_eq ?_
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, show n+2-T.card = n-T.card+2 by omega]
    push_cast
    unfold d
    ring

theorem normalVolume_second (T : Finset (Fin m)) (ht : T.card ≤ n) :
    (∫ ω, normalVolume A T ω ^ 2 ∂μ) ≤
      ((n+2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ) := by
  have hd : 0 < (n.descFactorial T.card : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr ht
  simp only [normalVolume, div_pow, integral_div]
  rw [div_le_iff₀ (by positivity)]
  refine (volume_second hi hiso hsg T ht).trans_eq ?_
  field_simp

end VolumeAverage

section Decompose

open MeasureTheory Finset

variable {m n : ℕ} {Ω : Type*}

/-- The alternating sum of normalised volumes on the subsets of D. -/
noncomputable def centred (w : Finset (Fin m) → Ω → ℝ) (D : Finset (Fin m)) (ω : Ω) : ℝ :=
  ∑ T ∈ D.powerset, (-1 : ℝ)^(D.card - T.card) * w T ω

/-- Pair each subset not containing i with the subset obtained by inserting i. -/
private lemma alternating_insert {D : Finset (Fin m)} {i : Fin m} (hi : i ∉ D)
    (f : Finset (Fin m) → ℝ) :
    (∑ T ∈ (insert i D).powerset, (-1 : ℝ)^((insert i D).card - T.card) * f T) =
    ∑ T ∈ D.powerset, (-1 : ℝ)^(D.card - T.card) * (f (insert i T) - f T) := by
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have hsub := mem_powerset.mp hT
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hi, card_insert_of_notMem (notMem_mono hsub hi),
    Nat.add_sub_add_right, show D.card + 1 - T.card = D.card - T.card + 1 by omega, pow_succ]
  ring

/-- Recover each volume by summing its centred parts. -/
theorem centred_sum (w : Finset (Fin m) → Ω → ℝ) (D : Finset (Fin m)) (ω : Ω) :
    w D ω = ∑ T ∈ D.powerset, centred w T ω := by
  induction D using Finset.induction_on generalizing w with
  | empty => simp [centred]
  | @insert i D hi ih =>
    let u := fun T ω => w (insert i T) ω - w T ω
    have hc : ∀ T ∈ D.powerset, centred w (insert i T) ω = centred u T ω :=
      fun T hT => alternating_insert (notMem_mono (mem_powerset.mp hT) hi) (fun U => w U ω)
    rw [sum_powerset_insert hi, ← ih w, sum_congr rfl hc, ← ih u]
    exact (add_sub_cancel _ _).symm

variable [MeasurableSpace Ω] {μ : Measure Ω} {w : Finset (Fin m) → Ω → ℝ}
  (hw : ∀ T : Finset (Fin m), T.card ≤ n → MemLp (w T) 2 μ)

include hw

theorem centred_memLp {D : Finset (Fin m)} (hd : D.card ≤ n) : MemLp (centred w D) 2 μ :=
  memLp_finsetSum D.powerset fun T hT =>
    (hw T ((card_le_card (mem_powerset.mp hT)).trans hd)).const_mul _

private lemma integral_centred_mul {D : Finset (Fin m)} (hd : D.card ≤ n)
    {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    (∫ ω, centred w D ω * g ω ∂μ) =
      ∑ T ∈ D.powerset, (-1 : ℝ)^(D.card - T.card) * ∫ ω, w T ω * g ω ∂μ := by
  simp only [centred, sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun T hT =>
      ((hw T ((card_le_card (mem_powerset.mp hT)).trans hd)).integrable_mul hg).const_mul _

variable (hprod : ∀ T U : Finset (Fin m), T.card ≤ n → U.card ≤ n → ∀ i ∈ T, i ∉ U →
    (∫ ω, w T ω * w U ω ∂μ) = ∫ ω, w (T.erase i) ω * w U ω ∂μ)

include hprod

private lemma centred_orthogonal_of_not_subset {D E : Finset (Fin m)}
    (hd : D.card ≤ n) (he : E.card ≤ n) (hne : ¬ D ⊆ E) :
    (∫ ω, centred w D ω * centred w E ω ∂μ) = 0 := by
  obtain ⟨i, hi, hiE⟩ := Finset.not_subset.mp hne
  simp_rw [mul_comm (centred w D _)]
  rw [integral_centred_mul hw he (centred_memLp hw hd)]
  refine sum_eq_zero fun U hU => mul_eq_zero_of_right _ ?_
  have hsub := mem_powerset.mp hU
  have hu := (card_le_card hsub).trans he
  simp_rw [mul_comm (w U _)]
  rw [integral_centred_mul hw hd (hw U hu)]
  have hp := alternating_insert (notMem_erase i D) (fun T => ∫ ω, w T ω * w U ω ∂μ)
  rw [insert_erase hi] at hp
  rw [hp]
  refine sum_eq_zero fun T hT => mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
  have ht := mem_powerset.mp hT
  have hit : insert i T ⊆ D := insert_subset hi (ht.trans (erase_subset _ _))
  have h := hprod _ _ ((card_le_card hit).trans hd) hu i (mem_insert_self _ _)
    (notMem_mono hsub hiE)
  rwa [erase_insert (notMem_mono ht (notMem_erase _ _))] at h

/-- Removing a row unique to one index set leaves the mixed moment unchanged,
so the corresponding terms in the alternating sum cancel. -/
theorem centred_orthogonal {D E : Finset (Fin m)}
    (hd : D.card ≤ n) (he : E.card ≤ n) (hne : D ≠ E) :
    (∫ ω, centred w D ω * centred w E ω ∂μ) = 0 := by
  by_cases h : D ⊆ E
  · simp_rw [mul_comm (centred w D _)]
    exact centred_orthogonal_of_not_subset hw hprod he hd (fun h' => hne (Subset.antisymm h h'))
  · exact centred_orthogonal_of_not_subset hw hprod hd he h

/-- The second moment of a finite linear combination is its diagonal sum. -/
theorem centred_second (s : Finset (Finset (Fin m))) (hs : ∀ D ∈ s, D.card ≤ n)
    (c : Finset (Fin m) → ℝ) :
    (∫ ω, (∑ D ∈ s, c D * centred w D ω)^2 ∂μ) =
      ∑ D ∈ s, c D ^ 2 * ∫ ω, centred w D ω ^ 2 ∂μ := by
  have hint : ∀ D ∈ s, ∀ E ∈ s,
      Integrable (fun ω => c D * centred w D ω * (c E * centred w E ω)) μ :=
    fun D hD E hE => ((centred_memLp hw (hs D hD)).const_mul _).integrable_mul
      ((centred_memLp hw (hs E hE)).const_mul _)
  simp_rw [pow_two, sum_mul_sum]
  rw [integral_finsetSum s (fun D hD => integrable_finsetSum s (hint D hD))]
  refine sum_congr rfl fun D hD => ?_
  rw [integral_finsetSum s (hint D hD), sum_eq_single_of_mem D hD]
  · simp_rw [mul_mul_mul_comm (c D) _ (c D), integral_const_mul]
  · intro E hE hne
    simp_rw [mul_mul_mul_comm (c D) _ (c E), integral_const_mul,
      centred_orthogonal hw hprod (hs D hD) (hs E hE) hne.symm, mul_zero]

end Decompose

section MinorExpansion

open scoped Matrix

variable {m n : ℕ}

/-- The extra zero roots of the row Gram matrix shift the coefficient
index by m − n. Its principal minors are the squared row volumes. -/
theorem coeff_gram_charpoly (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    {k : ℕ} (hk : k ≤ n) :
    (Aᵀ * A).charpoly.coeff (n - k) =
      (-1 : ℝ)^k * ∑ T ∈ Finset.univ.powersetCard k, volumeSq A T := by
  have hc := Matrix.charpoly_coeff_eq_sum_minors (A * Aᵀ) k (by simpa using hk.trans hnm)
  rw [Matrix.charpoly_mul_comm_of_le A Aᵀ (by simpa using hnm)] at hc
  simp only [Fintype.card_fin] at hc
  rw [show m - k = n - k + (m - n) by omega, Polynomial.coeff_X_pow_mul] at hc
  exact hc

/-- Expand the characteristic polynomial of the column Gram matrix as a
sum over subsets of the rows, grouped by the number of rows selected. -/
theorem eval_gram_charpoly (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) (x : ℝ) :
    (Aᵀ * A).charpoly.eval x =
      ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ n),
        (-1 : ℝ)^T.card * x^(n - T.card) * volumeSq A T := by
  let rows := (Finset.univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ n)
  have hcard : ∀ T ∈ rows, T.card ∈ Finset.range (n + 1) :=
    fun _ hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2)
  rw [Polynomial.eval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    ← Finset.sum_range_reflect, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hcard]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hf : rows.filter (fun T => T.card = k) = Finset.univ.powersetCard k := by
    ext T
    simp only [rows, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    grind
  rw [Nat.add_sub_cancel, coeff_gram_charpoly hnm A hkn, hf, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [(Finset.mem_powersetCard.mp hT).2, mul_right_comm]

end MinorExpansion

section Transform

open Polynomial Finset

variable {m n : ℕ}

/-- Expand the product of the identical row operators by the subset
of factors contributing a derivative. -/
private lemma evolve_powerset (S : Finset (Fin m)) (p : Polynomial ℝ) :
    evolve S.card p =
      ∑ U ∈ S.powerset, ((-1 : ℝ) ^ U.card) • derivative^[U.card] p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, evolve_succ, ih, map_sum, ← sum_sub_distrib,
      sum_powerset_insert hi, ← sum_add_distrib]
    apply sum_congr rfl
    intro U hU
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hU) hi), pow_succ,
      Function.iterate_succ_apply', map_smul]
    simp [sub_eq_add_neg]

private lemma eval_evolve_powerset (S : Finset (Fin m)) (n : ℕ) (x : ℝ) :
    (evolve S.card (X ^ n)).eval x =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * x ^ (n - U.card) *
        (n.descFactorial U.card : ℝ) := by
  rw [evolve_powerset, eval_finsetSum]
  apply sum_congr rfl
  intro U _
  rw [iterate_derivative_X_pow_eq_C_mul, smul_eq_C_mul, eval_mul, eval_C, eval_mul,
    eval_C, eval_pow, eval_X]
  ring

/-- Sum all polynomial weights indexed by supersets of a fixed D. -/
private lemma sum_supersets (x : ℝ) (D : Finset (Fin m)) (n : ℕ) :
    (∑ T ∈ ((univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ n)).filter (D ⊆ ·),
      (-1 : ℝ) ^ T.card * x ^ (n - T.card) * (n.descFactorial T.card : ℝ)) =
      (-1 : ℝ) ^ D.card * (n.descFactorial D.card : ℝ) *
        (evolve (m - D.card) (X ^ (n - D.card))).eval x := by
  let S := (univ : Finset (Fin m)) \ D
  have hS : S.card = m - D.card := by simp [S, card_sdiff_of_subset (subset_univ D)]
  rw [← hS, eval_evolve_powerset, mul_sum]
  calc
    _ = ∑ T ∈ (univ : Finset (Fin m)).powerset.filter (D ⊆ ·),
        (-1 : ℝ) ^ T.card * x ^ (n - T.card) * (n.descFactorial T.card : ℝ) := by
      apply sum_subset (filter_subset_filter _ (filter_subset _ _))
      intro T hT hnot
      have ht : n < T.card := lt_of_not_ge fun h =>
        hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hT).1, h⟩, (mem_filter.mp hT).2⟩)
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr ht]
    _ = _ := by
      refine sum_bij' (fun T _ => T \ D) (fun U _ => U ∪ D) ?_ ?_ ?_ ?_ ?_
      · intro T _
        exact mem_powerset.mpr (sdiff_subset_sdiff (subset_univ T) (Subset.refl _))
      · intro U _
        exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), subset_union_right⟩
      · exact fun T hT => sdiff_union_of_subset (mem_filter.mp hT).2
      · intro U hU
        exact union_sdiff_cancel_right
          (disjoint_of_subset_left (mem_powerset.mp hU) disjoint_sdiff_self_left)
      · intro T hT
        have hDT := (mem_filter.mp hT).2
        have hcard := card_le_card hDT
        rw [card_sdiff_of_subset hDT, Nat.sub_sub, Nat.add_sub_of_le hcard,
          ← Nat.descFactorial_mul_descFactorial hcard, Nat.cast_mul,
          show (-1 : ℝ)^T.card = (-1)^D.card * (-1)^(T.card - D.card) by
            rw [← pow_add, Nat.add_sub_of_le hcard]]
        ring

/-- Pass from the squared volumes w, normalised by falling factorials,
to their centred contributions z in the characteristic polynomial. -/
theorem transform (_hnm : n ≤ m) (x : ℝ) (w z : Finset (Fin m) → ℝ)
    (hw : ∀ T : Finset (Fin m), T.card ≤ n → w T = ∑ D ∈ T.powerset, z D) :
    (∑ T ∈ (univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ n),
      (-1 : ℝ) ^ T.card * x ^ (n - T.card) * ((n.descFactorial T.card : ℝ) * w T)) =
    ∑ D ∈ (univ : Finset (Fin m)).powerset.filter (fun D => D.card ≤ n),
      ((-1 : ℝ) ^ D.card * (n.descFactorial D.card : ℝ) *
        (evolve (m - D.card) (X ^ (n - D.card))).eval x) * z D := by
  let F := (univ : Finset (Fin m)).powerset.filter (fun T => T.card ≤ n)
  let f (T : Finset (Fin m)) := (-1 : ℝ) ^ T.card * x ^ (n - T.card) * (n.descFactorial T.card : ℝ)
  calc
    _ = ∑ T ∈ F, ∑ D ∈ F, if D ⊆ T then f T * z D else 0 := by
      apply sum_congr rfl
      intro T hT
      have ht := (mem_filter.mp hT).2
      have hF : F.filter (· ⊆ T) = T.powerset := by
        ext D
        simp only [F, mem_filter, mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨⟨subset_univ _, (card_le_card h).trans ht⟩, h⟩⟩
      rw [← sum_filter, hF, ← mul_sum, hw T ht, ← mul_assoc]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro D _
      rw [← sum_filter, ← sum_mul, ← sum_supersets]

end Transform

section Thinning

open Finset

/-- Retain each member of S independently with probability v. The weight
of a given subset D surviving is `v ^ D.card`. -/
private lemma bernoulli_thinning {m : ℕ} (v : ℝ) (S : Finset (Fin m))
    (z : Finset (Fin m) → ℝ) :
    ∑ T ∈ S.powerset, v ^ T.card * (1 - v) ^ (S.card - T.card) *
        (∑ D ∈ T.powerset, z D) =
      ∑ D ∈ S.powerset, v ^ D.card * z D := by
  induction S using Finset.induction_on generalizing z with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_powerset_insert ha, sum_powerset_insert ha, ← sum_add_distrib, ← sum_add_distrib]
    have h := ih (fun D => z D + v * z (insert a D))
    refine Eq.trans ?_ (h.trans ?_)
    · apply sum_congr rfl
      intro T hT
      have hTS := mem_powerset.mp hT
      have hnot := notMem_mono hTS ha
      have hcard : S.card + 1 - T.card = S.card - T.card + 1 := by
        have := card_le_card hTS
        omega
      rw [card_insert_of_notMem ha, card_insert_of_notMem hnot, sum_powerset_insert hnot,
        sum_add_distrib, ← mul_sum, Nat.add_sub_add_right,
        hcard, pow_succ, pow_succ]
      ring
    · apply sum_congr rfl
      intro D hD
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hD) ha), pow_succ]
      ring

/-- The factor (1-v)² shifts the binomial sum from n to n+2. -/
private lemma thinning_normalizer {m n : ℕ} (S : Finset (Fin m)) (hS : S.card = n)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (1 - v) ^ 2 * (∑ T ∈ S.powerset, v ^ T.card * (1 - v) ^ (n - T.card) *
        (((n + 2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ))) ≤ 1 := by
  have hv₁ := sub_nonneg.mpr hv'
  rw [sum_powerset, hS, mul_sum]
  calc
    _ = ∑ i ∈ range (n + 1), v ^ i * (1 - v) ^ (n + 2 - i) * ((n+2).choose i : ℝ) := by
      apply sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      have hc : 0 < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hin
      have hf : 0 < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
      rw [sum_powersetCard i S (fun j => v ^ j * (1 - v) ^ (n-j) *
        (((n + 2).descFactorial j : ℝ) / (n.descFactorial j : ℝ))),
        nsmul_eq_mul, hS, show n + 2 - i = (n - i) + 2 by omega, pow_add,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul, Nat.cast_mul]
      field_simp
    _ ≤ ∑ i ∈ range (n + 2 + 1), v ^ i * (1 - v) ^ (n + 2 - i) * ((n+2).choose i : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = 1 := by rw [← add_pow, add_sub_cancel, one_pow]

private lemma thinning_fixed {m n : ℕ} {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (z : Finset (Fin m) → ℝ) (hw : ∀ T : Finset (Fin m), T.card ≤ n →
      ∑ D ∈ T.powerset, z D ≤ ((n + 2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ))
    (S : Finset (Fin m)) (hS : S.card = n) :
    (1 - v) ^ 2 * (∑ D ∈ S.powerset, v ^ D.card * z D) ≤ 1 := by
  have hv₁ := sub_nonneg.mpr hv'
  rw [← bernoulli_thinning, hS]
  refine le_trans ?_ (thinning_normalizer S hS hv hv')
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun T hT => ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (hw T ((card_le_card (mem_powerset.mp hT)).trans_eq hS))
    (by positivity)

/-- The fraction of n-subsets of m rows containing a prescribed D. -/
private lemma thinning_weight {m n : ℕ} (hnm : n ≤ m)
    (D : Finset (Fin m)) (hd : D.card ≤ n) :
    (m.choose n : ℝ) * ((n.descFactorial D.card : ℝ) / (m.descFactorial D.card : ℝ)) =
      (((univ.powersetCard n).filter (D ⊆ ·)).card : ℝ) := by
  have hc : 0 < (m.choose D.card : ℝ) := by exact_mod_cast Nat.choose_pos (hd.trans hnm)
  have hf : 0 < (D.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D.card
  rw [card_filter_powersetCard_subset D univ n (subset_univ D) hd, card_univ, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul]
  field_simp
  exact_mod_cast Nat.choose_mul (n := m) hd

/-- Choose an n-subset of the rows uniformly, then retain each selected
row independently with probability v. Averaging the squared-volume
bounds gives the generating-function inequality. -/
theorem thinning {m n : ℕ} (hnm : n ≤ m) {v : ℝ} (hv : 0 < v) (hv' : v < 1)
    (z : Finset (Fin m) → ℝ) (hz : ∀ D, 0 ≤ z D)
    (hw : ∀ T : Finset (Fin m), T.card ≤ n →
      ∑ D ∈ T.powerset, z D ≤ ((n + 2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ)) :
    (1 - v) ^ 2 * (∑ D ∈ (univ : Finset (Fin m)).powerset.filter (fun D => D.card ≤ n),
      (n.descFactorial D.card : ℝ) / (m.descFactorial D.card : ℝ) * v ^ D.card * z D) ≤ 1 := by
  let F := (univ : Finset (Fin m)).powerset.filter (fun D => D.card ≤ n)
  let U := (univ : Finset (Fin m)).powersetCard n
  have hc : 0 < (m.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hnm
  apply le_of_mul_le_mul_left _ hc
  rw [mul_left_comm, mul_sum]
  calc
    _ = (1 - v) ^ 2 * (∑ D ∈ F, ∑ S ∈ U, if D ⊆ S then v ^ D.card * z D else 0) := by
      congr 1
      apply sum_congr rfl
      intro D hD
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
        thinning_weight hnm D (mem_filter.mp hD).2, mul_assoc]
    _ = ∑ S ∈ U, (1 - v) ^ 2 * (∑ D ∈ F, if D ⊆ S then v ^ D.card * z D else 0) := by
      rw [sum_comm, mul_sum]
    _ ≤ ∑ _S ∈ U, (1 : ℝ) := by
      apply sum_le_sum
      intro S hS
      rw [← sum_filter]
      refine le_trans ?_ (thinning_fixed hv.le hv'.le z hw S (mem_powersetCard.mp hS).2)
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (sq_nonneg _)
      · exact fun D hD => mem_powerset.mpr (mem_filter.mp hD).2
      · exact fun D _ _ => mul_nonneg (by positivity) (hz D)
    _ = _ := by simp [U]

end Thinning

section WeightedSecond

open Polynomial Finset Real

variable {m n : ℕ} {s : ℝ}

/-- Move the falling factorials in the coefficient into the weights
of the thinning estimate. -/
private lemma coefficient_sq (hnm : n ≤ m) (hs : 0 < s)
    {j : ℕ} (hj : j ≤ n) {r : ℝ}
    (h₀ : let x := (√m + √n + s)^2
          √(m.descFactorial j) * √(n.descFactorial j) *
            (evolve (m-j) (X^(n-j))).eval x ≤ r^j * (evolve m (X^n)).eval x) :
    let x := (√m + √n + s)^2
    ((-1 : ℝ) ^ j * (n.descFactorial j : ℝ) * (evolve (m - j) (X ^ (n - j))).eval x)^2 ≤
      (n.descFactorial j : ℝ) / (m.descFactorial j : ℝ) * (r ^ 2) ^ j * ((evolve m (X ^ n)).eval x)^2 := by
  intro x
  have hp : 0 ≤ (evolve (m - j) (X ^ (n - j))).eval x := by
    rcases hj.eq_or_lt with h | h
    · simp [h]
    · have hx : (√(m - j : ℕ) + √(n - j : ℕ)) ^ 2 < x := by
        exact pow_lt_pow_left₀ (lt_of_le_of_lt (show √(m-j : ℕ) + √(n-j : ℕ) ≤ √m + √n by
          gcongr <;> exact Nat.sub_le _ _) (lt_add_of_pos_right _ hs)) (by positivity) (by decide)
      exact (evolve_X_pow_pos (by omega) (Nat.sub_le_sub_right hnm j) le_rfl hx).le
  have h := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
    mul_pow, ← pow_mul, mul_comm j, pow_mul] at h
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm j, pow_mul, neg_sq, one_pow, one_pow, one_mul]
  have hm : 0 < (m.descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hj.trans hnm)
  have hn' : 0 < (n.descFactorial j : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hj
  apply le_of_mul_le_mul_left _ hm
  field_simp
  exact h

/-- The orthogonal expansion has a controlled second moment whenever
the normalised volume moments satisfy the subset bounds. -/
theorem weighted_second_of_ratio (hnm : n ≤ m) (hs : 0 < s)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hprod : let x := (√m + √n + s)^2
             ∀ j ≤ n, √(m.descFactorial j) * √(n.descFactorial j) *
               (evolve (m-j) (X^(n-j))).eval x ≤ r^j * (evolve m (X^n)).eval x)
    (z : Finset (Fin m) → ℝ) (hz : ∀ D, 0 ≤ z D)
    (hw : ∀ T : Finset (Fin m), T.card ≤ n →
      ∑ D ∈ T.powerset, z D ≤ ((n + 2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ)) :
    let x := (√m + √n + s) ^ 2
    (1 - r ^ 2) ^ 2 * (∑ D ∈ (univ : Finset (Fin m)).powerset.filter (fun D => D.card ≤ n),
      ((-1 : ℝ) ^ D.card * (n.descFactorial D.card : ℝ) *
        (evolve (m - D.card) (X ^ (n - D.card))).eval x) ^ 2 * z D) ≤
      ((evolve m (X ^ n)).eval x) ^ 2 := by
  intro x
  let q := (evolve m (X ^ n)).eval x
  have hr₂ : r ^ 2 < 1 := pow_lt_one₀ hr.le hr' (by decide)
  have h := thinning hnm (pow_pos hr 2) hr₂ z hz hw
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg q) h)
  rw [mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun D hD => ?_) (sq_nonneg _)
  rw [mul_right_comm _ (z D)]
  have hj := (mem_filter.mp hD).2
  exact mul_le_mul_of_nonneg_right (coefficient_sq hnm hs hj (hprod _ hj)) (hz D)

theorem weighted_second (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s)
    (z : Finset (Fin m) → ℝ) (hz : ∀ D, 0 ≤ z D)
    (hw : ∀ T : Finset (Fin m), T.card ≤ n →
      ∑ D ∈ T.powerset, z D ≤ ((n + 2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ)) :
    let r := edgeRatio m n s
    let x := (√m + √n + s) ^ 2
    (1 - r ^ 2) ^ 2 * (∑ D ∈ (univ : Finset (Fin m)).powerset.filter (fun D => D.card ≤ n),
      ((-1 : ℝ) ^ D.card * (n.descFactorial D.card : ℝ) *
        (evolve (m - D.card) (X ^ (n - D.card))).eval x) ^ 2 * z D) ≤
      ((evolve m (X ^ n)).eval x) ^ 2 := by
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  exact weighted_second_of_ratio hnm hs hr hr'
    (fun _ hj => laguerre_product_edge hn hnm hj hs) z hz hw

end WeightedSecond

section SecondMoment

open MeasureTheory Polynomial Finset
open scoped Matrix

variable {m n : ℕ} {Ω : Type*}

/-- Expand the unnormalised characteristic polynomial in centred volumes.
Each coefficient is a falling factorial times a lower-degree Laguerre polynomial. -/
theorem centred_expansion (hnm : n ≤ m) (A : Ω → Matrix (Fin m) (Fin n) ℝ) (x : ℝ) (ω : Ω) :
    ((A ω)ᵀ * A ω).charpoly.eval x =
      ∑ D ∈ (univ : Finset (Fin m)).powerset.filter (fun D => D.card ≤ n),
        ((-1 : ℝ)^D.card * (n.descFactorial D.card : ℝ) *
          (evolve (m - D.card) (X ^ (n - D.card))).eval x) * centred (normalVolume A) D ω := by
  rw [eval_gram_charpoly hnm (A ω) x]
  refine Eq.trans ?_ (transform hnm x (fun T => normalVolume A T ω)
    (fun D => centred (normalVolume A) D ω) (fun T _ => centred_sum _ T ω))
  refine sum_congr rfl fun T hT => ?_
  have h : 0 < (n.descFactorial T.card : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (mem_filter.mp hT).2
  rw [normalVolume, mul_div_cancel₀ _ h.ne']

variable [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Matrix (Fin m) (Fin n) ℝ}

variable (hn : 1 ≤ n) (hnm : n ≤ m) {s : ℝ} (hs : 0 < s)
    (hw : ∀ T : Finset (Fin m), T.card ≤ n → MemLp (normalVolume A T) 2 μ)
    (hprod : ∀ T U : Finset (Fin m), T.card ≤ n → U.card ≤ n → ∀ i ∈ T, i ∉ U →
      (∫ ω, normalVolume A T ω * normalVolume A U ω ∂μ) =
        ∫ ω, normalVolume A (T.erase i) ω * normalVolume A U ω ∂μ)
    (hw2 : ∀ T : Finset (Fin m), T.card ≤ n → (∫ ω, (normalVolume A T ω)^2 ∂μ) ≤
      ((n+2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ))

include hn hnm hs hw hprod hw2

/-- Orthogonality reduces the determinant second moment to a weighted sum.
The input volume bounds control each partial sum of the squared components. -/
theorem second_of_volumes_ratio {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hratio : let x := (√m + √n + s)^2
              ∀ j ≤ n, √(m.descFactorial j) * √(n.descFactorial j) *
                (evolve (m-j) (X^(n-j))).eval x ≤ r^j * (evolve m (X^n)).eval x) :
    (1 - r ^ 2)^2 * (∫ ω, (detRatio A ((√m + √n + s)^2) ω)^2 ∂μ) ≤ 1 := by
  let z := fun D => ∫ ω, centred (normalVolume A) D ω ^ 2 ∂μ
  have hz : ∀ D, 0 ≤ z D := fun _ => integral_nonneg (fun _ => sq_nonneg _)
  have hpartial : ∀ T : Finset (Fin m), T.card ≤ n →
      ∑ D ∈ T.powerset, z D ≤ ((n+2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ) := by
    intro T ht
    have h := centred_second hw hprod T.powerset
      (fun _ hD => (card_le_card (mem_powerset.mp hD)).trans ht) (fun _ => 1)
    simp only [one_pow, one_mul, ← centred_sum] at h
    exact h.ge.trans (hw2 T ht)
  let x := (√m + √n + s)^2
  have hx : (√m + √n)^2 ≤ x := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hs.le) 2
  have hp := (evolve_X_pow_bounds hn hnm le_rfl hx).1
  simp only [detRatio, div_pow, integral_div]
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos hp 2), one_mul]
  simp_rw [centred_expansion hnm A]
  rw [centred_second hw hprod _ (fun _ hD => (mem_filter.mp hD).2)]
  exact weighted_second_of_ratio hnm hs hr hr' hratio z hz hpartial

theorem second_of_volumes :
    (1 - edgeRatio m n s ^ 2)^2 * (∫ ω, (detRatio A ((√m + √n + s)^2) ω)^2 ∂μ) ≤ 1 := by
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  exact second_of_volumes_ratio hn hnm hs hw hprod hw2 hr hr'
    (fun _ hj => laguerre_product_edge hn hnm hj hs)

end SecondMoment

section Survival

open MeasureTheory ProbabilityTheory NLAlib Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s : ℝ}
  (hn : 1 ≤ n) (hnm : n ≤ m)
  (hi : iIndepFun (fun i ω => A ω i) μ)
  (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
  (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hn hnm hi hiso hsg

/-- The determinant second moment from the orthogonal expansion in row volumes. -/
theorem determinant_second (hs : 0 < s) :
    (1 - edgeRatio m n s ^ 2)^2 * (∫ ω, (detRatio A ((√m + √n + s)^2) ω)^2 ∂μ) ≤ 1 :=
  second_of_volumes hn hnm hs (normalVolume_memLp hsg)
    (normalVolume_erase hi hiso hsg) (normalVolume_second hi hiso hsg)

/-- A dimension-dependent lower bound for the strict success probability. -/
theorem determinant_survival (hs : 0 < s) :
    (1 - edgeRatio m n s ^ 2)^2 ≤ μ.real (below A s) :=
  survival (detRatio_memLp hsg _) (stopped_determinant hn hnm hi hiso hsg hs.le)
    (determinant_second hn hnm hi hiso hsg hs)

/-- Retaining the exact last Laguerre ratio strengthens the survival
probability near the upper edge. -/
theorem sharp_survival (hs : 0 < s) :
    (1 - sharpRatio m n ((√m + √n + s)^2) ^ 2)^2 ≤ μ.real (below A s) := by
  obtain ⟨hr, hle, hprod⟩ := sharp_ratio hn hnm hs
  exact survival (detRatio_memLp hsg _) (stopped_determinant hn hnm hi hiso hsg hs.le)
    (second_of_volumes_ratio hn hnm hs (normalVolume_memLp hsg)
      (normalVolume_erase hi hiso hsg) (normalVolume_second hi hiso hsg)
      hr (hle.trans_lt (edgeRatio_spec hn hnm hs).2.1) hprod)

theorem upper_of_survival (hs : 0 < s)
    (h : 1 - exp (-(s^2)/2) ≤ (1 - edgeRatio m n s ^ 2)^2) :
    (μ {ω | singularValues (A ω) 0 ≥ √m + √n + s}).toReal ≤ exp (-(s^2)/2) :=
  (upper_iff_below hsg).mpr (h.trans (determinant_survival hn hnm hi hiso hsg hs))

/-- In the near-edge regime only the radial estimate is still required. -/
theorem near_of_radial (hs : 0 < s) (hs' : s < 1) (hj : displacement s (edgeRatio m n s) < 4/3)
    (hradial : let r := edgeRatio m n s
               let h := ((√m + √n) / (√m * √n)) ^ (2/3 : ℝ)
               let z := (1-r) / (h * √r)
               μ.real (below A s) < 1 - exp (-(s^2)/2) → z^2 ≤ 1.59 →
               h * (nearBound z)^4 ≤
                 (∫ ω in below A s, √(detRatio A ((√m + √n + s)^2) ω) ∂μ)^4) :
    (μ {ω | singularValues (A ω) 0 ≥ √m + √n + s}).toReal ≤ exp (-(s^2)/2) :=
  near_of_moments hn hnm hsg hs hs' hj (detRatio_memLp hsg _)
    (stopped_determinant hn hnm hi hiso hsg hs.le)
    (determinant_second hn hnm hi hiso hsg hs) hradial

end Survival

end SubGaussian.UpperTails
