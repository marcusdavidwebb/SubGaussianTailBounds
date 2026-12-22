import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import NLAlib.ForMathlib.LinearAlgebra.Matrix.CauchyBinet
import SingularValueBounds.UnitUpper.Perturbation
import SingularValueBounds.UnitUpper.Reference
import SingularValueBounds.UnitUpper.RootOrder
import SingularValueBounds.UnitUpper.Translations

/-! # Mixed differences, projected minors and signed decompositions -/

namespace SubGaussian.UpperTails

section MixedCost

open Polynomial Finset
open scoped Matrix

variable {n : ℕ}

/-- Evaluate the mixed polynomial at y relative to the common mean polynomial. -/
noncomputable def normalizedMixed (m : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (y : ℝ) :
    ShiftAlg n →ₗ[ℝ] ℝ where
  toFun P := (mixedPoly 0 P).eval y / (mixedPoly 0 ((1 + delta S)^m)).eval y
  map_add' P Q := by rw [map_add, eval_add, add_div]
  map_smul' c P := by
    rw [map_smul, smul_eq_C_mul, eval_mul, eval_C, RingHom.id_apply, smul_eq_mul, mul_div_assoc]

theorem normalizedMixed_apply (m : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (y : ℝ) (P : ShiftAlg n) :
    normalizedMixed m S y P = (mixedPoly 0 P).eval y / (mixedPoly 0 ((1 + delta S)^m)).eval y := rfl

/-- Cost of a rank-one variation in the common eigenbasis. -/
noncomputable def vectorCost (U : Matrix (Fin n) (Fin n) ℝ) (C v : Fin n → ℝ) : ℝ :=
  ∑ j, C j * (v ᵥ* U) j ^ 2

/-- A signed rank-one decomposition with an upper bound on the total cost. -/
def SignedCost (U : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℝ) (V : ι → Fin n → ℝ),
    M = ∑ i, e i • Matrix.vecMulVec (V i) (V i) ∧
      ∑ i, |e i| * vectorCost U C (V i) ≤ b

end MixedCost

section ShiftGram

open Polynomial Finset
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private lemma principal_expansion (M : Matrix ι ι ℝ) :
    M.charpoly = ∑ J ∈ (univ : Finset ι).powerset,
      C ((-1:ℝ)^J.card * (M.submatrix (Subtype.val : J → ι) Subtype.val).det) *
        X^(Fintype.card ι - J.card) := by
  have hcard : ∀ J ∈ (univ : Finset ι).powerset, J.card ∈ range (Fintype.card ι+1) :=
    fun J _ => mem_range.mpr (Nat.lt_succ_of_le J.card_le_univ)
  rw [M.charpoly.as_sum_range_C_mul_X_pow, Matrix.charpoly_natDegree_eq_dim,
    ← sum_range_reflect, ← sum_fiberwise_of_maps_to (g := Finset.card) hcard]
  refine sum_congr rfl fun j hj => ?_
  have hf : (univ : Finset ι).powerset.filter (fun J => J.card = j) =
      univ.powersetCard j := by ext; simp [mem_powersetCard]
  rw [Nat.add_sub_cancel, Matrix.charpoly_coeff_eq_sum_minors _ _
    (Nat.le_of_lt_succ (mem_range.mp hj)), hf, mul_sum, map_sum, sum_mul]
  refine sum_congr rfl fun J hJ => ?_
  rw [(mem_powersetCard.mp hJ).2]

private noncomputable def gramTerm (A : Matrix ι (Fin n) ℝ) (J : Finset ι) :=
  C ((-1:ℝ)^J.card * ((A * Aᵀ).submatrix (Subtype.val : J → ι) Subtype.val).det) * X^(n-J.card)

/-- No dimension ordering is needed in this expansion. Oversized minors
vanish by Cauchy–Binet. -/
private lemma gram_expansion (A : Matrix ι (Fin n) ℝ) :
    (Aᵀ * A).charpoly = ∑ J ∈ (univ : Finset ι).powerset, gramTerm A J := by
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card ι) (X_ne_zero (R := ℝ)))
  rw [Matrix.charpoly_mul_comm' Aᵀ A, principal_expansion, Fintype.card_fin, mul_sum, mul_sum]
  refine sum_congr rfl fun J _ => ?_
  unfold gramTerm
  by_cases h : J.card ≤ n
  · rw [mul_left_comm, ← pow_add, mul_left_comm (X ^ Fintype.card ι), ← pow_add,
      show n + (Fintype.card ι - J.card) = Fintype.card ι + (n-J.card) by
        have := J.card_le_univ
        omega]
  · have he : ((A * Aᵀ).submatrix (Subtype.val : J → ι) Subtype.val).det = 0 := by
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.det_mul_eq_sum_powersetCard, powersetCard_eq_empty.mpr
          (by simpa using lt_of_not_ge h), sum_empty]
    simp [he]

private lemma gram_partial (A : Matrix ι (Fin n) ℝ) (S : Finset ι) :
    (∑ i ∈ S, Matrix.vecMulVec (A i) (A i)).charpoly =
      ∑ J ∈ S.powerset, gramTerm A J := by
  let B : Matrix ι (Fin n) ℝ := Matrix.of fun i j => if i ∈ S then A i j else 0
  have he : Bᵀ * B = ∑ i ∈ S, Matrix.vecMulVec (A i) (A i) := by
    ext i j
    simp [B, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, ite_mul,
      mul_ite]
  rw [← he, gram_expansion]
  have hs : S.powerset ⊆ (univ : Finset ι).powerset :=
    powerset_mono.mpr (subset_univ S)
  refine Eq.trans (sum_subset hs ?_).symm (sum_congr rfl ?_)
  · intro J _ hnot
    obtain ⟨i, hi, hnoti⟩ := Finset.not_subset.mp (mt mem_powerset.mpr hnot)
    have hz : ((B * Bᵀ).submatrix (Subtype.val : J → ι) Subtype.val).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero ⟨i,hi⟩
      intro j
      simp [B, Matrix.mul_apply, hnoti]
    simp [gramTerm, hz]
  · intro J hJ
    have hx : (B * Bᵀ).submatrix (Subtype.val : J → ι) (Subtype.val : J → ι) =
        (A * Aᵀ).submatrix (Subtype.val : J → ι) (Subtype.val : J → ι) := by
      ext i j
      simp [B, Matrix.mul_apply, mem_powerset.mp hJ i.property, mem_powerset.mp hJ j.property]
    rw [gramTerm, gramTerm, hx]

omit [Fintype ι] in
private lemma isolate_full_term {M : Type*} [AddCommGroup M] (f g : Finset ι → M)
    (he : ∀ S : Finset ι, ∑ J ∈ S.powerset, f J = ∑ J ∈ S.powerset, g J) (S : Finset ι) :
    f S = g S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h := he S
    have hs : S ∈ S.powerset := mem_powerset.mpr (Subset.refl _)
    have hh : ∑ J ∈ S.powerset.erase S, f J = ∑ J ∈ S.powerset.erase S, g J := by
      refine sum_congr rfl fun J hJ => ih J ?_
      exact (mem_powerset.mp (mem_of_mem_erase hJ)).ssubset_of_ne (mem_erase.mp hJ).1
    rw [← add_sum_erase _ f hs, ← add_sum_erase _ g hs, hh] at h
    exact add_right_cancel h

/-- Mixed rank-one shifts at the zero matrix are precisely the signed
squared volumes, including the case of more rows than columns. -/
theorem mixed_gram (A : Matrix ι (Fin n) ℝ) :
    mixedPoly 0 (∏ i, delta (Matrix.vecMulVec (A i) (A i))) =
      C ((-1:ℝ)^Fintype.card ι * (A * Aᵀ).det) * X^(n-Fintype.card ι) := by
  let D := fun i => delta (Matrix.vecMulVec (A i) (A i))
  have hprod (S : Finset ι) (B : Matrix (Fin n) (Fin n) ℝ) :
      mixedPoly B (∏ i ∈ S, (1+D i)) = (B + ∑ i ∈ S, Matrix.vecMulVec (A i) (A i)).charpoly := by
    induction S using Finset.induction_on generalizing B with
    | empty => simp
    | @insert i S hi ih =>
      unfold D at *
      rw [prod_insert hi, mul_comm, mixedPoly_rank, ih, sum_insert hi, add_assoc]
  have h := isolate_full_term (fun J => mixedPoly 0 (∏ i ∈ J, D i)) (gramTerm A)
    (fun S => by rw [← map_sum, ← prod_one_add, hprod, zero_add, gram_partial]) univ
  let e : (univ : Finset ι) ≃ ι := ⟨Subtype.val, fun i => ⟨i, mem_univ _⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [gramTerm, card_univ] at h
  refine h.trans ?_
  congr 3
  exact Matrix.det_submatrix_equiv_self e (A * Aᵀ)

end ShiftGram

section ProjectedMinors

open Finset
open scoped Matrix

variable {l n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}

/-- Squared volume after retaining the coordinate set J. -/
noncomputable def minorSq (W : Matrix (Fin l) (Fin n) ℝ) (J : Finset (Fin n)) : ℝ :=
  let R := W.submatrix id (Subtype.val : J → Fin n)
  (R * Rᵀ).det

private lemma projected_det (W : Matrix (Fin l) (Fin n) ℝ) (T : Finset (Fin n)) :
    (W * Matrix.diagonal (fun i => if i ∈ T then (0:ℝ) else 1) * Wᵀ).det =
      ∑ J ∈ univ.powersetCard l, if Disjoint T J then minorSq W J else 0 := by
  rw [Matrix.det_mul_eq_sum_powersetCard, Fintype.card_fin]
  refine sum_congr rfl fun J hj => ?_
  let d := fun i => if i ∈ T then (0:ℝ) else 1
  by_cases h : Disjoint T J
  · have he : (W * Matrix.diagonal d).submatrix id (Subtype.val : J → Fin n) =
        W.submatrix id (Subtype.val : J → Fin n) := by
      ext i j
      have hnot := disjoint_left.mp h.symm j.property
      simp [Matrix.mul_diagonal, d, hnot]
    rw [if_pos h, he, minorSq, Matrix.transpose_submatrix]
  · obtain ⟨j, hjT, hjJ⟩ := not_disjoint_iff.mp h
    let e : Fin l ≃ J := Fintype.equivOfCardEq
      (by rw [Fintype.card_fin, Fintype.card_coe, (mem_powersetCard.mp hj).2])
    rw [if_neg h, Matrix.det_mul_eq_det_submatrix_mul_det_submatrix _ _ e]
    refine mul_eq_zero_of_left (Matrix.det_eq_zero_of_column_eq_zero (e.symm ⟨j,hjJ⟩) ?_) _
    intro i
    simp [Matrix.mul_diagonal, hjT]

private lemma projection_matrix (U : Matrix (Fin n) (Fin n) ℝ) (T : Finset (Fin n)) :
    let P := Uᵀ.submatrix (Subtype.val : T → Fin n) id
    Pᵀ * P = U * Matrix.diagonal (fun i => if i ∈ T then 1 else 0) * Uᵀ := by
  intro P
  rw [common_covariance_sum]
  simp only [ite_smul, zero_smul, one_smul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_subtype T (p := (· ∈ T)) (fun _ => Iff.rfl)]
  rfl

/-- Orthogonal basis rows eliminate the corresponding coordinates. The
Schur complement is the Gram matrix of the projected remaining vectors. -/
theorem projected_minors (hU : Uᵀ * U = 1)
    (V : Matrix (Fin l) (Fin n) ℝ) (T : Finset (Fin n)) :
    let P := Uᵀ.submatrix (Subtype.val : T → Fin n) id
    let A := Matrix.fromRows P V
    (A * Aᵀ).det =
      ∑ J ∈ univ.powersetCard l, if Disjoint T J then minorSq (V * U) J else 0 := by
  intro P A
  have ht : P * Pᵀ = 1 := by
    unfold P
    rw [Matrix.transpose_submatrix, Matrix.transpose_transpose,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hU,
      Matrix.submatrix_one _ Subtype.val_injective]
  let d := fun i => if i ∈ T then (1:ℝ) else 0
  have hcomp : Matrix.diagonal (fun i => if i ∈ T then (0:ℝ) else 1) = 1 - Matrix.diagonal d := by
    ext i j
    by_cases he : i = j
    · subst j; simp [d]; split <;> simp
    · simp [Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he]
  unfold A
  rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, ht, Matrix.det_fromBlocks_one₁₁,
    ← projected_det, hcomp, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.transpose_mul]
  have hp : Pᵀ * P = U * Matrix.diagonal d * Uᵀ := projection_matrix U T
  have hu : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  rw [Matrix.mul_assoc V U, ← Matrix.mul_assoc U, hu, Matrix.one_mul,
    Matrix.mul_assoc V Pᵀ, ← Matrix.mul_assoc Pᵀ, hp]
  simp only [Matrix.mul_assoc]

end ProjectedMinors

section MixedRank

open Finset Polynomial
open scoped Matrix

variable {m n l : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}

private lemma mixed_projected (hU : Uᵀ * U = 1) (V : Matrix (Fin l) (Fin n) ℝ)
    (T : Finset (Fin n)) :
    mixedPoly 0 ((∏ i, delta (Matrix.vecMulVec (V i) (V i))) *
      ∏ i ∈ T, delta (Matrix.vecMulVec (Uᵀ i) (Uᵀ i))) =
        C ((-1:ℝ)^(T.card+l) * ∑ J ∈ univ.powersetCard l,
          if Disjoint T J then minorSq (V * U) J else 0) * X^(n-(T.card+l)) := by
  let P := Uᵀ.submatrix (Subtype.val : T → Fin n) id
  let A := Matrix.fromRows P V
  have he := mixed_gram A
  rw [Fintype.prod_sum_type, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
    projected_minors hU V T] at he
  rw [mul_comm, Finset.prod_subtype T (p := (· ∈ T)) (fun _ => Iff.rfl)]
  exact he

private lemma weighted_derivatives (c : Fin n → ℝ) (S : Finset (Fin n)) (m l : ℕ) :
    derivative^[l] (weightedSteps S c (X^m)) =
      ∑ T ∈ S.powerset, ((∏ i ∈ T, -c i) * (m.descFactorial (T.card+l):ℝ)) •
        (X^(m-(T.card+l)) : Polynomial ℝ) := by
  rw [weightedSteps, iterate_derivative_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [iterate_derivative_smul, ← Function.iterate_add_apply, add_comm l,
    iterate_derivative_X_pow_eq_smul, mul_smul]

private lemma mixed_terms (hnm : n ≤ m) (c : Fin n → ℝ) (T : Finset (Fin n))
    (hl : T.card + l ≤ n) (a : ℝ) :
    (m.descFactorial l : ℝ) • (X^(m-n) *
      (((m-l).descFactorial T.card:ℝ) * ∏ i ∈ T, c i) •
        (C ((-1:ℝ)^(T.card+l)*a) * (X^(n-(T.card+l)) : Polynomial ℝ))) =
    (-1:ℝ)^l • a • (((∏ i ∈ T, -c i) * (m.descFactorial (T.card+l):ℝ)) •
      (X^(m-(T.card+l)) : Polynomial ℝ)) := by
  rw [← Nat.descFactorial_mul_descFactorial (show l ≤ T.card+l by omega), Nat.add_sub_cancel,
    Nat.cast_mul, prod_neg, pow_add (-1:ℝ), show m-(T.card+l) = m-n+(n-(T.card+l)) by omega,
    pow_add]
  simp only [smul_eq_C_mul, map_mul]
  ring

/-- Mixed derivatives in arbitrary rank-one directions. The squared minors
are the determinants of the corresponding row Gram matrices, so no ordering
of a column subset is required. -/
theorem mixed_rank_one (hnm : n ≤ m) (hU : Uᵀ * U = 1) (c : Fin n → ℝ)
    (V : Matrix (Fin l) (Fin n) ℝ) :
    let W := V * U
    let S := U * Matrix.diagonal c * Uᵀ
    (m.descFactorial l:ℝ) • ((X:Polynomial ℝ)^(m-n) * mixedPoly 0
      ((1 + delta S)^(m-l) * ∏ i, delta (Matrix.vecMulVec (V i) (V i)))) =
    (-1:ℝ)^l • ∑ J ∈ (univ : Finset (Fin n)).powersetCard l,
      ((W.submatrix id (fun j : J => j.val)) * (W.submatrix id (fun j : J => j.val))ᵀ).det •
        derivative^[l] (weightedSteps (univ \ J) c (X^m)) := by
  intro W S
  let P := ∏ i, delta (Matrix.vecMulVec (V i) (V i))
  let D := fun i => delta (Matrix.vecMulVec (Uᵀ i) (Uᵀ i))
  let F := (univ : Finset (Fin n)).powersetCard l
  let term := fun (T J : Finset (Fin n)) =>
    (m.descFactorial l:ℝ) • ((X:Polynomial ℝ)^(m-n) *
      (((m-l).descFactorial T.card:ℝ) * ∏ i ∈ T, c i) •
        (C ((-1:ℝ)^(T.card+l) * minorSq W J) * X^(n-(T.card+l))))
  have h := shift_expansion (mixedPoly 0) D c
    (fun i Q => mixedPoly_delta_sq 0 Q (Uᵀ i)) univ P (m-l)
  have hs : delta S = ∑ i, c i • D i := by
    unfold S D
    rw [common_covariance_sum, map_sum]
    exact sum_congr rfl fun i _ => map_smul _ _ _
  rw [mul_comm ((1 + delta S)^_), hs, h, Finset.mul_sum, Finset.smul_sum]
  calc
    _ = ∑ T ∈ (univ : Finset (Fin n)).powerset,
        ∑ J ∈ F, if Disjoint T J then term T J else 0 := by
      refine sum_congr rfl fun T _ => ?_
      unfold P D
      rw [mixed_projected hU V T, Finset.mul_sum, map_sum, sum_mul, Finset.smul_sum,
        Finset.mul_sum, Finset.smul_sum]
      refine sum_congr rfl fun J _ => ?_
      split <;> simp [term, W, *]
    _ = _ := by
      rw [sum_comm, Finset.smul_sum]
      refine sum_congr rfl fun J hj => ?_
      have he : (univ : Finset (Fin n)).powerset.filter (fun T => Disjoint T J) =
          (univ \ J).powerset := by
        ext T
        simp [← compl_eq_univ_sdiff, subset_compl_iff_disjoint_right]
      rw [← sum_filter, he, weighted_derivatives, Finset.smul_sum, Finset.smul_sum]
      refine sum_congr rfl fun T ht => ?_
      have hcard := card_le_card (mem_powerset.mp ht)
      rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, (mem_powersetCard.mp hj).2] at hcard
      have hln : l ≤ n := by
        have := J.card_le_univ
        rwa [Fintype.card_fin, (mem_powersetCard.mp hj).2] at this
      exact mixed_terms hnm c T (by omega) (minorSq W J)

end MixedRank

section WeightedGram

open Finset
open scoped Matrix

variable {n l : ℕ}

/-- Cauchy–Binet for a weighted Gram matrix, followed by Hadamard's
bound. The submatrix column indices need no chosen ordering. -/
theorem weighted_gram_bound (W : Matrix (Fin l) (Fin n) ℝ) (C : Fin n → ℝ) (hC : ∀ j, 0 ≤ C j) :
    (∑ J ∈ (univ : Finset (Fin n)).powersetCard l,
      ((W.submatrix id (fun j : J => j.val)) *
       (W.submatrix id (fun j : J => j.val))ᵀ).det * (∏ j ∈ J, C j))
      ≤ ∏ i, ∑ j, C j * (W i j)^2 := by
  have h := ((Matrix.PosSemidef.diagonal (d := C) hC).mul_mul_conjTranspose_same W).re_det_le_prod_re_diag
  simp only [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · rw [Matrix.det_mul_eq_sum_powersetCard, Fintype.card_fin]
    apply sum_congr rfl
    intro J hJ
    let B := W.submatrix id (fun j : J => j.val)
    let e : Fin l ≃ J := Fintype.equivOfCardEq
      (by rw [Fintype.card_fin, Fintype.card_coe, (mem_powersetCard.mp hJ).2])
    have he : (W * Matrix.diagonal C).submatrix id (fun j : J => j.val) =
        B * Matrix.diagonal (fun j : J => C j) := by
      ext i j; simp [B, Matrix.mul_diagonal]
    have he' : (B * Matrix.diagonal (fun j : J => C j)).submatrix id e =
        B.submatrix id e * Matrix.diagonal (fun i => C (e i)) := by
      ext i j; simp [Matrix.mul_diagonal]
    rw [he]
    change (B * Bᵀ).det * _ = (B * Matrix.diagonal (fun j : J => C j) * Bᵀ).det
    rw [Matrix.det_mul_eq_det_submatrix_mul_det_submatrix _ _ e,
      Matrix.det_mul_eq_det_submatrix_mul_det_submatrix _ _ e, he', Matrix.det_mul,
      Matrix.det_diagonal, Equiv.prod_comp e (fun j : J => C j)]
    have hp : (∏ j : J, C j) = ∏ j ∈ J, C j := prod_attach J C
    rw [hp]
    ring
  · apply prod_congr rfl
    intro i _
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring

end WeightedGram

section MixedEstimate

open Polynomial Finset Real
open scoped Matrix

variable {m n l : ℕ} {c : Fin n → ℝ} {x k : ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ}

private lemma mixed_minor_bound (hc : ∀ i, 0 ≤ c i)
    (h : Above (weightedSteps univ c (X^m)) x) (W : Matrix (Fin l) (Fin n) ℝ) :
    let C := parameterSlope univ c (X^m) x
    |(∑ J ∈ (univ : Finset (Fin n)).powersetCard l,
       ((W.submatrix id (fun j : J => j.val)) *
        (W.submatrix id (fun j : J => j.val))ᵀ).det •
          derivative^[l] (weightedSteps (univ \ J) c (X^m))).eval x| ≤
      (weightedSteps univ c (X^m)).eval x * ∏ i, ∑ j, C j * (W i j)^2 := by
  intro C
  have hp := Splits.X_pow (R := ℝ) m
  have hc' : ∀ i ∈ univ, 0 ≤ c i := fun i _ => hc i
  have hC : ∀ i, 0 ≤ C i := fun i =>
    (parameterSlope_mono (mem_univ i) hp hc' (fun _ _ => le_rfl) h).1
  rw [eval_finsetSum]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (weighted_gram_bound W C hC) h.pos.le))
  rw [mul_sum]
  apply sum_le_sum
  intro J hJ
  have hi := parameter_mixed hp hc' h (subset_univ J)
  rw [(mem_powersetCard.mp hJ).2] at hi
  let B := W.submatrix id (fun j : J => j.val)
  have hB : 0 ≤ (B * Bᵀ).det := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_self_mul_conjTranspose B).det_nonneg
  rw [smul_eq_C_mul, eval_mul, eval_C, abs_of_nonneg (mul_nonneg hB hi.1), mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi.2 hB

theorem vectorCost_nonneg {C : Fin n → ℝ} (hC : ∀ j, 0 ≤ C j) (v : Fin n → ℝ) :
    0 ≤ vectorCost U C v :=
  sum_nonneg fun j _ => mul_nonneg (hC j) (sq_nonneg _)

/-- Mixed variations in rank-one directions are controlled by a weighted
Gram determinant. The scalar weights are logarithmic parameter derivatives. -/
theorem mixed_rank_one_bound (hnm : n ≤ m) (hU : Uᵀ * U = 1) (hc : ∀ i, 0 ≤ c i)
    (hx : 0 < x) (hp : Above (weightedSteps univ c (X^m)) x)
    (hk : 0 ≤ k) (V : Matrix (Fin l) (Fin n) ℝ) :
    let S := U * Matrix.diagonal c * Uᵀ
    let C := fun i => k * parameterSlope univ c (X^m) x i
    (m.descFactorial l : ℝ) * |normalizedMixed m S x
      ((1 + delta S)^(m-l) * ∏ i, delta (k • Matrix.vecMulVec (V i) (V i)))| ≤
      ∏ i, vectorCost U C (V i) := by
  intro S C
  have hid := mixed_rank_one hnm hU c V
  let W := V * U
  let d := parameterSlope univ c (X^m) x
  let P := mixedPoly 0 ((1 + delta S)^(m-l) * ∏ i, delta (Matrix.vecMulVec (V i) (V i)))
  let q := mixedPoly 0 ((1 + delta S)^m)
  have hq : 0 < q.eval x := (above_mixed_common hx hnm hU hp).pos
  have he := congrArg (fun p : Polynomial ℝ => |p.eval x|) hid
  rw [eval_smul, eval_mul, eval_pow, eval_X, eval_smul, smul_eq_mul, smul_eq_mul] at he
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
    abs_of_pos hx] at he
  have hg := he.trans_le (mixed_minor_bound hc hp W)
  rw [eval_common_identity hnm hU] at hg
  change (m.descFactorial l : ℝ) * (x^(m-n) * |P.eval x|) ≤
    x^(m-n) * q.eval x * ∏ i, ∑ j, d j * (W i j)^2 at hg
  rw [mul_left_comm, mul_assoc] at hg
  have h₀ := le_of_mul_le_mul_left hg (pow_pos hx _)
  have hprod (i : Fin l) : vectorCost U C (V i) = k * ∑ j, d j * (W i j)^2 := by
    rw [vectorCost, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc]; rfl
  simp_rw [hprod, map_smul]
  rw [Finset.prod_smul, prod_const, card_univ, Fintype.card_fin, mul_smul_comm,
    map_smul, smul_eq_mul, normalizedMixed_apply, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, abs_mul, abs_of_nonneg (pow_nonneg hk _),
    abs_div, abs_of_pos hq]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hk _)
  rw [← mul_div_assoc, div_le_iff₀ hq, mul_comm _ (q.eval x)]
  exact h₀

/-- Extend a bound on products of rank-one increments to signed
decompositions, allowing a different finite index type in every factor. -/
private lemma signed_product {I : Type} [Fintype I] {C : Fin n → ℝ}
    (hC : ∀ j, 0 ≤ C j) (M : I → Matrix (Fin n) (Fin n) ℝ) (b : I → ℝ)
    (hcost : ∀ i, SignedCost U C (M i) (b i))
    (P : ShiftAlg n) (L : ShiftAlg n →ₗ[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hr : ∀ V : I → Fin n → ℝ,
      a * |L (P * ∏ i, delta (k • Matrix.vecMulVec (V i) (V i)))| ≤
        ∏ i, vectorCost U C (V i)) :
    a * |L (P * ∏ i, delta (k • M i))| ≤ ∏ i, b i := by
  classical
  unfold SignedCost at hcost
  choose ι inst e V hV using hcost
  let R := fun i (j : ι i) => delta (k • Matrix.vecMulVec (V i j) (V i j))
  have he (i : I) : delta (k • M i) = ∑ j, e i j • R i j := by
    rw [(hV i).1, Finset.smul_sum, map_sum]
    exact sum_congr rfl fun j _ => by rw [smul_comm, map_smul]
  have hbound : ∏ i, (∑ j, |e i j| * vectorCost U C (V i j)) ≤ ∏ i, b i := by
    refine prod_le_prod (fun i _ => sum_nonneg fun _ _ => ?_) (fun i _ => (hV i).2)
    exact mul_nonneg (abs_nonneg _) (vectorCost_nonneg hC _)
  simp_rw [he]
  rw [Fintype.prod_sum, Finset.mul_sum, map_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ha) (le_trans ?_ hbound)
  rw [Finset.mul_sum, Fintype.prod_sum]
  refine sum_le_sum fun f _ => ?_
  rw [prod_smul, mul_smul_comm, map_smul, smul_eq_mul, abs_mul, prod_mul_distrib,
    ← abs_prod, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hr (fun i => V i (f i))) (abs_nonneg _)

private lemma slope_nonneg (hc : ∀ i, 0 ≤ c i)
    (hp : Above (weightedSteps univ c (X^m)) x) (hk : 0 ≤ k) :
    ∀ i, 0 ≤ k * parameterSlope univ c (X^m) x i := by
  intro i
  exact mul_nonneg hk (parameterSlope_mono (mem_univ i) (Splits.X_pow _) (fun i _ => hc i)
    (fun _ _ => le_rfl) hp).1

/-- The mixed matrix derivative bound for an arbitrary list of signed
rank-one decompositions. Each scalar weight includes k. -/
theorem mixed_signed_bound (hnm : n ≤ m) (hU : Uᵀ * U = 1) (hc : ∀ i, 0 ≤ c i)
    (hx : 0 < x) (hp : Above (weightedSteps univ c (X^m)) x) (hk : 0 ≤ k)
    {I : Type} [Fintype I] (M : I → Matrix (Fin n) (Fin n) ℝ) (b : I → ℝ)
    (hcost : ∀ i, SignedCost U (fun j => k * parameterSlope univ c (X^m) x j) (M i) (b i)) :
    let S := U * Matrix.diagonal c * Uᵀ
    let l := Fintype.card I
    (m.descFactorial l : ℝ) * |normalizedMixed m S x
      ((1 + delta S)^(m-l) * ∏ i, delta (k • M i))| ≤ ∏ i, b i := by
  intro S l
  refine signed_product (slope_nonneg hc hp hk) M b hcost _ _ (by positivity) ?_
  intro V
  let e := (Fintype.equivFin I).symm
  let W := Matrix.of (fun i : Fin l => V (e i))
  have h := mixed_rank_one_bound hnm hU hc hx hp hk W
  rw [← Equiv.prod_comp e (fun i => delta (k • Matrix.vecMulVec (V i) (V i))),
    ← Equiv.prod_comp e (fun i => vectorCost U (fun j => k * parameterSlope univ c (X^m) x j) (V i))]
  exact h

end MixedEstimate

section BlockCosts

open MeasureTheory NLAlib Real Finset
open scoped Matrix MatrixOrder

local notation "E" => EuclideanSpace ℝ
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
variable {m n : ℕ} {D B : Mat n} {x : Fin n → ℝ}

private lemma signed_perp (hD : D.IsHermitian) (hx : x ⬝ᵥ x = 1) (hz : D *ᵥ x = 0) :
    ∃ (e : Fin n → ℝ) (V : Fin n → Fin n → ℝ),
      (∀ i, V i ⬝ᵥ x = 0) ∧ (∀ i, ‖WithLp.toLp 2 (V i)‖ ≤ 1) ∧
      D = ∑ i, e i • Matrix.vecMulVec (V i) (V i) ∧
      ∑ i, |e i| = 2 * D⁺.trace - D.trace := by
  obtain ⟨U, j, e, hU, hu, he, hd, hc⟩ := signed_block_decomposition hD hx hz
  let V := fun i => if i = j then 0 else Uᵀ i
  refine ⟨e, V, ?_, ?_, ?_, hc⟩
  · intro i
    rw [← hu]
    by_cases h : i = j <;> simp [V, h, orthogonal_basis_dot hU]
  · intro i
    by_cases h : i = j
    · simp [V, h]
    apply le_of_sq_le_sq _ zero_le_one
    rw [EuclideanSpace.norm_toLp_sq_eq_re_star_dotProduct, RCLike.re_to_real, star_trivial]
    simp [V, h, orthogonal_basis_dot hU]
  · refine hd.trans (sum_congr rfl fun i _ => ?_)
    by_cases h : i = j <;> simp [V, h, he]

/-- A signed rank-one decomposition entirely on the perpendicular space.
The zero coefficients on the distinguished axis are paired with zero vectors. -/
theorem signed_difference (hD : D.IsHermitian) (hB : B.IsHermitian) (hx : x ⬝ᵥ x = 1)
    (hzD : D *ᵥ x = 0) (hzB : B *ᵥ x = 0) :
    ∃ (e : Bool × Fin n → ℝ) (V : Bool × Fin n → Fin n → ℝ),
      (∀ i, V i ⬝ᵥ x = 0) ∧ (∀ i, ‖WithLp.toLp 2 (V i)‖ ≤ 1) ∧
      D - B = ∑ i, e i • Matrix.vecMulVec (V i) (V i) ∧
      (∑ i, |e i|) ≤ (2*D⁺.trace - D.trace) + (2*B⁺.trace - B.trace) := by
  obtain ⟨e, V, ho, hv, hd, hc⟩ := signed_perp hD hx hzD
  obtain ⟨f, W, hp, hw, hb, he⟩ := signed_perp hB hx hzB
  refine ⟨fun p => if p.1 then e p.2 else -f p.2,
    fun p => if p.1 then V p.2 else W p.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, i⟩
    · exact hp i
    · exact ho i
  · rintro ⟨_ | _, i⟩
    · exact hw i
    · exact hv i
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true,
      if_false, neg_smul, sum_neg_distrib, ← hd, ← hb, sub_eq_add_neg]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true,
      if_false, abs_neg, hc, he, le_refl]

/-- A deterministic upper bound for the sum of absolute coefficients
after subtracting the average block. -/
noncomputable def transverseCost (m : ℕ) (ℓ : ℝ) := 15 + 4.1 * √(m * ℓ)

theorem transverse_budget (hm : 32000 ≤ m) {ℓ : Fin m → ℝ}
    (hℓ : ∀ i, 0 ≤ ℓ i) (hℓ' : ∀ i, ℓ i ≤ 0.097) (hL : ∑ i, ℓ i ≤ 5) :
    let t := fun i => 1.2 * transverseCost m (ℓ i) / m
    (∀ i, 0 ≤ t i) ∧ (∀ i, t i ≤ 0.011) ∧ (∑ i, (t i)^2) ≤ 0.027 := by
  intro t
  have hm' : (32000:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by linarith
  refine ⟨fun i => by unfold t transverseCost; positivity, ?_, ?_⟩
  · intro i
    have h : √(m * ℓ i) ≤ m / 500 := by
      apply (sqrt_le_left (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left (hℓ' i) hmp.le,
        mul_le_mul_of_nonneg_left hm' hmp.le, hmp]
    unfold t transverseCost
    rw [div_le_iff₀ hmp]
    linarith only [h, hm']
  · have h (i) : (transverseCost m (ℓ i))^2 ≤ 364 + 44.2 * (m:ℝ) * ℓ i := by
      have hx := mul_nonneg hmp.le (hℓ i)
      unfold transverseCost
      linarith only [sq_nonneg (√(m*ℓ i) - 2.25), sq_sqrt hx, hx]
    have hs := sum_le_sum (s := univ) (fun i _ => h i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at hs
    simp only [t, div_pow, mul_pow, ← sum_div, ← mul_sum]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hs, mul_le_mul_of_nonneg_left hL hmp.le,
      mul_le_mul_of_nonneg_left hm' hmp.le, hmp]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {β k : ℝ} {v : E (Fin n)}

noncomputable def transverseBlock (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (β k : ℝ) (v : E (Fin n)) (i : Fin m) : Mat n :=
  truncateBlock (tiltBlock μ (fun ω => A ω i) β k v) - averageBlock μ A β k v

theorem transverse_sum (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (β k : ℝ) (v : E (Fin n)) (hm : 1 ≤ m) :
    (∑ i, transverseBlock μ A β k v i) = 0 := by
  unfold transverseBlock averageBlock
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_inv_smul₀ (by positivity), sub_self]

theorem shiftedRow_difference (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (t k : ℝ) (v : E (Fin n)) (i : Fin m) :
    let a := fun ω => A ω i
    let β := t/(1+t)
    let c := crossBlock μ a β k v
    shiftedRow μ a t k v - referenceRow μ A t k v =
      k • (transverseBlock μ A β k v i +
        parallelExcess μ a t k v • Matrix.vecMulVec v.ofLp v.ofLp +
        (Matrix.vecMulVec v.ofLp c + Matrix.vecMulVec c v.ofLp)) := by
  dsimp only [shiftedRow, referenceRow, transverseBlock]
  simp only [add_smul, mul_smul, smul_add, smul_sub]
  abel

theorem transverse_decomposition [IsProbabilityMeasure μ]
    (hn : 8000 ≤ n) (hm : 32000 ≤ m) (hk : 0 < k) (hkm : (m:ℝ)*k^2 = n)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hb : 0 ≤ β) (hb' : β ≤ 1/2) (hv : ‖v‖ = 1)
    (hL : (∑ i, rowLoss μ (fun ω => A ω i) β v) ≤ 5) (i : Fin m) :
    ∃ (e : Bool × Fin n → ℝ) (V : Bool × Fin n → Fin n → ℝ),
      (∀ j, V j ⬝ᵥ v.ofLp = 0) ∧ (∀ j, ‖WithLp.toLp 2 (V j)‖ ≤ 1) ∧
      transverseBlock μ A β k v i = ∑ j, e j • Matrix.vecMulVec (V j) (V j) ∧
      (∑ j, |e j|) ≤ transverseCost m (rowLoss μ (fun ω => A ω i) β v) := by
  let a := fun ω => A ω i
  let Di := tiltBlock μ a β k v
  let B := averageBlock μ A β k v
  let L := ∑ i, rowLoss μ (fun ω => A ω i) β v
  have hD : Di.IsHermitian := tiltBlock_hermitian μ a β k hv
  obtain ⟨_, _, hT, he, htr⟩ := truncate_bounds hD
  have hB : B.IsHermitian := averageBlock_hermitian μ A β k hv
  obtain ⟨e, V, ho, hV, hsum, hcoef⟩ := signed_difference hT hB (unit_dot hv)
    (truncate_mulVec hD (tiltBlock_mulVec μ a β k hv)) (averageBlock_mulVec μ A β k hv)
  have h₁ : Di⁺.trace ≤ 2.05 * √(m * rowLoss μ a β v) :=
    block_trace hn hk hkm (hiso i) (hsg i) hb hb' hv
  have h₂ : B⁺.trace ≤ 2.01 * √L := (averageBlock_bounds hiso hsg hk hv hn hm hkm hb hb' hL).1
  have h₃ : -3 ≤ B.trace := by
    rw [show B = _ from rfl, averageBlock_trace μ A β k hv, le_div_iff₀ (by positivity)]
    have h := sum_le_sum (s := univ) fun j _ =>
      (show (-3:ℝ) ≤ clippedTrace μ (fun ω => A ω j) β k v from le_max_right _ _)
    simpa [sum_const, nsmul_eq_mul, mul_comm] using h
  refine ⟨e, V, ho, hV, hsum, hcoef.trans ?_⟩
  rw [he, htr, transverseCost]
  have h₄ : √L ≤ 2.237 := (sqrt_le_left (by norm_num)).mpr (hL.trans (by norm_num))
  change _ ≤ 15 + 4.1 * √(m * rowLoss μ a β v)
  linarith only [h₁, h₂, h₃, h₄, le_max_right Di.trace (-3)]

end BlockCosts

section VectorCost

open Finset Real MeasureTheory NLAlib
open scoped Matrix

local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
local notation "E" => EuclideanSpace ℝ

variable {n m : ℕ} {U : Mat n} {i₀ : Fin n} {C x : Fin n → ℝ} {h : ℝ}

lemma vectorCost_axis (hU : Uᵀ * U = 1) (hcol : Uᵀ i₀ = x) :
    vectorCost U C x = C i₀ := by
  have he (j : Fin n) : (x ᵥ* U) j = if i₀ = j then 1 else 0 := by
    rw [← hcol]
    change (Uᵀ * U) i₀ j = _
    rw [hU, Matrix.one_apply]
  simp [vectorCost, he, ite_pow]

lemma vectorCost_transverse (hU : Uᵀ * U = 1) (hcol : Uᵀ i₀ = x)
    (hC : ∀ j, C j ≤ if j = i₀ then 2.25/h else 1.2)
    {v : Fin n → ℝ} (hv : v ⬝ᵥ x = 0) :
    vectorCost U C v ≤ 1.2 * ‖WithLp.toLp 2 v‖^2 := by
  have hnorm : ‖WithLp.toLp 2 v‖^2 = ∑ j, (v ᵥ* U) j ^ 2 := by
    rw [EuclideanSpace.norm_toLp_sq_eq_dotProduct_self,
      ← EuclideanSpace.norm_toLp_sq_eq_sum_sq, EuclideanSpace.norm_toLp_sq_eq_dotProduct_self,
      ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, mul_eq_one_comm.mp hU, Matrix.one_mulVec]
  rw [hnorm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = i₀
  · have he : (v ᵥ* U) i₀ = 0 := by rw [← hcol] at hv; exact hv
    simp [hj, he]
  · exact mul_le_mul_of_nonneg_right (by simpa [hj] using hC j) (sq_nonneg _)

/-- A single increment in the distinguished direction. -/
theorem signedCost_axis (hU : Uᵀ * U = 1) (hcol : Uᵀ i₀ = x)
    (hC : ∀ j, C j ≤ if j = i₀ then 2.25/h else 1.2) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    SignedCost U C (ξ • Matrix.vecMulVec x x) (2.25/h * ξ) := by
  refine ⟨Unit, inferInstance, fun _ => ξ, fun _ => x, by simp, ?_⟩
  simpa [vectorCost_axis hU hcol, abs_of_nonneg hξ, mul_comm] using
    mul_le_mul_of_nonneg_right (hC i₀) hξ

/-- Polarisation on the orthogonal complement. The two signed rank-one
terms together cost at most twice the product of the vector norms. -/
theorem signedCost_pair (hU : Uᵀ * U = 1) (hcol : Uᵀ i₀ = x)
    (hC : ∀ j, C j ≤ if j = i₀ then 2.25/h else 1.2)
    {u v : Fin n → ℝ} (hu : x ⬝ᵥ u = 0) (hv : x ⬝ᵥ v = 0) :
    SignedCost U C (Matrix.vecMulVec u v + Matrix.vecMulVec v u)
      (2 * 1.2 * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) := by
  let a := WithLp.toLp 2 u
  let b := WithLp.toLp 2 v
  let p := NormedSpace.normalize a
  let q := NormedSpace.normalize b
  have hnorm (y : E (Fin n)) : ‖NormedSpace.normalize y‖ ≤ 1 := by
    by_cases h : y = 0
    · simp [h]
    · exact (NormedSpace.norm_normalize h).le
  have hp : p.ofLp ⬝ᵥ x = 0 := by
    unfold p NormedSpace.normalize a
    rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, smul_dotProduct, dotProduct_comm, hu, smul_zero]
  have hq : q.ofLp ⬝ᵥ x = 0 := by
    unfold q NormedSpace.normalize b
    rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, smul_dotProduct, dotProduct_comm, hv, smul_zero]
  let d := ‖a‖ * ‖b‖ / 2
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨Bool, inferInstance, fun i => if i then d else -d,
    fun i => if i then p.ofLp + q.ofLp else p.ofLp - q.ofLp, ?_, ?_⟩
  · have ha : ‖a‖ • p.ofLp = u := by
      rw [← WithLp.ofLp_smul, show ‖a‖ • p = a from NormedSpace.norm_smul_normalize _]
    have hb : ‖b‖ • q.ofLp = v := by
      rw [← WithLp.ofLp_smul, show ‖b‖ • q = b from NormedSpace.norm_smul_normalize _]
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    conv_lhs => rw [← ha, ← hb]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, d]
    ring
  · have h₁ := vectorCost_transverse hU hcol hC
      (show (p.ofLp + q.ofLp) ⬝ᵥ x = 0 by rw [add_dotProduct, hp, hq, add_zero])
    have h₂ := vectorCost_transverse hU hcol hC
      (show (p.ofLp - q.ofLp) ⬝ᵥ x = 0 by rw [sub_dotProduct, hp, hq, sub_zero])
    rw [WithLp.toLp_add, WithLp.toLp_ofLp, WithLp.toLp_ofLp] at h₁
    rw [WithLp.toLp_sub, WithLp.toLp_ofLp, WithLp.toLp_ofLp] at h₂
    have hsum : vectorCost U C (p.ofLp + q.ofLp) + vectorCost U C (p.ofLp - q.ofLp) ≤ 4*1.2 := by
      have hn₁ : ‖p‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hnorm a)
      have hn₂ : ‖q‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hnorm b)
      rw [norm_add_sq_real] at h₁
      rw [norm_sub_sq_real] at h₂
      linarith only [h₁, h₂, hn₁, hn₂]
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
      abs_neg, abs_of_nonneg hd, ← mul_add]
    refine (mul_le_mul_of_nonneg_left hsum hd).trans_eq ?_
    unfold d a b; ring

/-- A centred transverse variation has a signed decomposition entirely
within the orthogonal complement of the distinguished direction. -/
theorem signedCost_transverse {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → Matrix (Fin m) (Fin n) ℝ}
    {β k : ℝ} {v : E (Fin n)} (hn : 8000 ≤ n) (hm : 32000 ≤ m)
    (hk : 0 < k) (hkm : (m:ℝ)*k^2 = n)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hb : 0 ≤ β) (hb' : β ≤ 1/2) (hv : ‖v‖ = 1)
    (hL : (∑ i, rowLoss μ (fun ω => A ω i) β v) ≤ 5)
    (hU : Uᵀ * U = 1) (hcol : Uᵀ i₀ = v.ofLp)
    (hC : ∀ j, C j ≤ if j = i₀ then 2.25/h else 1.2) (i : Fin m) :
    SignedCost U C (transverseBlock μ A β k v i)
      (1.2 * transverseCost m (rowLoss μ (fun ω => A ω i) β v)) := by
  obtain ⟨e,V,ho,hnorm,he,ht⟩ := transverse_decomposition hn hm hk hkm hiso hsg hb hb' hv hL i
  refine ⟨Bool × Fin n, inferInstance, e, V, he, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_comm 1.2]
  exact mul_le_mul_of_nonneg_left ((vectorCost_transverse hU hcol hC (ho j)).trans
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg _) (hnorm j)))) (abs_nonneg _)

end VectorCost

section MixedMultiset

open Polynomial Finset Real
open scoped Matrix

local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
variable {m n : ℕ} {U : Mat n} {c : Fin n → ℝ} {x k : ℝ}

theorem mixed_signed_multiset (hnm : n ≤ m) (hU : Uᵀ * U = 1) (hc : ∀ i, 0 ≤ c i)
    (hx : 0 < x) (hp : Above (weightedSteps univ c (X^m)) x) (hk : 0 ≤ k)
    {ι : Type} (M : ι → Mat n) (b : ι → ℝ) (s : Multiset ι)
    (hcost : ∀ i ∈ s, SignedCost U (fun j => k * parameterSlope univ c (X^m) x j) (M i) (b i)) :
    let S := U * Matrix.diagonal c * Uᵀ
    (m.descFactorial s.card : ℝ) * |normalizedMixed m S x
      ((1 + delta S)^(m-s.card) * (s.map (fun i => delta (k • M i))).prod)| ≤ (s.map b).prod := by
  induction s using Quot.inductionOn with
  | h l =>
    intro S
    change (m.descFactorial (l : Multiset ι).card : ℝ) * |normalizedMixed m S x
      ((1 + delta S)^(m-(l : Multiset ι).card) *
        ((l : Multiset ι).map (fun i => delta (k • M i))).prod)| ≤
      ((l : Multiset ι).map b).prod
    have hi := mixed_signed_bound hnm hU hc hx hp hk
      (M ∘ l.get) (b ∘ l.get) (fun i => hcost (l.get i) (List.get_mem _ _))
    have he {A : Type} [CommMonoid A] (f : ι → A) :
        (l.map f).prod = ∏ i, f (l.get i) := by
      rw [← List.ofFn_get l, List.map_ofFn, Fin.prod_ofFn, List.ofFn_get]
      rfl
    rw [show (l : Multiset ι).card = l.length from rfl, Multiset.map_coe, Multiset.map_coe, Multiset.prod_coe,
      Multiset.prod_coe, he, he]
    simp only [Fintype.card_fin] at hi
    exact hi

/-- In the mixed determinant, two left-right increments sharing v
contract to a single vvᵀ increment and a symmetrised pair on the complement. -/
lemma normalized_cross_identity (m : ℕ) (S : Mat n) (x k : ℝ) (P : ShiftAlg n) (v u w : Fin n → ℝ) :
    let L := normalizedMixed m S x
    L (P * delta (k • (Matrix.vecMulVec v u + Matrix.vecMulVec u v)) *
      delta (k • (Matrix.vecMulVec v w + Matrix.vecMulVec w v))) =
      -L (P * delta (k • Matrix.vecMulVec v v) *
        delta (k • (Matrix.vecMulVec u w + Matrix.vecMulVec w u))) := by
  intro L
  let d := fun a b : Fin n → ℝ => delta (Matrix.vecMulVec a b)
  have hl (a b c : Fin n → ℝ) : L (P * d a b * d a c) = 0 := by
    rw [show L = _ from rfl, normalizedMixed_apply]
    unfold d
    rw [mixedPoly_delta_left, eval_zero, zero_div]
  have hr (a b c : Fin n → ℝ) : L (P * d b a * d c a) = 0 := by
    rw [show L = _ from rfl, normalizedMixed_apply]
    unfold d
    rw [mixedPoly_delta_right, eval_zero, zero_div]
  have hpair (y z : Fin n → ℝ) : L (P * d v y * d z v) = -L (P * d v v * d z y) := by
    have aux := hr (y + v) v z
    have hd (p : Fin n → ℝ) : d p (y + v) = d p y + d p v := by
      unfold d; rw [Matrix.vecMulVec_add, map_add]
    rw [hd, hd, mul_add P, add_mul, mul_add, mul_add, map_add, map_add, map_add, hr, hr] at aux
    linarith only [aux]
  simp only [map_smul, mul_smul_comm, smul_mul_assoc, map_add, smul_eq_mul]
  change k * (k * L (P * (d v u + d u v) * (d v w + d w v))) =
    -(k * (k * L (P * d v v * (d u w + d w u))))
  rw [mul_add P, add_mul, mul_add, mul_add, mul_add, map_add, map_add, map_add, map_add,
    hl, hr, mul_right_comm P (d u v), hpair, hpair]
  ring

/-- Allow extra signed variations alongside the multiset of centred ones. -/
theorem mixed_signed_extra (hnm : n ≤ m) (hU : Uᵀ * U = 1) (hc : ∀ i, 0 ≤ c i)
    (hx : 0 < x) (hp : Above (weightedSteps univ c (X^m)) x) (hk : 0 ≤ k)
    {ι : Type} (M : ι → Mat n) (b : ι → ℝ) (s : Multiset ι)
    (hcost : ∀ i, SignedCost U (fun j => k * parameterSlope univ c (X^m) x j) (M i) (b i))
    (extra : Multiset ((Mat n) × ℝ))
    (hextra : ∀ p ∈ extra, SignedCost U (fun j => k * parameterSlope univ c (X^m) x j) p.1 p.2) :
    let S := U * Matrix.diagonal c * Uᵀ
    let P := (s.map (fun i => delta (k • M i))).prod
    (m.descFactorial (s.card + extra.card) : ℝ) * |normalizedMixed m S x
      ((1 + delta S)^(m-(s.card+extra.card)) * P *
        (extra.map (fun p => delta (k • p.1))).prod)| ≤ (s.map b).prod * (extra.map Prod.snd).prod := by
  intro S P
  let R := s.map (fun i => (M i, b i)) + extra
  have he : ∀ p ∈ R, SignedCost U (fun j => k * parameterSlope univ c (X^m) x j) p.1 p.2 := by
    intro p h
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h
      exact hcost i
    · exact hextra p h
  have h := mixed_signed_multiset hnm hU hc hx hp hk Prod.fst Prod.snd R he
  simpa only [R, Multiset.card_add, Multiset.card_map, Multiset.map_add, Multiset.map_map,
    Function.comp_def, Multiset.prod_add, S, P, mul_assoc] using! h

/-- The two cross increments contract to one axial rank-one increment
and one signed transverse increment. -/
theorem mixed_cross_bound (hnm : n ≤ m) (hU : Uᵀ * U = 1) (hc : ∀ i, 0 ≤ c i)
    (hx : 0 < x) (hp : Above (weightedSteps univ c (X^m)) x) (hk : 0 ≤ k)
    {ι : Type} (M : ι → Mat n) (b : ι → ℝ) (s : Multiset ι)
    (hcost : ∀ i, SignedCost U (fun j => k * parameterSlope univ c (X^m) x j) (M i) (b i))
    {i₀ : Fin n} {v u w : Fin n → ℝ} {h : ℝ} (hcol : Uᵀ i₀ = v)
    (hC : ∀ j, k * parameterSlope univ c (X^m) x j ≤ if j = i₀ then 2.25/h else 1.2)
    (hu : v ⬝ᵥ u = 0) (hw : v ⬝ᵥ w = 0) :
    let S := U * Matrix.diagonal c * Uᵀ
    let P := (s.map (fun i => delta (k • M i))).prod
    (m.descFactorial (s.card + 2) : ℝ) * |normalizedMixed m S x
      ((1 + delta S)^(m-(s.card+2)) * P *
        delta (k • (Matrix.vecMulVec v u + Matrix.vecMulVec u v)) *
        delta (k • (Matrix.vecMulVec v w + Matrix.vecMulVec w v)))| ≤
      (s.map b).prod * (2.25/h * (2 * 1.2 * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖)) := by
  intro S P
  let p : (Mat n) × ℝ := (Matrix.vecMulVec v v, 2.25/h)
  let q : (Mat n) × ℝ :=
    (Matrix.vecMulVec u w + Matrix.vecMulVec w u, 2 * 1.2 * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖)
  let C := fun j => k * parameterSlope univ c (X^m) x j
  have hcost' (z) (hz : z ∈ p ::ₘ q ::ₘ (0 : Multiset ((Mat n) × ℝ))) :
      SignedCost U C z.1 z.2 := by
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl
    · simpa only [one_smul, mul_one] using signedCost_axis hU hcol hC (ξ := 1) zero_le_one
    · exact signedCost_pair hU hcol hC hu hw
  rw [normalized_cross_identity, abs_neg]
  have hpair := mixed_signed_extra hnm hU hc hx hp hk M b s hcost _ hcost'
  simpa only [Multiset.card_cons, Multiset.card_zero, Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_cons, Multiset.prod_zero, mul_one, p, q, S, P, mul_assoc] using! hpair

theorem mixed_single_bound (hnm : n ≤ m) (hU : Uᵀ * U = 1) (hc : ∀ i, 0 ≤ c i)
    (hx : 0 < x) (hp : Above (weightedSteps univ c (X^m)) x) (hk : 0 ≤ k)
    {ι : Type} (M : ι → Mat n) (b : ι → ℝ) (s : Multiset ι)
    (hcost : ∀ i, SignedCost U (fun j => k * parameterSlope univ c (X^m) x j) (M i) (b i))
    {i₀ : Fin n} {v : Fin n → ℝ} {h ξ : ℝ} (hcol : Uᵀ i₀ = v)
    (hC : ∀ j, k * parameterSlope univ c (X^m) x j ≤ if j = i₀ then 2.25/h else 1.2)
    (hξ : 0 ≤ ξ) :
    let S := U * Matrix.diagonal c * Uᵀ
    let P := (s.map (fun i => delta (k • M i))).prod
    (m.descFactorial (s.card + 1) : ℝ) * |normalizedMixed m S x
      ((1 + delta S)^(m-(s.card+1)) * P * delta (k • (ξ • Matrix.vecMulVec v v)))| ≤
      (s.map b).prod * (2.25/h * ξ) := by
  let p : (Mat n) × ℝ := (ξ • Matrix.vecMulVec v v, 2.25/h * ξ)
  let C := fun j => k * parameterSlope univ c (X^m) x j
  have hcost' (z) (hz : z ∈ p ::ₘ (0 : Multiset ((Mat n) × ℝ))) :
      SignedCost U C z.1 z.2 := by
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    subst z
    exact signedCost_axis hU hcol hC hξ
  have hsingle := mixed_signed_extra hnm hU hc hx hp hk M b s hcost _ hcost'
  simpa only [Multiset.card_cons, Multiset.card_zero, Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_cons, Multiset.prod_zero, mul_one, p] using! hsingle

end MixedMultiset

end SubGaussian.UpperTails
