import Mathlib.Data.Fintype.Pigeonhole
import SingularValueBounds.UnitUpper.Blocks
import SingularValueBounds.UnitUpper.Differences
import SingularValueBounds.UnitUpper.NearEdge
import SingularValueBounds.UnitUpper.Perturbation
import SingularValueBounds.UnitUpper.Reference
import SingularValueBounds.UnitUpper.Translations

/-! # Passing from a common second moment to the individual rows -/

namespace SubGaussian.UpperTails

section ShiftVanishing

open Finset Matrix
open scoped Matrix

local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

lemma row_expansion (M : Mat n) :
    M = ∑ j, vecMulVec (Pi.single j 1) (M j) := by
  ext i k
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply, ite_mul]

/-- A product of more than n matrix derivatives must use at least one
row twice. Such a term vanishes even in the presence of other shifts. -/
theorem mixedPoly_overfull {ι : Type*} (B : Mat n) (r : ShiftAlg n)
    (M : ι → Mat n) (S : Finset ι) (hs : n < S.card) :
    mixedPoly B (r * ∏ i ∈ S, delta (M i)) = 0 := by
  classical
  let D := fun (i : S) (j : Fin n) => delta (vecMulVec (Pi.single j 1) (M i j))
  have he (i : S) : delta (M i) = ∑ j, D i j := by
    exact (congrArg delta (row_expansion (M i))).trans (map_sum delta _ _)
  rw [Finset.prod_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)]
  simp_rw [he]
  rw [Fintype.prod_sum D, mul_sum, map_sum]
  refine sum_eq_zero fun f _ => ?_
  obtain ⟨i,j,hij,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hs)
  rw [← prod_erase_mul _ _ (mem_univ j),
    ← prod_erase_mul _ _ (mem_erase.mpr ⟨hij,mem_univ i⟩), ← mul_assoc, ← mul_assoc]
  unfold D
  rw [hf, mixedPoly_delta_left]

theorem mixedPoly_overfull_multi {ι : Type*} (B : Mat n) (r : ShiftAlg n)
    (M : ι → Mat n) (s : Multiset ι) (hs : n < s.card) :
    mixedPoly B (r * (s.map fun i => delta (M i)).prod) = 0 := by
  let a := fun i : Fin s.toList.length => s.toList.get i
  have h := mixedPoly_overfull B r (fun i => M (a i)) univ (by simpa using hs)
  rw [← Fin.prod_ofFn] at h
  have he : List.ofFn (fun i => delta (M (a i))) =
      s.toList.map (fun j => delta (M j)) := by
    change List.ofFn ((fun j => delta (M j)) ∘ a) = _
    rw [← List.map_ofFn, show List.ofFn a = s.toList from List.ofFn_get _]
  rwa [he, Multiset.prod_map_toList] at h

theorem mixedPoly_parallel_cross (B : Mat n) (r : ShiftAlg n) (v u : Fin n → ℝ) :
    mixedPoly B (r * delta (vecMulVec v v) *
      delta (vecMulVec v u + vecMulVec u v)) = 0 := by
  rw [map_add, mul_add, map_add, mixedPoly_delta_left, mixedPoly_delta_right, zero_add]

/-- Each term in three cross increments repeats the distinguished
direction on the left or on the right. -/
theorem mixedPoly_cross_triple (B : Mat n) (r : ShiftAlg n) (v a b c : Fin n → ℝ) :
    mixedPoly B (r * delta (vecMulVec v a + vecMulVec a v) *
      delta (vecMulVec v b + vecMulVec b v) * delta (vecMulVec v c + vecMulVec c v)) = 0 := by
  simp only [map_add, add_mul, mul_add]
  have hl (p q : Fin n → ℝ) (X : ShiftAlg n) :
      mixedPoly B (r * delta (vecMulVec v p) * delta (vecMulVec v q) * X) = 0 := by
    rw [mul_right_comm, mul_right_comm r, mixedPoly_delta_left]
  have hr (p q : Fin n → ℝ) (X : ShiftAlg n) :
      mixedPoly B (r * delta (vecMulVec p v) * delta (vecMulVec q v) * X) = 0 := by
    rw [mul_right_comm, mul_right_comm r, mixedPoly_delta_right]
  simp only [hl, hr, mixedPoly_delta_left, mixedPoly_delta_right, zero_add, add_zero]
  rw [mul_right_comm r (delta (vecMulVec v a)) (delta (vecMulVec b v)),
    mul_right_comm r (delta (vecMulVec a v)) (delta (vecMulVec v b)),
    mixedPoly_delta_left, mixedPoly_delta_right, add_zero]

end ShiftVanishing

section ShiftReflection

open Matrix Finset
open scoped Matrix

local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ} {U : Mat n} {P Q : ShiftAlg n}

/-- Two products of shifts give the same polynomial after an orthogonal
change of coordinates in the matrix argument. -/
private def conjugateShifts (U : Mat n) (P Q : ShiftAlg n) : Prop :=
  ∀ B : Mat n, mixedPoly B P = mixedPoly (U * B * Uᵀ) Q

private lemma conjugate_one (hU : Uᵀ * U = 1) : conjugateShifts U 1 1 := by
  intro B
  rw [mixedPoly_one, mixedPoly_one, Matrix.charpoly_mul_comm (U*B), ← Matrix.mul_assoc,
    hU, Matrix.one_mul]

private lemma outer_conj (U : Mat n) (v w : Fin n → ℝ) :
    U * vecMulVec v w * Uᵀ = vecMulVec (U *ᵥ v) (U *ᵥ w) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

private lemma conjugate_rank (h : conjugateShifts U P Q) (v w : Fin n → ℝ) :
    conjugateShifts U (P * delta (vecMulVec v w))
      (Q * delta (U * vecMulVec v w * Uᵀ)) := by
  intro B
  rw [outer_conj, mixedPoly_delta_rank, mixedPoly_delta_rank, h, h,
    Matrix.mul_add, Matrix.add_mul, outer_conj]

private lemma conjugate_delta (h : conjugateShifts U P Q) (M : Mat n) :
    conjugateShifts U (P * delta M) (Q * delta (U*M*Uᵀ)) := by
  intro B
  rw [row_expansion M, Matrix.mul_sum, Matrix.sum_mul]
  simp only [map_sum, Finset.mul_sum]
  exact sum_congr rfl fun i _ => conjugate_rank h _ _ _

private lemma conjugate_pow (hU : Uᵀ * U = 1) {M : Mat n} (hm : U*M*Uᵀ = M) (l : ℕ) :
    conjugateShifts U ((1 + delta M)^l) ((1 + delta M)^l) := by
  induction l with
  | zero => simpa using conjugate_one hU
  | succ l ih =>
    have ht := conjugate_delta ih M
    rw [hm] at ht
    intro B
    rw [pow_succ, mul_add, mul_one, map_add, map_add, ih B, ht B]

private lemma conjugate_block {v : Fin n → ℝ} {M : Mat n} {a : ℝ}
    (hU : Uᵀ * U = 1) (he : U = 1 - (2:ℝ) • vecMulVec v v)
    (hm : M.IsHermitian) (hv : M *ᵥ v = a • v) : U * M * Uᵀ = M := by
  have hM : Mᵀ = M := by simpa using hm.eq
  have hc : U * M = M * U := by
    rw [he, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, mul_vecMulVec, hv, smul_vecMulVec, vecMulVec_mul, ← mulVec_transpose,
      hM, hv, vecMulVec_smul]
  rw [hc, Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.mul_one]

/-- A single cross term vanishes. Reflection in the distinguished
direction fixes the block diagonal factors and negates the cross term. -/
theorem mixedPoly_single_cross {ι : Type*} {S : Mat n} {v u : Fin n → ℝ}
    {T : ι → Mat n} {a : ℝ} (hv : v ⬝ᵥ v = 1) (hS : S.IsHermitian)
    (hSv : S *ᵥ v = a • v) (hT : ∀ i, (T i).IsHermitian)
    (hTv : ∀ i, T i *ᵥ v = 0) (hu : v ⬝ᵥ u = 0) (l : ℕ) (J : Finset ι) :
    mixedPoly 0 ((1+delta S)^l * (∏ i ∈ J, delta (T i)) *
      delta (vecMulVec v u + vecMulVec u v)) = 0 := by
  classical
  let U := 1 - (2:ℝ) • vecMulVec v v
  have htr : Uᵀ = U := by simp [U]
  have hUv : U *ᵥ v = -v := by
    unfold U
    rw [Matrix.sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hv,
      one_smul, two_smul]
    abel
  have hUu : U *ᵥ u = u := by
    unfold U
    rw [Matrix.sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hu, MulOpposite.op_zero,
      zero_smul, smul_zero, sub_zero]
  have hU : Uᵀ * U = 1 := by
    rw [htr]
    conv_rhs => rw [← sub_add_cancel (1 : Mat n) ((2:ℝ) • vecMulVec v v)]
    calc
      _ = U * (1 - (2:ℝ) • vecMulVec v v) := rfl
      _ = _ := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec,
        hUv, neg_vecMulVec, smul_neg, sub_neg_eq_add]
  have hprod : conjugateShifts U ((1+delta S)^l * (∏ i ∈ J, delta (T i)))
      ((1+delta S)^l * (∏ i ∈ J, delta (T i))) := by
    induction J using Finset.induction_on with
    | empty =>
      rw [prod_empty, mul_one]
      exact conjugate_pow hU (conjugate_block hU rfl hS hSv) l
    | @insert i J hi ih =>
      rw [prod_insert hi, mul_comm (delta _), ← mul_assoc]
      have h := conjugate_delta ih (T i)
      rwa [conjugate_block (a := 0) hU rfl (hT i) (by rw [zero_smul, hTv])] at h
  have h := conjugate_delta hprod (vecMulVec v u + vecMulVec u v) 0
  rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
    outer_conj, outer_conj, hUv, hUu, neg_vecMulVec, vecMulVec_neg,
    ← neg_add, map_neg, mul_neg, map_neg] at h
  apply mul_left_cancel₀ (show (2 : Polynomial ℝ) ≠ 0 by norm_num)
  rw [mul_zero, two_mul, ← sub_neg_eq_add, sub_eq_zero]
  exact h

end ShiftReflection

section ShiftTruncate

open Finset Matrix
open scoped Matrix

local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

private lemma overfull_one {ι : Type*} (B : Mat n) (r : ShiftAlg n)
    (M : ι → Mat n) (s : Multiset ι) (X : Mat n) (hs : n < s.card + 1) :
    mixedPoly B (r * (s.map fun j => delta (M j)).prod * delta X) = 0 := by
  let f : Option ι → Mat n := fun j => j.elim X M
  have h := mixedPoly_overfull_multi B r f (none ::ₘ s.map some) (by simpa using hs)
  rw [Multiset.map_cons, Multiset.map_map, Multiset.prod_cons, mul_comm (delta _),
    ← mul_assoc] at h
  exact h

private lemma overfull_two {ι : Type*} (B : Mat n) (r : ShiftAlg n)
    (M : ι → Mat n) (s : Multiset ι) (X Y : Mat n) (hs : n < s.card + 2) :
    mixedPoly B (r * (s.map fun j => delta (M j)).prod * delta X * delta Y) = 0 := by
  let f : Option ι → Mat n := fun j => j.elim X M
  have h := overfull_one B r f (none ::ₘ s.map some) Y (by simp; omega)
  rw [Multiset.map_cons, Multiset.map_map, Multiset.prod_cons, mul_comm (delta _),
    ← mul_assoc] at h
  exact h

/-- All seven vanishing conditions used to truncate the perturbation
series. The matrix S and the transverse terms are block diagonal with
respect to v, while uᵢ is orthogonal to v. -/
theorem perturbation_vanish (m : ℕ) (y k : ℝ) {S : Mat n} {v : Fin n → ℝ}
    {T : Fin m → Mat n} (ξ : Fin m → ℝ) {u : Fin m → Fin n → ℝ} {lam : ℝ}
    (hv : v ⬝ᵥ v = 1) (hS : S.IsHermitian) (hSv : S *ᵥ v = lam • v)
    (hT : ∀ i, (T i).IsHermitian) (hTv : ∀ i, T i *ᵥ v = 0)
    (hu : ∀ i, v ⬝ᵥ u i = 0) :
    let L := normalizedMixed m S y
    let a := 1 + delta S
    let b := fun i => delta (k • T i)
    let c := fun i => delta (k • (ξ i • vecMulVec v v))
    let d := fun i => delta (k • (vecMulVec v (u i) + vecMulVec (u i) v))
    (∀ (r : ShiftAlg n) i j, L (r * c i * c j) = 0) ∧
    (∀ (r : ShiftAlg n) i j, L (r * c i * d j) = 0) ∧
    (∀ (r : ShiftAlg n) i j l, L (r * d i * d j * d l) = 0) ∧
    (∀ (J : Finset (Fin m)) i, L (a^(m-1-J.card) * (∏ j ∈ J, b j) * d i) = 0) ∧
    (∀ s : Multiset (Fin m), n < s.card → blockTerms L a b s = 0) ∧
    (∀ i (s : Multiset (Fin m)), n < s.card + 1 → singleTerms L a b c i s = 0) ∧
    (∀ i j (s : Multiset (Fin m)), n < s.card + 2 → pairTerms L a b d i j s = 0) := by
  intro L a b c d
  have zero_eval (P : ShiftAlg n) (hp : mixedPoly 0 P = 0) : L P = 0 := by
    unfold L
    rw [normalizedMixed_apply, hp, Polynomial.eval_zero, zero_div]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r i j
    apply zero_eval
    simp only [c, map_smul, mul_smul_comm, smul_mul_assoc, mixedPoly_delta_left, smul_zero]
  · intro r i j
    apply zero_eval
    simp only [c, d, map_smul, mul_smul_comm, smul_mul_assoc, mixedPoly_parallel_cross, smul_zero]
  · intro r i j l
    apply zero_eval
    simp only [d, map_smul, mul_smul_comm, smul_mul_assoc, mixedPoly_cross_triple, smul_zero]
  · intro J i
    apply zero_eval
    have hk (j : Fin m) : (k • T j).IsHermitian :=
      (hT j).smul (IsSelfAdjoint.all k)
    have hz (j : Fin m) : (k • T j) *ᵥ v = 0 := by rw [smul_mulVec, hTv, smul_zero]
    unfold d
    rw [map_smul, mul_smul_comm, map_smul]
    exact (congrArg (k • ·) (mixedPoly_single_cross hv hS hSv hk hz (hu i) _ J)).trans
      (smul_zero _)
  · intro s hs
    exact zero_eval _ (mixedPoly_overfull_multi _ _ (fun i => k • T i) s hs)
  · intro i s hs
    exact zero_eval _ (overfull_one _ _ (fun i => k • T i) s (k • (ξ i • vecMulVec v v)) hs)
  · intro i j s hs
    exact zero_eval _ (overfull_two _ _ (fun i => k • T i) s
      (k • (vecMulVec v (u i) + vecMulVec (u i) v))
      (k • (vecMulVec v (u j) + vecMulVec (u j) v)) hs)

end ShiftTruncate

section ShiftedExpansion

open Finset MeasureTheory Matrix
open scoped Matrix

local notation "E" => EuclideanSpace ℝ
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  (μ : Measure Ω) (A : Ω → Matrix (Fin m) (Fin n) ℝ) (t k y : ℝ)
  {v : E (Fin n)} (hv : ‖v‖ = 1)

include hv

/-- Verify the cancellations for the actual transverse, parallel and
cross blocks, including products with repeated row indices. -/
theorem shifted_vanish :
    let β := t/(1+t)
    let S := referenceRow μ A t k v
    let L := normalizedMixed m S y
    let a := 1 + delta S
    let b := fun i => delta (k • transverseBlock μ A β k v i)
    let c := fun i => delta (k • (parallelExcess μ (fun ω => A ω i) t k v • vecMulVec v.ofLp v.ofLp))
    let u := fun i => crossBlock μ (fun ω => A ω i) β k v
    let d := fun i => delta (k • (vecMulVec v.ofLp (u i) + vecMulVec (u i) v.ofLp))
    (∀ (r : ShiftAlg n) i j, L (r * c i * c j) = 0) ∧
    (∀ (r : ShiftAlg n) i j, L (r * c i * d j) = 0) ∧
    (∀ (r : ShiftAlg n) i j l, L (r * d i * d j * d l) = 0) ∧
    (∀ (J : Finset (Fin m)) i, L (a^(m-1-J.card) * (∏ j ∈ J, b j) * d i) = 0) ∧
    (∀ s : Multiset (Fin m), n < s.card → blockTerms L a b s = 0) ∧
    (∀ i (s : Multiset (Fin m)), n < s.card + 1 → singleTerms L a b c i s = 0) ∧
    (∀ i j (s : Multiset (Fin m)), n < s.card + 2 → pairTerms L a b d i j s = 0) := by
  intro β S L a b c u d
  have hB := averageBlock_hermitian μ A β k hv
  have hS : S.IsHermitian :=
    (isHermitian_one.add ((show (vecMulVec v.ofLp v.ofLp).IsHermitian by simp [IsHermitian]).smul
      (IsSelfAdjoint.all t))).add (hB.smul (IsSelfAdjoint.all k))
  have hT (i : Fin m) : (transverseBlock μ A β k v i).IsHermitian :=
    (truncate_bounds (tiltBlock_hermitian μ (fun ω => A ω i) β k hv)).2.2.1.sub hB
  have hTv (i : Fin m) : transverseBlock μ A β k v i *ᵥ v.ofLp = 0 := by
    rw [transverseBlock, Matrix.sub_mulVec, averageBlock_mulVec μ A β k hv, sub_zero]
    exact truncate_mulVec (tiltBlock_hermitian _ _ _ _ hv) (tiltBlock_mulVec _ _ _ _ hv)
  have hu (i : Fin m) : v.ofLp ⬝ᵥ u i = 0 := crossBlock_orthogonal μ _ β k hv
  exact perturbation_vanish m y k (fun i => parallelExcess μ (fun ω => A ω i) t k v)
    (unit_dot hv) hS (referenceRow_mulVec μ A t k hv) hT hTv hu

/-- The normalised mixed polynomial of the adjusted rows is exactly the
truncated perturbation series around their common reference matrix. -/
theorem shifted_truncated (hm : 1 ≤ m) (hnm : n ≤ m) :
    let β := t/(1+t)
    let S := referenceRow μ A t k v
    let L := normalizedMixed m S y
    let a := 1 + delta S
    let b := fun i => delta (k • transverseBlock μ A β k v i)
    let c := fun i => delta (k • (parallelExcess μ (fun ω => A ω i) t k v • vecMulVec v.ofLp v.ofLp))
    let u := fun i => crossBlock μ (fun ω => A ω i) β k v
    let d := fun i => delta (k • (vecMulVec v.ofLp (u i) + vecMulVec (u i) v.ofLp))
    L (∏ i, (1 + delta (shiftedRow μ (fun ω => A ω i) t k v))) =
      ∑ j ∈ range (n+1), ((m:ℝ)^j / (m.descFactorial j:ℝ)) *
        perturbationCoeff (scaledTerms 0 (blockTerms L a b))
          (fun i => scaledTerms 1 (singleTerms L a b c i))
          (fun i j => scaledTerms 2 (pairTerms L a b d i j)) j := by
  intro β S L a b c u d
  obtain ⟨hcc, hcd, hddd, hd, hf, hg, hh⟩ := shifted_vanish μ A t k y hv
  have hstep (i : Fin m) :
      1 + delta (shiftedRow μ (fun ω => A ω i) t k v) = a + b i + c i + d i := by
    have h := shiftedRow_difference μ A t k v i
    dsimp only at h
    rw [sub_eq_iff_eq_add.mp h]
    unfold a b c d S u β
    simp only [smul_add, map_add]
    abel
  simp_rw [hstep]
  exact perturbation_truncated L a b c d hcc hcd hddd hd hm hnm hf hg hh

end ShiftedExpansion

section ShiftCosts

open MeasureTheory NLAlib Real Finset

variable {m n : ℕ} {h L : ℝ}

/-- Pairing both orders makes each unordered pair occur exactly twice. -/
private lemma offDiag_pairs (f : Fin m → ℝ) :
    2 * (∑ i, ∑ j ∈ Ioi i, f i * f j) ≤ (m:ℝ) * ∑ i, f i ^ 2 := by
  let g := fun i j => if i < j then f i * f j else 0
  have h (i j) : g i j + g j i ≤ (f i ^ 2 + f j ^ 2)/2 := by
    unfold g
    split_ifs with h₁ h₂
    · exact (lt_asymm h₁ h₂).elim
    all_goals nlinarith only [sq_nonneg (f i - f j), sq_nonneg (f i), sq_nonneg (f j)]
  have he (i : Fin m) : ∑ j ∈ Ioi i, f i * f j = ∑ j, g i j := by
    have hs : Ioi i = univ.filter (i < ·) := by ext j; simp
    rw [hs, sum_filter]
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp only [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum] at hs
  rw [sum_comm (f := fun i j => g j i)] at hs
  simp_rw [he]
  linarith only [hs]

theorem parallel_budget {ξ : Fin m → ℝ} (hh : 0 < h) (hh' : h ≤ 0.05)
    (hL : 0 ≤ L) (hξ : (∑ i, ξ i) / m ≤ 1.30 * h^3 * L) :
    (∑ i, (2.25/h * ξ i) / m) ≤ 0.0074 * L := by
  rw [← sum_div, ← mul_sum, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ 2.25/h)).trans ?_
  rw [show 2.25/h * (1.30 * h^3 * L) = (2.25*1.30)*h^2*L by field_simp]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [pow_le_pow_left₀ hh.le hh' 2]) hL

theorem cross_budget {u : Fin m → Fin n → ℝ} (hm : 1 ≤ m) (hh : 0 < h) (hh' : h ≤ 0.05)
    (hL : 0 ≤ L) (hu : (∑ i, ‖WithLp.toLp 2 (u i)‖ ^ 2) / m ≤ 5 * h^3 * L) :
    (∑ i, ∑ j ∈ Ioi i, (2.25/h * (2 * 1.2 * ‖WithLp.toLp 2 (u i)‖ *
      ‖WithLp.toLp 2 (u j)‖)) / (m:ℝ)^2) ≤ 0.03375 * L := by
  let f := fun i => ‖WithLp.toLp 2 (u i)‖
  simp_rw [mul_assoc (2*1.2:ℝ), ← sum_div, ← mul_sum]
  calc
    _ = (2.25/h * 1.2) * (2 * (∑ i, ∑ j ∈ Ioi i, f i * f j) / (m:ℝ)^2) := by
      unfold f
      simp_rw [← mul_sum]
      ring
    _ ≤ (2.25/h * 1.2) * ((m:ℝ) * (∑ i, f i ^ 2) / (m:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (offDiag_pairs f)
        (sq_nonneg _)) (by positivity)
    _ = (2.25/h * 1.2) * ((∑ i, f i ^ 2) / m) := by field_simp
    _ ≤ (2.25/h * 1.2) * (5 * h^3 * L) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 13.5 * h^2 * L := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [pow_le_pow_left₀ hh.le hh' 2]) hL

end ShiftCosts

section ScaledCentred

open Polynomial Finset MeasureTheory NLAlib Real
open scoped Matrix

local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
local notation "E" => EuclideanSpace ℝ

variable {m n : ℕ}

private lemma prod_div_m (b : Fin m → ℝ) (s : Multiset (Fin m)) :
    (s.map (fun i => b i / m)).prod = (s.map b).prod / (m:ℝ)^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih,
      Multiset.card_cons, pow_succ', div_mul_div_comm]

private lemma scaled_bound (L : ShiftAlg n →ₗ[ℝ] ℝ) (a : ShiftAlg n) (b : Fin m → ShiftAlg n)
    (hsum : (∑ i, b i) = 0) (R : ShiftAlg n) (j : ℕ) (B : Fin m → ℝ) {C : ℝ}
    (hc : 0 ≤ C)
    (he : ∀ s : Multiset (Fin m), (m.descFactorial (s.card+j) : ℝ) *
        |L (a^(m-(s.card+j)) * (s.map b).prod * R)| ≤ (s.map B).prod * C) :
    CentredBound (fun i => B i/m)
      (scaledTerms j (fun s => L (a^(m-(s.card+j)) * (s.map b).prod * R))) (C/(m:ℝ)^j) := by
  refine ⟨by positivity, fun s => ?_, fun s => ?_⟩
  · rw [scaledTerms, abs_mul, abs_of_nonneg (by positivity : 0 ≤
        (m.descFactorial (s.card+j) : ℝ) / (m:ℝ)^(s.card+j)), div_mul_eq_mul_div,
        prod_div_m, mul_comm (C / _), div_mul_div_comm, pow_add]
    exact div_le_div_of_nonneg_right (he s) (by positivity)
  · simp only [scaledTerms, Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    rw [← mul_sum, ← map_sum, ← sum_mul, ← mul_sum, ← sum_mul, hsum,
      zero_mul, mul_zero, zero_mul, map_zero, mul_zero]

variable {k h x : ℝ} {c v : Fin n → ℝ} {i₀ : Fin n} {U S : Mat n}

/-- The three coefficient classes in the perturbation expansion.
The insertions leave the cancellation in the remaining centred arguments intact. -/
theorem scaled_centred (hnm : n ≤ m) (hk : 0 < k) (hh : 0 < h) (hx : 0 < x)
    (hU : Uᵀ * U = 1) (hcol : Uᵀ i₀ = v) (hS : S = U * Matrix.diagonal c * Uᵀ)
    (hc : ∀ i, 0 ≤ c i) (hp : Above (weightedSteps univ c (X^m)) x)
    (hC : ∀ j, k * parameterSlope univ c (X^m) x j ≤ if j = i₀ then 2.25/h else 1.2)
    (T : Fin m → Mat n) (ξ B : Fin m → ℝ) (u : Fin m → Fin n → ℝ)
    (hsum : (∑ i, T i) = 0) (hξ : ∀ i, 0 ≤ ξ i) (hu : ∀ i, v ⬝ᵥ u i = 0)
    (hcost : ∀ i, SignedCost U (fun j => k * parameterSlope univ c (X^m) x j) (T i) (B i)) :
    let L := normalizedMixed m S x
    let a := 1 + delta S
    let b := fun i => delta (k • T i)
    let f := fun i => delta (k • (ξ i • Matrix.vecMulVec v v))
    let d := fun i => delta (k • (Matrix.vecMulVec v (u i) + Matrix.vecMulVec (u i) v))
    let t := fun i => B i / m
    CentredBound t (scaledTerms 0 (blockTerms L a b)) 1 ∧
    (∀ i, CentredBound t (scaledTerms 1 (singleTerms L a b f i)) ((2.25/h * ξ i)/m)) ∧
    (∀ i j, i < j → CentredBound t (scaledTerms 2 (pairTerms L a b d i j))
      ((2.25/h * (2 * 1.2 * ‖WithLp.toLp 2 (u i)‖ * ‖WithLp.toLp 2 (u j)‖))/(m:ℝ)^2)) := by
  subst S
  intro L a b f d t
  have hz : (∑ i, b i) = 0 := by
    unfold b
    rw [← map_sum, ← Finset.smul_sum, hsum, smul_zero, map_zero]
  refine ⟨?_, fun i => ?_, fun i j _ => ?_⟩
  · have hf := scaled_bound L a b hz 1 0 B (C := 1) zero_le_one (fun s => by
      rw [mul_one, mul_one]
      exact mixed_signed_multiset hnm hU hc hx hp hk.le T B s (fun i _ => hcost i))
    simpa only [t, blockTerms, Nat.add_zero, mul_one, pow_zero, div_one] using! hf
  · have hf := scaled_bound L a b hz (f i) 1 B (mul_nonneg
      (by positivity : 0 ≤ 2.25/h) (hξ i)) (fun s =>
      mixed_single_bound hnm hU hc hx hp hk.le T B s hcost hcol hC (hξ i))
    simpa only [singleTerms, t, pow_one] using! hf
  · have hf := scaled_bound L a b hz (d i * d j) 2 B
      (C := 2.25/h * (2 * 1.2 * ‖WithLp.toLp 2 (u i)‖ * ‖WithLp.toLp 2 (u j)‖))
      (by positivity) (fun s => by
        rw [← mul_assoc _ (d i) (d j)]
        exact mixed_cross_bound hnm hU hc hx hp hk.le T B s hcost hcol hC (hu i) (hu j))
    have he : pairTerms L a b d i j = fun s =>
        L (a^(m-(s.card+2)) * (s.map b).prod * (d i * d j)) := by
      funext s
      rw [pairTerms, mul_assoc _ (d i) (d j)]
    rw [he]
    exact hf

end ScaledCentred

section IndividualError

open Polynomial Finset MeasureTheory NLAlib Real
open scoped Matrix

local notation "E" => EuclideanSpace ℝ

variable {m n : ℕ} {s y : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {A : Ω → Matrix (Fin m) (Fin n) ℝ} {v : E (Fin n)}

/-- Relative error when replacing the common second moment by the
individual row moments. The bound holds along the full ray above x. -/
theorem individual_error (hn : 1 ≤ n) (hnm : n ≤ m)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hnear : NearRegime m n s) (hy : y ∈ radii m n) (hv : ‖v‖ = 1)
    (hL : (∑ i, rowLoss μ (fun ω => A ω i) y v) ≤ 5)
    (z : ℝ) (hz : (√m+√n+s)^2 ≤ z) :
    let k := √((n:ℝ)/m)
    let t := y/(1-y)
    let S := referenceRow μ A t k v
    |normalizedMixed m S z (∏ i, (1 + delta (shiftedRow μ (fun ω => A ω i) t k v))) - 1| ≤
      0.015 + 0.044 * ∑ i, rowLoss μ (fun ω => A ω i) y v := by
  intro k t S
  let h := ((√m + √n)/(√m * √n)) ^ (2/3 : ℝ)
  let β := t/(1+t)
  let ℓ := fun i => rowLoss μ (fun ω => A ω i) β v
  let B := fun i => 1.2 * transverseCost m (ℓ i)
  let T := transverseBlock μ A β k v
  let ξ := fun i => parallelExcess μ (fun ω => A ω i) t k v
  let u := fun i => crossBlock μ (fun ω => A ω i) β k v
  obtain ⟨hy₀, hy₁, hw, hw'⟩ := radii_bounds hn hnm hnear hy
  have hn' : 8000 ≤ n := hnear.columns
  have hm : 32000 ≤ m := hnear.rows
  have hm₀ := hn.trans hnm
  have hs := hnear.positive
  have hx : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 0.05 := hnear.scale.le
  have hh₃ : h ^ 3 = ((√m + √n)/(√m * √n))^2 := by
    unfold h; rw [← rpow_mul_natCast (by positivity)]; norm_num
  obtain ⟨hk, hk', hkm, hkn, _⟩ := radial_parameters hn hnm hs hh₃
  change 0 < k at hk
  have hscale : h^3 = (1+k)^2 / ((m:ℝ)*k^2) := by
    change (m:ℝ)*k^2 = n at hkm
    rw [hkm, eq_div_iff (by positivity), mul_comm]
    exact hkn
  have hy₂ : 0 < 1-y := by linarith
  have ht : 0.88*k ≤ t := (le_div_iff₀ hk).mp (by
    rw [show t/k = y/((1-y)*k) by unfold t; field_simp]
    exact hw)
  have ht' : t ≤ k := (div_le_one hk).mp (by
    rw [show t/k = y/((1-y)*k) by unfold t; field_simp]
    exact hw')
  have he : β = y := by unfold β t; field_simp; ring
  have hb : 0 ≤ β := he.symm ▸ hy₀.le
  have hb' : β ≤ 1/2 := he.symm ▸ hy₁.le
  have hℓ : ∀ i, 0 ≤ ℓ i := fun i => (row_loss_bounds (hiso i) (hsg i) hb hb' hv).1
  have hℓ' : ∀ i, ℓ i ≤ 0.097 := fun i => (row_loss_upper (hiso i) (hsg i) hb hb' hv).le
  have hL₀ : 0 ≤ ∑ i, ℓ i := sum_nonneg fun i _ => hℓ i
  have hL' : (∑ i, ℓ i) ≤ 5 := by unfold ℓ; rw [he]; exact hL
  obtain ⟨U, i₀, c, hU, hcol, hS, hc, hp, hgrad⟩ :=
    reference_gradient hn hnm hiso hsg hnear hy hv hL
  have hp' : Above (weightedSteps univ c (X^m)) z := fun w hw => hp w (hz.trans hw)
  have hC : ∀ j, k * parameterSlope univ c (X^m) z j ≤ if j = i₀ then 2.25/h else 1.2 :=
    hgrad z hz
  have hcost := signedCost_transverse hn' hm hk hkm hiso hsg hb hb' hv hL' hU hcol hC
  have hξ : ∀ i, 0 ≤ ξ i := fun i => div_nonneg (le_max_right _ _) hk.le
  have hu : ∀ i, v.ofLp ⬝ᵥ u i = 0 :=
    fun i => crossBlock_orthogonal μ (fun ω => A ω i) β k hv
  obtain ⟨hf, hg, hpair⟩ := scaled_centred hnm hk hh hx hU hcol hS hc hp' hC T ξ B u
    (transverse_sum μ A β k v hm₀) hξ hu hcost
  obtain ⟨h₁, h₂, h₃⟩ := transverse_budget hm hℓ hℓ' hL'
  have hpar := parallel_budget (ξ := ξ) hh hh' hL₀ (parallel_sum hiso hsg hk hk' ht ht' hv hscale)
  have hcross := cross_budget (u := u) hm₀ hh hh' hL₀ (cross_sum hiso hsg hk hk' ht ht' hv hscale)
  have hfinal := perturbation_bound hm hnm hL₀ hL' h₁ h₂ h₃ hpar hcross hf hg hpair
  have hpos : 0 < (mixedPoly 0 ((1+delta S)^m)).eval z := by
    rw [show S = _ from hS]
    exact (above_mixed_common hx hnm hU hp').pos
  have hzero : scaledTerms 0 (blockTerms (normalizedMixed m S z) (1 + delta S)
      (fun i => delta (k • T i))) 0 = 1 := by
    simp [scaledTerms, blockTerms, normalizedMixed_apply, hpos.ne']
  rw [show (∑ i, rowLoss μ (fun ω => A ω i) y v) = ∑ i, ℓ i by unfold ℓ; rw [he]]
  have heq := shifted_truncated μ A t k z hv hm₀ hnm
  dsimp only at heq
  rw [heq]
  rw [hzero] at hfinal
  exact hfinal

end IndividualError

end SubGaussian.UpperTails
