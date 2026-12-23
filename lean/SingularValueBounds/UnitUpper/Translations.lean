import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Module
import SingularValueBounds.UnitUpper.Stopping

/-! # Rank-one differences and stability of mixed determinants -/

namespace SubGaussian.UpperTails

section ShiftAlg

open Polynomial Matrix

/-- A finite real linear combination of translations of a matrix argument.
Convolution is composition, so operators commute. -/
abbrev ShiftAlg (n : ℕ) := AddMonoidAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ)

noncomputable section

variable {n : ℕ}

def shift (B : Matrix (Fin n) (Fin n) ℝ) : ShiftAlg n := AddMonoidAlgebra.single B 1

@[simp] lemma shift_zero : shift (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := rfl

lemma shift_mul (B C : Matrix (Fin n) (Fin n) ℝ) : shift B * shift C = shift (B + C) := by
  simp [shift, AddMonoidAlgebra.single_mul_single]

def applyShifts {R : Type*} [AddCommMonoid R] [Module ℝ R]
    (f : Matrix (Fin n) (Fin n) ℝ → R) : ShiftAlg n →ₗ[ℝ] R where
  toFun a := Finsupp.linearCombination ℝ f a.coeff
  map_add' _ _ := by rw [AddMonoidAlgebra.coeff_add, map_add]
  map_smul' _ _ := by rw [AddMonoidAlgebra.coeff_smul, map_smul]; rfl

@[simp] lemma applyShifts_shift {R : Type*} [AddCommMonoid R] [Module ℝ R]
    (f : Matrix (Fin n) (Fin n) ℝ → R) (B : Matrix (Fin n) (Fin n) ℝ) :
    applyShifts f (shift B) = f B := by
  simp [applyShifts, shift, Finsupp.linearCombination_single]

@[elab_as_elim]
theorem shift_induction {P : ShiftAlg n → Prop} (a : ShiftAlg n)
    (atom : ∀ M, P (shift M))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℝ) x, P x → P (c • x)) : P a :=
  AddMonoidAlgebra.induction_on a atom add smul

def mixedPoly (B : Matrix (Fin n) (Fin n) ℝ) : ShiftAlg n →ₗ[ℝ] ℝ[X] :=
  applyShifts (fun M => (B+M).charpoly)

@[simp] lemma mixedPoly_shift (B M : Matrix (Fin n) (Fin n) ℝ) :
    mixedPoly B (shift M) = (B+M).charpoly := applyShifts_shift _ _

@[simp] lemma mixedPoly_one (B : Matrix (Fin n) (Fin n) ℝ) :
    mixedPoly B 1 = B.charpoly := by rw [← shift_zero, mixedPoly_shift, add_zero]

lemma mixedPoly_translate (B M : Matrix (Fin n) (Fin n) ℝ) (a : ShiftAlg n) :
    mixedPoly B (a * shift M) = mixedPoly (B+M) a := by
  induction a using shift_induction with
  | atom N => rw [shift_mul, mixedPoly_shift, mixedPoly_shift, add_comm N M, add_assoc]
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add]
  | smul c a ha => rw [smul_mul_assoc, map_smul, ha, map_smul]

/-- The first variation in direction −M, expressed in matrix units.
On a rank-one direction it is exactly a finite difference. -/
def delta : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ShiftAlg n where
  toFun M := ∑ i, ∑ j, M i j • (shift (Matrix.single i j 1) - 1)
  map_add' M N := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
    mul_smul, Finset.smul_sum]

lemma delta_apply (M : Matrix (Fin n) (Fin n) ℝ) :
    delta M = ∑ i, ∑ j, M i j • (shift (Matrix.single i j 1) - 1) := rfl

end

end ShiftAlg

section ShiftRank

open Matrix Polynomial

variable {n : ℕ}

private lemma charpoly_single (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (B + Matrix.single i j 1).charpoly = B.charpoly - B.charmatrix.adjugate j i := by
  rw [Matrix.single_eq_single_vecMulVec_single, charpoly_outer]
  simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']

/-- On a rank-one direction a first variation agrees with a finite
difference even after any number of other row operations. -/
lemma mixedPoly_delta_rank (B : Matrix (Fin n) (Fin n) ℝ) (a : ShiftAlg n)
    (u v : Fin n → ℝ) :
    mixedPoly B (a * delta (vecMulVec u v)) =
      mixedPoly (B + vecMulVec u v) a - mixedPoly B a := by
  induction a using shift_induction with
  | atom M =>
    rw [delta_apply, mixedPoly_shift, mixedPoly_shift, add_right_comm B _ M, charpoly_outer]
    simp only [Finset.mul_sum, mul_smul_comm, mul_sub, shift_mul, mul_one,
      map_sum, map_smul, map_sub, mixedPoly_shift, ← add_assoc, charpoly_single,
      sub_sub_cancel_left, smul_neg, Finset.sum_neg_distrib, vecMulVec_apply]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  | add a b ha hb =>
    rw [add_mul, map_add, map_add, map_add, ha, hb]
    abel
  | smul c a ha => rw [smul_mul_assoc, map_smul, ha, smul_sub, map_smul, map_smul]

lemma mixedPoly_rank (B : Matrix (Fin n) (Fin n) ℝ) (a : ShiftAlg n)
    (u v : Fin n → ℝ) :
    mixedPoly B (a * (1 + delta (vecMulVec u v))) = mixedPoly (B + vecMulVec u v) a := by
  rw [mul_add, mul_one, map_add, mixedPoly_delta_rank, add_sub_cancel]

lemma mixedPoly_delta_left (B : Matrix (Fin n) (Fin n) ℝ) (a : ShiftAlg n)
    (u v w : Fin n → ℝ) :
    mixedPoly B (a * delta (vecMulVec u v) * delta (vecMulVec u w)) = 0 := by
  have h := mixedPoly_delta_rank B a u (v+w)
  rw [vecMulVec_add, map_add, mul_add, map_add, mixedPoly_delta_rank, mixedPoly_delta_rank,
    ← add_assoc] at h
  rw [mixedPoly_delta_rank, mixedPoly_delta_rank, mixedPoly_delta_rank, add_right_comm B]
  linear_combination (norm := abel) -h

lemma mixedPoly_delta_right (B : Matrix (Fin n) (Fin n) ℝ) (a : ShiftAlg n)
    (u v w : Fin n → ℝ) :
    mixedPoly B (a * delta (vecMulVec v u) * delta (vecMulVec w u)) = 0 := by
  have h := mixedPoly_delta_rank B a (v+w) u
  rw [add_vecMulVec, map_add, mul_add, map_add, mixedPoly_delta_rank, mixedPoly_delta_rank,
    ← add_assoc] at h
  rw [mixedPoly_delta_rank, mixedPoly_delta_rank, mixedPoly_delta_rank, add_right_comm B]
  linear_combination (norm := abel) -h

lemma mixedPoly_delta_sq (B : Matrix (Fin n) (Fin n) ℝ) (a : ShiftAlg n) (v : Fin n → ℝ) :
    mixedPoly B (a * delta (vecMulVec v v) ^ 2) = 0 := by
  rw [sq, ← mul_assoc, mixedPoly_delta_left]

end ShiftRank

section ComplexValue

open Matrix Polynomial
open scoped MatrixOrder ComplexOrder

noncomputable section
variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "liftM" => Complex.ofRealHom.mapMatrix

/-- Expansion of a positive semidefinite real matrix as a sum of row moments. -/
lemma psd_rows {B : Mat ℝ} (hb : B.PosSemidef) :
    ∃ v : Fin n → Fin n → ℝ, B = ∑ i, vecMulVec (v i) (v i) := by
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  refine ⟨fun i => M i, ?_⟩
  rw [hM, Matrix.star_eq_conjTranspose]
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]

private lemma psd_complex {B : Mat ℝ} (hb : B.PosSemidef) : (liftM B).PosSemidef := by
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [hM, Matrix.star_eq_conjTranspose, map_mul]
  have he : liftM Mᴴ = (liftM M)ᴴ := by ext; simp
  rw [he]
  exact posSemidef_conjTranspose_mul_self _

/-- The matrix upper half-plane, tested on complex vectors. -/
def upperMatrix (Y : Mat ℂ) : Prop :=
  ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ Y *ᵥ v).im

lemma upperMatrix.sub {Y : Mat ℂ} (hy : upperMatrix Y) {B : Mat ℝ}
    (hb : B.PosSemidef) {z : ℂ} (hz : z.im ≤ 0) : upperMatrix (Y - z • liftM B) := by
  intro v hv
  obtain ⟨hn,hi⟩ := Complex.nonneg_iff.mp ((psd_complex hb).dotProduct_mulVec_nonneg v)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.sub_im, Complex.mul_im, ← hi, mul_zero, zero_add]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hz hn).trans_lt (hy v hv))

lemma upperMatrix.scalar {z : ℂ} (hz : 0 < z.im) : upperMatrix (Matrix.scalar (Fin n) z) := by
  intro v hv
  have ht := Complex.pos_iff.mp ((Matrix.PosDef.one (n := Fin n) (R := ℂ)).dotProduct_mulVec_pos hv)
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_im, ← ht.2, mul_zero, zero_add]
  exact mul_pos hz ht.1

/-- The value of a mixed determinant at a complex matrix argument. -/
def complexValue (Y : Mat ℂ) : ShiftAlg n →ₗ[ℝ] ℂ :=
  applyShifts (fun M => (Y - liftM M).det)

lemma complexValue_shift (Y : Mat ℂ) (M : Mat ℝ) :
    complexValue Y (shift M) = (Y - liftM M).det := applyShifts_shift _ _

lemma complexValue_one (Y : Mat ℂ) : complexValue Y 1 = Y.det := by
  rw [← shift_zero, complexValue_shift, map_zero, sub_zero]

lemma complexValue_poly (B : Mat ℝ) (z : ℂ) (a : ShiftAlg n) :
    complexValue (Matrix.scalar _ z - liftM B) a = aeval z (mixedPoly B a) := by
  induction a using shift_induction with
  | atom M =>
    rw [complexValue_shift, mixedPoly_shift, sub_sub, ← map_add, ← Matrix.eval_charpoly,
      RingHom.mapMatrix_apply, Matrix.charpoly_map]
    exact eval_map_algebraMap _ _
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul c a ha => rw [map_smul, map_smul, map_smul, ha]

private lemma det_line (Y : Mat ℂ) (u v : Fin n → ℂ) :
    (Y - vecMulVec u v).det = Y.det -
      ∑ i, ∑ j, (v i * u j) * ((-Y).charmatrix.adjugate i j).eval 0 := by
  have h := congrArg (Polynomial.eval 0) (charpoly_outer (-Y) u v)
  simp only [Matrix.eval_charpoly, map_zero, zero_sub, neg_add_rev, neg_neg,
    eval_sub, eval_finsetSum, eval_smul, smul_eq_mul] at h
  rw [add_comm] at h
  exact h

private lemma cv_single (Y : Mat ℂ) (M : Mat ℝ) (i j : Fin n) :
    complexValue Y (shift M * (shift (Matrix.single i j 1) - 1)) =
      -((-(Y - liftM M)).charmatrix.adjugate j i).eval 0 := by
  rw [mul_sub, mul_one, shift_mul, map_sub, complexValue_shift, complexValue_shift, map_add,
    ← sub_sub]
  have he : liftM (Matrix.single i j 1) =
      vecMulVec (Pi.single i 1 : Fin n → ℂ) (Pi.single j 1) := by
    rw [← Matrix.single_eq_single_vecMulVec_single]
    ext a b
    simp [Matrix.single_apply]
  rw [he, det_line]
  simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']

lemma complexValue_rank (Y : Mat ℂ) (a : ShiftAlg n) (v : Fin n → ℝ) (z : ℂ) :
    complexValue (Y - z • liftM (vecMulVec v v)) a =
      complexValue Y a + z * complexValue Y (a * delta (vecMulVec v v)) := by
  induction a using shift_induction with
  | atom M =>
    rw [complexValue_shift, complexValue_shift, sub_right_comm]
    have he : liftM (vecMulVec v v) = vecMulVec (Complex.ofReal ∘ v) (Complex.ofReal ∘ v) := by
      ext; simp [vecMulVec_apply]
    rw [he, ← smul_vecMulVec, det_line, delta_apply]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, cv_single, vecMulVec_apply,
      Complex.real_smul, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Complex.ofReal_mul,
      mul_neg, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  | add a b ha hb =>
    rw [map_add, add_mul, map_add, map_add, ha, hb]
    ring
  | smul c a ha =>
    rw [map_smul, smul_mul_assoc, map_smul, map_smul, ha]
    simp only [Complex.real_smul]
    ring

end

end ComplexValue

section MixedStable

open Matrix Polynomial Filter
open scoped Topology MatrixOrder

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "liftM" => Complex.ofRealHom.mapMatrix

/-- The two invariants of an averaged determinant. -/
structure StableRows (a : ShiftAlg n) : Prop where
  stable : ∀ Y : Mat ℂ, upperMatrix Y → complexValue Y a ≠ 0
  monic : ∀ B : Mat ℝ,
    Tendsto (fun x => (mixedPoly B a).eval x / x^n) atTop (𝓝 1)

lemma stable_one : StableRows (1 : ShiftAlg n) := by
  constructor
  · intro Y hy
    rw [complexValue_one]
    intro h
    obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr h
    have hpos := hy v hv
    simp [he] at hpos
  · intro B
    have ht : Tendsto (fun x : ℝ => (1 : Mat ℝ) - x⁻¹ • B) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : Mat ℝ))).sub
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const B)
    have hdet := ((show Continuous (fun M : Mat ℝ => M.det) from continuous_id.matrix_det).tendsto 1).comp ht
    rw [det_one] at hdet
    apply hdet.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have he : Matrix.scalar (Fin n) x - B = x • ((1 : Mat ℝ) - x⁻¹ • B) := by
      rw [smul_sub, smul_inv_smul₀ hx.ne', scalar_apply, smul_one_eq_diagonal]
    rw [mixedPoly_one, Matrix.eval_charpoly, he, det_smul, Fintype.card_fin]
    field_simp
    rfl

variable {a : ShiftAlg n} {S : Matrix (Fin n) (Fin n) ℝ} {Y : Matrix (Fin n) (Fin n) ℂ}

/-- A rank-one direction has a logarithmic derivative in the closed
upper half-plane, and can meet its boundary only at zero. -/
private lemma StableRows.rank (ha : StableRows a) (hY : upperMatrix Y) (v : Fin n → ℝ) :
    let z := complexValue Y (a * delta (vecMulVec v v)) / complexValue Y a
    z = 0 ∨ 0 < z.im := by
  intro z
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  by_contra! h
  have h₁ : (-z⁻¹).im ≤ 0 := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_nonpos_of_nonpos_of_nonneg h (Complex.normSq_nonneg _)
  have hv : (vecMulVec v v).PosSemidef := by simpa using posSemidef_vecMulVec_self_star v
  apply ha.stable _ (hY.sub hv h₁)
  rw [complexValue_rank]
  have he : complexValue Y (a * delta (vecMulVec v v)) = z * complexValue Y a :=
    (div_mul_cancel₀ _ (ha.stable _ hY)).symm
  rw [he, neg_mul, inv_mul_cancel_left₀ hz, add_neg_cancel]

private lemma upper_total {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i, f i = 0 ∨ 0 < (f i).im) :
    (∑ i ∈ s, f i) = 0 ∨ 0 < (∑ i ∈ s, f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rcases h i with he | he
    · rwa [he, zero_add]
    rcases ih with ht | ht
    · exact Or.inr (by rwa [ht, add_zero])
    exact Or.inr (by rw [Complex.add_im]; exact add_pos he ht)

lemma StableRows.direction (ha : StableRows a) (hY : upperMatrix Y) (hS : S.PosSemidef) :
    let z := complexValue Y (a * delta S) / complexValue Y a
    z = 0 ∨ 0 < z.im := by
  obtain ⟨v, rfl⟩ := psd_rows hS
  simp only [map_sum, Finset.mul_sum, Finset.sum_div]
  exact upper_total _ _ fun i => ha.rank hY (v i)

lemma StableRows.delta_limit (ha : StableRows a) (B : Mat ℝ) (hS : S.PosSemidef) :
    Tendsto (fun x => (mixedPoly B (a * delta S)).eval x / x^n) atTop (𝓝 0) := by
  obtain ⟨v, rfl⟩ := psd_rows hS
  simp only [map_sum, Finset.mul_sum, eval_finsetSum, Finset.sum_div, mixedPoly_delta_rank,
    eval_sub, sub_div]
  simpa only [sub_self, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => (ha.monic (B + vecMulVec (v i) (v i))).sub (ha.monic B))

lemma StableRows.add (ha : StableRows a) (hS : S.PosSemidef) :
    StableRows (a * (1 + delta S)) := by
  rw [mul_add, mul_one]
  constructor
  · intro Y hY
    have h0 := ha.stable _ hY
    rw [map_add]
    intro he
    have hh : complexValue Y (a * delta S) = -complexValue Y a :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
    have h := ha.direction hY hS
    simp [hh, h0] at h
  · intro B
    simp only [map_add, eval_add, add_div]
    simpa using (ha.monic B).add (ha.delta_limit B hS)

end MixedStable

end SubGaussian.UpperTails
