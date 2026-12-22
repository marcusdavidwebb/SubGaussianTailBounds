import SingularValueBounds.Lower.Compression
import SingularValueBounds.KL.Barrier.Roots

/-! # Compressed inverse on the orthogonal complement of the spectrum -/
open Matrix Finset
open scoped Matrix
namespace SingularValueBounds.KL
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
set_option maxHeartbeats 900000

/-- The only missing column direction of the inverse is the normal to
the compression. Its coefficient is defined even at a diagonal pole. -/
private theorem compression_residual {r p : ι → ℝ} {F δ : ℝ} (hF : F ≠ 0)
    (hp : ∀ i, r i = F * p i) (hr : ∀ i, r i ≠ 0)
    {Q : Matrix ι ι ℝ} (hs : ∀ i j, Q i j = Q j i) (h0 : Q *ᵥ r = 0)
    (he : (1 - vecMulVec p p) * (1 - δ • diagonal r) * Q = 1 - vecMulVec p p) :
    ∃ (z : ι → ℝ) (κ : ℝ),
      (∀ i j, (1 - δ * r i) * Q i j = (if i = j then 1 else 0) - r i * z j) ∧
      (∀ i, (1 - δ * r i) * z i = κ * r i) ∧ ∑ i, z i * r i = 1 := by
  let y := fun i => 1 - δ * r i
  let D := (1 - δ • diagonal r) * Q
  let z := fun j => (p j - (p ᵥ* D) j) / F
  have hq (i j) : y i * Q i j = (if i = j then 1 else 0) - r i * z j := by
    have ha : (1 - vecMulVec p p) * D = 1 - vecMulVec p p := by
      simpa only [Matrix.mul_assoc] using he
    rw [Matrix.sub_mul, one_mul, outer_mul] at ha
    have h := congrArg (fun B : Matrix ι ι ℝ => B i j) ha
    simp only [Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply] at h
    have hd : D i j = y i * Q i j := by
      simp only [D, Matrix.sub_mul, one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, diagonal_mul, y]
      ring
    rw [hd] at h
    have hz : r i * z j = p i * (p j - (p ᵥ* D) j) := by
      rw [hp i]
      dsimp [z]
      field_simp
    rw [hz]
    linear_combination h
  let k := Classical.arbitrary ι
  refine ⟨z, y k * z k / r k, hq, ?_, ?_⟩
  · intro i
    change y i * z i = _
    rw [div_mul_eq_mul_div, eq_div_iff (hr k)]
    by_cases hik : i = k
    · subst i
      ring
    have h1 := hq i k
    have h2 := hq k i
    rw [if_neg hik] at h1
    rw [if_neg (Ne.symm hik), ← hs i k] at h2
    linear_combination y i * h2 - y k * h1
  · have hdot : ∑ i, Q k i * r i = 0 := congrFun h0 k
    have h : y k * (∑ i, Q k i * r i) = r k - r k * ∑ i, z i * r i := by
      rw [mul_sum, mul_sum]
      simp_rw [← mul_assoc, hq, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
      simp
    rw [hdot, mul_zero] at h
    exact mul_left_cancel₀ (hr k) (by rw [mul_one]; exact (sub_eq_zero.mp h.symm).symm)

/-- Diagonal coordinates of a positive rank-one update. -/
theorem diagonal_shift_identity {r p b : ι → ℝ} {F δ : ℝ} (hF : F ≠ 0)
    (hp : ∀ i, r i = F * p i) (hr : ∀ i, 0 < r i)
    {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (hg : G = (diagonal r)⁻¹ + vecMulVec b b - δ • (1 : Matrix ι ι ℝ))
    (htr : (G⁻¹).trace = ∑ i, r i)
    {Q : Matrix ι ι ℝ} (hs : ∀ i j, Q i j = Q j i) (h0 : Q *ᵥ r = 0)
    (he : (1 - vecMulVec p p) * (1 - δ • diagonal r) * Q = 1 - vecMulVec p p) :
    δ = ∑ i, (1 - Q i i) * b i ^ 2 := by
  obtain ⟨z, κ, hq, hz, hz1⟩ := compression_residual hF hp (fun i => (hr i).ne') hs h0 he
  refine compressed_shift_identity r b (b ᵥ* G⁻¹) z (fun i j => G⁻¹ i j) (fun i j => Q i j) δ κ (fun i => (hr i).ne')
    ?_ ?_ (by simpa only [Matrix.trace, Matrix.diag_apply] using htr) hq hs (fun i => congrFun h0 i) hz hz1
  · intro i
    exact Finset.sum_congr rfl fun j _ => mul_comm (b j) ((G⁻¹) j i)
  · intro i j
    have hmul : ((diagonal r)⁻¹ + vecMulVec b b - δ • (1 : Matrix ι ι ℝ)) * G⁻¹ = 1 := by
      rw [← hg, Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)]
    rw [positive_diagonal_inverse r hr, Matrix.sub_mul, Matrix.add_mul, outer_mul,
      Matrix.smul_mul, one_mul] at hmul
    have h := congrArg (fun M : Matrix ι ι ℝ => M i j) hmul
    simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_mul, vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h
    have ht := congrArg (fun t : ℝ => r i * t) h
    rw [mul_sub, mul_add, ← mul_assoc, mul_inv_cancel₀ (hr i).ne', mul_ite,
      mul_one, mul_zero] at ht
    linear_combination ht

end
end SingularValueBounds.KL
