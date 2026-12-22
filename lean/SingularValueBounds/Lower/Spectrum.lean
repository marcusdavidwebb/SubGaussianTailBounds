import SingularValueBounds.Lower.Diagonal

/-! # The spectral formula for the exact lower shift -/
open Matrix Finset
open scoped Matrix
namespace SingularValueBounds.KL
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 950000

def compressionProjection (p : ι → ℝ) : Matrix ι ι ℝ := 1 - vecMulVec p p

def compressionMatrix (r p : ι → ℝ) :=
  compressionProjection p * diagonal r * compressionProjection p

theorem compressionProjection_symmetric (p : ι → ℝ) :
    (compressionProjection p).IsHermitian :=
  (isHermitian_one.sub (outer_posSemidef p).isHermitian)

theorem compressionMatrix_nonneg {r : ι → ℝ} (hr : ∀ i, 0 < r i) (p : ι → ℝ) :
    (compressionMatrix r p).PosSemidef := by
  have h := (PosDef.diagonal hr).posSemidef.conjTranspose_mul_mul_same (compressionProjection p)
  rwa [(compressionProjection_symmetric p).eq] at h

lemma compressionProjection_mulVec {p : ι → ℝ} (hn : ∑ i, p i * p i = 1) :
    compressionProjection p *ᵥ p = 0 := by
  rw [compressionProjection, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  simp [dotProduct, hn]

private theorem compressed_inverse {r p c : ι → ℝ} (hn : ∑ i, p i * p i = 1)
    {O : Matrix.unitaryGroup ι ℝ}
    (ht : compressionMatrix r p = (O : Matrix ι ι ℝ) * diagonal c * star (O : Matrix ι ι ℝ))
    {δ : ℝ} (hδ : ∀ i, δ * c i < 1) :
    let D := diagonal (fun i => c i / (1 - δ * c i))
    let Q := compressionProjection p + δ • ((O : Matrix ι ι ℝ) * D * star (O : Matrix ι ι ℝ))
    (∀ i j, Q i j = Q j i) ∧ Q *ᵥ p = 0 ∧
      compressionProjection p * (1 - δ • diagonal r) * Q = compressionProjection p := by
  intro D Q
  let P := compressionProjection p
  let T := compressionMatrix r p
  let W := (O : Matrix ι ι ℝ) * D * star (O : Matrix ι ι ℝ)
  have hp : P *ᵥ p = 0 := compressionProjection_mulVec hn
  have hpp : P * P = P := by
    dsimp [P, compressionProjection]
    rw [Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one, outer_mul_outer, hn, one_smul]
    abel
  have htp : T * P = T := by
    change P * diagonal r * P * P = P * diagonal r * P
    rw [Matrix.mul_assoc, hpp]
  have hpt : P * T = T := by
    change P * (P * diagonal r * P) = P * diagonal r * P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpp]
  have hw : W - δ • (T * W) = T := by
    dsimp only [T, W]
    rw [ht, unitary_conjugate_mul, diagonal_mul_diagonal, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [D, Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_assoc δ, ← one_sub_mul, mul_div_cancel₀ _ (sub_pos.mpr (hδ i)).ne']
    · simp [D, hij]
  have hpw : P * W = W := by
    have h := congrArg (fun M => P * M) hw
    simp only [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hpt] at h
    exact sub_left_inj.mp (h.trans hw.symm)
  have hwherm : W.IsHermitian := by
    have hd : D.IsHermitian := by
      ext i j
      by_cases h : i = j <;> simp [D, h, Ne.symm]
    dsimp [W]
    change _ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hd.eq, Matrix.mul_assoc]
  have hqp : Q *ᵥ p = 0 := by
    have hwp : W *ᵥ p = 0 := by
      have hm := congrArg Matrix.conjTranspose hpw
      rw [Matrix.conjTranspose_mul, hwherm.eq, (compressionProjection_symmetric p).eq] at hm
      calc
        W *ᵥ p = (W * P) *ᵥ p := by rw [hm]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hp, mulVec_zero]
    change (P + δ • W) *ᵥ p = 0
    rw [add_mulVec, smul_mulVec, hp, hwp, smul_zero, add_zero]
  have hpq : P * Q = Q := by
    change P * (P + δ • W) = _
    rw [Matrix.mul_add, Matrix.mul_smul, hpp, hpw]
  refine ⟨?_, hqp, ?_⟩
  · have hq : Q.IsHermitian := by
      change (P + δ • W)ᴴ = P + δ • W
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
        hwherm.eq, (compressionProjection_symmetric p).eq, P]
    intro i j
    have h := congrArg (fun M : Matrix ι ι ℝ => M j i) hq.eq
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  · have hdq : P * diagonal r * Q = T * Q := by
      change P * diagonal r * Q = P * diagonal r * P * Q
      rw [Matrix.mul_assoc (P * diagonal r), hpq]
    change P * (1 - δ • diagonal r) * Q = P
    rw [Matrix.mul_sub, mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, hpq, hdq]
    change P + δ • W - δ • (T * (P + δ • W)) = P
    rw [Matrix.mul_add, Matrix.mul_smul, htp, ← sub_eq_iff_eq_add.mp hw]
    abel

variable [Nonempty ι]

/-- The exact trace shift in diagonal coordinates. All compression
eigenvalues are included, including the zero along the removed direction. -/
theorem spectral_lower_shift {r p b c : ι → ℝ} {F δ : ℝ} (hF : F ≠ 0)
    (hp : ∀ i, r i = F * p i) (hn : ∑ i, p i * p i = 1) (hr : ∀ i, 0 < r i)
    {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (hg : G = (diagonal r)⁻¹ + vecMulVec b b - δ • (1 : Matrix ι ι ℝ))
    (htr : (G⁻¹).trace = ∑ i, r i)
    {O : Matrix.unitaryGroup ι ℝ}
    (ht : compressionMatrix r p = (O : Matrix ι ι ℝ) * diagonal c * star (O : Matrix ι ι ℝ))
    (hδ : ∀ i, δ * c i < 1) :
    ∑ i, p i ^ 2 * b i ^ 2 = δ + δ * ∑ j, c j / (1 - δ * c j) *
      ∑ i, (O.val i j)^2 * b i ^ 2 := by
  let D := diagonal (fun i => c i / (1 - δ * c i))
  let W := (O : Matrix ι ι ℝ) * D * star (O : Matrix ι ι ℝ)
  let Q := compressionProjection p + δ • W
  obtain ⟨hs, h0, he⟩ := compressed_inverse hn ht hδ
  have hqr : Q *ᵥ r = 0 := by
    have heq : r = F • p := funext hp
    rw [heq, mulVec_smul, show Q *ᵥ p = 0 from h0, smul_zero]
  have hid := diagonal_shift_identity hF hp hr hG hg htr (Q := Q) hs hqr he
  have hentry (i) : 1 - Q i i = p i ^ 2 - δ * W i i := by
    simp only [Q, compressionProjection, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsum : ∑ i, W i i * b i ^ 2 =
      ∑ j, c j / (1 - δ * c j) * ∑ i, (O.val i j) ^ 2 * b i ^ 2 := by
    have hw (i) : W i i = ∑ j, O.val i j * (c j / (1 - δ * c j)) * O.val i j := by
      dsimp only [W, D]
      rw [Matrix.mul_apply]
      simp only [mul_diagonal, Matrix.star_eq_conjTranspose, conjTranspose_apply, star_trivial]
    simp only [hw, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hentry, sub_mul, mul_assoc δ, sum_sub_distrib, ← mul_sum, hsum] at hid
  exact sub_eq_iff_eq_add.mp hid.symm

/-- Apply the spectral formula to the actual trace-preserving shift.
The vector `b` is the row in the eigenbasis of `R`. -/
theorem lowerShift_compressed {R : Matrix ι ι ℝ} (hR : R.PosDef) (a : ι → ℝ)
    {p c : ι → ℝ} {F : ℝ} (hF : F ≠ 0)
    (hp : ∀ i, hR.isHermitian.eigenvalues i = F * p i) (hn : ∑ i, p i * p i = 1)
    {O : Matrix.unitaryGroup ι ℝ}
    (ht : compressionMatrix hR.isHermitian.eigenvalues p =
      (O : Matrix ι ι ℝ) * diagonal c * star (O : Matrix ι ι ℝ))
    (hδ : ∀ i, lowerShift R hR a * c i < 1) :
    let b := star (hR.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ a
    ∑ i, p i ^ 2 * b i ^ 2 = lowerShift R hR a + lowerShift R hR a *
      ∑ j, c j / (1 - lowerShift R hR a * c j) * ∑ i, (O.val i j)^2 * b i ^ 2 := by
  intro b
  let U := hR.isHermitian.eigenvectorUnitary
  let r := hR.isHermitian.eigenvalues
  let δ := lowerShift R hR a
  let G := (diagonal r)⁻¹ + vecMulVec b b - δ • (1 : Matrix ι ι ℝ)
  have ha : U.val *ᵥ b = a := by
    change U.val *ᵥ (star U.val *ᵥ a) = a
    rw [Matrix.mulVec_mulVec, U.2.2, Matrix.one_mulVec]
  have hrot : R⁻¹ + vecMulVec a a - δ • (1 : Matrix ι ι ℝ) =
      U.val * G * star U.val := by
    have hinv := congrArg (fun B : Matrix ι ι ℝ => B⁻¹) (real_spectral_decomposition hR.isHermitian)
    change R⁻¹ = (U.val * diagonal r * star U.val)⁻¹ at hinv
    rw [unitary_conjugate_inverse] at hinv
    dsimp only [G]
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
      unitary_conjugate_scalar, unitary_conjugate_outer, ha, hinv]
  obtain ⟨hpos, htr⟩ := lowerShift_preserves hR a
  rw [hrot, unitary_conjugate_posDef_iff] at hpos
  rw [hrot, unitary_conjugate_inverse, unitary_conjugate_trace,
    real_spectral_trace hR.isHermitian] at htr
  exact spectral_lower_shift hF hp hn hR.eigenvalues_pos hpos rfl htr ht hδ

end
end SingularValueBounds.KL
