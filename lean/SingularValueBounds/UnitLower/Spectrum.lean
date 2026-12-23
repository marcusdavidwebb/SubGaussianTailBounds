import SingularValueBounds.UnitLower.Shape

/-! # Traces and the top eigenvalue of the compression -/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL Finset Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p β : ι → ℝ}
  {O : Matrix.unitaryGroup ι ℝ} {b : ℝ}

namespace Normalized

theorem projected (h : Normalized p) :
    compressionProjection p * compressionProjection p = compressionProjection p := by
  unfold compressionProjection
  rw [Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one, outer_mul_outer,
    h.sum_one, one_smul, sub_self, sub_zero]

theorem compression_diag (p : ι → ℝ) (i : ι) :
    compressionMatrix p p i i = p i - 2*p i^3 + (∑ j, p j^3)*p i^2 := by
  unfold compressionMatrix compressionProjection
  rw [Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one, Matrix.sub_mul,
    outer_mul_diagonal, diagonal_mul_outer, outer_mul_outer]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, ← sq, ← pow_succ]
  ring

theorem compression_trace (h : Normalized p) :
    (compressionMatrix p p).trace = (∑ i, p i) - ∑ i, p i ^ 3 := by
  simp only [Matrix.trace, Matrix.diag, compression_diag, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, h.norm]
  ring

theorem compression_sq (h : Normalized p) :
    (compressionMatrix p p ^ 2).trace = 1 - 2*(∑ i, p i ^ 4) + (∑ i, p i ^ 3)^2 := by
  let Q := compressionProjection p
  let T := compressionMatrix p p
  have hleft : Q * T = T := by
    unfold Q T compressionMatrix
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.projected]
  have hright : T * Q = T := by
    unfold Q T compressionMatrix
    rw [Matrix.mul_assoc, h.projected]
  have he : trace (T^2) = trace (T * diagonal p) := by
    rw [sq]
    change trace (T * (Q * diagonal p * Q)) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hright, Matrix.trace_mul_cycle, hleft]
  rw [he]
  have hentry (i : ι) : (T * diagonal p) i i =
      p i^2 - 2*p i^4 + (∑ j, p j^3)*p i^3 := by
    rw [Matrix.mul_diagonal, show T i i = _ from compression_diag p i]; ring
  simp only [trace, Matrix.diag, hentry, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.norm]
  ring

omit [DecidableEq ι] in
private theorem bessel (h : Normalized p) {v : ι → ℝ} (hv : ∑ i, v i^2 = 1)
    (hp : ∑ i, p i * v i = 0) (i : ι) : v i^2 ≤ 1-p i^2 := by
  have hb (j : ι) : (p i*p j + v i*v j)^2 =
      p i^2*p j^2 + (2*p i*v i)*(p j*v j) + v i^2*v j^2 := by ring
  have hs := single_le_sum (s := univ)
    (f := fun j => (p i*p j + v i*v j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  simp_rw [hb, sum_add_distrib, ← mul_sum, hp, hv, h.norm] at hs
  nlinarith only [hs, sq_nonneg (p i^2 + v i^2 - 1)]

/-- In the Rayleigh quotient use the largest and second largest squared
coordinates. The projection constraint controls the mass on the first. -/
theorem rayleigh (h : Normalized p) {v : ι → ℝ} (hv : ∑ i, v i^2 = 1)
    (hp : ∑ i, p i * v i = 0) :
    4*(∑ i, p i * v i^2)^2 ≤ 1 + 2*(∑ i, p i^4) := by
  have hne : univ.Nonempty (α := ι) := by
    by_contra! he
    simp [he] at hv
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => p i^2) hne
  let a := fun j => if j=i then 0 else p j^2
  obtain ⟨k, _, hk⟩ := exists_max_image univ a hne
  have htop : a k ≤ p i^2 := by
    unfold a
    split
    · exact sq_nonneg _
    · exact hi _ (mem_univ _)
  have hlow : (p i^2)^2 + (a k)^2 ≤ ∑ j, p j^4 := by
    rw [← add_sum_erase _ _ (mem_univ i), ← pow_mul]
    refine add_le_add le_rfl ?_
    unfold a
    split
    · rw [zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => by positivity
    · rw [← pow_mul]
      exact single_le_sum (f := fun j => p j^4) (fun _ _ => by positivity) (mem_erase.mpr ⟨‹_›, mem_univ _⟩)
  have hrest : ∑ j ∈ univ.erase i, p j^2*v j^2 ≤ a k*(1-v i^2) := by
    rw [← hv, ← sum_erase_eq_sub (mem_univ i), mul_sum]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa only [a, if_neg (mem_erase.mp hj).1] using hk j (mem_univ _)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => p i*v i) v
  simp only [mul_pow, hv, mul_one, mul_assoc, ← sq] at hcs
  have hs : ∑ j, p j^2*v j^2 ≤ p i^2*(1-p i^2)+a k*p i^2 := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    linarith only [hrest, mul_le_mul_of_nonneg_left (h.bessel hv hp i) (sub_nonneg.mpr htop)]
  linarith only [hcs, hs, hlow, sq_nonneg (1-2*p i^2), sq_nonneg (p i^2-a k)]

end Normalized

namespace Compression

theorem b_nonneg (h : Compression p β O b) : 0 ≤ b := by
  obtain ⟨i, rfl⟩ := h.attains
  exact h.nonneg i

theorem squared (h : Compression p β O b) :
    ∑ i, β i^2 = 1 - 2*(∑ i, p i^4) + (∑ i, p i^3)^2 := by
  have he := h.toNormalized.compression_sq
  rw [h.spec, sq, unitary_conjugate_mul, unitary_conjugate_trace, diagonal_mul_diagonal,
    trace_diagonal] at he
  simpa only [← sq] using he

theorem rayleigh (h : Compression p β O b) (hb : 0 < b) :
    ∃ v : ι → ℝ, (∑ i, v i^2) = 1 ∧ (∑ i, p i*v i) = 0 ∧ (∑ i, p i*v i^2) = b := by
  obtain ⟨k, hk⟩ := h.attains
  let v := fun i => O.val i k
  have hv : ∑ i, v i^2 = 1 := by
    have he := congrArg (fun M : Matrix ι ι ℝ => M k k) O.2.1
    simpa only [v, Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      star_trivial, ← sq, Matrix.one_apply_eq] using he
  have he : compressionMatrix p p *ᵥ v = b • v := by
    have hh := congrArg (fun M : Matrix ι ι ℝ => M * O.val) h.spec
    simp only [Matrix.mul_assoc, O.2.1, mul_one] at hh
    funext i
    have hk' := congrArg (fun M : Matrix ι ι ℝ => M i k) hh
    change (compressionMatrix p p * O.val) i k = (O.val * diagonal β) i k at hk'
    rw [mul_diagonal, hk] at hk'
    simpa only [v, Pi.smul_apply, smul_eq_mul, mul_comm,
      Matrix.mul_apply, Matrix.mulVec, dotProduct] using hk'
  let P := compressionProjection p
  have hsym : Pᵀ = P := by simpa using (compressionProjection_symmetric p).eq
  have hp : p ⬝ᵥ v = 0 := by
    apply mul_left_cancel₀ hb.ne'
    rw [← smul_eq_mul, ← dotProduct_smul, ← he]
    unfold compressionMatrix
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hsym, compressionProjection_mulVec h.toNormalized.sum_one]
    simp
  have hpv : P *ᵥ v = v := by
    rw [show P = 1 - vecMulVec p p from rfl, sub_mulVec, one_mulVec,
      vecMulVec_mulVec, hp]
    simp
  have hs : v ⬝ᵥ (compressionMatrix p p *ᵥ v) = b := by
    rw [he, dotProduct_smul, smul_eq_mul, show v ⬝ᵥ v = 1 by simpa [dotProduct, sq] using hv,
      mul_one]
  refine ⟨v, hv, hp, ?_⟩
  change v ⬝ᵥ ((P * diagonal p * P) *ᵥ v) = b at hs
  rw [← Matrix.mulVec_mulVec, hpv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hsym, hpv] at hs
  simpa only [dotProduct, Matrix.mulVec_diagonal, mul_left_comm, ← sq] using hs

theorem b_le (h : Compression p β O b) {w : ℝ} (hw : ∀ i, p i ≤ w) : b ≤ w := by
  rcases h.b_nonneg.eq_or_lt with hb | hb
  · obtain ⟨i, _⟩ := h.attains
    exact hb.ge.trans ((h.pos i).le.trans (hw i))
  obtain ⟨v, hv, _, he⟩ := h.rayleigh hb
  rw [← he]
  exact (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_right (hw i)
    (sq_nonneg (v i)))).trans_eq (by rw [← mul_sum, hv, mul_one])

theorem shape (h : Compression p β O b) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x^2 = ∑ i, p i^4) :
    Shape (∑ i, p i) x (∑ i, p i^3) (∑ i, β i^2) b := by
  have hn := h.toNormalized
  refine ⟨hn.sum_ge, hx, sum_nonneg fun i _ => pow_nonneg (h.pos i).le _,
    h.b_nonneg, hn.third_lower, hn.third_upper hx hx', by rw [hx']; exact h.squared, ?_, ?_,
    by rw [hx']; exact hn.fourth_lower⟩
  · obtain ⟨i, hi⟩ := h.attains
    rw [← hi]
    exact single_le_sum (fun i _ => sq_nonneg _) (mem_univ i)
  · rcases h.b_nonneg.eq_or_lt with hb | hb
    · rw [← hb]; nlinarith [sq_nonneg x]
    obtain ⟨v, hv, hp, he⟩ := h.rayleigh hb
    rw [← he, hx']
    exact hn.rayleigh hv hp

end Compression
end SubGaussian.UnitLower
