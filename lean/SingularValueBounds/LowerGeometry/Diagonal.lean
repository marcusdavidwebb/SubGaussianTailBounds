import SingularValueBounds.LowerGeometry.Spectral

/-! Diagonal weights of the compressed resolvent and their power-sum caps. -/

open Finset Matrix
open scoped BigOperators Matrix

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL

noncomputable section

set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

namespace Normalized

lemma compression_diag_general (r p : ι → ℝ) (i : ι) :
    compressionMatrix r p i i =
      r i - 2*r i*p i^2 + (∑ j, r j*p j^2)*p i^2 := by
  unfold compressionMatrix compressionProjection
  rw [Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one, Matrix.sub_mul,
    outer_mul_diagonal, diagonal_mul_outer, outer_mul_outer]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul]
  have h (j : ι) : (p j * r j) * p j = r j*p j^2 := by ring
  simp_rw [h]
  ring

lemma compression_sq_diagonal (h : Normalized p) (i : ι) :
    (compressionMatrix p p ^ 2) i i =
      p i^2*(1+(∑ j,p j^4)-2*p i^2-(p i-(∑ j,p j^3))^2) := by
  let P := compressionProjection p
  let D := Matrix.diagonal p
  let u := fun j => p j^2
  let w := fun j => p j^2-(∑ k,p k^3)*p j
  have hPD : P * P = P := h.projected
  have hDP : D * P * D = Matrix.diagonal u-Matrix.vecMulVec u u := by
    unfold P D compressionProjection u
    rw [Matrix.mul_sub,mul_one,Matrix.sub_mul,Matrix.diagonal_mul_diagonal,
      diagonal_mul_outer,outer_mul_diagonal]
    congr 2
    · funext j
      ring
    · funext j
      ring
    · funext j
      ring
  have hW : P *ᵥ u = w := by
    unfold P compressionProjection
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec]
    ext j
    have he : p ⬝ᵥ u = ∑ k,p k^3 := by
      unfold dotProduct u
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [he]
    simp [w,u,mul_comm]
  have hWP : u ᵥ* P = w := by
    have hSym : Pᵀ=P := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (compressionProjection_symmetric p).eq
    rw [← hSym,Matrix.vecMul_transpose,hW]
  have hSquare : (compressionMatrix p p)^2 =
      compressionMatrix u p - Matrix.vecMulVec w w := by
    rw [pow_two]
    change (P*D*P)*(P*D*P) = P*Matrix.diagonal u*P-Matrix.vecMulVec w w
    calc
      _ = P*(D*P*D)*P := by
        calc
          _ = P*D*(P*P)*D*P := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hPD]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDP,Matrix.mul_sub,Matrix.sub_mul,mul_outer,outer_mul,hW,hWP]
  rw [hSquare,Matrix.sub_apply,Matrix.vecMulVec_apply,compression_diag_general]
  have hu (j : ι) : u j*p j^2=p j^4 := by unfold u; ring
  simp_rw [hu]
  unfold u w
  ring

lemma compression_sq_diagonal_nonneg (h : Normalized p) (i : ι) :
    0 ≤ (compressionMatrix p p^2) i i := by
  let T := compressionMatrix p p
  have hT : T.IsHermitian := (compressionMatrix_nonneg h.pos p).isHermitian
  have hsym : ∀ i j, T j i = T i j := fun i j =>
    congrArg (fun A : Matrix ι ι ℝ => A i j)
      (show Tᵀ=T by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.eq)
  rw [pow_two,Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => by
    change 0≤T i j*T j i
    rw [hsym i j]
    exact mul_self_nonneg _

end Normalized

/-- The diagonal weights of the sum of the two lower-barrier quadratic forms. -/
def lowerMixedWeight (p : ι → ℝ) (i : ι) : ℝ :=
  p i^2+(compressionMatrix p p^2) i i

namespace Normalized

lemma lowerMixedWeight_nonneg (h : Normalized p) (i : ι) : 0≤lowerMixedWeight p i :=
  add_nonneg (sq_nonneg _) (h.compression_sq_diagonal_nonneg i)

lemma lowerMixedWeight_sum (h : Normalized p) :
    ∑ i,lowerMixedWeight p i =
      2-(∑ i,p i^4)-((∑ i,p i^4)-(∑ i,p i^3)^2) := by
  unfold lowerMixedWeight
  rw [Finset.sum_add_distrib,h.norm]
  change 1 + Matrix.trace (compressionMatrix p p^2) = _
  rw [h.compression_sq]
  ring

lemma lowerMixedWeight_le (h : Normalized p) (i : ι) :
    lowerMixedWeight p i ≤ p i^2*(2+(∑ j,p j^4)-2*p i^2) := by
  unfold lowerMixedWeight
  rw [h.compression_sq_diagonal]
  nlinarith only [mul_nonneg (sq_nonneg (p i)) (sq_nonneg (p i-(∑ j,p j^3)))]

lemma lowerMixedWeight_cap (h : Normalized p) (i : ι) :
    lowerMixedWeight p i ≤ (2+(∑ j,p j^4))^2/8 := by
  refine (h.lowerMixedWeight_le i).trans ?_
  nlinarith only [sq_nonneg (4*p i^2-(2+(∑ j,p j^4)))]

lemma lowerMixedWeight_square (h : Normalized p) :
    ∑ i,(lowerMixedWeight p i)^2 ≤ (∑ i,p i^4)*(2-(∑ i,p i^4))^2 := by
  let a := ∑ i,p i^4
  let y := fun i => p i^2
  let f := fun z : ℝ => z*(2+a-2*z)^2
  let slope := (2+a)^2-8*(2+a)*a+12*a^2
  have hy : ∑ i,y i=1 := h.norm
  have hy2 : ∑ i,(y i)^2=a := by simp only [y,a,← pow_mul,show 2*2=4 by decide]
  have ha : a≤1 := h.power_four_le_one
  have hy1 (i : ι) : y i≤1 := by
    exact (Finset.single_le_sum (s := Finset.univ) (fun j _ => sq_nonneg (p j))
      (Finset.mem_univ i)).trans_eq h.norm
  have htangent (i : ι) : f (y i) ≤ f a+slope*(y i-a) := by
    have h : 0≤4*(y i-a)^2*(2-a-y i) := by
      exact mul_nonneg (by positivity) (by linarith only [ha,hy1 i])
    dsimp [f,slope]
    nlinarith only [h]
  calc
    _ ≤ ∑ i,y i*f (y i) := by
      apply Finset.sum_le_sum
      intro i _
      have hbound := pow_le_pow_left₀ (h.lowerMixedWeight_nonneg i) (h.lowerMixedWeight_le i) 2
      dsimp [y,f,a]
      rw [mul_pow] at hbound
      linarith only [hbound]
    _ ≤ ∑ i,y i*(f a+slope*(y i-a)) :=
      Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (htangent i) (sq_nonneg _))
    _ = _ := by
      have he i : y i*(f a+slope*(y i-a)) = f a*y i+slope*(y i)^2-(slope*a)*y i := by ring
      simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hy,hy2,mul_one]
      unfold f a
      ring

lemma lowerMixedWeight_cube (h : Normalized p) :
    ∑ i,(lowerMixedWeight p i)^3 ≤
      ((2+(∑ j,p j^4))^2/8)*((∑ i,p i^4)*(2-(∑ i,p i^4))^2) := by
  let d := (2+(∑ j,p j^4))^2/8
  calc
    _ ≤ ∑ i,d*(lowerMixedWeight p i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hcap : lowerMixedWeight p i≤d := h.lowerMixedWeight_cap i
      nlinarith only [mul_le_mul_of_nonneg_right hcap (sq_nonneg (lowerMixedWeight p i))]
    _ = d*(∑ i,(lowerMixedWeight p i)^2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h.lowerMixedWeight_square (by unfold d; positivity)

end Normalized

end
end SubGaussian.UnitLower
