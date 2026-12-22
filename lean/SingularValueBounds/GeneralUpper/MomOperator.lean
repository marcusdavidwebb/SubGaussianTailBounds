import SingularValueBounds.GeneralUpper.MomShape

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
lemma comparison_eigenvalue_cap {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {m r d : ℝ} (hm0 : 0 ≤ m) (hm : normalizedUpperMean x ≤ m)
    (hr0 : 0 ≤ r) (hr : 6*r^2-2*m*r-1 ≥ 0) (hd : r*(2+m*r)/3 ≤ d) (i : ι) :
    normalizedUpperEigenvalue x i ≤ d := by
  let y := (m+Real.sqrt (m^2+6))/6
  have hy0 : 0 < y := by unfold y; positivity
  have hysq := Real.sq_sqrt (show 0 ≤ m^2+6 by positivity)
  have hyeq : 6*y^2-2*m*y-1 = 0 := by
    dsimp [y]
    nlinarith only [hysq]
  have hym : 0 ≤ 4*y-m := by
    have hmroot := Real.sqrt_le_sqrt (show m^2 ≤ m^2+6 by linarith)
    rw [Real.sqrt_sq hm0] at hmroot
    dsimp [y]
    linarith only [hmroot,hm0]
  have hyr : y ≤ r := by
    by_contra! hlt
    have hprod : 0 < (y-r)*(6*(y+r)-2*m) := by
      refine mul_pos (sub_pos.mpr hlt) ?_
      have h1 : 0 < r*(6*r-2*m) := by nlinarith only [hr]
      have h2 := pos_of_mul_pos_right h1 hr0
      linarith only [h2,hy0]
    nlinarith only [hyeq,hr,hprod]
  have hpoly : x i+m*(x i)^2-2*(x i)^3 ≤ y*(2+m*y)/3 := by
    have hnonneg : 0 ≤ ((x i)-y)^2*(2*(x i)+4*y-m) := by
      exact mul_nonneg (sq_nonneg _) (by linarith only [hx i,hym])
    nlinarith only [hnonneg,congrArg (fun z : ℝ => z*(y-x i)) hyeq,
      congrArg (fun z : ℝ => z*(y/3)) hyeq]
  have hval : y*(2+m*y)/3 ≤ r*(2+m*r)/3 := by
    have h := mul_le_mul hyr (add_le_add_right (mul_le_mul_of_nonneg_left hyr hm0) 2)
      (by positivity) hr0
    exact div_le_div_of_nonneg_right h (by norm_num)
  unfold normalizedUpperEigenvalue
  refine le_trans ?_ (hpoly.trans (hval.trans hd))
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (x i))]

omit [DecidableEq ι] [Nonempty ι] in
lemma normalized_comparison_trace {x : ι → ℝ} (h2 : ∑ i, x i^2=1) :
    (∑ i, normalizedUpperEigenvalue x i) = (∑ i, x i)-normalizedUpperMean x := by
  unfold normalizedUpperEigenvalue
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h2,mul_one]
  unfold normalizedUpperMean
  ring

omit [Nonempty ι] in
/-- Rowwise weighted Cauchy–Schwarz for the symmetric normalized comparison. -/
lemma normalized_comparison_square {x : ι → ℝ} (h2 : ∑ i, x i^2=1) :
    (∑ i, (normalizedUpperEigenvalue x i)^2) ≤ 1-(∑ i, x i^4) := by
  let w := fun i => x i^2
  let A := fun i j => (if i=j then 1-2*w i else 0)+w i*w j
  have hw (i : ι) : 0 ≤ w i := sq_nonneg _
  have ha (i j : ι) : 0 ≤ A i j := by
    by_cases hij : i=j
    · simp only [A,hij,if_true]
      nlinarith only [sq_nonneg (1-w j)]
    · simp only [A,hij,if_false,zero_add]
      exact mul_nonneg (hw i) (hw j)
  have hrow (i : ι) : ∑ j, A i j = 1-w i := by
    unfold A
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,show (∑ j,w j)=1 from h2,mul_one]
    ring
  have hsym (i j : ι) : A i j = A j i := by
    rcases eq_or_ne i j with rfl|hij
    · rfl
    · simp only [A,hij,hij.symm,if_false,zero_add,mul_comm]
  have hAx (i : ι) : (∑ j, A i j*x j) = normalizedUpperEigenvalue x i := by
    simp only [A,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    have he : (∑ j, (if i=j then 1-2*w i else 0)*x j) = (1-2*w i)*x i := by
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [he]
    have hm : (∑ j,w j*x j)=normalizedUpperMean x := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [w]
      ring
    rw [hm]
    unfold w normalizedUpperEigenvalue
    ring
  have hbound (i : ι) :
      (normalizedUpperEigenvalue x i)^2 ≤ ∑ j, A i j*w j := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (fun j => Real.sqrt (A i j)) (fun j => Real.sqrt (A i j)*x j)
    have he (j : ι) :
        Real.sqrt (A i j)*(Real.sqrt (A i j)*x j) = A i j*x j := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt (ha i j)]
    simp_rw [he,mul_pow,Real.sq_sqrt (ha i _)] at h
    rw [hAx,hrow] at h
    refine h.trans ?_
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (hw j))
      (sub_le_self _ (hw i))
  refine (Finset.sum_le_sum (fun i _ => hbound i)).trans_eq ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hsym _ _, hrow]
  have he (i : ι) : (1-w i)*w i = x i^2-x i^4 := by unfold w; ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,h2]

end
end SingularValueBounds.KL.GeneralUpper
