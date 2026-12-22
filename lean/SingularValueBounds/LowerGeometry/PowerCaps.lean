import SingularValueBounds.LowerGeometry.Spectral

/-! Sixth-power bounds from the lower spectral geometry. -/

open Finset
open scoped BigOperators

namespace SubGaussian.UnitLower

noncomputable section

set_option maxHeartbeats 1300000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

namespace Normalized

omit [DecidableEq ι] in
lemma sixth_sum_le_norm (h : Normalized p) :
    ∑ i,p i^6 ≤ (∑ i,p i^4)*Real.sqrt (∑ i,p i^4) := by
  let a := ∑ i,p i^4
  have ha : 0≤a := Finset.sum_nonneg fun i _ => pow_nonneg (h.pos i).le _
  have hp (i : ι) : p i^2≤Real.sqrt a := by
    apply (sq_le_sq₀ (sq_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [← pow_mul,Real.sq_sqrt ha]
    exact Finset.single_le_sum (s:=Finset.univ) (fun j _=>pow_nonneg (h.pos j).le 4)
      (Finset.mem_univ i)
  calc
    _ ≤ ∑ i,p i^4*Real.sqrt a := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [mul_le_mul_of_nonneg_left (hp i) (pow_nonneg (h.pos i).le 4)]
    _ = _ := by rw [← Finset.sum_mul]

lemma pair_squares_le_one (h : Normalized p) {i j : ι} (hij : i≠j) :
    p i^2+p j^2≤1 := by
  have hj := Finset.single_le_sum (s:=Finset.univ.erase i) (fun k _=>sq_nonneg (p k))
    (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),h.norm] at hj
  linarith only [hj]

omit [DecidableEq ι] in
private lemma variance_double_sum (a x : ι → ℝ) (ha : ∑ i,a i=1) :
    (∑ i,∑ j, a i*a j*(x i-x j)^2) =
      2*((∑ i,a i*(x i)^2)-(∑ i,a i*x i)^2) := by
  have ht (i j : ι) : a i*a j*(x i-x j)^2 =
      (a i*x i^2)*a j - (2*(a i*x i))*(a j*x j) + a i*(a j*x j^2) := by ring
  simp_rw [ht,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ha,mul_one]
  let S := ∑ i,a i*x i
  let Q := ∑ i,a i*x i^2
  change Q-(∑ i,2*(a i*x i)*S)+(∑ i,a i*Q)=2*(Q-S^2)
  have h1 : (∑ i,2*(a i*x i)*S)=2*S^2 := by
    rw [← Finset.sum_mul,← Finset.mul_sum]
    change 2*S*S=2*S^2
    ring
  have h2 : (∑ i,a i*Q)=Q := by rw [← Finset.sum_mul,ha,one_mul]
  rw [h1,h2]
  ring

lemma sixth_sum_le_variance (h : Normalized p) :
    ∑ i,p i^6 ≤ (∑ i,p i^4)^2 +
      2*((∑ i,p i^4)-(∑ i,p i^3)^2) := by
  let a := fun i => p i^2
  have hpair (i j : ι) : (p i^2-p j^2)^2 ≤ 2*(p i-p j)^2 := by
    by_cases hij : i=j
    · subst j
      simp
    have hh := h.pair_squares_le_one hij
    have hsq : (p i+p j)^2 ≤ 2 := by nlinarith only [hh,sq_nonneg (p i-p j)]
    have hc := mul_le_mul_of_nonneg_left hsq (sq_nonneg (p i-p j))
    nlinarith only [hc]
  have hsum : (∑ i,∑ j,a i*a j*(p i^2-p j^2)^2) ≤
      ∑ i,∑ j,a i*a j*(2*(p i-p j)^2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hpair i j) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hfac (i j : ι) : a i*a j*(2*(p i-p j)^2) = 2*(a i*a j*(p i-p j)^2) := by ring
  simp_rw [hfac,← Finset.mul_sum] at hsum
  rw [variance_double_sum a (fun i => p i^2) h.norm,
    variance_double_sum a p h.norm] at hsum
  have h₁ (i : ι) : a i*(p i^2)^2=p i^6 := by unfold a; ring
  have h₂ (i : ι) : a i*p i^2=p i^4 := by unfold a; ring
  have h₃ (i : ι) : a i*p i=p i^3 := by unfold a; ring
  simp_rw [h₁,h₂,h₃] at hsum
  linarith only [hsum]

lemma sixth_sum_cap (h : Normalized p) :
    ∑ i,p i^6 ≤ min ((∑ i,p i^4)*Real.sqrt (∑ i,p i^4))
      ((∑ i,p i^4)^2+2*((∑ i,p i^4)-(∑ i,p i^3)^2)) :=
  le_min h.sixth_sum_le_norm h.sixth_sum_le_variance

end Normalized

lemma mixed_cubic_bound {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    27*u^2*v ≤ 4*(u+v)^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (u-2*v)) (show 0≤4*u+v by positivity)]

end
end SubGaussian.UnitLower
