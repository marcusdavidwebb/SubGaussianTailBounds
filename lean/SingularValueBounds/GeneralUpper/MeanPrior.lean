import SingularValueBounds.GeneralUpper.MeanCosts
import SingularValueBounds.GeneralUpper.MomTransfer
import SingularValueBounds.GeneralUpper.WeightedComparison

/-! Two bounds for the exponential weighted by the unshifted quadratic form. -/
open MeasureTheory Real
namespace SingularValueBounds.KL.GeneralUpper
noncomputable section

variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {s α l P : ℝ}

private lemma det_eq {b : ι → ℝ} (hb : ∀ i, 0 < 1-2*b i) :
    detFactor b = exp (∑ i, -log (1-2*b i)/2) := by
  rw [detFactor, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [neg_div, exp_neg, ← Real.log_sqrt (hb i).le, Real.exp_log (Real.sqrt_pos.mpr (hb i))]

lemma det_tilt (hg : ∀ i, A x s α i < 1) :
    detFactor (fun i => A x s α i/2) = exp (J x s α+s*∑ i, x i) := by
  rw [det_eq (b:=fun i => A x s α i/2) (fun i => by linarith [hg i])]
  congr 1
  rw [J, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_add_cancel]
  simp_rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

private lemma det_residual {l : ℝ} :
    let b := fun i => (x i)^2/A x s 0 i
    let a := fun i => A x s 0 i/2
    (∑ i, l*b i)-1 + (∑ i, -log (1-2*(a i-l*b i))/2) =
      J x s 0+s*(∑ i, x i)+(R x s l -1) := by
  intro b a
  rw [J, Finset.sum_sub_distrib, Finset.mul_sum, sub_add_cancel, R]
  have h (i : ι) : -log (1-A x s 0 i)/2 + residualCost (2*l*(x i)^2) (A x s 0 i)/2 =
      l*b i + -log (1-2*(a i-l*b i))/2 := by
    have he : 1-A x s 0 i + 2*l*(x i)^2/A x s 0 i = 1-2*(a i-l*b i) := by
      unfold a b
      ring
    rw [residualCost, jointCost, he]
    unfold b
    ring
  have ht := Finset.sum_congr (show (Finset.univ : Finset ι) = Finset.univ from rfl) (fun i _ => h i)
  simp only [Finset.sum_add_distrib] at ht
  linarith

private lemma prior_bound (ha : ∀ i, 0 < A x s 0 i)
    (hg : ∀ i, A x s 0 i < 1) (hl : 0 < l)
    (hc : J x s 0 + log (W x s+exp (R x s l-1)/l) ≤ P) :
    weightedBound (fun i => A x s 0 i/2) (fun i => (x i)^2/A x s 0 i) l ≤
      exp (s*(∑ i, x i)+P) := by
  let b := fun i => (x i)^2/A x s 0 i
  let a := fun i => A x s 0 i/2
  have hd (i : ι) : 0 < 1-2*(a i-l*b i) := by
    unfold a b
    linarith [hg i, mul_nonneg hl.le (div_nonneg (sq_nonneg (x i)) (ha i).le)]
  have hw : (∑ i, b i * ((1-2*a i)⁻¹-1)) = W x s := by
    apply Finset.sum_congr rfl
    intro i _
    unfold a b
    rw [show 1-2*(A x s 0 i/2) = 1-A x s 0 i by ring]
    have := ha i
    have := sub_pos.mpr (hg i)
    field_simp
    ring
  have hw0 : 0 ≤ W x s :=
    Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hg i).le))
  have h := exp_le_exp.mpr (add_le_add_right hc (s*∑ i, x i))
  rw [show s*(∑ i,x i) + (J x s 0 + log (W x s+exp (R x s l-1)/l)) =
      J x s 0+s*(∑ i,x i)+log (W x s+exp (R x s l-1)/l) by ring,
    exp_add, exp_log (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  change weightedBound a b l = _
  rw [weightedBound, hw, det_eq hd, det_tilt hg, div_mul_eq_mul_div,
    ← exp_add, det_residual (x:=x) (s:=s) (l:=l), exp_add (J x s 0+s*(∑ i,x i))]
  ring

variable {Ω : Type*} [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

def Prior (μ : Measure Ω) (x : ι → ℝ) (Y : Ω → ι → ℝ) (s P : ℝ) :=
  let V := fun ω => unshiftedQuadratic x Y ω * exp (s*comparisonQuadratic x Y ω)
  Integrable V μ ∧ (∫ ω, V ω ∂μ) ≤ exp (s*(∑ i, x i)+P)

set_option maxHeartbeats 1000000 in
lemma prior_weighted (D : ShiftData μ x Y X L p g q)
    (ha : ∀ i, 0 < A x s 0 i) (hg : ∀ i, A x s 0 i < 1) (hl : 0 < l)
    (hc : J x s 0 + log (W x s+exp (R x s l-1)/l) ≤ P) : Prior μ x Y s P := by
  let a := fun i => √(A x s 0 i)
  let b := fun i => (x i)^2/A x s 0 i
  have ha' (i) : a i^2 = A x s 0 i := Real.sq_sqrt (ha i).le
  have h := weighted_comparison D.hsg D.hY (a:=a) (b:=b) (s:=fun i => A x s 0 i/2)
    (by intro i; rw [ha']; ring) (fun i => by linarith [hg i])
    (fun i => div_nonneg (sq_nonneg _) (ha i).le) hl
  have hu (ω) : (∑ i, b i*(a i*Y ω i)^2) = unshiftedQuadratic x Y ω := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,ha',mul_pow]
    unfold b
    field_simp [(ha i).ne']
  have hv (ω) : (∑ i, (a i*Y ω i)^2)/2 = s*comparisonQuadratic x Y ω := by
    rw [comparisonQuadratic,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,ha',A,tilt,normalizedUpperEigenvalue]
    ring
  dsimp only at h
  simp_rw [hu,hv] at h
  exact ⟨h.1,h.2.trans (prior_bound ha hg hl hc)⟩

set_option maxHeartbeats 1000000 in
lemma prior_simple (D : ShiftData μ x Y X L p g q) (hs : 0 < s) (hα : 0 < α)
    (hg : ∀ i, A x s α i < 1) (hc : J x s α - 1 - log α ≤ P) : Prior μ x Y s P := by
  let U := unshiftedQuadratic x Y
  let Q := comparisonQuadratic x Y
  let f := fun ω => U ω * exp (s*Q ω)
  let V := fun ω => exp (1 * ∑ i, (A x s α i/2)*(Y ω i)^2)
  let b := exp (-1-log α)
  have hA (i : ι) : A x s α i = 2*s*normalizedUpperEigenvalue x i+2*α*(x i)^2 := rfl
  have ha (i : ι) : 0 ≤ A x s α i/2 := by
    rw [hA]
    have := comparison_eigenvalue_nonneg (fun i => (D.hx i).le) i
    positivity
  obtain ⟨hi,hv⟩ := diagonal_quadratic_exponential_bound D.hsg D.hY
    (fun i => A x s α i/2) ha 1 zero_le_one (fun i => by linarith [hg i])
  have he (ω) : 1 * (∑ i, (A x s α i/2)*(Y ω i)^2) = s*Q ω + α*U ω := by
    unfold Q U comparisonQuadratic unshiftedQuadratic
    rw [one_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hA]
    ring
  have hpt (ω) : f ω ≤ b * V ω := by
    unfold f b V
    rw [he, ← exp_add, show -1-log α+(s*Q ω+α*U ω) = (α*U ω-1)-log α+s*Q ω by ring,
      exp_add, exp_sub, exp_log hα]
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    rw [le_div_iff₀ hα]
    linarith only [Real.add_one_le_exp (α*U ω-1)]
  have hi' : Integrable f μ := by
    have hm := D.hY
    apply (hi.const_mul b).mono' (by unfold f Q U comparisonQuadratic unshiftedQuadratic; fun_prop)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f ω from
      mul_nonneg (unshiftedQuadratic_nonneg x Y ω) (exp_nonneg _))]
    exact hpt ω
  refine ⟨hi', (integral_mono hi' (hi.const_mul b) hpt).trans ?_⟩
  rw [integral_const_mul]
  simp only [one_pow, mul_one] at hv
  rw [← detFactor, det_tilt hg] at hv
  refine (mul_le_mul_of_nonneg_left hv (Real.exp_nonneg _)).trans ?_
  rw [← exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end
end SingularValueBounds.KL.GeneralUpper
