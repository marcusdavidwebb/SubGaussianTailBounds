import SingularValueBounds.GeneralUpper.ShiftData
import SingularValueBounds.KL.Upper.Margin

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι]

private def firstLoss (x : ι → ℝ) (h : ℝ) : ℝ :=
  ∑ i, (h*x i-Real.log (1+h*x i))

private def firstComparison (a h : ℝ) : ℝ :=
  h/a-Real.log (1+h*a)/a^2

/-- Cauchy–Schwarz yields the harmonic-mean bound with weights xᵢ². -/
private lemma harmonic_compare {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h2 : ∑ i, (x i)^2 = 1) {h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hm : normalizedUpperMean x ≤ a) :
    1/(1+h*a) ≤ ∑ i, (x i)^2/(1+h*x i) := by
  let d := fun i => (1+h*x i)
  have hd (i : ι) : 0 < d i := by dsimp [d]; positivity [hx i]
  have hds (i : ι) : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr (hd i)
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun i => x i/Real.sqrt (d i)) (fun i => x i*Real.sqrt (d i))
  have he (i : ι) : (x i/Real.sqrt (d i))*(x i*Real.sqrt (d i)) = (x i)^2 := by
    field_simp [(hds i).ne']
  simp_rw [he, div_pow, mul_pow, Real.sq_sqrt (hd _).le] at hC
  have hsum : ∑ i, (x i)^2*d i = 1+h*normalizedUpperMean x := by
    have hpoint (i : ι) : (x i)^2*d i = (x i)^2+h*(x i)^3 := by dsimp [d]; ring
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2, normalizedUpperMean]
  rw [h2, one_pow, hsum] at hC
  apply (div_le_iff₀ (by positivity : 0 < 1+h*a)).mpr
  refine hC.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun i _ =>
    div_nonneg (sq_nonneg _) (hd i).le))
  exact add_le_add_right (mul_le_mul_of_nonneg_left hm hh) _

private lemma firstLoss_hasDerivAt {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {h : ℝ} (hh : 0 ≤ h) :
    HasDerivAt (firstLoss x) (h*(∑ i, (x i)^2/(1+h*x i))) h := by
  have he (i : ι) : HasDerivAt (fun q : ℝ => q*x i-Real.log (1+q*x i))
      (h*((x i)^2/(1+h*x i))) h := by
    have hd : 1+h*x i ≠ 0 := ne_of_gt (by positivity [hx i])
    have hv := (hasDerivAt_id h).mul_const (x i)
    convert! hv.sub ((hv.const_add 1).log (by simpa only [id_eq] using hd)) using 1
    simp only [id_eq, one_mul]
    field_simp [hd]
    ring
  simpa only [firstLoss, Finset.mul_sum, Finset.sum_fn] using!
    HasDerivAt.sum (u := Finset.univ) (fun i _ => he i)

private lemma firstComparison_hasDerivAt {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    HasDerivAt (firstComparison a) (h/(1+h*a)) h := by
  have hd : 1+h*a ≠ 0 := ne_of_gt (by positivity)
  have hv := ((hasDerivAt_id h).mul_const a).const_add 1
  convert! ((hasDerivAt_id h).div_const a).sub ((hv.log (by simpa only [id_eq] using hd)).div_const (a^2)) using 1
  simp only [id_eq, one_mul]
  field_simp [ha.ne', hd]
  ring

/-- The first determinant factors pay the tangent at the selected extra slope. -/
lemma first_loss_tangent {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i, (x i)^2 = 1)
    {h a ν : ℝ} (hh : 0 ≤ h) (ha : 0 < a) (hm : normalizedUpperMean x ≤ a)
    (hνa : ν*a < 1) :
    ν*h + (ν*a+Real.log (1-ν*a))/a^2 ≤ ∑ i, (h*x i-Real.log (1+h*x i)) := by
  have hm' : MonotoneOn (fun q => firstLoss x q-firstComparison a q) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro q hq
      exact (((firstLoss_hasDerivAt hx hq).sub
        (firstComparison_hasDerivAt ha hq)).continuousAt.continuousWithinAt)
    · intro q hq
      have hq0 := interior_subset hq
      exact (((firstLoss_hasDerivAt hx hq0).sub
        (firstComparison_hasDerivAt ha hq0)).hasDerivWithinAt)
    · intro q hq
      have hq0 : 0 ≤ q := interior_subset hq
      have h := mul_le_mul_of_nonneg_left (harmonic_compare hx h2 hq0 ha.le hm) hq0
      exact sub_nonneg.mpr (by simpa only [mul_one_div] using h)
  have hmain := hm' (show (0:ℝ) ∈ Ici 0 by simp) hh hh
  have hb : 0 < (1+h*a)*(1-ν*a) := mul_pos (by positivity) (sub_pos.mpr hνa)
  have htan := Real.log_le_sub_one_of_pos hb
  rw [Real.log_mul (by positivity : 1+h*a ≠ 0) (sub_pos.mpr hνa).ne'] at htan
  have hbound : ν*h + (ν*a+Real.log (1-ν*a))/a^2 ≤ firstComparison a h := by
    unfold firstComparison
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    field_simp [ha.ne']
    nlinarith only [htan]
  have hcomp : firstComparison a h ≤ firstLoss x h := by
    have hz : firstLoss x 0 - firstComparison a 0 = 0 := by simp [firstLoss, firstComparison]
    change firstLoss x 0-firstComparison a 0 ≤ firstLoss x h-firstComparison a h at hmain
    rw [hz] at hmain
    exact sub_nonneg.mp hmain
  exact hbound.trans hcomp

variable [DecidableEq ι] [Nonempty ι]

lemma sharp_first_factor {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {h a ν : ℝ} (hh : 0 ≤ h) (ha : 0 < a)
    (hm : normalizedUpperMean (upperNormalizedSpectrum R hR) ≤ a)
    (hνa : ν*a < 1) :
    (∑ i, upperFactorF 1 (h*hR.isHermitian.eigenvalues i)) ≤
      (-Real.log (1-ν*a)-ν*a)/a^2 - ν*(h*frobenius R) := by
  obtain ⟨hx, h2⟩ := upperNormalizedSpectrum_properties hR
  have hF := frobenius_pos hR
  have ht := first_loss_tangent hx h2 (mul_nonneg hh hF.le) ha hm hνa
  have he (i : ι) : (h*frobenius R)*upperNormalizedSpectrum R hR i =
      h*hR.isHermitian.eigenvalues i := by
    unfold upperNormalizedSpectrum
    field_simp [hF.ne']
  simp_rw [he] at ht
  have hneg : (∑ i, upperFactorF 1 (h*hR.isHermitian.eigenvalues i)) =
      -(∑ i, (h*hR.isHermitian.eigenvalues i-Real.log (1+h*hR.isHermitian.eigenvalues i))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [upperFactorF, sub_self, zero_mul, sub_zero, Real.log_one, one_mul]
    ring
  rw [hneg]
  refine (neg_le_neg ht).trans_eq ?_
  ring

end
end SingularValueBounds.KL.GeneralUpper
