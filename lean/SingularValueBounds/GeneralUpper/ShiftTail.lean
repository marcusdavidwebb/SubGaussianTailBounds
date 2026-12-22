import SingularValueBounds.GeneralUpper.ShiftLog
import SingularValueBounds.GeneralUpper.ShiftFirst

open MeasureTheory
open scoped BigOperators Matrix

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1500000

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def shiftRate {R : Matrix ι ι ℝ} (K b : ℝ) : ℝ := (1-b)/(K^2*frobenius R)

private def trialHeight (K b u : ℝ) : ℝ := u*K^2/(1-b)

private lemma trialHeight_pos {K b u : ℝ} (hK : 0 < K) (hb : b < 1) (hu : 0 < u) :
    0 < trialHeight K b u :=
  div_pos (mul_pos hu (sq_pos_of_pos hK)) (sub_pos.mpr hb)

private lemma normalized_tail_of_logdet {X : Ω → ι → ℝ} {K b g u v c ν : ℝ}
    (hK : 0 < K) (hX : Measurable X) (hsg : SubGaussianMGF μ X K)
    {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (hcap : K^2*Matrix.trace R+g*K^2*logParameter K*frobenius R ≤ b)
    (hb : b < 1) (hu : 0 < u) (hv : 0 < v)
    (hgap : ∀ i, 0 < 1-v*upperTailEigenvalue hR.isHermitian.eigenvalues (trialHeight K b u) i)
    (hlog : -(∑ i, Real.log (1-v*upperTailEigenvalue hR.isHermitian.eigenvalues
        (trialHeight K b u) i)) ≤ v*trialHeight K b u*Matrix.trace R +
      (2*c-v*ν*(trialHeight K b u*frobenius R))) :
    μ.real {ω | u < shiftVariable hR X K b ω} ≤
      Real.exp c * Real.exp (-((v/2)*(1+(g*logParameter K+ν)/shiftRate (R := R) K b)*u)) := by
  let h := trialHeight K b u
  let F := frobenius R
  let q := shiftRate (R := R) K b
  have hF : 0 < F := frobenius_pos hR
  have hK2 : 0 < K^2 := sq_pos_of_pos hK
  have hb0 := sub_pos.mpr hb
  have hpos : 0 < h := trialHeight_pos hK hb hu
  have he : {ω | u < shiftVariable hR X K b ω} = {ω | h < upperShift R hR (X ω)} := by
    ext ω
    change u < ((1-b)*upperShift R hR (X ω))/K^2 ↔ h < upperShift R hR (X ω)
    dsimp only [h, trialHeight]
    rw [lt_div_iff₀ hK2, div_lt_iff₀ hb0, mul_comm (upperShift R hR (X ω))]
  rw [he, ← Real.exp_add]
  have hh := upperShift_tail_of_spectral_logdet hsg hX hK hR hpos hv hgap hlog
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  have hcap' : g*K^2*logParameter K*F ≤ b-K^2*Matrix.trace R := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcap'
    (show 0 ≤ v*h/(2*K^2) by positivity [hpos])
  have hH : h*F = u/q := by
    unfold h q trialHeight shiftRate F
    field_simp [hb0.ne', hF.ne', hK.ne']
  have hnorm : (v/2)*u = (v*h/(2*K^2))*(1-b) := by
    unfold h trialHeight
    field_simp [hb0.ne', hK.ne']
  have hmargin : (v/2)*(g*logParameter K)*(h*F) ≤
      (v*h/(2*K^2))*(b-K^2*Matrix.trace R) := by
    refine le_trans ?_ hmul
    apply le_of_eq
    field_simp [hK.ne']
  have hEq : (v/2)*(1+(g*logParameter K+ν)/q)*u =
      (v/2)*u + (v/2)*(g*logParameter K)*(h*F) + (v/2)*ν*(h*F) := by
    rw [hH]
    ring
  change (2*c-v*ν*(h*F))/2-v*h*(1-K^2*Matrix.trace R)/(2*K^2) ≤ _
  rw [hEq, hnorm]
  have hsum : v*h*(1-K^2*Matrix.trace R)/(2*K^2) =
      v*h/(2*K^2)*(1-b) + v*h/(2*K^2)*(b-K^2*Matrix.trace R) := by ring
  linarith only [hmargin,hsum]

/-- Refined exponential tail retaining both the fourth spectral moment and the cap margin. -/
theorem normalized_shift_tail {X : Ω → ι → ℝ} {K b g : ℝ}
    (hK : 0 < K) (hX : Measurable X) (hsg : SubGaussianMGF μ X K)
    {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (hcap : K^2*Matrix.trace R+g*K^2*logParameter K*frobenius R ≤ b) (hb : b < 1)
    {z η t u : ℝ} (hz : 0 < z) (hxz : ∀ i, (upperNormalizedSpectrum R hR i)^2 ≤ z)
    (hη : (∑ i, (upperNormalizedSpectrum R hR i)^4) ≤ η)
    (ht : 0 < t) (ht1 : t ≤ 1/2) (htz : 2*t*z < 1) (hu : 0 ≤ u) :
    μ.real {ω | u < shiftVariable hR X K b ω} ≤
      Real.exp (t+η*(-Real.log (1-2*t*z)-2*t*z)/(2*z^2)) *
        Real.exp (-(t*(1+g*logParameter K/shiftRate (R := R) K b)*u)) := by
  let c := t+η*(-Real.log (1-2*t*z)-2*t*z)/(2*z^2)
  have hη0 : 0 ≤ η := (Finset.sum_nonneg fun i _ => by positivity).trans hη
  rcases hu.eq_or_lt with rfl | hu
  · have hc : 0 ≤ c := by
      dsimp [c]
      positivity [logRemainder_nonneg htz]
    simpa [c] using (measureReal_le_one (μ := μ)).trans (Real.one_le_exp_iff.mpr hc)
  let h := trialHeight K b u
  have hpos : 0 < h := trialHeight_pos hK hb hu
  obtain ⟨hgap, hlog⟩ := shift_logdet hR hpos.le (v := 2*t) (by positivity)
    (by linarith) hz hxz hη htz (shift_first_factor_nonpos hR hpos.le (by positivity) (by linarith))
  have hlog' : -(∑ i, Real.log (1-(2*t)*upperTailEigenvalue hR.isHermitian.eigenvalues h i)) ≤
      (2*t)*h*Matrix.trace R+(2*c-(2*t)*0*(h*frobenius R)) := by
    exact hlog.trans_eq (by dsimp [c]; ring)
  have he := normalized_tail_of_logdet hK hX hsg hR hcap hb hu
    (v := 2*t) (by positivity) hgap hlog'
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), add_zero, c] using he

/-- The sharper tail at t=1/2 pays an additional slope using the first determinant factors. -/
theorem normalized_shift_tail_sharp {X : Ω → ι → ℝ} {K b g : ℝ}
    (hK : 0 < K) (hX : Measurable X) (hsg : SubGaussianMGF μ X K)
    {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (hcap : K^2*Matrix.trace R+g*K^2*logParameter K*frobenius R ≤ b) (hb : b < 1)
    {z η a ν u : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (hxz : ∀ i, (upperNormalizedSpectrum R hR i)^2 ≤ z)
    (hη : (∑ i, (upperNormalizedSpectrum R hR i)^4) ≤ η)
    (ha : 0 < a) (hm : normalizedUpperMean (upperNormalizedSpectrum R hR) ≤ a)
    (hνa : ν*a < 1) (hu : 0 ≤ u) :
    μ.real {ω | u < shiftVariable hR X K b ω} ≤
      Real.exp (1/2+η*(-Real.log (1-z)-z)/(2*z^2)+(-Real.log (1-ν*a)-ν*a)/(2*a^2)) *
        Real.exp (-((1/2)*(1+(g*logParameter K+ν)/shiftRate (R := R) K b)*u)) := by
  let c := 1/2+η*(-Real.log (1-z)-z)/(2*z^2)+(-Real.log (1-ν*a)-ν*a)/(2*a^2)
  have hη0 : 0 ≤ η := (Finset.sum_nonneg fun i _ => by positivity).trans hη
  rcases hu.eq_or_lt with rfl | hu
  · have hc : 0 ≤ c := by
      dsimp [c]
      positivity [logRemainder_nonneg hz1, logRemainder_nonneg hνa]
    simpa [c] using (measureReal_le_one (μ := μ)).trans (Real.one_le_exp_iff.mpr hc)
  let h := trialHeight K b u
  have hpos : 0 < h := trialHeight_pos hK hb hu
  obtain ⟨hgap, hlog⟩ := shift_logdet hR hpos.le (v := 1) (by norm_num)
    le_rfl hz hxz hη (by simpa only [one_mul] using hz1)
    (sharp_first_factor hR hpos.le ha hm hνa)
  have hlog' : -(∑ i, Real.log (1-1*upperTailEigenvalue hR.isHermitian.eigenvalues h i)) ≤
      1*h*Matrix.trace R+(2*c-1*ν*(h*frobenius R)) := by
    exact hlog.trans_eq (by dsimp [c]; ring)
  exact normalized_tail_of_logdet hK hX hsg hR hcap hb hu
    (v := 1) (by norm_num) hgap hlog'

end
end SingularValueBounds.KL.GeneralUpper
