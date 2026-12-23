import SingularValueBounds.GeneralUpper.ShiftData
import SingularValueBounds.KL.Upper.JointTail

open Set
open scoped Matrix BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1200000

private lemma logRemainder_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => x^(n+2)/(n+2 : ℝ)) (-Real.log (1-x)-x) := by
  have h := (hasSum_nat_add_iff' 1).2 (Real.hasSum_pow_div_log_of_abs_lt_one hx)
  norm_num [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, Nat.add_assoc, add_assoc] at h
  exact h

lemma logRemainder_nonneg {x : ℝ} (hx : x < 1) :
    0 ≤ -Real.log (1-x)-x := by linarith only [Real.log_le_sub_one_of_pos (sub_pos.mpr hx)]

lemma logRemainder_quadratic {v w z : ℝ} (hv : 0 ≤ v) (hz : 0 < z)
    (hw : 0 ≤ w) (hwz : w ≤ z) (hvz : v*z < 1) :
    -Real.log (1-v*w)-v*w ≤ (w^2/z^2)*(-Real.log (1-v*z)-v*z) := by
  have hvw := (mul_le_mul_of_nonneg_left hwz hv).trans_lt hvz
  have ha := logRemainder_hasSum (x := v*w) (by rwa [abs_of_nonneg (mul_nonneg hv hw)])
  have hb := (logRemainder_hasSum (x := v*z)
    (by rwa [abs_of_nonneg (mul_nonneg hv hz.le)])).mul_left (w^2/z^2)
  apply hasSum_le _ ha hb
  intro n
  have h := pow_le_pow_left₀ (mul_nonneg hv hw) (mul_le_mul_of_nonneg_left hwz hv) n
  rw [pow_add, pow_add]
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (v*w))
  have hn : 0 < (n:ℝ)+2 := by positivity
  apply le_trans (div_le_div_of_nonneg_right hh hn.le)
  apply le_of_eq
  field_simp [hz.ne', hn.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The weight determinant bound from a uniform cap and a fourth spectral moment. -/
lemma shift_logdet {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {h v z η C : ℝ} (hh : 0 ≤ h) (hv : 0 < v) (hv1 : v ≤ 1) (hz : 0 < z)
    (hxz : ∀ i, (upperNormalizedSpectrum R hR i)^2 ≤ z)
    (hη : (∑ i, (upperNormalizedSpectrum R hR i)^4) ≤ η)
    (hvz : v*z < 1)
    (hfirst : (∑ i, upperFactorF v (h*hR.isHermitian.eigenvalues i)) ≤ C) :
    (∀ i, 0 < 1-v*upperTailEigenvalue hR.isHermitian.eigenvalues h i) ∧
      -(∑ i, Real.log (1-v*upperTailEigenvalue hR.isHermitian.eigenvalues h i)) ≤
        v*h*Matrix.trace R+C+(v+η/z^2*(-Real.log (1-v*z)-v*z)) := by
  let x := upperNormalizedSpectrum R hR
  let F := frobenius R
  let r := hR.isHermitian.eigenvalues
  let w := upperTailWeight r h
  let κ := Real.sqrt z
  obtain ⟨hx, hx2⟩ := upperNormalizedSpectrum_properties hR
  have hF := frobenius_pos hR
  have hκ2 : κ^2 = z := Real.sq_sqrt hz.le
  have hxκ (i : ι) : x i ≤ κ := by
    apply (sq_le_sq₀ (hx i) (Real.sqrt_nonneg _)).mp
    rw [hκ2]
    exact hxz i
  have hen (i : ι) : w i = normalizedShiftWeight x (h*F) i :=
    upperTailWeight_normalize hR.eigenvalues_pos hh hF i
  obtain ⟨hw, hwsum, _⟩ := upperTailWeight_properties hR.eigenvalues_pos hh
  have hwz (i : ι) : w i ≤ z := by
    rw [hen, ← hκ2]
    exact normalizedShiftWeight_le_shape hx hx2 (mul_nonneg hh hF.le) (Real.sqrt_nonneg _) hxκ i
  have hw2 : (∑ i, (w i)^2) ≤ η := by
    simp_rw [hen]
    have hm := normalizedShiftWeight_power_sum hx hx2 (mul_nonneg hh hF.le)
      (Real.sqrt_nonneg _) hxκ 2
    exact hm.trans hη
  have hden (i : ι) : 0 < 1-(v-1)*h*r i := by
    have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv1)
      (mul_nonneg hh (hR.eigenvalues_pos i).le)
    nlinarith
  have harg (i : ι) : upperTailSecondArgument r h v i ≤ v*w i := by
    unfold upperTailSecondArgument
    apply mul_le_mul_of_nonneg_right _ (hw i).le
    apply (div_le_iff₀ (hden i)).mpr
    have ha : 0 ≤ (1-v)*h*r i :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hv1) hh) (hR.eigenvalues_pos i).le
    have hb := mul_nonneg hv.le ha
    nlinarith
  have hsecond (i : ι) : 0 < 1-upperTailSecondArgument r h v i := by
    have hh := (harg i).trans_lt ((mul_le_mul_of_nonneg_left (hwz i) hv.le).trans_lt hvz)
    linarith
  have hlog_monotone :
      -(∑ i, Real.log (1-upperTailSecondArgument r h v i)) ≤
        -(∑ i, Real.log (1-v*w i)) := by
    apply neg_le_neg
    apply Finset.sum_le_sum
    intro i _
    have h := (mul_le_mul_of_nonneg_left (hwz i) hv.le).trans_lt hvz
    exact Real.log_le_log (sub_pos.mpr (h.trans_le (by linarith)))
      (sub_le_sub_left (harg i) 1)
  have hsum : (∑ i, (-Real.log (1-v*w i)-v*w i)) ≤
      ∑ i, ((w i)^2/z^2*(-Real.log (1-v*z)-v*z)) :=
    Finset.sum_le_sum (fun i _ => logRemainder_quadratic hv.le hz (hw i).le (hwz i) hvz)
  have he (i : ι) : (w i)^2/z^2*(-Real.log (1-v*z)-v*z) =
      ((-Real.log (1-v*z)-v*z)/z^2)*(w i)^2 := by ring
  simp_rw [he] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hwsum, mul_one] at hsum
  have hc := mul_le_mul_of_nonneg_left hw2
    (show 0 ≤ (-Real.log (1-v*z)-v*z)/z^2 by
      exact div_nonneg (logRemainder_nonneg hvz) (sq_nonneg _))
  have hsecondcost : -(∑ i, Real.log (1-v*w i)) ≤ v+η/z^2*(-Real.log (1-v*z)-v*z) := by
    linarith only [hsum, hc,
      show (-Real.log (1-v*z)-v*z)/z^2*η=η/z^2*(-Real.log (1-v*z)-v*z) by ring]
  have h := upper_tail_logdet_of_costs hR.eigenvalues_pos hh hden hsecond hfirst
    (hlog_monotone.trans hsecondcost)
  simpa only [← real_spectral_trace hR.isHermitian] using h

omit [Nonempty ι] in
lemma shift_first_factor_nonpos {R : Matrix ι ι ℝ} (hR : R.PosDef) {h v : ℝ}
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    (∑ i, upperFactorF v (h*hR.isHermitian.eigenvalues i)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  let r := hR.isHermitian.eigenvalues i
  have hr : 0 < r := hR.eigenvalues_pos i
  have h0 : 0 ≤ h*r := mul_nonneg hh hr.le
  have hlog := Real.log_le_log (Real.exp_pos _) (upper_first_factor_exp_rate hr hh hv hv1)
  have hd : 0 < 1+(1-v)*h*r := by positivity [sub_nonneg.mpr hv1]
  have hh' : 0 < 1+h*r := by positivity
  rw [Real.log_exp, Real.log_div hd.ne' hh'.ne'] at hlog
  unfold upperFactorF
  have he : 1-(v-1)*(h*r)=1+(1-v)*h*r := by ring
  change Real.log (1+h*r)-Real.log (1-(v-1)*(h*r))-v*(h*r) ≤ 0
  rw [he]
  linarith

end
end SingularValueBounds.KL.GeneralUpper
