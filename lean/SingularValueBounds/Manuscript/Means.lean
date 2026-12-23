import SingularValueBounds.Manuscript.ScalarShifts
import SingularValueBounds.Manuscript.ScalarWeight

/-!
# §§3.4–3.5. The cap and floor comparisons and the two mean bounds
-/

open MeasureTheory Real

noncomputable section
namespace SubGaussian.Manuscript

variable {Ω : Type*} {U dm dp V : Ω → ℝ} {η p : ℝ}

private theorem shift_exp_linear {x y z : ℝ} (hx : 0 ≤ x) (hy : y ≤ z * x) :
    y ≤ x * exp z - x := by
  linarith only [hy, mul_le_mul_of_nonneg_left (add_one_le_exp z) hx]

private theorem shift_exp_cap_floor {x y z : ℝ} (hx : 0 ≤ x) (hy : y = -(η * p / 2) * x)
    (hp : 1 ≤ η * p / 2) : y ≤ x * exp z - x := by
  linarith only [hy, mul_le_mul_of_nonneg_right hp hx, mul_nonneg hx (exp_pos z).le]

/-- §3.4. On the shift branch use the lower resolvent comparison.
On the cap branch use only the size of ηp. -/
theorem Xminus_pointwise (hp : 0 ≤ p) (he : 0 < η) (hep : 1 ≤ η * p / 2)
    (hu : ∀ ω, 0 ≤ U ω) (hd : ∀ ω, 0 ≤ dm ω)
    (hc : ∀ ω, U ω ≤ (1 + V ω) * dm ω) (ω : Ω) :
    η * (1 + p) * (U ω - Xminus p U dm ω) ≤
      Xminus p U dm ω * exp (η * (V ω - p)) - Xminus p U dm ω := by
  have hn := Xminus_nonneg hp hu hd ω
  rcases le_total (dm ω) (U ω / (1 + p / 2)) with h | h
  · apply shift_exp_linear hn
    rw [Xminus, min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left (hc ω) (show 0 ≤ η * (1 + p) by positivity)]
  · refine shift_exp_cap_floor hn ?_ hep
    rw [Xminus, min_eq_right h]
    field_simp
    ring

/-- §3.5. Only the zero-parameter upper resolvent comparison enters the mean. -/
theorem Xplus_pointwise (hp : p < 1) (he : 0 < η) (hep : 1 ≤ η * p / 2)
    (hd : ∀ ω, 0 ≤ dp ω) (hc : ∀ ω, (1 - V ω) * dp ω ≤ U ω) (ω : Ω) :
    η * (1 - p) * (Xplus p U dp ω - U ω) ≤
      Xplus p U dp ω * exp (η * (V ω - p)) - Xplus p U dp ω := by
  have hn := Xplus_nonneg p U hd ω
  rcases le_total (U ω / (1 - p / 2)) (dp ω) with h | h
  · apply shift_exp_linear hn
    rw [Xplus, if_pos hp, max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left (hc ω) (mul_nonneg he.le (sub_nonneg.mpr hp.le))]
  · refine shift_exp_cap_floor hn ?_ hep
    rw [Xplus, if_pos hp, max_eq_right h]
    have hden : 0 < 2 - p := by linarith
    field_simp [hden.ne']
    ring

variable [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- Both mean estimates follow from this integration step, with opposite
signs of the multiplier. -/
private theorem scalar_mean {a : ℝ} {Y : Ω → ℝ}
    (hi : Integrable X μ) (hu : Integrable U μ) (hm : (∫ ω, U ω ∂μ) = 1)
    (hj : Integrable Y μ) (hy : (∫ ω, Y ω ∂μ) ≤ 1)
    (hc : ∀ ω, a * (X ω - U ω) ≤ Y ω - X ω) :
    (a + 1) * ((∫ ω, X ω ∂μ) - 1) ≤ 0 := by
  have h := integral_mono ((hi.sub hu).const_mul a) (hj.sub hi) hc
  simp only [Pi.sub_apply, integral_const_mul, integral_sub hi hu, integral_sub hj hi, hm] at h
  linarith

/-- §3.4. The coefficient of the mean difference is strictly negative. -/
theorem Xminus_mean (hp : 0 ≤ p) (he : 0 < η) (hep : 1 ≤ η * p / 2)
    (hu : ∀ ω, 0 ≤ U ω) (hd : ∀ ω, 0 ≤ dm ω)
    (hc : ∀ ω, U ω ≤ (1 + V ω) * dm ω)
    (hi : Integrable (Xminus p U dm) μ) (hj : Integrable U μ) (hm : (∫ ω, U ω ∂μ) = 1)
    (hw : Integrable (fun ω => Xminus p U dm ω * exp (η * (V ω - p))) μ)
    (hb : (∫ ω, Xminus p U dm ω * exp (η * (V ω - p)) ∂μ) ≤ 1) :
    1 ≤ (∫ ω, Xminus p U dm ω ∂μ) ∧ (∫ ω, Xminus p U dm ω ∂μ) ≤ 2 := by
  constructor
  · have h := scalar_mean (a := -(η * (1 + p))) hi hj hm hw hb fun ω => by
      linarith only [Xminus_pointwise hp he hep hu hd hc ω]
    by_contra! hn
    exact h.not_gt (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  · refine (integral_mono hi (hj.const_mul 2) (Xminus_le_twice hp hu dm)).trans ?_
    rw [integral_const_mul, hm, mul_one]

/-- §3.5. For p ≥ 1 the upper reduced variable vanishes identically. -/
theorem Xplus_mean (he : 0 < η) (hep : 1 ≤ η * p / 2)
    (hd : ∀ ω, 0 ≤ dp ω) (hc : ∀ ω, (1 - V ω) * dp ω ≤ U ω)
    (hi : Integrable (Xplus p U dp) μ) (hj : Integrable U μ) (hm : (∫ ω, U ω ∂μ) = 1)
    (hw : Integrable (fun ω => Xplus p U dp ω * exp (η * (V ω - p))) μ)
    (hb : (∫ ω, Xplus p U dp ω * exp (η * (V ω - p)) ∂μ) ≤ 1) :
    (∫ ω, Xplus p U dp ω ∂μ) ≤ 1 := by
  by_cases hp : p < 1
  · have h := scalar_mean hi hj hm hw hb (Xplus_pointwise hp he hep hd hc)
    by_contra! hn
    exact h.not_gt (mul_pos (by nlinarith) (by linarith))
  · simp [Xplus, hp]

end SubGaussian.Manuscript
