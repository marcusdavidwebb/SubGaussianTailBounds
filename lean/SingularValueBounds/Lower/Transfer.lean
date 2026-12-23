import SingularValueBounds.Lower.Ratio
import SingularValueBounds.Lower.Gap

/-! # Lower tail from an integrated mixed moment
The strict rounding margin in the slope leaves room both for smoothing
the profile and for a strict spectral gap at every positive displacement.
-/
open MeasureTheory ProbabilityTheory
namespace SingularValueBounds.KL
noncomputable section
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n] {K : ℝ}

def LowerProfile.controls (k : LowerProfile (Real.sqrt (Fintype.card (Fin n))))
    (μ : Measure Ω) (X : Ω → Fin n → ℝ) (K : ℝ) : Prop :=
  ∀ R : PositiveResolvent (Fin n),
    (∫ ω, quadraticForm (lowerWeight R.val) X ω * shiftExcess R.2 X ω ∂μ) ≤ k.cost (K^2) R

def LowerProfile.transfer (k : LowerProfile (Real.sqrt (Fintype.card (Fin n))))
    (X : Fin m → Ω → Fin n → ℝ) (hK : 1 ≤ K)
    (hi : iIndepFun X μ) (hiso : ∀ i, CentredIsotropic μ (X i))
    (hsg : ∀ i, SubGaussianMGF μ (X i) K) (hc : ∀ i, k.controls μ (X i) K)
    {N b : ℝ} (hN : k.budget (K^2) n < N) (hb : 0 < b) :
    LowerTransferInput μ X N (499/100 * K^2 * logParameter K) b := by
  have ha := sq_pos_of_pos (zero_lt_one.trans_le hK)
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let u := K^2 * n / b
  have hu : 0 < u := by unfold u; positivity
  let C := k.barrier ha.le hb
  let R₀ := scalarResolvent (ι := Fin n) u hu
  let S := fun ω => (rowProcess C.rule false R₀ X m ω).shifts
  have hprocess (θ : ℝ) (hθ : θ < 0) :
      Integrable (fun ω => Real.exp (θ*(1+b)*S ω)) μ ∧
      (∫ ω, Real.exp (θ*(1+b)*S ω) ∂μ) ≤
        Real.exp ((m:ℝ)*θ/(1-499/100*K^2*logParameter K*θ)) := by
    apply rowProcess_mgf C.rule false R₀ X (fun i => (hiso i).measurable) hi
      (1+b) θ (499/100*K^2*logParameter K)
    intro i R
    have h := shiftExcess_laplace (C.rule.prepared R).2 (hsg i) (hiso i) hK
      ((hc i _).trans (C.cap R)) (neg_nonneg.mpr hθ.le)
    simpa only [exactShift, Bool.false_eq_true, if_false, neg_neg, mul_neg,
      sub_eq_add_neg, neg_div, neg_mul] using h
  refine ⟨S, ?_, ?_, ?_⟩
  · intro θ hθ
    simpa only [mul_assoc] using (hprocess θ hθ).1
  · intro θ hθ
    simpa only [mul_assoc] using (hprocess θ hθ).2
  · intro ω
    exact (sub_lt_sub_left (div_lt_div_of_pos_right hN hb) _).trans_le
      (k.lower_gap ha hb hu rfl X ω)

/-- Suffices to approximate the dimension cost from above. No continuity
of the distribution is used, even at the zero threshold. -/
theorem lower_tail_of_profiles (hnm : n ≤ m) (X : Fin m → Ω → Fin n → ℝ) (hK : 1 ≤ K)
    (hi : iIndepFun X μ) (hiso : ∀ i, CentredIsotropic μ (X i))
    (hsg : ∀ i, SubGaussianMGF μ (X i) K)
    (hp : ∀ d : ℝ, K * Real.sqrt n + 2.45 * K * logParameter K < d →
      ∃ k : LowerProfile (Real.sqrt (Fintype.card (Fin n))),
        k.budget (K^2) n < d^2 ∧ ∀ i, k.controls μ (X i) K)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤
      Real.sqrt m - K*Real.sqrt n - 2.45*K*logParameter K - 1.58*K*Real.sqrt (logParameter K)*t} ≤
      Real.exp (-t^2/2) := by
  rcases ht.eq_or_lt with hzero | ht'
  · subst t
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, Real.exp_zero]
    exact measureReal_le_one
  have hK0 := zero_lt_one.trans_le hK
  have hL := zero_lt_one.trans_le (one_le_logParameter hK)
  let q := Real.sqrt (499/200:ℝ)*K*Real.sqrt (logParameter K)
  have hq : 0 < q := by unfold q; positivity
  have hν : 2*q^2 = (499/100:ℝ)*K^2*logParameter K := by
    dsimp [q]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 499/200), Real.sq_sqrt hL.le]
    ring
  have hh : q < 1.58*K*Real.sqrt (logParameter K) := by
    have he : Real.sqrt (499/200:ℝ) < 1.58 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he hK0) (Real.sqrt_pos.mpr hL)
  let d₀ := K * Real.sqrt n + 2.45 * K * logParameter K
  let D := d₀ + (1.58*K*Real.sqrt (logParameter K) - q) * t
  have hD : d₀ < D := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hh) ht')
  obtain ⟨d, hd, hd'⟩ := exists_between hD
  obtain ⟨k, hcost, hrow⟩ := hp d hd
  have hd0 : 0 < d := lt_trans (by unfold d₀; positivity) hd
  have hevent := lower_transfer X ((NeZero.pos n).trans_le hnm) hd0 rfl hd' hq
    (fun b hb => by rw [hν]; exact ⟨k.transfer X hK hi hiso hsg hrow hcost hb⟩) ht
  have harg : Real.sqrt m - D - q*t =
      Real.sqrt m - K*Real.sqrt n - 2.45*K*logParameter K - 1.58*K*Real.sqrt (logParameter K)*t := by
    dsimp only [D, d₀]
    ring
  simpa only [harg] using hevent

end
end SingularValueBounds.KL
