import MainTheoremStatement
import Mathlib

/-! # §2, converting the barrier estimates into the two inclusive tails

Fix a sign, the variance coefficient D and the dimension term d. The process
estimate is available separately for every p = K² ε. Only the chosen value
of p is used in each probability bound.
-/

open MeasureTheory Real
noncomputable section
namespace SubGaussian.Manuscript

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}
  {D d p r t : ℝ} {σ Z : Ω → ℝ}

/-- Sum of the centred one-sided increments, in terms of the sum of shifts. -/
def deviation (upper : Bool) (p : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  if upper then (1-p) * z - k else k - (1+p) * z

/-- Output of the exponential iteration and Markov's inequality. -/
def ShiftTail (μ : Measure Ω) (upper : Bool) (m : ℕ) (D p : ℝ) (Z : Ω → ℝ) : Prop :=
  ∀ x θ : ℝ, 0 < x → 0 < θ → θ ≤ 1 / D →
    μ.real {ω | x ≤ deviation upper p m (Z ω)} ≤ exp (-θ * x + m * D * θ^2)

/-- The strict terminal barrier and its probabilistic estimate, for each p. -/
def ProcessBound (μ : Measure Ω) (upper : Bool) (m : ℕ) (D d : ℝ) (σ : Ω → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ Z : Ω → ℝ,
    (∀ ω, 0 ≤ Z ω) ∧
    (∀ ω, if upper then σ ω ^ 2 < Z ω + d^2 / p else Z ω - d^2 / p < σ ω ^ 2) ∧
    ShiftTail μ upper m D p Z

/-- §2, last part of the sum-of-shifts paragraph. Above √m/2 the event is empty. -/
theorem lower_shift_tail [IsProbabilityMeasure μ] (hm : 0 < (m : ℝ)) (hD : 0 < D)
    (hp : 0 < p) (hr : 0 < r) (hz : ∀ ω, 0 ≤ Z ω) (htail : ShiftTail μ false m D p Z) :
    μ.real {ω | Z ω ≤ (m - 2 * √m * r) / (1+p)} ≤ exp (-(r^2)/D) := by
  have hs := Real.sqrt_pos.2 hm
  have hsq := Real.sq_sqrt hm.le
  have hden : 0 < 1 + p := by positivity
  by_cases h : r ≤ √m / 2
  · have ha : r / (D * √m) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD]
      nlinarith [mul_le_mul_of_nonneg_right h hD.le]
    have he : -(r / (D * √m)) * (2 * √m * r) +
        m * D * (r / (D * √m)) ^ 2 = -(r^2)/D := by
      field_simp
      nlinarith [congrArg (fun x : ℝ => r^2 * x) hsq]
    have hb := htail _ _ (show 0 < 2 * √m * r by positivity) (by positivity) ha
    rw [he] at hb
    refine le_trans (measureReal_mono ?_) hb
    intro ω hω
    simp only [Set.mem_ofPred_eq, deviation, Bool.false_eq_true, ↓reduceIte] at *
    linarith [(le_div_iff₀ hden).mp hω]
  · have hneg : (m - 2 * √m * r) / (1+p) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [mul_lt_mul_of_pos_left (lt_of_not_ge h) hs]) hden
    rw [Set.eq_empty_of_forall_notMem (s := {ω | Z ω ≤ (m - 2 * √m * r) / (1+p)})
      fun ω hω => (not_le.mpr (hneg.trans_le (hz ω))) hω, measureReal_empty]
    exact (exp_pos _).le

/-- §2, the lower choice p = d/(√m-d). Equality of the target with zero
is included in the nonnegative branch. -/
theorem lower_tail [IsProbabilityMeasure μ] (hm : 0 < (m : ℝ)) (hD : 0 < D)
    (hd : 0 < d) (hr : 0 < r) (hσ : ∀ ω, 0 ≤ σ ω)
    (hb : ProcessBound μ false m D d σ) :
    μ.real {ω | σ ω ≤ √m - d - 2 * r} ≤ exp (-(r^2)/D) := by
  by_cases h : √m - d - 2 * r < 0
  · rw [Set.eq_empty_of_forall_notMem (s := {ω | σ ω ≤ √m - d - 2 * r})
      fun ω hω => (not_le.mpr (h.trans_le (hσ ω))) hω, measureReal_empty]
    exact (exp_pos _).le
  have hdiff : 0 < √m - d := by linarith
  let p := d / (√m - d)
  have hp : 0 < p := div_pos hd hdiff
  obtain ⟨Z, hz, hs, ht⟩ := hb p hp
  have he : (m - 2 * √m * r) / (1+p) - d^2 / p = (√m - d) * (√m - d - 2*r) := by
    have hsum : 1+p = √m / (√m-d) := by unfold p; field_simp; ring
    rw [hsum]
    have hroot := Real.sqrt_pos.mpr hm
    unfold p
    field_simp
    nlinarith [Real.sq_sqrt hm.le]
  refine le_trans (measureReal_mono ?_) (lower_shift_tail hm hD hp hr hz ht)
  intro ω hω
  change σ ω ≤ √m - d - 2*r at hω
  have hbar : Z ω - d^2 / p < σ ω ^ 2 := hs ω
  have hsq := pow_le_pow_left₀ (hσ ω) hω 2
  change Z ω ≤ _
  nlinarith [mul_nonneg hr.le (le_of_not_gt h)]

/-- §2, the upper shift estimate with λ = r/(D(√m+r)), valid at every r > 0. -/
theorem upper_shift_tail [IsProbabilityMeasure μ] (hm : 0 < (m : ℝ)) (hD : 0 < D)
    (hr : 0 < r) (htail : ShiftTail μ true m D p Z) :
    μ.real {ω | (√m + r)^2 ≤ (1-p) * Z ω} ≤ exp (-(r^2)/D) := by
  let s := √m + r
  have hroot := Real.sqrt_pos.mpr hm
  have hsq := Real.sq_sqrt hm.le
  have hs : 0 < s := by unfold s; positivity
  have hx : 0 < s^2 - m := by unfold s; nlinarith
  have ha : r / (D * s) ≤ 1 / D := by
    rw [div_le_div_iff₀ (by positivity) hD]
    unfold s
    nlinarith
  have he : -(r / (D*s)) * (s^2 - m) + m * D * (r / (D*s))^2 =
      -(r^2) / D * (1 + √m * r / s^2) := by
    field_simp
    unfold s
    ring_nf
    nlinarith [congrArg (fun x : ℝ => r * x) hsq, congrArg (fun x : ℝ => √m * x) hsq]
  have hb := htail _ _ hx (by positivity) ha
  rw [he] at hb
  refine le_trans (measureReal_mono ?_) (hb.trans (exp_le_exp.mpr ?_))
  · intro ω hω
    exact sub_le_sub hω (le_refl (m : ℝ))
  · have hn : 0 ≤ r^2 / D * (√m * r / s^2) := by positivity
    rw [neg_div]
    linarith

/-- §2, the independent upper choice p = d/(√m+r+d). -/
theorem upper_tail [IsProbabilityMeasure μ] (hm : 0 < (m : ℝ)) (hD : 0 < D)
    (hd : 0 < d) (hr : 0 < r) (hb : ProcessBound μ true m D d σ) :
    μ.real {ω | √m + d + r ≤ σ ω} ≤ exp (-(r^2)/D) := by
  let s := √m + r
  have hs : 0 < s := by unfold s; positivity
  let p := d / (s + d)
  have hp : 0 < p := by unfold p; positivity
  have hden : 1-p = s / (s+d) := by unfold p; field_simp; ring
  have hp' : 0 < 1-p := by rw [hden]; positivity
  obtain ⟨Z, _, hσ, ht⟩ := hb p hp
  have he : s^2 / (1-p) + d^2 / p = (s+d)^2 := by
    rw [hden]
    unfold p
    field_simp
  refine le_trans (measureReal_mono ?_) (upper_shift_tail hm hD hr ht)
  intro ω hω
  have hω' : s + d ≤ σ ω := by
    change √m + d + r ≤ σ ω at hω
    unfold s
    linarith
  have hb' : σ ω ^ 2 < Z ω + d^2 / p := hσ ω
  change s^2 ≤ (1-p) * Z ω
  rw [mul_comm, ← div_le_iff₀ hp']
  linarith [pow_le_pow_left₀ (by positivity) hω' 2]

end SubGaussian.Manuscript
