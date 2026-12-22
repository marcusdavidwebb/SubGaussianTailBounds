import SingularValueBounds.GeneralUpper.RowHigher
import SingularValueBounds.GeneralUpper.BarrierTransfer
import SingularValueBounds.KL.Upper.MGFSeries

open MeasureTheory

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma levelCoeff_pos {m g : ℝ} (hmg : Level m g) : 0 < g := by
  rcases hmg with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num

lemma levelCoeff_nonneg {m g : ℝ} (hmg : Level m g) : 0 ≤ g :=
  (levelCoeff_pos hmg).le

/-- The normalized moments yield the unscaled MGF used by the barrier process. -/
theorem row_from_moments {X : Ω → ι → ℝ} {K : ℝ}
    (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X) (hK : 1 ≤ K)
    {R : Matrix ι ι ℝ} (hR : R.PosDef) {g b : ℝ} (hg : 0 ≤ g)
    (hcap : K^2*Matrix.trace R+g*K^2*logParameter K*frobenius R ≤ b) (hb : b < 1)
    (hMom :
      let Y := shiftVariable hR X K b
      let p := 1/K^2
      let B := slopeScale (logParameter K)
      (∫ ω, Y ω ∂μ) ≤ p ∧ (∫ ω, Y ω^2 ∂μ) ≤ p*(p+2*B) ∧
        (∀ j : ℕ, 3 ≤ j → j ≤ 15 → logParameter K ≤ 3 →
          (∫ ω, Y ω^j ∂μ) ≤ p*(j.factorial:ℝ)*B^(j-1)))
    {t : ℝ} (ht : 0 ≤ t) (hvt : rowVariance K*t < 1) :
    Integrable (fun ω => Real.exp (t*((1-b)*upperShift R hR (X ω)))) μ ∧
    (∫ ω, Real.exp (t*((1-b)*upperShift R hR (X ω))) ∂μ) ≤
      Real.exp (t/(1-rowVariance K*t)) := by
  let W := fun ω => (1-b)*upperShift R hR (X ω)
  let Y := shiftVariable hR X K b
  let p := 1/K^2
  let L := logParameter K
  let B := slopeScale L
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hK2 : 0 < K^2 := sq_pos_of_pos hK0
  have hL1 : 1 ≤ L := one_le_logParameter hK
  have hB : 0 < B := scale_pos (zero_lt_one.trans_le hL1)
  have hY : AEMeasurable Y μ := (shiftVariable_measurable hR hiso.measurable K b).aemeasurable
  have hY0 := shiftVariable_nonneg hR X (K := K) hb
  have htail (u : ℝ) (hu : 0 ≤ u) :
      μ.real {ω | u < Y ω} ≤ 5*Real.exp (-(rate*u)) :=
    shiftVariable_tail hR hK hiso.measurable hsg hg hb hcap hu
  have hYmom := shift_moments_integrable hY hY0 htail
  have hW (ω : Ω) : W ω = K^2*Y ω := by
    unfold Y shiftVariable W
    field_simp [hK2.ne']
  have hWi (j : ℕ) : Integrable (fun ω => W ω^j) μ := by
    simpa only [hW, mul_pow] using (hYmom j).const_mul ((K^2)^j)
  have hp : K^2*p = 1 := by dsimp [p]; field_simp [hK2.ne']
  have hp_exp : p = Real.exp (2-2*L) := normalizedMean_eq_exp hK0
  have hv : rowVariance K = K^2*B := by unfold rowVariance B slopeScale L; ring
  obtain ⟨hmean, hsecond, hmid⟩ := hMom
  change (∫ ω, Y ω ∂μ) ≤ p at hmean
  change (∫ ω, Y ω^2 ∂μ) ≤ p*(p+2*B) at hsecond
  have hhigher (j : ℕ) (hj : 3 ≤ j) : (∫ ω, Y ω^j ∂μ) ≤ p*(j.factorial:ℝ)*B^(j-1) := by
    rcases le_total 3 L with hlarge | hsmall
    · have hh := higher_of_large_log hY hY0 hlarge htail (by simpa only [hp_exp] using hsecond)
        (j-1) (by omega)
      simpa only [show j-1+1=j by omega, ← hp_exp] using hh
    · by_cases h : j ≤ 15
      · exact hmid j hj h hsmall
      · simpa only [← hp_exp] using high_order_of_bounded_log hY hY0 hL1 hsmall htail j (by omega)
  change Integrable (fun ω => Real.exp (t*W ω)) μ ∧
    (∫ ω, Real.exp (t*W ω) ∂μ) ≤ Real.exp (t/(1-rowVariance K*t))
  have hWae : AEMeasurable W μ := by
    rw [show W = fun ω => K^2*Y ω from funext hW]
    exact aemeasurable_const.mul hY
  have hW0 (ω : Ω) : 0 ≤ W ω := by rw [hW]; positivity [hY0 ω]
  apply mgf_of_bernstein_moments hWae hW0 (by rw [hv]; positivity) ht hvt hWi
  · simp_rw [hW]
    rw [integral_const_mul, ← hp]
    exact mul_le_mul_of_nonneg_left hmean hK2.le
  · simp_rw [hW, mul_pow]
    rw [integral_const_mul, hv]
    have h := mul_le_mul_of_nonneg_left hsecond (sq_nonneg (K^2))
    have hEq : (K^2)^2 * (p*(p+2*B)) = 1 + 2*K^2*B := by
      calc
        _ = (K^2*p)*(K^2*p+2*K^2*B) := by ring
        _ = _ := by rw [hp, one_mul]
    rw [hEq] at h
    linarith
  · intro j hj
    simp_rw [hW, mul_pow]
    have hj' : j-1+1=j := by omega
    have hjf : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [integral_const_mul, hv, mul_pow]
    apply (div_le_iff₀ hjf).mpr
    refine (mul_le_mul_of_nonneg_left (hhigher j hj) (pow_nonneg hK2.le _)).trans_eq ?_
    have he : (K^2)^j = (K^2)^(j-1)*K^2 := by simpa only [hj'] using pow_succ (K^2) (j-1)
    rw [he]
    calc
      _ = (K^2*p)*((K^2)^(j-1)*B^(j-1)*(j.factorial:ℝ)) := by ring
      _ = _ := by rw [hp, one_mul]

end
end SingularValueBounds.KL.GeneralUpper
