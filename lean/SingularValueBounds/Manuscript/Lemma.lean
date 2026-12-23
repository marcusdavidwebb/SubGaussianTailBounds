import SingularValueBounds.Manuscript.Comparison
import SingularValueBounds.Manuscript.Process
import SingularValueBounds.Manuscript.Reduced
import SingularValueBounds.Manuscript.Weights

/-! # Lemma 2.1, proved in §3

The thresholds of §§3.1 and 3.3 are fixed using the common scale 96 K².
Their maximum works simultaneously for all parameters and row laws.
-/

open MeasureTheory Real
noncomputable section
namespace SubGaussian.Manuscript
universe u

/-- §3 opening, exponential scale for the normalised quadratic form. -/
theorem projection_scale {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {R : SqMat n} {a : Ω → Fin n → ℝ}
    {K : ℝ} (hR : R.PosDef) (hk : 0 < K) (hi : NLAlib.IsIsotropic a μ)
    (ha : NLAlib.IsSubgaussianVector a ⟨K^2, sq_nonneg K⟩ μ) :
    PsiScale μ (fun ω => U R (a ω)) (4 * K^2) := by
  obtain ⟨hint, hb⟩ := U_scale hR hk ha
  refine ⟨by positivity, (U_mean hR hi).1.aemeasurable, ?_, ?_⟩
  · simpa only [abs_of_nonneg (U_nonneg hR _)] using hint
  · simpa only [abs_of_nonneg (U_nonneg hR _)] using hb

/-- Both signs, including p ≥ 1 and θ = 0, with coefficient one on the trace. -/
theorem shift_mgf {C : ℝ} (hC : scalarThreshold ≤ C) : ShiftBound.{u} C := by
  intro Ω _ μ _ n _ a R K L ε θ hK hL hi ha hR _ hpot ht ht' upper
  have hk : 0 < K := by linarith
  have hc : 3 ≤ C * L := by
    nlinarith [scalar_log_ge_one hK hL, scalarThreshold_ge.trans hC]
  have hp : C * K^2 * L * fro R ≤ K^2 * ε := by
    unfold potential at hpot
    have hf : C * L * fro R ≤ ε := by linarith [hR.trace_pos]
    linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg K)]
  have h := shiftMGF_of_scalar (V := fun s ω => V R s (a ω))
    (dm := fun ω => deltaMinus R (a ω)) (dp := fun ω => deltaPlus R (a ω))
    hK hL hC (fro_pos hR) hp (projection_scale hR hk hi ha)
    (U_mean hR hi).2 (fun ω => U_nonneg hR (a ω))
    ((continuous_deltaMinus hR).measurable.comp_aemeasurable ha.aemeasurable)
    ((continuous_deltaPlus hR).measurable.comp_aemeasurable ha.aemeasurable)
    (fun ω => (deltaMinus_spec hR (a ω)).1) (fun ω => (deltaPlus_spec hR (a ω)).1)
    (fun ω => shift_comparison_minus hR (a ω))
    (fun ω _ hs hd => shift_comparison_plus hR (a ω) hs hd)
    (fun _ hs => V_mgf hR hk ha hc hpot hs) ht ht'
  cases upper
  · simpa only [deviation, shift, Bool.false_eq_true, ↓reduceIte, Nat.cast_one] using h.1
  · simpa only [deviation, shift, ↓reduceIte, Nat.cast_one] using h.2

/-- Lemma 2.1. The choice of C precedes the sample space and the law. -/
theorem shift_lemma : ∃ C : ℝ, 0 < C ∧ ShiftBound.{u} C :=
  ⟨scalarThreshold, lt_of_lt_of_le (by norm_num) scalarThreshold_ge, shift_mgf le_rfl⟩

end SubGaussian.Manuscript
