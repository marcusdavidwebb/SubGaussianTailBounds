import SingularValueBounds.Manuscript.ScalarTail

/-!
# Opening of §3 and the scale bounds in §§3.4–3.5
-/

open MeasureTheory Real

noncomputable section
namespace SubGaussian.Manuscript

variable {Ω : Type*}

variable {K F p : ℝ} {U dm dp : Ω → ℝ} {V : ℝ → Ω → ℝ}

/-- The cap is essential when p is large. -/
def Xminus (p : ℝ) (U dm : Ω → ℝ) (ω : Ω) :=
  (1 + p) * min (dm ω) (U ω / (1 + p / 2))

/-- The floor is used only when the multiplier is strictly positive. -/
def Xplus (p : ℝ) (U dp : Ω → ℝ) (ω : Ω) :=
  if p < 1 then (1 - p) * max (dp ω) (U ω / (1 - p / 2)) else 0

theorem Xminus_nonneg (hp : 0 ≤ p) (hu : ∀ ω, 0 ≤ U ω) (hd : ∀ ω, 0 ≤ dm ω) (ω : Ω) :
    0 ≤ Xminus p U dm ω :=
  mul_nonneg (by positivity) (le_min (hd ω) (div_nonneg (hu ω) (by positivity)))

theorem Xplus_nonneg (p : ℝ) (U : Ω → ℝ) (hd : ∀ ω, 0 ≤ dp ω) (ω : Ω) :
    0 ≤ Xplus p U dp ω := by
  unfold Xplus
  split
  · exact mul_nonneg (by linarith) ((hd ω).trans (le_max_left _ _))
  · exact le_rfl

theorem Xminus_le_shift (hp : 0 ≤ p) (U dm : Ω → ℝ) (ω : Ω) :
    Xminus p U dm ω ≤ (1 + p) * dm ω :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

theorem shift_le_Xplus (p : ℝ) (U : Ω → ℝ) (hd : ∀ ω, 0 ≤ dp ω) (ω : Ω) :
    (1 - p) * dp ω ≤ Xplus p U dp ω := by
  unfold Xplus
  split
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hd ω)

theorem Xminus_le_twice (hp : 0 ≤ p) (hu : ∀ ω, 0 ≤ U ω) (dm : Ω → ℝ) (ω : Ω) :
    Xminus p U dm ω ≤ 2 * U ω := by
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ 1 + p)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [hu ω]

section
variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- §3.4. The cap gives scale 8K² as well as the upper mean bound. -/
theorem Xminus_scale (hp : 0 ≤ p) (hU : PsiScale μ U (4 * K ^ 2))
    (hu : ∀ ω, 0 ≤ U ω) (hdm : AEMeasurable dm μ) (hnm : ∀ ω, 0 ≤ dm ω) :
    PsiScale μ (Xminus p U dm) (8 * K ^ 2) := by
  have hk := hU.pos
  have hb : 0 < 8 * K ^ 2 := by linarith
  refine hU.of_le hb ((hdm.min (hU.meas.div_const _)).const_mul _) (fun ω => ?_)
  rw [abs_of_nonneg (Xminus_nonneg hp hu hnm _), abs_of_nonneg (hu _), div_le_div_iff₀ hb hk]
  linarith only [mul_le_mul_of_nonneg_right (Xminus_le_twice hp hu dm ω) (sq_nonneg K)]

end

/-- §3.5. The comparison must be available at a deterministic s. -/
theorem Xplus_large {t : ℝ} (hp' : p < 1) (hF : 0 < F)
    (hplus : ∀ ω s, 0 ≤ s → s ≤ dp ω → (1 - V s ω) * dp ω ≤ U ω)
    (ht : 0 < t) (ω : Ω) (hx : t < Xplus p U dp ω) (hu : U ω ≤ t / 2) :
    let s := t / (1 - p)
    s < dp ω ∧ t / 4 ≤ (1 / F + s / 2) * (V s ω - p) := by
  intro s
  have ha : 0 < 1 - p := by linarith
  have hs : 0 < s := div_pos ht ha
  have he : s * (1 - p) = t := div_mul_cancel₀ _ ha.ne'
  have hd : s < dp ω := by
    rw [Xplus, if_pos hp', mul_max_of_nonneg _ _ ha.le, lt_max_iff] at hx
    rcases hx with h | h
    · exact (div_lt_iff₀ ha).mpr (by linarith)
    · rw [← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < 1 - p / 2)] at h
      nlinarith [mul_le_mul_of_nonneg_left hu ha.le]
  have hl : s * (1 - V s ω) ≤ t / 2 := by
    rcases le_total (1 - V s ω) 0 with hv | hv
    · exact (mul_nonpos_of_nonneg_of_nonpos hs.le hv).trans (by positivity)
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hd.le hv).trans ((hplus ω s hs.le hd.le).trans hu)
  have hb : 0 ≤ V s ω - p := by
    by_contra! hn
    linarith [mul_neg_of_pos_of_neg hs hn]
  exact ⟨hd, by linarith [mul_nonneg (by positivity : 0 ≤ 1 / F) hb]⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- §3.5. Strict upper tail, without any independence assumption. -/
theorem Xplus_tail (hK : 1 ≤ K) (hp' : p < 1) (hF : 0 < F)
    (hplus : ∀ ω s, 0 ≤ s → s ≤ dp ω → (1 - V s ω) * dp ω ≤ U ω)
    (hv : ∀ s : ℝ, 0 ≤ s →
      Integrable (fun ω => exp ((1 / F + s / 2) * (V s ω - p) / (6 * K ^ 2))) μ ∧
      (∫ ω, exp ((1 / F + s / 2) * (V s ω - p) / (6 * K ^ 2)) ∂μ) ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    μ.real {ω | t < Xplus p U dp ω} ≤ μ.real {ω | t / 2 < U ω} + exp (-(t / (24 * K ^ 2))) := by
  let s := t / (1 - p)
  let A := {ω | t < Xplus p U dp ω ∧ U ω ≤ t / 2}
  have hs : 0 < s := div_pos ht (by linarith)
  have ha : μ.real A ≤ exp (-(t / (24 * K ^ 2))) := by
    rw [← one_mul (exp _)]
    apply scalar_markov (hv s hs.le).1 (hv s hs.le).2
    intro ω hω
    rw [show t / (24 * K ^ 2) = t / 4 / (6 * K ^ 2) by ring]
    exact div_le_div_of_nonneg_right (Xplus_large hp' hF hplus ht ω hω.1 hω.2).2 (by positivity)
  have hsub : {ω | t < Xplus p U dp ω} ⊆ {ω | t / 2 < U ω} ∪ A := by
    intro ω hω
    exact or_iff_not_imp_left.mpr fun hn => ⟨hω, le_of_not_gt hn⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by gcongr))

/-- §3.5. Scale 96K² by layer cake. The large-p branch is identically zero. -/
theorem Xplus_scale (hK : 1 ≤ K) (hF : 0 < F)
    (hU : PsiScale μ U (4 * K ^ 2)) (hdp : AEMeasurable dp μ) (hnp : ∀ ω, 0 ≤ dp ω)
    (hplus : ∀ ω s, 0 ≤ s → s ≤ dp ω → (1 - V s ω) * dp ω ≤ U ω)
    (hv : ∀ s : ℝ, 0 ≤ s →
      Integrable (fun ω => exp ((1 / F + s / 2) * (V s ω - p) / (6 * K ^ 2))) μ ∧
      (∫ ω, exp ((1 / F + s / 2) * (V s ω - p) / (6 * K ^ 2)) ∂μ) ≤ 1) :
    PsiScale μ (Xplus p U dp) (96 * K ^ 2) := by
  have hm : AEMeasurable (Xplus p U dp) μ := by
    unfold Xplus
    by_cases h : p < 1
    · simp only [if_pos h]
      exact (hdp.max (hU.meas.div_const _)).const_mul _
    · simp only [if_neg h]
      exact aemeasurable_const
  rw [show 96 * K ^ 2 = 4 * (24 * K ^ 2) by ring]
  apply PsiScale.of_tail hm (Xplus_nonneg p U hnp) (by positivity)
  intro t ht
  by_cases h : p < 1
  · have hu : μ.real {ω | t / 2 < U ω} ≤ 2 * exp (-(t / (24 * K ^ 2))) := by
      apply scalar_markov hU.integ hU.bound
      intro ω hω
      change t / 2 < U ω at hω
      rw [div_le_div_iff₀ (by positivity) hU.pos]
      nlinarith only [mul_le_mul_of_nonneg_right
        (show t ≤ 6 * |U ω| by linarith [le_abs_self (U ω)]) (sq_nonneg K)]
    linarith only [hu, Xplus_tail hK h hF hplus hv t ht]
  · simp only [Xplus, if_neg h, not_lt.mpr ht.le, Set.ofPred_false, measureReal_empty]
    positivity

end SubGaussian.Manuscript
