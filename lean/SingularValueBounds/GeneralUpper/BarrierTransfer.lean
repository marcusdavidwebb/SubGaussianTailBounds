import SingularValueBounds.GeneralUpper.BarrierData
import SingularValueBounds.KL.Transfer

open MeasureTheory ProbabilityTheory

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def rowVariance (K : ℝ) : ℝ := (2*1.113^2)*K^2*logParameter K

def RowEstimate (μ : Measure Ω) (X : Ω → ι → ℝ) (K : ℝ) : Prop :=
  ∀ (R : Matrix ι ι ℝ) (hR : R.PosDef) {m g : ℝ}, Level m g →
    mass (upperNormalizedSpectrum R hR) ≤ m →
    ∀ b : ℝ, K^2*Matrix.trace R+g*K^2*logParameter K*frobenius R ≤ b → b < 1 →
    ∀ t : ℝ, 0 ≤ t → rowVariance K*t < 1 →
    Integrable (fun ω => Real.exp (t*((1-b)*upperShift R hR (X ω)))) μ ∧
    (∫ ω, Real.exp (t*((1-b)*upperShift R hR (X ω))) ∂μ) ≤
      Real.exp (t/(1-rowVariance K*t))

/-- A measurable correction rule with a row certificate and a uniform deterministic budget. -/
structure UpperBarrier (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (K b N : ℝ) where
  rule : CorrectionRule ι
  start : ℝ
  start_pos : 0 < start
  rowCap : ∀ R : PositiveResolvent ι, ∃ m g : ℝ, Level m g ∧
    mass (upperNormalizedSpectrum (rule.prepared R).1 (rule.prepared R).2) ≤ m ∧
    K^2 * Matrix.trace (rule.prepared R).1 +
      g * K^2 * logParameter K * frobenius (rule.prepared R).1 ≤ b
  budget : ∀ (x : ℕ → ι → ℝ) (k : ℕ),
    start + (rule.process true (scalarResolvent start start_pos) x k).outward ≤ N/b

variable {m n : ℕ} [NeZero n]

/-- Transfer the deterministic correction budget and each certified row MGF to the full process. -/
def transferInput (X : Fin m → Ω → Fin n → ℝ)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {K b N : ℝ} (hν : 0 < rowVariance K) (hb1 : b < 1)
    (hrow : ∀ i, RowEstimate μ (X i) K) (barrier : UpperBarrier (Fin n) K b N) :
    UpperTransferInput μ X N (rowVariance K) b := by
  let c := barrier.rule
  let u := barrier.start
  have hu : 0 < u := barrier.start_pos
  let R₀ := scalarResolvent (ι := Fin n) u hu
  have hprocess (θ : ℝ) (hθ : 0 < θ) (hθν : θ < 1/rowVariance K) :
      Integrable (fun ω => Real.exp (θ*(1-b)*(rowProcess c true R₀ X m ω).shifts)) μ ∧
      (∫ ω, Real.exp (θ*(1-b)*(rowProcess c true R₀ X m ω).shifts) ∂μ) ≤
        Real.exp ((m:ℝ)*θ/(1-rowVariance K*θ)) := by
    apply rowProcess_mgf c true R₀ X hX hind (1-b) θ (rowVariance K)
    intro i R
    obtain ⟨j, g, hj, hm, hg⟩ := barrier.rowCap R
    have hθ' : rowVariance K * θ < 1 := by
      simpa only [mul_comm] using (lt_div_iff₀ hν).mp hθν
    have h := hrow i (c.prepared R).1 (c.prepared R).2 hj hm b hg hb1 θ hθ.le hθ'
    simpa only [exactShift, if_true, mul_assoc] using h
  refine ⟨(fun ω => (rowProcess c true R₀ X m ω).shifts), ?_, ?_, ?_⟩
  · intro θ hθ hθν
    simpa only [mul_assoc] using (hprocess θ hθ hθν).1
  · intro θ hθ hθν
    simpa only [mul_assoc] using (hprocess θ hθ hθν).2
  · intro ω
    have hg := rowProcess_upper_sq c u hu X ω
    have hbudget := barrier.budget (fun j => spectralRow X j ω) m
    change u + (rowProcess c true R₀ X m ω).outward ≤ N/b at hbudget
    dsimp [R₀] at hg ⊢
    linarith

theorem upper_tail_of_barrier (hnm : n ≤ m) (X : Fin m → Ω → Fin n → ℝ)
    {K : ℝ} (hK : 1 ≤ K) (hind : iIndepFun X μ) (hX : ∀ i, Measurable (X i))
    (hrow : ∀ i, RowEstimate μ (X i) K)
    (hbarrier : ∀ b : ℝ, 0 < b → b < 1 →
      Nonempty (UpperBarrier (Fin n) K b ((K*Real.sqrt n + 1.94*K*logParameter K)^2)))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | Real.sqrt m + K*Real.sqrt n + 1.94*K*logParameter K +
      1.12*K*Real.sqrt (logParameter K)*t ≤ largestSingularValue (rowMatrix X ω)} ≤
      Real.exp (-t^2/2) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hL : 0 < logParameter K := zero_lt_one.trans_le (one_le_logParameter hK)
  let d := K*Real.sqrt n + 1.94*K*logParameter K
  let q := 1.113*K*Real.sqrt (logParameter K)
  have hd : 0 < d := by dsimp [d]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hν : 0 < rowVariance K := by unfold rowVariance; positivity
  have hνq : 2*q^2 = rowVariance K := by
    unfold q rowVariance
    rw [mul_pow, Real.sq_sqrt hL.le, mul_pow]
    ring
  have htail := upper_transfer X ((NeZero.pos n).trans_le hnm) hd
    (rfl : d^2 = d^2) (le_refl d) hq (fun b hb hb1 => by
      rw [hνq]
      obtain ⟨barrier⟩ := hbarrier b hb hb1
      exact ⟨transferInput X hX hind hν hb1 hrow barrier⟩) ht
  apply le_trans (measureReal_mono ?_) htail
  intro ω hω
  change Real.sqrt m + d + q*t ≤ largestSingularValue (rowMatrix X ω)
  change Real.sqrt m + K*Real.sqrt n + 1.94*K*logParameter K +
      1.12*K*Real.sqrt (logParameter K)*t ≤ largestSingularValue (rowMatrix X ω) at hω
  have hround : q*t ≤ 1.12*K*Real.sqrt (logParameter K)*t := by
    dsimp [q]
    gcongr
    norm_num
  dsimp [d]
  linarith

end
end SingularValueBounds.KL.GeneralUpper
