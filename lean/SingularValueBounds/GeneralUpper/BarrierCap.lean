import SingularValueBounds.GeneralUpper.BarrierProfile
import SingularValueBounds.TraceBarrier.Correction

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def spectralCost (K : ℝ) (R : PositiveResolvent ι) : ℝ :=
  K^2 * Matrix.trace R.1 +
    (K^2 * logParameter K) * frobenius R.1 *
      profile (4/Real.sqrt (Fintype.card ι)) (traceShape R)

lemma spectralCost_continuous (K : ℝ) : Continuous (spectralCost (ι := ι) K) := by
  unfold spectralCost
  exact (continuous_const.mul (by fun_prop)).add
    ((continuous_const.mul (continuous_frobenius.comp continuous_subtype_val)).mul
      ((profile_continuous _).comp continuous_traceShape))

lemma spectralCost_antitone {K : ℝ} (hK : 1 ≤ K) (R : PositiveResolvent ι) :
    AntitoneOn (fun w => spectralCost K (outwardState R w)) (Ici 0) := by
  intro x hx y hy hxy
  have hL : 0 ≤ logParameter K := zero_le_one.trans (one_le_logParameter hK)
  have ht : Matrix.trace (outwardState R y).1 ≤ Matrix.trace (outwardState R x).1 := by
    rw [outwardState_of_nonneg R hx, outwardState_of_nonneg R hy]
    exact (outward_trace_strictAnti R.2).antitoneOn hx hy hxy
  have hf := outward_frobenius_antitone R hx hy hxy
  have hT := traceShape_outward_monotone R hx hy hxy
  unfold spectralCost
  exact add_le_add (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    (mul_le_mul (mul_le_mul_of_nonneg_left hf (mul_nonneg (sq_nonneg _) hL))
      (profile_antitone _ hT) (profile_nonneg _ _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) hL) (frobenius_nonneg _)))

omit [Nonempty ι] in
lemma spectralCost_le_constant {K : ℝ} (hK : 1 ≤ K) (R : PositiveResolvent ι) :
    spectralCost K R ≤ regularityCost K ((K^2*logParameter K) * levelCoeff 15) R.1 := by
  unfold spectralCost regularityCost
  have hL : 0 ≤ logParameter K := zero_le_one.trans (one_le_logParameter hK)
  have hKLF : 0 ≤ K^2 * logParameter K * frobenius R.1 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hL) (frobenius_nonneg _)
  have h := mul_le_mul_of_nonneg_left (profile_le_top (4/Real.sqrt (Fintype.card ι)) (traceShape R)) hKLF
  nlinarith only [h]

def traceCost {K b : ℝ} (hK : 1 ≤ K) (hb : 0 < b) : TraceBarrierCost ι b where
  cost := spectralCost K
  continuous := spectralCost_continuous K
  antitone := spectralCost_antitone hK
  reachable R := by
    obtain ⟨w, hw, hc⟩ := constantCost_nonempty R.2 K
      ((K^2*logParameter K) * levelCoeff 15) hb
    refine ⟨w, hw, (spectralCost_le_constant hK _).trans ?_⟩
    rwa [outwardState_of_nonneg R hw]

lemma traceCost_rowCap {K b : ℝ} (hK : 1 ≤ K) (hb : 0 < b) (R : PositiveResolvent ι) :
    ∃ m g : ℝ, Level m g ∧
      mass (upperNormalizedSpectrum ((traceCost hK hb).rule.prepared R).1
        ((traceCost hK hb).rule.prepared R).2) ≤ m ∧
      K^2 * Matrix.trace ((traceCost hK hb).rule.prepared R).1 +
        g * K^2 * logParameter K * frobenius ((traceCost hK hb).rule.prepared R).1 ≤ b := by
  let Q := (traceCost hK hb).rule.prepared R
  obtain ⟨m, g, hmg, hm, hg⟩ := profile_level Q
  refine ⟨m, g, hmg, hm, ?_⟩
  have h := (traceCost hK hb).cap R
  change spectralCost K Q ≤ b at h
  unfold spectralCost at h
  have hL : 0 ≤ logParameter K := zero_le_one.trans (one_le_logParameter hK)
  have hKLF : 0 ≤ K^2 * logParameter K * frobenius Q.1 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hL) (frobenius_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hg hKLF
  change K^2 * Matrix.trace Q.1 + g * K^2 * logParameter K * frobenius Q.1 ≤ b
  nlinarith only [h, hh]

end
end SingularValueBounds.KL.GeneralUpper
