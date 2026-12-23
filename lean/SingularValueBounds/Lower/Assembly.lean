import SingularValueBounds.Lower.FromBox
import SingularValueBounds.Lower.ApplyScores
import SingularValueBounds.Lower.Conclusion
import SingularValueBounds.LowerSupport.All

/-! # Assembling the general lower bound from certified strips -/
open MeasureTheory ProbabilityTheory Real SubGaussian.UnitLower
namespace SingularValueBounds
open KL Lower.Levels
noncomputable section
set_option maxHeartbeats 1800000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n] {X : Ω → Fin n → ℝ} {K : ℝ}

namespace Lower.Levels

/-- Match the current resolvent to a cell and check both the cap and
every superlevel implication from that cell. -/
theorem strip_applies {d : Strip} {i : ℕ} (hd : d.valid i = true)
    (hc : Partition.Covers (accepted d) 0 200) (hn : 2 ≤ n)
    (hK : 1 ≤ K) (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X)
    (hu : 1/logParameter K ∈ Set.Icc (val d.band.uLo) (val d.band.uHi))
    (R : PositiveResolvent (Fin n)) :
    let L := logParameter K
    let e := LowerEntropy.e μ X K L R.2
    scale*e ≤ d.top ∧ ∀ l ∈ d.tree.lines,
      Controls l (coord L (traceRatio R)) (coord L (√n)) (scale*e) := by
  have hL := zero_lt_one.trans_le (one_le_logParameter hK)
  obtain ⟨β,O,ρ,hp⟩ := compression_exists R
  obtain ⟨m0,m1,v0,v1,w,hh,hm0,hm1,hv0,hv1⟩ := hc.all hp.toNormalized
  change checkCell d m0 m1 v0 v1 w = true at hh
  rw [show (10:ℝ)^10 = 10000000000 by norm_num] at hm0 hm1 hv0 hv1
  have hm : (∑ i, normalizedSpectrum R.2 i ^ 3) ∈ Set.Icc (val m0) (val m1) :=
    ⟨hm0,hm1⟩
  have hv : (∑ i, normalizedSpectrum R.2 i ^ 4) - (∑ i, normalizedSpectrum R.2 i ^ 3)^2 ∈
      Set.Icc (val v0) (val v1) := ⟨hv0,hv1⟩
  simp only [Strip.valid,Bool.and_eq_true] at hd
  have ht : d.tree.valid = true := by
    have hr := hd.2
    simp only [ruleCheck, Bool.and_eq_true] at hr
    exact hr.1.1
  apply witness_fits ht hh hp hL hu.2 hm hv
  simp only [checkCell,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨hM,_⟩,hmom⟩,_⟩,_⟩,_⟩,_⟩ := hh
  have hband := LowerMomentCertificate.ExpBand.sound hd.1.2
  obtain ⟨h₂,h₆⟩ := row_moments (d:=d) (x:=w) R hsg hiso hK hband hu hmom hm hv
  have hM' : 0 < val w.bounds.M := by unfold val; positivity
  exact applies (w.domain d m0 m1 v0) _ _ (LowerSupport.lookup_valid _) hn hiso hsg
    (zero_lt_one.trans_le hK) hL rfl hu.1 hu.2 R hp hm.1 hm.2 hv.1 hM' h₂ h₆

end Lower.Levels

/-- The strip partition is closed at each shared endpoint. The last
interval includes the unit proxy and the first extends to arbitrary K. -/
theorem KL.lower_tail_from_strips (cert : ∀ i : ℕ, i < 40 → Certified i)
    (hnm : n ≤ m) (Y : Fin m → Ω → Fin n → ℝ) (hK : 1 ≤ K)
    (hi : iIndepFun Y μ) (hiso : ∀ i, CentredIsotropic μ (Y i))
    (hsg : ∀ i, SubGaussianMGF μ (Y i) K) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | smallestSingularValue (rowMatrix Y ω) ≤
      √m - K*√n - 2.45*K*logParameter K - 1.58*K*√(logParameter K)*t} ≤
      exp (-t^2/2) := by
  apply lower_tail_general_of_levels Y hnm hK hi hiso hsg ht
  intro hn
  let L := logParameter K
  have h1 : 1 ≤ L := one_le_logParameter hK
  have hL := zero_lt_one.trans_le h1
  obtain ⟨i,hi',hlo,hhi⟩ := Lower.Partition.strip_index (one_div_pos.mpr hL)
    ((div_le_one hL).mpr h1)
  obtain ⟨d,hd,hc⟩ := cert i hi'
  have hv := hd
  simp only [Strip.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hu : 1/L ∈ Set.Icc (val d.band.uLo) (val d.band.uHi) := by
    rw [hv.1.1.1,hv.1.1.2]
    norm_num [val] at hlo hhi ⊢
    exact ⟨hlo,hhi⟩
  refine ⟨d.base,d.step,d.top,i*25000,d.tree,hv.2,?_,fun j R =>
    Lower.Levels.strip_applies hd hc hn hK (hsg j) (hiso j) hu R⟩
  have hh := (le_div_iff₀ hL).mp hlo
  norm_num [scale] at hh ⊢
  linarith only [hh]

end
end SingularValueBounds
