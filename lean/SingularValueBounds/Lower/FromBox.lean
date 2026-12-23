import SingularValueBounds.Lower.Cells
import SingularValueBounds.LowerEntropy.Bounds
import SingularValueBounds.LowerGeometry.MomentSound

/-! # Matching a positive resolvent and the original row to a certified cell -/
namespace SingularValueBounds.Lower.Levels
open MeasureTheory ProbabilityTheory KL Real SubGaussian.UnitLower
noncomputable section
set_option maxHeartbeats 1800000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} [NeZero n] {X : Ω → Fin n → ℝ} {K : ℝ}

/-- The normalized resolvent and the eigensystem of its compression. -/
theorem compression_exists (R : PositiveResolvent (Fin n)) :
    ∃ (β : Fin n → ℝ) (O : Matrix.unitaryGroup (Fin n) ℝ) (ρ : ℝ),
      Compression (normalizedSpectrum R.2) β O ρ := by
  have hp := normalizedSpectrum_pos R.2
  obtain ⟨O,β,hβ,hs⟩ := normalized_compression_spectrum hp
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ β Finset.univ_nonempty
  exact ⟨β,O,β j,⟨⟨hp,normalizedSpectrum_sq R.2⟩,hs,hβ,fun i => hj i (Finset.mem_univ _),
    j,rfl⟩⟩

/-- Numerical bounds for the three expectations used in the entropy comparisons. -/
theorem row_moments (R : PositiveResolvent (Fin n)) (hsg : SubGaussianMGF μ X K)
    (hiso : CentredIsotropic μ X) (hK : 1 ≤ K)
    {d : Strip} (hb : d.band.Valid)
    (hu : 1/logParameter K ∈ Set.Icc (val d.band.uLo) (val d.band.uHi))
    {x : Witness} {m0 m1 v0 v1 : ℕ}
    (hc : LowerMomentCertificate.check d.band ⟨m0,m1,v0,v1⟩ x.bounds x.moment)
    (hm : (∑ i, normalizedSpectrum R.2 i ^ 3) ∈ Set.Icc (val m0) (val m1))
    (hv : (∑ i, normalizedSpectrum R.2 i ^ 4) - (∑ i, normalizedSpectrum R.2 i ^ 3)^2 ∈
      Set.Icc (val v0) (val v1)) :
    let p := normalizedSpectrum R.2
    let Y := LowerEntropy.rotated R.2 X
    (∫ ω, LowerEntropy.numerator p Y ω ^ 2 ∂μ) ≤ val x.bounds.M * K^2 * logParameter K ∧
      LowerEntropy.Sixth μ p Y K (logParameter K) (val x.bounds.R) (val x.bounds.W) := by
  intro p Y
  have hp : Normalized p := ⟨normalizedSpectrum_pos R.2,normalizedSpectrum_sq R.2⟩
  have hy : SubGaussianMGF μ Y K := hsg.unitary R.2.isHermitian.eigenvectorUnitary
  have hiy : CentredIsotropic μ Y := hiso.unitary R.2.isHermitian.eigenvectorUnitary
  obtain ⟨h₁,h₂,h₃⟩ := LowerMomentCertificate.sound hb hc hp hy hiy hK hm hv hu
  exact ⟨h₁,⟨(hp.lower_unshifted_cubic hy hiy hK).1,h₂⟩,
    ⟨(hp.lower_mixed_sixth hy hiy hK).1,h₃⟩⟩

theorem witness_fits {d : Strip} {x : Witness} {m0 m1 v0 v1 : ℕ}
    (htree : d.tree.valid = true) (hc : checkCell d m0 m1 v0 v1 x)
    {R : PositiveResolvent (Fin n)}
    {β : Fin n → ℝ} {O : Matrix.unitaryGroup (Fin n) ℝ} {ρ : ℝ}
    (hp : Compression (normalizedSpectrum R.2) β O ρ) {L e : ℝ}
    (hL : 0 < L) (hhi : 1/L ≤ val d.band.uHi)
    (hm : (∑ i, normalizedSpectrum R.2 i ^ 3) ∈ Set.Icc (val m0) (val m1))
    (hv : (∑ i, normalizedSpectrum R.2 i ^ 4) - (∑ i, normalizedSpectrum R.2 i ^ 3)^2 ∈
      Set.Icc (val v0) (val v1))
    (ha : Applies (x.domain d m0 m1 v0) (LowerSupport.lookup (m0/50000000))
      (traceRatio R) e L ρ (val x.bounds.W)) :
    scale*e ≤ d.top ∧ ∀ l ∈ d.tree.lines,
      Controls l (coord L (traceRatio R)) (coord L (√n)) (scale*e) := by
  simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨_,hcap⟩,_⟩,hspread⟩,hres⟩,hvalid⟩,hpass⟩ := hc
  have hv' (n : ℕ) : val n = (n:ℝ)/10^10 := by norm_num [val]
  simp only [Set.mem_Icc, hv'] at hhi hm hv
  obtain ⟨hs,hb⟩ := LowerEntropy.spread_sound hp hL hhi hm.1 hm.2 hv.1 hv.2 hspread
  rw [← hv'] at hb
  obtain ⟨hbound,ht⟩ := entries_sound ha hL hb hres hvalid
  have hratio := traceRatio_mem R
  rw [Fintype.card_fin] at hratio
  have hfits : Fits x.box (coord L (traceRatio R)) (coord L (√n)) (scale*e) := by
    refine ⟨div_nonneg (mul_nonneg scale_pos.le (sub_nonneg.mpr hratio.1)) hL.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hratio.2 1)
        scale_pos.le) hL.le, ?_, hbound, ht⟩
    rw [normalizedSpectrum_sum, Fintype.card_fin] at hs
    norm_num [Witness.box, coord, traceRatio, scale] at hs ⊢
    exact hs
  exact ⟨hbound.trans (Nat.cast_le.mpr hcap), check_sound hfits htree hpass⟩

end
end SingularValueBounds.Lower.Levels
