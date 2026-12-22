import SingularValueBounds.Lower.Entries
import SingularValueBounds.LowerEntropy.Bounds
import SingularValueBounds.LowerSupport.Scores

/-! Combining a support, an entropy score and both floor tests for one cell. -/
open Real MeasureTheory
namespace SingularValueBounds.Lower.Levels
open KL LowerSupport LowerEntropy SubGaussian.UnitLower

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1200000 in
theorem applies (d : Domain) (rs : List Support) (W : ℕ) (hall : ∀ r ∈ rs, r.Valid)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {X : Ω → Fin n → ℝ} (hiso : CentredIsotropic μ X)
    {K L : ℝ} (hsg : SubGaussianMGF μ X K)
    (hK : 0<K) (hL : 0<L) (hLK : L=1+log K)
    (hlo : val d.lo ≤ 1/L) (hhi : 1/L ≤ val d.hi)
    (R : PositiveResolvent (Fin n)) {β : Fin n → ℝ} {O : Matrix.unitaryGroup (Fin n) ℝ}
    {ρ : ℝ} (hp : Compression (normalizedSpectrum R.2) β O ρ)
    (ha : val d.m0 ≤ normalizedUpperMean (normalizedSpectrum R.2))
    (hb : normalizedUpperMean (normalizedSpectrum R.2) ≤ val d.m1)
    (hv : val d.v0 ≤ (∑ i,(normalizedSpectrum R.2 i)^4)-(normalizedUpperMean (normalizedSpectrum R.2))^2)
    (hM : 0 < val d.M)
    (h₂ : (∫ ω, numerator (normalizedSpectrum R.2) (rotated R.2 X) ω ^ 2 ∂μ) ≤ val d.M*K^2*L)
    (h₆ : Sixth μ (normalizedSpectrum R.2) (rotated R.2 X) K L (val d.R) (val W)) :
    Applies d rs (traceRatio R) (e μ X K L R.2) L ρ (val W) := by
  have he (r : Support) (hr : r ∈ rs) (g : ℕ) (ha' : r.m0=d.m0) (hb' : r.m1=d.m1)
      (hc : scoreCheck r d.lo d.hi d.v0 d.M g = true) :=
    score_sound hc (hall r hr) hn (normalizedSpectrum_pos R.2) (normalizedSpectrum_sq R.2)
      (by rw [ha']; exact ha) (by rw [hb']; exact hb) hv hK hL hLK hlo hhi hM
  constructor
  · intro r hr g ha' hb' hc hν hd
    obtain ⟨hθ,hgap,hord,_⟩ := he r hr g ha' hb' hc
    have ht := hord hd
    rw [show scaled r.ν = 0.708 by rw [hν]; norm_num [scaled]] at hgap ht
    exact direct_bound R.2 hsg hiso hK hL hp h₂ hθ hgap ht
  · intro r hr g ha' hb' hc hν f p hf
    obtain ⟨hθ,hgap,hord,hweighted⟩ := he r hr g ha' hb' hc
    rw [show scaled r.ν = 0 by rw [hν]; norm_num [scaled]] at hgap hord hweighted
    refine ⟨(entropyOrder r:ℝ)/(scaled r.θ*L),?_,floor_sound hf hL hlo hhi⟩
    by_cases hd : r.d = 0
    · simp only [entropyOrder,if_pos hd,Nat.cast_ofNat]
      exact ordinary_bound R.2 hsg hiso hK hL hp h₂ h₆ hθ hgap (hord hd)
    · let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      simp only [entropyOrder,if_neg hd,Nat.cast_one]
      exact weighted_bound R.2 hsg hiso hK hL hp h₆ hθ (scaled_pos (Nat.pos_of_ne_zero hd))
        hgap (hweighted hd)

end SingularValueBounds.Lower.Levels
