import SingularValueBounds.LowerEntropy.Assembly
import SingularValueBounds.LowerGeometry.HigherMixed

/-!
# Lower mixed costs from determinant or weighted Gaussian tests

All expectations are taken in the original row law. The normalized
spectral vector consists of the eigenvalues divided by the Frobenius
norm. Only the random observables divide the row squares by the proxy.
-/

namespace SingularValueBounds.LowerEntropy

open MeasureTheory Matrix Real Finset KL LowerSupport SubGaussian.UnitLower

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ}
  {K L ρ R₃ W M θ ν g d : ℝ} {R : Matrix ι ι ℝ} {β : ι → ℝ} {O : Matrix.unitaryGroup ι ℝ}
  (hR : R.PosDef) (hsg : SubGaussianMGF μ X K) (hiso : CentredIsotropic μ X)
  (hK : 0 < K) (hL : 0 < L) (hp : Compression (normalizedSpectrum hR) β O ρ)
  (h₂ : (∫ ω, numerator (normalizedSpectrum hR) (rotated hR X) ω ^ 2 ∂μ) ≤ M*K^2*L)
  (h₆ : Sixth μ (normalizedSpectrum hR) (rotated hR X) K L R₃ W)

include hsg hiso hK hp

include h₂ in
private lemma ordinary_row (hθ : 0 < θ) (hν : 0 ≤ ν)
    (hgap : ∀ i, coef θ ν (normalizedUpperMean (normalizedSpectrum hR)) (normalizedSpectrum hR i) < 1)
    (htarget : J (normalizedSpectrum hR) θ ν + log (M*K^2*L) ≤ θ*L*g) :
    let p := normalizedSpectrum hR
    let Y := rotated hR X
    Test μ (numerator p Y) (observable p Y K ν) ((∑ i,p i)+L*g) (2/θ) := by
  have hU := numerator_mem hR hsg
  have hM : 0 < M*K^2*L := zero_lt_one.trans_le ((lower_one_le_second
    (hU.integrable (by norm_num)) hU.integrable_sq (numerator_mean hR hiso)).trans h₂)
  let V := hR.isHermitian.eigenvectorUnitary
  exact ordinary (hsg.unitary V) (hiso.unitary V).measurable hK hp.toNormalized hθ hν
    hM hU h₂ hgap htarget

include hL

include h₂ in
/-- The larger determinant test directly controls the whole excess. -/
theorem direct_bound (hθ : 0 < θ)
    (hgap : ∀ i, coef θ 0.708 (normalizedUpperMean (normalizedSpectrum hR)) (normalizedSpectrum hR i) < 1)
    (htarget : J (normalizedSpectrum hR) θ 0.708 + log (M*K^2*L) ≤ θ*L*g) :
    e μ X K L hR ≤ g := by
  let p := normalizedSpectrum hR
  let Y := rotated hR X
  have ht := ordinary_row hR hsg hiso hK hp h₂ hθ (by norm_num : (0:ℝ) ≤ 0.708)
    hgap htarget
  have hρ : ρ ≤ 0.708 := le_of_sq_le_sq
    (hp.top_square_le_half.trans (by norm_num)) (by norm_num)
  have hu (ω) : 0 ≤ numerator p Y ω := sum_nonneg fun _ _ => by positivity
  have hi := numerator_mem hR hsg
  have hb : Integrable (fun ω => numerator p Y ω * observable p Y K 0.708 ω) μ :=
    hi.integrable_mul (observable_mem (hsg.unitary hR.isHermitian.eigenvectorUnitary) p 0.708)
  have he := ht.mean hu (hi.integrable (by norm_num)) (numerator_mean hR hiso) hb
  have hpt (ω : Ω) : excessRatio hR X K ω ≤ observable p Y K 0.708 ω := by
    rw [observable_add]
    exact (pointwise hR X hK hp ω).1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hρ (div_nonneg (hu ω) (sq_nonneg K))))
  have hle := (integral_mono (weighted_excess hR hsg hiso) hb
    (fun ω => mul_le_mul_of_nonneg_left (hpt ω) (hu ω))).trans he
  rw [e_eq, div_le_iff₀ hL]
  exact (sub_le_iff_le_add'.mpr (by rw [mul_comm g]; exact hle))

include h₆

include h₂ in
/-- The unweighted determinant comparison uses two powers in the entropy cost. -/
theorem ordinary_bound (hθ : 0 < θ)
    (hgap : ∀ i, coef θ 0 (normalizedUpperMean (normalizedSpectrum hR)) (normalizedSpectrum hR i) < 1)
    (htarget : J (normalizedSpectrum hR) θ 0 + log (M*K^2*L) ≤ θ*L*g) :
    Bound (e μ X K L hR) (traceRatio ⟨R,hR⟩) L g ρ R₃ W (2/(θ*L)) := by
  have ht := ordinary_row hR hsg hiso hK hp h₂ hθ le_rfl hgap htarget
  have hb := (inputs hR hsg hiso hK hL hp h₆).bound ht
  rw [e_eq, ← div_div, traceRatio, ← normalizedSpectrum_sum hR]
  exact hb

/-- The weighted Gaussian comparison retains only one power. -/
theorem weighted_bound [Nontrivial ι] (hθ : 0 < θ) (hd : 0 < d)
    (hgap : ∀ i, coef θ 0 (normalizedUpperMean (normalizedSpectrum hR)) (normalizedSpectrum hR i) < 1)
    (htarget : J (normalizedSpectrum hR) θ 0 + prior (normalizedSpectrum hR) θ d +
      log (K^2) ≤ θ*L*g) :
    Bound (e μ X K L hR) (traceRatio ⟨R,hR⟩) L g ρ R₃ W (1/(θ*L)) := by
  let p := normalizedSpectrum hR
  have ha (i : ι) : 0 < coef θ 0 (normalizedUpperMean p) (p i) := by
    have hh : 0 < p i+p i^2*((∑ j,p j^3)-2*p i) := hp.toNormalized.lower_coefficient_pos i
    unfold coef E normalizedUpperMean
    linarith only [mul_pos hθ hh]
  let V := hR.isHermitian.eigenvectorUnitary
  have ht := weighted (hsg.unitary V) (hiso.unitary V).measurable hK hp.toNormalized
    hθ hd ha hgap htarget
  have hb := (inputs hR hsg hiso hK hL hp h₆).bound ht
  rw [e_eq, ← div_div, traceRatio, ← normalizedSpectrum_sum hR]
  exact hb

end SingularValueBounds.LowerEntropy
