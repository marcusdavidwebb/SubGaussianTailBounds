import SingularValueBounds.UnitUpper.IndividualRows
import SingularValueBounds.UnitUpper.MixedStopping

/-!
# Upper singular-value tail at K = 1

The proof closes the near-edge case of the upper tail by comparing
the individual tilted second moments with a common reference matrix.
`sharp_of_tilted` combines it with the other ranges.
-/

open Real Polynomial MeasureTheory ProbabilityTheory

namespace SubGaussian
universe u

namespace UpperTails

/-- Transferring the reference polynomial bound to the individual row
moments. Positivity is needed along the whole ray for the stopping step. -/
theorem tilted_estimate : TiltedEstimateAtEdge.{u} := by
  intro Ω _ μ _ m n A hn hnm hi hiso hsg s hnear y hy
  obtain ⟨hd, hd'⟩ := tiltCoefficient_bounds hn hnm hnear hy
  apply tilted_estimate_of_shifted hi hsg hn hnm hiso hnear hy hd hd'
  intro x k h q B v hv S P L hL
  let M := referenceRow μ A (y/(1-y)) k v
  let Q := mixedPoly 0 ((1 + delta M)^m)
  obtain ⟨hQ, hlower⟩ := reference_bound hn hnm hiso hsg hnear hy hv hL
  have hL₀ : 0 ≤ L := by
    obtain ⟨hy₀, hy₁, _⟩ := radii_bounds hn hnm hnear hy
    exact Finset.sum_nonneg fun i _ => (row_loss_bounds (hiso i) (hsg i) hy₀.le hy₁.le hv).1
  have hcompare (z : ℝ) (hz : x ≤ z) : exp (-0.02-0.055*L) * Q.eval z ≤ P.eval z := by
    have herr := individual_error hn hnm hiso hsg hnear hy hv hL z hz
    change |P.eval z / Q.eval z - 1| ≤ 0.015 + 0.044 * L at herr
    apply (le_div_iff₀ (show 0 < Q.eval z from hQ z hz)).mp
    exact (perturbation_exponential hL₀ hL).trans (by linarith only [(abs_le.mp herr).1])
  exact ⟨fun z hz => (mul_pos (exp_pos _) (hQ z hz)).trans_le (hcompare z hz),
    hlower.trans (hcompare x le_rfl)⟩

end UpperTails

/-- The inclusive upper singular-value tail at unit sub-Gaussian proxy. -/
theorem sharp_unit_upper {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m n : ℕ) (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i)
      ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ μ)
    (t : ℝ) (ht : 0 ≤ t) :
    (μ {ω | NLAlib.singularValues (A ω) 0 ≥ √m + √n + t}).toReal ≤
      Real.exp (-(t^2)/2) :=
  UpperTails.sharp_of_tilted UpperTails.tilted_estimate μ m n A hn hnm hi hiso hsg t ht

end SubGaussian
