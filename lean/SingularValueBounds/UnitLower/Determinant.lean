import SingularValueBounds.UnitLower.Stopping
import SingularValueBounds.UnitLower.Laguerre
import SingularValueBounds.UnitUpper.Volumes

/-! # The stopped lower determinant and the volume second moment -/

namespace SubGaussian.UnitLower

open Polynomial UpperTails Finset MeasureTheory ProbabilityTheory

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Matrix (Fin m) (Fin n) ℝ}
  (hn : 1 ≤ n) (hnm : n ≤ m)
  (hi : iIndepFun (fun i ω => A ω i) μ)
  (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
  (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
  {x c v : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hx : x*c ≤ (1-c)*(m*c-(n-1 : ℝ)))
  (he : m*c^2*v = n) (hv : 0 < v) (hv' : v < 1)

include hn hnm hi hiso hsg hc hc' hx he hv hv'

private theorem from_volumes {b : ℝ}
    (hb : b = 1-v ∨ (64 ≤ n ∧ 0.81 ≤ v ∧ 5 ≤ n*(1-v) ∧ b = 1-v+0.4/n)) :
    μ.real {ω | NLAlib.singularValues (A ω) (n-1)^2 ≤ x} ≤ 1 - b^2 := by
  obtain ⟨u, hu, hu', hcoeff⟩ := lower_coefficients hn hnm hc hc' hx he hv hv' hb
  have hinit := laguerre_initial hnm hc hx
  apply stopped_lower hn hi hiso hsg hinit
  let z := fun D => ∫ ω, centred (normalVolume A) D ω ^ 2 ∂μ
  have hz : ∀ D, 0 ≤ z D := fun _ => integral_nonneg (fun _ => sq_nonneg _)
  have hw := normalVolume_memLp hsg
  have hprod := normalVolume_erase hi hiso hsg
  have hpartial : ∀ T : Finset (Fin m), T.card ≤ n →
      ∑ D ∈ T.powerset, z D ≤ ((n+2).descFactorial T.card : ℝ) / (n.descFactorial T.card : ℝ) := by
    intro T ht
    have h := centred_second hw hprod T.powerset
      (fun _ hD => (card_le_card (mem_powerset.mp hD)).trans ht) (fun _ => 1)
    simp only [one_pow, one_mul, ← centred_sum] at h
    exact h.ge.trans (normalVolume_second hi hiso hsg T ht)
  have hthin := thinning hnm hu hu' z hz hpartial
  have hp : (evolve m (X^n)).eval x ≠ 0 := right_ne_zero_of_mul (hinit x le_rfl).ne'
  simp only [detRatio, div_pow, integral_div]
  rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_ne_zero hp), one_mul]
  simp_rw [centred_expansion hnm A]
  rw [centred_second hw hprod _ (fun _ hD => (mem_filter.mp hD).2)]
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg _) hthin)
  rw [mul_sum, mul_sum, sum_mul]
  refine sum_le_sum fun D hD => ?_
  have h := mul_le_mul_of_nonneg_right (hcoeff D.card (mem_filter.mp hD).2) (hz D)
  simpa only [z, mul_assoc, mul_left_comm, mul_comm] using h

/-- A lower bound on the strict success probability from the mean determinant. -/
theorem determinant_lower :
    μ.real {ω | NLAlib.singularValues (A ω) (n-1)^2 ≤ x} ≤ 1 - (1-v)^2 :=
  from_volumes hn hnm hi hiso hsg hc hc' hx he hv hv' (.inl rfl)

/-- The reduced thinning probability recovers a finite-dimensional correction. -/
theorem determinant_lower_refined (hn' : 64 ≤ n) (hlo : 0.81 ≤ v)
    (hgap : 5 ≤ n*(1-v)) :
    μ.real {ω | NLAlib.singularValues (A ω) (n-1)^2 ≤ x} ≤ 1 - (1-v+0.4/n)^2 :=
  from_volumes hn hnm hi hiso hsg hc hc' hx he hv hv' (.inr ⟨hn', hlo, hgap, rfl⟩)

end SubGaussian.UnitLower
