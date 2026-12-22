import SingularValueBounds.GeneralUpper.BarrierData
import SingularValueBounds.TraceBarrier.Shape

open Set Filter
open scoped BigOperators Matrix Topology

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
lemma mass_le_one {x : ι → ℝ} (hx2 : (∑ i, (x i)^2) = 1) : mass x ≤ 1 := by
  rw [← hx2]
  exact Finset.sum_le_sum fun i _ => by
    simpa [mass] using
      mul_le_of_le_one_right (sq_nonneg (x i)) (sub_le_self 1 (sq_nonneg (max (1-4*x i) 0)))

lemma traceShape_le_mass (R : PositiveResolvent ι) :
    traceShape R ≤
      Real.sqrt (1 - mass (upperNormalizedSpectrum R.1 R.2)) +
        4 / Real.sqrt (Fintype.card ι) := by
  let p := upperNormalizedSpectrum R.1 R.2
  let w := fun i => p i * max (1 - 4*p i) 0
  let s := Real.sqrt (Fintype.card ι : ℝ)
  obtain ⟨hp, hp2⟩ := upperNormalizedSpectrum_properties R.2
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < s := Real.sqrt_pos.mpr hn
  have hsumW : ∑ i, (w i)^2 = 1 - mass p := by
    unfold mass
    calc
      (∑ i, (w i)^2) = ∑ i, ((p i)^2 - (p i)^2 * (1 - (max (1 - 4*p i) 0)^2)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [w]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, hp2]
  have hW : (∑ i, w i) ≤ s * Real.sqrt (1 - mass p) := by
    have hC := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (fun _ : ι => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hsumW] at hC
    have hmass := mass_le_one hp2
    have hnonneg : 0 ≤ s * Real.sqrt (1 - mass p) := by positivity
    have hb : (∑ i, w i)^2 ≤ (s * Real.sqrt (1 - mass p))^2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hmass), show s^2 = Fintype.card ι from
        Real.sq_sqrt hn.le]
      exact hC
    nlinarith
  have hsplit : (∑ i, p i) ≤ (∑ i, w i) + 4 := by
    calc
      (∑ i, p i) ≤ ∑ i, (w i + 4 * (p i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        have hh := mul_le_mul_of_nonneg_left (le_max_left (1-4*p i) 0) (hp i)
        dsimp [w]
        linarith only [hh, show p i*(1-4*p i) = p i-4*(p i)^2 by ring]
      _ = (∑ i, w i) + 4 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp2, mul_one]
  have heq : traceShape R = (∑ i, p i) / s := by
    unfold traceShape s p
    rw [div_mul_eq_div_div, trace_div_frobenius_eq_normalized_sum R.2]
  rw [heq]
  change (∑ i, p i) / s ≤ Real.sqrt (1 - mass p) + 4/s
  apply (div_le_iff₀ hs).mpr
  have he : (Real.sqrt (1 - mass p) + 4 / s) * s = Real.sqrt (1 - mass p)*s+4 := by
    field_simp
  rw [he]
  calc
    (∑ i, p i) ≤ (∑ i, w i) + 4 := hsplit
    _ ≤ Real.sqrt (1 - mass p) * s + 4 := by linarith only [hW, mul_comm s (Real.sqrt (1-mass p))]

end
end SingularValueBounds.KL.GeneralUpper
