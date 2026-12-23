import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Paying for the lower barrier by integrating the trace profile

At relative trace deficit `w`, the unspent area is the integral of the
positive part of `K(s) - w s`. A correction ending at shape `s` consumes
the full area between the two lines up to `s`. This argument needs
neither an inverse profile nor differentiability of the envelope.
-/
open Set MeasureTheory
namespace SingularValueBounds.KL
noncomputable section

/-- Unspent area in the profile above the line of slope `w`. -/
def remainingArea (K : ℝ → ℝ) (N w : ℝ) :=
  ∫ v in (1:ℝ)..N, max 0 (K v - w * v)

theorem remainingArea_nonneg (K : ℝ → ℝ) {N : ℝ} (hN : 1 ≤ N) (w : ℝ) :
    0 ≤ remainingArea K N w :=
  intervalIntegral.integral_nonneg hN fun _ _ => le_max_left _ _

theorem remainingArea_zero {K : ℝ → ℝ} {N : ℝ} (hN : 1 ≤ N)
    (h0 : ∀ v ∈ Icc (1:ℝ) N, 0 ≤ K v) :
    remainingArea K N 0 = ∫ v in (1:ℝ)..N, K v := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hN] at hx
  simp only [zero_mul, sub_zero, max_eq_right (h0 x hx)]

/-- A single correction between two relative trace deficits. -/
theorem remainingArea_drop {K : ℝ → ℝ} {N s w w' : ℝ}
    (hc : ContinuousOn K (Icc 1 N))
    (hm : AntitoneOn (fun t => K t / t) (Icc 1 N))
    (hs : s ∈ Icc 1 N) (hw : w ≤ w') (ha : w' * s ≤ K s) :
    s ^ 2 * (w' - w) ≤
      (w' - w) + 2 * (remainingArea K N w - remainingArea K N w') := by
  let f (u v : ℝ) := max 0 (K v - u*v)
  have hi (u x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ N) :
      IntervalIntegrable (f u) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    exact continuousOn_const.sup ((hc.mono (Icc_subset_Icc hx hy)).sub
      (continuousOn_const.mul continuousOn_id))
  have heq : (∫ v in (1:ℝ)..s, f w v) - (∫ v in (1:ℝ)..s, f w' v) =
      (w' - w) * ((s^2-1)/2) := by
    rw [← intervalIntegral.integral_sub (hi w 1 s le_rfl hs.1 hs.2)
      (hi w' 1 s le_rfl hs.1 hs.2)]
    calc
      _ = ∫ v in (1:ℝ)..s, (w' - w) * v := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hs.1] at hv
        have hv0 := zero_lt_one.trans_le hv.1
        have hvN : v ∈ Icc 1 N := ⟨hv.1, hv.2.trans hs.2⟩
        have hv' : w' * v ≤ K v :=
          (le_div_iff₀ hv0).mp (((le_div_iff₀ (zero_lt_one.trans_le hs.1)).mpr ha).trans
            (hm hvN hs hv.2))
        have hvw := (mul_le_mul_of_nonneg_right hw hv0.le).trans hv'
        dsimp only [f]
        rw [max_eq_right (sub_nonneg.mpr hvw), max_eq_right (sub_nonneg.mpr hv')]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have htail : (∫ v in s..N, f w' v) ≤ ∫ v in s..N, f w v := by
    apply intervalIntegral.integral_mono_on hs.2 (hi w' s N hs.1 hs.2 le_rfl)
      (hi w s N hs.1 hs.2 le_rfl)
    intro v hv
    exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right hw
      (zero_le_one.trans (hs.1.trans hv.1))) _)
  have hadd (u) : (∫ v in (1:ℝ)..s, f u v) + (∫ v in s..N, f u v) = remainingArea K N u :=
    intervalIntegral.integral_add_adjacent_intervals (hi u 1 s le_rfl hs.1 hs.2)
      (hi u s N hs.1 hs.2 le_rfl)
  rw [← hadd w, ← hadd w']
  linarith only [heq, htail]

end
end SingularValueBounds.KL
