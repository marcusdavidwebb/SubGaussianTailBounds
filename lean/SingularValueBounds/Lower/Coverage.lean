import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Continuous dimension coverage from a list of upper sums

All three variables `a`, `u` and `z` are expressed in the same fixed-point
units. The comparison is homogeneous of degree two. For each interval the
left endpoint controls the upper sum and the right endpoint controls the
available budget. The last sum must work on the entire remaining half-line.
-/

namespace SingularValueBounds.Lower

structure Step where
  start : ℕ
  count : ℕ
  total : ℕ

/-- Check the budget at each join using exact natural number products. -/
def covers (a u : ℕ) : Step → List Step → Bool
  | w, [] => decide (0 < w.count ∧ w.total ≤ a * w.count)
  | w, v :: vs => decide (0 < w.count ∧ w.start ≤ v.start ∧
      2 * v.start * w.total ≤ (2 * v.start * a + (a+u)^2) * w.count) &&
      covers a u v vs

/-- A uniform bound on the integral for arbitrary real dimensions. -/
theorem covers_sound {a u : ℕ} {w : Step} {ws : List Step} (h : covers a u w ws = true)
    {z : ℝ} (hz : (w.start : ℝ) ≤ z) :
    ∃ p ∈ w :: ws, (p.start : ℝ) ≤ z ∧ 0 < p.count ∧
      2 * z * p.total ≤ (2 * z * a + ((a:ℝ)+u)^2) * p.count := by
  induction ws generalizing w with
  | nil =>
    simp only [covers, decide_eq_true_eq] at h
    refine ⟨w, List.mem_cons_self, hz, h.1, ?_⟩
    have htotal : (w.total : ℝ) ≤ a * (w.count : ℝ) := by exact_mod_cast h.2
    have hz0 := (Nat.cast_nonneg w.start).trans hz
    nlinarith only [mul_le_mul_of_nonneg_left htotal (show 0 ≤ 2 * z by positivity),
      mul_nonneg (sq_nonneg ((a:ℝ)+u)) (Nat.cast_nonneg (α := ℝ) w.count)]
  | cons v vs ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_total (v.start : ℝ) z with hnext | hhere
    · obtain ⟨p, hp, hstart, hcount, hbudget⟩ := ih h.2 hnext
      exact ⟨p, List.mem_cons_of_mem _ hp, hstart, hcount, hbudget⟩
    refine ⟨w, List.mem_cons_self, hz, h.1.1, ?_⟩
    have hz0 := (Nat.cast_nonneg w.start).trans hz
    have hend : 2 * (v.start : ℝ) * w.total ≤
        (2 * (v.start : ℝ) * a + ((a:ℝ)+u)^2) * w.count := by exact_mod_cast h.1.2.2
    rcases le_total (w.total : ℝ) (a * (w.count : ℝ)) with hsmall | hbig
    · nlinarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2 * z by positivity),
        mul_nonneg (sq_nonneg ((a:ℝ)+u)) (Nat.cast_nonneg (α := ℝ) w.count)]
    · nlinarith only [hend, mul_nonneg (sub_nonneg.mpr hhere) (sub_nonneg.mpr hbig)]

end SingularValueBounds.Lower
