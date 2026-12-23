import SingularValueBounds.Manuscript.Resolvent

/-! # §2, initial barrier and sum of corrections

Here c denotes C₀ L. Reserving the Frobenius term makes the trace
slack positive, so both reciprocals in the telescoping argument exist.
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ} [NeZero n] {c ε : ℝ}

/-- The common magnitude of the two initial barriers. -/
def distance (n : ℕ) (c ε : ℝ) := (n + c * √n) / ε

def initialR (n : ℕ) (c ε : ℝ) : SqMat n := (distance n c ε)⁻¹ • (1 : SqMat n)

theorem distance_pos (hc : 0 < c) (he : 0 < ε) : 0 < distance n c ε := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  unfold distance
  positivity

theorem initialR_pos (hc : 0 < c) (he : 0 < ε) : (initialR n c ε).PosDef :=
  PosDef.one.smul (inv_pos.mpr (distance_pos hc he))

theorem initialR_inv (hc : 0 < c) (he : 0 < ε) :
    (initialR n c ε)⁻¹ = distance n c ε • (1 : SqMat n) := by
  apply inv_eq_right_inv
  rw [initialR, smul_mul_assoc, one_mul, smul_smul,
    inv_mul_cancel₀ (distance_pos hc he).ne', one_smul]

theorem identity_fro : fro (1 : SqMat n) = √n := by
  have h : fro (1 : SqMat n) ^ 2 = n := by
    rw [← trace_sq_eq_fro_sq (isHermitian_one : IsHermitian (1 : SqMat n))]
    simp
  rw [← h, Real.sqrt_sq (fro_pos PosDef.one).le]

theorem initial_potential (hc : 0 < c) (he : 0 < ε) :
    potential c (initialR n c ε) = ε := by
  have hd := distance_pos (n := n) hc he
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have h1 : ‖(1 : SqMat n)‖ = √n := identity_fro
  rw [potential, initialR, trace_smul, trace_one, smul_eq_mul, Fintype.card_fin,
    fro, norm_smul, h1, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  unfold distance
  field_simp

theorem initial_slack (hc : 0 < c) (he : 0 < ε) :
    ε - (initialR n c ε).trace = c * ε / (√n + c) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hs := Real.sqrt_pos.mpr hn
  have h1 : ‖(1 : SqMat n)‖ = √n := identity_fro
  have hp := initial_potential (n := n) hc he
  rw [potential] at hp
  rw [show ε - (initialR n c ε).trace = c * fro (initialR n c ε) by linarith,
    initialR, fro, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (distance_pos hc he)), h1, distance]
  field_simp
  nlinarith [Real.sq_sqrt hn.le]

theorem slack_bounds {R : SqMat n} (hc : 0 < c) (hR : R.PosDef)
    (h : potential c R ≤ ε) : 0 < ε - R.trace ∧ ε - R.trace < ε := by
  unfold potential at h
  exact ⟨by linarith [mul_pos hc (fro_pos hR)], sub_lt_self _ hR.trace_pos⟩

/-- A single correction consumes part of the reciprocal slack. -/
theorem correction_cost {x y F w : ℝ} (hx : 0 < x) (hy : 0 < y) (hw : 0 ≤ w)
    (hl : w * F^2 ≤ y - x) (heq : 0 < w → y = c * F) :
    w ≤ c^2 * (1/x - 1/y) := by
  have hxy : x ≤ y := by linarith [mul_nonneg hw (sq_nonneg F)]
  have he : w * y^2 = c^2 * (w * F^2) := by
    rcases hw.eq_or_lt with h | h
    · rw [← h]; ring
    · rw [heq h]; ring
  rw [div_sub_div _ _ hx.ne' hy.ne', ← mul_div_assoc, le_div_iff₀ (mul_pos hx hy)]
  calc
    _ ≤ w * y^2 := by rw [sq]; gcongr
    _ = _ := he
    _ ≤ _ := by simp only [one_mul, mul_one]; exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)

/-- Evaluate the telescoping bound with the exact initial slack. -/
theorem correction_sum {b W : ℝ} (hc : 0 < c) (he : 0 < ε)
    (hb : 0 < b) (hb' : b ≤ ε)
    (h : W ≤ c^2 * (1/(ε - (initialR n c ε).trace) - 1/b)) :
    W ≤ c * √n / ε := by
  rw [initial_slack hc he] at h
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  refine h.trans (le_trans ?_ (le_of_eq (show
      c^2 * (1/(c * ε / (√n + c)) - 1/ε) = c * √n / ε by field_simp; ring)))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (one_div_le_one_div_of_le hb hb') _)
    (sq_nonneg _)

end SubGaussian.Manuscript
