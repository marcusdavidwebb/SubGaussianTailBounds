import SingularValueBounds.Optimality.Column
import SingularValueBounds.Optimality.Moment
import SingularValueBounds.Optimality.Scalar
import SingularValueBounds.Optimality.Statement

/-! A single fixed proxy parameter suffices for the uniform upper obstruction. -/
open MeasureTheory Real
namespace SubGaussian.Optimality
universe u

theorem generalUpperAt (α β γ δ : ℝ) (hδ : δ ≤ 1.11) :
    ¬ TailBoundAt.{u} 3.57 α β γ δ := by
  intro h
  let L := log (exp 1 * 3.57)
  have hL : L ≤ 2.273 := by
    unfold L
    rw [log_mul (exp_pos _).ne' (by norm_num), log_exp]
    linarith [log_proxy]
  have hs : δ * 3.57 * √L ≤ 5.9745 := by
    calc
      _ ≤ 1.11 * 3.57 * √2.273 := by gcongr
      _ ≤ _ := by
        apply le_of_sq_le_sq _ (by norm_num)
        rw [mul_pow, sq_sqrt (by norm_num)]
        norm_num
  let C := max 0 (3.57 + γ * 3.57 * L)
  obtain ⟨m, hm, hfail⟩ := moment_obstruction.{u} C (le_max_left _ _)
  obtain ⟨Ω, _, _, _, μ, _, R, hR, hsupp, _, hmoment, tails⟩ :=
    sparse_column (by norm_num) general_mgf h m hm
  apply hfail μ R hR hsupp (hmoment 0.00001)
  intro t ht
  refine le_trans (measureReal_mono ?_) (tails t ht).2
  intro ω hω
  change √m + 3.57 + γ * 3.57 * L + δ * 3.57 * √L * t ≤ R ω
  have hC : 3.57 + γ * 3.57 * L ≤ C := le_max_right _ _
  exact le_trans (by linarith only [hC, mul_le_mul_of_nonneg_right hs ht])
    (show √m + C + 5.9745 * t ≤ R ω from hω)

theorem generalUpper : GeneralUpperObstruction.{u} := by
  intro α β γ δ hδ h
  exact generalUpperAt α β γ δ hδ (h 3.57 (by norm_num))

end SubGaussian.Optimality
