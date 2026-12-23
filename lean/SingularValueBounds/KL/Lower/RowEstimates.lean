import SingularValueBounds.KL.Lower.Comparison
import SingularValueBounds.KL.Lower.Moments

/-! # The normalized squared resolvent is a positive semidefinite weight of trace one. -/
open scoped Matrix
namespace SingularValueBounds.KL
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem lowerWeight_posSemidef {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    (lowerWeight R).PosSemidef := by
  have hsq : (R^2).PosSemidef := by
    simpa only [hR.isHermitian.eq,pow_two] using Matrix.posSemidef_conjTranspose_mul_self R
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change ((Matrix.trace (R^2))⁻¹ • R^2)ᴴ=(Matrix.trace (R^2))⁻¹ • R^2
    simp only [Matrix.conjTranspose_smul,star_trivial,hsq.isHermitian.eq]
  · intro x
    simpa only [lowerWeight,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr (trace_square_pos hR).le) (hsq.dotProduct_mulVec_nonneg x)

theorem lowerWeight_trace_one {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    Matrix.trace (lowerWeight R)=1 := by
  rw [lowerWeight,Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ (trace_square_pos hR).ne']

end SingularValueBounds.KL
