import SingularValueBounds.Lower.Budget
import SingularValueBounds.KL.Transfer

/-! # Recovering the last reciprocal trace at the spectral edge -/
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix
namespace SingularValueBounds.KL
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inverse_trace_gap {R : Matrix ι ι ℝ} (hR : R.PosDef)
    {y : ℝ} (hy : y < 1 / R.trace) : (R⁻¹ - y • (1 : Matrix ι ι ℝ)).PosDef := by
  let U := hR.isHermitian.eigenvectorUnitary
  let r := hR.isHermitian.eigenvalues
  have hinv := congrArg (fun B : Matrix ι ι ℝ => B⁻¹) (real_spectral_decomposition hR.isHermitian)
  change R⁻¹ = (U.val * diagonal r * star U.val)⁻¹ at hinv
  rw [unitary_conjugate_inverse, positive_diagonal_inverse _ hR.eigenvalues_pos] at hinv
  have hd : R⁻¹ - y • (1 : Matrix ι ι ℝ) =
      U.val * diagonal (fun i => (r i)⁻¹ - y) * star U.val := by
    have e : diagonal (fun i => (r i)⁻¹ - y) =
        diagonal (fun i => (r i)⁻¹) - y • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases h : i = j <;> simp [diagonal, h]
    rw [e, Matrix.mul_sub, Matrix.sub_mul, unitary_conjugate_scalar, hinv]
  rw [hd, unitary_conjugate_posDef_iff]
  apply Matrix.PosDef.diagonal
  intro i
  have hl : r i ≤ R.trace := by
    rw [real_spectral_trace hR.isHermitian]
    exact Finset.single_le_sum (fun j _ => (hR.eigenvalues_pos j).le) (Finset.mem_univ i)
  rw [← one_div]
  exact sub_pos.mpr (hy.trans_le (one_div_le_one_div_of_le (hR.eigenvalues_pos i) hl))

variable {Ω : Type*} {m n : ℕ} [NeZero n]

/-- A non-strict conclusion suffices even if the extremal eigenvalue
is the only one. Using arbitrary smaller gaps retains that endpoint. -/
lemma rowProcess_lower_gap (c : CorrectionRule (Fin n)) (u : ℝ) (hu : 0 < u)
    (X : Fin m → Ω → Fin n → ℝ) (ω : Ω) :
    let q := rowProcess c false (scalarResolvent u hu) X m ω
    q.shifts - (u + q.outward - 1/q.R.trace) ≤ smallestSingularValue (rowMatrix X ω)^2 := by
  intro q
  by_contra! h
  let y := smallestSingularValue (rowMatrix X ω)^2 + u + q.outward - q.shifts
  have hy : y < 1/q.R.trace := by dsimp only [y]; linarith
  have hgap := inverse_trace_gap q.positive hy
  have he : q.R⁻¹ = u • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (rowMatrix X ω)ᴴ * rowMatrix X ω + (q.outward - q.shifts) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hi := c.process_inverse false (scalarResolvent u hu) (fun i => spectralRow X i ω) m
    have hg : q.gram = (rowMatrix X ω)ᴴ * rowMatrix X ω := rowProcess_gram c false _ X ω
    rw [← hg]
    simpa only [q, rowProcess, Bool.false_eq_true, if_false, scalarResolvent_inv] using hi
  rw [he] at hgap
  have hh := smallestSingularValue_sq_gt (rowMatrix X ω) (a := u + q.outward - q.shifts - y)
    (by
      convert hgap using 1
      simp only [sub_smul, add_smul, neg_smul, one_smul]
      abel)
  dsimp only [y] at hh
  linarith

namespace LowerProfile

def budget {N : ℝ} (k : LowerProfile N) (a : ℝ) (n : ℕ) :=
  a * ((n:ℝ) - 1) + 2 * ∫ s in (1:ℝ)..N, k.height s

theorem lower_gap (k : LowerProfile (Real.sqrt (Fintype.card (Fin n))))
    {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hu' : u = a * n / b)
    (X : Fin m → Ω → Fin n → ℝ) (ω : Ω) :
    let c := (k.barrier ha.le hb).rule
    (rowProcess c false (scalarResolvent u hu) X m ω).shifts - k.budget a n / b ≤
      smallestSingularValue (rowMatrix X ω)^2 := by
  intro c
  apply le_trans _ (rowProcess_lower_gap c u hu X ω)
  apply sub_le_sub_left
  have h := k.process_budget ha hb hu (by rw [Fintype.card_fin, hu'])
    (fun i => spectralRow X i ω) m
  simpa only [budget, rowProcess, c, Fintype.card_fin] using h

end LowerProfile
end
end SingularValueBounds.KL
