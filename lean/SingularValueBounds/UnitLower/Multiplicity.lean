import SingularValueBounds.KL.Transfer
import SingularValueBounds.Lower.Normalization

/-! # Repetition of the leading resolvent eigenvalue before the first n rows -/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL Matrix Finset
open scoped Matrix

variable {Ω : Type*} {m n : ℕ} [NeZero n]

def Multiplicity {ι : Type*} (p : ι → ℝ) (j : ℕ) : Prop :=
  ∃ I : Finset ι, I.card = j ∧ ∃ w, (∀ i, p i ≤ w) ∧ (∀ i ∈ I, p i = w)

lemma multiplicity_one (p : Fin n → ℝ) : Multiplicity p 1 := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ p univ_nonempty
  exact ⟨{i}, card_singleton _, p i, fun j => hi _ (mem_univ j),
    fun j hj => by rw [mem_singleton.mp hj]⟩

private lemma gram_multiplicity {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {a : ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    (he : R⁻¹ = Bᴴ * B + a • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Multiplicity (normalizedSpectrum hR) (max 1 (n-m)) := by
  classical
  by_cases hj : n-m ≤ 1
  · rw [max_eq_left hj]; exact multiplicity_one _
  rw [max_eq_right (by omega)]
  let r := hR.isHermitian.eigenvalues
  let d := fun i => (r i)⁻¹ - a
  let U := hR.isHermitian.eigenvectorUnitary
  have hd : diagonal d = star U.val * (Bᴴ * B) * U.val := by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M⁻¹)
      (real_spectral_decomposition hR.isHermitian)
    change R⁻¹ = (U.val * diagonal r * star U.val)⁻¹ at h1
    rw [unitary_conjugate_inverse, positive_diagonal_inverse r hR.eigenvalues_pos, he] at h1
    have h2 : Bᴴ * B = U.val * diagonal d * star U.val := by
      have h₃ : diagonal d = diagonal (fun i => (r i)⁻¹) - a • 1 := by
        ext i j
        by_cases h : i=j <;> simp [diagonal, d, h]
      rw [h₃, Matrix.mul_sub, Matrix.sub_mul, unitary_conjugate_scalar, ← h1, add_sub_cancel_right]
    rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, U.2.1, mul_one,
      ← Matrix.mul_assoc, U.2.1, one_mul]
  have hr : (diagonal d).rank ≤ m := by
    rw [hd]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
      ((rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin m))))
  have hp : ∀ i, 0 ≤ d i := by
    have hpos : (diagonal d).PosSemidef := by
      rw [hd]
      exact (posSemidef_conjTranspose_mul_self B).conjTranspose_mul_mul_same U.val
    exact fun i => by simpa using (hpos.diag_nonneg (i := i))
  let J := univ.filter (fun i => d i = 0)
  have hj' : n-m ≤ J.card := by
    rw [rank_diagonal, Fintype.card_subtype] at hr
    have hc := card_filter_add_card_filter_not (s := univ) (fun i => d i = 0)
    simp only [card_univ, Fintype.card_fin] at hc
    simp only [ne_eq] at hr
    unfold J
    omega
  obtain ⟨I, hI, hc⟩ := exists_subset_card_eq hj'
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < I.card by omega)
  have hzero (j : Fin n) (hj : j ∈ I) : (r j)⁻¹ = a :=
    sub_eq_zero.mp (mem_filter.mp (hI hj)).2
  have hpos (j : Fin n) : 0 < r j := hR.eigenvalues_pos _
  refine ⟨I, hc, normalizedSpectrum hR i, fun j => ?_, fun j hj => ?_⟩
  · have hle : (r i)⁻¹ ≤ (r j)⁻¹ := by rw [hzero i hi]; exact sub_nonneg.mp (hp j)
    exact div_le_div_of_nonneg_right
      ((inv_le_inv₀ (hpos i) (hpos j)).mp hle) (frobenius_nonneg _)
  · have h' : r j = r i := inv_injective ((hzero j hj).trans (hzero i hi).symm)
    exact congrArg (fun t => t/KL.frobenius R) h'

theorem row_multiplicity (c : CorrectionRule (Fin n)) (u : ℝ) (hu : 0 < u)
    (X : Fin m → Ω → Fin n → ℝ) (i : ℕ) (ω : Ω) :
    let R := c.prepared (rowProcess c false (scalarResolvent u hu) X i ω).1
    Multiplicity (normalizedSpectrum R.2) (max 1 (n-i)) := by
  intro R
  let q := rowProcess c false (scalarResolvent u hu) X i ω
  let B : Matrix (Fin i) (Fin n) ℝ := fun j => spectralRow X j ω
  have hg : q.gram = Bᴴ * B := by
    unfold q rowProcess
    rw [ c.process_gram, ← Fin.sum_univ_eq_sum_range]
    ext j k
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
    simp only [Matrix.sum_apply, vecMulVec_apply]
    exact sum_congr rfl fun _ _ => rfl
  have hi := c.process_inverse false (scalarResolvent u hu) (fun j => spectralRow X j ω) i
  have hq : q.R⁻¹ = u • 1 + q.gram + (q.outward-q.shifts) • 1 := by
    simpa only [q, rowProcess, Bool.false_eq_true, if_false, scalarResolvent_inv] using hi
  apply gram_multiplicity R.2 (a := u + (q.outward-q.shifts) + c.amount q.1) B
  change (c.prepared q.1).1⁻¹ = _
  rw [c.prepared_inv, show q.1.val⁻¹ = _ from hq, hg, add_smul, add_smul]
  abel

end SubGaussian.UnitLower
