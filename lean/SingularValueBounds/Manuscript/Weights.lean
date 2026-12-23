import SingularValueBounds.Manuscript.Quadratic

/-! # §3.3. Spectral estimates for the comparison form

Throughout this section `S` denotes the resolvent at s. The shifts are
nonnegative and deterministic.
-/

open Matrix MeasureTheory ProbabilityTheory NLAlib Real

noncomputable section
namespace SubGaussian.Manuscript

variable {n : ℕ} {R : SqMat n} {s : ℝ}

/-- Matrix B of the quadratic form qₛ Vₛ. -/
def VMatrix (R : SqMat n) (s : ℝ) : SqMat n :=
  (1 / fro R + s / 2) • (resolvent R s + (fro R)⁻¹ • (resolvent R s ^ 2))

theorem VMatrix_form (R : SqMat n) (s : ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (VMatrix R s *ᵥ v) = (1 / fro R + s / 2) * V R s v := by
  simp only [VMatrix, smul_mulVec, add_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, V, div_eq_inv_mul]

private theorem basisDiag_scale_add (Q : unitary (SqMat n)) (d : Fin n → ℝ) (b : ℝ) :
    basisDiag Q d + b • (basisDiag Q d ^ 2) =
      basisDiag Q (fun i => d i + b * d i ^ 2) := by
  rw [basisDiag_sq]
  unfold basisDiag
  rw [← map_smul, ← map_add, ← diagonal_smul, diagonal_add]
  rfl

private theorem diagonal_le_fro (Q : unitary (SqMat n)) (d : Fin n → ℝ) (i : Fin n) :
    d i ≤ fro (basisDiag Q d) := by
  rw [fro_eq_frobNorm]
  refine le_trans ?_ (specNorm_le_frobNorm _)
  rw [basisDiag_specNorm]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i)

/-- Scalar estimates in the common eigenbasis. -/
private theorem shifted_entry {r f : ℝ} (hr : 0 < r) (hf : r ≤ f) (hs : 0 ≤ s) :
    let u := (r⁻¹ + s)⁻¹
    0 < u ∧ u ≤ r ∧ u + s * u ^ 2 ≤ r ∧ (1 / f + s / 2) * u ≤ 1 := by
  have hd : 0 < r⁻¹ + s := by positivity
  have hu : 0 < (r⁻¹ + s)⁻¹ := by positivity
  have hu' : (r⁻¹ + s)⁻¹ ≤ r := by
    rw [inv_le_iff_one_le_mul₀' hd, add_mul, inv_mul_cancel₀ hr.ne']
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨hu,hu',?_,?_⟩
  · calc
      _ ≤ (r⁻¹ + s)⁻¹ + s * (r * (r⁻¹ + s)⁻¹) := by
        rw [sq]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu' hu.le) hs)
      _ = r := by
        rw [← mul_assoc, ← one_add_mul, show 1 + s * r = r * (r⁻¹ + s) by
          rw [mul_add, mul_inv_cancel₀ hr.ne', mul_comm r s]]
        exact mul_inv_cancel_right₀ hd.ne' _
  · rw [mul_inv_le_iff₀ hd, one_mul, one_div]
    exact add_le_add (inv_anti₀ hr hf)
      (by linarith)

variable [NeZero n]

/-- §3.3 bounds before applying the quadratic MGF. The two matrix inequalities
are expressed by positivity of the corresponding differences. -/
theorem VMatrix_bounds (hR : R.PosDef) (hs : 0 ≤ s) :
    let B := VMatrix R s
    let S := resolvent R s
    let q := 1 / fro R + s / 2
    B.PosSemidef ∧ ((2 : ℝ) • (1 : SqMat n) - B).PosSemidef ∧
    specNorm B ≤ 2 ∧ fro B ^ 2 ≤ (2 * q) ^ 2 * fro S ^ 2 ∧
    (R - (S + s • (S ^ 2))).PosSemidef ∧ fro S ^ 2 ≤ fro R ^ 2 := by
  let Q := hR.isHermitian.eigenvectorUnitary
  let d := hR.isHermitian.eigenvalues
  let u (i) := ((d i)⁻¹ + s)⁻¹
  let q := 1 / fro R + s / 2
  let b (i) := q * (u i + (fro R)⁻¹ * u i ^ 2)
  have hF := fro_pos hR
  have hq : 0 < q := by unfold q; positivity
  have hd : ∀ i, 0 < d i := hR.eigenvalues_pos
  have hD : R = basisDiag Q d := basisDiag_spectral hR.isHermitian
  have hS : resolvent R s = basisDiag Q u := by
    rw [hD, resolvent_basisDiag Q hd hs]
  have hB : VMatrix R s = basisDiag Q b := by
    rw [VMatrix, hS, basisDiag_scale_add]
    unfold basisDiag
    rw [← map_smul, ← diagonal_smul]
    rfl
  have hdF (i) := (diagonal_le_fro Q d i).trans_eq (congrArg fro hD.symm)
  have hu (i) := shifted_entry (hd i) (hdF i) hs
  have hpos (i) : 0 < b i := by
    have hi : 0 < u i := (hu i).1
    unfold b
    positivity
  have hle (i) : b i ≤ 2 * q * u i := by
    have hb : (fro R)⁻¹ * u i ^ 2 ≤ u i := by
      rw [inv_mul_le_iff₀ hF, sq]
      exact mul_le_mul_of_nonneg_right ((hu i).2.1.trans (hdF i)) (hu i).1.le
    unfold b
    linarith [mul_le_mul_of_nonneg_left hb hq.le]
  have hb (i) : b i ≤ 2 := (hle i).trans (by
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by norm_num) (hu i).2.2.2)
  dsimp only
  rw [hB, hS]
  refine ⟨(basisDiag_posDef.mpr hpos).posSemidef, ?_, ?_, ?_, ?_, ?_⟩
  · have htwo : (2 : ℝ) • (1 : SqMat n) = basisDiag Q (fun _ => 2) := by
      rw [basisDiag, show diagonal (fun _ : Fin n => (2 : ℝ)) = (2 : ℝ) • (1 : SqMat n) by
        rw [← diagonal_one, ← diagonal_smul]; congr 1; funext i; simp, map_smul, map_one]
    rw [htwo]
    exact basisDiag_sub_psd hb
  · rw [basisDiag_specNorm]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
      fun i => by rw [Real.norm_of_nonneg (hpos i).le]; exact hb i
  · rw [basisDiag_fro_sq_all, basisDiag_fro_sq_all, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hpos i).le (hle i) 2
  · rw [basisDiag_scale_add, hD]
    exact basisDiag_sub_psd fun i => (hu i).2.2.1
  · rw [hD, basisDiag_fro_sq_all, basisDiag_fro_sq_all]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hu i).1.le (hu i).2.1 2

/-- The trace term has coefficient one. The correction from the quadratic
term is absorbed using 2qₛ = 2/F + s and S + sS² ⪯ R. -/
theorem V_trace_bound (hR : R.PosDef) (hs : 0 ≤ s) :
    (VMatrix R s).trace + fro (VMatrix R s) ^ 2 / 2 ≤
      (1 / fro R + s / 2) * (R.trace + 3 * fro R) := by
  obtain ⟨_, _, _, hB, hS, hf⟩ := VMatrix_bounds hR hs
  have htr := hS.trace_nonneg
  have hF := fro_pos hR
  let S := resolvent R s
  let q := 1 / fro R + s / 2
  have hq : 0 < q := by unfold q; positivity
  have hsq := trace_sq_eq_fro_sq (resolvent_posDef hR hs).isHermitian
  rw [trace_sub, trace_add, trace_smul, smul_eq_mul, hsq, sub_nonneg] at htr
  calc
    _ ≤ (VMatrix R s).trace + (2 * q) ^ 2 * fro S ^ 2 / 2 := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hB (by norm_num))
    _ = q * ((S.trace + s * fro S ^ 2) + 3 * (fro S ^ 2 / fro R)) := by
      rw [VMatrix, trace_smul, trace_add, trace_smul, hsq, smul_eq_mul, smul_eq_mul]
      unfold S q
      ring
    _ ≤ q * (R.trace + 3 * (fro R ^ 2 / fro R)) := by
      apply mul_le_mul_of_nonneg_left _ hq.le
      apply add_le_add htr
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hF.le) (by norm_num)
    _ = _ := by rw [sq (fro R), mul_div_cancel_right₀ _ hF.ne']

private theorem sixth_estimate {K D m x : ℝ} (hK : 0 < K) (hm : m ≤ 2) :
    let t := 1 / (6 * K ^ 2)
    2 * t * K ^ 2 * m < 1 ∧
    t * K ^ 2 * D + t ^ 2 * K ^ 4 * x ^ 2 / (1 - 2 * t * K ^ 2 * m)
      ≤ (D + x ^ 2 / 2) / 6 := by
  dsimp only
  have ht : 1 / (6 * K ^ 2) * K ^ 2 = 1 / 6 := by field_simp
  have ht' : (1 / (6 * K ^ 2)) ^ 2 * K ^ 4 = 1 / 36 := by
    rw [show K ^ 4 = (K ^ 2) ^ 2 by ring, ← mul_pow, ht]
    norm_num
  rw [mul_assoc 2 _ (K ^ 2), ht, ht']
  have hden : 1 / 3 ≤ 1 - 2 * (1 / 6) * m := by linarith
  refine ⟨by linarith, ?_⟩
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 1 / 36 * x ^ 2 by positivity)
    (show (0 : ℝ) < 1 / 3 by norm_num) hden
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : Ω → Fin n → ℝ} {K C₀ L ε : ℝ}

/-- §3.3, first inequality in (V-mgf), retaining the factor qₛ F. -/
theorem V_log_mgf (hR : R.PosDef) (hK : 0 < K)
    (ha : IsSubgaussianVector a ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hε : potential (C₀ * L) R ≤ ε) (hs : 0 ≤ s) :
    let q := 1 / fro R + s / 2
    let X := fun ω => exp (q * (V R s (a ω) - K ^ 2 * ε) / (6 * K ^ 2))
    Integrable X μ ∧ 0 < (∫ ω, X ω ∂μ) ∧
    log (∫ ω, X ω ∂μ) ≤ q * fro R * (3 - C₀ * L) / 6 := by
  let q := 1 / fro R + s / 2
  let t := 1 / (6 * K ^ 2)
  let B := VMatrix R s
  have hF := fro_pos hR
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨hB,_,hm,_⟩ := VMatrix_bounds hR hs
  obtain ⟨ht, hbound⟩ := sixth_estimate (D := B.trace) (x := fro B) hK hm
  obtain ⟨hi,hmgf⟩ := quadratic_mgf ha hB (by positivity) ht
  let Z (ω) := exp (t * (a ω ⬝ᵥ (B *ᵥ a ω)))
  have hZ : 0 < ∫ ω, Z ω ∂μ := mgf_pos hi
  have he (v : Fin n → ℝ) :
      exp (q * (V R s v - K ^ 2 * ε) / (6 * K ^ 2)) =
      exp (-(q * ε) / 6) * exp (t * (v ⬝ᵥ (B *ᵥ v))) := by
    unfold B
    rw [← exp_add, VMatrix_form]
    unfold t q
    congr 1
    field_simp
    ring
  dsimp only
  unfold q at he
  simp_rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine ⟨mul_pos (exp_pos _) hZ, ?_⟩
  rw [log_mul (exp_pos _).ne' hZ.ne', log_exp]
  have hb := hmgf.trans hbound
  have htr : B.trace + fro B ^ 2 / 2 ≤ q * (R.trace + 3 * fro R) := V_trace_bound hR hs
  unfold potential at hε
  change -(q * ε) / 6 + log (∫ ω, Z ω ∂μ) ≤ q * fro R * (3 - C₀ * L) / 6
  change log (∫ ω, Z ω ∂μ) ≤ (B.trace + fro B ^ 2 / 2) / 6 at hb
  linarith only [htr, hb, mul_le_mul_of_nonneg_left hε hq.le]

/-- §3.3, (V-mgf) in exponential form for deterministic s ≥ 0. -/
theorem V_mgf (hR : R.PosDef) (hK : 0 < K)
    (ha : IsSubgaussianVector a ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hc : 3 ≤ C₀ * L) (hε : potential (C₀ * L) R ≤ ε) (hs : 0 ≤ s) :
    Integrable (fun ω => exp ((1 / fro R + s / 2) * (V R s (a ω) - K ^ 2 * ε) / (6 * K ^ 2))) μ ∧
    (∫ ω, exp ((1 / fro R + s / 2) * (V R s (a ω) - K ^ 2 * ε) / (6 * K ^ 2)) ∂μ)
      ≤ exp ((3 - C₀ * L) / 6) := by
  obtain ⟨hi,hpos,hb⟩ := V_log_mgf hR hK ha hε hs
  refine ⟨hi, (Real.log_le_iff_le_exp hpos).mp (hb.trans ?_)⟩
  have hF := fro_pos hR
  have hq : 1 ≤ (1 / fro R + s / 2) * fro R := by
    rw [add_mul, one_div, inv_mul_cancel₀ hF.ne']
    exact le_add_of_nonneg_right (by positivity)
  linarith [mul_le_mul_of_nonpos_right hq (sub_nonpos.mpr hc)]

end SubGaussian.Manuscript
