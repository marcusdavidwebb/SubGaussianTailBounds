import SingularValueBounds.LowerEntropy.Tests
import SingularValueBounds.Lower.Excess
import SingularValueBounds.Lower.Ratio
import SingularValueBounds.Lower.Profile
import SingularValueBounds.Lower.Higher
import SingularValueBounds.UnitLower.Denominator

/-! # Pointwise compression estimates in the original row normalization -/

namespace SingularValueBounds.LowerEntropy

open Matrix Finset KL SubGaussian.UnitLower
open scoped Matrix

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {R : Matrix ι ι ℝ} {K ρ : ℝ} {β : ι → ℝ} {O : Matrix.unitaryGroup ι ℝ}

def rotated (hR : R.PosDef) (X : Ω → ι → ℝ) (ω : Ω) :=
  star hR.isHermitian.eigenvectorUnitary.val *ᵥ X ω

def excessRatio (hR : R.PosDef) (X : Ω → ι → ℝ) (K : ℝ) (ω : Ω) :=
  shiftExcess hR X ω / (KL.frobenius R*K^2)

def secondary (p : ι → ℝ) (X : Ω → ι → ℝ) (ω : Ω) :=
  GaussianPower.form (fun i => (compressionMatrix p p ^ 2) i i) (X ω)

omit [Nonempty ι] in
lemma numerator_eq (hR : R.PosDef) (X : Ω → ι → ℝ) :
    numerator (normalizedSpectrum hR) (rotated hR X) = quadraticForm (lowerWeight R) X :=
  funext fun ω => (normalizedSpectrum_quadratic hR (X ω)).symm

omit [Nonempty ι] in
lemma observable_add (p : ι → ℝ) (X : Ω → ι → ℝ) (K ν : ℝ) (ω : Ω) :
    observable p X K ν ω = observable p X K 0 ω + ν*(numerator p X ω/K^2) := by
  simp only [observable, numerator, GaussianPower.form, add_mul, sum_add_distrib, zero_mul,
    add_zero, add_div, mul_assoc, ← mul_sum, mul_div_assoc]

omit [Nonempty ι] in
private lemma spectral_sum {O : Matrix.unitaryGroup ι ℝ} {d : ι → ℝ}
    (X : Ω → ι → ℝ) (ω : Ω)
    (hd : R = O.val * diagonal d * star O.val) (K : ℝ) :
    (∑ j, d j * ((∑ i, O.val i j ^ 2 * X ω i ^ 2)/K^2)) =
      GaussianPower.form (fun i => R i i) (X ω)/K^2 := by
  have h := SubGaussian.UnitLower.form_spectral X O d 0 ω
  rw [← hd, SubGaussian.UnitLower.form_eq, zero_add, zero_add] at h
  unfold GaussianPower.form
  rw [h]
  simp only [sum_div, mul_div_assoc]

private lemma ratio_bounds {T δ F V : ℝ} (hF : 0 < F) (hδ : 0 ≤ δ)
    (hV : 0 ≤ V) (he : T = δ + F*δ*V) :
    max 0 (T/δ-1) ≤ F*V := by
  apply max_le (mul_nonneg hF.le hV)
  rcases hδ.eq_or_lt with hd | hd
  · rw [← hd, div_zero]
    linarith only [mul_nonneg hF.le hV]
  rw [sub_le_iff_le_add, div_le_iff₀ hd]
  linarith only [he]

private lemma ratio_times {T δ : ℝ} (hδ : 0 ≤ δ) (hu : 0 ≤ T) :
    δ*max 0 (T/δ-1) ≤ T := by
  rw [mul_max_of_nonneg _ _ hδ, mul_zero]
  apply max_le hu
  rcases hδ.eq_or_lt with hd | hd
  · simpa [← hd] using hu
  rw [mul_sub, mul_div_cancel₀ _ hd.ne', mul_one]
  exact sub_le_self _ hδ

set_option maxHeartbeats 800000 in
theorem pointwise (hR : R.PosDef) (X : Ω → ι → ℝ) (hK : 0 < K)
    (hp : Compression (normalizedSpectrum hR) β O ρ) (ω : Ω) :
    let p := normalizedSpectrum hR
    let Y := rotated hR X
    let U := numerator p Y ω / K^2
    let V := observable p Y K 0 ω
    let S := secondary p Y ω / K^2
    let E := excessRatio hR X K ω
    E ≤ V + ρ*U ∧ ∀ H : ℝ, 0 < H →
      H*(E-max V H) ≤ U*S + ρ^2/4*U^2 := by
  intro p Y U V S E
  let F := KL.frobenius R
  let δ := lowerShift R hR (X ω)
  let Z := fun j => (∑ i, O.val i j ^ 2 * Y ω i ^ 2)/K^2
  have hF : 0 < F := frobenius_pos hR
  have hδ : 0 ≤ δ := lowerShift_nonneg hR _
  have hz (j) : 0 ≤ Z j := by unfold Z; positivity
  have hu : 0 ≤ numerator p Y ω := sum_nonneg fun _ _ => by positivity
  have hE : E = max 0 (numerator p Y ω / δ - 1) / (F*K^2) := by
    unfold p Y
    rw [numerator_eq]
    rfl
  have he : 0 ≤ E := by rw [hE]; exact div_nonneg (le_max_left _ _) (by positivity)
  have hc : F*δ*E ≤ U := by
    rw [hE]
    unfold U
    field_simp
    exact ratio_times hδ hu
  have hid (hh : F*δ*ρ < 1) : E ≤ ∑ j, β j/(1-F*δ*β j)*Z j := by
    have hβ (i) : F*δ*β i < 1 :=
      (mul_le_mul_of_nonneg_left (hp.le i) (by positivity : 0 ≤ F*δ)).trans_lt hh
    let A := ∑ j, β j/(1-F*δ*β j) * ∑ i, O.val i j ^ 2 * Y ω i ^ 2
    have ha : 0 ≤ A := sum_nonneg fun j _ => mul_nonneg
      (div_nonneg (hp.nonneg _) (sub_nonneg.mpr (hβ j).le)) (by positivity)
    have heq : numerator p Y ω = δ + F*δ*A :=
      normalized_lowerShift hR (X ω) hF.ne' (normalizedSpectrum_scale hR)
        hp.toNormalized.norm hp.spec hβ
    have hdiv : ∑ j, β j/(1-F*δ*β j)*Z j = A/K^2 := by
      unfold A Z
      rw [sum_div]
      exact sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
    rw [hdiv, hE]
    field_simp
    exact ratio_bounds hF hδ ha heq
  have hv : (∑ j, β j*Z j) = V := by
    simpa only [V, Z, p, Y, observable, zero_mul, add_zero] using spectral_sum Y ω hp.spec K
  have hs : (∑ j, β j^2*Z j) = S := by
    have hm : compressionMatrix p p ^ 2 =
        O.val * diagonal (fun j => β j^2) * star O.val := by
      rw [sq, show compressionMatrix p p = _ from hp.spec, unitary_conjugate_mul,
        diagonal_mul_diagonal]
      simp only [sq]
    exact spectral_sum Y ω hm K
  have h := compression_excess hp.nonneg hz hp.b_nonneg hp.le (div_nonneg hu (sq_nonneg K))
    he (mul_nonneg hF.le hδ) hc hid
  dsimp only at h
  rw [hv,hs] at h
  refine ⟨h.1,fun H h₀ => ?_⟩
  let f := max 0 (E-max V H)
  have hf : f*(f+H-ρ*U) ≤ U*S := (h.2 H).2
  linarith only [hf, sq_nonneg (f-ρ*U/2),
    mul_le_mul_of_nonneg_left (show E-max V H ≤ f from le_max_right _ _) h₀.le]

end
end SingularValueBounds.LowerEntropy
