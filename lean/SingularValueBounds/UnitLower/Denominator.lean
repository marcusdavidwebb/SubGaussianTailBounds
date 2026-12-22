import SingularValueBounds.UnitLower.Weights
import SingularValueBounds.UnitLower.Forms

/-!
# The denominator retaining the compression

The correction uses one iteration of the comparison with the largest
compressed eigenvalue. The separate large-shift case never divides by a
spectral gap and includes equality.
-/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL Matrix Finset MeasureTheory

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p β : ι → ℝ}
  {O : Matrix.unitaryGroup ι ℝ} {b : ℝ}

def corrected (b u d y : ℝ) : ℝ := d - b*u*y/d

lemma corrected_bounds {u d y : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hy : 0 < y) (h : y+b*u ≤ d) :
    0 < corrected b u d y ∧ corrected b u d y ≤ d ∧
    corrected b u d y ^ 2 ≤ d^2 - 7/4*b*u*y := by
  have hd : 0 < d := (add_pos_of_pos_of_nonneg hy (mul_nonneg hb hu)).trans_le h
  have hq : 0 ≤ b*u*y/d := by positivity
  have hl : b*u*y/d ≤ d/4 := by
    rw [div_le_iff₀ hd]
    linarith only [sq_nonneg (y-b*u), pow_le_pow_left₀ (by positivity) h 2]
  unfold corrected
  have he : b*u*y/d*d = b*u*y := div_mul_cancel₀ _ hd.ne'
  refine ⟨by linarith, sub_le_self _ hq, ?_⟩
  linarith only [he, mul_le_mul_of_nonneg_left hl hq]

omit [DecidableEq ι] in
private lemma ratio {z : ι → ℝ} {u d y f δ : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hy : 0 < y) (h : y+b*u ≤ d) (hδ : 0 ≤ δ)
    (hn : ∀ i, 0 ≤ β i) (hm : ∀ i, β i ≤ b) (hz : ∀ i, 0 ≤ z i)
    (hd : d = f + ∑ i, β i*z i + b*u)
    (he : y = f + ∑ i, (β i-b⁻¹*β i^2)*z i)
    (hid : (∀ i, δ * β i < 1) → u = δ*f + δ * ∑ i, β i/(1-δ*β i)*z i) :
    u ≤ δ * corrected b u d y := by
  have hd₀ : 0 < d := (add_pos_of_pos_of_nonneg hy (mul_nonneg hb hu)).trans_le h
  by_cases hlarge : 1 ≤ δ*b
  · have hq : b*u*y/d ≤ y := by
      rw [div_le_iff₀ hd₀]
      linarith only [mul_le_mul_of_nonneg_right h hy.le, sq_nonneg y]
    unfold corrected
    linarith only [mul_le_mul_of_nonneg_left (show b*u ≤ d-b*u*y/d by linarith) hδ,
      mul_le_mul_of_nonneg_right hlarge hu]
  have hsmall (i : ι) : δ * β i < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hm i) hδ) (lt_of_not_ge hlarge)
  have hsum : ∑ i, (1-δ*b)*(β i/(1-δ*β i)*z i) ≤
      ∑ i, (β i*z i - δ*b*((β i-b⁻¹*β i^2)*z i)) := by
    refine sum_le_sum fun i _ => ?_
    rcases hb.eq_or_lt with hb | hb
    · have hi : β i = 0 := le_antisymm ((hm i).trans_eq hb.symm) (hn i)
      simp [hi]
    have hi := hn i
    have hz' := hz i
    have hden := sub_pos.mpr (hsmall i)
    field_simp
    linarith only [mul_nonneg (show 0 ≤ δ^2*β i^2*z i by positivity)
      (sub_nonneg.mpr (hm i))]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum] at hsum
  have hbound : u ≤ δ*d-δ^2*b*y := by
    rw [hd, he]
    linarith only [hid hsmall, congrArg (fun a => δ*b*a) (hid hsmall),
      mul_le_mul_of_nonneg_left hsum hδ]
  have h0 : u/d ≤ δ := (div_le_iff₀ hd₀).mpr
    (by linarith only [hbound, show 0 ≤ δ^2*b*y by positivity])
  rw [corrected, show b*u*y/d = b*y*(u/d) by ring]
  linarith only [hbound, mul_le_mul_of_nonneg_left h0 (show 0 ≤ δ*b*y by positivity)]

variable {Ω : Type*} {X : Ω → ι → ℝ}

lemma form_spectral (X : Ω → ι → ℝ) (O : Matrix.unitaryGroup ι ℝ) (c : ι → ℝ)
    (f : ℝ) (ω : Ω) :
    form X (O.val * diagonal c * star O.val) f ω =
      f + ∑ j, c j * ∑ i, O.val i j ^ 2 * X ω i ^ 2 := by
  rw [form_eq]
  have hentry (i : ι) : (O.val * diagonal c * star O.val) i i =
      ∑ j, O.val i j * c j * O.val i j := by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, Matrix.star_eq_conjTranspose, conjTranspose_apply, star_trivial]
  simp only [hentry, sum_mul, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

lemma form_numerator (X : Ω → ι → ℝ) (p : ι → ℝ) (ω : Ω) :
    form X (numerator p) 0 ω = ∑ i, p i^2 * X ω i^2 := by
  simp [form_eq, numerator]

lemma form_main (X : Ω → ι → ℝ) (p : ι → ℝ) (f b : ℝ) (ω : Ω) :
    form X (mainWeight p b) f ω = form X (compressionMatrix p p) f ω +
      b * form X (numerator p) 0 ω := by
  simp only [form_eq, mainWeight, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    numerator, diagonal_apply_eq, smul_eq_mul, add_mul, sum_add_distrib, zero_add,
    mul_sum, ← add_assoc, mul_assoc, sq]

lemma form_excess (X : Ω → ι → ℝ) (p : ι → ℝ) (f b : ℝ) (ω : Ω) :
    form X (excess p b) 0 ω = form X (mainWeight p b) f ω - form X (remainder p b) f ω := by
  simp only [form_eq, excess, Matrix.sub_apply, sub_mul, sum_sub_distrib, zero_add,
    add_sub_add_left_eq_sub]

namespace Compression

theorem dominates (h : Compression p β O b) (X : Ω → ι → ℝ) (f : ℝ) (ω : Ω) :
    form X (remainder p b) f ω + b * form X (numerator p) 0 ω ≤
      form X (mainWeight p b) f ω := by
  rw [form_main, h.remainder_spec, h.spec, form_spectral, form_spectral]
  exact add_le_add_left (add_le_add_right (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h.remainder_range i).2 (by positivity)) _) _

theorem comparison (h : Compression p β O b) {F Δ : ℝ} (hF : 0 < F) (hΔ : 0 ≤ Δ)
    (X : Ω → ι → ℝ) (ω : Ω)
    (hid : (∀ i, F*Δ*β i < 1) → (∑ i, p i^2 * X ω i^2) =
      Δ + F*Δ * ∑ j, β j/(1-F*Δ*β j) * ∑ i, O.val i j^2 * X ω i^2) :
    form X (numerator p) 0 ω ≤ F*Δ * corrected b (form X (numerator p) 0 ω)
      (form X (mainWeight p b) F⁻¹ ω) (form X (remainder p b) F⁻¹ ω) := by
  refine ratio (f := F⁻¹) (z := fun j => ∑ i, O.val i j^2 * X ω i^2)
    h.b_nonneg (form_nonneg X (numerator_psd p) 0 ω)
    ((inv_pos.mpr hF).trans_le (form_nonneg X h.remainder_psd _ ω))
    (h.dominates X _ ω) (mul_nonneg hF.le hΔ) h.nonneg h.le (fun _ => by positivity)
    ?_ ?_ ?_
  · rw [form_main, h.spec, form_spectral]
  · rw [h.remainder_spec, form_spectral]
  · intro ht
    rw [form_numerator, hid ht, show F*Δ*F⁻¹ = Δ by field_simp]

end Compression
end
end SubGaussian.UnitLower
