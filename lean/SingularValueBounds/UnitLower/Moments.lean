import SingularValueBounds.UnitLower.Large
import SingularValueBounds.UnitLower.Eighth

/-! # The mixed and second moments of a row -/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL MeasureTheory Matrix Finset

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ}
  {p β : ι → ℝ} {O : Matrix.unitaryGroup ι ℝ} {b f x : ℝ}

structure Moments (μ : Measure Ω) (U D Y : Ω → ℝ) (s x u L b ρ : ℝ) : Prop
    extends Row μ U D Y b where
  shape : Shape s x u L b
  rho : s ≤ ρ
  mean : (∫ ω, U ω ∂μ) = 1
  second : (∫ ω, U ω^2 ∂μ) ≤ 1+2*x^2
  direct : (∫ ω, U ω * D ω ∂μ) ≤ ρ+b+mixedCost x b
  mixed : (∫ ω, U ω * denom U D Y b ω ∂μ) ≤
    ρ+halfRoot*(retained x - imbalance x^2) + 1.1*retained x/ρ
  uniform : (∫ ω, U ω * denom U D Y b ω ∂μ) ≤
    ρ+min s (2*halfRoot) - slack (imbalance x)
  large : 20 ≤ ρ → (∫ ω, U ω * denom U D Y b ω ∂μ) ≤
    ρ+(0.315+12/ρ)-slack (imbalance x)
  second_short : (∫ ω, denom U D Y b ω ^ 2 ∂μ) ≤
    (ρ+halfRoot*retained x+0.6*retained x/ρ)^2
  second_uniform : (∫ ω, denom U D Y b ω ^ 2 ∂μ) ≤ (ρ+min s (2*halfRoot))^2
  second_large : (∫ ω, denom U D Y b ω ^ 2 ∂μ) ≤ (ρ+0.315+12/ρ)^2

namespace Compression

variable (h : Compression p β O b) (hsg : SubGaussianMGF μ X 1) (hiso : CentredIsotropic μ X)
  (hf : 0 < f) (hx : 0 ≤ x) (hx' : x^2 = ∑ i, p i^4)

private lemma frob_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {z : ℝ}
    (hz : (A^2).trace ≤ z) : KL.frobenius A ≤ Real.sqrt z := by
  rw [trace_frob hA] at hz
  exact Real.le_sqrt_of_sq_le hz

include h

private lemma num_trace : (numerator p).trace = 1 := by
  rw [numerator, trace_diagonal, h.norm]

include hsg hiso hx hx'

/-- Mixed estimate against any positive subweight of the main denominator. -/
private lemma mixed_weight {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (a : ℝ)
    (hsq : (B^2).trace ≤ 1-x^2+b^2)
    (hle : trace (numerator p * B) ≤ trace (numerator p * mainWeight p b)) :
    (∫ ω, form X (numerator p) 0 ω * form X B a ω ∂μ) ≤
      a+B.trace + (∑ i, p i^3) + mixedCost x b := by
  have hm := form_mixed hsg hiso (numerator_psd p) hB 0 a
  rw [h.num_trace, zero_add, one_mul] at hm
  have hx₀ : KL.frobenius (numerator p) = x := by
    apply (sq_eq_sq₀ (frobenius_nonneg _) hx).mp
    rw [← trace_frob (numerator_psd _), numerator_sq, hx']
  rw [hx₀] at hm
  unfold mixedCost
  linarith only [hm, hle, h.numerator_trace_mul hx hx',
    mul_le_mul_of_nonneg_left (h.toNormalized.third_upper hx hx') (sq_nonneg x),
    mul_le_mul_of_nonneg_left (frob_le hB hsq) hx]

private lemma main_free (f : ℝ) :
    (∫ ω, form X (numerator p) 0 ω * form X (compressionMatrix p p) f ω ∂μ) ≤
      f+(∑ i, p i) + x*Real.sqrt (1-x^2)-x^3 := by
  have hm := form_mixed hsg hiso (numerator_psd p) (compressionMatrix_nonneg h.pos p) 0 f
  rw [h.num_trace, zero_add, one_mul, h.toNormalized.compression_trace] at hm
  have hs := h.shape hx hx'
  have hsq : trace (compressionMatrix p p ^ 2) ≤ 1-x^2 := by
    rw [h.toNormalized.compression_sq, ← h.squared]
    exact hs.L_le
  have hx₀ : KL.frobenius (numerator p) = x := by
    apply (sq_eq_sq₀ (frobenius_nonneg _) hx).mp
    rw [← trace_frob (numerator_psd _), numerator_sq, hx']
  rw [hx₀] at hm
  have ht : trace (numerator p * compressionMatrix p p) ≤ (∑ i, p i^3) - x^3 := by
    have he (i : ι) : (numerator p * compressionMatrix p p) i i =
        p i^3 - 2*p i^5 + (∑ j, p j^3)*p i^4 := by
      rw [numerator, diagonal_mul, Normalized.compression_diag]; ring
    simp only [Matrix.trace, Matrix.diag, he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hx']
    linarith only [h.toNormalized.fifth_lower hx hx', mul_le_mul_of_nonneg_right hs.hux (sq_nonneg x)]
  linarith only [hm, ht, mul_le_mul_of_nonneg_left (frob_le
    (compressionMatrix_nonneg h.pos p) hsq) hx]

include hf

set_option maxHeartbeats 1000000 in
theorem moments :
    Moments μ (form X (numerator p) 0) (form X (mainWeight p b) f) (form X (remainder p b) f)
      (∑ i, p i) x (∑ i, p i^3) (∑ i, β i^2) b (f+∑ i, p i) := by
  let U := form X (numerator p) 0
  let D := form X (mainWeight p b) f
  let Y := form X (remainder p b) f
  let Z := form X (excess p b) 0
  let s := ∑ i, p i
  let u := ∑ i, p i^3
  let L := ∑ i, β i^2
  let ρ := f+s
  let y := f + trace (remainder p b)
  have hs : Shape s x u L b := h.shape hx hx'
  have hρ : s ≤ ρ := le_add_of_nonneg_left hf.le
  have hρ₀ : 0 < ρ := (zero_lt_one.trans_le hs.hs).trans_le hρ
  have hrow : Row μ U D Y b :=
    ⟨form_mem hsg _ _, form_mem hsg _ _, form_mem hsg _ _,
      form_nonneg X (numerator_psd p) 0, fun ω => hf.trans_le (form_nonneg X h.remainder_psd _ ω),
      h.dominates X f, h.b_nonneg⟩
  have hy : 0 < y := add_pos_of_pos_of_nonneg hf h.remainder_psd.trace_nonneg
  have he : b*y = b*(ρ-u)-L := by
    unfold y ρ s u L
    rw [mul_add, h.remainder_trace]; ring
  have hd : f + trace (mainWeight p b) = ρ+b-u := by
    rw [h.main_trace]; unfold ρ s u; ring
  have hz : 0 + trace (excess p b) = ρ+b-u-y := by
    rw [excess, trace_sub]; unfold y; linarith only [hd]
  have hze : ∀ ω, Z ω = D ω-Y ω := form_excess X p f b
  have hn := numerator_psd p
  have hns : trace (numerator p ^ 2) = x^2 := (numerator_sq p).trans hx'.symm
  have h₂ : (∫ ω, U ω^2 ∂μ) ≤ 1+2*x^2 := by
    simpa only [h.num_trace, zero_add, one_pow, hns] using form_second hsg hiso hn 0
  have hud : (∫ ω, U ω * D ω ∂μ) ≤ ρ+b+mixedCost x b := by
    have ht := h.mixed_weight hsg hiso hx hx' h.main_psd f
      (by rw [h.main_sq]; exact add_le_add hs.L_le le_rfl) le_rfl
    rw [hd] at ht
    exact ht.trans_eq (by unfold u; ring)
  have hD : (∫ ω, D ω^2 ∂μ) ≤ (ρ+b-u)^2+2*(L+b^2) := by
    simpa only [hd, h.main_sq] using form_second hsg hiso h.main_psd f
  have hY : trace (remainder p b ^ 2) ≤ L-b^2 := h.remainder_sq.1.trans h.remainder_sq.2
  have hdz : trace (excess p b ^ 2) ≤ L+b^2 := by
    have ht := h.excess_sq
    rw [trace_frob h.remainder_psd] at ht
    unfold L
    linarith only [ht, sq_nonneg (KL.frobenius (remainder p b))]
  have hnum : (∫ ω, U ω ∂μ) = 1 := by
    unfold U
    rw [form_mean hiso, h.num_trace, zero_add]
  refine ⟨hrow, hs, hρ, hnum, h₂, hud, ?_, ?_, ?_,
    hrow.second_le.trans (hD.trans (hs.second_short hρ)),
    hrow.second_le.trans (hD.trans (hs.second_uniform hρ)), ?_⟩
  · apply hrow.mixed_short hs hρ₀ hy he hud
    · simp_rw [← hze]
      have hle : trace (numerator p * excess p b) ≤ trace (numerator p * mainWeight p b) := by
        rw [excess, Matrix.mul_sub, trace_sub]
        apply sub_le_self
        unfold numerator Matrix.trace
        refine sum_nonneg fun i _ => ?_
        rw [Matrix.diag, diagonal_mul]
        exact mul_nonneg (sq_nonneg _) h.remainder_psd.diag_nonneg
      have ht := h.mixed_weight hsg hiso hx hx' h.excess_psd 0
        (hdz.trans (add_le_add hs.L_le le_rfl)) hle
      rw [hz] at ht
      exact ht.trans_eq (by unfold u; ring)
    · have ht := form_mixed hsg hiso h.main_psd h.remainder_psd f f
      rw [hd, mul_comm (ρ+b-u)] at ht
      refine ht.trans (add_le_add le_rfl ?_)
      rw [joint, add_comm (L-b^2)]
      exact add_le_add (mul_le_mul (frob_le h.main_psd h.main_sq.le)
        (frob_le h.remainder_psd hY) (frobenius_nonneg _) (Real.sqrt_nonneg _))
        h.remainder_sq.2
  · apply hs.mixed_uniform (hrow.mixed_le.trans hud)
    refine hrow.mixed_le.trans ?_
    have hm := form_mixed_sq hsg hiso hn h.main_psd 0 f
    rw [h.num_trace, zero_add, one_mul, hd, hns, h.main_sq] at hm
    apply sub_le_iff_le_add'.mp
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (add_nonneg hs.L_nonneg (sq_nonneg b))]
    exact hm.trans_eq (by unfold L; ring)
  · intro hlarge
    obtain ⟨h₄,h₄'⟩ := numerator_fourth hsg hiso p h.norm
    have hU : ∀ ω, U ω = ∑ i, p i^2 * X ω i^2 := form_numerator X p
    simp_rw [← hU, ← hx'] at h₄ h₄'
    apply hrow.mixed_large hs hlarge he h₂ h₄ h₄'
    · have hv : ∀ ω, D ω-b*U ω = form X (compressionMatrix p p) f ω :=
        fun ω => sub_eq_iff_eq_add.mpr (form_main X p f b ω)
      simp_rw [hv]
      exact h.main_free hsg hiso hx hx' f
    · have hv := form_variance hsg hiso h.excess_psd 0
      rw [hz] at hv
      simp_rw [← hze]
      refine (add_le_add (form_variance hsg hiso h.remainder_psd f) hv).trans ?_
      unfold L
      linarith only [h.excess_sq]
  · have ht := form_mixed_sq hsg hiso hn h.remainder_psd 0 f
    rw [h.num_trace, zero_add, one_mul, hns] at ht
    have hled : y - 2*x*Real.sqrt (L-b^2) ≤ (∫ ω, U ω*Y ω ∂μ) := by
      rw [sub_le_comm]
      apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hs.hL₀), sub_sq_comm]
      refine ht.trans ?_
      linarith only [mul_le_mul_of_nonneg_left hY (sq_nonneg x)]
    exact hrow.second_corrected.trans ((sub_le_sub hD le_rfl).trans (hs.second_large hρ₀ he hled))

end Compression
end
end SubGaussian.UnitLower
