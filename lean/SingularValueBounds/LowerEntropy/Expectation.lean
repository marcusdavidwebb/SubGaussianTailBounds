import SingularValueBounds.LowerEntropy.Hinge

/-!
# Averaging the two pointwise compression comparisons

For a positive floor, complete a square before integrating. This gives
the linear residual test directly, with no additional spectral root.
-/

namespace SingularValueBounds.LowerEntropy

open MeasureTheory Real

/-- The two choices of floor, and the unrestricted mean estimate. -/
structure Bound (e s L g ρ R W η : ℝ) : Prop where
  mean : e ≤ g+ρ*√R
  full : g < e → (e-g)*(s/L+g-η) ≤ W+ρ^2*R/4
  partialFloor : g+0.071*η < e → (e-g-0.071*η)*(s/L+g-0.6*η) ≤ W+ρ^2*R/4

/-- Moment and compression inputs. `U` is the mean-one density;
`V` and `E` include the normalization by the proxy, `S` does not. -/
structure Inputs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U V S E : Ω → ℝ) (K L ρ R W : ℝ) : Prop where
  hK : 0 < K
  hL : 0 < L
  hρ : 0 ≤ ρ
  hu : ∀ ω, 0 ≤ U ω
  hs : ∀ ω, 0 ≤ S ω
  hmean : (∫ ω, U ω ∂μ) = 1
  hU : Integrable U μ
  hUV : Integrable (fun ω => U ω*V ω) μ
  hUE : Integrable (fun ω => U ω*E ω) μ
  h₂ : Integrable (fun ω => U ω^2) μ
  h₂' : (∫ ω, U ω^2 ∂μ) ≤ √R*K^2*L
  h₃ : Integrable (fun ω => U ω^3) μ
  h₃' : (∫ ω, U ω^3 ∂μ) ≤ R*K^4*L^2
  hW : Integrable (fun ω => U ω^2*S ω) μ
  hW' : (∫ ω, U ω^2*S ω ∂μ) ≤ W*K^4*L^2
  point : ∀ ω, E ω ≤ V ω + ρ*(U ω/K^2) ∧ ∀ H : ℝ, 0 < H →
    H*(E ω-max (V ω) H) ≤ (U ω/K^2)*(S ω/K^2) + ρ^2/4*(U ω/K^2)^2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {U V S E : Ω → ℝ} {K L ρ R W d s g : ℝ}

namespace Inputs

variable (h : Inputs μ U V S E K L ρ R W)

include h

private lemma clipped_integrable (H : ℝ) :
    Integrable (fun ω => U ω*max (V ω) H) μ := by
  have hi := h.hUV.sup (h.hU.mul_const H)
  convert! hi using 1
  funext ω
  exact mul_max_of_nonneg _ _ (h.hu ω)

private lemma residual (H : ℝ) (hH : 0 < H) :
    H*((∫ ω, U ω*E ω ∂μ) - (∫ ω, U ω*max (V ω) H ∂μ)) ≤
      (W+ρ^2*R/4)*L^2 := by
  have hk := h.hK
  have hc := h.clipped_integrable H
  have hp (ω : Ω) :
      H*(U ω*E ω-U ω*max (V ω) H) ≤
        (U ω^2*S ω) / K^4 + (ρ^2/4)*(U ω^3/K^4) := by
    have ht := mul_le_mul_of_nonneg_left ((h.point ω).2 H hH) (h.hu ω)
    field_simp at ht ⊢
    linarith only [ht]
  have h₁ := (h.hUE.sub hc).const_mul H
  have h₂ := h.hW.div_const (K^4)
  have h₃ := (h.h₃.div_const (K^4)).const_mul (ρ^2/4)
  have hi := integral_mono h₁ (h₂.add h₃) hp
  rw [integral_const_mul, integral_sub' h.hUE hc, integral_add' h₂ h₃,
    integral_div, integral_const_mul, integral_div] at hi
  refine hi.trans ((add_le_add (div_le_div_of_nonneg_right h.hW' (by positivity))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h.h₃' (by positivity))
      (by positivity))).trans_eq ?_)
  field_simp

private lemma nonnegative : 0 ≤ W+ρ^2*R/4 := by
  have hp := mul_pos (pow_pos h.hK 4) (pow_pos h.hL 2)
  have hw := (integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (h.hs ω)).trans h.hW'
  have hr := (integral_nonneg fun ω => pow_nonneg (h.hu ω) 3).trans h.h₃'
  rw [mul_assoc] at hw hr
  have hw' := nonneg_of_mul_nonneg_left hw hp
  have hr' := nonneg_of_mul_nonneg_left hr hp
  positivity

private lemma direct (ht : Test μ U V (s+L*g) d) :
    ((∫ ω, U ω*E ω ∂μ)-s)/L ≤ g+ρ*√R := by
  have hk := h.hK
  have hi := h.h₂.div_const (K^2) |>.const_mul ρ
  have hpt (ω : Ω) : U ω*E ω ≤ U ω*V ω + ρ*(U ω^2/K^2) := by
    have h₁ := mul_le_mul_of_nonneg_left (h.point ω).1 (h.hu ω)
    exact h₁.trans_eq (by ring)
  have hh := integral_mono h.hUE (h.hUV.add hi) hpt
  rw [integral_add' h.hUV hi, integral_const_mul, integral_div] at hh
  have hc := div_le_div_of_nonneg_right h.h₂' (sq_nonneg K)
  rw [show √R*K^2*L/K^2 = √R*L by field_simp] at hc
  rw [div_le_iff₀ h.hL]
  linarith only [hh, ht.mean h.hu h.hU h.hmean h.hUV, mul_le_mul_of_nonneg_left hc h.hρ]

private lemma with_floor (ht : Test μ U V (s+L*g) d) {r c : ℝ} (hc : exp (r-1)-r ≤ c)
    (he : g+c*(d/L) < ((∫ ω, U ω*E ω ∂μ)-s)/L) :
    (((∫ ω, U ω*E ω ∂μ)-s)/L-g-c*(d/L))*(s/L+g-r*(d/L)) ≤ W+ρ^2*R/4 := by
  let H := s+L*g-r*d
  have hf : s/L+g-r*(d/L) = H/L := by unfold H; field_simp [h.hL.ne']
  rw [hf]
  rcases le_or_gt H 0 with hH | hH
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg hH
      h.hL.le)).trans h.nonnegative
  have hclip := ht.clipped h.hu h.hU h.hmean r (h.clipped_integrable H)
  have hbound : (∫ ω, U ω*max (V ω) H ∂μ) ≤ s+L*g+d*c :=
    hclip.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc ht.positive.le))
  have h₁ := h.residual H hH
  have hl := h.hL
  field_simp
  linarith only [h₁, mul_le_mul_of_nonneg_left hbound hH.le]

theorem bound (ht : Test μ U V (s+L*g) d) :
    Bound (((∫ ω, U ω*E ω ∂μ)-s)/L) s L g ρ R W (d/L) := by
  refine ⟨h.direct ht, ?_, h.with_floor ht floor_round⟩
  simpa only [zero_mul, one_mul, add_zero, sub_zero] using
    h.with_floor ht (show exp ((1:ℝ)-1)-1 ≤ 0 by norm_num)

end Inputs

end SingularValueBounds.LowerEntropy
