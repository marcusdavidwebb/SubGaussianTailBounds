import SingularValueBounds.LowerGeometry.Spectral

/-!
# Affine range of the normalized trace

The coordinates of the search rectangle are in millionths. A candidate
slope and offset extend a single spectral box across all dimensions.
Only natural-number comparisons appear in the finite check.
-/

namespace SingularValueBounds.LowerEntropy

open Real Matrix Finset SubGaussian.UnitLower

def spreadOK (m0 m1 v0 v1 uHi p c b2 : ℕ) : Bool :=
  let A := 10^10
  let S := 10^6
  let d := m0^2+A*v0
  decide ((S ≤ p ∨ (0 < d ∧ S^2*A*v1 ≤ p^2*(m0^2+A*v1) ∧
      uHi*(p*d+S*(m1*A-d)) ≤ c*d*A)) ∧
    min (2*A^2) (min (A^2+2*(m1^2+A*v1)) (4*(A^2-m0^2-2*A*v0))) ≤ 4*A*b2)

private lemma cast_sub_le (a b : ℕ) : (a:ℝ)-b ≤ ((a-b : ℕ):ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · exact (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h)).trans (Nat.cast_nonneg _)

variable {μ h L s N : ℝ} {m0 m1 v0 v1 uHi p c b2 : ℕ}

/-- The projection bound expressed in the two coordinates used in the tables. -/
theorem affine_spread {P C u : ℝ}
    (hL : 0 < L) (hu : 1/L ≤ u)
    (hN : 0 ≤ N) (hs : s ≤ μ/h + N * √((h-μ^2)/h))
    (hp : √((h-μ^2)/h) ≤ P)
    (hc : (P+max 0 (μ/h-1))*u ≤ C) :
    (s-1)/L ≤ P*((N-1)/L)+C := by
  have hp₀ := (sqrt_nonneg _).trans hp
  have h₁ := mul_le_mul_of_nonneg_left hp hN
  have h₂ := mul_le_mul_of_nonneg_left hu (add_nonneg hp₀ (le_max_left (0 : ℝ) (μ/h-1)))
  have h₃ := mul_le_mul_of_nonneg_right (le_max_right 0 (μ/h-1)) (by positivity : 0 ≤ 1/L)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  rw [one_div] at h₂ h₃
  linarith only [mul_le_mul_of_nonneg_right hs (inv_pos.mpr hL).le,
    mul_le_mul_of_nonneg_right h₁ (inv_pos.mpr hL).le,h₂,h₃,hc]

private lemma spread_slope
    (hh : 0 < h)
    (hm0 : (m0:ℝ)/10^10 ≤ μ) (hv1 : h-μ^2 ≤ (v1:ℝ)/10^10)
    (hd : 0 < m0^2 + 10^10*v1)
    (hp : (10^6:ℕ)^2*10^10*v1 ≤ p^2*(m0^2+10^10*v1)) :
    √((h-μ^2)/h) ≤ (p:ℝ)/10^6 := by
  have hμ := (by positivity : 0 ≤ (m0:ℝ)/10^10).trans hm0
  have h₁ := mul_le_mul hv1 (pow_le_pow_left₀ (by positivity) hm0 2)
    (by positivity) (by positivity)
  have hd' : 0 < (m0:ℝ)^2+10^10*v1 := by exact_mod_cast hd
  have hp' : ((10:ℝ)^6)^2*10^10*v1 ≤ (p:ℝ)^2*((m0:ℝ)^2+10^10*v1) := by exact_mod_cast hp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hr : (h-μ^2)/h ≤ 10^10*v1/((m0:ℝ)^2+10^10*v1) := by
    rw [div_le_div_iff₀ hh hd']
    linarith only [h₁]
  refine hr.trans ?_
  field_simp
  linarith only [hp']

private lemma spread_offset
    (hh : 0 < h) (hm0 : (m0:ℝ)/10^10 ≤ μ) (hm1 : μ ≤ (m1:ℝ)/10^10)
    (hv0 : (v0:ℝ)/10^10 ≤ h-μ^2)
    (hd : 0 < m0^2 + 10^10*v0)
    (hc : uHi*(p*(m0^2+10^10*v0)+10^6*(m1*10^10-(m0^2+10^10*v0))) ≤
      c*(m0^2+10^10*v0)*10^10) :
    ((p:ℝ)/10^6+max 0 (μ/h-1))*((uHi:ℝ)/10^10) ≤ (c:ℝ)/10^6 := by
  let d := m0^2+10^10*v0
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd' : (d:ℝ) ≤ h*(10^10)^2 := by
    unfold d
    push_cast
    linarith only [hv0, pow_le_pow_left₀ (by positivity) hm0 2]
  have hμ : μ/h ≤ (m1:ℝ)*10^10/d := by
    rw [div_le_div_iff₀ hh hd₀]
    linarith only [mul_le_mul hm1 hd' hd₀.le (by positivity)]
  have hoff : max 0 (μ/h-1) ≤ ((m1*10^10-d : ℕ):ℝ)/d := by
    refine max_le (by positivity) ((sub_le_sub_right hμ _).trans ?_)
    have hs := cast_sub_le (m1*10^10) d
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
    field_simp
    linarith only [hs]
  have hc' : (uHi:ℝ)*(p*(d:ℝ)+10^6*((m1*10^10-d : ℕ):ℝ)) ≤ c*(d:ℝ)*10^10 := by
    exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl hoff)
    (by positivity : 0 ≤ (uHi:ℝ)/10^10)).trans ?_
  field_simp
  linarith only [hc']

private lemma compression_bound {r : ℝ}
    (hm0 : (m0:ℝ)/10^10 ≤ μ) (hm1 : μ ≤ (m1:ℝ)/10^10)
    (hv0 : (v0:ℝ)/10^10 ≤ h-μ^2) (hv1 : h-μ^2 ≤ (v1:ℝ)/10^10)
    (h₁ : r^2 ≤ 1/2) (h₂ : r^2 ≤ 1/4+h/2) (h₃ : r^2 ≤ 1-h-(h-μ^2))
    (hb : min (2*(10^10)^2) (min ((10^10)^2+2*(m1^2+10^10*v1))
      (4*((10^10)^2-m0^2-2*10^10*v0))) ≤ 4*10^10*b2) :
    r^2 ≤ (b2:ℝ)/10^10 := by
  rcases min_le_iff.mp hb with h | h
  · have hh : 2*((10:ℝ)^10)^2 ≤ 4*10^10*b2 := by exact_mod_cast h
    linarith only [hh,h₁]
  rcases min_le_iff.mp h with h | h
  · have hh : ((10:ℝ)^10)^2+2*((m1:ℝ)^2+10^10*v1) ≤ 4*10^10*b2 := by exact_mod_cast h
    have hμ := (by positivity : 0 ≤ (m0:ℝ)/10^10).trans hm0
    linarith only [hh,h₂,hv1,pow_le_pow_left₀ hμ hm1 2]
  · have hh : (4:ℝ)*(((10^10)^2-m0^2-2*10^10*v0:ℕ):ℝ) ≤ 4*10^10*b2 := by
      exact_mod_cast h
    have ha := cast_sub_le ((10^10)^2) (m0^2)
    have hc := cast_sub_le ((10^10)^2-m0^2) (2*10^10*v0)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ha hc
    linarith only [hh,ha,hc,h₃,hv0,pow_le_pow_left₀ (by positivity) hm0 2]

theorem spread_sound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {x β : ι → ℝ} {O : Matrix.unitaryGroup ι ℝ} {ρ : ℝ}
    (hp : Compression x β O ρ) (hL : 0 < L) (hL' : 1/L ≤ (uHi:ℝ)/10^10)
    (hm0 : (m0:ℝ)/10^10 ≤ ∑ i,x i^3) (hm1 : (∑ i,x i^3) ≤ (m1:ℝ)/10^10)
    (hv0 : (v0:ℝ)/10^10 ≤ (∑ i,x i^4)-(∑ i,x i^3)^2)
    (hv1 : (∑ i,x i^4)-(∑ i,x i^3)^2 ≤ (v1:ℝ)/10^10)
    (hok : spreadOK m0 m1 v0 v1 uHi p c b2) :
    10^6*(10^6*((∑ i,x i)-1)/L) ≤
      (p:ℝ)*(10^6*(√(Fintype.card ι)-1)/L)+(c:ℝ)*10^6 ∧ ρ^2 ≤ (b2:ℝ)/10^10 := by
  simp only [spreadOK,decide_eq_true_eq] at hok
  refine ⟨?_,compression_bound hm0 hm1 hv0 hv1 hp.top_square_le_half
    hp.top_square_le_quartic hp.top_square_le_trace hok.2⟩
  have hN : (∑ i,x i) ≤ √(Fintype.card ι) := by
    have he := sum_mul_sq_le_sq_mul_sq univ x (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,hp.toNormalized.norm,one_mul,sum_const,card_univ,nsmul_eq_mul] at he
    exact Real.le_sqrt_of_sq_le (by simpa using he)
  rcases hok.1 with h | ⟨hd,hp',hc⟩
  · have hh : (10:ℝ)^6 ≤ p := by exact_mod_cast h
    have ht := sub_nonneg.mpr (hp.toNormalized.sum_ge.trans hN)
    have hw := mul_le_mul_of_nonneg_right hh (div_nonneg ht hL.le)
    have hx := div_le_div_of_nonneg_right (sub_le_sub_right hN 1) hL.le
    simp only [div_eq_mul_inv] at hx hw ⊢
    linarith only [hw,hx,Nat.cast_nonneg (α := ℝ) c]
  · have hv : v0 ≤ v1 := by
      exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : 0 < (10:ℝ)^10)).mp
        (hv0.trans hv1)
    have hd' : 0 < m0^2+10^10*v1 := hd.trans_le (by gcongr)
    have h := hp.toNormalized
    have hsp := spread_slope h.power_four_pos hm0 hv1 hd' hp'
    have hof := spread_offset h.power_four_pos hm0 hm1 hv0 hd hc
    have he := affine_spread hL hL' (sqrt_nonneg _) h.trace_le_projection hsp hof
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]

end SingularValueBounds.LowerEntropy
