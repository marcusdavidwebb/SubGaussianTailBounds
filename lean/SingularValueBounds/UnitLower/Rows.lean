import SingularValueBounds.UnitLower.Slack
import SingularValueBounds.Lower.Profile

/-! # One-row bounds for the prepared lower resolvent -/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL MeasureTheory Matrix Finset

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} [NeZero n] {X : Ω → Fin n → ℝ}

omit [IsProbabilityMeasure μ] in
private lemma scaled_mixed {U D Y : Ω → ℝ} {s x u L b F ε K k : ℝ}
    (h : Moments μ U D Y s x u L b (F⁻¹+s)) (hF : 0 < F) (hε : 0 < ε)
    (hK : 0 ≤ K) (hk : -s ≤ k) (hcap : F*(s+K) ≤ ε)
    (hm : (∫ ω, U ω*denom U D Y b ω ∂μ) ≤ F⁻¹+s+k) :
    (∫ ω, U ω*(F/(1+ε)*denom U D Y b ω) ∂μ) ≤
      1-ε/(1+ε)*((K-k)/(s+K)) := by
  simp_rw [mul_left_comm (U _) (F/(1+ε)), integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    (scaled_cost hF hε (zero_lt_one.trans_le h.shape.hs) hK hk hcap)

variable (R : PositiveResolvent (Fin n)) (hsg : SubGaussianMGF μ X 1)
  (hiso : CentredIsotropic μ X) {K ε ℓ : ℝ}
  (hε : 0 < ε) (hℓ : 0 < ℓ)
  (hbudget : R.val.trace + KL.frobenius R.val*K ≤ ε)
  (hK : envelope (ε/(1+ε)) (traceRatio R) ≤ K)

include hsg hiso hε hℓ hbudget hK

set_option maxHeartbeats 1400000 in
private theorem row_data :
    let θ := ε/(1+ε)
    let s := traceRatio R
    ∃ x m : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ m ∧ m ≤ 1 ∧
      m ≤ 1-θ*((K-mixedEnvelope θ s (imbalance x))/(s+K)) ∧
      (∀ {j : ℕ} {r : ℝ}, 1 ≤ j → Multiplicity (normalizedSpectrum R.2) j →
        0 ≤ r → (0 < r → 2 ≤ j ∧ r < 1 ∧ n*r^2+4*r+4/j ≤ K^2*(1-r)^2) →
        x^2 ≤ 1/j ∧ m ≤ 1-θ*r) ∧
      Integrable (fun ω => Real.exp (-ℓ*(1+ε)*lowerShift R.val R.2 (X ω))) μ ∧
      (∫ ω, Real.exp (-ℓ*(1+ε)*lowerShift R.val R.2 (X ω)) ∂μ) ≤
        1-ℓ/((1+2*x^2)*ℓ+m/(1+ℓ*m/2)) := by
  intro θ s
  let p := normalizedSpectrum R.2
  let F := KL.frobenius R.val
  let δ := fun ω => lowerShift R.val R.2 (X ω)
  let V := R.2.isHermitian.eigenvectorUnitary
  let T := fun ω => star V.val *ᵥ X ω
  have hF : 0 < F := frobenius_pos R.2
  have hp : Normalized p := ⟨normalizedSpectrum_pos R.2, normalizedSpectrum_sq R.2⟩
  obtain ⟨O, β, hβ, hspec⟩ := normalized_compression_spectrum hp.pos
  obtain ⟨i, _, hi⟩ := exists_max_image univ β univ_nonempty
  let b := β i
  have hc : Compression p β O b := ⟨hp, hspec, hβ, fun j => hi _ (mem_univ _), i, rfl⟩
  let x := Real.sqrt (∑ i, p i^4)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx' : x^2 = ∑ i, p i^4 := Real.sq_sqrt (by positivity)
  have hsum : ∑ i, p i = s := normalizedSpectrum_sum R.2
  let U := form T (numerator p) 0
  let D := form T (mainWeight p b) F⁻¹
  let Y := form T (remainder p b) F⁻¹
  let G := denom U D Y b
  let B := fun ω => F/(1+ε)*G ω
  let m := ∫ ω, U ω*B ω ∂μ
  have ht := hc.moments (hsg.unitary V) (hiso.unitary V) (inv_pos.mpr hF) hx hx'
  rw [hsum] at ht
  have hs := zero_lt_one.trans_le ht.shape.hs
  have hθ : 0 < θ := by unfold θ; positivity
  have hK₀ : 0 ≤ K := (envelope_nonneg hs hθ).trans hK
  have hcap : F*(s+K) ≤ ε := by
    have he : F*s = R.val.trace := mul_div_cancel₀ _ hF.ne'
    rw [mul_add, he]
    exact hbudget
  have hs₁ : s ≤ θ*(F⁻¹+s) := by
    unfold θ
    field_simp
    linarith only [hcap, mul_nonneg hF.le hK₀]
  have h₁ := ht.envelope_bounds hθ hs₁
  have h₂ := mixed_bounds ht.shape.hs hθ ht.shape.q_bounds.1 ht.shape.q_bounds.2
  have hcost : m ≤ 1-θ*((K-mixedEnvelope θ s (imbalance x))/(s+K)) :=
    scaled_mixed ht hF hε hK₀ h₂.1 hcap h₁.1
  have hm : m ≤ 1 := hcost.trans (sub_le_self _ (mul_nonneg hθ.le
    (div_nonneg (sub_nonneg.mpr (h₂.2.trans hK)) (by positivity))))
  have hb (ω : Ω) : 0 < B ω := mul_pos (by positivity) (ht.bounds ω).1
  have hm₀ : 0 ≤ m := integral_nonneg fun ω => mul_nonneg (ht.hu₀ ω) (hb ω).le
  refine ⟨x,m,hx,ht.shape.x_le,hm₀,hm,hcost,?_,?_⟩
  · intro j r hj hmult hr he
    rcases hr.eq_or_lt with hr | hr
    · rw [← hr, mul_zero, sub_zero]
      refine ⟨?_,hm⟩
      obtain ⟨I,hI,w,hw,hrep⟩ := hmult
      have h' := (hp.repeated I (by omega) hrep 0).1
      rw [hI] at h'
      exact (hx'.trans_le (hp.fourth_upper hw)).trans
        ((le_div_iff₀ (by positivity : 0 < (j : ℝ))).mpr (by linarith))
    obtain ⟨hj',hr',hc'⟩ := he hr
    obtain ⟨hxj,hgain⟩ := early_gain hc hx hx' hj' hmult hK₀ hr hr' hc'
    rw [hsum] at hgain
    have ht₁ : -s ≤ K-r*(s+K) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hr'.le)
        (by positivity : 0 ≤ s+K)]
    have ht₂ := scaled_mixed ht hF hε hK₀ ht₁ hcap
      (ht.mixed_le.trans (ht.direct.trans (by linarith only [hgain])))
    rw [show (K-(K-r*(s+K)))/(s+K) = r by field_simp; ring] at ht₂
    exact ⟨hxj,ht₂⟩
  · have hmem : MemLp B 2 μ := ht.mem.const_mul _
    have hvar : (∫ ω, B ω^2 ∂μ) ≤ 1 := by
      simp only [B, mul_pow, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left h₁.2 (sq_nonneg _)).trans ?_
      rw [← mul_pow]
      have h₀ := envelope_nonneg hs hθ
      apply pow_le_one₀ (by positivity)
      rw [div_mul_eq_mul_div, div_le_one (by positivity), mul_add, mul_add,
        mul_inv_cancel₀ hF.ne']
      linarith only [hcap, mul_le_mul_of_nonneg_left (show envelope θ s ≤ K from hK) hF.le]
    have hpair : Measurable (fun ω => (R, X ω)) :=
      measurable_const.prodMk hiso.measurable
    have hδ₀ := (measurable_lowerShift (ι := Fin n)).comp hpair
    have hδ : Measurable δ := hδ₀
    have hcomp (ω : Ω) : U ω ≤ B ω * ((1+ε)*δ ω) := by
      have hh := hc.comparison hF (lowerShift_nonneg R.2 (X ω)) T ω
        (fun h => normalized_lowerShift R.2 (X ω) hF.ne' (normalizedSpectrum_scale R.2)
          hp.norm hspec h)
      refine hh.trans_eq ?_
      change F*δ ω*G ω = F/(1+ε)*G ω*((1+ε)*δ ω)
      field_simp
    have hl := transform (m := m) (h := x^2) (U := U) (B := B) (Y := fun ω => (1+ε)*δ ω) ht.hu hmem (hδ.aemeasurable.const_mul (1+ε)) ht.hu₀ hb
      (fun ω => mul_nonneg (by positivity) (lowerShift_nonneg R.2 (X ω))) hcomp
      ht.mean ht.second (le_refl m) hvar (sq_nonneg x) hℓ
    simpa only [mul_assoc, δ] using hl

theorem row_rational :
    Integrable (fun ω => Real.exp (-ℓ*(1+ε)*lowerShift R.val R.2 (X ω))) μ ∧
    (∫ ω, Real.exp (-ℓ*(1+ε)*lowerShift R.val R.2 (X ω)) ∂μ) ≤
      1-ℓ/(3*ℓ+1/(1+ℓ/2)) := by
  obtain ⟨x,m,hx,hx',hm,hm',_,_,hi,he⟩ := row_data R hsg hiso hε hℓ hbudget hK
  exact ⟨hi,he.trans (rational_uniform hℓ hm hm' (pow_le_one₀ hx hx'))⟩

theorem row_exp {v r : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hmult : Multiplicity (normalizedSpectrum R.2) j)
    (hv : 1 ≤ v) (hv' : v ≤ 2) (hr : 0 ≤ r)
    (hgain : 0 < r → 2 ≤ j ∧ r < 1 ∧ n*r^2+4*r+4/j ≤ K^2*(1-r)^2)
    (hslack : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      (q+1-v)*ℓ*(1+ℓ/2)^2*(traceRatio R+K) ≤
        ε/(1+ε)*(K-mixedEnvelope (ε/(1+ε)) (traceRatio R) q)) :
    let D := 1+v*ℓ+ℓ^2/4-ℓ*max 0 (v-2/j)-ε/(1+ε)*r/(1+ℓ/2)^2
    0 < D ∧ Integrable (fun ω => Real.exp (-ℓ*(1+ε)*lowerShift R.val R.2 (X ω))) μ ∧
    (∫ ω, Real.exp (-ℓ*(1+ε)*lowerShift R.val R.2 (X ω)) ∂μ) ≤ Real.exp (-ℓ/D) := by
  intro D
  obtain ⟨x,m,hx,hx',hm,hm',hc,hgain',hi,he⟩ := row_data R hsg hiso hε hℓ hbudget hK
  have hs := zero_lt_one.trans_le (traceRatio_mem R).1
  have hK₀ := (envelope_nonneg hs (by positivity : 0 < ε/(1+ε))).trans hK
  obtain ⟨hxj,hgr⟩ := hgain' hj hmult hr hgain
  have hq : imbalance x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by nlinarith)⟩
  have hd := denominator_le hℓ hm hs hK₀ hv hv' hj hxj hr (fun h => (hgain h).1)
    hgr hc (hslack _ hq)
  have hpos : 0 < (1/2+2*x^2)*ℓ + m/(1+ℓ*m/2) := by positivity
  refine ⟨hpos.trans_le hd,hi,(he.trans (transform_exp hℓ (sq_nonneg x) hm)).trans
    (Real.exp_le_exp.mpr ?_)⟩
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left hℓ.le hpos hd)

end
end SubGaussian.UnitLower
