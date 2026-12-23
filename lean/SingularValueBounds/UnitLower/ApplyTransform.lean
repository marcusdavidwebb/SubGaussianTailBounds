import SingularValueBounds.UnitLower.ApplySurvival
import SingularValueBounds.UnitLower.BandParameters
import SingularValueBounds.Lower.EarlyTransfer

/-! # From the continuous comparison to a lower-tail bound -/

namespace SubGaussian.UnitLower.Check

open MeasureTheory ProbabilityTheory Real SingularValueBounds SingularValueBounds.KL

private lemma scaled_budget {N T B C : ℝ} (hN : 0 < N) (hT : N+0.42 < T)
    (hB : (1/N)*(B-(N+0.42)^2) ≤ 2*C) :
    let ε := (N+0.42)/(T-N-0.42)
    let θ := (N+0.42)/T
    θ*(1/N)*((1+ε)*((T-N-0.42)^2+B/ε)-T^2) ≤ 2*C := by
  intro ε θ
  have hx : 0 < T-N-0.42 := by linarith
  have ht : 0 < T := by linarith
  refine le_trans (le_of_eq ?_) hB
  unfold ε θ
  field_simp
  ring

private lemma rate_margin {T M A z y ν θ p U D q B C : ℝ}
    (ht : 0 < T) (hM : M = T+z) (hy : y = z/T)
    (hA : A = θ*ν*T) (hθ : 0 < θ) (hν : 0 < ν)
    (hd : 0 < D) (he : D = 1+p*y-U*ν*θ)
    (hb : θ*ν*(B-T^2) ≤ 2*C)
    (hc : 2*C*D ≤ z*A*(2-p-q+y*(1-q*p))+A^2*U*(1+q*y)) :
    (B+q*z*T)*D ≤ M^2 := by
  have hi : z*A*(2-p-q+y*(1-q*p))+A^2*U*(1+q*y) =
      θ*ν*(M^2-(T^2+q*z*T)*D) := by
    rw [hM,hA,he,hy]
    field_simp
    ring
  rw [hi] at hc
  apply le_of_mul_le_mul_left _ (mul_pos hθ hν)
  linarith only [hc, mul_le_mul_of_nonneg_right hb hd.le]

private lemma transform_rate {M T A z γ y ν θ p U D B C : ℝ}
    (ht : 0 < T) (hz : 0 < z) (hγ : 0 < γ) (hM : M = T+z)
    (hy : y = z/T) (hA : A = θ*ν*T) (hθ : 0 < θ) (hν : 0 < ν)
    (hd : 0 < D) (he : D = 1+p*y-U*ν*θ)
    (hb : θ*ν*(B-T^2) ≤ 2*C)
    (hc : 2*C*D ≤ z*A*(2-p-0.3986/γ+y*(1-0.3986/γ*p))+A^2*U*(1+0.3986/γ*y)) :
    (γ*z/T)*B-M^2*(γ*z/T)/D ≤ -0.3986*z^2 := by
  have h := rate_margin ht hM hy hA hθ hν hd he hb hc
  have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mpr h)
    (by positivity : 0 ≤ γ*z/T)
  have h₂ : γ*z/T*(0.3986/γ*z*T) = 0.3986*z^2 := by field_simp
  rw [mul_add, h₂, ← mul_div_assoc] at h₁
  rw [mul_comm (M^2)]
  linarith only [h₁]

private lemma entropy_eq {N : ℝ} {n : ℕ} (hN : 0 < N) (h : N^2 = n) :
    (1+log n)/n = (1/N)^2 * (1+2*log (1/(1/N))) := by
  rw [← h, log_pow, one_div, one_div, inv_inv]
  push_cast
  field_simp

private lemma denominator_eq {m n : ℕ} {N M z θ ε γ ℓ : ℝ} (η L v : ℝ)
    (hN : 0 < N) (hz : 0 < z) (hgap : N+0.42 < M-z)
    (h₁ : N = √n) (h₂ : M = √m) (hθ : θ = (N+0.42)/(M-z))
    (he : ε/(1+ε) = θ)
    (hl : ℓ = γ*(θ*(1/N)*z/(1+0.42*(1/N)))) :
    let y := θ*(1/N)*z/(1+0.42*(1/N))
    let β := ratio (1/N) θ z
    let H := (1/N)^2*(1+2*log (1/(1/N)))
    let p := γ*(v+γ*y/4-β^2*max 0 (v-2*H))
    let U := β^2*earlyIntegral η L/(1+γ*y/2)^2
    meanDenominator m n ε ℓ L η v = 1+p*y-U*(1/N)*θ := by
  have hn : N^2 = n := by rw [h₁, sq_sqrt (by positivity)]
  have hm : M^2 = m := by rw [h₂, sq_sqrt (by positivity)]
  have hβ : (n:ℝ)/m = ratio (1/N) θ z ^ 2 := by
    rw [hθ, ratio_edge hN hz hgap, div_pow, hn, hm]
  dsimp only
  rw [meanDenominator, entropy_eq hN hn, hβ, ← h₁, he, hl]
  ring

set_option maxHeartbeats 900000 in
theorem apply_transform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n : ℕ} [NeZero n] (X : Fin m → Ω → Fin n → ℝ)
    (hi : iIndepFun X μ) (hiso : ∀ i, CentredIsotropic μ (X i))
    (hsg : ∀ i, SubGaussianMGF μ (X i) 1) (hnm : n ≤ m)
    {z γ v : ℝ} (hN : 2.23 ≤ √n) (hz : 0 < z) (hgap : √n+0.42 < √m-z)
    (hv : Valid γ v z) (h : Passes (1/√n) ((√n+0.42)/(√m-z)) z γ v) :
    μ.real {ω | smallestSingularValue (rowMatrix X ω) ≤ √m-√n-0.42-z} ≤
      Real.exp (-0.3986*z^2) := by
  let N := √(n:ℝ)
  let M := √(m:ℝ)
  let T := M-z
  let θ := (N+0.42)/T
  let ε := (N+0.42)/(T-N-0.42)
  let ℓ := γ*z/T
  change 2.23 ≤ N at hN
  change N+0.42 < T at hgap
  change Passes (1/N) θ z γ v at h
  have hn : 0 < N := by linarith
  have ht : 0 < T := by linarith
  have hx : 0 < T-N-0.42 := by linarith
  have hθ : 0 < θ := by unfold θ; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hγ := hv.positive
  have hℓ : 0 < ℓ := by unfold ℓ; positivity
  have hA : 1+0.42*(1/N) = θ*(1/N)*T := by unfold θ; field_simp
  have hy : θ*(1/N)*z/(1+0.42*(1/N)) = z/T := by rw [hA]; field_simp
  have he : ε/(1+ε) = θ := by unfold ε θ; field_simp; ring
  obtain ⟨η,t,L,C,hη,hη',ht',_,hL,hC,hc⟩ := h
  have ht₀ := hθ.trans_le ht'
  let k := profile (√(Fintype.card (Fin n))) t L ht₀.le hL
  have hb : (1/N)*(k.budget 1 n-(N+0.42)^2) ≤ 2*C := by
    have h₁ : √(Fintype.card (Fin n)) = N := by rw [Fintype.card_fin]
    have h₂ : N^2 = n := Real.sq_sqrt (by positivity)
    rw [one_div, one_div, inv_inv] at hC
    unfold k LowerProfile.budget
    dsimp only [profile]
    rw [h₁, ← h₂]
    field_simp at hC ⊢
    linarith
  have hp := early_tail X hi hiso hsg hnm k hε hℓ hL hη hη' hv.range
    (fun s hs => by
      rw [he]
      exact ⟨(height_bounds hL hs.1).1, dominates ht' hs.1⟩)
    (fun s hs q hq => by
      rw [he]
      exact hv.row_slack hz hN hgap rfl ht' hL hs hq) (T-N-0.42)
  let D := meanDenominator m n ε ℓ L η v
  have hd : 0 < D := hp.1
  have hd' := denominator_eq η L v hn hz hgap rfl rfl rfl he
    (show ℓ = γ*(θ*(1/N)*z/(1+0.42*(1/N))) by rw [hy]; unfold ℓ; ring)
  have hrate := transform_rate ht hz hγ (show M=T+z by unfold T; ring) hy hA hθ
    (by positivity) hd hd' (scaled_budget hn hgap hb) (by unfold D; rw [hd']; exact hc)
  have hm : M^2 = m := Real.sq_sqrt (by positivity)
  rw [hm] at hrate
  rw [show √m-√n-0.42-z = T-N-0.42 by unfold T N M; ring]
  exact hp.2.trans (Real.exp_le_exp.mpr hrate)

end SubGaussian.UnitLower.Check
