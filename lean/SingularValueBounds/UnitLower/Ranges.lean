import SingularValueBounds.UnitLower.Envelope

/-!
# Laplace parameters for moderate displacements

Three rational choices suffice. Each row uses an affine comparison in
`1/N` and a concave quadratic in the displacement, so it is enough to
check the endpoints in both variables.
-/

namespace SubGaussian.UnitLower

private def Works (l v : ℝ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 0.45 →
    (q+1-v)*l*(1+(l+0.3)*t) ≤ q*(0.35+0.70*q+0.55*t)

private lemma works_of_endpoints {l v : ℝ}
    (h : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      (q+1-v)*l ≤ q*(0.35+0.70*q) ∧
      (q+1-v)*l*(1+(l+0.3)*0.45) ≤ q*(0.35+0.70*q+0.55*0.45)) : Works l v := by
  intro q hq hq' t ht ht'
  obtain ⟨h₁,h₂⟩ := h q hq hq'
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_right h₂ ht]

private lemma works₁ : Works 0.68 1.08 := by
  apply works_of_endpoints
  intro q _ _
  constructor
  · linarith only [sq_nonneg (q-33/140)]
  · linarith only [sq_nonneg (q-19119/70000)]

private lemma works₂ : Works 1 1.3 := by
  apply works_of_endpoints
  intro q _ _
  constructor
  · linarith only [sq_nonneg (q-13/28)]
  · linarith only [sq_nonneg (q-79/112)]

private lemma works₃ : Works 1.5 1.53 := by
  apply works_of_endpoints
  intro q _ hq
  constructor
  · linarith only [sq_nonneg (q-23/28)]
  · linarith only [sq_nonneg (q-1), hq]

private lemma parameters {z : ℝ} (hz : 1.25 ≤ z) (hz' : z ≤ 4.9) :
    ∃ l v : ℝ, 0 < l ∧ l ≤ 1.5 ∧ 1 ≤ v ∧ v ≤ 2 ∧ Works l v ∧
      0.3986*z^2 ≤ 2*l*(z-0.39)-l^2*(v+l/12) := by
  rcases le_total z 2.05 with h | h
  · exact ⟨0.68,1.08,by norm_num, by norm_num, by norm_num, by norm_num, works₁,
      by linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h), hz, h]⟩
  rcases le_total z 3 with h' | h'
  · exact ⟨1,1.3,by norm_num, by norm_num, by norm_num, by norm_num, works₂,
      by linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'), h, h']⟩
  exact ⟨1.5,1.53,by norm_num, by norm_num, by norm_num, by norm_num, works₃,
    by linarith only [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hz'), h', hz']⟩

private lemma cost_gap {N s q θ : ℝ} (hs : 1 ≤ s) (hs' : s ≤ N)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : θ ≤ 1) :
    q*(0.35+0.70*q+0.55*(1/N)) ≤ 0.708+1.1/s-mixedEnvelope θ s q := by
  let p := 1-q/2
  have hp : 0 ≤ p := by unfold p; linarith
  have hs₀ := zero_lt_one.trans_le hs
  have h₁ : 1.1*p*θ/s ≤ 1.1*p/s :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) ht) hs₀.le
  have h₂ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hs₀ hs') hq
  have h₃ : halfRoot*(p-q^2) ≤ 0.708-0.35*q-0.70*q^2 := by
    unfold p
    linarith only [halfRoot_bounds.2, mul_le_mul_of_nonneg_right halfRoot_bounds.1 hq,
      mul_le_mul_of_nonneg_right halfRoot_bounds.1 (sq_nonneg q), sq_nonneg q, hq]
  have h₄ : 1.1/s - 1.1*p/s = 0.55*(q*(1/s)) := by unfold p; ring
  have h₅ : mixedEnvelope θ s q ≤ halfRoot*(p-q^2)+1.1*p*θ/s := min_le_right _ _
  linarith only [h₁,h₂,h₃,h₄,h₅]

private lemma multiplier {N s X l : ℝ} (hN : 20/9 ≤ N) (hX : N+0.81 ≤ X)
    (hl : 0 < l) (hl' : l ≤ 1.5) (hs : 1 ≤ s) (hs' : s ≤ N) :
    (l/X)*(1+l/X/2)^2 * (s+(0.708+1.1/s)) ≤
      (N+0.81)/X * (l*(1+(l+0.3)*(1/N))) := by
  have hn : 0 < N := by linarith
  have hx : 0 < X := by linarith
  have hs₀ := zero_lt_one.trans_le hs
  have htop : s+(0.708+1.1/s) ≤ N+(0.708+1.1/N) := by
    have hsl : 0 ≤ N*s-1.1 := by nlinarith
    field_simp
    linarith only [mul_nonneg hsl (sub_nonneg.mpr hs')]
  have hheight : s+(0.708+1.1/s) ≤ (N+0.81)*(1+0.3/N) := by
    refine htop.trans ?_
    field_simp
    linarith
  have hsquare : (1+l/X/2)^2 ≤ 1+l/(N+0.3) := by
    have haux : (4*X+l)*(N+0.3) ≤ 4*X^2 := by
      linarith only [mul_le_mul_of_nonneg_left hX hx.le, mul_le_mul_of_nonneg_right hl'
        (show 0 ≤ N+0.3 by positivity), hX, hN]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left haux hl.le]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hsquare (by positivity : 0 ≤ l/X))
    hheight (by positivity) (by positivity)).trans_eq (by field_simp; ring)

lemma moderate_parameters {N X z : ℝ} (hN : 20/9 ≤ N) (hX : N+0.81 ≤ X)
    (hz : 1.25 ≤ z) (hz' : z ≤ 4.9) :
    ∃ l v : ℝ, 0 < l ∧ 1 ≤ v ∧ v ≤ 2 ∧
      0.3986*z^2 ≤ 2*l*(z-0.39)-l^2*(v+l/12) ∧
      ∀ s ∈ Set.Icc (1:ℝ) N, ∀ q ∈ Set.Icc (0:ℝ) 1,
        (q+1-v)*(l/X)*(1+l/X/2)^2*(s+(0.708+1.1/s)) ≤
        (N+0.81)/X*(0.708+1.1/s-mixedEnvelope ((N+0.81)/X) s q) := by
  obtain ⟨l,v,hl,hl',hv,hv',hworks,hz₀⟩ := parameters hz hz'
  refine ⟨l,v,hl,hv,hv',hz₀,?_⟩
  intro s hs q hq
  have hn : 0 < N := by linarith
  have hx : 0 < X := by linarith
  have ht : (N+0.81)/X ≤ 1 := (div_le_one hx).mpr hX
  have hcost := cost_gap hs.1 hs.2 hq.1 hq.2 ht
  have hθ : 0 ≤ (N+0.81)/X := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost hθ)
  have hq₀ := hq.1
  by_cases h : 0 ≤ q+1-v
  · have he := hworks q hq.1 hq.2 (1/N) (by positivity) ((div_le_iff₀ hn).mpr (by linarith))
    linarith only [mul_le_mul_of_nonneg_left (multiplier hN hX hl hl' hs.1 hs.2) h,
      mul_le_mul_of_nonneg_left he hθ]
  · have hs₀ := zero_lt_one.trans_le hs.1
    rw [mul_assoc, mul_assoc]
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans (by positivity)

lemma moderate_rate {M X l v z : ℝ} (hX : 3 ≤ X) (hM : M-X = z-0.39)
    (hl : 0 < l) (hv : 1 ≤ v)
    (he : 0.3986*z^2 ≤ 2*l*(z-0.39)-l^2*(v+l/12)) :
    let t := l/X
    t*X^2+M^2*(-t/(1+v*t+t^2/4)) ≤ -0.3986*z^2 := by
  intro t
  let d := 1+v*t+t^2/4
  have hx : 0 < X := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hv' : 0 < v := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hmain : 2*M*X-X^2*d ≤ M^2/d := by
    rw [le_div_iff₀ hd]
    linarith only [sq_nonneg (M-X*d)]
  have haux : t*X^2 - t*(2*M*X-X^2*d) ≤ -0.3986*z^2 := by
    have hid : t*X^2-t*(2*M*X-X^2*d) = -2*l*(M-X)+l^2*(v+l/(4*X)) := by
      unfold d t
      field_simp
      ring
    rw [hid, hM]
    have hh : l/(4*X) ≤ l/12 := div_le_div_of_nonneg_left hl.le (by norm_num) (by linarith)
    linarith only [he, mul_le_mul_of_nonneg_left hh (sq_nonneg l)]
  change _ + M^2*(-t/d) ≤ _
  rw [show M^2*(-t/d) = -(t*(M^2/d)) by ring]
  linarith only [haux, mul_le_mul_of_nonneg_left hmain ht.le]

end SubGaussian.UnitLower
