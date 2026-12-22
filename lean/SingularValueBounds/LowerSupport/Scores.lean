import SingularValueBounds.LowerSupport.ScorePoint

/-! A determinant support and its score give the two entropy tests. -/
open Real
namespace SingularValueBounds.LowerSupport
open KL

private lemma ordinary_log {t M K L : ℝ} (ht : 0 < t) (hM : 0 < M)
    (hK : 0 < K) (hL : 0 < L) :
    log (M*K^2*L) ≤ log (M/t) + 2*log K + t*L-1 := by
  have h := log_le_sub_one_of_pos (mul_pos ht hL)
  rw [Real.log_mul ht.ne' hL.ne'] at h
  rw [Real.log_mul (by positivity) hL.ne', Real.log_mul hM.ne' (by positivity),
    Real.log_div hM.ne' ht.ne', log_pow, Nat.cast_ofNat]
  linarith

set_option maxHeartbeats 1000000 in
theorem score_sound {r : Support} {uLo uHi vLo M g : ℕ}
    (hc : scoreCheck r uLo uHi vLo M g = true) (hv : r.Valid)
    {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (h2 : ∑ i,x i^2=1)
    (ha : scaled r.m0 ≤ normalizedUpperMean x) (hb : normalizedUpperMean x ≤ scaled r.m1)
    (hvar : scaled vLo ≤ (∑ i,x i^4)-(normalizedUpperMean x)^2)
    {K L : ℝ} (hK : 0 < K) (hL : 0 < L) (hLK : L = 1+log K)
    (hlo : scaled uLo ≤ 1/L) (hhi : 1/L ≤ scaled uHi) (hM : 0 < scaled M) :
    0 < scaled r.θ ∧
    (∀ i, coef (scaled r.θ) (scaled r.ν) (normalizedUpperMean x) (x i) < 1) ∧
    (r.d = 0 → J x (scaled r.θ) (scaled r.ν) + log (scaled M*K^2*L) ≤
      scaled r.θ * L * scaled g) ∧
    (r.d ≠ 0 → J x (scaled r.θ) (scaled r.ν) + prior x (scaled r.θ) (scaled r.d) +
      log (K^2) ≤ scaled r.θ * L * scaled g) := by
  obtain ⟨hθ,hmid,ht⟩ := interpolate_score hc hlo hhi
  rw [scaled_cast] at ha hb
  obtain ⟨hg,_,hbound⟩ := hv hn x hx h2 ha hb
  simp only [← scaled_cast] at hg hbound
  refine ⟨hθ, fun i => sub_pos.mp (hg i), ?_⟩
  have hw : 0 ≤ scaled r.w := by unfold scaled; positivity
  have hh := hbound.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_left hvar hw) _).trans
    (rounded_height r vLo))
  have hh' := mul_le_mul_of_nonneg_right ht hL.le
  rw [add_mul,mul_assoc _ (1/L), one_div, inv_mul_cancel₀ hL.ne',mul_one] at hh'
  constructor
  · intro hd
    obtain ⟨hm,hlog⟩ := hmid hd
    rw [if_pos hd,add_zero] at hh
    rw [if_pos hd,if_pos hd] at hh'
    linarith only [ordinary_log hm hM hK hL,hlog,hLK,hh,hh']
  · intro hd
    rw [if_neg hd] at hh
    rw [if_neg hd,if_neg hd] at hh'
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith only [hh,hh',hLK]

end SingularValueBounds.LowerSupport
