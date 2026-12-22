import SingularValueBounds.GeneralUpper.ScalarPower
import Mathlib.Analysis.Convex.Jensen

/-! Uniform scalar estimates, including the transition between the two tilts. -/
open Real MeasureTheory ProbabilityTheory Set
namespace SingularValueBounds.KL.GeneralUpper

private lemma exp_tilt {L : ℝ} (hL : 0 < L) :
    2 * exp (-(5*L/2)) * (5*L) ≤ exp (2-2*L) := by
  have he : (20:ℝ) ≤ exp 3 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 9)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h := Real.add_one_le_exp (L/2-1)
  calc
    _ = 20 * (L/2) * exp (-(5*L/2)) := by ring
    _ ≤ exp 3 * exp (L/2-1) * exp (-(5*L/2)) := by gcongr; linarith
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring

private lemma low_tilt {k : ℕ} {L M : ℝ} (hL : 1 ≤ L)
    (hl : 5*L/2 ≤ (k:ℝ)+1) (hm : 5^k ≤ M)
    (he : 2 * (2*((k:ℝ)+1))^(k+1) * exp (-(k+1:ℝ)) ≤ M) :
    2 * (2*((k:ℝ)+1))^(k+1) * exp (-(k+1:ℝ)) ≤ M*L^k*exp (2-2*L) := by
  let A := 2*((k:ℝ)+1)/5
  let D := 2 * (2*((k:ℝ)+1))^(k+1) * exp (-(k+1:ℝ))
  have hA : 0 < A := by unfold A; positivity
  have hL' : 0 < L := by linarith
  have hD : 0 < D := by unfold D; positivity
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hm
  have ha : D ≤ M*A^k*exp (2-2*A) := by
    calc
      _ = (5*A)^k * (2 * exp (-(5*A/2)) * (5*A)) := by
        unfold D
        rw [show 5*A=2*((k:ℝ)+1) by unfold A; ring, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
        ring
      _ ≤ (5*A)^k * exp (2-2*A) := mul_le_mul_of_nonneg_left (exp_tilt hA) (by positivity)
      _ ≤ _ := by rw [mul_pow]; gcongr
  have heq (x : ℝ) (hx : 0 < x) :
      log (M*x^k*exp (2-2*x)) = log M + k * log x + (2-2*x) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hlog := Real.log_le_log hD ha
  rw [heq A hA] at hlog
  have hcc : ConcaveOn ℝ (Ioi 0) (fun x => k*log x - 2*x) :=
    (strictConcaveOn_log_Ioi.concaveOn.smul (Nat.cast_nonneg (α:=ℝ) k)).sub
      ((convexOn_id (convex_Ioi _)).smul (by norm_num : (0:ℝ) ≤ 2))
  have h := hcc.min_le_of_mem_Icc (mem_Ioi.mpr (zero_lt_one (α:=ℝ))) (mem_Ioi.mpr hA)
    (show L ∈ Icc 1 A from ⟨hL, by unfold A; linarith⟩)
  change D ≤ _
  rw [← Real.log_le_log_iff hD (by positivity), heq L hL']
  simp only [Real.log_one, mul_zero, zero_sub, mul_one] at h
  have hh : log D ≤ log M := Real.log_le_log hD he
  rcases min_le_iff.mp h with hh' | hh' <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

set_option maxHeartbeats 1000000 in
theorem scalar_even {Y : Ω → ℝ} {K : ℝ}
    (h : HasSubgaussianMGF Y ⟨K^2,sq_nonneg K⟩ μ)
    (hK : 1 ≤ K) (hmean : (∫ ω, Y ω ^ 2 ∂μ) = 1)
    {k : ℕ} (hk : 0 < k) {M : ℝ} (hm : 5^k ≤ M)
    (he : 2 * (2*((k:ℝ)+1))^(k+1) * exp (-(k+1:ℝ)) ≤ M) :
    (∫ ω, Y ω^(2*(k+1)) ∂μ) ≤ M*(K^2)^k*(logParameter K)^k := by
  let L := logParameter K
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hL : 1 ≤ L := one_le_logParameter hK
  have hl : 0 < L := by linarith
  have hp : 0 < K := by linarith
  have hscale : exp (2-2*L) = 1/K^2 := by
    rw [show 2-2*L = -(log K+log K) by unfold L logParameter; ring, exp_neg, exp_add,
      exp_log hp, one_div, sq]
  rcases le_total ((k:ℝ)+1) (5*L/2) with h₀|h₀
  · let a := 5*L/2
    have ha : 0 < a-1 := by unfold a; linarith
    have ha' : 0 < a := by linarith
    have ht := tilted_moment h hp hmean hk h₀
    have hb : 2 * exp (-a) ≤ 1/(2*a*K^2) := by
      have hh := exp_tilt hl
      rw [hscale] at hh
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hh
      unfold a
      linarith only [hh]
    have ht' : (a-1)*((∫ ω, Y ω^(2*(k+1)) ∂μ)/(2*a*K^2)^(k+1)) ≤
        (a-1)*(1/(2*a*K^2)) := by
      change (a-1)*((∫ ω, Y ω^(2*(k+1)) ∂μ)/(2*a*K^2)^(k+1)) ≤ 2*k*exp (-a) + (a-1-k)/(2*a*K^2) at ht
      refine ht.trans ((add_le_add (show 2*k*exp (-a) ≤ k*(1/(2*a*K^2)) by
        linarith only [mul_le_mul_of_nonneg_left hb hk'.le]) le_rfl).trans (le_of_eq ?_))
      ring
    have ht'' := (mul_le_mul_iff_right₀ ha).mp ht'
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ (2*a*K^2) k] at ht''
    have hs := (mul_le_mul_iff_left₀ (by positivity : 0 < 2*a*K^2)).mp ht''
    refine hs.trans ?_
    rw [show 2*a*K^2 = 5*K^2*L by unfold a; ring, mul_pow, mul_pow]
    gcongr
  · have ht := tilted_moment h hp hmean hk (le_refl ((k:ℝ)+1))
    have hh := low_tilt hL h₀ hm he
    rw [hscale] at hh
    rw [show (k:ℝ)+1-1 = k by ring, sub_self, zero_div, add_zero, mul_comm (2:ℝ) k,
      mul_assoc (k:ℝ) 2, mul_le_mul_iff_right₀ hk', div_le_iff₀ (by positivity)] at ht
    refine ht.trans ?_
    rw [mul_pow (2*((k:ℝ)+1)), pow_succ (K^2)]
    have ha := mul_le_mul_of_nonneg_right hh (show 0 ≤ (K^2)^k * K^2 by positivity)
    change _ ≤ M * (K^2)^k * L^k
    rw [show M*L^k*(1/K^2)*((K^2)^k*K^2) = M*(K^2)^k*L^k by field_simp] at ha
    linarith only [ha]

end SingularValueBounds.KL.GeneralUpper
