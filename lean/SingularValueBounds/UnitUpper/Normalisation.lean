import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling
import SingularValueBounds.UnitUpper.Laguerre

/-! # The logarithmic normalisation and the Gamma estimates -/

namespace SubGaussian.UpperTails

section GammaBound

open Real Filter Topology Stirling Real.BohrMollerup

private noncomputable def remainder (x : ℝ) :=
  log (Gamma x) - log (√(2 * π)) - (x - 1 / 2) * log x + x

private lemma log_gamma_add_one {x : ℝ} (hx : 0 < x) :
    log (Gamma (x + 1)) = log (Gamma x) + log x := by
  rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne', add_comm]

private lemma remainder_seq {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    remainder (x + (n + 1 : ℕ)) =
      log (Gamma x) - logGammaSeq x n + (log (stirlingSeq n) - log (√π)) +
        ((x + 1) - (n * log (1 + (x + 1) / n) + (x + 1 / 2) * log (1 + (x + 1) / n))) := by
  have h := f_add_nat_eq (f := fun t => log (Gamma t)) (fun h => log_gamma_add_one h)
    hx (n + 1)
  have hl : log (x + (n + 1 : ℕ)) = log n + log (1 + (x + 1) / n) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  unfold remainder logGammaSeq
  rw [h, hl, log_stirlingSeq_formula, log_div (by positivity) (exp_pos _).ne', log_exp,
    log_sqrt (by positivity), log_sqrt (by positivity),
    log_mul (by norm_num) (by positivity), log_mul (by norm_num) (by positivity)]
  push_cast
  ring

/-- The log-Gamma limit and ordinary Stirling formula imply convergence of the
logarithmic remainder along the sequence x + n + 1. -/
private lemma remainder_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => remainder (x + (n + 1 : ℕ))) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ => log (1 + (x + 1) / n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (x + 1)).const_add 1).log
      (by norm_num)
  have h₁ := (tendsto_mul_log_one_add_div_atTop (x + 1)).comp tendsto_natCast_atTop_atTop
  have h₂ := tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have h₃ := (tendsto_log_gamma hx).const_sub (log (Gamma x))
  have h := (h₃.add (h₂.sub_const (log (√π)))).add
    ((h₁.add (h₀.const_mul (x + 1 / 2))).const_sub (x + 1))
  simp only [sub_self, mul_zero, add_zero] at h
  exact h.congr' (eventually_atTop.mpr ⟨1, fun _ hn => (remainder_seq hx hn).symm⟩)

/-- The tail of the log series gives the change over one unit step. -/
private lemma remainder_step_series {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (1 / (2 * x + 1) ^ 2) ^ (k + 1) / (2 * (k + 1 : ℕ) + 1 : ℝ))
      (remainder x - remainder (x + 1)) := by
  let f (k : ℕ) := (1 / (2 * x + 1) ^ 2) ^ k / (2 * k + 1 : ℝ)
  change HasSum (fun k => f (k + 1)) _
  rw [hasSum_nat_add_iff]
  convert! (hasSum_log_one_add_inv hx).mul_left (x + 1 / 2) using 1
  · funext k
    unfold f
    rw [pow_succ _ (2 * k), pow_mul, div_pow (1 : ℝ) (2 * x + 1) 2, one_pow]
    generalize (1 / (2 * x + 1)^2)^k = t
    field_simp
  · have hl : log (1 + x⁻¹) = log (x + 1) - log x := by
      rw [← log_div (by positivity) hx.ne']
      congr 1
      field_simp
    unfold remainder
    rw [hl, log_gamma_add_one hx]
    simp only [Finset.sum_range_one, f, pow_zero, Nat.cast_zero, mul_zero, zero_add, div_one]
    ring

private lemma remainder_step {x : ℝ} (hx : 0 < x) :
    0 ≤ remainder x - remainder (x + 1) ∧
      remainder x - remainder (x + 1) ≤ 1 / (12 * x) - 1 / (12 * (x + 1)) := by
  have hs := remainder_step_series hx
  refine ⟨hs.nonneg (fun k => by positivity), ?_⟩
  let r := 1 / (2 * x + 1) ^ 2
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one (by positivity)).mpr
    (one_lt_pow₀ (by linarith) (by decide))
  have hsum := ((hasSum_geometric_of_lt_one hr hr').mul_right r).div_const 3
  refine le_trans (hasSum_le (fun k => ?_) hs hsum) ?_
  · rw [pow_succ]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · apply le_of_eq
    have hden : 1 - r = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
      unfold r
      field_simp
      ring
    rw [hden]
    unfold r
    field_simp
    ring

private lemma remainder_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ remainder x ∧ remainder x ≤ 1 / (12 * x) := by
  have hs (n : ℕ) : remainder (x + n) ≤ remainder x ∧
      remainder x ≤ 1 / (12 * x) + remainder (x + n) := by
    suffices h : remainder (x + n) ≤ remainder x ∧
        remainder x ≤ 1 / (12 * x) - 1 / (12 * (x + n)) + remainder (x + n) by
      exact ⟨h.1, h.2.trans (add_le_add_left (sub_le_self _ (by positivity)) _)⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have h := remainder_step (by positivity : 0 < x + n)
      constructor <;> linarith only [h.1, h.2, ih.1, ih.2]
  have h := remainder_tendsto hx
  refine ⟨le_of_tendsto h (Eventually.of_forall fun n => (hs (n+1)).1), ?_⟩
  have h' := h.const_add (1 / (12 * x))
  rw [add_zero] at h'
  exact ge_of_tendsto h' (Eventually.of_forall fun n => (hs (n+1)).2)

private lemma log_gamma_leading {x : ℝ} (hx : 0 < x) :
    log (√(2 * π) * x ^ (x - 1/2) * exp (-x)) = log (Gamma x) - remainder x := by
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hx, log_exp]
  unfold remainder
  ring

/-- Lower Stirling bound for the Gamma function at every positive real argument. -/
theorem gamma_lower (x : ℝ) (hx : 0 < x) :
    √(2 * π) * x ^ (x - 1/2) * exp (-x) ≤ Gamma x := by
  rw [← log_le_log_iff (by positivity) (Gamma_pos_of_pos hx), log_gamma_leading hx]
  exact sub_le_self _ (remainder_bounds hx).1

/-- Upper Stirling bound with the correction used. -/
theorem gamma_upper (x : ℝ) (hx : 0 < x) :
    Gamma x ≤ √(2 * π) * x ^ (x - 1/2) * exp (-x) * exp (1 / (12 * x)) := by
  rw [← log_le_log_iff (Gamma_pos_of_pos hx) (by positivity),
    log_mul (by positivity) (by positivity), log_gamma_leading hx, log_exp]
  linarith only [(remainder_bounds hx).2]

end GammaBound

section Normalisation

open Polynomial Real Set Filter Topology

variable {m n k : ℕ} {x r : ℝ}

private noncomputable def H (k n : ℕ) (x : ℝ) : ℝ :=
  x * (derivative (evolve k (X ^ n))).eval x / (evolve k (X ^ n)).eval x

/-- The logarithmic derivatives satisfy a scalar recurrence in the number of rows. -/
private lemma H_step (hn : 1 ≤ n) (hnm : n ≤ m) (hx : (√m + √n) ^ 2 ≤ x)
    (hk : k + 1 ≤ m) :
    (H (k + 1) n x - n) * (x - H k n x) = (k + 1 : ℕ) * H k n x := by
  have hp := (evolve_X_pow_bounds hn hnm (Nat.le_of_succ_le hk) hx).1
  have hq := (evolve_X_pow_bounds hn hnm hk hx).1
  have h := congrArg (fun p : Polynomial ℝ => p.eval x) (evolve_X_pow_derivative k n)
  simp only [eval_mul, eval_add, eval_X, eval_natCast] at h
  unfold H
  rw [h]
  have hdiff : x - x * (derivative (evolve k (X ^ n))).eval x / (evolve k (X ^ n)).eval x =
      x * (evolve (k+1) (X ^ n)).eval x / (evolve k (X ^ n)).eval x := by
    rw [evolve_succ, eval_sub]
    field_simp
  rw [hdiff]
  field_simp
  ring

/-- A discrete comparison of the derivative gap with an affine function of k.
This gives the normalisation estimate without differentiating the recurrence. -/
private lemma H_gap (hn : 1 ≤ n) (hnm : n ≤ m) (hx : (√m + √n) ^ 2 ≤ x)
    {h Δ : ℝ} (hd : 0 < Δ) (hh : n ≤ h)
    (hstat : (h - n) * (x - h) = m * h)
    (hgap : x - h = (m + h - n) + Δ)
    (hhi : ∀ i ≤ m, H i n x ≤ h) (hk : k ≤ m) :
    (h - H k n x) * Δ ^ 2 ≤ (m - (k : ℝ)) * h * Δ + (h - n) * x := by
  have hm : (0 : ℝ) ≤ m := by positivity
  have hA : 0 ≤ (m : ℝ) + h - n := by linarith
  have hD : 0 < x - h := by linarith
  have hpair : ((m : ℝ) + h - n) * h = (h - n) * x := by linarith only [hstat]
  induction k with
  | zero =>
    have hbase : H 0 n x = n := by
      have hp := (evolve_X_pow_bounds hn hnm (Nat.zero_le _) hx).1
      unfold H
      rw [div_eq_iff hp.ne']
      have ht := congrArg (fun q : Polynomial ℝ => q.eval x) (laguerre_derivative 0 n)
      simpa only [eval_mul, eval_add, eval_X, eval_natCast, Nat.cast_zero, zero_mul, add_zero] using ht
    rw [hbase, Nat.cast_zero, sub_zero]
    have h₁ : (h - n) * Δ ≤ m * h :=
      (mul_le_mul_of_nonneg_left (by linarith : Δ ≤ x - h) (sub_nonneg.mpr hh)).trans_eq hstat
    linarith only [mul_le_mul_of_nonneg_right h₁ hd.le,
      mul_nonneg (sub_nonneg.mpr hh) (le_trans (sq_nonneg _) hx)]
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
    have hstep := H_step hn hnm hx hk
    have hbound : (h - H (k+1) n x) * (x - h) ≤
        (m - ((k+1 : ℕ) : ℝ)) * h + (m + h - n) * (h - H k n x) := by
      have ha := add_le_add hk' (hhi _ hk)
      linarith only [hstep, hstat, mul_le_mul_of_nonneg_right ha
        (sub_nonneg.mpr (hhi _ (Nat.le_of_succ_le hk)))]
    apply le_of_mul_le_mul_left _ hD
    calc
      _ ≤ ((m - ((k+1 : ℕ) : ℝ)) * h + (m + h - n) * (h - H k n x)) * Δ ^ 2 := by
        rw [← mul_assoc, mul_comm (x - h)]
        exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
      _ ≤ (m - ((k+1 : ℕ) : ℝ)) * h * Δ ^ 2 +
          (m + h - n) * ((m - (k : ℝ)) * h * Δ + (h - n) * x) := by
        rw [add_mul, mul_assoc (m + h - n)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hprev hA) _
      _ = _ := by
        rw [hgap]
        push_cast
        linarith only [congrArg (fun z => z * Δ) hpair]

/-- Parametrise x by the smaller reciprocal root r of (scales). -/
private noncomputable def edgeX (m n : ℕ) (r : ℝ) :=
  (√m + √n * r) * (√m * r + √n) / r

private noncomputable def edgeH (m n : ℕ) (r : ℝ) := (n : ℝ) + √m * √n * r

private noncomputable def edgeD (m n : ℕ) (r : ℝ) := √m * √n * (1 - r ^ 2) / r

private noncomputable def beta (m n : ℕ) (r : ℝ) := √n * r / (√m + √n * r)

private lemma edgeX_ge (m n : ℕ) (hr : 0 < r) : (√m + √n)^2 ≤ edgeX m n r := by
  unfold edgeX
  rw [le_div_iff₀ hr]
  linarith only [mul_nonneg (show 0 ≤ √m * √n by positivity) (sq_nonneg (1 - r))]

private lemma edgeX_alt (m n : ℕ) (hr : 0 < r) :
    edgeX m n r = m + n + √m * √n * (r + 1 / r) := by
  unfold edgeX
  field_simp
  linarith only [congrArg (fun z => z * r) (sq_sqrt (Nat.cast_nonneg m)),
    congrArg (fun z => z * r) (sq_sqrt (Nat.cast_nonneg n))]

private lemma edgeX_mul_beta (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) :
    edgeX m n r * beta m n r = edgeH m n r := by
  have hm := hn.trans hnm
  unfold edgeX beta edgeH
  field_simp
  linarith only [sq_sqrt (Nat.cast_nonneg n)]

private lemma edgeX_stat (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) :
    edgeX m n r = n / beta m n r + m / (1 - beta m n r) := by
  have hm := hn.trans hnm
  unfold beta
  rw [show 1 - √n*r/(√m + √n*r) = √m/(√m + √n*r) by field_simp; ring]
  unfold edgeX
  field_simp
  linarith only [congrArg (fun z => z * √n * r) (sq_sqrt (Nat.cast_nonneg m)),
    congrArg (fun z => √m * z) (sq_sqrt (Nat.cast_nonneg n))]

private lemma edgeStationarity (m n : ℕ) (hr : 0 < r) :
    (edgeH m n r - n) * (edgeX m n r - edgeH m n r) = m * edgeH m n r ∧
      edgeX m n r - edgeH m n r = m + edgeH m n r - n + edgeD m n r := by
  unfold edgeH edgeD
  rw [edgeX_alt m n hr]
  constructor
  · field_simp
    linarith only [congrArg (fun z => z * (√n) ^ 2 * r) (sq_sqrt (Nat.cast_nonneg m)),
      congrArg (fun z => (m : ℝ) * z * r) (sq_sqrt (Nat.cast_nonneg n))]
  · field_simp
    ring

private lemma H_le (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hk : k ≤ m) :
    H k n (edgeX m n r) ≤ edgeH m n r := by
  unfold H
  rw [div_le_iff₀ (evolve_X_pow_bounds hn hnm hk (edgeX_ge m n hr)).1]
  exact laguerre_slope hn hnm hk hr (by rw [edgeX, div_mul_cancel₀ _ hr.ne'])

private lemma edgeD_pos (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1) :
    0 < edgeD m n r := by
  have hm := hn.trans hnm
  have h : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide))
  unfold edgeD
  positivity

private lemma edge_gap (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1) :
    (edgeH m n r - H m n (edgeX m n r)) * edgeD m n r ^ 2 ≤
      √m * √n * r * edgeX m n r := by
  have hx := edgeX_ge m n hr
  obtain ⟨hstat,hgap⟩ := edgeStationarity m n hr
  have h := H_gap hn hnm hx (edgeD_pos hn hnm hr hr')
    (by unfold edgeH; simp; positivity) hstat hgap (fun _ hk => H_le hn hnm hr hk) le_rfl
  simpa only [sub_self, zero_mul, zero_add, edgeH, add_sub_cancel_left] using h

private lemma edgeX_deriv (m n : ℕ) (hr : 0 < r) :
    HasDerivAt (edgeX m n) (-edgeD m n r / r) r := by
  have h₁ := ((hasDerivAt_id' r).const_mul (√n)).const_add (√m)
  have h₂ := ((hasDerivAt_id' r).const_mul (√m)).add_const (√n)
  convert! (h₁.mul h₂).div (hasDerivAt_id' r) hr.ne' using 1
  unfold edgeD
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- Difference between the logarithm of the polynomial and the stationary exponent,
with the logarithmic correction moved to the left. -/
private noncomputable def error (m n : ℕ) (r : ℝ) :=
  let x := edgeX m n r
  let t := beta m n r
  log ((evolve m (X ^ n)).eval x) - x * t + n * log t - m * log (1 - t) + log (1 - r ^ 2) / 2

private lemma error_deriv (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt (error m n)
      ((edgeH m n r - H m n (edgeX m n r)) * edgeD m n r / (r * edgeX m n r)
       - r / (1 - r ^ 2)) r := by
  have hm := hn.trans hnm
  have hp := (evolve_X_pow_bounds hn hnm le_rfl (edgeX_ge m n hr)).1
  have hx₀ : 0 < edgeX m n r := by unfold edgeX; positivity
  have ht₀ : 0 < beta m n r := by unfold beta; positivity
  have ht₁ : 0 < 1 - beta m n r := sub_pos.mpr (by
    unfold beta
    rw [div_lt_one (by positivity)]
    linarith [show 0 < √m by positivity])
  have hb₀ : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide))
  have hx := edgeX_deriv m n hr
  have ht : DifferentiableAt ℝ (beta m n) r := by unfold beta; fun_prop (disch := positivity)
  have hp' := ((evolve m (X ^ n)).hasDerivAt (edgeX m n r)).comp r hx
  have ht' := ht.hasDerivAt
  have hd := ((hp'.log hp.ne').sub (hx.mul ht')).add
    ((ht'.log ht₀.ne').const_mul (n : ℝ))
  have hd' := (hd.sub (((ht'.const_sub 1).log ht₁.ne').const_mul (m : ℝ))).add
    ((((hasDerivAt_pow 2 r).const_sub 1).log hb₀.ne').div_const 2)
  convert! hd' using 1
  rw [← edgeX_mul_beta hn hnm hr]
  unfold H
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have he := congrArg (fun z => z * deriv (beta m n) r) (edgeX_stat hn hnm hr)
  rw [he, mul_div_assoc (edgeX m n r), ← mul_sub, mul_assoc (edgeX m n r),
    mul_comm r (edgeX m n r), mul_div_mul_left _ _ hx₀.ne']
  ring

private lemma error_antitone (hn : 1 ≤ n) (hnm : n ≤ m) :
    AntitoneOn (error m n) (Ioo 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun _ hr => (error_deriv hn hnm hr.1 hr.2).continuousAt.continuousWithinAt) ?_ ?_ <;>
    rw [isOpen_Ioo.interior_eq]
  · exact fun _ hr => (error_deriv hn hnm hr.1 hr.2).differentiableAt.differentiableWithinAt
  · intro r hr
    obtain ⟨hr, hr'⟩ := hr
    have hm := hn.trans hnm
    have h₀ : 0 < edgeX m n r := by unfold edgeX; positivity
    have hb : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide))
    rw [(error_deriv hn hnm hr hr').deriv, sub_nonpos, div_le_div_iff₀ (by positivity) hb]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < √m * √n / r)
    refine le_trans (le_of_eq ?_) ((edge_gap hn hnm hr hr').trans_eq ?_)
    · unfold edgeD
      ring
    · field_simp

private lemma evolve_le (hn : 1 ≤ n) (hnm : n ≤ m) (hk : k ≤ m)
    (hx : (√m + √n)^2 ≤ x) : (evolve k (X ^ n)).eval x ≤ x ^ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.le_of_succ_le hk
    rw [evolve_succ, eval_sub]
    exact (sub_le_self _ (evolve_X_pow_bounds hn hnm h hx).2.1).trans (ih h)

/-- A continuous majorant at r = 0. It suffices to bound the polynomial
by x^n, so there is no need to take a limit of its logarithm at infinity. -/
private noncomputable def majorant (m n : ℕ) (r : ℝ) :=
  -edgeH m n r + n * log (edgeH m n r) - m * log (1 - beta m n r)

private lemma error_le_majorant (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1) :
    error m n r ≤ majorant m n r := by
  have hm := hn.trans hnm
  have ht : 0 < beta m n r := by unfold beta; positivity
  have hx₀ : 0 < edgeX m n r := by unfold edgeX; positivity
  have hx := edgeX_ge m n hr
  have hp := (evolve_X_pow_bounds hn hnm le_rfl hx).1
  have hlog := log_le_log hp (evolve_le hn hnm le_rfl hx)
  rw [log_pow] at hlog
  have hb : log (1 - r ^ 2) ≤ 0 :=
    log_nonpos (sub_nonneg.mpr (pow_le_one₀ hr.le hr'.le)) (sub_le_self _ (sq_nonneg r))
  unfold error majorant
  dsimp only
  rw [← edgeX_mul_beta hn hnm hr, log_mul hx₀.ne' ht.ne']
  linarith only [hlog, hb]

private lemma error_le (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1) :
    error m n r ≤ n * log (n / exp 1) := by
  have hm := hn.trans hnm
  have hβ : beta m n 0 = 0 := by simp [beta]
  have hh : edgeH m n 0 = n := by simp [edgeH]
  have hc : ContinuousAt (majorant m n) 0 := by
    have h₁ : ContinuousAt (edgeH m n) 0 := by unfold edgeH; fun_prop
    have h₂ : ContinuousAt (beta m n) 0 := by unfold beta; fun_prop (disch := positivity)
    refine (h₁.neg.add (continuousAt_const.mul (h₁.log ?_))).sub
      (continuousAt_const.mul ((continuousAt_const.sub h₂).log ?_))
    · rw [hh]; positivity
    · simp [hβ]
  have hlim : Tendsto (majorant m n) (𝓝[>] 0) (𝓝 (n * log (n / exp 1))) := by
    have he : majorant m n 0 = n * log (n / exp 1) := by
      unfold majorant
      rw [hh, hβ, log_div (by positivity) (by positivity), log_exp, sub_zero, log_one]
      ring
    rw [← he]
    exact hc.continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  exact (error_antitone hn hnm ⟨ht.1, ht.2.trans hr'⟩ ⟨hr, hr'⟩ ht.2.le).trans
    (error_le_majorant hn hnm ht.1 (ht.2.trans hr'))

/-- Upper bound after normalisation. The stationary
point β is β₋, and the polynomial is the mean characteristic polynomial. -/
theorem normalisation {s : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let r := edgeRatio m n s
    let x := (√m + √n + s) ^ 2
    let β := (n + √m * √n * r) / x
    log ((evolve m (X ^ n)).eval x) ≤
      n * log (n / exp 1) + (x * β - n * log β + m * log (1 - β)) -
        1 / 2 * log (1 - r ^ 2) := by
  intro r x β
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hx : edgeX m n r = x := (div_eq_iff hr.ne').mpr (edgeRatio_threshold hn hnm hs)
  have hβ : beta m n r = β := by
    unfold β
    rw [eq_div_iff (by unfold x; positivity), mul_comm, ← hx]
    exact edgeX_mul_beta hn hnm hr
  have h := error_le hn hnm hr hr'
  change error m n r ≤ _ at h
  unfold error at h
  dsimp only at h
  rw [hx, hβ] at h
  linarith only [h]

private noncomputable def residual (m n : ℕ) (r : ℝ) :=
  error m n r - log (1-r^2)/2

private lemma residual_monotone (hn : 1 ≤ n) (hnm : n ≤ m) :
    MonotoneOn (residual m n) (Ioo 0 1) := by
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (residual m n)
        ((edgeH m n t - H m n (edgeX m n t)) * edgeD m n t / (t * edgeX m n t)) t := by
    have hb := sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by decide : 2 ≠ 0))
    convert! (error_deriv hn hnm ht.1 ht.2).sub
      ((((hasDerivAt_pow 2 t).const_sub 1).log hb.ne').div_const 2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_ <;>
    rw [isOpen_Ioo.interior_eq]
  · exact fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t ht).deriv]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (H_le hn hnm ht.1 le_rfl))
      (edgeD_pos hn hnm ht.1 ht.2).le)
      (mul_nonneg ht.1.le ((sq_nonneg _).trans (edgeX_ge m n ht.1)))

private lemma minor_bound (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hk : k ≤ m) :
    (1 - beta m n r) ^ k * edgeX m n r ^ n ≤ (evolve k (X ^ n)).eval (edgeX m n r) := by
  have hm := hn.trans hnm
  have hx : 0 < edgeX m n r := by unfold edgeX; positivity
  have hb : 0 < 1 - beta m n r := sub_pos.mpr (by
    unfold beta
    rw [div_lt_one (by positivity)]
    linarith [show 0 < √m by positivity])
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    have h := H_le hn hnm hr hk'
    unfold H at h
    rw [div_le_iff₀ (evolve_X_pow_bounds hn hnm hk' (edgeX_ge m n hr)).1,
      ← edgeX_mul_beta hn hnm hr, mul_assoc] at h
    rw [pow_succ', mul_assoc, evolve_succ, eval_sub]
    refine (mul_le_mul_of_nonneg_left (ih hk') hb.le).trans ?_
    linarith only [le_of_mul_le_mul_left h hx]

private noncomputable def minorant (m n : ℕ) (r : ℝ) :=
  -edgeH m n r + n * log (edgeH m n r) + log (1 - r ^ 2) / 2

private lemma minorant_le_error (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) :
    minorant m n r ≤ error m n r := by
  have hm := hn.trans hnm
  have ht : 0 < beta m n r := by unfold beta; positivity
  have hx : 0 < edgeX m n r := by unfold edgeX; positivity
  have hb : 0 < 1 - beta m n r := sub_pos.mpr (by
    unfold beta
    rw [div_lt_one (by positivity)]
    linarith [show 0 < √m by positivity])
  have hlog := log_le_log (by positivity) (minor_bound hn hnm hr le_rfl)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hlog
  unfold error minorant
  dsimp only
  rw [← edgeX_mul_beta hn hnm hr, log_mul hx.ne' ht.ne']
  linarith only [hlog]

private lemma lower_from_monotone (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1)
    {M : ℝ → ℝ} (hM : MonotoneOn M (Ioo 0 1))
    (heM : ∀ t ∈ Ioo (0:ℝ) 1, error m n t ≤ M t) :
    n * log (n / exp 1) ≤ M r := by
  have hh : edgeH m n 0 = n := by simp [edgeH]
  have hc : ContinuousAt (minorant m n) 0 := by
    have h₁ : ContinuousAt (edgeH m n) 0 := by unfold edgeH; fun_prop
    refine (h₁.neg.add (continuousAt_const.mul (h₁.log ?_))).add (by fun_prop (disch := norm_num))
    rw [hh]; positivity
  have he : minorant m n 0 = n * log (n / exp 1) := by
    unfold minorant
    rw [hh, log_div (by positivity) (by positivity), log_exp]
    simp
    ring
  rw [← he]
  apply le_of_tendsto (show Tendsto (minorant m n) (𝓝[>] (0 : ℝ)) (𝓝 (minorant m n 0)) from hc.continuousWithinAt)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have ht' := ht.2.trans hr'
  exact ((minorant_le_error hn hnm ht.1).trans (heM t ⟨ht.1,ht'⟩)).trans
    (hM ⟨ht.1, ht'⟩ ⟨hr, hr'⟩ ht.2.le)

private lemma residual_lower (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1) :
    n * log (n / exp 1) ≤ residual m n r := by
  apply lower_from_monotone hn hnm hr hr' (residual_monotone hn hnm)
  rintro t ⟨ht, ht'⟩
  have hb : log (1 - t ^ 2) ≤ 0 :=
    log_nonpos (sub_nonneg.mpr (pow_le_one₀ ht.le ht'.le)) (sub_le_self _ (sq_nonneg t))
  unfold residual
  linarith only [hb]

/-- Lower bound on the polynomial after normalisation. The stationary
point β is β₋, and the polynomial is the mean characteristic polynomial. -/
theorem normalisation_lower {s : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let r := edgeRatio m n s
    let x := (√m + √n + s) ^ 2
    let β := (n + √m * √n * r) / x
    n * log (n / exp 1) + (x * β - n * log β + m * log (1 - β)) ≤
      log ((evolve m (X ^ n)).eval x) := by
  intro r x β
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hx : edgeX m n r = x := (div_eq_iff hr.ne').mpr (edgeRatio_threshold hn hnm hs)
  have hβ : beta m n r = β := by
    unfold β
    rw [eq_div_iff (by unfold x; positivity), mul_comm, ← hx]
    exact edgeX_mul_beta hn hnm hr
  have h := residual_lower hn hnm hr hr'
  change _ ≤ residual m n r at h
  unfold residual error at h
  dsimp only at h
  rw [hx, hβ] at h
  linarith only [h]

/-- The differential equation of the mean polynomial follows from one
additional row update. -/
private lemma laguerre_ode (m n : ℕ) (x : ℝ) :
    let p := evolve m (X ^ n)
    x * p.derivative.derivative.eval x + (m - (n : ℝ) + 1 - x) * p.derivative.eval x +
      n * p.eval x = 0 := by
  have h := congrArg (fun q : Polynomial ℝ => q.eval x) (evolve_X_pow_derivative m n)
  rw [evolve_succ, map_sub] at h
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_natCast, eval_one, Nat.cast_succ] at h
  linarith only [h]

private lemma H_derivative {h Δ : ℝ} (hx : 0 < x)
    (hp : 0 < (evolve m (X ^ n)).eval x) (hstat : (h - n) * (x - h) = m * h)
    (hgap : x - h = (m + h - n) + Δ) :
    HasDerivAt (H m n) (-(h - H m n x) * (Δ + (h - H m n x)) / x) x := by
  let p := evolve m (X ^ n)
  have he := (((hasDerivAt_id' x).mul (p.derivative.hasDerivAt x)).div
    (p.hasDerivAt x) hp.ne')
  convert! he using 1
  change -(h - x * p.derivative.eval x / p.eval x) *
      (Δ + (h - x * p.derivative.eval x / p.eval x)) / x = _
  have hp' : 0 < p.eval x := hp
  have h₁ : x * p.derivative.derivative.eval x + (m - (n : ℝ) + 1 - x) * p.derivative.eval x +
      n * p.eval x = 0 := laguerre_ode m n x
  rw [Pi.mul_apply]
  field_simp
  linarith only [congrArg (fun z => z * p.eval x ^ 2) hstat,
    congrArg (fun z => z * p.eval x ^ 2 * h) hgap,
    congrArg (fun z => z * p.eval x * p.derivative.eval x * x) hgap,
    congrArg (fun z => z * p.eval x * x) h₁]

private noncomputable def corrected (m n : ℕ) (r : ℝ) :=
  error m n r + (edgeH m n r - H m n (edgeX m n r)) / edgeD m n r

private lemma D_deriv (m n : ℕ) (hr : 0 < r) :
    HasDerivAt (edgeD m n) (-(√m * √n) * (1 + 1 / r ^ 2)) r := by
  convert! ((((hasDerivAt_pow 2 r).const_sub 1).const_mul (√m * √n)).div
    (hasDerivAt_id' r) hr.ne') using 1
  norm_num
  field_simp
  ring

private lemma corrected_deriv (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1) :
    let x := edgeX m n r
    let g := edgeH m n r - H m n x
    let D := edgeD m n r
    HasDerivAt (corrected m n)
      (g * (√m * √n * (1 + 1 / r ^ 2) / D ^ 2 - g / (r * x))) r := by
  intro x g D
  have hm := hn.trans hnm
  have hx : 0 < x := by unfold x edgeX; positivity
  have hb : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide))
  have hd : 0 < D := by unfold D edgeD; positivity
  obtain ⟨hstat, hgap⟩ := edgeStationarity m n hr
  have hp := (evolve_X_pow_bounds hn hnm le_rfl (edgeX_ge m n hr)).1
  have h₁ := (H_derivative hx hp hstat hgap).comp r (edgeX_deriv m n hr)
  have h₂ : HasDerivAt (edgeH m n) (√m * √n) r := by
    simpa only [mul_one] using! (((hasDerivAt_id' r).const_mul (√m * √n)).const_add (n : ℝ))
  have h := (error_deriv hn hnm hr hr').add ((h₂.sub h₁).div (D_deriv m n hr) hd.ne')
  convert! h using 1
  change _ = g * D / (r * x) - r / (1-r^2) +
    ((√m * √n - -(g) * (D + g) / x * (-D / r)) * D -
      g * (-(√m * √n) * (1 + 1/r^2))) / D^2
  have he : r / (1-r^2) = √m * √n / D := by unfold D edgeD; field_simp
  rw [he]
  field_simp
  ring

private lemma corrected_monotone (hn : 1 ≤ n) (hnm : n ≤ m) :
    MonotoneOn (corrected m n) (Ioo 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun _ hr => (corrected_deriv hn hnm hr.1 hr.2).continuousAt.continuousWithinAt) ?_ ?_ <;>
    rw [isOpen_Ioo.interior_eq]
  · exact fun _ hr => (corrected_deriv hn hnm hr.1 hr.2).differentiableAt.differentiableWithinAt
  · intro r hr
    obtain ⟨hr, hr'⟩ := hr
    have hv : 0 < edgeX m n r := by unfold edgeX; positivity
    have hd := edgeD_pos hn hnm hr hr'
    rw [(corrected_deriv hn hnm hr hr').deriv]
    refine mul_nonneg (sub_nonneg.mpr (H_le hn hnm hr le_rfl)) (sub_nonneg.mpr ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine (edge_gap hn hnm hr hr').trans ?_
    rw [mul_assoc _ r]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))) (by positivity)

private lemma corrected_lower (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1) :
    n * log (n / exp 1) ≤ corrected m n r := by
  apply lower_from_monotone hn hnm hr hr' (corrected_monotone hn hnm)
  rintro t ⟨ht, ht'⟩
  exact le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (H_le hn hnm ht le_rfl)) (edgeD_pos hn hnm ht ht').le)

private lemma sharp_correction (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1)
    {h : ℝ} (hh : h^3 = ((√m + √n)/(√m*√n))^2) :
    n * log (n / exp 1) ≤ error m n r + (h/(1-r^2))^3 := by
  have hm := hn.trans hnm
  have hd := edgeD_pos hn hnm hr hr'
  have hb : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide))
  have hx : edgeX m n r * r ≤ (√m + √n)^2 := by
    rw [edgeX, div_mul_cancel₀ _ hr.ne', sq]
    gcongr <;> exact mul_le_of_le_one_right (by positivity) hr'.le
  have hx₀ : 0 < edgeX m n r := by unfold edgeX; positivity
  refine (corrected_lower hn hnm hr hr').trans (add_le_add_right ?_ _)
  apply le_of_mul_le_mul_right _ (pow_pos hd 3)
  rw [show ∀ a b : ℝ, b ≠ 0 → a / b * b^3 = a * b^2 by
        intro a b h; field_simp, div_pow, hh]
  · refine (edge_gap hn hnm hr hr').trans ?_
    unfold edgeD
    field_simp
    rw [show r^4 * edgeX m n r = edgeX m n r * r * r^3 by ring]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr'.le (n := 3))).trans hx
  · exact hd.ne'

private lemma log_constant :
    log 0.59 + log 2.53 / 2 + (1 / 2.53)^3 ≤ 0 := by
  have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.59 / (3/5))
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2.53 / (5/2))
  rw [log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)] at h₁ h₂
  norm_num at h₁ h₂
  norm_num
  linarith only [h₁, h₂, log_three_lt_d9, log_five_gt_d9, log_two_gt_d9]

private lemma near_correction (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1)
    {h : ℝ} (hp : 0 < h) (hu : h ≤ 0.05) (hh : h^3 = ((√m + √n)/(√m*√n))^2)
    (hz : ((1-r)/(h*√r))^2 ≤ 1.59) :
    n * log (n / exp 1) + log (0.59/√h) ≤ residual m n r := by
  let t := √(1 - 2.53 * h)
  have ht : 0 < t := sqrt_pos.mpr (by linarith)
  have ht' : t < 1 := (sqrt_lt' zero_lt_one).mpr (by linarith)
  have he : 1 - t^2 = 2.53*h := by unfold t; rw [sq_sqrt (by linarith)]; ring
  have htr : t ≤ r := by
    have hl : (1-r)/(h*√r) ≤ 1.265 := by nlinarith only [hz]
    rw [div_le_iff₀ (by positivity)] at hl
    have hs : √r ≤ 1 := (sqrt_le_left zero_le_one).mpr (by linarith)
    have h : 1-r ≤ 1.265 * h := by
      exact hl.trans (by rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) hs)
    apply le_of_sq_le_sq _ hr.le
    linarith only [he, h, sq_nonneg (1-r)]
  refine le_trans ?_ (residual_monotone hn hnm ⟨ht, ht'⟩ ⟨hr, hr'⟩ htr)
  have hbound := sharp_correction hn hnm ht ht' hh
  unfold residual
  rw [he, log_mul (by norm_num) hp.ne', log_div (x := 0.59) (by norm_num) (by positivity), log_sqrt hp.le]
  rw [he, show h / (2.53*h) = 1 / 2.53 by field_simp] at hbound
  linarith only [hbound, log_constant]

/-- The stationary prefactor at an intermediate point just outside the
edge contributes h^(-1/2). -/
theorem normalisation_prefactor {s h : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hs : 0 < s) (hp : 0 < h) (hu : h ≤ 0.05) (hh : h^3 = ((√m + √n)/(√m*√n))^2)
    (hz : ((1-edgeRatio m n s)/(h*√(edgeRatio m n s)))^2 ≤ 1.59) :
    let x := (√m + √n + s)^2
    let β := √n * edgeRatio m n s / (√m + √n * edgeRatio m n s)
    n * log (n / exp 1) + log (0.59/√h) + (x * β - n * log β + m * log (1 - β)) ≤
      log ((evolve m (X ^ n)).eval x) := by
  intro x β
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hx : edgeX m n (edgeRatio m n s) = x := (div_eq_iff hr.ne').mpr (edgeRatio_threshold hn hnm hs)
  have h₁ := near_correction hn hnm hr hr' hp hu hh hz
  unfold residual error at h₁
  dsimp only at h₁
  rw [hx, show beta m n (edgeRatio m n s) = β from rfl] at h₁
  linarith only [h₁]

end Normalisation

end SubGaussian.UpperTails
