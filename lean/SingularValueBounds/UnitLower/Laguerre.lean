import SingularValueBounds.UnitUpper.Laguerre
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Falling-factorial bounds at the lower edge

We compare consecutive mean determinants with the same excess row count.
The comparison includes a factor decreasing with the degree removed.
This permits a slightly smaller thinning probability in moderate dimension.
-/

namespace SubGaussian.UnitLower

open Polynomial UpperTails

variable {m n j : ℕ} {x c v : ℝ}

private noncomputable def signed (m n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^n * (evolve m (X ^ n)).eval x

private lemma signed_step (m n : ℕ) (x : ℝ) :
    signed (m+1) (n+1) x = (m + n + 1 - x) * signed m n x -
      m * n * signed (m-1) (n-1) x := by
  unfold signed
  rw [laguerre_recurrence]
  simp only [eval_sub, eval_mul, eval_X, eval_add, eval_natCast, eval_one]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    ring

/-- The comparison only gets easier on lowering both dimensions by the same amount. -/
private lemma threshold_down
    (hx : x*c ≤ (1-c)*(m*c-(n-1 : ℝ))) (hj : j ≤ n) (hnm : n ≤ m) :
    x*c ≤ (1-c)*((m-j : ℕ)*c-((n-j : ℕ)-1 : ℝ)) := by
  rw [Nat.cast_sub hj, Nat.cast_sub (hj.trans hnm)]
  linarith only [hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg (1-c))]

private lemma laguerre_lower (hnm : n ≤ m) (hc : 0 < c)
    (hx : x*c ≤ (1-c)*(m*c-(n-1 : ℝ))) :
    0 < signed m n x ∧
      (0 < n → (m : ℝ)*c*signed (m-1) (n-1) x ≤ signed m n x) := by
  induction n generalizing m with
  | zero =>
    have he (k : ℕ) : evolve k 1 = 1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [evolve_succ, ih, derivative_one, sub_zero]
    simp [signed, he]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hd := threshold_down hx (by omega : 1 ≤ n+1) hnm
      simp only [Nat.add_sub_cancel] at hd
      obtain ⟨hp, hprev⟩ := ih (by omega) hd
      have hterm : m * c * signed (m-1) (n-1) x * n ≤ signed m n x * n := by
        by_cases h : 0 < n
        · exact mul_le_mul_of_nonneg_right (hprev h) (Nat.cast_nonneg _)
        · simp [Nat.eq_zero_of_not_pos h]
      have hb : (↑(m+1 : ℕ) : ℝ)*c*signed m n x ≤ signed (m+1) (n+1) x := by
        apply le_of_mul_le_mul_left _ hc
        rw [signed_step]
        simp only [Nat.cast_add, Nat.cast_one] at hx ⊢
        linarith only [hterm, mul_le_mul_of_nonneg_right hx hp.le]
      exact ⟨(mul_pos (mul_pos (by positivity) hc) hp).trans_le hb, fun _ => hb⟩

theorem laguerre_initial (hnm : n ≤ m) (hc : 0 < c)
    (hx : x*c ≤ (1-c)*(m*c-(n-1 : ℝ))) :
    ∀ y ≤ x, 0 < (-1 : ℝ)^n * (evolve m (X^n)).eval y :=
  fun _ hy => (laguerre_lower hnm hc ((mul_le_mul_of_nonneg_right hy hc.le).trans hx)).1

private lemma factor_le (hn : 1 ≤ n) (hj : j < n) (hc : c ≤ 1) (hc₀ : 0 < c)
    (he : m*c^2*v = n) (hv : 0 < v) (hv' : v < 1) :
    ((n-j : ℕ) : ℝ) ≤ ((m-j : ℕ) : ℝ)*c^2 * v * (1-(1-v)*j/n) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hj₀ : (j : ℝ) < n := by exact_mod_cast hj
  have hc₂ : c^2 ≤ 1 := pow_le_one₀ hc₀.le hc
  have hnm : n ≤ m := by
    have h : (n : ℝ) ≤ m := by
      rw [← he]
      exact (mul_le_of_le_one_right (by positivity) hv'.le).trans
        (mul_le_of_le_one_right (by positivity) hc₂)
    exact_mod_cast h
  rw [Nat.cast_sub hj.le, Nat.cast_sub (hj.le.trans hnm), sub_mul, sub_mul, he]
  apply le_of_mul_le_mul_right _ hn₀
  rw [mul_assoc, sub_mul (1 : ℝ), one_mul, div_mul_cancel₀ _ hn₀.ne']
  have hpos := sub_nonneg.mpr (show (1-v)*j ≤ n from
    (mul_le_of_le_one_left (by positivity) (by linarith)).trans hj₀.le)
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
    hv.le) (sub_nonneg.mpr hc₂)) hpos, mul_nonneg (sq_nonneg (j : ℝ))
      (mul_nonneg hv.le (sub_nonneg.mpr hv'.le))]

private noncomputable def loss (n : ℕ) (v a : ℝ) (j : ℕ) : ℝ :=
  (j*a - (1-v)/n*j*(j-1)/2) / (1-a)

/-- Exponential tangent for the decreasing ratio, relative to thinning with
probability `v*(1-a)`. -/
private lemma step_loss {n : ℕ} (j : ℕ) (v : ℝ) {a : ℝ} (ha : a < 1) :
    (1-(1-v)*j/n) * Real.exp (loss n v a j) ≤
      (1-a) * Real.exp (loss n v a (j+1)) := by
  let t := (a-(1-v)*j/n)/(1-a)
  have h : loss n v a (j+1) = t + loss n v a j := by
    unfold t loss
    push_cast
    ring
  rw [h, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (sub_nonneg.mpr ha.le))
  unfold t
  rw [mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr ha.ne')]
  linarith

private lemma product_loss (hn : 1 ≤ n) (hnm : n ≤ m)
    (hc : 0 < c) (hc' : c ≤ 1) (hx : x*c ≤ (1-c)*(m*c-(n-1 : ℝ)))
    (he : m*c^2*v = n) (hv : 0 < v) (hv' : v < 1)
    {a : ℝ} (ha : a < 1) (hj : j ≤ n) :
    (m.descFactorial j : ℝ) * (n.descFactorial j : ℝ) * (signed (m-j) (n-j) x)^2 ≤
    (v*(1-a))^j * Real.exp (loss n v a j) * (signed m n x)^2 := by
  induction j with
  | zero => simp [loss]
  | succ j ih =>
    have hj' : j < n := hj
    have hn' : 0 < n-j := by omega
    have hpre := laguerre_lower (Nat.sub_le_sub_right hnm j) hc
      (threshold_down hx hj'.le hnm)
    obtain ⟨hprev, _⟩ := laguerre_lower (Nat.sub_le_sub_right hnm (j+1)) hc
      (threshold_down hx hj hnm)
    have hs := hpre.2 hn'
    rw [Nat.sub_sub, Nat.sub_sub] at hs
    have hb := pow_le_pow_left₀ (mul_nonneg (by positivity) hprev.le) hs 2
    have hfac := factor_le hn hj' hc' hc he hv hv'
    have hsmall : 0 ≤ 1-(1-v)*j/n := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans
        (by exact_mod_cast hj'.le)
    have hstep := step_loss (n := n) j v ha
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ (v*(1-a)) j]
    have ha' := sub_pos.mpr ha
    calc
      _ ≤ ((m-j : ℕ) : ℝ) * (m.descFactorial j : ℝ) *
          ((((m-j : ℕ) : ℝ) * c^2 * v * (1-(1-v)*j/n)) * (n.descFactorial j : ℝ)) *
          (signed (m-(j+1)) (n-(j+1)) x)^2 := by gcongr
      _ = (v*(1-(1-v)*j/n)) * ((m.descFactorial j : ℝ) * (n.descFactorial j : ℝ) *
          (((m-j : ℕ) * c * signed (m-(j+1)) (n-(j+1)) x)^2)) := by ring
      _ ≤ (v*(1-(1-v)*j/n)) * ((m.descFactorial j : ℝ) * (n.descFactorial j : ℝ) *
          (signed (m-j) (n-j) x)^2) := by gcongr
      _ ≤ (v*(1-(1-v)*j/n)) * ((v*(1-a))^j * Real.exp (loss n v a j) *
          (signed m n x)^2) := mul_le_mul_of_nonneg_left (ih hj'.le) (by positivity)
      _ = v * (v*(1-a))^j * ((1-(1-v)*j/n) * Real.exp (loss n v a j)) *
          (signed m n x)^2 := by ring
      _ ≤ v * (v*(1-a))^j * ((1-a) * Real.exp (loss n v a (j+1))) *
          (signed m n x)^2 := by gcongr
      _ = _ := by ring

private lemma loss_basic (hn : 1 ≤ n) (hv : v < 1) (j : ℕ) :
    loss n v 0 j ≤ 0 := by
  cases j with
  | zero => simp [loss]
  | succ j =>
    have : 0 ≤ 1-v := by linarith
    simp only [loss, Nat.cast_succ, add_sub_cancel_right, mul_zero, sub_zero,
      div_one, zero_sub]
    exact neg_nonpos.mpr (by positivity)

private lemma loss_small (hn : 64 ≤ n) (hlo : 0.81 ≤ v) (hv : v < 1) (j : ℕ) :
    loss n v (1/n) j ≤ 0.62 / (n*(1-v)) := by
  have hn₀ : 64 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have ha : 0 < 1 - 1/(n : ℝ) := by rw [sub_pos, div_lt_one hn']; linarith
  have hd : 0 < 1-v := sub_pos.mpr hv
  have hj : (j : ℝ)*(1-v) - (1-v)^2*j*(j-1)/2 ≤ 0.60 := by
    linarith only [sq_nonneg ((1-v)*j-(1+(1-v)/2)),
      mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 2.095 + (1-v)/2 by linarith)]
  unfold loss
  rw [div_le_div_iff₀ ha (by positivity)]
  calc
    _ = (j : ℝ)*(1-v) - (1-v)^2*j*(j-1)/2 := by field_simp
    _ ≤ _ := by
      have h : 1 / (n : ℝ) ≤ 1 / 64 := by gcongr
      linarith

private lemma loss_refined (hn : 64 ≤ n) (hlo : 0.81 ≤ v) (hv : v < 1)
    (hgap : 5 ≤ n*(1-v)) (j : ℕ) :
    (1-v+0.4/n)^2 * Real.exp (loss n v (1/n) j) ≤ (1-v*(1-1/n))^2 := by
  let w := (n : ℝ)*(1-v)
  have hw : 5 ≤ w := hgap
  have hw' : 0 < w := by linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h : (w+0.4)^2 ≤ (w+0.81)^2 * (1-0.62/w) := by
    apply le_of_mul_le_mul_right _ hw'
    rw [mul_assoc, sub_mul (1 : ℝ), div_mul_cancel₀ _ hw'.ne']
    linarith only [hw, sq_nonneg (w-5)]
  rw [← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg]
  apply le_of_mul_le_mul_left _ (pow_pos hn' 2)
  rw [← mul_pow, ← mul_assoc, ← mul_pow, show (n : ℝ) * (1-v+0.4/n) = w+0.4 by
    unfold w; field_simp, show (n : ℝ)*(1-v*(1-1/n)) = w+v by
    unfold w; field_simp; ring]
  have hw₀ : 0 ≤ 1-0.62/w := by rw [sub_nonneg, div_le_one hw']; linarith
  refine h.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    ?_ hw₀ (sq_nonneg _))
  exact (sub_le_sub_left (loss_small hn hlo hv j) 1).trans (Real.one_sub_le_exp_neg _)

/-- Supply a thinning probability and a common bound for the squared coefficients. -/
theorem lower_coefficients (hn : 1 ≤ n) (hnm : n ≤ m)
    (hc : 0 < c) (hc' : c ≤ 1) (hx : x*c ≤ (1-c)*(m*c-(n-1 : ℝ)))
    (he : m*c^2*v = n) (hv : 0 < v) (hv' : v < 1)
    {b : ℝ} (hb : b = 1-v ∨ (64 ≤ n ∧ 0.81 ≤ v ∧ 5 ≤ n*(1-v) ∧ b = 1-v+0.4/n)) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∀ j ≤ n,
      b^2 * ((-1 : ℝ)^j * (n.descFactorial j : ℝ) *
        (evolve (m-j) (X^(n-j))).eval x)^2 ≤
      (1-u)^2 * ((n.descFactorial j : ℝ)/(m.descFactorial j : ℝ) * u^j) *
        ((evolve m (X^n)).eval x)^2 := by
  obtain ⟨a, ha₀, ha, hbound⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
      ∀ j, b^2 * Real.exp (loss n v a j) ≤ (1-v*(1-a))^2 := by
    rcases hb with rfl | ⟨hn', hlo, hgap, rfl⟩
    · refine ⟨0, le_rfl, zero_lt_one, fun j => ?_⟩
      rw [sub_zero, mul_one]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (loss_basic hn hv' j))
    · have hn₀ : 64 ≤ (n : ℝ) := by exact_mod_cast hn'
      exact ⟨1/n, by positivity, (div_lt_one (by positivity)).mpr (by linarith),
        loss_refined hn' hlo hv' hgap⟩
  have ha' := sub_pos.mpr ha
  refine ⟨v*(1-a), by positivity, lt_of_le_of_lt
    (mul_le_of_le_one_right hv.le (by linarith)) hv', fun j hj => ?_⟩
  have hm : 0 < (m.descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hj.trans hnm)
  have h := product_loss hn hnm hc hc' hx he hv hv' ha hj
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg b)
    (Nat.cast_nonneg (α := ℝ) (n.descFactorial j)))
  have h'' := mul_le_mul_of_nonneg_right (hbound j)
    (show 0 ≤ (n.descFactorial j : ℝ)*(v*(1-a))^j * (signed m n x)^2 by positivity)
  have hs (i : ℕ) : ((-1 : ℝ)^i)^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp only [signed, mul_pow, hs, one_mul] at h' h'' ⊢
  field_simp
  linarith only [h', h'']

end SubGaussian.UnitLower
