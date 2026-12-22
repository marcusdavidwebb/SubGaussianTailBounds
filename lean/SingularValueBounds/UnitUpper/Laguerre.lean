import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The isotropic mean polynomial and the stationary points -/

namespace SubGaussian.UpperTails

section Laguerre

open Polynomial

/-- Apply the one-row mean operator `p ↦ p - p'` exactly `k` times. -/
noncomputable def evolve (k : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  (fun q : Polynomial ℝ => q - Polynomial.derivative q)^[k] p

@[simp] lemma evolve_zero (p : Polynomial ℝ) : evolve 0 p = p := rfl

lemma evolve_succ (k : ℕ) (p : Polynomial ℝ) :
    evolve (k + 1) p = evolve k p - derivative (evolve k p) :=
  Function.iterate_succ_apply' _ _ _

lemma evolve_derivative (k : ℕ) (p : Polynomial ℝ) :
    evolve k (derivative p) = derivative (evolve k p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evolve_succ, ih, evolve_succ, map_sub]

lemma evolve_natCast_mul (k n : ℕ) (p : Polynomial ℝ) :
    evolve k (n * p) = n * evolve k p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evolve_succ, ih, derivative_natCast_mul, evolve_succ, mul_sub]

/-- Commuting multiplication by X past k + 1 row updates. -/
lemma evolve_succ_X_mul (k : ℕ) (p : Polynomial ℝ) :
    evolve (k + 1) (X * p) = X * evolve (k + 1) p - ((k + 1 : ℕ) : Polynomial ℝ) * evolve k p := by
  induction k with
  | zero => simp [evolve_succ, derivative_mul]; ring
  | succ k ih =>
    rw [evolve_succ, ih]
    simp only [map_sub, derivative_mul, derivative_X, derivative_natCast, evolve_succ]
    push_cast
    ring

private lemma X_derivative_X_pow (n : ℕ) :
    X * derivative (X ^ n : Polynomial ℝ) = (n : Polynomial ℝ) * X ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_X_pow, C_eq_natCast, Nat.add_sub_cancel, pow_succ]
    ring

/-- The derivative recurrence does not require `k ≥ n`. -/
theorem evolve_X_pow_derivative (k n : ℕ) :
    X * derivative (evolve (k + 1) (X ^ n)) =
      (n : Polynomial ℝ) * evolve (k + 1) (X ^ n) + ((k + 1 : ℕ) : Polynomial ℝ) * derivative (evolve k (X ^ n)) := by
  have h := evolve_succ_X_mul k (derivative (X ^ n))
  rw [X_derivative_X_pow, evolve_natCast_mul, evolve_derivative, evolve_derivative] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

/-- At and above the upper edge, all the iterates are positive. The bound on
their logarithmic derivatives ensures that subtracting the derivative preserves
positivity at the next step. -/
theorem evolve_X_pow_bounds {m n k : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hk : k ≤ m) (hx : (√m + √n) ^ 2 ≤ x) :
    let p := evolve k (X ^ n)
    0 < p.eval x ∧ 0 ≤ (derivative p).eval x ∧
      (√m + √n) * (derivative p).eval x < √n * p.eval x := by
  have hm := hn.trans hnm
  have hu : 0 < √m := by positivity
  have hv : 0 < √n := by positivity
  have hx₀ : 0 < x := lt_of_lt_of_le (by positivity) hx
  have slope {p d : ℝ} (hd : 0 ≤ d) (h : x * d < (n + √m * √n) * p) :
      (√m + √n) * d < √n * p := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ √m + √n by positivity)
    linarith only [h, mul_le_mul_of_nonneg_right hx hd,
      congrArg (fun y : ℝ => y * p) (Real.sq_sqrt (Nat.cast_nonneg n))]
  induction k with
  | zero =>
    have h := congrArg (fun q : Polynomial ℝ => q.eval x) (X_derivative_X_pow n)
    simp only [eval_mul, eval_X, eval_natCast, eval_pow] at h
    simp only [evolve_zero, eval_pow, eval_X]
    have hd := nonneg_of_mul_nonneg_right (le_trans (by positivity) h.ge) hx₀
    refine ⟨by positivity, hd, slope hd ?_⟩
    rw [h]
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by positivity)) (by positivity)
  | succ k ih =>
    obtain ⟨hp, hd, hb⟩ := ih (Nat.le_of_succ_le hk)
    let p := evolve k (X ^ n)
    let q := evolve (k + 1) (X ^ n)
    have hq : q.eval x = p.eval x - (derivative p).eval x := by
      unfold q p
      rw [evolve_succ, eval_sub]
    have hup : √m * (derivative p).eval x < √n * q.eval x := by
      rw [hq]
      unfold p
      linarith only [hb]
    have hpos := pos_of_mul_pos_right ((mul_nonneg hu.le hd).trans_lt hup) hv.le
    have h := congrArg (fun q : Polynomial ℝ => q.eval x) (evolve_X_pow_derivative k n)
    simp only [eval_mul, eval_X, eval_add, eval_natCast] at h
    have hd' : 0 ≤ (derivative q).eval x := by
      apply nonneg_of_mul_nonneg_right _ hx₀
      unfold q
      rw [h]
      exact add_nonneg (mul_nonneg (by positivity) hpos.le) (mul_nonneg (by positivity) hd)
    refine ⟨hpos, hd', slope hd' ?_⟩
    rw [h, add_mul]
    apply add_lt_add_right
    calc
      _ ≤ (m : ℝ) * (derivative p).eval x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd
      _ = √m * (√m * (derivative p).eval x) := by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hup hu

theorem evolve_X_pow_pos {m n k : ℕ} {x : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hk : k ≤ m) (hx : (√m + √n) ^ 2 < x) :
    0 < (evolve k (Polynomial.X ^ n)).eval x :=
  (evolve_X_pow_bounds hn hnm hk hx.le).1

end Laguerre

section Middle

open Real

/-- The logarithmic prefactor in the spherical estimate, after dropping
the factors bounded by one. -/
private lemma log_prefactor {a s b n : ℝ} (ha : 1 / 2 ≤ a) (hs : 1 ≤ s)
    (hn : 0 < n) (hna : n ≤ 4 * a ^ 2) (hb : 1 / √(1 + 2 * a) ≤ b) :
    1 / 2 * log (exp 1 * n / (8 * s ^ 2 * √b)) ≤ 9 / 8 * log a + 1 / 3 := by
  have ha₀ : 0 < a := by linarith
  have hs₀ : 0 < s := by linarith
  have hb₀ : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hdim := log_le_log hn hna
  rw [log_mul (by norm_num) (by positivity), log_pow] at hdim
  have hroot := log_le_log (by positivity) hb
  rw [log_div one_ne_zero (by positivity), log_one, log_sqrt (by positivity)] at hroot
  have hlin := log_le_log (by positivity) (show 1 + 2 * a ≤ 4 * a by linarith)
  rw [log_mul (by norm_num) ha₀.ne'] at hlin
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) hn.ne',
    log_exp, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_sqrt hb₀.le]
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  push_cast at hdim ⊢
  linarith only [hdim, hroot, hlin, log_nonneg hs, h4, h8, log_two_gt_d9]

/-- The tangent to `log` at `6/5` evaluated at `√a`. -/
private lemma log_lt_rate {a : ℝ} (ha : 0 < a) :
    9 / 8 * log a + 1 / 3 < 4 * √2 / 3 * √a - 5 / 8 := by
  have ht := log_le_sub_one_of_pos (show 0 < √a / (6 / 5) by positivity)
  rw [log_div (by positivity) (by norm_num), log_sqrt ha.le] at ht
  have h2 : (45 / 32 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith only [ht, log_le_sub_one_of_pos (show (0 : ℝ) < 6 / 5 by norm_num),
    mul_le_mul_of_nonneg_right h2 (sqrt_nonneg a)]

/-- In the middle range the rate estimate contradicts the necessary
condition for a violation of the upper tail. -/
theorem middle_contradiction {a s I b n : ℝ} (ha : 1 / 2 ≤ a) (hs : 1 ≤ s)
    (hn : 0 < n) (hna : n ≤ 4 * a ^ 2) (hb : 1 / √(1 + 2 * a) ≤ b)
    (hrate : 4 * √2 / 3 * √a - 5 / 8 ≤ I - 5 * s ^ 2 / 8)
    (htest : I - 5 * s ^ 2 / 8 < 1 / 2 * log (exp 1 * n / (8 * s ^ 2 * √b))) : False := by
  have h := htest.trans_le (log_prefactor ha hs hn hna hb)
  exact (h.trans (log_lt_rate (by linarith))).not_ge hrate

/-- The dimension parameter is at least half the square root of the column count. -/
lemma dimensions {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    let a := √m * √n / (√m + √n)
    1 / 2 ≤ a ∧ (n : ℝ) ≤ 4 * a ^ 2 := by
  intro a
  have hv : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have huv : √n ≤ √m := Real.sqrt_le_sqrt (by exact_mod_cast hnm)
  have h : √n ≤ 2 * a := by
    unfold a
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right huv (sqrt_nonneg n)]
  refine ⟨by linarith, ?_⟩
  linarith only [pow_le_pow_left₀ (sqrt_nonneg n) h 2, sq_sqrt (Nat.cast_nonneg n)]

/-- A lower bound on `b = 1 - r²` from the scale relation at `s ≥ 1`. -/
lemma width_bound {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (h : 2 * r ≤ a * (1 - r) ^ 2) : 1 / √(1 + 2 * a) ≤ 1 - r ^ 2 := by
  rw [div_le_iff₀ (by positivity)]
  have hw : 1 ≤ (1 - r) * √(1 + 2 * a) := by
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hr₁) (sqrt_nonneg _))
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith only [h, hr, sq_nonneg r]
  exact hw.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sqrt_nonneg _))

/-- The middle range test with the dimensions and displacement parameter
of the matrix. The upper endpoint of the range enters via the rate bound. -/
theorem middle_of_dimensions {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {s I r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hscale : 2 * r ≤ √m * √n / (√m + √n) * (1 - r) ^ 2)
    (hrate : 4 * √2 / 3 * √(√m * √n / (√m + √n)) - 5 / 8 ≤ I - 5 * s ^ 2 / 8)
    (htest : I - 5 * s ^ 2 / 8 < 1 / 2 * log (exp 1 * n / (8 * s ^ 2 * √(1 - r ^ 2)))) :
    False := by
  obtain ⟨ha, hna⟩ := dimensions hn hnm
  exact middle_contradiction ha hs (by positivity) hna
    (width_bound (by linarith) hr hr₁ hscale) hrate htest

/-- The two estimates for the derivative of the rate.
Here `c = √m + √n` and `d = √m - √n`. -/
lemma speed_bounds {c d a t : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hid : c ^ 2 - d ^ 2 = 4 * a * c) (ht : 0 < t) (htc : t ≤ 2 * c) :
    let v := √(t * (2 * c + t)) * √(1 - d ^ 2 / (c + t) ^ 2)
    2 * √2 * √a * √t ≤ v ∧ 4 * t / 3 ≤ v := by
  intro v
  have h₁ : 4 * a / c ≤ 1 - d ^ 2 / (c + t) ^ 2 := by
    calc
      _ = 1 - d ^ 2 / c ^ 2 := by field_simp; linarith only [hid]
      _ ≤ _ := by gcongr; linarith
  have h₂ : t * (2 * c + t) / (c + t) ^ 2 ≤ 1 - d ^ 2 / (c + t) ^ 2 := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity)]
    linarith only [hid, mul_nonneg ha hc.le]
  have hv : v ^ 2 = t * (2 * c + t) * (1 - d ^ 2 / (c + t) ^ 2) := by
    unfold v
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (le_trans (by positivity) h₁)]
  have hv₀ : 0 ≤ v := by unfold v; positivity
  constructor
  · apply le_of_sq_le_sq _ hv₀
    rw [hv]
    calc
      _ = t * (2 * c) * (4 * a / c) := by
        simp only [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_sqrt ha, sq_sqrt ht.le]
        field_simp; ring
      _ ≤ _ := mul_le_mul (by nlinarith) h₁ (by positivity) (by positivity)
  · have h : 4 * t / 3 ≤ t * (2 * c + t) / (c + t) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left htc ht.le]
    refine h.trans (le_of_sq_le_sq ?_ hv₀)
    rw [hv, div_pow, sq (t * (2 * c + t)), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- Integrate the lower bound proportional to the square root of the displacement. -/
lemma integrated_rate {s a : ℝ} {I v : ℝ → ℝ} (h₀ : I 0 = 0) (hc : ContinuousOn I (Set.Icc 0 s))
    (hd : ∀ t ∈ Set.Ioo 0 s, HasDerivAt I (v t) t)
    (hv : ∀ t ∈ Set.Ioo 0 s, 2 * √2 * √a * √t ≤ v t)
    {u : ℝ} (hu : u ∈ Set.Icc 0 s) :
    4 * √2 / 3 * √a * (u * √u) ≤ I u := by
  let C := 4 * √2 / 3 * √a
  have hnear : MonotoneOn (fun t => I t - C * (t * √t)) (Set.Icc 0 s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => v t - 2 * √2 * √a * √t)
      (convex_Icc _ _) (hc.sub (by fun_prop)) ?_ ?_ <;> rw [interior_Icc]
    · intro t ht
      apply HasDerivAt.hasDerivWithinAt
      apply (hd t ht).sub
      have h := ((hasDerivAt_id' t).mul (hasDerivAt_sqrt ht.1.ne')).const_mul C
      convert! h using 1
      have ht₀ : 0 < t := ht.1
      unfold C
      field_simp
      rw [sq_sqrt ht₀.le]
      ring
    · exact fun t ht => sub_nonneg.mpr (hv t ht)
  have h := hnear (Set.left_mem_Icc.mpr (hu.1.trans hu.2)) hu hu.1
  simpa [C, h₀] using h

/-- Integrate the lower bound proportional to `√t` up to one. On the
remaining interval use monotonicity of `I t - 5 * t ^ 2 / 8`. -/
private lemma rate_from_speed {s a : ℝ} (hs : 1 ≤ s) {I v : ℝ → ℝ}
    (h₀ : I 0 = 0) (hc : ContinuousOn I (Set.Icc 0 s))
    (hd : ∀ t ∈ Set.Ioo 0 s, HasDerivAt I (v t) t)
    (hv : ∀ t ∈ Set.Ioo 0 s, 2 * √2 * √a * √t ≤ v t ∧ 4 * t / 3 ≤ v t) :
    4 * √2 / 3 * √a - 5 / 8 ≤ I s - 5 * s ^ 2 / 8 := by
  have hfar : MonotoneOn (fun t => I t - 5 * t ^ 2 / 8) (Set.Icc 0 s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => v t - 5 * (2 * t) / 8)
      (convex_Icc _ _) (hc.sub (by fun_prop)) ?_ ?_ <;> rw [interior_Icc]
    · intro t ht
      apply HasDerivAt.hasDerivWithinAt
      apply (hd t ht).sub
      simpa using ((hasDerivAt_pow 2 t).const_mul 5).div_const 8
    · exact fun t ht => by linarith only [(hv t ht).2, ht.1]
  have h₁ : (1 : ℝ) ∈ Set.Icc 0 s := ⟨zero_le_one, hs⟩
  have h₀s := zero_le_one.trans hs
  have hleft := integrated_rate h₀ hc hd (fun t ht => (hv t ht).1) h₁
  have hright := hfar h₁ (Set.right_mem_Icc.mpr h₀s) hs
  simp only [sqrt_one, mul_one, one_pow] at hleft hright
  linarith only [hleft, hright]

/-- The middle range rate bound follows from the derivative formula. Only continuity is needed at the endpoints. -/
theorem middle_rate {m n : ℕ} {s : ℝ} (hs : 1 ≤ s) (hsm : s ≤ 2 * √m)
    {I : ℝ → ℝ} (h₀ : I 0 = 0) (hc : ContinuousOn I (Set.Icc 0 s))
    (hd : ∀ t ∈ Set.Ioo 0 s, HasDerivAt I
      (√(t * (2 * (√m + √n) + t)) * √(1 - (√m - √n) ^ 2 / (√m + √n + t) ^ 2)) t) :
    4 * √2 / 3 * √(√m * √n / (√m + √n)) - 5 / 8 ≤ I s - 5 * s ^ 2 / 8 := by
  apply rate_from_speed hs h₀ hc hd
  intro t ht
  have hm : 0 < √m := by linarith
  apply speed_bounds (by positivity) (by positivity) _ ht.1
  · linarith only [ht.2, hsm, sqrt_nonneg n]
  · field_simp; ring

end Middle

section Rate

open Real

/-- The discriminant Δ at the threshold, with u = √m and v = √n. -/
private noncomputable def gap (u v s : ℝ) : ℝ :=
  √(s * (2 * (u + v) + s) * ((u + v + s) ^ 2 - (u - v) ^ 2))

/-- The two choices ε = ±1 give the two roots of the stationary equation. -/
private noncomputable def point (u v ε s : ℝ) : ℝ :=
  ((u + v + s) ^ 2 + v ^ 2 - u ^ 2 + ε * gap u v s) / (2 * (u + v + s) ^ 2)

private noncomputable def potential (u v ε s : ℝ) : ℝ :=
  let p := point u v ε s
  (u + v + s) ^ 2 * p - v ^ 2 * log p + u ^ 2 * log (1 - p)

/-- Half the difference of the stationary values. -/
noncomputable def rate (m n : ℕ) (s : ℝ) : ℝ :=
  (potential √m √n 1 s - potential √m √n (-1) s) / 2

variable {u v ε s : ℝ}

private lemma square_diff_pos (hu : 0 < u) (hv : 0 < v) (hs : 0 ≤ s) :
    0 < (u + v + s) ^ 2 - (u - v) ^ 2 := by
  rw [sq_sub_sq]
  exact mul_pos (by linarith) (by linarith)

private lemma stationary (hu : 0 < u) (hv : 0 < v) (hε : ε ^ 2 = 1) (hs : 0 ≤ s) :
    let p := point u v ε s
    0 < p ∧ p < 1 ∧ (u + v + s) ^ 2 = v ^ 2 / p + u ^ 2 / (1 - p) := by
  intro p
  let x := (u + v + s) ^ 2
  have hx : 0 < x := by unfold x; positivity
  have h₀ := square_diff_pos hu hv hs
  have hΔ : (ε * gap u v s) ^ 2 = (x + v ^ 2 - u ^ 2) ^ 2 - 4 * x * v ^ 2 := by
    unfold gap x
    rw [mul_pow, hε, sq_sqrt (by positivity)]
    ring
  have hxu : 0 < x + v ^ 2 - u ^ 2 := by unfold x; nlinarith
  have hxv : 0 < x + u ^ 2 - v ^ 2 := by unfold x; nlinarith
  have hmin : |ε * gap u v s| < x + v ^ 2 - u ^ 2 := by
    rw [← abs_of_pos hxu, ← sq_lt_sq, hΔ]
    linarith only [mul_pos hx (sq_pos_of_pos hv)]
  have hmax : |ε * gap u v s| < x + u ^ 2 - v ^ 2 := by
    rw [← abs_of_pos hxv, ← sq_lt_sq, hΔ]
    linarith only [mul_pos hx (sq_pos_of_pos hu)]
  have hp : 0 < p := div_pos (by linarith only [(abs_lt.mp hmin).1]) (by positivity)
  have hp' : p < 1 := by
    change (x + v ^ 2 - u ^ 2 + ε * gap u v s) / (2 * x) < 1
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(abs_lt.mp hmax).2]
  refine ⟨hp, hp', ?_⟩
  have hq := sub_pos.mpr hp'
  change x = _
  field_simp
  have hpdef : p = (x + v ^ 2 - u ^ 2 + ε * gap u v s) / (2 * x) := rfl
  rw [hpdef]
  field_simp
  linarith only [hΔ]

private lemma potential_continuous (hu : 0 < u) (hv : 0 < v)
    (hε : ε ^ 2 = 1) (hs : 0 ≤ s) : ContinuousAt (potential u v ε) s := by
  obtain ⟨hp, hq, _⟩ := stationary hu hv hε hs
  have hpc : ContinuousAt (point u v ε) s := by
    unfold point gap
    fun_prop (disch := positivity)
  have hqc : ContinuousAt (fun t => 1 - point u v ε t) s := continuousAt_const.sub hpc
  have hxc : ContinuousAt (fun t => (u + v + t) ^ 2) s := by fun_prop
  exact ((hxc.mul hpc).sub (continuousAt_const.mul (hpc.log hp.ne'))).add
    (continuousAt_const.mul (hqc.log (sub_pos.mpr hq).ne'))

/-- The terms containing the derivative of the stationary point cancel. -/
private lemma potential_deriv (hu : 0 < u) (hv : 0 < v)
    (hε : ε ^ 2 = 1) (hs : 0 < s) :
    HasDerivAt (potential u v ε) (2 * (u + v + s) * point u v ε s) s := by
  obtain ⟨hp, hq, heq⟩ := stationary hu hv hε hs.le
  have hpd : DifferentiableAt ℝ (point u v ε) s := by
    have := square_diff_pos hu hv hs.le
    unfold point gap
    fun_prop (disch := positivity)
  have hd := hpd.hasDerivAt
  have hx : HasDerivAt (fun t => (u + v + t) ^ 2) (2 * (u + v + s)) s := by
    simpa using! ((hasDerivAt_id' s).const_add (u + v)).pow 2
  have h := ((hx.mul hd).sub ((hd.log hp.ne').const_mul (v ^ 2))).add
    (((hd.const_sub 1).log (sub_pos.mpr hq).ne').const_mul (u ^ 2))
  convert! h using 1
  rw [heq]
  ring

/-- Differentiating the half-difference gives Δ divided by √m + √n + s. -/
theorem rate_deriv {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (rate m n)
      (√(s * (2 * (√m + √n) + s)) * √(1 - (√m - √n) ^ 2 / (√m + √n + s) ^ 2)) s := by
  have hm := hn.trans hnm
  have hu : 0 < √m := by positivity
  have hv : 0 < √n := by positivity
  have h := ((potential_deriv hu hv (show (1 : ℝ) ^ 2 = 1 by norm_num) hs).sub
    (potential_deriv hu hv (show (-1 : ℝ) ^ 2 = 1 by norm_num) hs)).div_const 2
  convert! h using 1
  calc
    _ = gap √m √n s / (√m + √n + s) := by
      have hq : 1 - (√m - √n) ^ 2 / (√m + √n + s) ^ 2 =
          ((√m + √n + s) ^ 2 - (√m - √n) ^ 2) / (√m + √n + s) ^ 2 := by field_simp
      unfold gap
      rw [hq, sqrt_div (square_diff_pos hu hv hs.le).le, sqrt_sq (by positivity),
        sqrt_mul (show 0 ≤ s * (2 * (√m + √n) + s) by positivity), mul_div_assoc]
    _ = _ := by unfold point; field_simp; ring

@[simp] theorem rate_zero (m n : ℕ) : rate m n 0 = 0 := by
  simp [rate, potential, point, gap]

theorem rate_continuous {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (s : ℝ) :
    ContinuousOn (rate m n) (Set.Icc 0 s) := by
  intro t ht
  have hm := hn.trans hnm
  have hu : 0 < √m := by positivity
  have hv : 0 < √n := by positivity
  have hp := potential_continuous hu hv (show (1 : ℝ) ^ 2 = 1 by norm_num) ht.1
  have hm' := potential_continuous hu hv (show (-1 : ℝ) ^ 2 = 1 by norm_num) ht.1
  exact ((hp.sub hm').div_const 2).continuousWithinAt

/-- The rate comparison for the middle range of displacements. -/
theorem rate_bound {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {s : ℝ}
    (hs : 1 ≤ s) (hsm : s ≤ 2 * √m) :
    4 * √2 / 3 * √(√m * √n / (√m + √n)) - 5 / 8 ≤ rate m n s - 5 * s ^ 2 / 8 := by
  exact middle_rate hs hsm (rate_zero m n) (rate_continuous hn hnm s)
    (fun _ ht => rate_deriv hn hnm ht.1)

/-- The smaller reciprocal root in (scales), written without subtraction. -/
noncomputable def edgeRatio (m n : ℕ) (s : ℝ) : ℝ :=
  2 * (√m * √n) /
    (2 * (√m * √n) + s * (2 * (√m + √n) + s) + gap √m √n s)

theorem edgeRatio_spec {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {s : ℝ} (hs : 0 < s) :
    let r := edgeRatio m n s
    0 < r ∧ r < 1 ∧ √m * √n * (1 - r) ^ 2 = s * (2 * (√m + √n) + s) * r := by
  have hm := hn.trans hnm
  let g := s * (2 * (√m + √n) + s)
  have hg : 0 < g := by unfold g; positivity
  have hgap : 0 ≤ gap √m √n s := sqrt_nonneg _
  have hid : gap √m √n s ^ 2 = g * (g + 4 * (√m * √n)) := by
    have := square_diff_pos (show 0 < √m by positivity) (show 0 < √n by positivity) hs.le
    unfold gap g
    rw [sq_sqrt (by positivity)]
    ring
  dsimp only [edgeRatio]
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_, ?_⟩
  · unfold g at hg
    linarith only [hg, hgap]
  · field_simp
    unfold g at hid
    linarith only [hid]

/-- A violation at a middle displacement cannot satisfy the necessary
spherical estimate, even with its prefactor relaxed. -/
theorem middle_impossible {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {s : ℝ}
    (hs : 1 ≤ s) (hsm : s ≤ 2 * √m) :
    ¬ (rate m n s - 5 * s ^ 2 / 8 < 1 / 2 * Real.log
      (Real.exp 1 * n / (8 * s ^ 2 * √(1 - (edgeRatio m n s) ^ 2)))) := by
  intro htest
  obtain ⟨hr, hr₁, hid⟩ := edgeRatio_spec hn hnm (zero_lt_one.trans_le hs)
  refine middle_of_dimensions hn hnm hs hr.le hr₁.le ?_ (rate_bound hn hnm hs hsm) htest
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), hid]
  have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ √m + √n by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh hr.le, mul_nonneg (sq_nonneg s) hr.le]

end Rate

section LaguerreRatio

open Polynomial Real

@[simp] lemma evolve_one (k : ℕ) : evolve k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [evolve_succ, ih, derivative_one, sub_zero]

lemma derivative_evolve_X_pow (m n : ℕ) :
    derivative (evolve m (X ^ n)) = (n : Polynomial ℝ) * evolve m (X ^ (n - 1)) := by
  rw [← evolve_derivative, derivative_X_pow, C_eq_natCast, evolve_natCast_mul]

/-- The identity `x qₙ' = n qₙ + mn qₙ₋₁`. -/
theorem laguerre_derivative (m n : ℕ) :
    X * derivative (evolve m (X ^ n)) =
      (n : Polynomial ℝ) * evolve m (X ^ n) +
        (m : Polynomial ℝ) * (n : Polynomial ℝ) * evolve (m - 1) (X ^ (n - 1)) := by
  cases m with
  | zero =>
    rw [derivative_evolve_X_pow]
    cases n with
    | zero => simp
    | succ n => simp only [evolve_zero, Nat.add_sub_cancel, Nat.cast_zero, pow_succ]; ring
  | succ m =>
    rw [evolve_X_pow_derivative, derivative_evolve_X_pow m n, Nat.add_sub_cancel, mul_assoc]

/-- The three-term recurrence for `qₙ = (1 - D)^m X^n`, with `m - n` fixed. -/
theorem laguerre_recurrence (m n : ℕ) :
    evolve (m + 1) (X ^ (n + 1)) =
      (X - ((m : Polynomial ℝ) + (n : Polynomial ℝ) + 1)) * evolve m (X ^ n) -
        (m : Polynomial ℝ) * (n : Polynomial ℝ) * evolve (m - 1) (X ^ (n - 1)) := by
  rw [pow_succ', evolve_succ_X_mul, evolve_succ, mul_sub, laguerre_derivative]
  push_cast
  ring

private lemma threshold_le {m n : ℕ} {x r : ℝ} (hr : 0 < r)
    (hx : (√m + √n * r) * (√m * r + √n) ≤ x * r) :
    (√m + √n) ^ 2 ≤ x := by
  apply le_of_mul_le_mul_right _ hr
  linarith only [hx, mul_nonneg (show 0 ≤ √m * √n by positivity) (sq_nonneg (1 - r))]

private lemma lower_threshold {m n j : ℕ} {x r : ℝ} (hr : 0 < r)
    (hx : (√m + √n * r) * (√m * r + √n) ≤ x * r) :
    (√(m - j : ℕ) + √(n - j : ℕ) * r) * (√(m - j : ℕ) * r + √(n - j : ℕ)) ≤ x * r :=
  le_trans (by gcongr <;> exact Nat.sub_le _ _) hx

/-- An upper bound for the logarithmic derivative, in product form.
The comparison holds for every intermediate number of row updates. -/
theorem laguerre_slope {m n k : ℕ} {x r : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hk : k ≤ m) (hr : 0 < r) (hx : (√m + √n * r) * (√m * r + √n) ≤ x * r) :
    let p := evolve k (X ^ n)
    x * (derivative p).eval x ≤ (n + √m * √n * r) * p.eval x := by
  have hm := hn.trans hnm
  have hx₀ := threshold_le hr hx
  induction k with
  | zero =>
    have h := congrArg (fun q : Polynomial ℝ => q.eval x) (laguerre_derivative 0 n)
    simp only [eval_mul, eval_X, eval_natCast, Nat.cast_zero, zero_mul, add_zero] at h
    dsimp only
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (evolve_X_pow_bounds hn hnm hk hx₀).1.le
  | succ k ih =>
    let p := evolve k (X ^ n)
    let q := evolve (k + 1) (X ^ n)
    have hk' := Nat.le_of_succ_le hk
    obtain ⟨_, hd, _⟩ := evolve_X_pow_bounds hn hnm hk' hx₀
    have hs : (√m + √n * r) * (derivative p).eval x ≤ √n * r * p.eval x := by
      apply le_of_mul_le_mul_left _ (show 0 < √m * r + √n by positivity)
      unfold p
      linarith only [mul_le_mul_of_nonneg_right (ih hk') hr.le,
        mul_le_mul_of_nonneg_right hx hd,
        congrArg (fun z : ℝ => z * r * (evolve k (X ^ n)).eval x)
          (sq_sqrt (Nat.cast_nonneg n))]
    have hstep : √m * (derivative p).eval x ≤ √n * r * q.eval x := by
      unfold q
      rw [evolve_succ, eval_sub]
      unfold p at *
      linarith only [hs]
    have h := congrArg (fun q : Polynomial ℝ => q.eval x) (evolve_X_pow_derivative k n)
    simp only [eval_mul, eval_X, eval_add, eval_natCast] at h
    dsimp only
    rw [h, add_mul]
    apply add_le_add_right
    calc
      _ ≤ (m : ℝ) * (derivative p).eval x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd
      _ = √m * (√m * (derivative p).eval x) := by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (sqrt_nonneg m)

/-- One step of the ratio bound used for the orthogonal expansion. -/
theorem laguerre_ratio {m n : ℕ} {x r : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hr : 0 < r) (hx : (√m + √n * r) * (√m * r + √n) ≤ x * r) :
    √m * √n * (evolve (m - 1) (X ^ (n - 1))).eval x ≤ r * (evolve m (X ^ n)).eval x := by
  have hm := hn.trans hnm
  have h := congrArg (fun q : Polynomial ℝ => q.eval x) (laguerre_derivative m n)
  simp only [eval_mul, eval_X, eval_add, eval_natCast] at h
  have h₁ := laguerre_slope hn hnm le_rfl hr hx
  apply le_of_mul_le_mul_left _ (show 0 < √m * √n by positivity)
  rw [← mul_assoc, ← sq, mul_pow, sq_sqrt (Nat.cast_nonneg m), sq_sqrt (Nat.cast_nonneg n)]
  linarith only [h, h₁]

/-- The product of the last j ratios is bounded by `r^j`. This is the
coefficient estimate for the second moment. -/
theorem laguerre_product {m n j : ℕ} {x r : ℝ} (hnm : n ≤ m) (hj : j ≤ n)
    (hr : 0 < r) (hx : (√m + √n * r) * (√m * r + √n) ≤ x * r) :
    √(m.descFactorial j) * √(n.descFactorial j) *
      (evolve (m - j) (X ^ (n - j))).eval x ≤ r ^ j * (evolve m (X ^ n)).eval x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := laguerre_ratio (show 1 ≤ n - j by omega) (Nat.sub_le_sub_right hnm j)
      hr (lower_threshold (j := j) hr hx)
    rw [Nat.sub_sub, Nat.sub_sub] at h
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      sqrt_mul (Nat.cast_nonneg _), sqrt_mul (Nat.cast_nonneg _)]
    calc
      _ = √(m.descFactorial j) * √(n.descFactorial j) *
          (√(m - j : ℕ) * √(n - j : ℕ) * (evolve (m - (j + 1)) (X ^ (n - (j + 1)))).eval x) := by
          ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤
          √(m.descFactorial j) * √(n.descFactorial j))).trans (by
            rw [pow_succ', mul_assoc r, mul_left_comm _ r]
            exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hr.le)

theorem edgeRatio_threshold {m n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let r := edgeRatio m n s
    (√m + √n * r) * (√m * r + √n) = (√m + √n + s) ^ 2 * r := by
  intro r
  linarith only [(edgeRatio_spec hn hnm hs).2.2]

theorem laguerre_ratio_edge {m n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let x := (√m + √n + s) ^ 2
    √m * √n * (evolve (m - 1) (X ^ (n - 1))).eval x ≤
      edgeRatio m n s * (evolve m (X ^ n)).eval x :=
  laguerre_ratio hn hnm (edgeRatio_spec hn hnm hs).1 (edgeRatio_threshold hn hnm hs).le

theorem laguerre_product_edge {m n j : ℕ} {s : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hj : j ≤ n) (hs : 0 < s) :
    let x := (√m + √n + s) ^ 2
    √(m.descFactorial j) * √(n.descFactorial j) *
      (evolve (m - j) (X ^ (n - j))).eval x ≤
        edgeRatio m n s ^ j * (evolve m (X ^ n)).eval x :=
  laguerre_product hnm hj (edgeRatio_spec hn hnm hs).1 (edgeRatio_threshold hn hnm hs).le

/-- The logarithmic derivative lies between zero and the lower stationary point. -/
theorem laguerre_log_deriv_edge {m n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let x := (√m + √n + s) ^ 2
    let q := evolve m (X ^ n)
    |(derivative q).eval x / q.eval x| ≤ (n + √m * √n * edgeRatio m n s) / x := by
  intro x q
  have hx : (√m + √n) ^ 2 ≤ x :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hs.le) 2
  obtain ⟨hp, hd, _⟩ := evolve_X_pow_bounds hn hnm le_rfl hx
  rw [abs_of_nonneg (div_nonneg hd hp.le), div_le_div_iff₀ hp (by unfold x; positivity),
    mul_comm _ x]
  exact laguerre_slope hn hnm le_rfl (edgeRatio_spec hn hnm hs).1 (edgeRatio_threshold hn hnm hs).le

end LaguerreRatio

section SharpRatio

open Polynomial Real

/-- The last ratio of the isotropic polynomials, taken to be zero at n = 0. -/
noncomputable def sharpRatio (m n : ℕ) (x : ℝ) : ℝ :=
  √m * √n * (evolve (m-1) (X^(n-1))).eval x / (evolve m (X^n)).eval x

variable {m n j : ℕ} {x s : ℝ}

private lemma polynomial_pos (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) :
    0 < (evolve m (X^n)).eval x := by
  rcases n with _ | n
  · simp
  · exact (evolve_X_pow_bounds (by omega) hnm le_rfl hx).1

private lemma previous_edge (hx : (√m + √n)^2 ≤ x) (j : ℕ) :
    (√(m-j:ℕ) + √(n-j:ℕ))^2 ≤ x :=
  le_trans (by gcongr <;> exact Nat.sub_le _ _) hx

lemma sharpRatio_pos (hn : 1 ≤ n) (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) :
    0 < sharpRatio m n x := by
  have hm := hn.trans hnm
  have hp := polynomial_pos (Nat.sub_le_sub_right hnm 1) (previous_edge hx 1)
  have hq := polynomial_pos hnm hx
  unfold sharpRatio
  positivity

lemma sharpRatio_bounds (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) :
    0 ≤ sharpRatio m n x ∧ sharpRatio m n x ≤ 1 := by
  rcases n with _ | n
  · simp [sharpRatio]
  have hn : 1 ≤ n+1 := by omega
  refine ⟨(sharpRatio_pos hn hnm hx).le, ?_⟩
  unfold sharpRatio
  rw [div_le_iff₀ (polynomial_pos hnm hx)]
  exact laguerre_ratio hn hnm one_pos (by simpa [sq] using hx)

/-- Three-term recurrence with the denominator cleared. -/
lemma sharpRatio_recurrence (hnm : n ≤ m)
    (hx : (√(m+1:ℕ) + √(n+1:ℕ))^2 ≤ x) :
    sharpRatio (m+1) (n+1) x * (x - (m + n + 1 : ℝ) - √m * √n * sharpRatio m n x) =
      √(m+1:ℕ) * √(n+1:ℕ) := by
  have hx' : (√m + √n)^2 ≤ x := by simpa using previous_edge hx 1
  have hp := polynomial_pos hnm hx'
  have hq := polynomial_pos (Nat.succ_le_succ hnm) hx
  have he : (evolve (m+1) (X^(n+1))).eval x =
      (x - (m+n+1:ℝ) - √m * √n * sharpRatio m n x) * (evolve m (X^n)).eval x := by
    rw [laguerre_recurrence, eval_sub, eval_mul, eval_sub, eval_X, eval_add,
      eval_add, eval_natCast, eval_natCast, eval_one, eval_mul, eval_mul,
      eval_natCast, eval_natCast]
    unfold sharpRatio
    rw [← mul_div_assoc, sub_mul (x - _), div_mul_cancel₀ _ hp.ne',
      ← mul_assoc (√m * √n), ← sq (√m * √n),
      mul_pow, sq_sqrt (Nat.cast_nonneg m), sq_sqrt (Nat.cast_nonneg n)]
  unfold sharpRatio at *
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_iff hq.ne']
  rw [he]
  ring

private lemma ratio_mono_step (hnm : n ≤ m) (hx : (√(m+1:ℕ) + √(n+1:ℕ))^2 ≤ x) :
    sharpRatio m n x ≤ sharpRatio (m+1) (n+1) x := by
  induction n generalizing m with
  | zero =>
    simpa [sharpRatio] using (sharpRatio_bounds (Nat.succ_le_succ hnm) hx).1
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hnm' := Nat.le_of_succ_le_succ hnm
      have hx' : (√(m+1:ℕ) + √(n+1:ℕ))^2 ≤ x := by simpa using previous_edge hx 1
      have hx₀ : (√m + √n)^2 ≤ x := by simpa using previous_edge hx' 1
      have hprev := ih hnm' hx'
      have h₀ := (sharpRatio_bounds hnm' hx₀).1
      have h₁ := (sharpRatio_bounds hnm hx').1
      have h₂ := (sharpRatio_bounds (Nat.succ_le_succ hnm) hx).1
      have hrec := sharpRatio_recurrence hnm hx
      have hd := pos_of_mul_pos_right (hrec.trans_gt (by positivity)) h₂
      apply le_of_mul_le_mul_right _ hd
      rw [hrec]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ h₁)
        ((sharpRatio_recurrence hnm' hx').trans_le (by gcongr <;> omega))
      gcongr <;> omega

lemma sharpRatio_mono (hnm : n ≤ m) (hj : j ≤ n) (hx : (√m + √n)^2 ≤ x) :
    sharpRatio (m-j) (n-j) x ≤ sharpRatio m n x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hm := hj.trans hnm
    refine le_trans ?_ (ih (Nat.le_of_succ_le hj))
    have heq : m-j = m-(j+1)+1 := by omega
    have heq' : n-j = n-(j+1)+1 := by omega
    rw [heq, heq']
    apply ratio_mono_step (Nat.sub_le_sub_right hnm _)
    rw [← heq, ← heq']
    exact previous_edge hx _

theorem sharp_product (hnm : n ≤ m) (hx : (√m + √n)^2 ≤ x) (j : ℕ) (hj : j ≤ n) :
    √(m.descFactorial j) * √(n.descFactorial j) *
      (evolve (m-j) (X^(n-j))).eval x ≤ sharpRatio m n x ^ j * (evolve m (X^n)).eval x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := sharpRatio_mono hnm (Nat.le_of_succ_le hj) hx
    unfold sharpRatio at h
    rw [div_le_iff₀ (polynomial_pos (Nat.sub_le_sub_right hnm j) (previous_edge hx j)),
      Nat.sub_sub, Nat.sub_sub] at h
    have hr := (sharpRatio_bounds hnm hx).1
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      sqrt_mul (Nat.cast_nonneg _), sqrt_mul (Nat.cast_nonneg _)]
    calc
      _ = √(m.descFactorial j) * √(n.descFactorial j) *
          (√(m-j:ℕ) * √(n-j:ℕ) * (evolve (m-(j+1)) (X^(n-(j+1)))).eval x) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤
        √(m.descFactorial j) * √(n.descFactorial j))).trans (by
          rw [pow_succ', mul_assoc (sharpRatio m n x), mul_left_comm]
          exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hr)

theorem sharp_ratio (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let x := (√m + √n + s)^2
    let R := sharpRatio m n x
    0 < R ∧ R ≤ edgeRatio m n s ∧
    ∀ j ≤ n, √(m.descFactorial j) * √(n.descFactorial j) *
      (evolve (m-j) (X^(n-j))).eval x ≤ R^j * (evolve m (X^n)).eval x := by
  intro x R
  have hx : (√m + √n)^2 ≤ x := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hs.le) 2
  exact ⟨sharpRatio_pos hn hnm hx, (div_le_iff₀ (polynomial_pos hnm hx)).mpr
    (laguerre_ratio_edge hn hnm hs), sharp_product hnm hx⟩

end SharpRatio

section LaguerreDerivative

open Polynomial Real

/- In the three-term recurrence, f, g and h are successive polynomial
values, starting with the highest degree. The recurrence and its derivative
bound the next difference of logarithmic derivatives. -/
private lemma slope_step {a b c d z f g h f' g' h' : ℝ}
    (hb : 0 < b) (hba : b < a) (hz : a + b ≤ z)
    (hc : 0 ≤ c) (hd : d ≤ a * b) (hg : 0 < g) (hh : 0 < h)
    (hrec : f = z * g - c * h) (hdrec : f' = g + z * g' - c * h')
    (hr : c * h ≤ b * g) (hs : (a - b) * (g' / g - h' / h) ∈ Set.Icc (0 : ℝ) 1) :
    0 < f ∧ 0 < g ∧ d * g ≤ b * f ∧
      (a - b) * (f' / f - g' / g) ∈ Set.Icc (0 : ℝ) 1 := by
  have hbound : a * g ≤ f := by linarith only [hrec, hr, mul_le_mul_of_nonneg_right hz hg.le]
  have hf := (mul_pos (hb.trans hba) hg).trans_le hbound
  refine ⟨hf, hg, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hd hg.le, mul_le_mul_of_nonneg_left hbound hb.le]
  have he : f * ((a - b) * (f' / f - g' / g)) =
      (a - b) * g + c * h * ((a - b) * (g' / g - h' / h)) := by
    rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hf.ne', hdrec, hrec]
    field_simp
    ring
  constructor
  · apply nonneg_of_mul_nonneg_right _ hf
    rw [he]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hba.le) hg.le)
      (mul_nonneg (mul_nonneg hc hh.le) hs.1)
  · apply le_of_mul_le_mul_left _ hf
    rw [he, mul_one]
    linarith only [hbound, hr, mul_le_of_le_one_right (mul_nonneg hc hh.le) hs.2]

variable {m n j : ℕ} {a b y s : ℝ}

/-- The bound on a single difference of logarithmic derivatives.
The same a and b work at lower degrees because both dimensions decrease. -/
private lemma consecutive_slopes (hnm : n ≤ m) (hb : 0 < b) (hba : b < a)
    (hmn : (m : ℝ) * n ≤ a * b) (hy : (m : ℝ) + n + a + b ≤ y) :
    let p := evolve m (X ^ n)
    let q := evolve (m - 1) (X ^ (n - 1))
    0 < p.eval y ∧ 0 < q.eval y ∧ (m : ℝ) * n * q.eval y ≤ b * p.eval y ∧
      (a - b) * (p.derivative.eval y / p.eval y - q.derivative.eval y / q.eval y) ∈
        Set.Icc (0 : ℝ) 1 := by
  induction n generalizing m with
  | zero => simp [Set.mem_Icc, hb.le]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hm : (m : ℝ) * n ≤ a * b := le_trans (by gcongr <;> omega) hmn
      push_cast at hy
      obtain ⟨hg, hh, hr, hs⟩ := ih (Nat.le_of_succ_le_succ hnm) hm (by linarith)
      have hrec := congrArg (fun p : Polynomial ℝ => p.eval y) (laguerre_recurrence m n)
      have hdrec := congrArg (fun p : Polynomial ℝ => p.derivative.eval y) (laguerre_recurrence m n)
      simp only [map_sub, map_add, derivative_mul, derivative_natCast, derivative_one,
        derivative_X, zero_mul, mul_zero, zero_add, add_zero, sub_zero, one_mul,
        eval_mul, eval_X, eval_natCast, eval_one, eval_sub, eval_add] at hrec hdrec
      exact slope_step hb hba (by linarith only [hy]) (by positivity) hmn
        hg hh hrec hdrec hr hs

private lemma slope_difference (hnm : n ≤ m) (hj : j ≤ n) (hb : 0 < b) (hba : b < a)
    (hmn : (m : ℝ) * n ≤ a * b) (hy : (m : ℝ) + n + a + b ≤ y) :
    let p := evolve m (X ^ n)
    let q := evolve (m - j) (X ^ (n - j))
    0 < p.eval y ∧ 0 < q.eval y ∧
      (a - b) * (p.derivative.eval y / p.eval y - q.derivative.eval y / q.eval y) ∈
        Set.Icc (0 : ℝ) j := by
  induction j with
  | zero => simp [(consecutive_slopes hnm hb hba hmn hy).1]
  | succ j ih =>
    obtain ⟨hp, _, h₀, h₁⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨_, hq, _, hk₀, hk₁⟩ := consecutive_slopes (Nat.sub_le_sub_right hnm j) hb hba
      (le_trans (by gcongr <;> exact Nat.sub_le _ _) hmn)
      (le_trans (by gcongr <;> exact Nat.sub_le _ _) hy)
    rw [Nat.sub_sub, Nat.sub_sub] at hq hk₀ hk₁
    refine ⟨hp, hq, ?_, ?_⟩
    · linarith only [h₀, hk₀]
    · push_cast
      linarith only [h₁, hk₁]

/-- The derivative estimate for the coefficients of the orthogonal expansion
at all y above the threshold. Here a and b are the two terms in Δ(x) = a − b. -/
theorem laguerre_deriv_bound (hn : 1 ≤ n) (hnm : n ≤ m) (hj : j ≤ n) (hs : 0 < s)
    (hy : (√m + √n + s)^2 ≤ y) :
    let r := edgeRatio m n s
    let D := √m * √n * (1/r - r)
    let f := fun z : ℝ => (evolve (m - j) (X ^ (n - j))).eval z / (evolve m (X ^ n)).eval z
    DifferentiableAt ℝ f y ∧
      √(m.descFactorial j) * √(n.descFactorial j) * |deriv f y| ≤ j * r^j / D := by
  intro r D f
  have hm := hn.trans hnm
  have hr : 0 < r := (edgeRatio_spec hn hnm hs).1
  have hr' : r < 1 := (edgeRatio_spec hn hnm hs).2.1
  have h : (√m + √n * r) * (√m * r + √n) ≤ y * r :=
    (edgeRatio_threshold hn hnm hs).trans_le (mul_le_mul_of_nonneg_right hy hr.le)
  let a := √m * √n / r
  let b := √m * √n * r
  have hb : 0 < b := by unfold b; positivity
  have hba : b < a := by
    unfold a b
    rw [lt_div_iff₀ hr, mul_assoc]
    exact mul_lt_of_lt_one_right (by positivity) (by nlinarith)
  have hd : D = a - b := by unfold a b D; ring
  have hab : (m : ℝ) * n = a * b := by
    unfold a b
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hr.ne',
      ← sq, mul_pow, sq_sqrt (Nat.cast_nonneg m), sq_sqrt (Nat.cast_nonneg n)]
  have ht : (m : ℝ) + n + a + b ≤ y := by
    apply le_of_mul_le_mul_right _ hr
    unfold a b
    linarith only [h, div_mul_cancel₀ (√m * √n) hr.ne',
      congrArg (fun t : ℝ => t * r) (sq_sqrt (Nat.cast_nonneg m)),
      congrArg (fun t : ℝ => t * r) (sq_sqrt (Nat.cast_nonneg n))]
  let p := evolve m (X ^ n)
  let q := evolve (m - j) (X ^ (n - j))
  let u := p.derivative.eval y / p.eval y - q.derivative.eval y / q.eval y
  obtain ⟨hp, hq, h₀, h₁⟩ := slope_difference hnm hj hb hba hab.le ht
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right h₀ (sub_pos.mpr hba)
  have hu' : u ≤ j / D := by
    rw [hd, le_div_iff₀ (sub_pos.mpr hba), mul_comm]
    exact h₁
  have hderiv : HasDerivAt f (-(q.eval y / p.eval y * u)) y := by
    convert! (q.hasDerivAt y).div (p.hasDerivAt y) hp.ne' using 1
    unfold u p q
    field_simp
    ring
  have hc : √(m.descFactorial j) * √(n.descFactorial j) * (q.eval y / p.eval y) ≤ r^j := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    exact laguerre_product hnm hj hr h
  refine ⟨hderiv.differentiableAt, ?_⟩
  rw [hderiv.deriv, abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg hq.le hp.le) hu),
    ← mul_assoc, mul_comm (j : ℝ) _, mul_div_assoc]
  exact mul_le_mul hc hu' hu (pow_nonneg hr.le _)

end LaguerreDerivative

end SubGaussian.UpperTails
