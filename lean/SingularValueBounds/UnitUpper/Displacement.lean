import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import SingularValueBounds.UnitUpper.Directions
import SingularValueBounds.UnitUpper.Laguerre
import SingularValueBounds.UnitUpper.Normalisation
import SingularValueBounds.UnitUpper.Projection
import SingularValueBounds.UnitUpper.SphericalBound
import SingularValueBounds.UnitUpper.SphericalMoments
import SingularValueBounds.UnitUpper.Stopping

/-! # The change in the exponent and the loss on the complementary event -/

namespace SubGaussian.UpperTails

section AbelExponent

open Real Set

variable {u τ r ρ : ℝ}

/-- Integrating a nonnegative derivative of the difference gives a
comparison of increments. -/
private lemma increments {f g f' g' : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hab : a ≤ b) (hd : ∀ t ∈ Ioo a b, c * g' t ≤ f' t) :
    c * (g b - g a) ≤ f b - f a := by
  have h (t : ℝ) := (hf t).sub ((hg t).const_mul c)
  have hmono : MonotoneOn (fun t => f t - c * g t) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => f' t - c * g' t)
      (convex_Icc _ _) (fun t _ => (h t).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun t _ => (h t).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun t ht => sub_nonneg.mpr (hd t ht)
  linarith only [hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

/-- A nonnegative decreasing multiplier in the derivative favours the
left-hand interval. After the peak at 1 it reduces the negative contribution. -/
private lemma weighted_increments {f g d M : ℝ → ℝ} {a L : ℝ}
    (hf : ∀ t, HasDerivAt f (M t * d t) t) (hg : ∀ t, HasDerivAt g (d t) t)
    (hm : AntitoneOn M (Ici a)) (hm₁ : 0 ≤ M 1)
    (hd : ∀ t ∈ Icc a 1, 0 ≤ d t) (hd' : ∀ t, 1 ≤ t → d t ≤ 0)
    (ha : a ≤ 1) (hu : a ≤ u) (hl : u ≤ 1 → 0 ≤ L) (hl' : L ≤ 1)
    (h : L * (g 1 - g a) ≤ g u - g a) :
    L * (f 1 - f a) ≤ f u - f a := by
  have hleft (v : ℝ) (hv : a ≤ v) (hv' : v ≤ 1) :
      M v * (g v - g a) ≤ f v - f a := by
    refine increments hf hg hv fun t ht => ?_
    exact mul_le_mul_of_nonneg_right (hm ht.1.le hv ht.2.le)
      (hd t ⟨ht.1.le, ht.2.le.trans hv'⟩)
  rcases le_total u 1 with hu' | hu'
  · have hright : -(M u) * (g 1 - g u) ≤ -f 1 - -f u := by
      refine increments (fun t => (hf t).neg) hg hu' fun t ht => ?_
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (hm hu (hu.trans ht.1.le) ht.1.le)
        (hd t ⟨hu.trans ht.1.le, ht.2.le⟩))
    have hM := hm₁.trans (hm hu ha hu')
    linarith only [mul_le_mul_of_nonneg_left h hM,
      mul_le_mul_of_nonneg_left hright (hl hu'),
      mul_le_mul_of_nonneg_left (hleft u hu hu') (sub_nonneg.mpr hl')]
  · have hright : M 1 * (g u - g 1) ≤ f u - f 1 := by
      refine increments hf hg hu' fun t ht => ?_
      exact mul_le_mul_of_nonpos_right (hm ha (ha.trans ht.1.le) ht.1.le) (hd' _ ht.1.le)
    linarith only [hright, mul_le_mul_of_nonneg_left h hm₁,
      mul_le_mul_of_nonneg_left (hleft 1 ha le_rfl) (sub_nonneg.mpr hl')]

private noncomputable def phi (x : ℝ) := sinh x / (x * (1 + cosh x)^2)

private lemma phi_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt phi ((x*(2-cosh x) - sinh x)/(x^2 * (1+cosh x)^2)) x := by
  have hc := cosh_pos x
  have h := (hasDerivAt_sinh x).div
    ((hasDerivAt_id' x).mul (((hasDerivAt_cosh x).const_add 1).pow 2)) (by
      change x * (1 + cosh x)^2 ≠ 0; positivity)
  convert! h using 1
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  linarith only [congrArg (fun y => x*y) (cosh_sq_sub_sinh_sq x)]

private lemma phi_antitone : AntitoneOn phi (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun x hx => (phi_deriv hx).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [isOpen_Ioi.interior_eq]
  · exact fun _ hx => (phi_deriv hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(phi_deriv hx).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (one_le_cosh x) (le_of_lt hx),
      self_le_sinh_iff.mpr (le_of_lt hx)]

/-- The even kernel expressed as a function of the squared argument. -/
private noncomputable def profile (τ w : ℝ) :=
  (1 + cosh τ) / (1 + cosh (τ * √w)) - 1

private lemma profile_deriv (_hτ : 0 < τ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (profile τ) (-((1 + cosh τ)*τ^2/2) * phi (τ * √w)) w := by
  have hc := cosh_pos (τ * √w)
  have h := ((hasDerivAt_const w (1 + cosh τ)).div
    ((((hasDerivAt_sqrt hw.ne').const_mul τ).cosh).const_add 1) (by positivity)).sub_const 1
  convert! h using 1
  unfold phi
  field_simp
  ring

private lemma profile_convex (hτ : 0 < τ) : ConvexOn ℝ (Ici 0) (profile τ) := by
  have hc : ContinuousOn (profile τ) (Ici 0) := by
    intro w _
    have := cosh_pos (τ * √w)
    unfold profile
    fun_prop (disch := positivity)
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0) hc <;> rw [interior_Ici]
  · exact fun _ hw => (profile_deriv hτ hw).differentiableAt.differentiableWithinAt
  · intro w hw v hv hwv
    rw [(profile_deriv hτ hw).deriv, (profile_deriv hτ hv).deriv]
    have := cosh_pos τ
    exact mul_le_mul_of_nonpos_left (phi_antitone
      (mul_pos hτ (sqrt_pos.mpr hw)) (mul_pos hτ (sqrt_pos.mpr hv))
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hwv) hτ.le)) (neg_nonpos.mpr (by positivity))

/-- Fill the removable singularity of the secant slope at 1. -/
private noncomputable def secant (f : ℝ → ℝ) (x : ℝ) :=
  if x = 1 then deriv f 1 else slope f 1 x

private lemma secant_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    (hd : DifferentiableAt ℝ f 1) : MonotoneOn (secant f) (Ici 0) := by
  intro a ha b hb hab
  unfold secant
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · subst a
    exact hf.deriv_le_slope (mem_Ici.mpr zero_le_one) hb (lt_of_le_of_ne hab (Ne.symm h₂)) hd
  · subst b
    rw [slope_comm]
    exact hf.slope_le_deriv ha (mem_Ici.mpr zero_le_one) (lt_of_le_of_ne hab h₁) hd
  · exact hf.slope_mono (mem_Ici.mpr zero_le_one) ⟨ha, h₁⟩ ⟨hb, h₃⟩ hab

private noncomputable def baseWeight (τ u : ℝ) :=
  -(4*τ/3) * secant (profile τ) (u^2)

private lemma baseWeight_mono (hτ : 0 < τ) : AntitoneOn (baseWeight τ) (Ici 0) := by
  intro x hx y _ hxy
  have hd := (profile_deriv hτ zero_lt_one).differentiableAt
  exact mul_le_mul_of_nonpos_left (secant_mono (profile_convex hτ) hd
    (sq_nonneg x) (sq_nonneg y) (pow_le_pow_left₀ hx hxy 2)) (neg_nonpos.mpr (by positivity))

private lemma baseWeight_pos (hτ : 0 < τ) : 0 ≤ baseWeight τ 1 := by
  have := cosh_pos τ
  unfold baseWeight secant
  rw [one_pow, if_pos rfl, (profile_deriv hτ zero_lt_one).deriv, sqrt_one, mul_one, ← mul_assoc, neg_mul_neg]
  unfold phi
  have := sinh_nonneg_iff.mpr hτ.le
  positivity

/-- An odd primitive of the even comparison kernel. -/
private noncomputable def primitive (τ u : ℝ) : ℝ :=
  (1+cosh τ) * ((1 - exp (-τ*u)) / (1 + exp (-τ*u))) - τ*u

private lemma primitive_odd (τ : ℝ) : primitive τ (-1) = -primitive τ 1 := by
  unfold primitive
  rw [mul_neg, neg_mul, mul_one, neg_neg, exp_neg]
  field_simp
  ring

private noncomputable def base (τ u : ℝ) := τ * ((1+cosh τ)/(1+cosh (τ*u)) - 1)

private lemma cosh_exp (v : ℝ) :
    1 + cosh v = (1 + exp (-v))^2 / (2 * exp (-v)) := by
  rw [cosh_eq, exp_neg]
  field_simp
  ring

private lemma primitive_deriv (τ u : ℝ) : HasDerivAt (primitive τ) (base τ u) u := by
  have h := ((hasDerivAt_id' u).const_mul (-τ)).exp
  have h₁ := ((h.const_sub 1).div (h.const_add 1) (by positivity)).const_mul (1 + cosh τ)
  convert! h₁.sub ((hasDerivAt_id' u).const_mul τ) using 1
  unfold base
  rw [cosh_exp (τ*u), ← neg_mul]
  field_simp
  ring

private lemma Q_deriv (t : ℝ) : HasDerivAt abelQ (3/4 * (1-t^2)) t := by
  have ht := hasDerivAt_id' t
  convert! ((((ht.const_add 1).pow 2).mul (ht.const_sub 2)).div_const 4) using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma base_factor (τ t : ℝ) :
    base τ t = baseWeight τ t * (3/4 * (1-t^2)) := by
  have h : profile τ 1 = 0 := by
    have := cosh_pos τ
    unfold profile
    rw [sqrt_one, mul_one, div_self (by positivity), sub_self]
  have h₁ : base τ t = τ * profile τ (t^2) := by
    unfold base profile
    rw [sqrt_sq_eq_abs]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, mul_neg, cosh_neg]
  rw [h₁]
  unfold baseWeight secant
  split_ifs with he
  · rw [he, h]; ring
  · rw [slope_def_field, h, sub_zero]
    field_simp
    ring

private lemma Q_bounds (hu : 0 ≤ u) (hu' : u ≤ 2) :
    0 ≤ abelQ u ∧ abelQ u ≤ 1 ∧ (u ≤ 1 → 1/2 ≤ abelQ u) := by
  unfold abelQ
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num), ?_, ?_⟩
  · linarith only [mul_nonneg (sq_nonneg (1-u)) (by positivity : 0 ≤ 2+u)]
  · intro h
    linarith only [mul_nonneg hu (sub_nonneg.mpr (pow_le_one₀ hu h (n := 2))), hu]

private lemma primitive_comparison (hτ : 0 < τ) (hu : 0 ≤ u) (hu' : u ≤ 2) :
    abelQ u * (primitive τ 1 - primitive τ (-1)) ≤
      primitive τ u - primitive τ (-1) := by
  have hf (t : ℝ) : HasDerivAt (primitive τ) (baseWeight τ t * (3/4*(1-t^2))) t := by
    rw [← base_factor]; exact primitive_deriv _ _
  obtain ⟨_, hq, hq'⟩ := Q_bounds hu hu'
  have hd : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ 3/4 * (1-t^2) := fun t ht =>
    mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2))
  have hd' : ∀ t : ℝ, 1 ≤ t → 3/4 * (1-t^2) ≤ 0 := fun t ht =>
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (one_le_pow₀ ht))
  have h := weighted_increments (L := 2*abelQ u - 1) hf Q_deriv (baseWeight_mono hτ)
    (baseWeight_pos hτ) hd hd' zero_le_one hu (fun h => by linarith [hq' h]) (by linarith)
    (by norm_num [abelQ]; linarith)
  have hz : primitive τ 0 = 0 := by simp [primitive]
  rw [primitive_odd]
  rw [hz] at h
  linarith only [h]

private noncomputable def tilt (n : ℕ) (ρ τ t : ℝ) :=
  (n : ℝ) / 2 * ((1 + exp (-τ*t)) / (1 + ρ * exp (-τ*t))) ^ 2

private lemma tilt_antitone (n : ℕ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hτ : 0 < τ) :
    AntitoneOn (tilt n ρ τ) (Ici (-1)) := by
  intro a _ b _ hab
  unfold tilt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr hτ.le))
  linarith only [mul_nonneg (sub_nonneg.mpr hρ') (sub_nonneg.mpr h)]

private lemma base_sign (hτ : 0 < τ) :
    (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ base τ t) ∧ (∀ t, 1 ≤ t → base τ t ≤ 0) := by
  constructor
  · intro t ht
    refine mul_nonneg hτ.le (sub_nonneg.mpr ((one_le_div (by have := cosh_pos (τ * t); positivity)).mpr ?_))
    have h := mul_le_of_le_one_right hτ.le (abs_le.mpr ht)
    exact add_le_add_right (cosh_le_cosh.mpr (by rwa [abs_mul, abs_of_pos hτ])) _
  · intro t ht
    refine mul_nonpos_of_nonneg_of_nonpos hτ.le
      (sub_nonpos.mpr ((div_le_one (by have := cosh_pos (τ * t); positivity)).mpr ?_))
    have h := le_mul_of_one_le_right hτ.le ht
    exact add_le_add_right (cosh_le_cosh.mpr (by rw [abs_of_pos hτ]; exact h.trans (le_abs_self _))) _

variable {m n : ℕ} {x p : ℝ}

private noncomputable def action (m n : ℕ) (x ρ τ t : ℝ) :=
  -(abelF m n (abelBeta ρ (exp (-τ*t))) x) / 2

private lemma beta_deriv (hρ : 0 < ρ) (τ t : ℝ) :
    HasDerivAt (fun v => abelBeta ρ (exp (-τ*v)))
      (-τ * ρ * exp (-τ*t) / (1 + ρ * exp (-τ*t))^2) t := by
  have h := (((hasDerivAt_id' t).const_mul (-τ)).exp).const_mul ρ
  convert! h.div (h.const_add 1) (by positivity) using 1
  ring

private lemma action_deriv (hρ : 0 < ρ) (hm : (m : ℝ)*ρ = p) (hn : p*ρ = n)
    (hx : x = m + n + 2*p*cosh τ) (t : ℝ) :
    HasDerivAt (action m n x ρ τ) (tilt n ρ τ t * base τ t) t := by
  let g := exp (-τ*t)
  let y := abelBeta ρ g
  have hg : 0 < g := exp_pos _
  have hy : 0 < y := by unfold y abelBeta; positivity
  have he : 1 - y = 1 / (1 + ρ*g) := by unfold y abelBeta; field_simp; ring
  have hy' : 0 < 1 - y := by rw [he]; positivity
  have h := beta_deriv hρ τ t
  have hd := (((h.mul_const x).sub ((h.log hy.ne').const_mul (n : ℝ))).add
    (((h.const_sub 1).log hy'.ne').const_mul (m : ℝ))).neg.div_const 2
  have hgap : x - n / y - m / (1 - y) = 2*p*(cosh τ - cosh (τ*t)) := by
    have hcosh : cosh (τ*t) = (1/g + g)/2 := by
      rw [cosh_eq, show g = exp (-(τ*t)) by unfold g; rw [neg_mul],
        one_div, ← exp_neg, neg_neg]
    rw [hcosh, he, hx]
    unfold y abelBeta
    field_simp
    linarith only [hm, hn, congrArg (fun z => z * g^2 * ρ) hm]
  convert! hd using 1
  calc
    _ = τ * n * g / (1 + ρ * g)^2 * (cosh τ - cosh (τ*t)) := by
      have h₁ : 1 + cosh (τ*t) = (1+g)^2 / (2*g) := by
        rw [cosh_exp, ← neg_mul]
      have h₂ : (1+cosh τ) / (1+cosh (τ*t)) - 1 =
          (cosh τ - cosh (τ*t)) / ((1+g)^2 / (2*g)) := by
        rw [← h₁]
        have := cosh_pos (τ*t)
        field_simp
        ring
      unfold tilt base
      rw [h₂]
      unfold g
      field_simp
    _ = (-(-τ * ρ * g / (1 + ρ * g)^2) / 2) * (x - n / y - m / (1-y)) := by
      rw [hgap, ← hn]
      ring
    _ = _ := by unfold y g; ring

private lemma action_comparison (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hτ : 0 < τ)
    (hm : (m : ℝ)*ρ = p) (hn : p*ρ = n) (hx : x = m + n + 2*p*cosh τ)
    (hu : 0 ≤ u) (hu' : u ≤ 2) :
    abelQ u * (action m n x ρ τ 1 - action m n x ρ τ (-1)) ≤
      action m n x ρ τ u - action m n x ρ τ (-1) := by
  obtain ⟨hd, hd'⟩ := base_sign hτ
  obtain ⟨hl, hl', _⟩ := Q_bounds hu hu'
  exact weighted_increments (action_deriv hρ hm hn hx) (primitive_deriv τ)
    (tilt_antitone n hρ hρ' hτ) (by unfold tilt; positivity) hd hd' (by norm_num)
    (by linarith) (fun _ => hl) hl' (primitive_comparison hτ hu hu')

lemma abel_endpoints (hρ : 0 < ρ) (hr : 0 < r) (hm : (m : ℝ)*ρ = p) (hn : p*ρ = n)
    (hx : x = m + n + p*r + p/r) (hx₀ : 0 < x) :
    abelBeta ρ r = (n + p*r)/x ∧ abelBeta ρ (1/r) = (n + p/r)/x := by
  unfold abelBeta
  constructor <;> rw [div_eq_div_iff (by positivity) hx₀.ne', hx, ← hn, ← hm] <;>
    field_simp <;> ring

/-- The Abel exponent W(u) is at least I(s)Q(u). -/
theorem abel_rate_comparison (hn : 1 ≤ n) (hnm : n ≤ m) {s : ℝ} (hs : 0 < s)
    (hu : 0 ≤ u) (hu' : u ≤ 2) :
    let x := (√m + √n + s) ^ 2
    let r := edgeRatio m n s
    let ρ := √((n : ℝ) / m)
    let B := abelBeta ρ (1/r)
    let y := abelBeta ρ (r ^ u)
    rate m n s * abelQ u ≤ (abelF m n B x - abelF m n y x) / 2 := by
  intro x r ρ B y
  have hm := hn.trans hnm
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  let τ := -log r
  have hτ : 0 < τ := neg_pos.mpr (log_neg hr hr')
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1 := by
    unfold ρ
    rw [sqrt_le_left zero_le_one, one_pow, div_le_one (by positivity)]
    exact_mod_cast hnm
  let p := √m * √n
  have hmρ : (m : ℝ)*ρ = p := by
    unfold ρ p
    rw [sqrt_div (Nat.cast_nonneg n)]
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  have hnρ : p*ρ = n := by
    unfold ρ p
    rw [sqrt_div (Nat.cast_nonneg n)]
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  have hx : x = m + n + p*r + p/r := threshold_identity hn hnm hs
  have hxt : x = m + n + 2*p*cosh τ := by
    rw [hx, cosh_eq]
    unfold τ
    rw [exp_neg, neg_neg, exp_log hr]
    ring
  have h := action_comparison hρ hρ' hτ hmρ hnρ hxt hu hu'
  have ht : exp (-τ * 1) = r := by unfold τ; rw [neg_neg, mul_one, exp_log hr]
  have ht' : exp (-τ * -1) = 1 / r := by rw [mul_neg, exp_neg, ht, one_div]
  have hu₀ : exp (-τ*u) = r^u := by unfold τ; rw [neg_neg, rpow_def_of_pos hr]
  obtain ⟨h₁, h₂⟩ := abel_endpoints hρ hr hmρ hnρ hx (by unfold x; positivity)
  have he : action m n x ρ τ 1 - action m n x ρ τ (-1) = rate m n s := by
    unfold action abelF
    rw [ht, ht', h₁, h₂]
    unfold x p
    linarith only [stationary_values hn hnm hs]
  rw [he, mul_comm] at h
  unfold action at h
  rw [hu₀, ht'] at h
  unfold y B
  linarith only [h]

/-- The deterministic exponent comparison. -/
theorem abel_exponent (hn : 1 ≤ n) (hnm : n ≤ m) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 2) :
    let x := (√m + √n + s) ^ 2
    let r := edgeRatio m n s
    let ρ := √((n : ℝ) / m)
    let B := abelBeta ρ (1/r)
    let y := abelBeta ρ (r ^ u)
    displacement s r * abelQ u ≤ (abelF m n B x - abelF m n y x) / 2 :=
  (mul_le_mul_of_nonneg_right ((displacement_le_comparison hn hnm hs).trans
    (small_rate hn hnm hs hs')) (Q_bounds hu hu').1).trans (abel_rate_comparison hn hnm hs hu hu')

end AbelExponent

section AbelRateUpper

open Real Set

variable {m n : ℕ} {s : ℝ}

/-- An upper bound on the derivative in terms of √t throughout [0,s]. -/
private lemma upper_speed {t a d c : ℝ} (ht : 0 < t) (hts : t ≤ s) (ha : 0 < a)
    (hc : 0 < c) (hid : a^2 - d^2 = 4*c) :
    √(t * (2*a+t)) * √(1-d^2/(a+t)^2) ≤
      √((2*a+s) * (4*c+s*(2*a+s)) / a^2) * √t := by
  have hs := ht.trans_le hts
  have h : 1 - d^2/(a+t)^2 = (4*c+t*(2*a+t))/(a+t)^2 := by
    field_simp
    linarith only [hid]
  rw [h]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
    sq_sqrt (by positivity), sq_sqrt ht.le]
  calc
    _ ≤ t * (2*a+s) * ((4*c+s*(2*a+s)) / a^2) := by gcongr; linarith
    _ = _ := by ring

private lemma integrate_upper {I v : ℝ → ℝ} {B : ℝ} (hs : 0 < s)
    (h₀ : I 0 = 0) (hc : ContinuousOn I (Icc 0 s))
    (hd : ∀ t ∈ Ioo 0 s, HasDerivAt I (v t) t)
    (hv : ∀ t ∈ Ioo 0 s, v t ≤ B * √t) :
    I s ≤ 2/3 * B * (s * √s) := by
  have h : AntitoneOn (fun t => I t - 2/3 * B * (t * √t)) (Icc 0 s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => v t - B * √t)
      (convex_Icc _ _) (hc.sub (by fun_prop)) ?_ ?_ <;> rw [interior_Icc]
    · intro t ht
      refine HasDerivAt.hasDerivWithinAt ((hd t ht).sub ?_)
      convert! ((hasDerivAt_id' t).mul (hasDerivAt_sqrt ht.1.ne')).const_mul (2/3 * B) using 1
      have ht₀ : 0 < t := ht.1
      field_simp
      rw [sq_sqrt ht₀.le]
      ring
    · exact fun t ht => sub_nonpos.mpr (hv t ht)
  simpa [h₀] using h (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs.le

private lemma short_scale {a c r : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : 4*c ≤ a^2)
    (hs : 0 < s) (hr : 0.82 < r) (hr' : r < 1)
    (he : c * (1-r)^2 = s * (2*a+s) * r) :
    (2*a+s) * (4*c+s*(2*a+s)) / a^2 * (1-r)^2 ≤ 16 * 1.02^2 * s * r := by
  have hr₀ : 0 < r := by linarith
  have h : (1-r)^2 ≤ 0.04 * r := by
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hr'.le)
      (show 1-r ≤ 0.18 by linarith) 2, hr]
  have ht : s * (2*a+s) ≤ 0.04 * c := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [he, mul_le_mul_of_nonneg_left h hc.le]
  have hx : 2*a+s ≤ 2.01*a := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [ht, hac, sq_nonneg s, sq_pos_of_pos ha]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*a+s) * (4.04*c) * (1-r)^2 := by gcongr; linarith
    _ = 4.04 * (2*a+s)^2 * s * r := by
      linarith only [congrArg (fun z => (2*a+s)*z) he]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 2)
        (mul_pos hs hr₀).le, mul_pos (sq_pos_of_pos ha) (mul_pos hs hr₀)]

/-- The upper comparison I(s) ≤ 1.02 J. -/
theorem abel_rate_upper (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s)
    (hr : 0.82 < edgeRatio m n s) :
    rate m n s ≤ 1.02 * displacement s (edgeRatio m n s) := by
  let a := √m + √n
  let c := √m * √n
  let B := √((2*a+s) * (4*c+s*(2*a+s)) / a^2)
  have hm := hn.trans hnm
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hind : rate m n s ≤ 2/3 * B * (s * √s) := by
    refine integrate_upper hs (rate_zero m n) (rate_continuous hn hnm s)
      (fun t ht => rate_deriv hn hnm ht.1) (fun t ht => ?_)
    exact upper_speed ht.1 ht.2.le ha hc (by unfold c; ring)
  obtain ⟨hr₀, hr', he⟩ := edgeRatio_spec hn hnm hs
  have hac : 4*c ≤ a^2 := by unfold a c; linarith only [sq_nonneg (√m-√n)]
  have hscale := short_scale ha hc hac hs hr hr' he
  have hpos := sub_pos.mpr hr'
  have hsq : B ^ 2 = (2*a+s) * (4*c+s*(2*a+s)) / a^2 := sq_sqrt (by positivity)
  refine hind.trans ?_
  unfold displacement
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, hsq, sq_sqrt hs.le, sq_sqrt hr₀.le]
  linarith only [mul_le_mul_of_nonneg_right hscale (pow_pos hs 3).le]

end AbelRateUpper

section AbelDet

open MeasureTheory NLAlib Polynomial Real
open scoped Matrix

variable {m n : ℕ} {s x y : ℝ}

private lemma beta_minus (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let r := edgeRatio m n s
    let x := (√m + √n + s)^2
    abelBeta √((n : ℝ)/m) r = (n + √m * √n * r) / x := by
  intro r x
  have hm := hn.trans hnm
  have hr : 0 < r := (edgeRatio_spec hn hnm hs).1
  have hx : 0 < x := by unfold x; positivity
  have he : abelBeta √((n : ℝ)/m) r = √n * r / (√m + √n * r) := by
    unfold abelBeta
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
    field_simp
  rw [he, div_eq_div_iff (by positivity) hx.ne']
  calc
    _ = √n * (x*r) := by ring
    _ = √n * ((√m + √n * r) * (√m * r + √n)) := by rw [edgeRatio_threshold hn hnm hs]
    _ = _ := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
      simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
      ring

/-- Apply the tangent to log at one to y times the quadratic form divided by n. -/
private lemma angular_domination (hn : 1 ≤ n) {m : ℕ} (hy : 0 < y) (hy' : y < 1)
    {z : ℝ} (hz : 0 < z) :
    (1-y)^((m:ℝ)/2) * exp (y * (x-z) / 2) ≤
      exp ((abelF m n y x + n * log (n / exp 1)) / 2) * z ^ (-(n:ℝ) / 2) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have h := log_le_sub_one_of_pos (show 0 < y*z / n by positivity)
  rw [log_div (by positivity) hn'.ne', log_mul hy.ne' hz.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hn'.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn'.ne'] at hh
  unfold abelF
  rw [Real.rpow_def_of_pos (sub_pos.mpr hy'), Real.rpow_def_of_pos hz,
    ← exp_add, ← exp_add, exp_le_exp, log_div hn'.ne' (exp_pos _).ne', log_exp]
  linarith only [hh]

/-- The angular power identity bounds the spherical integral by the inverse
square root of the characteristic polynomial above its last root. -/
theorem spherical_det (hn : 1 ≤ n) (B : Matrix (Fin m) (Fin n) ℝ)
    (hM : (Matrix.scalar (Fin n) x - Bᵀ * B).PosDef) (hy : 0 < y) (hy' : y < 1) :
    (1-y)^((m:ℝ)/2) * spherical (directionLaw n) y B ≤
      exp ((abelF m n y x + n * log (n / exp 1)) / 2) * (√((Bᵀ * B).charpoly.eval x))⁻¹ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let M := Matrix.scalar (Fin n) x - Bᵀ * B
  let q (v : EuclideanSpace ℝ (Fin n)) := quadForm M v.ofLp
  obtain ⟨hi, he⟩ := angular_power hn hM
  rw [Matrix.eval_charpoly, ← he, spherical, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · exact ae_of_all _ fun _ => mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hy'.le) _) (exp_pos _).le
  filter_upwards [directionLaw_unit] with v hv
  have hz : 0 < q v := hM.quadForm_pos (by
    intro h
    have he : v = 0 := by rw [← WithLp.toLp_ofLp 2 v, h]; rfl
    simp [he] at hv)
  have hq : q v = x - ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2 := by
    unfold q M
    rw [show Matrix.scalar (Fin n) x = x • (1 : Matrix (Fin n) (Fin n) ℝ) from
      Algebra.algebraMap_eq_smul_one x, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      quadForm_sub_left, quadForm_smul_left, quadForm_one, quadForm_conjTranspose_mul_self,
      WithLp.toLp_ofLp, hv, one_pow]
    simp
  have h := angular_domination (x := x) (m := m) hn hy hy' hz
  rw [show x - q v = ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖ ^ 2 by rw [hq, sub_sub_cancel]] at h
  exact h

/-- The normalised determinant times the Abel average on the strict success event. -/
theorem abel_det (hn : 1 ≤ n) (hnm : n ≤ m) (B : Matrix (Fin m) (Fin n) ℝ)
    (hs : 0 < s) (hB : singularValues B 0 < √m + √n + s) {g : ℝ} (hg : 0 < g) :
    let x := (√m + √n + s)^2
    let r := edgeRatio m n s
    let ρ := √((n:ℝ) / m)
    let y := abelBeta ρ g
    abelL g B * √((Bᵀ * B).charpoly.eval x / (evolve m (X^n)).eval x) ≤
      exp ((abelF m n y x - abelF m n (abelBeta ρ r) x)/2) := by
  intro x r ρ y
  have hm := hn.trans hnm
  have hy : 0 < y := by unfold y abelBeta ρ; positivity
  have hy' : y < 1 := by
    unfold y abelBeta
    rw [div_lt_iff₀ (by unfold ρ; positivity)]
    linarith
  have hM := (posDef_sub_gram_iff B (by positivity : 0 < √m + √n + s)).mpr hB
  have hp : 0 < (Bᵀ * B).charpoly.eval x := by rw [Matrix.eval_charpoly]; exact hM.det_pos
  have hq : 0 < (evolve m (X ^ n)).eval x :=
    evolve_X_pow_pos hn hnm le_rfl (pow_lt_pow_left₀ (lt_add_of_pos_right _ hs)
      (by positivity) (by decide))
  have hlow : n * log (n / exp 1) + abelF m n (abelBeta ρ r) x ≤
      log ((evolve m (X^n)).eval x) := by
    rw [beta_minus hn hnm hs, abelF, mul_comm _ x]
    exact normalisation_lower hn hnm hs
  rw [Real.sqrt_div hp.le, ← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hq)]
  refine le_trans (b := exp ((abelF m n y x + n * log (n / exp 1)) / 2))
    ((le_div_iff₀ (Real.sqrt_pos.mpr hp)).mp ?_) ?_
  · rw [div_eq_mul_inv]
    exact spherical_det hn B hM hy hy'
  · rw [← Real.exp_log (Real.sqrt_pos.mpr hq), ← Real.exp_add, Real.exp_le_exp,
      Real.log_sqrt hq.le]
    linarith only [hlow]

end AbelDet

section LossIntegral

open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Set Ω} {P L : Ω → ℝ} {B K q V : ℝ}

/-- The stopped first moment and second moment imply that the integral of
the residual and its squared norm are bounded by the same quantity. -/
private lemma residual_moments (hP : MemLp P 2 μ) (hB : 0 ≤ B) (hq : μ.real S ≤ q)
    (hfirst : 1 ≤ ∫ ω in S, P ω ∂μ) (hsecond : B * (∫ ω, P ω ^ 2 ∂μ) ≤ 1) :
    let Z := fun ω => 1 - B * P ω
    (∫ ω in S, Z ω ∂μ) ≤ q - B ∧ (∫ ω in S, Z ω ^ 2 ∂μ) ≤ q - B := by
  intro Z
  have hi := (hP.integrable (by norm_num)).integrableOn (s := S)
  have h₁ := le_mul_of_one_le_right hB hfirst
  have h₂ : B * (∫ ω in S, P ω ^ 2 ∂μ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hP.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)) hB).trans hsecond
  constructor
  · unfold Z
    rw [integral_sub (integrable_const 1) (hi.const_mul B), setIntegral_const,
      smul_eq_mul, mul_one, integral_const_mul]
    exact sub_le_sub hq h₁
  · have he (ω : Ω) : Z ω ^ 2 = 1 - 2 * B * P ω + B ^ 2 * P ω ^ 2 := by unfold Z; ring
    have hd : IntegrableOn (fun ω => 1 - 2 * B * P ω) S μ :=
      (integrable_const _).sub (hi.const_mul _)
    simp_rw [he]
    rw [integral_add hd (hP.integrable_sq.integrableOn.const_mul _),
      integral_sub (integrable_const 1) (hi.const_mul _), setIntegral_const, smul_eq_mul,
      mul_one, integral_const_mul, integral_const_mul]
    linarith only [hq, h₁, mul_le_mul_of_nonneg_left h₂ hB]

private lemma mixed_integral (hS : NullMeasurableSet S μ) (hP : MemLp P 2 μ)
    (hL : MemLp L 2 μ) (hL₀ : ∀ ω, 0 ≤ L ω) (hK : 0 ≤ K)
    (hpoint : ∀ ω ∈ S, L ω * √(P ω) ≤ K)
    (hB : 0 ≤ B) (hBq : B ≤ q) (hq : μ.real S ≤ q)
    (hsecond : B * (∫ ω, P ω ^ 2 ∂μ) ≤ 1) :
    B * (∫ ω in S, L ω * P ω ∂μ) ≤ K * q ^ (3/2 : ℝ) := by
  have hq₀ := hB.trans hBq
  have hr : MemLp (fun ω => √(P ω)) 2 μ := by
    apply (memLp_two_iff_integrable_sq hP.aemeasurable.sqrt.aestronglyMeasurable).2
    simp only [Real.sq_sqrt']
    exact hP.pos_part.integrable (by norm_num)
  have hm : (∫ ω in S, L ω * P ω ∂μ) ≤ K * (∫ ω in S, √(P ω) ∂μ) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hL.integrable_mul hP).integrableOn
      ((hr.integrable (by norm_num)).const_mul K).integrableOn ?_
    filter_upwards [ae_restrict_mem₀ hS] with ω hω
    have h := mul_le_mul_of_nonneg_right (hpoint ω hω) (sqrt_nonneg (P ω))
    rw [mul_assoc, ← sq, Real.sq_sqrt'] at h
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hL₀ ω)).trans h
  refine (mul_le_mul_of_nonneg_left hm hB).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hK
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (rpow_nonneg hq₀ _)
  rw [mul_pow]
  calc
    _ ≤ B ^ 4 * (μ.real S ^ 3 * ∫ ω, P ω ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left (sqrt_integral_fourth_le μ hP) (by positivity)
    _ = (B ^ 3 * μ.real S ^ 3) * (B * ∫ ω, P ω ^ 2 ∂μ) := by ring
    _ ≤ B ^ 3 * μ.real S ^ 3 := mul_le_of_le_one_right (by positivity) hsecond
    _ ≤ q ^ 3 * q ^ 3 := by gcongr
    _ = _ := by
      rw [← pow_add, ← rpow_mul_natCast hq₀, show (3/2 : ℝ) * ↑(4:ℕ) = ↑(3+3:ℕ) by norm_num,
        Real.rpow_natCast]

/-- Bound the loss on S using Z = 1 − BP there, with B = b². -/
theorem loss_integral (hS : NullMeasurableSet S μ) (hP : MemLp P 2 μ)
    (hL : MemLp L 2 μ) (hL₀ : ∀ ω, 0 ≤ L ω) (hK : 0 ≤ K)
    (hpoint : ∀ ω ∈ S, L ω * √(P ω) ≤ K)
    (hB : 0 ≤ B) (hq : μ.real S ≤ q)
    (hfirst : 1 ≤ ∫ ω in S, P ω ∂μ) (hsecond : B * (∫ ω, P ω ^ 2 ∂μ) ≤ 1)
    (hvar : (∫ ω, (L ω - 1) ^ 2 ∂μ) ≤ V) :
    (∫ ω in S, L ω ∂μ) ≤ q - B + √((q - B)*V) + K * q ^ (3/2 : ℝ) := by
  let Z (ω) := 1 - B * P ω
  let Y (ω) := L ω - 1
  have hZ : MemLp Z 2 μ := (memLp_const 1).sub (hP.const_mul B)
  have hY : MemLp Y 2 μ := hL.sub (memLp_const 1)
  have hz := residual_moments hP hB hq hfirst hsecond
  have hz₀ : 0 ≤ q - B := le_trans (integral_nonneg fun _ => sq_nonneg _) hz.2
  have hc : (∫ ω in S, Z ω * Y ω ∂μ) ≤ √((q-B)*V) := by
    have h := SingularValueBounds.integral_mul_sq_le (hZ.restrict S) (hY.restrict S)
    exact Real.le_sqrt_of_sq_le (h.trans (mul_le_mul hz.2
      ((setIntegral_le_integral hY.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans hvar)
      (integral_nonneg fun _ => sq_nonneg _) hz₀))
  have hm := mixed_integral hS hP hL hL₀ hK hpoint hB (sub_nonneg.mp hz₀) hq hsecond
  have hid (ω : Ω) : L ω = Z ω + Z ω * Y ω + B * (L ω * P ω) := by unfold Z Y; ring
  have hi : IntegrableOn (fun ω => Z ω + Z ω * Y ω) S μ :=
    ((hZ.integrable (by norm_num)).add (hZ.integrable_mul hY)).integrableOn
  conv_lhs => enter [2, ω]; rw [hid ω]
  rw [integral_add (g := fun ω => B * (L ω * P ω)) hi ((hL.integrable_mul hP).const_mul B).integrableOn,
    integral_add (g := fun ω => Z ω * Y ω) (hZ.integrable (by norm_num)).integrableOn
      (hZ.integrable_mul hY).integrableOn,
    integral_const_mul]
  exact add_le_add (add_le_add hz.1 hc) hm

end LossIntegral

section AbelLoss

open MeasureTheory ProbabilityTheory NLAlib Real
open scoped Matrix

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s g : ℝ}

private lemma variance_bound {L : Ω → ℝ} {V : ℝ} (hL : MemLp L 2 μ)
    (hmean : (∫ ω, L ω ∂μ) = 1) (hsecond : (∫ ω, L ω ^ 2 ∂μ) ≤ V) :
    (∫ ω, (L ω - 1) ^ 2 ∂μ) ≤ V - 1 := by
  have hi := hL.integrable (by norm_num)
  have ht : Integrable (fun ω => L ω ^ 2 - 2 * L ω) μ :=
    hL.integrable_sq.sub (hi.const_mul 2)
  simp_rw [show ∀ ω, (L ω - 1) ^ 2 = L ω ^ 2 - 2 * L ω + 1 from fun ω => by ring]
  rw [integral_add ht (integrable_const _), integral_sub hL.integrable_sq (hi.const_mul _),
    integral_const_mul, hmean, integral_const, probReal_univ, one_smul]
  linarith

private lemma abel_rate_eq (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let r := edgeRatio m n s
    let ρ := √((n:ℝ) / m)
    let x := (√m + √n + s)^2
    2 * rate m n s = abelF m n (abelBeta ρ (1/r)) x - abelF m n (abelBeta ρ r) x := by
  intro r ρ x
  let p := √m * √n
  have hm := hn.trans hnm
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr : 0 < r := (edgeRatio_spec hn hnm hs).1
  have hmρ : (m : ℝ)*ρ = p := by
    unfold ρ p
    rw [sqrt_div (Nat.cast_nonneg n)]
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  have hnρ : p*ρ = n := by
    unfold ρ p
    rw [sqrt_div (Nat.cast_nonneg n)]
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  have hx : x = m + n + p*r + p/r := threshold_identity hn hnm hs
  obtain ⟨h₁, h₂⟩ := abel_endpoints hρ hr hmρ hnρ hx (by unfold x; positivity)
  rw [h₁, h₂]
  unfold abelF p x r
  linarith only [stationary_values hn hnm hs]

variable (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hn hnm hi hiso hsg

/-- The second moment after normalising by the mean. -/
theorem normalized_abel_moment (hg : 0 < g) (hg' : g < 1) :
    let L := fun ω => abelL g (A ω)
    let Z := fun ω => L ω / (∫ ω, L ω ∂μ)
    MemLp Z 2 μ ∧ (∫ ω, Z ω ∂μ) = 1 ∧
      (∫ ω, Z ω ^ 2 ∂μ) ≤ exp (1.6*g^2) / √(1-g^2) := by
  intro L Z
  have hmean : exp (-0.8 * g ^ 2) ≤ ∫ ω, L ω ∂μ := spherical_mean hn hnm hi hiso hsg hg hg'
  have hp := (exp_pos _).trans_le hmean
  have hint := Integrable.of_integral_ne_zero hp.ne'
  have hsecond : Integrable (fun ω => L ω ^ 2) μ ∧
      (∫ ω, L ω ^ 2 ∂μ) ≤ (1-g^2)^(-(1:ℝ)/2) := spherical_second hn hnm hi hsg hg hg'
  have hL := (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).mpr hsecond.1
  refine ⟨by simpa only [Z, div_eq_mul_inv] using hL.mul_const (∫ ω, L ω ∂μ)⁻¹, ?_, ?_⟩
  · unfold Z
    rw [integral_div, div_self hp.ne']
  · have hg₀ : 0 < 1 - g ^ 2 := sub_pos.mpr (pow_lt_one₀ hg.le hg' (by decide))
    unfold Z
    simp_rw [div_pow, integral_div]
    refine (div_le_div₀ (rpow_nonneg hg₀.le _) hsecond.2 (by positivity)
      (pow_le_pow_left₀ (exp_pos _).le hmean 2)).trans_eq ?_
    rw [neg_div, rpow_neg hg₀.le, ← sqrt_eq_rpow, sq (exp _), ← exp_add,
      show -0.8 * g ^ 2 + -0.8 * g ^ 2 = -(1.6 * g ^ 2) by ring, exp_neg]
    rw [div_inv_eq_mul, mul_comm, div_eq_mul_inv]

omit hn hnm hi hiso in
private lemma below_bound (hp : exp (-(s^2)/2) < μ.real (exceeds A s)) :
    NullMeasurableSet (below A s) μ ∧ μ.real (below A s) ≤ 1 - exp (-(s^2)/2) ∧
      (exceeds A s)ᶜ = below A s := by
  have he : (exceeds A s)ᶜ = below A s := by ext; simp [exceeds, below]
  have hm := nullMeasurable_exceeds (s := s) hsg
  rw [← he, probReal_compl_eq_one_sub₀ hm]
  exact ⟨hm.compl, sub_le_sub_left hp.le _, rfl⟩

/-- The loss bound in the short Abel range, using the determinant on the
strict complementary event. -/
theorem abel_loss (hs : 0 < s) (hp : exp (-(s^2)/2) < μ.real (exceeds A s))
    (hg : 0 < g) (hg' : g < 1) :
    let r := edgeRatio m n s
    let ρ := √((n:ℝ)/m)
    let x := (√m+√n+s)^2
    let q := 1 - exp (-(s^2)/2)
    let D := q - (1-r^2)^2
    let V := exp (1.6*g^2) / √(1-g^2) - 1
    let W := (abelF m n (abelBeta ρ (1/r)) x - abelF m n (abelBeta ρ g) x)/2
    let L := fun ω => abelL g (A ω)
    1 - D - √(D*V) - exp (0.8 + rate m n s - W) * q ^ (3/2 : ℝ) ≤
      (∫ ω in exceeds A s, L ω ∂μ) / (∫ ω, L ω ∂μ) := by
  intro r ρ x q D V W L
  let Z := fun ω => L ω / (∫ ω, L ω ∂μ)
  have hmean : exp (-0.8 * g ^ 2) ≤ ∫ ω, L ω ∂μ := spherical_mean hn hnm hi hiso hsg hg hg'
  have hmean₀ := (exp_pos _).trans_le hmean
  have hpoint (ω) (hω : ω ∈ below A s) :
      Z ω * √(detRatio A x ω) ≤ exp (0.8 + rate m n s - W) := by
    have hd := abel_det hn hnm (A ω) hs hω hg
    unfold Z
    rw [div_mul_eq_mul_div]
    refine (div_le_div₀ (exp_pos _).le hd (exp_pos _) hmean).trans ?_
    rw [← exp_sub, exp_le_exp]
    unfold W x r ρ
    linarith only [abel_rate_eq hn hnm hs, pow_le_one₀ hg.le hg'.le (n := 2)]
  obtain ⟨hS, hq, he⟩ := below_bound hsg hp
  obtain ⟨hZ, hz₁, hz₂⟩ := normalized_abel_moment hn hnm hi hiso hsg hg hg'
  have hl : (∫ ω in below A s, Z ω ∂μ) ≤ D + √(D*V) + exp (0.8 + rate m n s - W) * q ^ (3/2 : ℝ) :=
    loss_integral hS (detRatio_memLp hsg x) hZ
      (fun ω => div_nonneg (abelL_nonneg (A ω) hg) hmean₀.le) (exp_pos _).le hpoint
      (sq_nonneg _) hq (stopped_determinant hn hnm hi hiso hsg hs.le)
      (determinant_second hn hnm hi hiso hsg hs) (variance_bound hZ hz₁ hz₂)
  have hall := integral_add_compl₀ (nullMeasurable_exceeds (s := s) hsg)
    (hZ.integrable (by norm_num))
  rw [he, hz₁] at hall
  rw [← integral_div]
  change _ ≤ ∫ ω in exceeds A s, Z ω ∂μ
  change (∫ ω in exceeds A s, Z ω ∂μ) + (∫ ω in below A s, Z ω ∂μ) = 1 at hall
  linarith only [hall, hl]

/-- The longer Abel interval needs only the uncentred second moment. -/
theorem abel_loss_long (hs : 0 < s) (hp : exp (-(s^2)/2) < μ.real (exceeds A s))
    (hg : 0 < g) (hgr : g ≤ edgeRatio m n s) :
    let r := edgeRatio m n s
    let q := 1 - exp (-(s^2)/2)
    let L := fun ω => abelL g (A ω)
    1 - √(q * exp (1.6*r^2) / √(1-r^2)) ≤
      (∫ ω in exceeds A s, L ω ∂μ) / (∫ ω, L ω ∂μ) := by
  intro r q L
  let Z := fun ω => L ω / (∫ ω, L ω ∂μ)
  have hr : r < 1 := (edgeRatio_spec hn hnm hs).2.1
  have hr₀ := hg.trans_le hgr
  have hp' : 0 < 1-r^2 := sub_pos.mpr (pow_lt_one₀ hr₀.le hr (by decide))
  obtain ⟨_, hq, he⟩ := below_bound hsg hp
  have hq₀ : 0 ≤ q := measureReal_nonneg.trans hq
  obtain ⟨hZ, hz₁, hz₂⟩ := normalized_abel_moment hn hnm hi hiso hsg hg (hgr.trans_lt hr)
  have hl : (∫ ω in below A s, Z ω ∂μ) ≤ √(q * exp (1.6*r^2) / √(1-r^2)) := by
    have hcs := SingularValueBounds.integral_mul_sq_le (memLp_const (1 : ℝ))
      (hZ.restrict (below A s))
    simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] at hcs
    apply Real.le_sqrt_of_sq_le
    refine (hcs.trans (mul_le_mul hq
      ((setIntegral_le_integral hZ.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans hz₂)
      (integral_nonneg fun _ => sq_nonneg _) hq₀)).trans ?_
    rw [← mul_div_assoc]
    change g ≤ r at hgr
    gcongr
  have hall := integral_add_compl₀ (nullMeasurable_exceeds (s := s) hsg)
    (hZ.integrable (by norm_num))
  rw [he, hz₁] at hall
  rw [← integral_div]
  change _ ≤ ∫ ω in exceeds A s, Z ω ∂μ
  change (∫ ω in exceeds A s, Z ω ∂μ) + (∫ ω in below A s, Z ω ∂μ) = 1 at hall
  linarith only [hall, hl]

end AbelLoss

section AbelCriterion

open MeasureTheory ProbabilityTheory NLAlib Real Set
open scoped Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s g η L : ℝ}

lemma abelL_mean_pos (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ) (hg : 0 < g) :
    Integrable (fun ω => abelL g (A ω)) μ ∧ 0 < ∫ ω, abelL g (A ω) ∂μ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm := hn.trans hnm
  let b := abelBeta √((n:ℝ)/m) g
  have hb : 0 < b ∧ b < 1 := beta_pos_lt (by positivity) hg
  have h := integral_spherical_le hi hsg (directionLaw_unit (n := n)) hb.1.le hb.2
  refine ⟨h.1.const_mul _, ?_⟩
  change 0 < ∫ ω, (1-b)^((m:ℝ)/2) * spherical (directionLaw n) b (A ω) ∂μ
  rw [integral_const_mul]
  refine mul_pos (rpow_pos_of_pos (sub_pos.mpr hb.2) _) ?_
  have hlow (B : Matrix (Fin m) (Fin n) ℝ) : 1 ≤ spherical (directionLaw n) b B := by
    have hβ := hb.1
    have hmeas : Measurable (sphericalWeight b B) := by
      unfold sphericalWeight
      simp only [EuclideanSpace.norm_toLp_sq_eq_sum_sq, Matrix.mulVec, dotProduct]
      fun_prop
    have hI : Integrable (sphericalWeight b B) (directionLaw n) := by
      refine (integrable_const (exp (b * specNorm B ^ 2/2))).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [directionLaw_unit (n := n)] with v hv
      unfold sphericalWeight
      rw [Real.norm_of_nonneg (exp_pos _).le]
      have hv' := norm_toLp_mulVec_le B v.ofLp
      rw [WithLp.toLp_ofLp, hv, mul_one] at hv'
      gcongr
    have hh := integral_mono (integrable_const (1:ℝ)) hI
      (fun v => Real.one_le_exp_iff.mpr (show 0 ≤ b * ‖WithLp.toLp 2 (B *ᵥ v.ofLp)‖^2/2 by positivity))
    rw [integral_const, probReal_univ, one_smul] at hh
    exact hh
  have hh := integral_mono (integrable_const (1:ℝ)) h.1 (fun ω => hlow (A ω))
  rw [integral_const, probReal_univ, one_smul] at hh
  exact one_pos.trans_le hh

set_option maxHeartbeats 800000 in
/-- Average the pathwise estimate over the violation event. The resulting
function p bounds the fraction of the normalised mean carried by the event. -/
theorem abel_criterion (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hs : 0 < s) (hr : 0.61 < edgeRatio m n s) (hη : 1/2 ≤ η) (hL : L ≤ 2) :
    let r := edgeRatio m n s
    let x := (√m + √n + s)^2
    let w := abelW m n r x
    ∃ p : ℝ → ℝ, IntegrableOn (fun u => abelDensity η u * (exp (w u) * p u)) (Ioo η L) ∧
      (∫ u in Ioo η L, abelDensity η u * (exp (w u) * p u)) ≤ 1 ∧
      ∀ u ∈ Ioo η L, (∫ ω in exceeds A s, abelL (r^u) (A ω) ∂μ) /
        (∫ ω, abelL (r^u) (A ω) ∂μ) ≤ p u := by
  intro r x w
  let U := Ioo η L
  let E := exceeds A s
  let M := fun ω => abelL (1/r) (A ω)
  let Z := ∫ ω, M ω ∂μ
  let f := fun ω (u : ℝ) => abelIntegrand r x η u (A ω)
  have hr₀ : 0 < r := by unfold r; linarith
  have hr' : r < 1 := (edgeRatio_spec hn hnm hs).2.1
  have he : NullMeasurableSet E μ := nullMeasurable_exceeds hsg
  have hA : AEMeasurable A μ := aemeasurable_pi_lambda _ fun i => (hsg i).aemeasurable
  have hm : Integrable M μ ∧ 0 < Z := abelL_mean_pos hn hnm hi hsg (by positivity)
  have hbound : ∀ᵐ ω ∂μ.restrict E, IntegrableOn (f ω) U volume ∧
      (∫ u in U, f ω u) ≤ M ω := by
    filter_upwards [ae_restrict_mem₀ he] with ω hω
    exact abel_order hn hnm (A ω) hr hr' (pow_le_pow_left₀ (by positivity) hω 2) hη hL
  have hf : AEStronglyMeasurable (Function.uncurry f) ((μ.restrict E).prod (volume.restrict U)) :=
    ((abelIntegrand_measurable m n r x η).comp_aemeasurable
      (measurable_snd.aemeasurable.prodMk hA.restrict.comp_fst)).aestronglyMeasurable
  have hi' : Integrable (Function.uncurry f) ((μ.restrict E).prod (volume.restrict U)) := by
    refine (integrable_prod_iff hf).mpr ⟨hbound.mono fun _ h => h.1, ?_⟩
    refine hm.1.integrableOn.mono' hf.norm.integral_prod_right' ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq ?_) hω.2
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.norm_of_nonneg (abelIntegrand_nonneg _ hr₀ hη hu.1)
  let p := fun u => abelCorrection r u * (∫ ω in E, abelL (r^u) (A ω) ∂μ) / Z
  have pid (u : ℝ) : abelDensity η u * (exp (w u) * p u) =
      (∫ ω in E, f ω u ∂μ) / Z := by
    unfold p w f abelIntegrand
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  refine ⟨p, ?_, ?_, ?_⟩
  · simp_rw [pid]
    exact hi'.integral_prod_right.div_const Z
  · simp_rw [pid]
    rw [integral_div, div_le_one hm.2]
    rw [← integral_integral_swap hi']
    exact (integral_mono_ae hi'.integral_prod_left hm.1.integrableOn (hbound.mono fun _ h => h.2)).trans
      (setIntegral_le_integral hm.1 (ae_of_all _ fun _ => abelL_nonneg _ (by positivity)))
  · intro u hu
    have hg : 0 < r^u := by positivity
    have hg' : r^u < 1 := rpow_lt_one hr₀.le hr' (lt_trans (by linarith) hu.1)
    have hmean := (abelL_mean_pos hn hnm hi hsg hg).2
    have hc : Z ≤ abelCorrection r u * ∫ ω, abelL (r^u) (A ω) ∂μ :=
      spherical_ratio hn hnm hi hiso hsg hg hg' hr₀ hr'
    unfold p
    rw [div_le_div_iff₀ hmean hm.2]
    have hn' : 0 ≤ ∫ ω in E, abelL (r^u) (A ω) ∂μ := integral_nonneg (fun _ => abelL_nonneg _ hg)
    exact (mul_le_mul_of_nonneg_left hc hn').trans_eq (by unfold E; ring)

end AbelCriterion

end SubGaussian.UpperTails
