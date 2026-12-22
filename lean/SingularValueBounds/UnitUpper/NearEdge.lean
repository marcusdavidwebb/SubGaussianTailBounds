import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import SingularValueBounds.UnitUpper.Abel
import SingularValueBounds.UnitUpper.Laguerre
import SingularValueBounds.UnitUpper.Normalisation
import SingularValueBounds.UnitUpper.Projection
import SingularValueBounds.UnitUpper.Stopping
import SingularValueBounds.UnitUpper.Volumes

/-! # The remaining scales and the exact reduction at the edge -/

namespace SubGaussian.UpperTails

section NearRatio

open Real

variable {m n j : ℕ} {x h X : ℝ}

private lemma shift_cost (hn : 1 ≤ n) (hnm : n ≤ m) (hj : j ≤ n)
    (hh : h^3 = ((√m + √n)/(√m * √n))^2) :
    let p := √m * √n
    let a := √(m-j:ℕ) * √(n-j:ℕ)
    p * j * h^3 ≤ 2 * (p-a) + 2 * j := by
  intro p a
  have hm := hn.trans hnm
  have hp : 0 < p := by unfold p; positivity
  have ham : 2*p*a ≤ (n:ℝ) * (m-j:ℕ) + (m:ℝ) * (n-j:ℕ) := by
    have hs := sq_nonneg (√n * √(m-j:ℕ) - √m * √(n-j:ℕ))
    rw [sub_sq, mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg n),
      sq_sqrt (Nat.cast_nonneg _), sq_sqrt (Nat.cast_nonneg m),
      sq_sqrt (Nat.cast_nonneg _)] at hs
    unfold p a
    linarith only [hs]
  rw [Nat.cast_sub hj, Nat.cast_sub (hj.trans hnm)] at ham
  have hp₂ : p^2 = (m:ℝ) * n := by
    unfold p
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt (Nat.cast_nonneg _)]
  have he : p^2 * h^3 = m + n + 2*p := by
    rw [hh, div_pow]
    change p^2 * ((√m + √n)^2 / p^2) = _
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hp.ne'), add_sq, sq_sqrt (Nat.cast_nonneg _),
      sq_sqrt (Nat.cast_nonneg _)]
    unfold p
    ring
  apply le_of_mul_le_mul_left _ hp
  linarith only [ham, hp₂, congrArg (fun z : ℝ => z * j) he]

/-- The deficit dⱼ of the ratio at the reduced dimensions. -/
private noncomputable def deficit (m n : ℕ) (x : ℝ) (j : ℕ) :=
  1 - sharpRatio (m-j) (n-j) x

private lemma deficit_step (hn : 1 ≤ n) (hnm : n ≤ m) (hj : j < n)
    (hh : 0 < h) (hh₃ : h^3 = ((√m + √n)/(√m * √n))^2) (hX : 0 ≤ X)
    (hx : x = (√m + √n)^2 + √m * √n * h^2 * X) :
    let d := deficit m n x
    0 ≤ d j ∧ d j ≤ d (j+1) ∧
      (1 - d j) * (1 + d (j+1) + h^2 * (X + j*h)) ≤ 1 := by
  intro d
  let p := √m * √n
  let a := √(m-j:ℕ) * √(n-j:ℕ)
  let b := √(m-(j+1):ℕ) * √(n-(j+1):ℕ)
  let R := sharpRatio (m-j) (n-j) x
  let S := sharpRatio (m-(j+1)) (n-(j+1)) x
  have hjm := hj.trans_le hnm
  have ha : 0 < a := by
    have h₁ := Nat.sub_pos_of_lt hjm
    have h₂ := Nat.sub_pos_of_lt hj
    unfold a
    positivity
  have hba : b ≤ a := by unfold a b; gcongr <;> omega
  have hap : a ≤ p := by unfold a p; gcongr <;> omega
  have hx₀ : (√m + √n)^2 ≤ x := by rw [hx]; exact le_add_of_nonneg_right (by positivity)
  have hxj (k : ℕ) : (√(m-k:ℕ) + √(n-k:ℕ))^2 ≤ x :=
    le_trans (by gcongr <;> exact Nat.sub_le _ _) hx₀
  have hR := sharpRatio_bounds (Nat.sub_le_sub_right hnm j) (hxj j)
  have hS := sharpRatio_bounds (Nat.sub_le_sub_right hnm (j+1)) (hxj (j+1))
  have hsr : S ≤ R := by
    have hr := sharpRatio_mono (Nat.sub_le_sub_right hnm j) (show 1 ≤ n-j by omega) (hxj j)
    rw [Nat.sub_sub, Nat.sub_sub] at hr
    exact hr
  have hrec : R * (x - ((m:ℝ) + n - 2*j - 1) - b*S) = a := by
    have hmj : m-(j+1)+1 = m-j := by omega
    have hnj : n-(j+1)+1 = n-j := by omega
    have hr := sharpRatio_recurrence (Nat.sub_le_sub_right hnm (j+1))
      (x := x) (by rw [hmj, hnj]; exact hxj j)
    have he : ((m-(j+1):ℕ):ℝ) + (n-(j+1):ℕ) + 1 = (m:ℝ) + n - 2*j - 1 := by
      rw [Nat.cast_sub (show j+1 ≤ m by omega), Nat.cast_sub (show j+1 ≤ n by omega)]
      push_cast
      ring
    rw [hmj, hnj, he] at hr
    exact hr
  have hden : a * (1 + (1-S) + h^2 * (X + j*h)) ≤ x - ((m:ℝ) + n - 2*j - 1) - b*S := by
    have h₁ := shift_cost hn hnm hj.le hh₃
    have h₂ := mul_le_mul_of_nonneg_right hba (show 0 ≤ S from hS.1)
    have h₃ := mul_le_mul_of_nonneg_right hap
      (show 0 ≤ h^2 * (X + j*h) by positivity)
    have he : x = m + n + 2*p + p*h^2*X := by
      unfold p
      rw [hx, add_sq, sq_sqrt (Nat.cast_nonneg _), sq_sqrt (Nat.cast_nonneg _)]
      ring
    change p * j * h^3 ≤ 2 * (p-a) + 2 * j at h₁
    linarith only [h₁, h₂, h₃, he]
  refine ⟨sub_nonneg.mpr hR.2, sub_le_sub le_rfl hsr, ?_⟩
  change (1 - (1-R)) * (1 + (1-S) + h^2 * (X + j*h)) ≤ 1
  rw [sub_sub_cancel]
  apply le_of_mul_le_mul_left _ ha
  rw [mul_one, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hden hR.1).trans_eq hrec

/- Scale the affine barrier by t in [0,1] when X ≥ t X₀. This permits
the same backward induction for the whole interval of displacements. -/
private lemma barrier_scale {H t y X₀ v l : ℝ}
    (hh : 0 < h) (hH : h ≤ H) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hX₀ : 0 ≤ X₀) (hX : t*X₀ ≤ X) (hy : 0 ≤ y) (hl : 0 ≤ l)
    (hv : 0 ≤ v) (hcap : H*v ≤ 1) (hb : v^2 ≤ (1-H*v) * (X₀+y+l)) :
    (h*t*v)^2 ≤ (1-h*t*v)*h^2*(X+y+t*l) := by
  have hhv : h*t*v ≤ H*v :=
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hh.le ht').trans hH) hv
  calc
    _ = h^2 * t * t * v^2 := by ring
    _ ≤ h^2 * t * 1 * ((1-H*v)*(X₀+y+l)) :=
      mul_le_mul (by gcongr) hb (sq_nonneg _) (by positivity)
    _ = (1-H*v)*h^2 * (t*X₀ + t*y + t*l) := by ring
    _ ≤ _ := mul_le_mul (by gcongr)
      (by linarith only [hX, mul_le_of_le_one_left hy ht']) (by positivity)
      (mul_nonneg (sub_nonneg.mpr (hhv.trans hcap)) (sq_nonneg _))

private lemma backward_barrier {H t X₀ c l Y : ℝ} {d : ℕ → ℝ}
    (hh : 0 < h) (hH : h ≤ H) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hX₀ : 0 ≤ X₀) (hX : t*X₀ ≤ X) (hc : 0 ≤ c) (hl : 0 ≤ l) (hY : 0 ≤ Y)
    (hcap : ∀ y, 0 ≤ y → y ≤ Y+H → H*(c+l*y) ≤ 1)
    (hstart : ∀ y, Y ≤ y → y ≤ Y+H → (c+l*y)^2 ≤ (1-H*(c+l*y))*(X₀+y))
    (hnext : ∀ y, 0 ≤ y → y ≤ Y → (c+l*y)^2 ≤ (1-H*(c+l*y))*(X₀+y+l))
    (hend : d n = 1)
    (hstep : ∀ j < n, 0 ≤ d j ∧ d j ≤ d (j+1) ∧
      (1 - d j) * (1 + d (j+1) + h^2 * (X + j*h)) ≤ 1) :
    h*t*c ≤ d 0 := by
  suffices ∀ j ≤ n, j*h ≤ Y+H → h*t*(c+l*(j*h)) ≤ d j by
    simpa using this 0 (Nat.zero_le _) (by simp; linarith)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro hy
    rw [hend]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hh.le ht').trans hH) (by positivity)).trans
      (hcap _ (by positivity) hy)
  | of_succ j hj ih =>
    intro hy'
    let y := (j:ℝ)*h
    let v := c+l*y
    let p := h*t*v
    have hy : 0 ≤ y := by unfold y; positivity
    have hv : 0 ≤ v := by unfold v; positivity
    have hcap' := hcap y hy hy'
    have hp : p ≤ 1 := (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hh.le ht').trans hH) hv).trans hcap'
    obtain ⟨hd, hmono, hrec⟩ := hstep j hj
    change (1 - d j) * (1 + d (j+1) + h^2 * (X + y)) ≤ 1 at hrec
    change p ≤ d j
    by_contra! hlt
    have h₀ := sub_nonneg.mpr (hlt.le.trans hp)
    have hX' := (mul_nonneg ht hX₀).trans hX
    rcases le_total Y y with hyy | hyy
    · have hbar := barrier_scale hh hH ht ht' hX₀ hX hy le_rfl hv hcap'
        (show v^2 ≤ (1-H*v)*(X₀+y+0) by rw [add_zero]; exact hstart y hyy hy')
      change p^2 ≤ (1-p)*h^2*(X+y+t*0) at hbar
      linarith only [hbar, hrec, mul_le_mul_of_nonneg_left hmono h₀,
        pow_lt_pow_left₀ hlt hd (by decide : (2:ℕ) ≠ 0),
        mul_le_mul_of_nonneg_right hlt.le (show 0 ≤ h^2*(X+y) by positivity)]
    · have hbar := barrier_scale hh hH ht ht' hX₀ hX hy hl hv hcap' (hnext y hy hyy)
      change p^2 ≤ (1-p)*h^2*(X+y+t*l) at hbar
      have hsucc : p + h^2*t*l ≤ d (j+1) := by
        push_cast at ih
        refine le_trans ?_ (ih (by unfold y at hyy; linarith only [hyy,hH]))
        unfold p v y
        exact le_of_eq (by ring)
      have hg : 0 < 1 + p + h^2*(X+y+t*l) := by unfold p; positivity
      linarith only [hbar, hrec, mul_le_mul_of_nonneg_left hsucc h₀,
        mul_lt_mul_of_pos_right hlt hg]

/-- The two explicit affine barriers. Scaling the first
by X/1.59 gives the required bound without varying the matrix dimensions
or invoking convexity of a tridiagonal resolvent. -/
theorem near_ratio (hn : 1 ≤ n) (hnm : n ≤ m)
    (hh : 0 < h) (hH : h ≤ 0.06) (hh₃ : h^3 = ((√m + √n)/(√m * √n))^2)
    (hX : 0 ≤ X) (hX' : X ≤ 1.59)
    (hx : x = (√m + √n)^2 + √m * √n * h^2 * X)
    (hbound : (1 - sharpRatio m n x ^ 2)^2 < h * X^2 / 8) :
    h < 0.05 ∧ 0.60*h ≤ 1 - sharpRatio m n x := by
  let d := deficit m n x
  let t := X/1.59
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by norm_num)).mpr hX'
  have htX : t*1.59 = X := by unfold t; ring
  have hend : d n = 1 := by simp [d, deficit, sharpRatio]
  have hstep := fun j hj => deficit_step hn hnm (j := j) hj hh hh₃ hX hx
  have hfirst : h*t*1.30 ≤ d 0 := by
    refine backward_barrier (X₀ := 1.59) (Y := 1.6) (l := 0.245) hh hH ht ht'
      (by norm_num) htX.le (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ hend hstep
    · intro y _ hy; linarith
    · intro y hy hy'
      linarith only [hy, hy', mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')]
    · intro y hy hy'
      linarith only [hy, hy', mul_nonneg hy (sub_nonneg.mpr hy')]
  have hsmall : h < 0.05 := by
    by_contra! hlow
    have hcoef : 1.59^2 ≤ 8*h*1.30^2*(2-1.30*h)^2 := by
      linarith only [hlow, mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hH),
        pow_nonneg hh.le 3]
    have hR := (sharpRatio_bounds hnm
      (x := x) (by rw [hx]; exact le_add_of_nonneg_right (by positivity))).1
    simp only [d, deficit, Nat.sub_zero] at hfirst
    have hgap : h*t*1.30*(2-1.30*h) ≤ 1 - sharpRatio m n x ^ 2 := by
      have hr : sharpRatio m n x ≤ 1 - h*t*1.30 := by linarith only [hfirst]
      linarith only [pow_le_pow_left₀ hR hr 2, mul_nonneg (mul_nonneg (sq_nonneg h) ht)
        (sub_nonneg.mpr ht')]
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) hgap 2
    rw [← htX] at hbound
    linarith only [hsq, hbound, mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ h*t^2 by positivity)]
  have hsecond : h*1*0.60 ≤ d 0 := by
    refine backward_barrier (X₀ := 0) (Y := 1.2) (l := 0.38) hh hsmall.le zero_le_one le_rfl
      le_rfl (by simpa using hX) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ hend hstep
    · intro y _ hy; linarith
    · intro y hy hy'
      linarith only [hy, hy', mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')]
    · intro y hy hy'
      linarith only [hy, hy', mul_nonneg hy (sub_nonneg.mpr hy')]
  exact ⟨hsmall, by simpa [d, deficit, mul_comm] using hsecond⟩

open MeasureTheory ProbabilityTheory

/-- A putative counterexample in the small displacement regime would have
to satisfy the two small-scale estimates and both dimension cutoffs. -/
theorem sharp_near_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → Matrix (Fin m) (Fin n) ℝ} {s : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hs : 0 < s) (hs' : s < 1) (hj : displacement s (edgeRatio m n s) < 4/3)
    (hbad : μ.real (below A s) < 1 - exp (-(s^2)/2)) :
    let h := ((√m + √n) / (√m * √n)) ^ (2/3 : ℝ)
    let r := edgeRatio m n s
    let z := (1-r)/(h*√r)
    h < 0.05 ∧ 0.60*h ≤ 1 - sharpRatio m n ((√m + √n + s)^2) ∧
      z^2 ≤ 1.59 ∧ s < 0.178 ∧ 8000 ≤ n ∧ 32000 ≤ m := by
  intro h
  have hm := hn.trans hnm
  let a := √m + √n
  let p := √m * √n
  let r := edgeRatio m n s
  let z := (1-r)/(h*√r)
  have ha : 0 < a := by unfold a; positivity
  have hp : 0 < p := by unfold p; positivity
  have hap : 4*p ≤ a^2 := by unfold a p; linarith only [sq_nonneg (√m - √n)]
  have hh : 0 < h := by unfold h; positivity
  have he : h^3 = (a/p)^2 := by
    change ((a/p)^(2/3 : ℝ))^3 = _
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  obtain ⟨hr, hr', hscale⟩ := edgeRatio_spec hn hnm hs
  have hr₀ : 0 < √r := sqrt_pos.mpr hr
  have hz : 0 < z := div_pos (sub_pos.mpr hr') (by positivity)
  have hzr : h*z*√r = 1-r := by unfold z; field_simp
  have hq : μ.real (below A s) < s^2/2 := by linarith only [hbad, add_one_le_exp (-(s^2)/2)]
  have hb : (1-r^2)^2 < s^2/2 := (determinant_survival hn hnm hi hiso hsg hs).trans_lt hq
  obtain ⟨hX, hd, hsX⟩ := near_scale ha hp hap hs hs' hr hr' hscale hh he hz hzr hb hj
  have hH : h ≤ 0.06 := by
    have h₁ := pow_le_pow_left₀ (by positivity) hd 2
    apply le_of_mul_le_mul_left _ (show 0 < h*z^2 by positivity)
    linarith only [h₁, hb, hsX, mul_le_mul_of_nonneg_left hX
      (show 0 ≤ h*z^2 by positivity), mul_pos hh (sq_pos_of_pos hz)]
  have hx : (a+s)^2 = a^2 + p*h^2*z^2 := by
    have hsq : p * (h*z)^2 = s * (2*a+s) := by
      apply mul_right_cancel₀ hr.ne'
      rw [mul_assoc p, ← sq_sqrt hr.le, ← mul_pow, hzr, sq_sqrt hr.le]
      exact hscale
    linarith only [hsq]
  have hb' := (sharp_survival hn hnm hi hiso hsg hs).trans_lt (hq.trans_le hsX)
  obtain ⟨hsmall, hgap⟩ := near_ratio hn hnm hh hH he (sq_nonneg z) hX hx
    (by rwa [← pow_mul])
  have hsBound : s < 0.178 := by
    have hu := mul_le_mul hsmall.le (pow_le_pow_left₀ (sq_nonneg _) hX 2)
      (sq_nonneg _) (by norm_num)
    nlinarith only [hu, hsX, hs]
  refine ⟨hsmall, hgap, hX, hsBound, ?_⟩
  have hfrac : h^3 * ((m:ℝ) * n) = a^2 := by
    have hp₂ : p^2 = (m:ℝ) * n := by
      unfold p
      rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt (Nat.cast_nonneg _)]
    rw [he, div_pow, ← hp₂, div_mul_cancel₀ _ (by positivity)]
  have hdims : a^2 ≤ 0.05^3 * ((m:ℝ) * n) :=
    hfrac.symm.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hsmall.le 3)
      (by positivity))
  have hmle : (m:ℝ) ≤ a^2 := by
    rw [← sq_sqrt (Nat.cast_nonneg m)]
    exact pow_le_pow_left₀ (sqrt_nonneg m) (le_add_of_nonneg_right (sqrt_nonneg n)) 2
  have hnle : 4*(n:ℝ) ≤ a^2 := by
    have hl : √n ≤ √m := sqrt_le_sqrt (by exact_mod_cast hnm)
    have h₂ := pow_le_pow_left₀ (show 0 ≤ 2 * √n by positivity)
      (show 2 * √n ≤ a by unfold a; linarith) 2
    rwa [mul_pow, sq_sqrt (Nat.cast_nonneg _), show (2:ℝ)^2 = 4 by norm_num] at h₂
  have hm₀ : 0 < (m:ℝ) := by positivity
  have hn₀ : 0 < (n:ℝ) := by positivity
  have hn' : 8000 ≤ (n:ℝ) := by
    apply le_of_mul_le_mul_left _ hm₀
    linarith only [hmle, hdims]
  have hm' : 32000 ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_left _ hn₀
    linarith only [hnle, hdims]
  exact_mod_cast And.intro hn' hm'

end NearRatio

section Regime

open MeasureTheory ProbabilityTheory

universe u

/-- Conditions that must hold simultaneously for the final near-edge argument. -/
structure NearRegime (m n : ℕ) (s : ℝ) : Prop where
  positive : 0 < s
  small : s < 0.178
  columns : 8000 ≤ n
  rows : 32000 ≤ m
  near : displacement s (edgeRatio m n s) < 4/3
  scale : ((√m + √n) / (√m * √n)) ^ (2/3 : ℝ) < 0.05
  gap : 0.60 * ((√m + √n) / (√m * √n)) ^ (2/3 : ℝ) ≤
    1 - sharpRatio m n ((√m + √n + s)^2)
  location :
    let h := ((√m + √n) / (√m * √n)) ^ (2/3 : ℝ)
    let r := edgeRatio m n s
    ((1-r)/(h*√r))^2 ≤ 1.59

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {A : Ω → Matrix (Fin m) (Fin n) ℝ}
  (hn : 1 ≤ n) (hnm : n ≤ m) (hi : iIndepFun (fun i ω => A ω i) μ)
  (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
  (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) 1 μ)

include hn hnm hi hiso hsg in
theorem upper_ge_one {s : ℝ} (hs : 1 ≤ s) :
    (μ {ω | NLAlib.singularValues (A ω) 0 ≥ √m + √n + s}).toReal ≤ Real.exp (-(s^2)/2) := by
  rcases le_total s (2 * √m) with h | h
  · exact upper_middle hn hnm hi hiso hsg hs h
  · have hmn : √n ≤ √m := Real.sqrt_le_sqrt (by exact_mod_cast hnm)
    have hm : √m ≤ s := by linarith [Real.sqrt_nonneg m]
    apply large hn hnm hi hsg (by linarith)
    rw [sq]
    exact mul_le_mul hm (hmn.trans hm) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hm)

include hn hnm hi hiso hsg in
/-- The net, spherical and determinant estimates restrict a putative
violation to the near-edge regime of Sections 5–7. -/
theorem violation_near {s : ℝ} (hs : 0 ≤ s)
    (hp : Real.exp (-(s^2)/2) < μ.real (exceeds A s)) : NearRegime m n s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero] at hp
    exact (hp.not_ge measureReal_le_one).elim
  have hs₁ : s < 1 := lt_of_not_ge fun h => hp.not_ge (upper_ge_one hn hnm hi hiso hsg h)
  have hj := lt_of_not_ge fun h => hp.not_ge (upper_abel hn hnm hi hiso hsg hs hs₁.le h)
  have hbad := lt_of_not_ge fun h => hp.not_ge ((upper_iff_below (s := s) hsg).mpr h)
  obtain ⟨hu, hgap, hz, hs', hn', hm'⟩ := sharp_near_scale hn hnm hi hiso hsg hs hs₁ hj hbad
  exact ⟨hs, hs', hn', hm', hj, hu, hgap, hz⟩

end Regime

section RadialDef

open Polynomial Real Set MeasureTheory

/-- The radial integrand, with w = y / ((1-y)k). -/
noncomputable def radialKernel (m n : ℕ) (x k y : ℝ) : ℝ :=
  (1 - y / ((1-y) * k) * sharpRatio m n x) * exp (-(abelF m n y x) / 2) / y

/-- Lower bound in (radial) after restricting the radius to the indicated interval. -/
noncomputable def radialLower (m n : ℕ) (s : ℝ) : ℝ :=
  let x := (√m + √n + s)^2
  let h := ((√m + √n) / (√m * √n)) ^ (2/3 : ℝ)
  let k := √((n:ℝ)/m)
  let β := k / (1+k)
  let Q := (evolve m (X^n)).eval x
  exp (-1) * √Q / ((2:ℝ)^((n:ℝ)/2) * Gamma ((n:ℝ)/2)) *
    ∫ y in Ioo (β * (1 - 12*h/(5*(1+k)))) β, radialKernel m n x k y

end RadialDef

section NearNormalisation

open Polynomial Real Set

variable {m n : ℕ} {s r h : ℝ}

private noncomputable def level (m n : ℕ) (r : ℝ) :=
  (√m + √n)^2 + √m * √n * (1-r)^2/r

private noncomputable def pointR (m n : ℕ) (r : ℝ) :=
  √n * r / (√m + √n * r)

private noncomputable def difference (m n : ℕ) (r : ℝ) :=
  abelF m n (pointR m n 1) (level m n r) - abelF m n (pointR m n r) (level m n r)

private lemma level_deriv (m n : ℕ) (hr : 0 < r) :
    HasDerivAt (level m n) (-(√m * √n) * (1-r^2)/r^2) r := by
  have ht := (((hasDerivAt_id' r).const_sub 1).pow 2).const_mul (√m * √n)
  convert! (ht.div (hasDerivAt_id' r) hr.ne').const_add ((√m + √n)^2) using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma pointR_stationary (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) :
    let β := pointR m n r
    0 < β ∧ β < 1 ∧ level m n r = n/β + m/(1-β) := by
  have hm := hn.trans hnm
  intro β
  have hu : 0 < √m := by positivity
  have hv : 0 < √n := by positivity
  unfold β pointR level
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith), ?_⟩
  rw [show 1 - √n*r/(√m + √n*r) = √m/(√m + √n*r) by field_simp; ring]
  have h : (√m + √n)^2 + √m * √n * (1-r)^2/r =
      (√m + √n*r)*(√m*r+√n)/r := by field_simp; ring
  rw [h]
  field_simp
  linarith only [congrArg (fun z => z * √n * r) (sq_sqrt (Nat.cast_nonneg m)),
    congrArg (fun z => √m * z) (sq_sqrt (Nat.cast_nonneg n))]

private lemma difference_deriv (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) :
    HasDerivAt (difference m n)
      ((-(√m * √n) * (1-r^2)/r^2) * (pointR m n 1 - pointR m n r)) r := by
  have hm := hn.trans hnm
  have hx := level_deriv m n hr
  obtain ⟨h₁, h₂, h₃⟩ := pointR_stationary hn hnm hr
  have hpd : DifferentiableAt ℝ (pointR m n) r := by unfold pointR; fun_prop (disch := positivity)
  have hd := hpd.hasDerivAt
  have hl := ((hx.const_mul (pointR m n 1)).sub_const
    (n * log (pointR m n 1))).add_const (m * log (1 - pointR m n 1))
  have hg := ((hd.mul hx).sub ((hd.log h₁.ne').const_mul (n : ℝ))).add
    (((hd.const_sub 1).log (sub_pos.mpr h₂).ne').const_mul (m : ℝ))
  convert! hl.sub hg using 1
  rw [h₃]
  ring

private noncomputable def cubic (h r : ℝ) := 2*((1-r)/(h*√r))^3 / 3

private lemma cubic_deriv (hh : 0 < h) (hr : 0 < r) :
    HasDerivAt (cubic h) (-((1-r)*(1-r^2))/(h^3*r^2*√r)) r := by
  have h₁ := ((hasDerivAt_id' r).const_sub 1).div
    ((hasDerivAt_sqrt hr.ne').const_mul h) (by positivity)
  convert! ((h₁.pow 3).const_mul 2).div_const 3 using 1
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  rw [sq_sqrt hr.le]
  ring_nf
  rw [show (√r)^4 = r^2 by rw [show (√r)^4 = ((√r)^2)^2 by ring, sq_sqrt hr.le]]
  ring

/-- Along the reciprocal-root parametrisation, the difference of stationary
exponents is at most two thirds of X^(3/2). -/
private lemma difference_le (hn : 1 ≤ n) (hnm : n ≤ m) (hr : 0 < r) (hr' : r < 1)
    (hp : 0 < h) (hh : h^3 = ((√m + √n)/(√m*√n))^2) :
    difference m n r ≤ cubic h r := by
  have hm := hn.trans hnm
  have hd (t : ℝ) (ht : t ∈ Icc r 1) :=
    (difference_deriv hn hnm (hr.trans_le ht.1)).sub (cubic_deriv hp (hr.trans_le ht.1))
  have hm' : MonotoneOn (difference m n - cubic h) (Icc r 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Icc]
    · exact fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht₀ := hr.trans ht.1
      have ht₁ := ht.2
      have hu : 0 < √m := by positivity
      have hv : 0 < √n := by positivity
      have h₀ : √n ≤ √m := sqrt_le_sqrt (by exact_mod_cast hnm)
      have h₁ : √t ≤ 1 := (sqrt_le_left zero_le_one).mpr (by linarith)
      have h₂ : (√m + √n)*√t ≤ √m + √n*t := by
        have hx := (mul_le_of_le_one_right hv.le h₁).trans h₀
        have hw := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hx)
        linarith only [hw, congrArg (fun z => √n*z) (sq_sqrt ht₀.le)]
      rw [(hd t (Ioo_subset_Icc_self ht)).deriv, hh]
      have hdiff : pointR m n 1 - pointR m n t =
          √m * √n * (1-t) / ((√m + √n)*(√m + √n*t)) := by
        unfold pointR
        field_simp
        ring
      rw [hdiff, sub_nonneg, neg_div, neg_mul, neg_div, neg_mul, neg_le_neg_iff]
      have := sub_pos.mpr ht₁
      have := sub_pos.mpr (pow_lt_one₀ ht₀.le ht₁ (by decide : 2 ≠ 0))
      field_simp
      exact h₂
  have hmono := hm' (left_mem_Icc.mpr hr'.le) (right_mem_Icc.mpr hr'.le) hr'.le
  have hv : difference m n 1 - cubic h 1 = 0 := by simp [difference, cubic]
  rw [Pi.sub_apply, Pi.sub_apply, hv] at hmono
  exact sub_nonpos.mp hmono

/-- Improved normalisation in the small-displacement region. -/
theorem near_normalisation_of_cube (hn : 1 ≤ n) (hnm : n ≤ m)
    (hs : 0 < s) (hp : 0 < h) (hu : h ≤ 0.05) (hh : h^3 = ((√m + √n)/(√m*√n))^2)
    (hz : ((1-edgeRatio m n s)/(h*√(edgeRatio m n s)))^2 ≤ 1.59) :
    let r := edgeRatio m n s
    let z := (1-r) / (h * √r)
    let x := (√m + √n + s)^2
    let k := √((n:ℝ)/m)
    let β := k/(1+k)
    0.59 / √h * ((n:ℝ)/exp 1)^n * exp (abelF m n β x - 2*z^3/3) ≤
      (evolve m (X^n)).eval x := by
  intro r z x k β
  have hm := hn.trans hnm
  obtain ⟨hr, hr', he⟩ := edgeRatio_spec hn hnm hs
  have hx : level m n r = x := by
    unfold level x
    change √m * √n * (1-r)^2 = s * (2 * (√m + √n) + s) * r at he
    rw [he, mul_div_cancel_right₀ _ hr.ne']
    ring
  have hβ : pointR m n 1 = β := by
    unfold pointR β k
    rw [sqrt_div (by positivity)]
    field_simp
  have h₁ := difference_le hn hnm hr hr' hp hh
  change difference m n r ≤ 2*z^3/3 at h₁
  unfold difference at h₁
  rw [hx, hβ] at h₁
  have h₂ := normalisation_prefactor hn hnm hs hp hu hh hz
  change n * log (n / exp 1) + log (0.59/√h) + (x * pointR m n r -
    n * log (pointR m n r) + m * log (1 - pointR m n r)) ≤
      log ((evolve m (X ^ n)).eval x) at h₂
  have hpos := evolve_X_pow_pos hn hnm le_rfl
    (show (√m + √n)^2 < x from pow_lt_pow_left₀ (lt_add_of_pos_right _ hs) (by positivity) (by decide))
  rw [← log_le_log_iff (by positivity) hpos, log_mul (by positivity) (by positivity),
    log_exp, log_mul (by positivity) (by positivity), log_pow]
  unfold abelF at h₁ ⊢
  linarith only [h₁, h₂]

theorem near_normalisation (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let r := edgeRatio m n s
    let h := ((√m + √n)/(√m*√n))^(2/3 : ℝ)
    let z := (1-r) / (h * √r)
    let x := (√m + √n + s)^2
    let k := √((n:ℝ)/m)
    let β := k/(1+k)
    h ≤ 0.05 → z^2 ≤ 1.59 →
    0.59 / √h * ((n:ℝ)/exp 1)^n * exp (abelF m n β x - 2*z^3/3) ≤
      (evolve m (X^n)).eval x := by
  have hm := hn.trans hnm
  intro r h z x k β hu hz
  apply near_normalisation_of_cube hn hnm hs (by unfold h; positivity) hu _ hz
  unfold h
  rw [← rpow_mul_natCast (by positivity)]
  norm_num

end NearNormalisation

section RadialExponent

open Real Set

variable {m n : ℕ} {s h k z x d l : ℝ}

private lemma neg_log_upper (hd : 0 ≤ d) (hd' : d < 1) :
    -log (1-d) ≤ d + d^2/2 + d^3 / (3*(1-d)) := by
  let f := fun t : ℝ => (t + t^2/2 + t^3/(3*(1-d))) + log (1-t)
  have hd₀ := sub_pos.mpr hd'
  have h (t : ℝ) (ht : t ∈ Icc 0 d) :
      HasDerivAt f ((1 + 2*t/2 + 3*t^2 / (3*(1-d))) + -1/(1-t)) t := by
    have := sub_pos.mpr (ht.2.trans_lt hd')
    simpa using! (((hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const (3*(1-d)))).add (((hasDerivAt_id' t).const_sub 1).log this.ne')
  have hm : MonotoneOn f (Icc 0 d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Icc]
    · exact fun _ ht => (h _ (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have := sub_pos.mpr (ht.2.trans hd')
    rw [(h t (Ioo_subset_Icc_self ht)).deriv]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht.2.le (sq_nonneg t)]
  have hh := hm (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd
  unfold f at hh
  norm_num at hh
  linarith

private lemma log_upper (hd : 0 ≤ d) :
    log (1+d) ≤ d - d^2/2 + d^3/3 := by
  let f := fun t : ℝ => (t - t^2/2 + t^3/3) - log (1+t)
  have h (t : ℝ) (ht : t ∈ Icc 0 d) :
      HasDerivAt f ((1 - 2*t/2 + 3*t^2/3) - 1/(1+t)) t := by
    have h₀ := ht.1
    simpa using! (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const 3)).sub (((hasDerivAt_id' t).const_add 1).log (by positivity))
  have hm : MonotoneOn f (Icc 0 d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Icc]
    · exact fun _ ht => (h _ (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht₀ := ht.1
    rw [(h t (Ioo_subset_Icc_self ht)).deriv]
    field_simp
    linarith only [pow_nonneg ht₀.le 3]
  have hh := hm (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd
  simpa [f, sub_nonneg] using hh

private lemma log_balance (m n : ℕ) (hk : 0 < k) (hd : 0 ≤ d) (hd' : d ≤ 0.12)
    (hnk : (m:ℝ) * k^2 = n) :
    -(n:ℝ) * log (1-d) + m * log (1+k*d) ≤
      (n + m*k)*d + 8*n*(1+k)*d^3/21 := by
  have h₁ : -log (1-d) ≤ d + d^2/2 + 8*d^3/21 := by
    refine (neg_log_upper hd (by linarith)).trans (add_le_add_right ?_ _)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hd' (pow_nonneg hd 3), pow_nonneg hd 3]
  have h₂ : log (1+k*d) ≤ k*d - (k*d)^2/2 + 8*(k*d)^3/21 := by
    linarith only [log_upper (mul_nonneg hk.le hd), pow_nonneg (mul_nonneg hk.le hd) 3]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m),
    congrArg (fun t : ℝ => t*d^2) hnk, congrArg (fun t : ℝ => t*k*d^3) hnk]

private lemma radial_F (m n : ℕ) (hk : 0 < k) (hd : 0 ≤ d) (hd' : d ≤ 0.12)
    (hnk : (m:ℝ) * k^2 = n)
    (hlin : k/(1+k)*x*d = (n + m*k)*d + z^2*l)
    (hcub : (n:ℝ)*(1+k)*d^3 = l^3) :
    let β := k/(1+k)
    abelF m n (β*(1-d)) x - abelF m n β x ≤ 8*l^3/21 - z^2*l := by
  intro β
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : 0 < 1 - β := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have h₀ : 0 < 1-d := by linarith
  have hq : 1 - β*(1-d) = (1-β)*(1+k*d) := by
    unfold β; field_simp; ring
  unfold abelF
  rw [hq, log_mul hβ.ne' h₀.ne', log_mul hβ'.ne' (by positivity)]
  change β*x*d = _ at hlin
  linarith only [hlin, hcub, log_balance m n hk hd hd' hnk]

lemma radial_parameters (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s)
    (hh : h^3 = ((√m + √n)/(√m*√n))^2) :
    let k := √((n:ℝ)/m)
    let r := edgeRatio m n s
    let z := (1-r)/(h*√r)
    let x := (√m + √n + s)^2
    0 < k ∧ k ≤ 1 ∧ (m:ℝ)*k^2 = n ∧ (n:ℝ)*h^3 = (1+k)^2 ∧
      k/(1+k)*x*h = (n + m*k)*h + z^2*(1+k) := by
  intro k r z x
  have hm := hn.trans hnm
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1 := (sqrt_le_left zero_le_one).mpr (by
    rw [one_pow, div_le_one (by positivity)]; exact_mod_cast hnm)
  have hk₀ : k = √n / √m := sqrt_div (by positivity) _
  have hnk : (m:ℝ)*k^2 = n := by
    unfold k; rw [sq_sqrt (by positivity)]; field_simp
  have hpk : (m : ℝ) * k = √m * √n := by
    rw [hk₀]
    field_simp; rw [sq_sqrt (by positivity)]
  have hn₀ : (n:ℝ)*h^3 = (1+k)^2 := by
    rw [hh, hk₀]
    field_simp; rw [sq_sqrt (Nat.cast_nonneg n)]
  refine ⟨hk, hk', hnk, hn₀, ?_⟩
  obtain ⟨hr, _, hscale⟩ := edgeRatio_spec hn hnm hs
  have hh₀ : 0 < h := by
    have hq : 0 < h^3 := hh.symm ▸ (by positivity : 0 < ((√m + √n)/(√m*√n))^2)
    by_contra! hle
    linarith only [hq, mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg h)]
  have hx : x = (m:ℝ)*(1+k)^2 + m*k*h^2*z^2 := by
    have he : (m:ℝ)*k*h^2*z^2 = s*(2*(√m+√n)+s) := by
      rw [hpk]
      unfold z
      rw [div_pow, mul_pow, sq_sqrt hr.le]
      field_simp
      unfold r
      linarith only [hscale]
    rw [he, hk₀]
    unfold x
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg m)]
    ring
  rw [hx]
  field_simp
  linarith only [congrArg (fun t : ℝ => t*h*(1+k)) hnk,
    congrArg (fun t : ℝ => t*h^3*z^2) hnk, congrArg (fun t : ℝ => t*z^2) hn₀]

private lemma radial_width (hk : 0 < k) (hk' : k ≤ 1)
    (hh : 0 < h) (hh' : h ≤ 0.05) (hl : 0 ≤ l) (hl' : l ≤ 12/5) :
    let d := h*l/(1+k)
    0 ≤ d ∧ d ≤ 0.12 ∧ k*d ≤ 0.06 := by
  intro d
  have hm := mul_le_mul hh' hl' hl (by norm_num)
  refine ⟨by unfold d; positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  unfold d
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm hk.le, hk']

private lemma radial_amplitude {r R : ℝ} (hk : 0 < k) (hh : 0 < h) (hh' : h ≤ 0.05)
    (hl : 0 ≤ l) (hr : 0 < r) (hr' : r < 1) (hR : R ≤ r) (hz : 0 ≤ z) (hz' : z^2 ≤ 1.59)
    (hscale : h*z*√r = 1-r) (hd : d = h*l/(1+k)) (hd' : d ≤ 0.12) (hkd : k*d ≤ 0.06) :
    let y := k/(1+k)*(1-d)
    h*(0.96*z + 0.85*l) ≤ 1 - y/((1-y)*k)*R := by
  intro y
  have hd₀ : 0 ≤ d := hd.symm ▸ (by positivity : 0 ≤ h*l/(1+k))
  have hw : y/((1-y)*k) = (1-d)/(1+k*d) := by
    have he : 1-y = (1+k*d)/(1+k) := by unfold y; field_simp; ring
    rw [he]; unfold y; field_simp
  have hz₀ : z ≤ 1.27 := by nlinarith
  have hu := (sqrt_le_left zero_le_one).mpr (show r ≤ 1^2 by linarith)
  have hr₀ : 0.936 ≤ r := by
    linarith only [hscale, mul_le_mul (mul_le_mul hh' hz₀ hz (by norm_num)) hu
      (sqrt_nonneg _) (by norm_num)]
  have ht : 0.96 ≤ √r := (le_sqrt (by norm_num) hr.le).mpr (by linarith)
  have h₁ : 0.85*h*l ≤ r * (1-(1-d)/(1+k*d)) := by
    have hd₁ : 1 - (1-d)/(1+k*d) = h*l/(1+k*d) := by
      field_simp
      linarith only [(eq_div_iff (show 0 < 1+k by positivity).ne').mp hd]
    rw [hd₁, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hkd (mul_nonneg hh.le hl),
      mul_le_mul_of_nonneg_right hr₀ (mul_nonneg hh.le hl), mul_nonneg hh.le hl]
  rw [hw]
  have hw₀ : 0 ≤ (1-d)/(1+k*d) := div_nonneg (by linarith) (by positivity)
  linarith only [hscale, mul_le_mul_of_nonneg_left ht (mul_nonneg hh.le hz), h₁,
    mul_le_mul_of_nonneg_left hR hw₀]

/-- Pointwise lower bound after the affine change of variable from the
radius y to the integration variable l. The factor on the left is |dy/dl|. -/
theorem radial_pointwise (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s)
    (hh : 0 < h) (hh' : h ≤ 0.05) (hc : h^3 = ((√m + √n)/(√m*√n))^2)
    (hz' : ((1-edgeRatio m n s)/(h*√(edgeRatio m n s)))^2 ≤ 1.59)
    (hl : 0 ≤ l) (hl' : l ≤ 12/5) :
    let x := (√m + √n + s)^2
    let k := √((n:ℝ)/m)
    let β := k/(1+k)
    let r := edgeRatio m n s
    let z := (1-r)/(h*√r)
    let y := β * (1-h*l/(1+k))
    h^2/(1+k) * exp (-(abelF m n β x)/2) *
      ((0.96*z + 0.85*l) * exp (z^2*l/2 - l^3/5.25)) ≤
      β*h/(1+k) * radialKernel m n x k y := by
  intro x k β r z y
  obtain ⟨hk, hk', hnk, hnh, hx⟩ := radial_parameters hn hnm hs hc
  change 0 < k at hk
  change (n:ℝ)*h^3 = (1+k)^2 at hnh
  change k/(1+k)*x*h = (n + m*k)*h + z^2*(1+k) at hx
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hz : 0 < z := div_pos (sub_pos.mpr hr') (by positivity)
  have hβ : 0 < β := by unfold β k; positivity
  let d := h*l/(1+k)
  obtain ⟨hd, hd', hkd⟩ := radial_width hk hk' hh hh' hl hl'
  have hy₀ : 0 < y := mul_pos hβ (by linarith : 0 < 1-d)
  have hy : y ≤ β := mul_le_of_le_one_right hβ.le (sub_le_self _ hd)
  have hR := (sharp_ratio hn hnm hs).2.1
  have h₁ : h*(0.96*z + 0.85*l) ≤ 1 - y/((1-y)*k)*sharpRatio m n x :=
    radial_amplitude hk hh hh' hl hr hr' hR hz.le hz' (by unfold z r; field_simp) rfl hd' hkd
  have hlin : k/(1+k)*x*d = (n + m*k)*d + z^2*l := by
    unfold d
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, hx]
    field_simp
  have hcub : (n:ℝ)*(1+k)*d^3 = l^3 := by
    unfold d
    rw [div_pow, mul_pow]
    field_simp
    linarith only [hnh, congrArg (fun y => y*l^3) hnh]
  have h₂ : abelF m n y x - abelF m n β x ≤ 8*l^3/21 - z^2*l :=
    radial_F m n hk hd hd' hnk hlin hcub
  have he : exp (-(abelF m n β x)/2) * exp (z^2*l/2 - l^3/5.25) ≤
      exp (-(abelF m n y x)/2) := by
    rw [← exp_add, exp_le_exp, show l^3/5.25 = 4*l^3/21 by ring]
    linarith only [h₂]
  have hy' : h/(1+k) ≤ β*h/(1+k)/y := by
    rw [le_div_iff₀ hy₀]
    field_simp
    exact hy
  calc
    _ = h/(1+k) * (h*(0.96*z+0.85*l)) *
        (exp (-(abelF m n β x)/2) * exp (z^2*l/2-l^3/5.25)) := by ring
    _ ≤ β*h/(1+k)/y * (1 - y/((1-y)*k)*sharpRatio m n x) *
        exp (-(abelF m n y x)/2) :=
      mul_le_mul (mul_le_mul hy' h₁ (by positivity) (by positivity)) he (by positivity)
        (mul_nonneg (by positivity) (le_trans (by positivity) h₁))
    _ = _ := by unfold radialKernel; ring

end RadialExponent

section RadialIntegral

open Real MeasureTheory Set

private noncomputable def firstMean (z : ℝ) := 0.6 * z^2 - (12/5)^3 / (4 * 5.25)
private noncomputable def secondMean (z : ℝ) := 0.8 * z^2 - 2*(12/5)^3 / (5 * 5.25)

private noncomputable def minor (z l : ℝ) :=
  let e := z^2*l/2 - l^3/5.25
  0.96 * z * exp (firstMean z) * (1 + (e - firstMean z)) +
    0.85 * exp (secondMean z) * (l * (1 + (e - secondMean z)))

private lemma minor_le {z l : ℝ} (hz : 0 ≤ z) (hl : 0 ≤ l) :
    minor z l ≤ (0.96*z + 0.85*l)*exp (z^2*l/2-l^3/5.25) := by
  let e := z^2*l/2-l^3/5.25
  have h (t : ℝ) : exp t * (1 + (e-t)) ≤ exp e := by
    have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (e-t)) (exp_pos t).le
    rw [← exp_add, add_sub_cancel] at ht
    rwa [add_comm (1 : ℝ)]
  unfold minor
  have h₁ := mul_le_mul_of_nonneg_left (h (firstMean z)) (by positivity : 0 ≤ 0.96 * z)
  have h₂ := mul_le_mul_of_nonneg_left (h (secondMean z)) (by positivity : 0 ≤ 0.85 * l)
  unfold e at h₁ h₂
  convert! add_le_add h₁ h₂ using 1 <;> ring

private lemma minor_integral (z : ℝ) :
    (∫ l in (0:ℝ)..12/5, minor z l) =
      0.96*z * (12/5) * exp (firstMean z) +
        0.85 * (12/5)^2 / 2 * exp (secondMean z) := by
  let a := firstMean z
  let b := secondMean z
  let F := fun l : ℝ => 0.96*z*exp a * ((1-a)*l + z^2/4*l^2 - l^4/(4*5.25)) +
    0.85 * exp b * ((1-b)/2*l^2 + z^2/6*l^3 - l^5/(5*5.25))
  have hd (l : ℝ) : HasDerivAt F (minor z l) l := by
    have h₁ := ((((hasDerivAt_id' l).const_mul (1-a)).add
      ((hasDerivAt_pow 2 l).const_mul (z^2/4))).sub ((hasDerivAt_pow 4 l).div_const (4*5.25)))
    have h₂ := (((hasDerivAt_pow 2 l).const_mul ((1-b)/2)).add
      ((hasDerivAt_pow 3 l).const_mul (z^2/6))).sub ((hasDerivAt_pow 5 l).div_const (5*5.25))
    convert! (h₁.const_mul (0.96*z*exp a)).add (h₂.const_mul (0.85*exp b)) using 1
    unfold minor a b
    norm_num
    ring
  have hcont : Continuous (minor z) := by unfold minor; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun l _ => hd l)
    (hcont.intervalIntegrable _ _)]
  unfold F a b firstMean secondMean
  ring

variable {m n : ℕ} {s h : ℝ}

private lemma affine_image {β k l : ℝ} (hk : 0 < k) (hβ : 0 < β) (hβ' : β < 1)
    (hh : 0 < h) (hu : h ≤ 0.05) (hl : l ∈ Icc (0:ℝ) (12/5)) :
    β - β*h/(1+k)*l ∈ Ioo (0:ℝ) 1 := by
  have hl₀ := hl.1
  have h₁ : h * l < 1+k := by
    linarith only [mul_le_mul hu hl.2 hl₀ (by norm_num), hk]
  constructor
  · rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h₁ hβ]
  · exact lt_of_le_of_lt (sub_le_self _ (by positivity)) hβ'

private lemma radial_continuous {x k : ℝ} (m n : ℕ) (hk : 0 < k) :
    ContinuousOn (radialKernel m n x k) (Ioo 0 1) := by
  intro y hy
  have hy₀ := hy.1
  have hy₁ := sub_pos.mpr hy.2
  unfold radialKernel abelF
  fun_prop (disch := positivity)

private lemma radial_integral (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s)
    (hh : 0 < h) (hu : h ≤ 0.05) (hc : h^3 = ((√m + √n)/(√m*√n))^2)
    (hz' : ((1-edgeRatio m n s)/(h*√(edgeRatio m n s)))^2 ≤ 1.59) :
    let x := (√m + √n + s)^2
    let k := √((n:ℝ)/m)
    let β := k/(1+k)
    let r := edgeRatio m n s
    let z := (1-r)/(h*√r)
    h^2/(1+k) * exp (-(abelF m n β x)/2) * (∫ l in (0:ℝ)..12/5, minor z l) ≤
      ∫ y in Ioo (β * (1 - 12*h/(5*(1+k)))) β, radialKernel m n x k y := by
  intro x k β r z
  have hk : 0 < k := (radial_parameters hn hnm hs hc).1
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : β < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hr'.le) (by positivity)
  let c := β*h/(1+k)
  have hc₀ : 0 < c := by unfold c; positivity
  have he : β * (1 - 12*h/(5*(1+k))) = β - c * (12/5) := by unfold c; field_simp
  have ht := intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := 12/5)
    (radialKernel m n x k) c β
  rw [smul_eq_mul, mul_zero, sub_zero] at ht
  rw [he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sub_le_self β (by positivity)), ← ht,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hL : (0:ℝ) ≤ 12/5 := by norm_num
  apply intervalIntegral.integral_mono_on hL
  · exact (show Continuous _ by unfold minor; fun_prop).intervalIntegrable _ _
  · apply ContinuousOn.intervalIntegrable_of_Icc hL
    exact continuousOn_const.mul ((radial_continuous m n hk).comp
      (show ContinuousOn (fun l => β - c*l) _ by fun_prop)
      (fun _ hl => affine_image hk hβ hβ' hh hu hl))
  · intro l hl
    refine le_trans (mul_le_mul_of_nonneg_left (minor_le hz hl.1) (by positivity)) ?_
    rw [show β - c*l = β*(1-h*l/(1+k)) by unfold c; ring]
    exact radial_pointwise hn hnm hs hh hu hc hz' hl.1 hl.2

private lemma radial_constant {n : ℕ} (hn : 8000 ≤ (n:ℝ)) :
    2 * log 0.215 + 2 * log 2 + log π ≤ log 0.59 - 1/(3*n) := by
  have hu : 1 / (3 * (n:ℝ)) ≤ 1/24000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hh : 0.215^2 * 2^2 * π ≤ 0.59 * exp (-(1/(3*n))) := by
    linarith only [hu, add_one_le_exp (-(1/(3*n))), pi_lt_d4]
  have h := log_le_log (by positivity) hh
  simp (disch := positivity) only [log_mul, log_pow, log_exp] at h
  push_cast at h
  linarith only [h]

/-- Combine the gamma bound, the determinant bound and the two Jacobian
factors to extract the constant in the radial integral. -/
theorem radial_prefactor {n : ℕ} {h k Q F z : ℝ}
    (hn : 1 ≤ n) (hh : 0 < h) (hu : h ≤ 0.05) (hk : 0 < k)
    (hscale : (n:ℝ) * h^3 = (1+k)^2)
    (hq : 0.59 / √h * ((n:ℝ)/exp 1)^n * exp (F - 2*z^3/3) ≤ Q) :
    h ^ (1/4 : ℝ) * (0.215 * exp (-1 - z^3/3)) ≤
      exp (-1) * √Q / ((2:ℝ)^((n:ℝ)/2) * Gamma ((n:ℝ)/2)) *
        (h^2/(1+k) * exp (-F/2)) := by
  have hn' : 8000 ≤ (n:ℝ) := by
    linarith only [hscale, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hu 3)
      (Nat.cast_nonneg n), one_le_pow₀ (le_add_of_nonneg_right hk.le) (n := 2)]
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have hg₀ := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 by positivity)
  have hg := log_le_log hg₀ (gamma_upper (n/2) (by positivity))
  have hq' := log_le_log (by positivity) hq
  have hc := congrArg log hscale
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_sqrt, log_rpow, log_exp]
    at hg hq' hc ⊢
  push_cast at hg hc ⊢
  rw [show 1/(12*((n:ℝ)/2)) = (1/(3*n))/2 by ring] at hg
  linarith only [hg, hq', hc, radial_constant hn']

/-- The deterministic last step. A lower bound by the radial
integral is enough for the required fourth power of the half-moment. -/
theorem near_of_integral {M : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m) (hs : 0 < s) :
    let r := edgeRatio m n s
    let h := ((√m + √n) / (√m * √n)) ^ (2/3 : ℝ)
    let z := (1-r)/(h*√r)
    h ≤ 0.05 → z^2 ≤ 1.59 → radialLower m n s ≤ M →
      h * (nearBound z)^4 ≤ M^4 := by
  intro r h z hu hz hM
  have hm := hn.trans hnm
  have hh : 0 < h := by unfold h; positivity
  have hc : h ^ 3 = ((√m + √n)/(√m*√n))^2 := by
    unfold h
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  let x := (√m + √n + s)^2
  let k := √((n:ℝ)/m)
  let β := k/(1+k)
  let Q := (evolve m (Polynomial.X^n)).eval x
  have hk : 0 < k := (radial_parameters hn hnm hs hc).1
  have hscale : (n:ℝ)*h^3 = (1+k)^2 := (radial_parameters hn hnm hs hc).2.2.2.1
  obtain ⟨hr, hr', _⟩ := edgeRatio_spec hn hnm hs
  have hz₀ : 0 ≤ z := div_nonneg (sub_nonneg.mpr hr'.le) (by positivity)
  have hp := radial_prefactor hn hh hu hk hscale (near_normalisation hn hnm hs hu hz)
  have hi := radial_integral hn hnm hs hh hu hc hz
  have hi₀ : 0 ≤ ∫ l in (0:ℝ)..12/5, minor z l := by rw [minor_integral]; positivity
  have hPos : 0 < exp (-1) * √Q / ((2:ℝ)^((n:ℝ)/2) * Gamma ((n:ℝ)/2)) := by
    have hq : 0 < Q := evolve_X_pow_pos hn hnm le_rfl
      (pow_lt_pow_left₀ (lt_add_of_pos_right _ hs) (by positivity) (by decide))
    have hg := Gamma_pos_of_pos (show (0:ℝ) < (n:ℝ)/2 by positivity)
    positivity
  have hbound : h ^ (1/4 : ℝ) * nearBound z ≤ M := by
    refine le_trans ?_ hM
    calc
      _ = (h ^ (1/4 : ℝ) * (0.215 * exp (-1-z^3/3))) *
          (∫ l in (0:ℝ)..12/5, minor z l) := by
        rw [minor_integral, mul_assoc]
        rfl
      _ ≤ _ := (mul_le_mul_of_nonneg_right hp hi₀).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hi hPos.le)
  have ht := pow_le_pow_left₀ (by unfold nearBound; dsimp only; positivity) hbound 4
  rw [mul_pow, ← rpow_mul_natCast hh.le] at ht
  norm_num at ht
  exact ht

end RadialIntegral

end SubGaussian.UpperTails
