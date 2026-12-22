import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Module
import SingularValueBounds.UnitUpper.Blocks
import SingularValueBounds.UnitUpper.CommonPolynomial
import SingularValueBounds.UnitUpper.RootOrder
import SingularValueBounds.UnitUpper.Translations

/-! # Reference eigenvalues, slopes and the exponential bound -/

namespace SubGaussian.UpperTails

section LineSlope

open Polynomial Finset Real

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {i j : ι}
  {c : ι → ℝ} {p : Polynomial ℝ} {x : ℝ}

/-- Comparing two coordinates costs at most the parameter difference
times their mixed logarithmic bound. -/
lemma parameterSlope_spread (hp : p.Splits) (hc : ∀ i ∈ S, 0 ≤ c i)
    (h : Above (weightedSteps S c p) x) (hi : i ∈ S) (hj : j ∈ S)
    {a : ℝ} (ha : 0 ≤ a) (hij : c i - c j ≤ a) :
    let C := parameterSlope S c p x
    C i - C j ≤ a * (C i * C j) := by
  intro C
  by_cases heq : i = j
  · rw [heq, sub_self]
    exact mul_nonneg ha (mul_self_nonneg _)
  have hij' : ({i,j} : Finset ι) ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj)
  obtain ⟨hnn, hle⟩ := parameter_mixed hp hc h hij'
  let q := weightedSteps ((S.erase i).erase j) c p
  have he : S \ ({i,j} : Finset ι) = (S.erase i).erase j := by ext; simp; grind
  rw [he, card_insert_of_notMem (by simpa using heq), card_singleton] at hnn hle
  rw [prod_insert (by simpa using heq), prod_singleton] at hle
  have hid : (C i - C j) * (weightedSteps S c p).eval x =
      (c i - c j) * q.derivative.derivative.eval x := by
    unfold C parameterSlope q
    rw [sub_mul, div_mul_cancel₀ _ h.pos.ne', div_mul_cancel₀ _ h.pos.ne',
      weightedSteps_erase (mem_erase.mpr ⟨Ne.symm heq, hj⟩),
      weightedSteps_erase (mem_erase.mpr ⟨heq, hi⟩), erase_right_comm (a := j) (b := i)]
    simp only [map_sub, map_smul, eval_sub, eval_smul, smul_eq_mul]
    ring
  apply le_of_mul_le_mul_right _ h.pos
  rw [hid, mul_assoc, mul_comm (C i*C j)]
  exact (mul_le_mul_of_nonneg_right hij hnn).trans (mul_le_mul_of_nonneg_left hle ha)

private lemma weightedLine_insert (hi : i ∉ S) (c v : ι → ℝ) (p : Polynomial ℝ) (x : ℝ) :
    weightedLine (insert i S) c v p x = weightedLine S c v p x -
      (C (c i) + X*C (v i)) * weightedLine S c v p.derivative x := by
  apply Polynomial.funext
  intro t
  rw [eval_weightedLine, weightedSteps_insert hi, derivative_weightedSteps, eval_sub,
    eval_smul, smul_eq_mul, eval_sub, eval_weightedLine, eval_mul, eval_add, eval_C,
    eval_mul, eval_X, eval_C, eval_weightedLine]

/-- Differentiate the polynomial along an affine line in the parameters. -/
lemma weightedLine_derivative (S : Finset ι) (c v : ι → ℝ) (p : Polynomial ℝ) (x t : ℝ) :
    (weightedLine S c v p x).derivative.eval t =
      -∑ i ∈ S, v i * (weightedSteps (S.erase i) (fun j => c j + t*v j) p).derivative.eval x := by
  induction S using Finset.induction_on generalizing p with
  | empty => simp [weightedLine]
  | @insert i S hi ih =>
    rw [weightedLine_insert hi, map_sub, derivative_mul, map_add, derivative_C, derivative_mul,
      derivative_X, derivative_C, mul_zero, add_zero, zero_add, one_mul,
      eval_sub, eval_add, eval_mul, eval_C, eval_mul, eval_add, eval_C, eval_mul, eval_X,
      eval_C, ih p, ih p.derivative, eval_weightedLine, sum_insert hi, erase_insert hi,
      derivative_weightedSteps, neg_add_rev]
    simp_rw [mul_neg]
    have he : ∀ j ∈ S,
        v j * (weightedSteps ((insert i S).erase j) (fun a => c a + t*v a) p).derivative.eval x =
          v j * (weightedSteps (S.erase j) (fun a => c a + t*v a) p).derivative.eval x -
          (c i + t*v i) * (v j * (weightedSteps (S.erase j) (fun a => c a + t*v a)
            p.derivative).derivative.eval x) := by
      intro j hj
      have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
      rw [erase_insert_of_ne hij, weightedSteps_insert (notMem_mono (erase_subset _ _) hi),
        map_sub, map_smul, eval_sub, eval_smul, smul_eq_mul, derivative_weightedSteps]
      ring
    rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum]
    ring

lemma factor_slope {l : ℕ} {θ : Fin l → ℝ} {a : ℝ}
    (hp : ∀ t, p.eval t = a * ∏ i, (1 - t*θ i)) (h : 0 < p.eval 1)
    (ht : ∀ i, θ i < 1) :
    -logSlope p 1 = ∑ i, θ i / (1-θ i) := by
  let F := fun i => (1 - X*C (θ i) : Polynomial ℝ)
  have he : p = C a * ∏ i, F i := by
    apply Polynomial.funext
    intro t
    simp only [hp, eval_mul, eval_C, eval_prod, F, eval_sub, eval_one, eval_X]
  rw [logSlope, ← neg_div, div_eq_iff h.ne', he, derivative_C_mul, derivative_prod_finset,
    eval_mul, eval_C, eval_finsetSum, mul_sum, ← sum_neg_distrib, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_prod_erase _ _ hi, eval_mul, eval_mul, eval_C, eval_mul]
  have hden := sub_pos.mpr (ht i)
  simp only [F, map_sub, derivative_one, derivative_mul, derivative_X, derivative_C,
    one_mul, mul_zero, add_zero, zero_sub, eval_neg, eval_C, eval_sub, eval_one, eval_mul,
    eval_X]
  field_simp

end LineSlope

section AverageSlope

open Polynomial Finset Real

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {m n : ℕ} {x w h L : ℝ}

theorem parameterSlope_antitone {i : ι} {p : Polynomial ℝ} {c : ι → ℝ} {y : ℝ}
    (hp : p.Splits) (hc : ∀ i ∈ S, 0 ≤ c i) (h : Above (weightedSteps S c p) x)
    (hi : i ∈ S) (hxy : x ≤ y) :
    parameterSlope S c p y i ≤ parameterSlope S c p x i := by
  have hp₀ : p ≠ 0 := by intro he; apply h.ne_zero; simp [he, weightedSteps]
  have hq := above_erase hi hp (hc i hi) h
  have hd := hq.slope_antitone (weightedSteps_splits _ _ hp hp₀) hxy
  rw [logSlope, logSlope, div_le_div_iff₀ (hq y hxy) hq.pos] at hd
  rw [parameterSlope, parameterSlope, div_le_div_iff₀ (h y hxy) h.pos,
    weightedSteps_erase hi, eval_sub, eval_smul, eval_sub, eval_smul, smul_eq_mul, smul_eq_mul]
  linarith only [hd]

private lemma line_slope (m n : ℕ) (x w : ℝ) (S : Finset ι) (f : ι → ℝ) (t : ℝ) :
    let k := √((n:ℝ)/m);
    -logSlope (commonLine m n x w S f) t =
      ∑ i ∈ S, f i * (k * parameterSlope S (fun j => 1+k*(t*f j)) (commonSeed m n w) x i) := by
  intro k
  rw [logSlope, commonLine, weightedLine_derivative, eval_weightedLine,
    ← neg_div, neg_neg, sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [parameterSlope, k, mul_left_comm t]
  ring

variable (hn : 2 ≤ n) (hnm : n ≤ m) (hx : (√m+√n)^2 ≤ x) (hS : S.card+1 = n)
  (hw : 0 ≤ w) (hb : 0 < 1-w*commonRatio m n x 0)

include hn hnm hx hS hw hb

lemma common_base_slope {i : ι} (hi : i ∈ S) :
    √((n:ℝ)/m) * parameterSlope S (fun _ => 1) (commonSeed m n w) x i =
      alphaStar (commonRatio m n x) w := by
  let f := fun j => if j = i then (1:ℝ) else 0
  let P := commonLine m n x w S f
  have hd : P.derivative.eval 0 = P.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  have he := line_slope m n x w S f 0
  simp only [zero_mul, mul_zero, add_zero] at he
  rw [sum_eq_single_of_mem i hi] at he
  · rw [show f i = 1 by simp [f], one_mul] at he
    rw [← he, logSlope, hd, commonLine_zero hnm hx hS w f, commonLine_coeff hnm hx S hS]
    change -(elemCoeff S f 1 * _ / _) = _
    rw [elemCoeff_one, (commonCoeff_first_two hn hnm hx hb).1]
    have hc := commonCoeff_pos hnm hx hw hb (show 0 < n by omega)
    simp [f, hi]
    rw [neg_div, neg_neg, mul_div_cancel_left₀ _ hc.ne']
  · intro j _ hji
    simp [f, hji]

omit hn hnm hx hS hw hb in
private lemma sum_reciprocal {l : ℕ} {θ : Fin l → ℝ} {s : ℝ}
    (hθ : ∀ i, 0 < θ i) (hs : (∑ i, θ i) ≤ s)
    (hsq : (∑ i, θ i^2) ≤ 7*L*h^2) (hL : L ≤ 5) (hh : 0 < h) (hh' : h ≤ 0.05)
    (hgap : (∑ i, θ i^2) ≤ 0.071*s) :
    (∀ i, θ i < 1) ∧ (∑ i, θ i / (1-θ i)) ≤ 1.11*s := by
  have ht (i : Fin l) : θ i ≤ 0.296 := by
    have h₁ : θ i ^ 2 ≤ ∑ j, θ j ^ 2 :=
      single_le_sum (fun j _ => sq_nonneg (θ j)) (mem_univ i)
    refine le_of_sq_le_sq (h₁.trans (hsq.trans ?_)) (by norm_num)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 7))
      (pow_le_pow_left₀ hh.le hh' 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨fun i => by linarith only [ht i], ?_⟩
  have h₁ (i : Fin l) : θ i / (1 - θ i) ≤ θ i + 1.5 * θ i^2 := by
    rw [div_le_iff₀ (by linarith only [ht i])]
    linarith only [mul_le_mul_of_nonneg_right (ht i) (sq_nonneg (θ i)), sq_nonneg (θ i)]
  have h := sum_le_sum (s := univ) fun i _ => h₁ i
  rw [sum_add_distrib, ← mul_sum] at h
  linarith only [h, hs, hgap, sum_nonneg (s := univ) fun i _ => (hθ i).le]

variable (ha : 0 ≤ alphaStar (commonRatio m n x) w) (ha' : alphaStar (commonRatio m n x) w ≤ 1)
  (hd : alphaStar (commonRatio m n x) w ^ 2 - alphaTwo (commonRatio m n x) w ≤ 1.68*h^2)
  {f : ι → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i)
  (hL : 0 ≤ L) (hL' : L ≤ 5) (hh : 0 < h) (hh' : h ≤ 0.05)
  (hdim : 1 ≤ n*h^3) (hs : ∑ i ∈ S, f i ≤ 2.01*√L)
  (hs₂ : ∑ i ∈ S, f i ^ 2 ≤ 4.2*L / n)

omit [DecidableEq ι] hn hnm hx hS hw hb in
lemma common_single_le (hL' : L ≤ 5)
    (hh : 0 < h) (hh' : h ≤ 0.05) (hdim : 1 ≤ n*h^3)
    (hs₂ : ∑ i ∈ S, f i ^ 2 ≤ 4.2*L / n) {i : ι} (hi : i ∈ S) : f i ≤ 0.052 := by
  have hni : 0 < (n:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hdim) (pow_nonneg hh.le 3)
  have h₁ := (single_le_sum (fun j _ => sq_nonneg (f j)) hi).trans hs₂
  apply le_of_sq_le_sq _ (by norm_num)
  refine h₁.trans ((div_le_iff₀ hni).mpr ?_)
  linarith only [hL', hdim, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hh' 3) hni.le, hni]

include ha ha' hd hf hL hL' hh hh' hdim hs hs₂

/-- The derivative of the common polynomial along the positive direction
bounds the mean of the parameter sensitivities with weights fᵢ. -/
theorem average_slope :
    let k := √((n:ℝ)/m)
    let c := fun i => 1+k*f i
    (∑ i ∈ S, f i * (k * parameterSlope S c (commonSeed m n w) x i)) ≤
      1.11 * ∑ i ∈ S, f i := by
  obtain ⟨l, θ, ht, hp, hsum, hsq⟩ := common_roots hnm hx hS hw hb hn hf
  have h₁ := sum_nonneg hf
  have hsum' := hsum.trans_le (mul_le_of_le_one_left h₁ ha')
  have h₂ := root_squares hf ha ha' hd hsq
  have h₃ := h₂.trans (common_small_squares hf hL hh hh' hdim hs hs₂)
  have hS₁ : ∑ i ∈ S, f i ≤ 4.5 := hs.trans (by
    have hv : √L ≤ 2.237 := (sqrt_le_left (by norm_num)).mpr (by linarith)
    linarith)
  have hS₂ : ∑ i ∈ S, f i^2 ≤ 0.052 * ∑ i ∈ S, f i := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (common_single_le hL' hh hh' hdim hs₂ hi) (hf i hi)
  have hgap : ∑ i, θ i^2 ≤ 0.071 * ∑ i ∈ S, f i := by
    have h₀ := mul_le_mul (pow_le_pow_left₀ hh.le hh' 2) hS₁ h₁ (by norm_num)
    linarith only [h₁, h₂, hS₂, mul_le_mul_of_nonneg_right h₀ h₁]
  obtain ⟨hθ, hbound⟩ := sum_reciprocal ht hsum' h₃ hL' hh hh' hgap
  have hpos := (common_positive hn hnm hx hS hw hb ha ha' hd hf hL hL' hh hh' hdim hs hs₂).1
  rw [← factor_slope hp hpos hθ, line_slope] at hbound
  simpa only [one_mul] using hbound

/-- The smallest scaled sensitivity is at most its f-weighted average.
The two-coordinate mixed bound then controls every other sensitivity. -/
theorem common_regular_slope {i : ι} (hi : i ∈ S) :
    let k := √((n:ℝ)/m)
    let c := fun j => 1 + k*f j
    k * parameterSlope S c (commonSeed m n w) x i ≤ 1.2 := by
  intro k c
  let C := parameterSlope S c (commonSeed m n w) x
  have hk : 0 ≤ k := sqrt_nonneg _
  have hc (j : ι) (hj : j ∈ S) : 0 ≤ c j := add_nonneg zero_le_one (mul_nonneg hk (hf j hj))
  have hs₀ := sum_nonneg hf
  have hgood := common_positive_box hn hnm hx hS hw hb ha ha' hd hf hL hL' hh hh' hdim hs hs₂
  have hp := commonSeed_splits m n w
  by_cases hzero : ∑ i ∈ S, f i = 0
  · have h₀ := (sum_eq_zero_iff_of_nonneg hf).mp hzero
    have he (T : Finset ι) (ht : T ⊆ S) : weightedSteps T c (commonSeed m n w) =
        weightedSteps T (fun _ => 1) (commonSeed m n w) :=
      weightedSteps_congr (fun j hj => by simp [c, h₀ j (ht hj)]) _
    rw [parameterSlope, he _ (erase_subset _ _), he _ (Subset.refl _)]
    exact (common_base_slope hn hnm hx hS hw hb hi).trans_le (ha'.trans (by norm_num))
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image C ⟨i, hi⟩
  have hmean := average_slope hn hnm hx hS hw hb ha ha' hd hf hL hL' hh hh' hdim hs hs₂
  have hmin' : k*C j ≤ 1.11 := by
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hs₀ (Ne.symm hzero))
    rw [mul_comm _ (1.11:ℝ)]
    refine le_trans ?_ hmean
    rw [sum_mul]
    exact sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hmin l hl) hk) (hf l hl)
  have hci : 0 ≤ C i := (parameterSlope_mono hi hp hc (fun j _ => le_rfl) hgood).1
  have hcij : c i - c j ≤ k*0.052 := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_left (common_single_le hL' hh hh' hdim hs₂ hi) hk,
      mul_nonneg hk (hf j hj)]
  have hspread : C i - C j ≤ k*0.052 * (C i * C j) :=
    parameterSlope_spread hp hc hgood hi hj (by positivity) hcij
  change k * C i ≤ _
  linarith only [hmin', mul_le_mul_of_nonneg_left hspread hk,
    mul_le_mul_of_nonneg_left hmin' (mul_nonneg hk hci)]

end AverageSlope

section CommonGradient

open Finset Polynomial Real

variable {ι : Type*} [DecidableEq ι] {i₀ : ι} {S : Finset ι}
  {m n : ℕ} {x w h L ξ : ℝ}

/-- The common second moment eigenvalues, with distinguished index i₀. -/
noncomputable def commonParameters (m n : ℕ) (i₀ : ι) (w : ℝ) (e : ι → ℝ) (i : ι) :=
  1 + √((n:ℝ)/m) * (if i = i₀ then w else e i)

lemma common_seed_eq (hi : i₀ ∉ S) (m n : ℕ) (w : ℝ) (e : ι → ℝ) :
    weightedSteps (insert i₀ S) (commonParameters m n i₀ w e) (X^m) =
      weightedSteps S (fun i => 1 + √((n:ℝ)/m)*e i) (commonSeed m n w) := by
  rw [weightedSteps_insert_seed hi, weightedSteps_congr (d := fun i => 1 + √((n:ℝ)/m)*e i)
    (S := S) (fun i h => by
      have hne : i ≠ i₀ := fun he => hi (he ▸ h)
      simp [commonParameters, hne])]
  simp only [commonParameters, if_true, commonSeed]

lemma common_regular_eq (hi : i₀ ∉ S) (m n : ℕ) (x w : ℝ) (e : ι → ℝ)
    {i : ι} (hiS : i ∈ S) :
    parameterSlope (insert i₀ S) (commonParameters m n i₀ w e) (X^m) x i =
      parameterSlope S (fun i => 1 + √((n:ℝ)/m)*e i) (commonSeed m n w) x i := by
  have hne : i₀ ≠ i := fun he => hi (he.symm ▸ hiS)
  rw [parameterSlope, parameterSlope, erase_insert_of_ne hne,
    common_seed_eq hi, common_seed_eq (notMem_mono (erase_subset _ _) hi)]

private lemma exp_bound_129 : exp 0.2465 ≤ 1.29 := by
  have h := pow_le_pow_left₀ (exp_pos _).le
    (exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 0.061625 by norm_num) (by norm_num)) 4
  rw [← exp_nat_mul, show ((4:ℕ):ℝ)*0.061625 = 0.2465 by norm_num] at h
  exact h.trans (by norm_num)

private lemma leading_cost {r C : ℝ} (hh : 0 < h) (hw : 0.85 ≤ w)
    (hr : 0.60*h ≤ 1-r) (hr₀ : 0 ≤ r) (hw' : w ≤ 1) (hc : 0 ≤ C)
    (hb : (1+w*C)*(1-w*r) ≤ 1.29) : C ≤ 2.25/h := by
  have hw₀ : 0 < w := by linarith
  have h₁ : 0.60*h ≤ 1-w*r := hr.trans (sub_le_sub_left (mul_le_of_le_one_left hr₀ hw') _)
  have h₂ : w*r ≤ w := mul_le_of_le_one_right hw₀.le (by linarith)
  rw [le_div_iff₀ hh]
  apply le_of_mul_le_mul_left _ hw₀
  linarith only [hb, h₂, hw, mul_le_mul_of_nonneg_left h₁ (mul_nonneg hw₀.le hc)]

variable (hn : 2 ≤ n) (hnm : n ≤ m) (hS : S.card + 1 = n) (hi : i₀ ∉ S)
  (hw : 0.85 ≤ w) (hw' : w ≤ 1) (hh : 0 < h) (hh' : h ≤ 0.05)
  (hh₃ : h^3 = ((√m + √n)/(√m * √n))^2) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1.6)
  (he : x = (√m + √n)^2 + √m * √n * h^2 * ξ) (hscale : 0.60*h ≤ 1 - sharpRatio m n x)
  {f : ι → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i) (hL : 0 ≤ L) (hL' : L ≤ 5)
  (hs : ∑ i ∈ S, f i ≤ 2.01*√L) (hs₂ : ∑ i ∈ S, f i ^ 2 ≤ 4.2*L / n)

include hn hnm hS hi hw hw' hh hh' hh₃ hξ hξ' he hscale hf hL hL' hs hs₂

omit hi [DecidableEq ι] in
private lemma distinguished_ratio :
    let p := commonLine m n x w S f
    let q := commonLine m n x 0 S f
    (q.eval 1 / p.eval 1) * (1-w*commonRatio m n x 0) ≤ 1.29 := by
  intro p q
  let ρ := commonRatio m n x
  let r := ρ 0
  let a := alphaStar ρ w
  let D := x^(m-n) * (evolve m (X^n)).eval x
  have hn₁ : 1 ≤ n := by omega
  have hm := hn₁.trans hnm
  have hx : (√m+√n)^2 ≤ x := by rw [he]; exact le_add_of_nonneg_right (by positivity)
  have hw₀ : 0 ≤ w := by linarith
  obtain ⟨hb, ha, ha', hd, h₂⟩ :=
    common_coefficients hn₁ hnm hh hh' hh₃ hξ hξ' he hscale hw₀ hw'
  obtain ⟨hb₀, ha₀, ha₀', _, h₂'⟩ :=
    common_coefficients hn₁ hnm hh hh' hh₃ hξ hξ' he hscale le_rfl zero_le_one
  have hdim := (common_scale hn₁ hnm hh₃).2.1
  obtain ⟨hp, hl, _⟩ := common_positive hn hnm hx hS hw₀ hb
    ((show (0:ℝ) ≤ 0.91 by norm_num).trans ha) ha' h₂ hf hL hL' hh hh' hdim hs hs₂
  obtain ⟨hq, _, hu⟩ := common_positive hn hnm hx hS le_rfl hb₀
    ((show (0:ℝ) ≤ 0.91 by norm_num).trans ha₀) ha₀' h₂' hf hL hL' hh hh' hdim hs hs₂
  have hx₀ := (show 0 < (√m+√n)^2 by positivity).trans_le hx
  have hD : 0 < D := mul_pos (pow_pos hx₀ _) (evolve_X_pow_bounds hn₁ hnm le_rfl hx).1
  change 0 < p.eval 1 at hp
  change 0 < q.eval 1 at hq
  change 0 < 1-w*r at hb
  change a-r ≤ 0.85*h at hd
  rw [commonCoeff_zero] at hl hu
  simp only [alphaStar, zero_mul, sub_zero, mul_one, div_one] at hu
  change log (q.eval 1 / D) ≤ -r * _ at hu
  change -a * _ - _ ≤ log (p.eval 1 / (D * (1-w*r))) at hl
  rw [log_div hq.ne' hD.ne'] at hu
  rw [log_div hp.ne' (mul_pos hD hb).ne', log_mul hD.ne' hb.ne'] at hl
  apply le_trans _ exp_bound_129
  change (q.eval 1 / p.eval 1) * (1-w*r) ≤ _
  rw [← log_le_iff_le_exp (mul_pos (div_pos hq hp) hb),
    log_mul (div_pos hq hp).ne' hb.ne', log_div hq.ne' hp.ne']
  have hv : ∑ i ∈ S, f i ≤ 4.5 := by
    have hroot : √L ≤ 2.237 := (sqrt_le_left (by norm_num)).mpr (by linarith)
    linarith only [hs, hroot]
  have hα := mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hh' (by norm_num))) hv
    (sum_nonneg hf) (by norm_num)
  have hcost := mul_le_mul hL' (pow_le_pow_left₀ hh.le hh' 2) (sq_nonneg _) (by norm_num)
  linarith only [hl, hu, hα, hcost]

/-- All parameter slopes at the positive endpoint. The distinguished
one is estimated by removing its excess and using affinity. -/
private lemma positive_gradient :
    let k := √((n:ℝ)/m)
    let c := commonParameters m n i₀ w f
    let T := insert i₀ S
    Above (weightedSteps T c (X^m)) x ∧
      ∀ i ∈ T, k * parameterSlope T c (X^m) x i ≤ if i = i₀ then 2.25/h else 1.2 := by
  intro k c T
  have hn₁ : 1 ≤ n := by omega
  have hx : (√m+√n)^2 ≤ x := by rw [he]; exact le_add_of_nonneg_right (by positivity)
  have hw₀ : 0 ≤ w := by linarith
  have hk : 0 ≤ k := sqrt_nonneg _
  obtain ⟨hb, ha, ha', _, hd⟩ :=
    common_coefficients hn₁ hnm hh hh' hh₃ hξ hξ' he hscale hw₀ hw'
  have ha₀ := (show (0:ℝ) ≤ 0.91 by norm_num).trans ha
  have hdim := (common_scale hn₁ hnm hh₃).2.1
  have hgood : Above (weightedSteps T c (X^m)) x := by
    unfold T c
    rw [common_seed_eq hi]
    exact common_positive_box hn hnm hx hS hw₀ hb ha₀ ha' hd hf hL hL' hh hh' hdim hs hs₂
  have hc (i : ι) (hi : i ∈ T) : 0 ≤ c i := by
    unfold c commonParameters
    obtain rfl | hi := mem_insert.mp hi
    · simp only [if_true]; positivity
    · have := hf i hi
      split <;> positivity
  refine ⟨hgood, fun i hiT => ?_⟩
  by_cases hei : i = i₀
  · subst i
    rw [if_pos rfl]
    let c₀ := commonParameters m n i₀ 0 f
    have hsame (j : ι) (hj : j ∈ T.erase i₀) : c₀ j = c j := by
      simp [c₀, c, commonParameters, (mem_erase.mp hj).1]
    have hupdate := parameterSlope_update hiT hgood hsame
    have hline (u : ℝ) : (commonLine m n x u S f).eval 1 =
        (weightedSteps T (commonParameters m n i₀ u f) (X^m)).eval x := by
      unfold T
      rw [common_seed_eq hi, eval_commonLine]
      simp only [one_mul]
    have hcost := distinguished_ratio hn hnm hS hw hw' hh hh' hh₃ hξ hξ' he hscale
      hf hL hL' hs hs₂
    dsimp only at hcost
    rw [hline, hline] at hcost
    change ((weightedSteps T c₀ (X^m)).eval x / (weightedSteps T c (X^m)).eval x) * _ ≤ _
      at hcost
    rw [hupdate, mul_div_cancel_left₀ _ hgood.pos.ne',
      show c i₀ - c₀ i₀ = w*k by simp [c, c₀, commonParameters, k, mul_comm],
      mul_assoc w k, commonRatio_zero hn₁ hnm] at hcost
    refine leading_cost hh hw hscale (sharpRatio_bounds hnm hx).1 hw' ?_ hcost
    exact mul_nonneg hk (parameterSlope_mono hiT (Splits.X_pow _) hc (fun _ _ => le_rfl) hgood).1
  · have hiS := (mem_insert.mp hiT).resolve_left hei
    unfold T c
    rw [if_neg hei, common_regular_eq hi m n x w f hiS]
    exact common_regular_slope hn hnm hx hS hw₀ hb ha₀ ha' hd hf hL hL' hh hh' hdim hs hs₂ hiS

/-- The common mean polynomial has all roots strictly below x and the
two stated sensitivity bounds hold at every y ≥ x. -/
theorem common_gradient {g : ι → ℝ} (hg : ∀ i ∈ S, 0 ≤ g i) (hg' : ∀ i ∈ S, g i ≤ 1/2) :
    let k := √((n:ℝ)/m)
    let c := commonParameters m n i₀ w (fun i => f i - g i)
    let T := insert i₀ S
    Above (weightedSteps T c (X^m)) x ∧
      ∀ y ≥ x, ∀ i ∈ T, 0 ≤ k * parameterSlope T c (X^m) y i ∧
        k * parameterSlope T c (X^m) y i ≤ if i = i₀ then 2.25/h else 1.2 := by
  intro k c T
  let d := commonParameters m n i₀ w f
  have hk : 0 ≤ k := sqrt_nonneg _
  have hm : 0 < m := by omega
  have hk' : k ≤ 1 := sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm))
  have hc (i : ι) (hj : i ∈ T) : 0 ≤ c i := by
    unfold c commonParameters
    split
    · have hw₀ : 0 ≤ w := by linarith
      positivity
    · rename_i hi'
      have hiS := (mem_insert.mp hj).resolve_left hi'
      change 0 ≤ 1 + k * (f i - g i)
      linarith only [hg' i hiS, mul_le_of_le_one_left (hg i hiS) hk',
        mul_nonneg hk (hf i hiS)]
  have hcd (i : ι) (hj : i ∈ T) : c i ≤ d i := by
    unfold c d commonParameters
    split
    · exact le_rfl
    · rename_i hi'
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_self _ (hg _ ((mem_insert.mp hj).resolve_left hi'))) hk)
  obtain ⟨hgood, hb⟩ := positive_gradient hn hnm hS hi hw hw' hh hh' hh₃ hξ hξ' he hscale
    hf hL hL' hs hs₂
  have hp := Splits.X_pow (R := ℝ) m
  have hpos := (weightedSteps_lower hp hc hcd hgood).1
  refine ⟨hpos, fun y hy i hiT => ?_⟩
  have hpos' : Above (weightedSteps T c (X^m)) y := fun z hz => hpos z (hy.trans hz)
  exact ⟨mul_nonneg hk (parameterSlope_mono hiT hp hc (fun _ _ => le_rfl) hpos').1,
    (mul_le_mul_of_nonneg_left ((parameterSlope_antitone hp hc hpos hiT hy).trans
      (parameterSlope_mono hiT hp hc hcd hgood).2) hk).trans (hb i hiT)⟩

end CommonGradient

section ShiftExpansion

open Finset

variable {R M ι : Type*} [CommRing R] [Algebra ℝ R] [AddCommGroup M] [Module ℝ M]

private lemma affine_power (F : R →ₗ[ℝ] M) (a b : R) (c : ℝ) (P : R) (m : ℕ)
    (hb : ∀ Q, F (Q * b^2) = 0) :
    F (P * (a + c • b)^m) =
      F (P * a^m) + ((m:ℝ)*c) • F (P * b * a^(m-1)) := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mul_assoc, mul_add, mul_smul_comm, add_mul, smul_mul_assoc,
      map_add, map_smul, ih (P*a), ih (P*b)]
    have h₀ : P*b*b*a^(m-1) = (P*a^(m-1))*b^2 := by ring
    rw [h₀, hb, smul_zero, add_zero, Nat.add_sub_cancel]
    have h₁ : ((m:ℝ)*c) • F (P*a*b*a^(m-1)) = ((m:ℝ)*c) • F (P*b*a^m) := by
      cases m with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, pow_succ]; congr 2; ring
    rw [h₁, pow_succ' a, mul_assoc P a]
    push_cast
    module

/-- Expand repeated copies of a sum of directions. A direction appearing
twice contributes zero after applying F, so the coefficient of each
subset is a falling factorial. -/
theorem shift_expansion (F : R →ₗ[ℝ] M) (D : ι → R) (μ : ι → ℝ)
    (hD : ∀ i Q, F (Q * (D i)^2) = 0) (S : Finset ι) (P : R) (m : ℕ) :
    F (P * (1 + ∑ i ∈ S, μ i • D i)^m) =
      ∑ J ∈ S.powerset, ((m.descFactorial J.card:ℝ) * ∏ i ∈ J, μ i) • F (P * ∏ i ∈ J, D i) := by
  classical
  induction S using Finset.induction_on generalizing m P with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, add_left_comm, add_comm (μ i • D i), affine_power F _ _ _ _ _ (hD i),
      ih, ih, sum_powerset_insert hi, Finset.smul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun J hJ => ?_)
    have h := notMem_mono (mem_powerset.mp hJ) hi
    rw [card_insert_of_notMem h, prod_insert h, prod_insert h, mul_assoc P, ← mul_smul]
    have he : m.descFactorial (J.card+1) = m * (m-1).descFactorial J.card := by
      cases m with
      | zero => simp
      | succ m => rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
    rw [he, Nat.cast_mul]
    congr 1
    ring

end ShiftExpansion

section ShiftBasis

open Polynomial Finset
open scoped Matrix

variable {m n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}

/-- Write the common covariance in its eigenbasis as a sum of rank-one
directions. The ith column is spelled `Uᵀ i`. -/
lemma common_covariance_sum (U : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    U * Matrix.diagonal c * Uᵀ =
      ∑ i, c i • Matrix.vecMulVec (Uᵀ i) (Uᵀ i) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  ring

lemma common_covariance_insert (U : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (i : Fin n) :
    U * Matrix.diagonal c * Uᵀ + Matrix.vecMulVec (Uᵀ i) (Uᵀ i) =
      U * Matrix.diagonal (fun j => c j + if j = i then 1 else 0) * Uᵀ := by
  rw [common_covariance_sum, common_covariance_sum]
  simp only [add_smul, ite_smul, one_smul, zero_smul, sum_add_distrib, sum_ite_eq',
    mem_univ, if_true]

lemma common_covariance_charpoly (hU : Uᵀ * U = 1) (c : Fin n → ℝ) :
    (U * Matrix.diagonal c * Uᵀ).charpoly = ∏ i, (X - C (c i)) := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    Matrix.charpoly_diagonal]

/-- Each distinct rank-one difference removes one factor from the
diagonal characteristic polynomial. -/
theorem mixed_columns (hU : Uᵀ * U = 1)
    (hrank : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (P : ShiftAlg n) (v : Fin n → ℝ),
      mixedPoly B (P * delta (Matrix.vecMulVec v v)) =
        mixedPoly (B + Matrix.vecMulVec v v) P - mixedPoly B P)
    (c : Fin n → ℝ) (J : Finset (Fin n)) :
    mixedPoly (U * Matrix.diagonal c * Uᵀ)
        (∏ i ∈ J, delta (Matrix.vecMulVec (Uᵀ i) (Uᵀ i))) =
      (-1 : Polynomial ℝ)^J.card * ∏ i ∈ Jᶜ, (X - C (c i)) := by
  induction J using Finset.induction_on generalizing c with
  | empty => simp [common_covariance_charpoly hU]
  | @insert i J hi ih =>
    rw [prod_insert hi, mul_comm, hrank, common_covariance_insert, ih, ih]
    have hset : Jᶜ = insert i (insert i J)ᶜ := by ext; simp; grind
    have hi' : i ∉ (insert i J)ᶜ := by simp
    have he : (∏ j ∈ (insert i J)ᶜ, (X - C (c j + if j = i then 1 else 0))) =
        ∏ j ∈ (insert i J)ᶜ, (X - C (c j)) := by
      refine prod_congr rfl fun j hj => ?_
      simp [show j ≠ i by intro heq; subst j; exact hi' hj]
    rw [hset, prod_insert hi', prod_insert hi', he, if_pos rfl, map_add, map_one,
      card_insert_of_notMem hi, pow_succ]
    ring

/-- Expanding the scalar differential operators gives the same
coefficients, with a common power of X for the m−n zero eigenvalues. -/
theorem weighted_monomial (hnm : n ≤ m) (c : Fin n → ℝ) :
    weightedSteps univ c (X^m) = X^(m-n) *
      ∑ J ∈ (univ : Finset (Fin n)).powerset,
        ((m.descFactorial J.card:ℝ) * ∏ i ∈ J, c i) •
          ((-1 : Polynomial ℝ)^J.card * X^(n-J.card)) := by
  rw [weightedSteps, Finset.mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hj : J.card ≤ n := by simpa using J.card_le_univ
  rw [prod_neg, iterate_derivative_X_pow_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
    map_mul, map_pow, map_neg, map_one, map_mul, show m-J.card = m-n+(n-J.card) by omega,
    pow_add]
  ring

theorem common_identity_of_rank (hnm : n ≤ m) (hU : Uᵀ * U = 1)
    (hrank : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (P : ShiftAlg n) (v : Fin n → ℝ),
      mixedPoly B (P * delta (Matrix.vecMulVec v v)) =
        mixedPoly (B + Matrix.vecMulVec v v) P - mixedPoly B P)
    (hsq : ∀ (P : ShiftAlg n) (v : Fin n → ℝ),
      mixedPoly 0 (P * (delta (Matrix.vecMulVec v v))^2) = 0)
    (c : Fin n → ℝ) :
    weightedSteps univ c (X^m) =
      X^(m-n) * mixedPoly 0 ((1 + delta (U * Matrix.diagonal c * Uᵀ))^m) := by
  let D := fun i => delta (Matrix.vecMulVec (Uᵀ i) (Uᵀ i))
  have h := shift_expansion (mixedPoly 0) D c (fun i P => hsq P (Uᵀ i)) univ 1 m
  simp only [one_mul] at h
  rw [weighted_monomial hnm, common_covariance_sum, map_sum]
  simp_rw [map_smul]
  rw [h]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  have he := mixed_columns hU hrank (fun _ => 0) J
  simp only [show Matrix.diagonal (fun _ : Fin n => (0:ℝ)) = 0 by ext; simp [Matrix.diagonal_apply],
    Matrix.mul_zero, Matrix.zero_mul, map_zero, sub_zero, prod_const,
    card_compl, Fintype.card_fin] at he
  unfold D
  rw [he]

end ShiftBasis

section CommonIdentity

open Finset Polynomial Real
open scoped Matrix

variable {m n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}

/-- The common moment polynomial in terms of the n scalar factors of
the covariance eigenvalues. -/
theorem common_identity (hnm : n ≤ m) (hU : Uᵀ * U = 1) (c : Fin n → ℝ) :
    weightedSteps univ c (X^m) = X^(m-n) *
      mixedPoly 0 ((1 + delta (U * Matrix.diagonal c * Uᵀ))^m) :=
  common_identity_of_rank hnm hU (fun B P v => mixedPoly_delta_rank B P v v)
    (mixedPoly_delta_sq 0) c

theorem eval_common_identity (hnm : n ≤ m) (hU : Uᵀ * U = 1) (c : Fin n → ℝ) (x : ℝ) :
    (weightedSteps univ c (X^m)).eval x = x^(m-n) *
      (mixedPoly 0 ((1 + delta (U * Matrix.diagonal c * Uᵀ))^m)).eval x := by
  rw [common_identity hnm hU, eval_mul, eval_pow, eval_X]

theorem above_mixed_common {x : ℝ} (hx : 0 < x) (hnm : n ≤ m) (hU : Uᵀ * U = 1)
    {c : Fin n → ℝ} (hp : Above (weightedSteps univ c (X^m)) x) :
    Above (mixedPoly 0 ((1 + delta (U * Matrix.diagonal c * Uᵀ))^m)) x := by
  intro y hy
  have h := hp y hy
  rw [eval_common_identity hnm hU] at h
  exact pos_of_mul_pos_right h (pow_nonneg (hx.le.trans hy) _)

/-- The common moment bound in the matrix argument, with the positive
and negative perturbations indexed by the nondistinguished coordinates. -/
theorem mixed_common_bound {i₀ : Fin n} {x w h L ξ : ℝ} {f g : Fin n → ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ m) (hU : Uᵀ * U = 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hh : 0 < h) (hh' : h ≤ 0.05)
    (hh₃ : h^3 = ((√m + √n)/(√m * √n))^2) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1.6)
    (he : x = (√m + √n)^2 + √m * √n * h^2 * ξ) (hscale : 0.60*h ≤ 1 - sharpRatio m n x)
    (hL : 0 ≤ L) (hL' : L ≤ 5)
    (hf : ∀ i ∈ univ.erase i₀, 0 ≤ f i) (hg : ∀ i ∈ univ.erase i₀, 0 ≤ g i)
    (hg' : ∀ i ∈ univ.erase i₀, g i ≤ 1/2)
    (hs : ∑ i ∈ univ.erase i₀, f i ≤ 2.01*√L)
    (hs₂ : ∑ i ∈ univ.erase i₀, f i ^ 2 ≤ 4.2*L / n) :
    let a := alphaStar (commonRatio m n x) w
    let T := univ.erase i₀
    let c := commonParameters m n i₀ w (fun i => f i - g i)
    let P := mixedPoly 0 ((1 + delta (U * Matrix.diagonal c * Uᵀ))^m)
    Above P x ∧
      -a * ((∑ i ∈ T, f i) - ∑ i ∈ T, g i) - (∑ i ∈ T, g i^2)/2 -
        h^2 * (4.42*L + 0.84*(∑ i ∈ T, g i)^2) ≤
        log (P.eval x / ((evolve m (X^n)).eval x * (1-w*sharpRatio m n x))) := by
  intro a T c P
  have hn₀ : 0 < n := by omega
  have hx : 0 < x := by rw [he]; positivity
  have hT : T.card + 1 = n := by
    unfold T
    rw [card_erase_add_one (mem_univ _), card_univ, Fintype.card_fin]
  have hp := common_bound hn hnm hT hw hf hL hL' hh hh' hs hs₂ hw' hh₃ hξ hξ' he hscale hg hg'
  dsimp only at hp
  rw [← common_seed_eq (notMem_erase i₀ univ), insert_erase (mem_univ _)] at hp
  refine ⟨above_mixed_common hx hnm hU hp.1, ?_⟩
  have hl := hp.2
  rw [eval_common_identity hnm hU, mul_assoc (x^(m-n)) _ (1 - _),
    mul_div_mul_left _ _ (pow_ne_zero _ hx.ne')] at hl
  exact hl

end CommonIdentity

section KernelBasis

open SingularValueBounds NLAlib Real Finset
open scoped Matrix MatrixOrder

local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ} {D : Mat n} {x y : Fin n → ℝ}

/-- Reflect one unit kernel vector to another, fixing the range of D. -/
private lemma reflect_kernel (hd : D.IsHermitian)
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (h₁ : D *ᵥ x = 0) (h₂ : D *ᵥ y = 0) :
    ∃ T : Mat n, Tᵀ * T = 1 ∧ T *ᵥ x = y ∧ T * D * Tᵀ = D := by
  by_cases h : x = y
  · exact ⟨1, by simp, by simp [h], by simp⟩
  let z := x - y
  let c := 2 / (z ⬝ᵥ z)
  let P := Matrix.vecMulVec z z
  let T := 1 - c • P
  have hz : z ⬝ᵥ z ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr h)
  have hc : c * (z ⬝ᵥ z) = 2 := div_mul_cancel₀ _ hz
  have hc' : c * (z ⬝ᵥ x) = 1 := by
    have h₃ : z ⬝ᵥ z = 2 * (z ⬝ᵥ x) := by
      unfold z
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hx, hy, dotProduct_comm x y]
      ring
    rw [h₃] at hc
    linarith
  have hT : Tᵀ = T := by simp [T, P]
  have hP : P * P = (z ⬝ᵥ z) • P := by
    unfold P
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.smul_vecMulVec]
  have he : D * T = D := by
    have hDz : D *ᵥ z = 0 := by rw [show z = _ from rfl, Matrix.mulVec_sub, h₁, h₂, sub_zero]
    unfold T P
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec, hDz,
      Matrix.zero_vecMulVec, smul_zero, sub_zero]
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [hT]
    unfold T
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul c (z ⬝ᵥ z), hc, two_smul, smul_add]
    abel
  · unfold T P
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, smul_smul, hc', one_smul]
    exact sub_sub_cancel _ _
  · have ht := congrArg Matrix.transpose he
    have hD : Dᵀ = D := (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans hd.eq
    rw [Matrix.transpose_mul, hT, hD] at ht
    rw [hT, ht, he]

lemma orthogonal_basis_dot {U : Mat n} (hU : Uᵀ * U = 1) (i j : Fin n) :
    Uᵀ i ⬝ᵥ Uᵀ j = if i = j then 1 else 0 := by
  have h := congrArg (fun M => M i j) hU
  simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply, dotProduct] using h

lemma spectral_column {U : Mat n} {d : Fin n → ℝ} (hU : Uᵀ * U = 1)
    (hd : D = U * Matrix.diagonal d * Uᵀ) (i : Fin n) :
    D *ᵥ Uᵀ i = d i • Uᵀ i := by
  have h : D * U = U * Matrix.diagonal d := by
    rw [hd, Matrix.mul_assoc _ Uᵀ U, hU, Matrix.mul_one]
  ext j
  change (D * U) j i = d i * U j i
  rw [h, Matrix.mul_diagonal, mul_comm]

/-- Choose an orthogonal eigenbasis containing the specified unit vector
in the kernel, without any simplicity assumption on the eigenvalues. -/
theorem kernel_basis (hD : D.IsHermitian) (hx : x ⬝ᵥ x = 1) (hzero : D *ᵥ x = 0) :
    ∃ (U : Mat n) (i₀ : Fin n), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ i₀ = x ∧
      hD.eigenvalues i₀ = 0 ∧ D = U * Matrix.diagonal hD.eigenvalues * Uᵀ := by
  let U : Mat n := hD.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
  have hU' : U * Uᵀ = 1 := Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have hd : D = U * Matrix.diagonal hD.eigenvalues * Uᵀ := real_spectral_decomposition hD
  have hx' : Uᵀ *ᵥ x ≠ 0 := by
    intro h
    have h₁ := congrArg (Matrix.mulVec U) h
    rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec, Matrix.mulVec_zero] at h₁
    simp [h₁] at hx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx'
  have hdiag : Matrix.diagonal hD.eigenvalues *ᵥ (Uᵀ *ᵥ x) = 0 := by
    have h := congrArg (Matrix.mulVec Uᵀ) hzero
    rw [hd, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Uᵀ,
      hU, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  have he : hD.eigenvalues j = 0 := by
    have h := congrFun hdiag j
    rw [Matrix.mulVec_diagonal] at h
    exact (mul_eq_zero.mp h).resolve_right hj
  have hu : Uᵀ j ⬝ᵥ Uᵀ j = 1 := by rw [orthogonal_basis_dot hU, if_pos rfl]
  have hcol : D *ᵥ Uᵀ j = 0 := by rw [spectral_column hU hd, he, zero_smul]
  obtain ⟨T, hT, hTx, hTD⟩ := reflect_kernel hD hu hx hcol hzero
  have hT' : T * Tᵀ = 1 := mul_eq_one_comm.mp hT
  refine ⟨T * U, j, ?_, ?_, ?_, he, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, hT,
      Matrix.one_mul, hU]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU',
      Matrix.one_mul, hT']
  · exact hTx
  · conv_lhs => rw [← hTD]
    conv_lhs => lhs; rhs; rw [hd]
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

lemma spectral_posPart_trace (hD : D.IsHermitian) (j : ℕ) :
    (D⁺ ^ j).trace = ∑ i, (hD.eigenvalues i)⁺ ^ j := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc, ← cfc_pow _ _ _ (by fun_prop) hD.isSelfAdjoint,
    hD.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    unitary_conjugate_trace, Matrix.trace_diagonal]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]

lemma spectral_lower (hD : D.IsHermitian) (hlo : (-1/2 : ℝ) • (1 : Mat n) ≤ D)
    (j : Fin n) : -1/2 ≤ hD.eigenvalues j := by
  let U : Mat n := hD.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
  have hd : D = U * Matrix.diagonal hD.eigenvalues * Uᵀ := real_spectral_decomposition hD
  have h := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg (Uᵀ j)
  rw [star_trivial, Matrix.sub_mulVec, spectral_column hU hd, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    orthogonal_basis_dot hU, if_pos rfl, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  exact sub_nonneg.mp h

theorem signed_block_decomposition (hD : D.IsHermitian) (hx : x ⬝ᵥ x = 1)
    (hzero : D *ᵥ x = 0) :
    ∃ (U : Mat n) (i₀ : Fin n) (e : Fin n → ℝ),
      Uᵀ * U = 1 ∧ Uᵀ i₀ = x ∧ e i₀ = 0 ∧
      D = ∑ i, e i • Matrix.vecMulVec (Uᵀ i) (Uᵀ i) ∧
      ∑ i, |e i| = 2 * D⁺.trace - D.trace := by
  obtain ⟨U, i₀, hU, _, hv, he, hd⟩ := kernel_basis hD hx hzero
  refine ⟨U, i₀, hD.eigenvalues, hU, hv, he, hd.trans (common_covariance_sum _ _), ?_⟩
  have hp := spectral_posPart_trace hD 1
  simp only [pow_one] at hp
  rw [hp, real_spectral_trace hD, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [posPart_def]
  rcases le_total (hD.eigenvalues i) 0 with h | h
  · rw [sup_eq_right.mpr h, abs_of_nonpos h]; ring
  · rw [sup_eq_left.mpr h, abs_of_nonneg h]; ring

end KernelBasis

section ReferenceSpectral

open MeasureTheory NLAlib Real Finset SingularValueBounds
open scoped Matrix MatrixOrder

local notation "E" => EuclideanSpace ℝ
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ
variable {m n : ℕ} {v : E (Fin n)} {w : ℝ}

private lemma reference_diagonal {D U : Mat n} {i₀ : Fin n} {e : Fin n → ℝ}
    (hU : U * Uᵀ = 1) (hu : Uᵀ i₀ = v.ofLp)
    (he : e i₀ = 0) (hd : D = U * Matrix.diagonal e * Uᵀ) (m : ℕ) (w : ℝ) :
    let k := √((n:ℝ)/m)
    1 + (k*w) • Matrix.vecMulVec v.ofLp v.ofLp + k • D =
      U * Matrix.diagonal (commonParameters m n i₀ w e) * Uᵀ := by
  intro k
  let d : Fin n → ℝ := fun i => if i = i₀ then 1 else 0
  have hP : U * Matrix.diagonal d * Uᵀ = Matrix.vecMulVec v.ofLp v.ofLp := by
    rw [common_covariance_sum]
    simp [d, ite_smul, hu]
  have hc : commonParameters m n i₀ w e = 1 + (k*w) • d + k • e := by
    ext i
    by_cases h : i = i₀ <;> simp [h, d, k, commonParameters, he]
  rw [hc, ← Matrix.diagonalAlgHom_apply ℝ, map_add, map_add, map_one,
    map_smul, map_smul, Matrix.diagonalAlgHom_apply, Matrix.diagonalAlgHom_apply,
    Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, hU, hP, hd]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ}

/-- Diagonalise the reference moment with a designated column v.
The remaining eigenvalue perturbations have the precise bounds entering
the common polynomial estimates. -/
theorem reference_spectral (hn : 8000 ≤ n) (hm : 32000 ≤ m) (hnm : n ≤ m)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hw : 0 < w) (hw' : w ≤ 1) (hv : ‖v‖ = 1) :
    let k := √((n:ℝ)/m)
    let β := k*w/(1+k*w)
    let L := ∑ i, rowLoss μ (fun ω => A ω i) β v
    L ≤ 5 →
    ∃ (U : Mat n) (i₀ : Fin n) (f g : Fin n → ℝ),
      let S := univ.erase i₀
      Uᵀ * U = 1 ∧ Uᵀ i₀ = v.ofLp ∧
      referenceRow μ A (k*w) k v =
        U * Matrix.diagonal (commonParameters m n i₀ w (fun i => f i - g i)) * Uᵀ ∧
      (∀ i ∈ S, 0 ≤ f i) ∧ (∀ i ∈ S, 0 ≤ g i) ∧ (∀ i ∈ S, g i ≤ 1/2) ∧
      (∑ i ∈ S, f i) ≤ 2.01 * √L ∧ (∑ i ∈ S, f i^2) ≤ 4.2*L/n ∧
      (∑ i ∈ S, f i) - (∑ i ∈ S, g i) = (averageBlock μ A β k v).trace := by
  intro k β L hL
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm))
  have hkm : (m:ℝ) * k^2 = n := by
    rw [show k = _ from rfl, sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have hb : 0 ≤ β := by unfold β; positivity
  have ht := mul_le_of_le_one_right hk.le hw'
  have hb' : β ≤ 1/2 := by unfold β; rw [div_le_iff₀ (by positivity)]; linarith
  let D := averageBlock μ A β k v
  have hD : D.IsHermitian := averageBlock_hermitian μ A β k hv
  have hlo : (-1/2:ℝ) • (1 : Mat n) ≤ D :=
    averageBlock_lower hiso hsg (by omega) (mul_pos hk hw) ht hk' hv
  obtain ⟨hp, hs⟩ := averageBlock_bounds hiso hsg hk hv hn hm hkm hb hb' hL
  obtain ⟨U, i₀, hU, hU', hcol, he, hd⟩ :=
    kernel_basis hD (unit_dot hv) (averageBlock_mulVec μ A β k hv)
  let f (i : Fin n) := (hD.eigenvalues i)⁺
  let g (i : Fin n) := (hD.eigenvalues i)⁻
  have hfg : (fun i => f i - g i) = hD.eigenvalues :=
    funext fun i => posPart_sub_negPart _
  have hf₀ : f i₀ = 0 := by simp [f, he]
  have hg₀ : g i₀ = 0 := by simp [g, he]
  refine ⟨U, i₀, f, g, hU, hcol, ?_, fun _ _ => posPart_nonneg _,
    fun _ _ => negPart_nonneg _, ?_, ?_, ?_, ?_⟩
  · rw [hfg]
    exact reference_diagonal hU' hcol he hd m w
  · intro j _
    unfold g
    rw [negPart_def]
    exact sup_le (by linarith only [spectral_lower hD hlo j]) (by norm_num)
  · have ht' := spectral_posPart_trace hD 1
    simp only [pow_one] at ht'
    rw [sum_erase_eq_sub (mem_univ _), hf₀, sub_zero]
    exact ht'.symm.trans_le hp
  · rw [sum_erase_eq_sub (mem_univ _), hf₀, zero_pow (by decide), sub_zero]
    exact (spectral_posPart_trace hD 2).symm.trans_le hs
  · rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _),
      hf₀, hg₀, sub_zero, sub_zero, ← sum_sub_distrib]
    simpa only [show ∀ i, f i - g i = hD.eigenvalues i from congrFun hfg] using (real_spectral_trace hD).symm

end ReferenceSpectral

section ReferenceBound

open MeasureTheory ProbabilityTheory NLAlib Real Polynomial Finset
open scoped Matrix

local notation "E" => EuclideanSpace ℝ
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ

/-- The coefficient of the transverse trace depends on the radius but
is the same for every direction. -/
noncomputable def tiltCoefficient (m n : ℕ) (s y : ℝ) : ℝ :=
  let k := √((n:ℝ)/m)
  let w := y/((1-y)*k)
  alphaStar (commonRatio m n ((√m+√n+s)^2)) w - 1/4

variable {m n : ℕ} {s y : ℝ}

private lemma near_parameters (hn : 1 ≤ n) (hnm : n ≤ m) (hnear : NearRegime m n s) :
    let x := (√m+√n+s)^2
    let h := ((√m + √n)/(√m * √n))^(2/3:ℝ)
    0 < h ∧ h ≤ 0.05 ∧ h^3 = ((√m+√n)/(√m*√n))^2 ∧
    0.60*h ≤ 1 - sharpRatio m n x ∧
    ∃ ξ : ℝ, 0 ≤ ξ ∧ ξ ≤ 1.6 ∧ x = (√m + √n)^2 + √m * √n * h^2 * ξ := by
  intro x h
  obtain ⟨hs, _, _, _, _, hH, hscale, hξ⟩ := hnear
  have hm := hn.trans hnm
  have hh : 0 < h := by unfold h; positivity
  let r := edgeRatio m n s
  let z := (1-r)/(h*√r)
  obtain ⟨hr, hr', he⟩ := edgeRatio_spec hn hnm hs
  have hr₀ : 0 < √r := sqrt_pos.mpr hr
  have hzr : h*z*√r = 1-r := by unfold z; field_simp
  have hsq : √m * √n * (h*z)^2 = s * (2*(√m+√n)+s) := by
    apply mul_right_cancel₀ (show r ≠ 0 from hr.ne')
    rw [mul_assoc (√m * √n), ← sq_sqrt (show 0 ≤ r from hr.le), ← mul_pow, hzr,
      sq_sqrt (show 0 ≤ r from hr.le)]
    exact he
  refine ⟨hh, hH.le, ?_, hscale, z^2, sq_nonneg _, hξ.trans (by norm_num), ?_⟩
  · unfold h
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  · unfold x
    linarith only [hsq]

theorem tiltCoefficient_bounds (hn : 1 ≤ n) (hnm : n ≤ m)
    (hnear : NearRegime m n s) (hy : y ∈ radii m n) :
    0.66 ≤ tiltCoefficient m n s y ∧ tiltCoefficient m n s y ≤ 0.75 := by
  obtain ⟨hh, hh', hh₃, hd, ξ, hξ, hξ', he⟩ := near_parameters hn hnm hnear
  obtain ⟨_, _, hw, hw'⟩ := radii_bounds hn hnm hnear hy
  obtain ⟨_, h₁, h₂, _⟩ := common_coefficients hn hnm hh hh' hh₃ hξ hξ' he hd
    ((show (0:ℝ) ≤ 0.88 by norm_num).trans hw) hw'
  unfold tiltCoefficient
  dsimp only
  constructor <;> linarith only [h₁,h₂]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {v : E (Fin n)}
    (hn : 1 ≤ n) (hnm : n ≤ m)
    (hiso : ∀ i, IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, IsSubgaussianVector (fun ω => A ω i) 1 μ)
    (hnear : NearRegime m n s) (hy : y ∈ radii m n) (hv : ‖v‖ = 1)
    (hL : ∑ i, rowLoss μ (fun ω => A ω i) y v ≤ 5)

include hn hnm hiso hsg hnear hy hv hL

private theorem reference_data :
    let k := √((n:ℝ)/m)
    let w := y/((1-y)*k)
    let L := ∑ i, rowLoss μ (fun ω => A ω i) y v
    0 ≤ L ∧
    ∃ (U : Mat n) (i₀ : Fin n) (f g : Fin n → ℝ),
      let T := univ.erase i₀
      Uᵀ * U = 1 ∧ Uᵀ i₀ = v.ofLp ∧
      referenceRow μ A (y/(1-y)) k v =
        U * Matrix.diagonal (commonParameters m n i₀ w (fun i => f i - g i)) * Uᵀ ∧
      (∀ i ∈ T, 0 ≤ f i) ∧ (∀ i ∈ T, 0 ≤ g i) ∧ (∀ i ∈ T, g i ≤ 1/2) ∧
      (∑ i ∈ T, f i) ≤ 2.01 * √L ∧ (∑ i ∈ T, g i^2) ≤ (∑ i ∈ T, g i)/2 ∧
      (∑ i ∈ T, f i^2) ≤ 4.2*L/n ∧
      (∑ i ∈ T, f i) - (∑ i ∈ T, g i) = (averageBlock μ A y k v).trace := by
  intro k w L
  obtain ⟨hy₀,hy₁,hw,hw'⟩ := radii_bounds hn hnm hnear hy
  have hm := hn.trans hnm
  have hk : 0 < k := by unfold k; positivity
  have hye : 0 < 1 - y := by linarith
  have ht : k*w = y/(1-y) := by unfold w; field_simp
  have he : k*w/(1+k*w) = y := by rw [ht]; field_simp; ring
  have hspec := reference_spectral hnear.columns hnear.rows hnm hiso hsg
    (w := w) ((show (0:ℝ) < 0.88 by norm_num).trans_le hw) hw' hv
  dsimp only at hspec
  unfold k at he ht
  unfold w k at *
  rw [he, ht] at hspec
  obtain ⟨U,i₀,f,g,hU,hcol,hS,hf,hg,hg',hs,hs₂,htr⟩ := hspec hL
  refine ⟨sum_nonneg fun i _ => (row_loss_bounds (hiso i) (hsg i) hy₀.le hy₁.le hv).1,
    U,i₀,f,g,hU,hcol,hS,hf,hg,hg',hs,?_,hs₂,htr⟩
  rw [sum_div]
  exact sum_le_sum fun i hi => by
    linarith only [mul_le_mul_of_nonneg_right (hg' i hi) (hg i hi)]

theorem reference_gradient :
    let k := √((n:ℝ)/m)
    let h := ((√m+√n)/(√m*√n))^(2/3:ℝ)
    let x := (√m+√n+s)^2
    ∃ (U : Mat n) (i₀ : Fin n) (c : Fin n → ℝ),
      Uᵀ * U = 1 ∧ Uᵀ i₀ = v.ofLp ∧
      referenceRow μ A (y/(1-y)) k v = U * Matrix.diagonal c * Uᵀ ∧
      (∀ i, 0 ≤ c i) ∧ Above (weightedSteps univ c (X^m)) x ∧
      ∀ z ≥ x, ∀ j, k * parameterSlope univ c (X^m) z j ≤ if j = i₀ then 2.25/h else 1.2 := by
  intro k h x
  obtain ⟨hL₀, U, i₀, f, g, hU, hcol, hS, hf, hg, hg', hs, _, hs₂, _⟩ :=
    reference_data hn hnm hiso hsg hnear hy hv hL
  obtain ⟨hh, hh', hh₃, hd, ξ, hξ, hξ', he⟩ := near_parameters hn hnm hnear
  obtain ⟨_, _, hw, hw'⟩ := radii_bounds hn hnm hnear hy
  have hn' : 2 ≤ n := (by norm_num : 2 ≤ 8000).trans hnear.columns
  have hcard : (univ.erase i₀).card + 1 = n := by
    rw [card_erase_add_one (mem_univ _), card_univ, Fintype.card_fin]
  have hgrad := common_gradient hn' hnm hcard (notMem_erase i₀ univ)
    ((by norm_num : (0.85:ℝ) ≤ 0.88).trans hw) hw' hh hh' hh₃ hξ hξ' he hd
    hf hL₀ hL hs hs₂ hg hg'
  dsimp only at hgrad
  rw [insert_erase (mem_univ _)] at hgrad
  refine ⟨U, i₀, _, hU, hcol, hS, ?_, hgrad.1, fun z hz j => (hgrad.2 z hz j (mem_univ _)).2⟩
  intro i
  have hm := hn.trans hnm
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1 := sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hnm))
  unfold commonParameters
  split
  · exact add_nonneg zero_le_one (mul_nonneg hk.le ((by norm_num : (0:ℝ) ≤ 0.88).trans hw))
  · rename_i hi
    have hi' := mem_erase.mpr ⟨hi,mem_univ i⟩
    change 0 ≤ 1 + k * (f i - g i)
    linarith only [mul_nonneg hk.le (hf i hi'), mul_le_of_le_one_left (hg i hi') hk', hg' i hi']

/-- The common reference polynomial stays positive on the full ray.
At x, its logarithmic lower bound pays for the trace-dependent part of
the tilted exponent. -/
theorem reference_bound :
    let x := (√m+√n+s)^2
    let k := √((n:ℝ)/m)
    let h := ((√m+√n)/(√m*√n))^(2/3:ℝ)
    let d := tiltCoefficient m n s y
    let q := (evolve m (X^n)).eval x
    let B := 1 - y/((1-y)*k) * sharpRatio m n x
    let L := ∑ i, rowLoss μ (fun ω => A ω i) y v
    let P := mixedPoly 0 ((1 + delta (referenceRow μ A (y/(1-y)) k v))^m)
    Above P x ∧ exp (L - tiltExponent h d L (averageBlock μ A y k v).trace) * (q*B) ≤
      exp (-0.02 - 0.055*L) * P.eval x := by
  intro x k h d q B L P
  let w := y/((1-y)*k)
  let α := alphaStar (commonRatio m n x) w
  let T := (averageBlock μ A y k v).trace
  obtain ⟨hL₀, U, i₀, f, g, hU, _, hS, hf, hg, hg', hs, hg₂, hs₂, htr⟩ :=
    reference_data hn hnm hiso hsg hnear hy hv hL
  obtain ⟨hh, hh', hh₃, hd, ξ, hξ, hξ', he⟩ := near_parameters hn hnm hnear
  obtain ⟨_, _, hw, hw'⟩ := radii_bounds hn hnm hnear hy
  have hm := hn.trans hnm
  have hn' : 2 ≤ n := (by norm_num : 2 ≤ 8000).trans hnear.columns
  have hw₀ : 0 ≤ w := (by norm_num : (0:ℝ) ≤ 0.88).trans hw
  have hx : (√m+√n)^2 ≤ x :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hnear.positive.le) 2
  have hq : 0 < q := (evolve_X_pow_bounds hn hnm le_rfl hx).1
  have hB : 0 < B := lt_of_lt_of_le ((show 0 < 0.60*h by positivity).trans_le hd)
    (sub_le_sub_left (mul_le_of_le_one_left (sharpRatio_bounds hnm hx).1 hw') _)
  have hb := mixed_common_bound hn' hnm hU hw₀ hw' hh hh' hh₃ hξ hξ' he hd
    hL₀ hL hf hg hg' hs hs₂
  dsimp only at hb
  rw [← hS] at hb
  obtain ⟨hpos,hlog⟩ := hb
  refine ⟨hpos, ?_⟩
  have hT : -3 ≤ T := by
    unfold T
    rw [averageBlock_trace μ A y k hv, le_div_iff₀ (by positivity)]
    have ht := sum_le_sum (s := univ) fun i _ =>
      (show (-3:ℝ) ≤ clippedTrace μ (fun ω => A ω i) y k v from le_max_right _ _)
    simpa [sum_const, nsmul_eq_mul, mul_comm] using ht
  let f₀ := ∑ i ∈ univ.erase i₀, f i
  let g₀ := ∑ i ∈ univ.erase i₀, g i
  change f₀ - g₀ = T at htr
  change f₀ ≤ 2.01 * √L at hs
  change (∑ i ∈ univ.erase i₀, g i ^ 2) ≤ g₀/2 at hg₂
  change -α*(f₀ - g₀) - (∑ i ∈ univ.erase i₀, g i^2)/2 -
    h^2*(4.42*L + 0.84*g₀^2) ≤ log (P.eval x / (q*B)) at hlog
  rw [htr] at hlog
  have hg₀ : 0 ≤ g₀ := sum_nonneg hg
  have hg₁ : g₀ ≤ 3+2.01*√L := by linarith only [hT,hs,htr]
  have hps : 0 < P.eval x := hpos.pos
  rw [← le_div_iff₀ (mul_pos hq hB), mul_div_assoc,
    ← exp_log (div_pos hps (mul_pos hq hB)), ← exp_add, exp_le_exp]
  change L - tiltExponent h (α-1/4) L T ≤ _
  unfold tiltExponent
  linarith only [hlog, htr, hs, hg₂, mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg₀ hg₁ 2) (sq_nonneg h)]

end ReferenceBound

end SubGaussian.UpperTails
