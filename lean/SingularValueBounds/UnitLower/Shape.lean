import SingularValueBounds.Lower.Normalization

/-! # The spectral shape of the lower barrier -/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p β : ι → ℝ}

/-- The scalar spectral data needed in the two moment estimates.
Here `x²` is the fourth power sum and `L` the squared Frobenius norm
of the compression. -/
structure Shape (s x u L b : ℝ) : Prop where
  hs : 1 ≤ s
  hx : 0 ≤ x
  hu : 0 ≤ u
  hb : 0 ≤ b
  hsu : 1 ≤ s*u
  hux : u ≤ x
  hL : L = 1 - 2*x^2 + u^2
  hL₀ : b^2 ≤ L
  hbx : 4*b^2 ≤ 1+2*x^2
  hsx : 2*(1-x^2) ≤ (s^2-1)^2

structure Normalized (p : ι → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  norm : ∑ i, p i ^ 2 = 1

structure Compression (p β : ι → ℝ) (O : Matrix.unitaryGroup ι ℝ) (b : ℝ)
    : Prop extends Normalized p where
  spec : compressionMatrix p p = O.val * diagonal β * star O.val
  nonneg : ∀ i, 0 ≤ β i
  le : ∀ i, β i ≤ b
  attains : ∃ i, β i = b

namespace Normalized

omit [DecidableEq ι] in
theorem sum_one (h : Normalized p) : ∑ i, p i * p i = 1 := by
  simpa only [← sq] using h.norm

omit [DecidableEq ι] in
theorem sum_ge (h : Normalized p) : 1 ≤ ∑ i, p i := by
  have hp := sum_sq_le_sq_sum_of_nonneg (s := univ) (fun i _ => (h.pos i).le)
  rw [h.norm] at hp
  nlinarith [sum_nonneg (s := univ) (fun i _ => (h.pos i).le)]

omit [DecidableEq ι] in
theorem third_lower (h : Normalized p) : 1 ≤ (∑ i, p i) * ∑ i, p i ^ 3 := by
  let s := ∑ i, p i
  have hs : 0 < s := zero_lt_one.trans_le h.sum_ge
  have hpos : 0 ≤ ∑ i, (s^2*p i^3 - 2*s*p i^2 + p i) := by
    refine sum_nonneg fun i _ => ?_
    linarith only [mul_nonneg (h.pos i).le (sq_nonneg (s*p i-1))]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h.norm] at hpos
  apply le_of_mul_le_mul_left _ hs
  change 0 ≤ s^2*(∑ i, p i^3)-2*s*1+s at hpos
  change s * 1 ≤ s * (s * _)
  linarith

omit [DecidableEq ι] in
theorem third_upper (h : Normalized p) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x^2 = ∑ i, p i ^ 4) : (∑ i, p i ^ 3) ≤ x := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ p (fun i => p i ^ 2)
  simp only [← pow_mul, ← pow_succ', h.norm, one_mul] at hcs
  exact le_of_sq_le_sq (hcs.trans_eq hx'.symm) hx

omit [DecidableEq ι] in
theorem fifth_lower (h : Normalized p) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x^2 = ∑ i, p i ^ 4) : x^3 ≤ ∑ i, p i ^ 5 := by
  have hpos : 0 ≤ ∑ i, (p i^5 - 2*x*p i^4 + x^2*p i^3) := by
    refine sum_nonneg fun i _ => ?_
    linarith only [mul_nonneg (pow_nonneg (h.pos i).le 3) (sq_nonneg (p i-x))]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← hx'] at hpos
  linarith only [hpos, mul_le_mul_of_nonneg_left (h.third_upper hx hx') (sq_nonneg x)]

theorem fourth_lower (h : Normalized p) :
    2*(1 - ∑ i, p i ^ 4) ≤ ((∑ i, p i)^2-1)^2 := by
  let s := ∑ i, p i
  have hs (i : ι) : 1-p i^2 ≤ (s-p i)^2 := by
    have hsum : ∑ j ∈ univ.erase i, p j ^ 2 = 1-p i^2 := by
      rw [sum_erase_eq_sub (mem_univ _), h.norm]
    rw [← hsum, show s-p i = ∑ j ∈ univ.erase i, p j from
      (sum_erase_eq_sub (mem_univ _)).symm]
    exact sum_sq_le_sq_sum_of_nonneg fun j _ => (h.pos j).le
  have hi (i : ι) : 2*(p i^2-p i^4) ≤ (s^2-1)*(s*p i-p i^2) := by
    have hp : 0 ≤ s*p i-p i^2 := by
      have hi := single_le_sum (f := p) (fun j _ => (h.pos j).le) (mem_univ i)
      nlinarith only [mul_le_mul_of_nonneg_right hi (h.pos i).le]
    have hr : 2*(s*p i-p i^2) ≤ s^2-1 := by linarith only [hs i]
    linarith only [mul_le_mul_of_nonneg_left (hs i) (sq_nonneg (p i)),
      mul_le_mul_of_nonneg_right hr hp]
  have ht := sum_le_sum (s := univ) fun i _ => hi i
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, h.norm] at ht
  unfold s at ht
  linarith only [ht]

omit [DecidableEq ι] in
theorem fourth_upper (h : Normalized p) {w : ℝ} (hw : ∀ i, p i ≤ w) :
    ∑ i, p i^4 ≤ w^2 := by
  calc
    _ ≤ ∑ i, w^2*p i^2 := by
      apply sum_le_sum
      intro i _
      rw [show p i ^ 4 = p i^2 * p i^2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.pos i).le (hw i) 2) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, h.norm, mul_one]

/-- Cauchy–Schwarz on a repeated largest coordinate, with fixed trace. -/
theorem repeated (h : Normalized p) {w : ℝ}
    (I : Finset ι) (hI : 0 < I.card) (he : ∀ i ∈ I, p i = w) (r : ℝ) :
    (I.card : ℝ)*w^2 ≤ 1 ∧
      (2*w+r*(∑ i, p i))^2 ≤ Fintype.card ι * r^2 + 4*r + 4/I.card := by
  have hc : 0 < (I.card : ℝ) := by exact_mod_cast hI
  have hs (a : ℝ) : ∑ i, (if i ∈ I then a else 0) = (I.card : ℝ)*a := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  constructor
  · rw [← hs]
    refine (sum_le_sum fun i _ => ?_).trans_eq h.norm
    split
    · rw [he _ ‹_›]
    · exact sq_nonneg _
  let t := 2/(I.card : ℝ)
  let f := fun i => r + if i ∈ I then t else 0
  have hcs := sum_mul_sq_le_sq_mul_sq univ f p
  have hf (i : ι) : f i * p i = r*p i + if i ∈ I then t*w else 0 := by
    by_cases hi : i ∈ I <;> simp [hi, f, add_mul, he]
  have hf' (i : ι) : f i ^ 2 = r^2 + if i ∈ I then 2*r*t+t^2 else 0 := by
    by_cases hi : i ∈ I <;> simp [hi, f]; ring
  simp_rw [hf, hf', sum_add_distrib, ← mul_sum, hs, h.norm, mul_one, sum_const, card_univ,
    nsmul_eq_mul] at hcs
  unfold t at hcs
  field_simp at hcs ⊢
  linarith

end Normalized
end SubGaussian.UnitLower
