import SingularValueBounds.GeneralUpper.MomTransfer

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def spectralTop (x : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

omit [DecidableEq ι] in
lemma spectralTop_coord {x : ι → ℝ} (i : ι) : x i ≤ spectralTop x :=
  Finset.le_sup' x (Finset.mem_univ i)

omit [DecidableEq ι] in
lemma spectralTop_exists (x : ι → ℝ) : ∃ i, spectralTop x = x i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty x
  exact ⟨i, hi⟩

omit [DecidableEq ι] in
lemma spectralTop_bounds {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i, x i^2 = 1) :
    0 ≤ spectralTop x ∧ spectralTop x ≤ 1 := by
  obtain ⟨i, hi⟩ := spectralTop_exists x
  rw [hi]
  exact ⟨hx i,normalized_upper_coordinate_le_one hx h2 i⟩

omit [Nonempty ι] in
lemma spectralTail_squares {x : ι → ℝ} (h2 : ∑ i, x i^2 = 1) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, x j^2) = 1-x i^2 := by
  have h := Finset.sum_erase_add (Finset.univ : Finset ι) (fun j => x j^2) (Finset.mem_univ i)
  rw [h2] at h
  linarith

omit [Nonempty ι] in
lemma spectralTail_coord {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i, x i^2 = 1)
    {i j : ι} (hji : j ≠ i) {r k : ℝ} (hk : 0 ≤ k) (hki : k ≤ x i)
    (hr : 0 ≤ r) (hr2 : 1-k^2 ≤ r^2) : x j ≤ r := by
  have h := Finset.single_le_sum (s := Finset.univ.erase i) (fun j _ => sq_nonneg (x j))
    (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
  rw [spectralTail_squares h2] at h
  apply (sq_le_sq₀ (hx j) hr).mp
  linarith only [h,hr2,pow_le_pow_left₀ hk hki 2]

lemma spectral_eta_cap {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i, x i^2=1)
    {z : ℝ} (hxz : ∀ i, x i^2 ≤ z) :
    (∑ i, x i^4) ≤ z^2+(1-z)^2 := by
  obtain ⟨t, ht⟩ := spectralTop_exists x
  by_cases hhalf : x t^2 ≤ 1/2
  · have hpoint (i : ι) : x i^2 ≤ 1/2 := by
      have hi := spectralTop_coord (x := x) i
      rw [ht] at hi
      exact (pow_le_pow_left₀ (hx i) hi 2).trans hhalf
    calc
      (∑ i, x i^4) ≤ ∑ i, (1/2:ℝ)*x i^2 := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith only [mul_le_mul_of_nonneg_right (hpoint i) (sq_nonneg (x i))]
      _ = 1/2 := by rw [← Finset.mul_sum,h2,mul_one]
      _ ≤ z^2+(1-z)^2 := by nlinarith [sq_nonneg (z-1/2)]
  · have hh := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.erase t)
      (f := fun i => x i^2) (fun i _ => sq_nonneg _)
    rw [spectralTail_squares h2] at hh
    have h := Finset.sum_erase_add (Finset.univ : Finset ι) (fun i => x i^4) (Finset.mem_univ t)
    simp only [← pow_mul, show 2*2=4 by decide] at hh
    have hd : 0 ≤ (z-x t^2)*(2*(z+x t^2)-2) :=
      mul_nonneg (sub_nonneg.mpr (hxz t)) (by linarith only [hxz t, le_of_not_ge hhalf])
    nlinarith only [hh,h,hd]

private lemma mass_phi_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ 1-(max (1-4*a) 0)^2 := by
  have hmax : max (1-4*a) 0 ≤ 1 := max_le (by linarith) zero_le_one
  nlinarith only [pow_le_pow_left₀ (le_max_right (1-4*a) 0) hmax 2]

private lemma mass_phi_coord {a l : ℝ} (ha : 0 ≤ a) (hal : a ≤ l) (hl : 1/4 ≤ l) :
    a ≤ l*(1-(max (1-4*a) 0)^2) := by
  by_cases h : 1-4*a ≤ 0
  · rw [max_eq_right h]; simpa using hal
  · rw [max_eq_left (by linarith)]
    have h0 : 4*a ≤ 1-(1-4*a)^2 := by
      nlinarith only [mul_nonneg ha (show 0 ≤ 1-4*a by linarith)]
    have hh := mul_le_mul_of_nonneg_left h0 (show 0 ≤ l by linarith)
    nlinarith only [hh,mul_le_mul_of_nonneg_right hl ha]

omit [DecidableEq ι] [Nonempty ι] in
lemma mass_spectral_caps {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {l m : ℝ} (hl : 1/4 ≤ l) (hxl : ∀ i, x i ≤ l) (hm : mass x ≤ m) :
    normalizedUpperMean x ≤ m*l ∧ (∑ i, x i^4) ≤ m*l^2 := by
  have hcube : normalizedUpperMean x ≤ l*mass x := by
    unfold normalizedUpperMean mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_le_mul_of_nonneg_right (mass_phi_coord (hx i) (hxl i) hl) (sq_nonneg (x i))]
  have hfour : (∑ i, x i^4) ≤ l^2*mass x := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right (mass_phi_coord (hx i) (hxl i) hl) (pow_nonneg (hx i) 2)
    have h' := mul_le_mul_of_nonneg_right h (hx i)
    have h'' := mul_le_mul_of_nonneg_left (hxl i)
      (show 0 ≤ l*(1-(max (1-4*x i) 0)^2)*(x i)^2 from
        mul_nonneg (mul_nonneg (by linarith) (mass_phi_nonneg (hx i))) (sq_nonneg _))
    nlinarith only [h',h'']
  exact ⟨(hcube.trans (mul_le_mul_of_nonneg_left hm (by linarith))).trans_eq (mul_comm _ _),
    (hfour.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg l))).trans_eq (mul_comm _ _)⟩

omit [DecidableEq ι] in
lemma mass_spectralTop_sq {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {m : ℝ} (hm0 : 1/16 ≤ m) (hm : mass x ≤ m) : spectralTop x ^2 ≤ m := by
  obtain ⟨i, he⟩ := spectralTop_exists x
  rw [he]
  by_cases hi : 1/4 ≤ x i
  · calc
      x i^2 = x i^2*(1-(max (1-4*x i) 0)^2) := by rw [max_eq_right (by linarith)]; ring
      _ ≤ mass x := Finset.single_le_sum (fun j _ =>
        mul_nonneg (sq_nonneg _) (mass_phi_nonneg (hx j))) (Finset.mem_univ i)
      _ ≤ m := hm
  · exact (pow_le_pow_left₀ (hx i) (by linarith : x i ≤ 1/4) 2).trans (by linarith)

end
end SingularValueBounds.KL.GeneralUpper
