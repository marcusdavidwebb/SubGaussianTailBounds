import SingularValueBounds.Lower.EarlyIntegral
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Intervals

/-! # The two accumulated savings from the first n rows -/

open Finset Real
namespace SubGaussian.UnitLower
noncomputable section
set_option maxHeartbeats 1200000

variable {n m : ℕ} {η L v : ℝ}

theorem early_sum (hn : 0 < n) (hη : 1/√n ≤ η) (hη1 : η ≤ 0.45) (hL : L ≤ 1) :
    n * (earlyIntegral η L / √n) ≤ ∑ i ∈ range n, earlyGain n (n-i) L := by
  let ν := 1/√n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hν : 0 < ν := by unfold ν; positivity
  have hν2 : (n:ℝ)*ν^2 = 1 := by
    rw [show ν = 1/√n from rfl, div_pow, Real.sq_sqrt hn'.le]
    field_simp
  have hη0 := hν.trans_le hη
  by_cases h : 2*η < L
  · have hW := gainWidth_mem hη0 h hL
    let g (w : ℝ) := 1-4*η^2/gainQuadratic η L w
    have hpos := fun w (hw : w ∈ Set.Icc 0 (gainWidth η L)) =>
      gainQuadratic_pos hη0 hη1 h hL hw
    have hg : ContinuousOn g (Set.Icc 0 (gainWidth η L)) :=
      continuousOn_const.sub (continuousOn_const.div
        (by unfold gainQuadratic; fun_prop) fun w hw => (hpos w hw).ne')
    have h1 (w) (hw : w ∈ Set.Icc 0 (gainWidth η L)) : g w ≤ 1 :=
      sub_le_self _ (div_nonneg (by positivity) (hpos w hw).le)
    have hc := integrated_count n (fun i => earlyGain n (n-i) L / ν)
      hW.1 (fun i _ => div_nonneg (gain_nonneg _ _ _) hν.le) hg h1
      (fun w hw i hi => gain_of_count hν hν2 hη hη1 ⟨hw.1,hw.2.trans hW.2⟩ (hpos w hw) hi)
    rw [← sum_div, le_div_iff₀ hν] at hc
    rw [earlyIntegral_eq hη0 hη1 h hL, ← mul_div_assoc, div_eq_mul_one_div]
    exact hc
  · rw [earlyIntegral, if_neg h, zero_div, mul_zero]
    exact sum_nonneg fun i _ => gain_nonneg _ _ _

def multiplicityAt (n i : ℕ) := max 1 (n-i)

theorem gain_sum (hn : 0 < n) (hnm : n ≤ m) (hη : 1/√n ≤ η)
    (hη1 : η ≤ 0.45) (hL : L ≤ 1) :
    n * (earlyIntegral η L / √n) ≤ ∑ i ∈ range m, earlyGain n (multiplicityAt n i) L := by
  apply (early_sum hn hη hη1 hL).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hnm)
    (fun _ _ _ => gain_nonneg _ _ _))
  exact le_of_eq (sum_congr rfl fun i hi => by
    rw [multiplicityAt, max_eq_right (Nat.sub_pos_of_lt (mem_range.mp hi))])

lemma harmonic_reverse (n : ℕ) :
    ∑ i ∈ range n, 2 / (multiplicityAt n i : ℝ) ≤ 2 * (1+log n) := by
  calc
    _ = 2 * (harmonic n : ℝ) := by
      rw [harmonic, Rat.cast_sum, mul_sum, ← sum_range_reflect
        (fun i => 2 * (((((i+1:ℕ):ℚ)⁻¹:ℚ):ℝ))) n]
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [multiplicityAt, max_eq_right (Nat.sub_pos_of_lt h)]
      simp only [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
      congr 3
      omega
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by norm_num)

theorem multiplicity_sum (hn : 0 < n) (hnm : n ≤ m) (v : ℝ) :
    n * max 0 (v-2*((1+log n)/n)) ≤
      ∑ i ∈ range m, max 0 (v-2 / (multiplicityAt n i : ℝ)) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hnm)
    (fun _ _ _ => le_max_left _ _))
  rw [mul_max_of_nonneg _ _ hn0.le, mul_zero]
  refine max_le (sum_nonneg fun _ _ => le_max_left _ _) ?_
  have h : n * (v-2*((1+log n)/n)) = (n:ℝ)*v-2*(1+log n) := by field_simp
  rw [h]
  calc
    _ ≤ (n:ℝ)*v - (∑ i ∈ range n, 2 / (multiplicityAt n i : ℝ)) :=
      sub_le_sub_left (harmonic_reverse n) _
    _ = ∑ i ∈ range n, (v-2 / (multiplicityAt n i : ℝ)) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun _ _ => le_max_right _ _

def rowDenominator (n i : ℕ) (ε ℓ L v : ℝ) :=
  1+v*ℓ+ℓ^2/4-ℓ*max 0 (v-2/(multiplicityAt n i : ℝ))-
    ε/(1+ε)*earlyGain n (multiplicityAt n i) L/(1+ℓ/2)^2

def meanDenominator (m n : ℕ) (ε ℓ L η v : ℝ) :=
  1+v*ℓ+ℓ^2/4-(n:ℝ)/m * (ℓ * max 0 (v-2*((1+log n)/n)) +
    ε/(1+ε) * (earlyIntegral η L / √n) / (1+ℓ/2)^2)

theorem denominator_sum (hn : 0 < n) (hnm : n ≤ m) (hη : 1/√n ≤ η)
    (hη1 : η ≤ 0.45) (hL : L ≤ 1) {ε ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) (v : ℝ) :
    ∑ i ∈ range m, rowDenominator n i ε ℓ L v ≤ (m:ℝ)*meanDenominator m n ε ℓ L η v := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (hn.trans_le hnm)
  have h₁ := mul_le_mul_of_nonneg_left (multiplicity_sum hn hnm v) hℓ.le
  have h₂ := mul_le_mul_of_nonneg_left (gain_sum hn hnm hη hη1 hL)
    (show 0 ≤ ε/(1+ε)/(1+ℓ/2)^2 by positivity)
  unfold rowDenominator meanDenominator
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, ← sum_div, ← mul_sum, mul_sub (m:ℝ), ← mul_assoc (m:ℝ) ((n:ℝ)/m),
    mul_div_cancel₀ _ hm.ne']
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end
end SubGaussian.UnitLower
