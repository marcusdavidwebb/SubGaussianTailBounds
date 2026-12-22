import SingularValueBounds.UnitLower.Spectrum
import SingularValueBounds.KL.Upper.ComparisonNorms

/-! Real-variable spectral restrictions for the general lower barrier. -/

open Finset Matrix
open scoped BigOperators Matrix

namespace SubGaussian.UnitLower

noncomputable section

set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p β : ι → ℝ}
  {O : Matrix.unitaryGroup ι ℝ} {b : ℝ}

namespace Normalized

omit [DecidableEq ι] in
theorem power_four_pos [Nonempty ι] (h : Normalized p) : 0 < ∑ i,p i^4 :=
  Finset.sum_pos (fun i _ => pow_pos (h.pos i) _) Finset.univ_nonempty

omit [DecidableEq ι] in
theorem power_three_pos [Nonempty ι] (h : Normalized p) : 0 < ∑ i,p i^3 :=
  Finset.sum_pos (fun i _ => pow_pos (h.pos i) _) Finset.univ_nonempty

omit [DecidableEq ι] in
theorem power_four_le_one (h : Normalized p) : ∑ i,p i^4 ≤ 1 := by
  simpa only [one_pow] using h.fourth_upper (fun i =>
    SingularValueBounds.KL.normalized_upper_coordinate_le_one (fun j => (h.pos j).le) h.norm i)

omit [DecidableEq ι] in
theorem cubic_fourth_comparison [Nonempty ι] (h : Normalized p) :
    (∑ i,p i^3)^2 ≤ (∑ i,p i^4) ∧ (∑ i,p i^4)^3 ≤ (∑ i,p i^3)^4 := by
  let m := ∑ i,p i^3
  let a := ∑ i,p i^4
  have hm : 0 ≤ m := h.power_three_pos.le
  have ha : 0 ≤ a := h.power_four_pos.le
  have hm' := h.third_upper (Real.sqrt_nonneg a) (Real.sq_sqrt ha)
  constructor
  · exact (pow_le_pow_left₀ hm hm' 2).trans_eq (Real.sq_sqrt ha)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  let w := p i
  have hw : 0 ≤ w := (h.pos i).le
  have ham : a≤w*m := by
    unfold a m
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    nlinarith only [mul_le_mul_of_nonneg_right (hi j hj) (pow_nonneg (h.pos j).le 3)]
  have hwm : w^3≤m := Finset.single_le_sum
    (fun j _ => pow_nonneg (h.pos j).le 3) (Finset.mem_univ i)
  calc
    a^3 ≤ (w*m)^3 := pow_le_pow_left₀ ha ham 3
    _ = w^3*m^3 := mul_pow _ _ _
    _ ≤ m*m^3 := mul_le_mul_of_nonneg_right hwm (pow_nonneg hm 3)
    _ = m^4 := by ring

omit [DecidableEq ι] in
theorem fourth_le_cube_rpow [Nonempty ι] (h : Normalized p) :
    (∑ i,p i^4) ≤ (∑ i,p i^3)^(4/3:ℝ) := by
  let a := ∑ i,p i^4
  let m := ∑ i,p i^3
  have ha : 0 ≤ a := h.power_four_pos.le
  have hm : 0 ≤ m := h.power_three_pos.le
  have hh : a^3≤m^4 := h.cubic_fourth_comparison.2
  have ht := Real.rpow_le_rpow (pow_nonneg ha 3) hh (by norm_num : 0 ≤ (3:ℝ)⁻¹)
  have he : (a^3)^((3:ℝ)⁻¹)=a := by
    simpa only [Nat.cast_ofNat] using (Real.pow_rpow_inv_natCast ha (by decide : (3:ℕ)≠0))
  have hf : (m^4)^((3:ℝ)⁻¹)=m^(4/3:ℝ) := by
    simpa only [Nat.cast_ofNat,div_eq_mul_inv] using
      (Real.rpow_natCast_mul hm 4 ((3:ℝ)⁻¹)).symm
  rwa [he,hf] at ht

omit [DecidableEq ι] in
theorem spectral_variance [Nonempty ι] (h : Normalized p) :
    let m := ∑ i,p i^3
    let a := ∑ i,p i^4
    0 ≤ a-m^2 ∧ a-m^2 ≤ 4/27 := by
  intro m a
  have ha0 : 0 ≤ a := h.power_four_pos.le
  have ha1 : a ≤ 1 := h.power_four_le_one
  have hc := h.cubic_fourth_comparison
  refine ⟨sub_nonneg.mpr hc.1,?_⟩
  let r := Real.sqrt a
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2=a := Real.sq_sqrt ha0
  have hm : r^3≤m^2 := by
    apply (sq_le_sq₀ (pow_nonneg hr0 3) (sq_nonneg m)).mp
    rw [← pow_mul r, mul_comm 3, pow_mul, hr2,← pow_mul]
    exact hc.2
  have hfactor := mul_nonneg (sq_nonneg (r-2/3)) (show 0≤r+1/3 by positivity)
  nlinarith only [hm,hr2,hfactor]

omit [DecidableEq ι] in
theorem trace_le_projection [Nonempty ι] (h : Normalized p) :
    let m := ∑ i,p i^3
    let a := ∑ i,p i^4
    (∑ i,p i) ≤ m/a + Real.sqrt (Fintype.card ι) * Real.sqrt ((a-m^2)/a) := by
  intro m a
  have ha : 0 < a := h.power_four_pos
  have hv : 0 ≤ a-m^2 := h.spectral_variance.1
  let z := fun i => p i-(m/a)*p i^2
  have hsum : (∑ i,z i) = (∑ i,p i)-m/a := by
    simp only [z,Finset.sum_sub_distrib,← Finset.mul_sum,h.norm,mul_one]
  have hsq : (∑ i,z i^2) = (a-m^2)/a := by
    have he i : z i^2=p i^2-2*(m/a)*p i^3+(m/a)^2*p i^4 := by unfold z; ring
    simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,h.norm]
    change 1-2*(m/a)*m+(m/a)^2*a = (a-m^2)/a
    field_simp
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (fun _ : ι => (1:ℝ)) z
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hsq] at hcs
  have hN0 : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_nonneg _
  have hR0 : 0 ≤ (a-m^2)/a := div_nonneg hv ha.le
  have hh : (∑ i,z i)^2 ≤
      (Real.sqrt (Fintype.card ι) * Real.sqrt ((a-m^2)/a))^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hR0]
    exact hcs
  have hfinal := le_of_sq_le_sq hh (mul_nonneg hN0 (Real.sqrt_nonneg _))
  linarith only [hsum,hfinal]

omit [DecidableEq ι] in
theorem cube_coordinate_lower (h : Normalized p) (i : ι) :
    p i^3 ≤ ∑ j,p j^3 :=
  Finset.single_le_sum (fun j _ => pow_nonneg (h.pos j).le _) (Finset.mem_univ i)

theorem cube_coordinate_upper (h : Normalized p) (i : ι) :
    (∑ j,p j^3) ≤ p i^3+Real.sqrt (1-p i^2)^3 :=
  SingularValueBounds.KL.normalized_upper_mean_le_complement
    (fun j => (h.pos j).le) h.norm i

end Normalized

namespace Compression

theorem top_square_le_half (h : Compression p β O b) : b^2 ≤ 1/2 := by
  rcases h.b_nonneg.eq_or_lt with hb|hb
  · rw [← hb]
    norm_num
  obtain ⟨v,hv,hp,he⟩ := h.rayleigh hb
  have hB (i : ι) : p i^2 ≤ 1-v i^2 := by
    have hE (j : ι) : (p i*p j+v i*v j)^2=
        p i^2*p j^2+(2*p i*v i)*(p j*v j)+v i^2*v j^2 := by ring
    have ht := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => (p i*p j+v i*v j)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    simp_rw [hE,Finset.sum_add_distrib,← Finset.mul_sum,hp,hv,h.norm] at ht
    nlinarith only [ht,sq_nonneg (p i^2+v i^2-1)]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) p (fun i => v i^2)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (fun i => p i*v i) v
  simp only [he,h.norm,← pow_mul,show 2*2=4 by decide,one_mul] at h1
  simp only [mul_pow,hv,mul_one,mul_assoc,← sq,he] at h2
  have h3 : (∑ i,p i^2*v i^2) ≤ 1-(∑ i,v i^4) := by
    calc
      _ ≤ ∑ i, (1-v i^2)*v i^2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _))
      _ = _ := by
        simp_rw [sub_mul,one_mul,← pow_add,show 2+2=4 by decide]
        rw [Finset.sum_sub_distrib,hv]
  linarith only [h1,h2,h3]

theorem top_square_le_quartic (h : Compression p β O b) :
    b^2 ≤ 1/4 + (∑ i,p i^4)/2 := by
  rcases h.b_nonneg.eq_or_lt with hb | hb
  · rw [← hb,zero_pow (by decide : 2≠0)]
    positivity
  obtain ⟨v,hv,hp,he⟩ := h.rayleigh hb
  have hh := h.toNormalized.rayleigh hv hp
  rw [he] at hh
  linarith only [hh]

theorem top_square_le_trace (h : Compression p β O b) :
    b^2 ≤ 1-(∑ i,p i^4)-((∑ i,p i^4)-(∑ i,p i^3)^2) := by
  obtain ⟨i,hi⟩ := h.attains
  have hh := Finset.single_le_sum (s := Finset.univ) (fun j _ => sq_nonneg (β j)) (Finset.mem_univ i)
  rw [hi,h.squared] at hh
  linarith only [hh]

end Compression

end
end SubGaussian.UnitLower
