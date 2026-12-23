import SingularValueBounds.LowerSupport.Interpolation

/-! Summation and interpolation of the certified affine supports. -/
open Real Set
namespace SingularValueBounds.LowerSupport
open KL KL.GeneralUpper

private lemma affine_cost {a b m w u v h k H d f g : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) (hm : u*a+v*b=m)
    (hh : h ≤ H) (hk : k ≤ H)
    (hh' : h+(f-g+w*(b-a))*(b-a)/4 ≤ H)
    (hk' : k+(f-g+w*(b-a))*(b-a)/4 ≤ H) :
    u*(h+w*a^2+f*(m-a)-w*d) + v*(k+w*b^2+g*(m-b)-w*d) ≤ H-w*(d-m^2) := by
  let R := (f-g+w*(b-a))*(b-a)
  have he1 : u*(h+w*a^2+f*(m-a)-w*d) + v*(k+w*b^2+g*(m-b)-w*d) =
      u*h + v*k + u*v*R - w*(d-m^2) := by
    unfold R
    linear_combination (u*f*a+v*g*b-w*(u*a^2+v*b^2+d))*hs +
      (w*(u*a+v*b+m)-u*f-v*g)*hm
  rw [he1]
  refine sub_le_sub ?_ le_rfl
  rcases le_total R 0 with hR|hR
  · linarith only [mul_le_mul_of_nonneg_left hh hu, mul_le_mul_of_nonneg_left hk hv,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hv) hR, congrArg (fun z => z*H) hs]
  have h4 : u*v ≤ 1/4 := by nlinarith only [sq_nonneg (u-v),congrArg (fun z => z^2) hs]
  change h+R/4 ≤ H at hh'
  change k+R/4 ≤ H at hk'
  linarith only [mul_le_mul_of_nonneg_left hh' hu, mul_le_mul_of_nonneg_left hk' hv,
    mul_le_mul_of_nonneg_right h4 hR, congrArg (fun z => z*(H-R/4)) hs]

variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {r : Support}

private lemma sum_endpoint (h₂ : ∑ i, x i^2=1) {m H s : ℝ}
    (hh : ∀ i, Pointwise r m (x i) H s) :
    (∑ i, contribution r m (x i)) ≤ H+(dec r.w).val*m^2+s*(normalizedUpperMean x-m) -
      (dec r.w).val*(∑ i, x i^4) := by
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hh i).2.2)
  have he (i : ι) : x i^2*(H+(dec r.w).val*m^2+s*(x i-m)) =
      (H+(dec r.w).val*m^2-s*m)*x i^2 + s*x i^3 := by ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, h₂] at ht
  unfold normalizedUpperMean
  linarith only [ht]

private lemma sum_contribution (x : ι → ℝ) (h : r.d = 0 ∨ r.ν = 0) :
    (∑ i, contribution r (normalizedUpperMean x) (x i)) =
      J x (dec r.θ).val (dec r.ν).val +
        (if r.d = 0 then 0 else prior x (dec r.θ).val (dec r.d).val) := by
  simp only [contribution,J,prior,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  by_cases hd : r.d = 0
  · simp only [if_pos hd,Finset.sum_const_zero]
  · rw [h.resolve_left hd]
    simp only [if_neg hd,dec_val,Nat.cast_zero,zero_div]

set_option maxHeartbeats 1400000 in
theorem Witness.sound {e : Witness} (h : e.check r = true) : r.Valid := by
  intro n hn x hx h₂ hlo hhi
  let m := normalizedUpperMean x
  let a := (dec r.m0).val
  let b := (dec r.m1).val
  have hm : m ∈ Icc a b := ⟨by simpa only [a,dec_val] using hlo,
    by simpa only [b,dec_val] using hhi⟩
  have hab := hm.1.trans hm.2
  rw [← segment_eq_Icc hab] at hm
  obtain ⟨u,v,hu,hv,hs,hμ⟩ := hm
  simp only [smul_eq_mul] at hμ
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Fr.le_iff,Fr.val_add,Fr.val_mul,
    Fr.val_div,Fr.val_sub,Fr.val_nat,Nat.cast_ofNat] at h
  obtain ⟨⟨⟨⟨⟨⟨hν,hl⟩,hr⟩,hl'⟩,hr'⟩,hL⟩,hR⟩ := h
  have h3 (i : Fin n) : x i^3 ≤ (dec r.m1).val := by
    rw [dec_val]
    exact (Finset.single_le_sum (s:=Finset.univ) (fun i _ => pow_nonneg (hx i).le 3)
      (Finset.mem_univ i)).trans hhi
  have h4 (i : Fin n) : (dec r.m0).val ≤ x i^3+√(1-x i^2)^3 := by
    rw [dec_val]
    exact hlo.trans (normalized_upper_mean_le_complement (fun i => (hx i).le) h₂ i)
  have H₀ := fun i => Endpoint.sound hL (hx i) (h3 i) (h4 i)
  have H₁ := fun i => Endpoint.sound hR (hx i) (h3 i) (h4 i)
  have hc := fun i => contribution_chord hu hv hs hμ (H₀ i) (H₁ i)
  refine ⟨?_,?_,?_⟩
  · intro i
    simpa only [dec_val] using (hc i).1
  · intro hd i
    have he := (hc i).2.1 hd
    rw [hν.resolve_left hd] at he
    simpa only [dec_val,Nat.cast_zero,zero_div] using he
  · have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hc i).2.2)
    rw [sum_contribution x hν, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at ht
    have hh := ht.trans (add_le_add (mul_le_mul_of_nonneg_left (sum_endpoint h₂ H₀) hu)
      (mul_le_mul_of_nonneg_left (sum_endpoint h₂ H₁) hv))
    have hf := hh.trans (affine_cost hu hv hs hμ hl hr hl' hr')
    simpa only [dec_val,signed_val] using hf

theorem verify_sound {rs : List Support} {ws : List Witness}
    (h : verify rs ws = true) : ∀ r ∈ rs, r.Valid := by
  induction rs generalizing ws with
  | nil => simp
  | cons r rs ih =>
    cases ws with
    | nil => simp [verify] at h
    | cons w ws =>
      rw [verify,Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨Witness.sound h.1,ih h.2⟩

end SingularValueBounds.LowerSupport
