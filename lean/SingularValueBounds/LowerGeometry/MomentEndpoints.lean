import SingularValueBounds.LowerGeometry.MomentRatioFixed
import SingularValueBounds.GeneralUpper.MomIntervals

/-! Uniformity of each higher-moment certificate between its inverse-log endpoints. -/

open Finset Set
open scoped BigOperators

namespace SubGaussian.UnitLower.LowerMomentCertificate

open SingularValueBounds SingularValueBounds.KL SingularValueBounds.KL.GaussianPower
open SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1600000

lemma factorCore_pos {a D c k : ℕ} (h : 0<factorProduct a D c k) :
    0<factorCore a D c k := by
  unfold factorCore
  rw [factorProduct_val]
  have h' : 0 < (factorProduct a D c k:ℝ) := Nat.cast_pos.mpr h
  positivity [scale_pos_real,oddProduct_pos (k+1)]

private lemma endpoint_exponential {a D c k n d u e : ℕ}
    (h : endpoint k (factorProduct a D c k) n d u e=true)
    (hd : 0<d) (hu : 0<u) (he : Real.exp (4/val u-4)≤val e) :
    (factorCore a D c k)^2*Real.exp (4*(1/val u)-4-2*((k+1:ℕ):ℝ))/(1/val u)^(2*k) ≤
      ((n:ℝ)/d)^k := by
  have hInv : Real.exp (-1) ≤ (eScale:ℝ)/eLower := by
    rw [Real.exp_neg,div_eq_mul_inv]
    have hh := one_div_le_one_div_of_le (show 0<(eLower:ℝ)/eScale by norm_num [eLower,eScale]) e_approx
    rw [one_div_div] at hh
    simpa only [one_div,div_eq_mul_inv,one_mul] using hh
  have hexp : Real.exp (-(2*((k+1:ℕ):ℝ))) ≤ ((eScale:ℝ)/eLower)^(2*(k+1)) := by
    have hh := pow_le_pow_left₀ (Real.exp_nonneg _) hInv (2*(k+1))
    rw [← Real.exp_nat_mul] at hh
    simpa [Nat.cast_mul,Nat.cast_ofNat] using hh
  have hu' := val_pos hu
  have h0 : 0 ≤ val e := val_nonneg _
  have hP := endpoint_sound h hd
  have hf := mul_le_mul he hexp (Real.exp_nonneg _) h0
  calc
    _ = (factorCore a D c k)^2*(val u)^(2*k) *
        (Real.exp (4/val u-4)*Real.exp (-(2*((k+1:ℕ):ℝ)))) := by
      rw [← Real.exp_add]
      have harg : 4*(1/val u)-4-2*((k+1:ℕ):ℝ)=4/val u-4+- (2*((k+1:ℕ):ℝ)) := by ring
      rw [harg,div_pow,one_pow,div_div_eq_mul_div,div_one]
      ring
    _ ≤ (factorCore a D c k)^2*(val u)^(2*k) *
        (val e*((eScale:ℝ)/eLower)^(2*(k+1))) :=
      mul_le_mul_of_nonneg_left hf (mul_nonneg (sq_nonneg _) (pow_nonneg hu'.le _))
    _ ≤ _ := by rwa [← mul_assoc]

lemma higherExponential {b : ExpBand} (hb : b.Valid) {a D c k n d : ℕ}
    (h : higherCheck b a D c k n d=true)
    {L : ℝ} (hL : 0<L) (hLu : 1/L∈Icc (val b.uLo) (val b.uHi)) :
    (factorCore a D c k)^2*Real.exp (4*L-4-2*((k+1:ℕ):ℝ))/L^(2*k) ≤ ((n:ℝ)/d)^k := by
  simp only [higherCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu,ha,hP,hk,hk',hn,hd⟩,hlo⟩,hhi⟩ := h
  have hHi : 0<b.uHi := by
    have hh := (val_pos hu).trans_le hb.hu
    by_contra! hzero
    have he : b.uHi=0 := by omega
    rw [he,val_zero] at hh
    exact hh.false
  have hleft := endpoint_exponential hhi hd hHi (hb.high hu)
  have hright := endpoint_exponential hlo hd hu (hb.low hu)
  let C := factorCore a D c k
  let B := (n:ℝ)/d
  let Q := 2*Real.log C-4-2*((k+1:ℕ):ℝ)-(k:ℝ)*Real.log B
  let lo := 1/val b.uHi
  let hi := 1/val b.uLo
  have hC : 0<C := factorCore_pos hP
  have hB : 0<B := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
  have hlo0 : 0<lo := one_div_pos.mpr (val_pos hHi)
  have hhi0 : 0<hi := one_div_pos.mpr (val_pos hu)
  have horder : L∈Icc lo hi := by
    have h1 := one_div_le_one_div_of_le (one_div_pos.mpr hL) hLu.2
    have h2 := one_div_le_one_div_of_le (val_pos hu) hLu.1
    have he : 1/(1/L)=L := by field_simp
    rw [he] at h1 h2
    exact ⟨h1,h2⟩
  have hnorm {x : ℝ} (hx : 0<x) :
      (C^2*Real.exp (4*x-4-2*((k+1:ℕ):ℝ))/x^(2*k) ≤ B^k) ↔
      momentResidual Q 4 (2*(k:ℝ)) 0 1 1 0 x ≤ 0 := by
    have hZ : 0 < C^2*Real.exp (4*x-4-2*((k+1:ℕ):ℝ))/x^(2*k) := by positivity
    rw [← Real.log_le_log_iff hZ (pow_pos hB _)]
    rw [Real.log_div (by positivity) (pow_ne_zero _ hx.ne'),
      Real.log_mul (pow_ne_zero _ hC.ne') (Real.exp_pos _).ne',Real.log_exp,
      Real.log_pow,Real.log_pow,Real.log_pow]
    unfold momentResidual Q
    push_cast
    simp only [one_mul,zero_add,add_zero]
    constructor <;> intro h <;> linarith only [h]
  have hL' := momentResidual_le_of_endpoints (show 0≤2*(k:ℝ) by positivity) zero_le_one
    (by simpa using hlo0) (by simpa using hhi0)
    ((hnorm hlo0).mp hleft) ((hnorm hhi0).mp hright) horder
  exact (hnorm hL).mpr hL'

lemma higher_certificate {b : ExpBand} (hb : b.Valid) {a D c k n d : ℕ}
    (h : higherCheck b a D c k n d=true) {K : ℝ} (hK : 1≤K)
    (hu : 1/logParameter K∈Icc (val b.uLo) (val b.uHi)) :
    let L := logParameter K
    let B := (n:ℝ)/d
    let t := K^2*L*Real.sqrt B
    0<t ∧
    2*Real.exp (-((k:ℝ)+1))*(2*((k:ℝ)+1)*K^2)^(k+1) *
      (∏ i∈range k,q a D c (i+2)) ≤ oddProduct (k+1)*t^k := by
  intro L B t
  have hdata := h
  simp only [higherCheck,Bool.and_eq_true,decide_eq_true_eq] at hdata
  obtain ⟨⟨⟨hu0,ha,hP,hk,hk',hn,hd⟩,hlo⟩,hhi⟩ := hdata
  let j := k+1
  let C := factorCore a D c k
  have hK0 := zero_lt_one.trans_le hK
  have hL : 0<L := zero_lt_one.trans_le (one_le_logParameter hK)
  have hB : 0<B := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
  have hC : 0<C := factorCore_pos hP
  have he := higherExponential hb h hL hu
  change C^2*Real.exp (4*L-4-2*(j:ℝ))/L^(2*k)≤B^k at he
  have hExpK : Real.exp (4*L-4)=K^4 := by
    rw [show 4*L-4=(4:ℕ)*Real.log K by unfold L logParameter; push_cast; ring,
      Real.exp_nat_mul,Real.exp_log hK0]
  have hE : Real.exp (4*L-4-2*(j:ℝ))= K^4*(Real.exp (-(j:ℝ)))^2 := by
    rw [Real.exp_sub,hExpK,← Real.exp_nat_mul]
    have heq : ((2:ℕ):ℝ) * -(j:ℝ) = -(2*(j:ℝ)) := by push_cast; ring
    rw [heq,Real.exp_neg,div_eq_mul_inv]
  rw [hE,show 2*k=k*2 by omega,pow_mul] at he
  have hp : 0 < L^k := pow_pos hL _
  have hs : C*Real.exp (-(j:ℝ))*K^2/L^k ≤ (Real.sqrt B)^k := by
    apply le_of_sq_le_sq _ (pow_nonneg (Real.sqrt_nonneg _) _)
    have heS : ((Real.sqrt B)^k)^2=B^k := by
      rw [← pow_mul,mul_comm k 2,pow_mul,Real.sq_sqrt hB.le]
    rw [heS,div_pow,mul_pow,mul_pow,← pow_mul K,show 2*2=4 by decide]
    refine le_trans ?_ he
    apply le_of_eq
    ring
  have hs' := (div_le_iff₀ hp).mp hs
  refine ⟨by unfold t; positivity,?_⟩
  have hOdd := oddProduct_pos (k+1)
  have hBound := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs' (pow_nonneg (sq_nonneg K) k)) hOdd.le
  unfold C factorCore at hBound
  have hEq : (oddProduct (k+1)) * ((K^2)^k *
      (2*(2*((k+1:ℕ):ℝ))^(k+1)*(∏ i∈range k,q a D c (i+2))/oddProduct (k+1)*
      Real.exp (-(j:ℝ))*K^2)) =
      2*Real.exp (-((k:ℝ)+1))*(2*((k:ℝ)+1)*K^2)^(k+1) *
        (∏ i∈range k,q a D c (i+2)) := by
    unfold j
    push_cast
    rw [mul_pow (2*((k:ℝ)+1)),pow_succ (K^2)]
    field_simp [hOdd.ne']
  rw [hEq] at hBound
  refine hBound.trans_eq ?_
  unfold t
  rw [mul_pow,mul_pow]
  ring

end
end SubGaussian.UnitLower.LowerMomentCertificate
