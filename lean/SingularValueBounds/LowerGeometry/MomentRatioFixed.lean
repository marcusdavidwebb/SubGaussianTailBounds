import SingularValueBounds.LowerGeometry.MomentFixed

/-! Integer Gaussian ratio recursion and squared endpoint checks for higher moments. -/

open Finset
open scoped BigOperators

namespace SubGaussian.UnitLower.LowerMomentCertificate

open SingularValueBounds.KL SingularValueBounds.KL.GaussianPower

noncomputable section

set_option maxHeartbeats 1500000

/-- The index starts at zero, so factor 0 represents q₁. -/
def factor (a D c : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => let prev := factor a D c i
    a+2*(i+1)*D - (2*(i+1)*c*scale)/prev

def factorProduct (a D c k : ℕ) : ℕ := ∏ i ∈ range k, factor a D c (i+1)

def q (a D c j : ℕ) : ℝ := val (factor a D c (j-1))

lemma q_one (a D c : ℕ) : q a D c 1=val a := rfl

lemma q_pos {a D c k : ℕ} (ha : 0<a) (hp : 0<factorProduct a D c k)
    (j : ℕ) (hj : 1≤j) (hj' : j≤k+1) : 0<q a D c j := by
  apply val_pos
  by_cases h : j=1
  · subst j
    exact ha
  · have hj2 : j-2<k := by omega
    have hmem : j-2∈range k := Finset.mem_range.mpr hj2
    have hpr : (∏ i∈range k, factor a D c (i+1)) ≠ 0 := hp.ne'
    have hpos := Nat.pos_of_ne_zero ((Finset.prod_ne_zero_iff.mp hpr) (j-2) hmem)
    rwa [show j-2+1=j-1 by omega] at hpos

lemma q_step (a D c : ℕ) (j : ℕ) (hj : 1≤j) :
    (val a+2*(j:ℝ)*val D-q a D c (j+1))*q a D c j ≤ 2*(j:ℝ)*val c := by
  let prev := factor a D c (j-1)
  let gap := (2*j*c*scale)/prev
  let cap := a+2*j*D
  have hq' : q a D c (j+1)=val (cap-gap) := by
    unfold q cap gap prev
    rw [Nat.add_sub_cancel,show j=(j-1)+1 by omega,factor]
    simp only [Nat.add_sub_cancel]
  have hgap := Nat.div_mul_le_self (2*j*c*scale) prev
  change gap*prev≤2*j*c*scale at hgap
  have hle : cap≤(cap-gap)+gap := by omega
  have hh : val cap ≤ val (cap-gap)+val gap := (val_le hle).trans_eq (val_add _ _)
  have h1 := mul_le_mul_of_nonneg_right (show val cap-val (cap-gap)≤val gap by linarith)
    (val_nonneg prev)
  have h2 : val gap*val prev≤2*(j:ℝ)*val c := by
    have hCast := Nat.cast_le (α:=ℝ).mpr hgap
    push_cast at hCast
    unfold val
    rw [div_mul_div_comm]
    refine (div_le_div_of_nonneg_right hCast (by positivity)).trans_eq ?_
    field_simp [scale_pos_real.ne']
  unfold cap at h1
  simp only [val_add,val_mul_nat,Nat.cast_mul,Nat.cast_ofNat] at h1
  rw [hq']
  change (val a+2*(j:ℝ)*val D-val (cap-gap))*val prev≤2*(j:ℝ)*val c
  exact h1.trans h2

def oddNat : ℕ → ℕ
  | 0 => 1
  | i+1 => (2*i+1)*oddNat i

lemma oddNat_val (j : ℕ) : (oddNat j:ℝ)=oddProduct j := by
  induction j with
  | zero => simp [oddNat,oddProduct]
  | succ j ih => simp [oddNat,oddProduct,ih]

def eScale : ℕ := 100000000000000
def eLower : ℕ := 271828182845904

lemma e_approx : (eLower:ℝ)/eScale ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 21
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  refine le_trans ?_ h
  norm_num [eLower,eScale]

def endpointNumerator (k P u e : ℕ) : ℕ :=
  4*(2*(k+1))^(2*(k+1))*P^2*u^(2*k)*e*eScale^(2*(k+1))

def endpointDenominator (k : ℕ) : ℕ :=
  scale^(4*k+1)*(oddNat (k+1))^2*eLower^(2*(k+1))

def endpoint (k P n d u e : ℕ) : Bool :=
  decide (endpointNumerator k P u e*d^k≤n^k*endpointDenominator k)

def factorCore (a D c k : ℕ) : ℝ :=
  2*(2*((k+1:ℕ):ℝ))^(k+1)*(∏ i∈range k, q a D c (i+2))/oddProduct (k+1)

lemma factorProduct_val (a D c k : ℕ) :
    (∏ i∈range k,q a D c (i+2))=(factorProduct a D c k:ℝ)/(scale:ℝ)^k := by
  unfold q val factorProduct
  simp only [Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_range,show ∀ i : ℕ,i+2-1=i+1 by omega]

lemma endpoint_fraction (a D c k u e : ℕ) :
    (factorCore a D c k)^2 * (val u)^(2*k)*val e*((eScale:ℝ)/eLower)^(2*(k+1)) =
      (endpointNumerator k (factorProduct a D c k) u e:ℝ)/endpointDenominator k := by
  unfold factorCore endpointNumerator endpointDenominator val
  rw [factorProduct_val,← oddNat_val]
  push_cast
  rw [div_pow,div_pow,div_pow, mul_pow,mul_pow,div_pow]
  have hP (x : ℝ) : (x^(k+1))^2=x^(2*(k+1)) := by rw [← pow_mul,mul_comm (k+1)]
  rw [hP,← pow_mul,show k*2=2*k by omega,
    show 4*k+1=2*k+2*k+1 by omega,pow_succ,pow_add]
  have ho : (oddNat (k+1):ℝ) ≠ 0 := by rw [oddNat_val]; exact (oddProduct_pos _).ne'
  have hE : (eLower:ℝ) ≠ 0 := by norm_num [eLower]
  field_simp [ho,hE,scale_pos_real.ne']
  ring

lemma endpoint_sound {a D c k n d u e : ℕ}
    (h : endpoint k (factorProduct a D c k) n d u e=true) (hd : 0<d) :
    (factorCore a D c k)^2*(val u)^(2*k)*val e*((eScale:ℝ)/eLower)^(2*(k+1)) ≤
      ((n:ℝ)/d)^k := by
  rw [endpoint_fraction,div_pow]
  have hden : 0<(endpointDenominator k:ℝ) := by
    unfold endpointDenominator
    push_cast
    rw [oddNat_val]
    positivity [scale_pos_real,oddProduct_pos (k+1),show 0<(eLower:ℝ) by norm_num [eLower]]
  apply (div_le_div_iff₀ hden (pow_pos (Nat.cast_pos.mpr hd) _)).mpr
  have h' := Nat.cast_le (α:=ℝ).mpr (show
    endpointNumerator k (factorProduct a D c k) u e*d^k≤n^k*endpointDenominator k from
      of_decide_eq_true h)
  push_cast at h'
  exact h'

def higherCheck (b : ExpBand) (a D c k n d : ℕ) : Bool :=
  let P := factorProduct a D c k
  decide (0<b.uLo ∧ 0<a ∧ 0<P ∧ 2≤k ∧ k≤31 ∧ 0<n ∧ 0<d) &&
  endpoint k P n d b.uLo b.expLo && endpoint k P n d b.uHi b.expHi


end
end SubGaussian.UnitLower.LowerMomentCertificate
