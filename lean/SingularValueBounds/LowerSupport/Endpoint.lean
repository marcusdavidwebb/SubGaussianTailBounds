import SingularValueBounds.LowerSupport.Domain
import SingularValueBounds.LowerSupport.Statement
import SingularValueBounds.GeneralUpper.MeanFinite

/-! The coefficient checks binding the score polynomials to the chosen
parameters, including the constant and rational terms of the prior. -/
open Real
namespace SingularValueBounds.LowerSupport
open KL KL.GeneralUpper
open Fr (nat)

def dec (n : ℕ) : Fr := ⟨n,10^10⟩
def signed (n : ℤ) : Fr := ⟨n,10^10⟩
def k₀ (d : Fr) := (nat 7/nat 5)*d

@[simp] lemma dec_val (n : ℕ) : (dec n).val = (n:ℝ)/10^10 := by
  rw [dec, Fr.val_mk _ (by decide : 0 < 10^10)]
  norm_num

@[simp] lemma signed_val (n : ℤ) : (signed n).val = (n:ℝ)/10^10 := by
  rw [signed, Fr.val_mk _ (by decide : 0 < 10^10)]
  norm_num

lemma k₀_val (d : Fr) : (k₀ d).val = 1.4*d.val := by
  norm_num [k₀]

def Endpoint.params (a : Endpoint) := a.poly.frac (grid a.poly)

def Endpoint.coeffs (r : Support) (m : Fr) (a : Endpoint) :=
  let p := a.params
  let top := signed a.height + dec r.w*m^2 - p.v*m
  let d := dec r.d
  p.s.same (dec r.θ) && p.w.same (dec r.w) &&
    p.e.same (nat 2*dec r.θ*(m+dec r.ν)) &&
    (if r.d=0 then p.c.same 0 && p.h.same 0 && p.u.le top else
      upperLog d (signed a.logD) &&
      Fr.le (1/(nat 2*d)) p.h && Fr.le (1/(nat 4*k₀ d*d)) p.c &&
      Fr.le (p.u + signed a.logD - 1 + k₀ d/(nat 4*d)) top)

def Endpoint.check (r : Support) (m : Fr) (a : Endpoint) :=
  a.coeffs r m && a.covers (dec r.m0) (dec r.m1)

noncomputable def contribution (r : Support) (m x : ℝ) :=
  let a := coef (dec r.θ).val (dec r.ν).val m x
  (-log (1-a)/2 - (dec r.θ).val*x) +
    (if r.d = 0 then 0 else x^2*P (dec r.d).val (E (dec r.θ).val (dec r.ν).val m x) a)

def Pointwise (r : Support) (m x H slope : ℝ) : Prop :=
  0 < 1-coef (dec r.θ).val (dec r.ν).val m x ∧
  (r.d ≠ 0 → 0 < E (dec r.θ).val (dec r.ν).val m x) ∧
  contribution r m x + (dec r.w).val*x^4 ≤
    x^2*(H+(dec r.w).val*m^2+slope*(x-m))

private lemma prior_bound {x E A d l h c : ℝ}
    (_hd : 0 < d) (hD : 0 < 1-A) (he : 0 < E)
    (hl : log d ≤ l) (hh : 1/(2*d) ≤ h) (hc : 1/(4*(1.4*d)*d) ≤ c) :
    x^2*P d E A ≤ x^2*(l-1+1.4*d/(4*d)) + h*x^2/(1-A) +
      c*x^2*(1+2/E^2)/(1-A)^2 := by
  have h₁ := mul_le_mul_of_nonneg_left hl (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hh (show 0 ≤ x^2/(1-A) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hc (show 0 ≤ x^2*(1+2/E^2)/(1-A)^2 by positivity)
  unfold P
  simp only [div_eq_mul_inv,mul_inv_rev] at h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

set_option maxHeartbeats 1600000 in
lemma Endpoint.sound {a : Endpoint} {r : Support} {m : Fr}
    (hc : a.check r m = true) {x : ℝ} (hx : 0 < x)
    (hx₃ : x^3 ≤ (dec r.m1).val)
    (hm : (dec r.m0).val ≤ x^3+√(1-x^2)^3) :
    Pointwise r m.val x (signed a.height).val a.params.v.val := by
  rw [check,Bool.and_eq_true] at hc
  let p := a.params.map Fr.val
  let θ := (dec r.θ).val
  let ν := (dec r.ν).val
  let w := (dec r.w).val
  let H := (signed a.height).val
  let d := (dec r.d).val
  obtain ⟨hc',hb⟩ := hc
  obtain ⟨hD,hE,hs⟩ : p.ValidAt x := a.bound hb hx hx₃ hm
  simp only [coeffs,Bool.and_eq_true, Fr.same_iff,Fr.val_mul,Fr.val_nat,Fr.val_add,Nat.cast_ofNat] at hc'
  obtain ⟨⟨⟨hθ,hw⟩,he⟩,ht⟩ := hc'
  have heq : p.E x = E θ ν m.val x := by
    change p.s = θ at hθ
    change p.e = 2*θ*(m.val+ν) at he
    rw [Form.E,hθ,he,E]
    ring
  have hd : p.D x = 1-coef θ ν m.val x := by rw [Form.D,heq,coef]
  have hte : p.T x = x*(θ+x*(p.u+x*(p.v-x*w))) := by
    change p.s = θ at hθ
    change p.w = w at hw
    rw [Form.T,hθ,hw]
  rw [Form.score,hte,hd,heq] at hs
  rw [hd] at hD
  rw [heq] at hE
  refine ⟨hD,?_⟩
  unfold contribution
  change (r.d ≠ 0 → 0 < E θ ν m.val x) ∧
    -log (1-coef θ ν m.val x)/2 - θ*x +
      (if r.d=0 then 0 else x^2 * P d (E θ ν m.val x) (coef θ ν m.val x)) + w*x^4 ≤
      x^2*(H+w*m.val^2+p.v*(x-m.val))
  by_cases h : r.d = 0
  · rw [if_pos h] at ht
    simp only [Bool.and_eq_true,Fr.same_iff,Fr.le_iff,Fr.val_zero,Fr.val_add,
      Fr.val_sub,Fr.val_mul,Fr.val_pow] at ht
    obtain ⟨⟨hc0,hh0⟩,hu⟩ := ht
    change p.c=0 at hc0
    change p.h=0 at hh0
    change p.u ≤ H+w*m.val^2-p.v*m.val at hu
    simp only [hc0,hh0,zero_mul,zero_div,sub_zero] at hs
    rw [if_pos h]
    exact ⟨fun hn => (hn h).elim,by linarith only [hs,mul_le_mul_of_nonneg_left hu (sq_nonneg x)]⟩
  · rw [if_neg h] at ht
    simp only [Bool.and_eq_true,Fr.le_iff,Fr.val_add,Fr.val_sub,Fr.val_mul,Fr.val_pow,
      Fr.val_div,Fr.val_nat,Fr.val_one,k₀_val,Nat.cast_ofNat] at ht
    obtain ⟨⟨⟨hl,hh⟩,hc⟩,hu⟩ := ht
    have hd0 : 0 < d := by
      unfold d
      rw [dec_val]
      have := Nat.pos_of_ne_zero h
      positivity
    change 1/(2*d) ≤ p.h at hh
    change 1/(4*(1.4*d)*d) ≤ p.c at hc
    change p.u+(signed a.logD).val-1+1.4*d/(4*d) ≤ H+w*m.val^2-p.v*m.val at hu
    have he0 := hE.resolve_right (ne_of_gt (lt_of_lt_of_le (by positivity) hc))
    rw [if_neg h]
    refine ⟨fun _ => he0,?_⟩
    have hp := prior_bound (x:=x) hd0 hD he0 (upperLog_sound hl) hh hc
    simp only [div_eq_mul_inv] at hp hs hu
    linarith only [hs,hp,mul_le_mul_of_nonneg_left hu (sq_nonneg x)]

end SingularValueBounds.LowerSupport
