import SingularValueBounds.LowerSupport.ScoreDefs
import SingularValueBounds.GeneralUpper.MeanFinite
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithm of the midpoint ratio

The checker removes powers of two, then uses seven terms of the
logarithm series at a parameter between zero and one third.
-/
namespace SingularValueBounds.LowerSupport
open Real KL.GeneralUpper

noncomputable def scaled (n : ℕ) : ℝ := (n:ℝ)/10000000000
noncomputable def smallVal (n : ℕ) : ℝ := (n:ℝ)/Lower.Levels.scale

private lemma log_two : log 2 ≤ (0.6931471806:ℝ) := by
  have h : upperLog ⟨2,1⟩ ⟨6931471806,10000000000⟩ = true := by decide +kernel
  have hh := upperLog_sound h
  norm_num at hh
  linarith only [hh]

private lemma log_series {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1/3) :
    Real.log ((1+x)/(1-x)) ≤
      2*(∑ i ∈ Finset.range 7, x^(2*i+1)/(2*i+1)) + (2000:ℝ)/10000000000 := by
  have h := Real.log_div_le_sum_range_add h₀ (by linarith : x < 1) 7
  have hp : 0 ≤ 1-(1/3:ℝ)^2 := by norm_num
  have ht : x^(2*7+1)/(1-x^2) ≤ (1/3:ℝ)^(2*7+1)/(1-(1/3:ℝ)^2) := by gcongr
  linarith

set_option maxHeartbeats 1000000 in
private lemma series_numerator (a b : ℕ) (hb : 0 < b) :
    2*(∑ i ∈ Finset.range 7, ((a:ℝ)/b)^(2*i+1)/(2*i+1)) =
      (logNumerator a b:ℝ)/(45045*b^13) := by
  norm_num [logNumerator,Finset.sum_range_succ]
  field_simp
  ring

private lemma round_bound (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/b ≤ ((1+a*unit/b : ℕ):ℝ)/10000000000 := by
  have h : a*unit ≤ (1+a*unit/b)*b := by
    linarith only [Nat.mod_lt (a*unit) hb, Nat.mod_add_div (a*unit) b]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  unfold unit at h
  norm_num at h
  exact_mod_cast h

set_option maxHeartbeats 1000000 in
lemma log_bound {n m k : ℕ} (hm : 0 < m)
    (h0 : 2^k*m ≤ n) (h1 : n ≤ 2*(2^k*m)) :
    log ((n:ℝ)/m) ≤ scaled (logBound k n m) := by
  let t : ℕ := 2^k*m
  have ht : 0 < t := by unfold t; positivity
  let a := n-t
  let b := n+t
  have hb : 0 < b := by unfold b; positivity
  have ha : (a:ℝ) = n-(t:ℝ) := Nat.cast_sub h0
  have hbe : (b:ℝ) = n+(t:ℝ) := Nat.cast_add _ _
  have hh : (n:ℝ) ≤ 2*t := by exact_mod_cast h1
  have hz : (a:ℝ)/b ≤ 1/3 := by
    rw [div_le_iff₀ (by positivity),ha,hbe]
    linarith
  have ht' : (0:ℝ) < t := by positivity
  have hpos : (0:ℝ) < n := by exact_mod_cast ht.trans_le h0
  have he : (1+(a:ℝ)/b)/(1-(a:ℝ)/b) = (n:ℝ)/t := by
    rw [ha,hbe]
    have hh : (0:ℝ) < 1-((n:ℝ)-t)/(n+(t:ℝ)) := by
      rw [sub_pos, div_lt_iff₀ (by positivity)]
      linarith
    rw [div_eq_iff hh.ne']
    field_simp
    ring
  have hs := log_series (by positivity) hz
  rw [he, series_numerator a b hb] at hs
  have hr := round_bound (logNumerator a b) (45045*b^13) (by positivity)
  rw [Nat.cast_mul 45045, Nat.cast_pow b] at hr
  norm_num only [Nat.cast_ofNat] at hr
  have hd : log ((n:ℝ)/m) = log ((n:ℝ)/t) + k*log 2 := by
    rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
    unfold t
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow]
    ring
  rw [hd]
  change _ ≤ scaled (6931471806*k+2001+logNumerator a b*unit/(45045*b^13))
  unfold scaled
  rw [Nat.cast_add, Nat.cast_add (6931471806*k), Nat.cast_mul 6931471806 k]
  rw [Nat.cast_add 1] at hr
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hr ⊢
  linarith only [hr,hs,mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg (α:=ℝ) k)]

end SingularValueBounds.LowerSupport
