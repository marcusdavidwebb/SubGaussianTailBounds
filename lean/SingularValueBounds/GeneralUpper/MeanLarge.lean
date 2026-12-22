import SingularValueBounds.GeneralUpper.MeanTop

/-! The mean for normalized spectra with a coordinate at least 0.71. -/
open MeasureTheory Real Set
namespace SingularValueBounds.KL.GeneralUpper
namespace Large
open Fr (nat)

def rate : Fr := ⟨100,103⟩
def joint : Fr := ⟨4,25⟩
def next : Fr := ⟨1000,927⟩
def P : Fr := ⟨1833,1000⟩
def H : Fr := ⟨2955,1000⟩

structure Range where
  lo : Fr
  hi : Fr
  radius : Fr
  meanCap : Fr
  tail : Fr
  bound : Fr
  logs : TailLogs
  first : List TopPiece
  last : List TopPiece

def Range.check (r : Range) :=
  Fr.le 0 r.lo && Fr.le r.hi 1 && Fr.le 0 r.radius && Fr.le (1-r.lo^2) (r.radius^2) &&
  Fr.le (1/nat 2) (r.lo^2) && Fr.le (r.hi^3) r.meanCap &&
  Fr.le ((1-r.hi^2)^3) ((r.meanCap-r.hi^3)^2) &&
  Fr.lt 0 r.tail && Fr.le r.tail (1/nat 2) && Fr.lt (nat 2*r.tail*r.hi^2) 1 &&
  Fr.certLog 128 (1-nat 2*r.tail*r.hi^2) r.logs.gap &&
  upperLog (nat (Nat.factorial 10)) r.logs.factorial && Fr.certLog 128 r.tail r.logs.rate &&
  Fr.le (nat 9*r.bound - r.logs.gap/(nat 2*r.hi^2)+r.logs.factorial-nat 10*r.logs.rate) (nat 10*H) &&
  topProfile rate joint r.lo r.hi r.radius r.meanCap 1 r.first &&
  topProfile next 0 r.lo r.hi r.radius r.meanCap r.bound r.last

private lemma large_prior : 1-1-log joint.val ≤ P.val := by
  have h : Fr.certLog 128 joint ⟨-1833,1000⟩ = true := by decide +kernel
  have hh := Fr.certLog_sound (by norm_num) h
  norm_num [P] at hh ⊢
  linarith

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ι → ℝ} {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

set_option maxHeartbeats 1500000 in
theorem Range.sound {r : Range} (hc : r.check = true)
    (D : ShiftData μ x Y X L p g q) (hg : 2.06 ≤ g)
    (ht : spectralTop x ∈ Icc r.lo.val r.hi.val)
    (hpass : Pass 2 (exp (H.val-2)) (exp (P.val-2))) :
    (∫ ω, X ω ∂μ) ≤ p := by
  simp only [Range.check,Bool.and_eq_true,Fr.le_iff,Fr.lt_iff,Fr.val_nat,
    Fr.val_zero,Fr.val_one,Fr.val_add,Fr.val_mul,Fr.val_div,Fr.val_pow,Fr.val_sub,
    Nat.cast_ofNat] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo,hhi⟩,hr⟩,hr'⟩,htop⟩,hm0⟩,hm1⟩,ht0⟩,
    ht1⟩,hgap⟩,hl⟩,hf⟩,htr⟩,hb⟩,h0⟩,h1⟩ := hc
  obtain ⟨i,hi⟩ := spectralTop_exists x
  rw [hi] at ht
  have hx := fun j => (D.hx j).le
  have htop' := htop.trans (pow_le_pow_left₀ hlo ht.1 2)
  have hrest := fun j (hj : j ≠ i) => spectralTail_coord hx D.h2 hj hlo ht.1 hr hr'
  have hm := spectral_mean_cap_large hx D.h2 htop' ht.2 hhi hm0 hm1
  obtain ⟨hD,hJ⟩ := topProfile_sound h0 D.hx D.h2 i ht hrest hm
  obtain ⟨hD',hJ'⟩ := topProfile_sound h1 D.hx D.h2 i ht hrest hm
  rw [Fr.val_one] at hJ
  have hs : 0 < rate.val := by norm_num [rate]
  have hpr := prior_simple D hs (show 0 < joint.val by norm_num [joint]) hD
    (by linarith only [hJ, large_prior] : J x rate.val joint.val - 1 - log joint.val ≤ P.val)
  have hsg : 2 ≤ rate.val*g := by norm_num [rate]; linarith
  have htest : Success rate.val g 0 P.val H.val L := by
    have hL := D.hL
    have he : 2 ≤ charge rate.val g L :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hsg) (zero_le_one.trans hL))
    apply hpass.mono (by norm_num)
    · rw [add_zero, ← mul_assoc]
      exact hsg.trans (le_mul_of_one_le_right (by linarith) hL)
    · exact exp_le_exp.mpr (sub_le_sub_left he _)
    · exact exp_le_exp.mpr (sub_le_sub_left he _)
  have hl' := Fr.certLog_sound (by norm_num) hl
  have hf' := upperLog_sound hf
  have htr' := Fr.certLog_sound (by norm_num) htr
  simp only [Fr.val_sub,Fr.val_one,Fr.val_mul,Fr.val_nat,Fr.val_pow,Nat.cast_ofNat] at hl' hf'
  have hhi' := (D.hx i).trans_le ht.2
  let z := r.hi.val^2
  have hz : 0 < z := by unfold z; positivity
  have hhx (j : ι) : x j^2 ≤ z := pow_le_pow_left₀ (hx j)
    ((spectralTop_coord j).trans (hi.symm ▸ ht.2)) 2
  have hη : (∑ j,x j^4) ≤ z := by
    calc
      _ ≤ ∑ j,z*x j^2 := Finset.sum_le_sum (fun j _ => by
        rw [show x j^4 = x j^2*x j^2 by ring]
        exact mul_le_mul_of_nonneg_right (hhx j) (sq_nonneg _))
      _ = z := by rw [← Finset.mul_sum,D.h2,mul_one]
  have ht' := D.htail z z r.tail.val hz (by unfold z; nlinarith) hhx hη ht0 ht1 hgap
  have hF : r.tail.val + z*(-log (1-2*r.tail.val*z)-2*r.tail.val*z)/(2*z^2) =
      -log (1-2*r.tail.val*z)/(2*z) := by field_simp; ring
  simp_rw [hF] at ht'
  have hH : ((10:ℕ)-1:ℝ)*r.bound.val + -log (1-2*r.tail.val*z)/(2*z) +
      log (Nat.factorial 10:ℝ) - (10:ℕ)*log r.tail.val ≤ (10:ℕ)*H.val := by
    have hh := div_le_div_of_nonneg_right (neg_le_neg hl') (show 0 ≤ 2*z by positivity)
    change _ ≤ -r.logs.gap.val/(2*z) at hh
    rw [neg_div,neg_div] at hh
    rw [neg_div, ← sub_eq_add_neg]
    norm_num only [Nat.cast_ofNat,show (10:ℝ)-1=9 by norm_num]
    apply le_trans _ hb
    exact sub_le_sub (add_le_add
      (sub_le_sub_left (neg_le_neg_iff.mp hh) _) hf') (mul_le_mul_of_nonneg_left htr' (by norm_num))
  rw [show next.val = nextRate rate.val 10 by norm_num [nextRate,next,rate], Fr.val_zero]
    at hD' hJ'
  exact mean_reduction D hs (le_refl 0) (by decide : 2 ≤ 10) ht0 hpr hD' hJ'
    (by simpa using ht') hH htest

end Large
end SingularValueBounds.KL.GeneralUpper
