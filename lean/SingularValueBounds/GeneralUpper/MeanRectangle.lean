import SingularValueBounds.GeneralUpper.MeanBands
import SingularValueBounds.GeneralUpper.MomShape

/-! A checked rectangle in the spectral mean and log parameter. -/
open MeasureTheory Real Set
namespace SingularValueBounds.KL.GeneralUpper
open Fr (nat)

structure TailLogs where
  gap : Fr
  correction : Fr
  factorial : Fr
  rate : Fr

def tailCheck (u : ℕ) (J H z η b ν : Fr) (e : TailLogs) :=
  let C := 1/nat 2 + η*(-e.gap-z)/(nat 2*z^2) + (-e.correction-ν*b)/(nat 2*b^2)
  Fr.certLog 128 (1-z) e.gap && Fr.certLog 128 (1-ν*b) e.correction &&
  upperLog (nat u.factorial) e.factorial && Fr.certLog 128 (1/nat 2) e.rate &&
  Fr.le ((nat u-1)*J+C+e.factorial-nat u*e.rate) (nat u*H)

noncomputable def sharpCost (z η b ν : ℝ) :=
  1/2+η*(-log (1-z)-z)/(2*z^2)+(-log (1-ν*b)-ν*b)/(2*b^2)

lemma tailCheck_sound {u : ℕ} {J H z η b ν : Fr} {e : TailLogs} (hη : 0 ≤ η.val)
    (h : tailCheck u J H z η b ν e = true) :
    ((u:ℝ)-1)*J.val+sharpCost z.val η.val b.val ν.val+log (u.factorial:ℝ)-
      u*log (1/2) ≤ u*H.val := by
  simp only [tailCheck,Bool.and_eq_true,Fr.le_iff,Fr.val_add,Fr.val_sub,Fr.val_div,
    Fr.val_mul,Fr.val_pow,Fr.val_one,Fr.val_neg,Fr.val_nat] at h
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,hc⟩ := h
  have h0 := Fr.certLog_sound (by norm_num) h₀
  have h1 := Fr.certLog_sound (by norm_num) h₁
  have h2 := upperLog_sound h₂
  have h3 := Fr.certLog_sound (by norm_num) h₃
  norm_num only [Fr.val_add,Fr.val_sub,Fr.val_div,Fr.val_mul,Fr.val_one,Fr.val_nat,
    Nat.cast_ofNat] at h0 h1 h2 h3 hc
  unfold sharpCost
  refine le_trans ?_ hc
  gcongr

structure Rectangle where
  a : Fr
  b : Fr
  r : Fr
  s : Fr
  lo : Fr
  hi : Fr
  P : Fr
  H : Fr
  ν : Fr
  order : ℕ
  cubic : Bool
  prior : PriorData
  band : Band
  logs : TailLogs
  first : Tangent
  last : Option Tangent

namespace Rectangle
def eta (w : Rectangle) (m : Fr) := if w.cubic then w.b*w.r else m*w.r^2
def rate (w : Rectangle) := w.s * nat w.order / (nat w.order - 1)
def check (w : Rectangle) (m g top : Fr) :=
  Fr.lt 0 w.s && Fr.le 0 w.ν && Fr.lt 0 w.b && Fr.lt (w.ν*w.b) 1 &&
  Fr.le (1/nat 4) w.r && Fr.lt w.r 1 && decide (2 ≤ w.order) &&
  (Fr.le m (w.r^2) || Fr.le w.b (w.r^3) || Fr.le top w.r) &&
  w.prior.check w.s w.r w.a w.b m w.P &&
  w.band.check w.rate 0 0 0 0 w.r w.a w.b m &&
  tailCheck w.order w.band.value w.H (w.r^2) (w.eta m) w.b w.ν w.logs &&
  Fr.le 1 w.lo && parameter w.s g w.ν w.P w.H w.lo w.first &&
  match w.last with
  | none => w.hi.same 0 && Fr.le (nat 2) (w.s*g)
  | some t => Fr.lt 0 w.hi && parameter w.s g w.ν w.P w.H w.hi t

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {x : ι → ℝ} {w : Rectangle} {m g top : Fr}

lemma radius (hx : ∀ i, 0 < x i) (hm0 : 1/16 ≤ m.val) (hm : mass x ≤ m.val)
    (hb : normalizedUpperMean x ≤ w.b.val) (ht : spectralTop x ≤ top.val) (hr : 0 < w.r.val)
    (h : (m.val ≤ w.r.val^2 ∨ w.b.val ≤ w.r.val^3) ∨ top.val ≤ w.r.val) :
    ∀ i, x i ≤ w.r.val := by
  intro i
  rcases h with (h|h)|h
  · apply (spectralTop_coord i).trans
    exact (sq_le_sq₀ ((hx i).le.trans (spectralTop_coord i)) hr.le).mp
      ((mass_spectralTop_sq (fun i => (hx i).le) hm0 hm).trans h)
  · have h₁ : x i^3 ≤ normalizedUpperMean x :=
      Finset.single_le_sum (fun i _ => pow_nonneg (hx i).le 3) (Finset.mem_univ i)
    exact le_of_not_gt (fun hgt =>
      (not_lt_of_ge (h₁.trans (hb.trans h))) (pow_lt_pow_left₀ hgt hr.le (by decide)))
  · exact (spectralTop_coord i).trans (ht.trans h)

lemma eta_bound (hx : ∀ i, 0 < x i) (hm : mass x ≤ m.val)
    (hb : normalizedUpperMean x ≤ w.b.val) (hr : 1/4 ≤ w.r.val)
    (hxr : ∀ i, x i ≤ w.r.val) : (∑ i, x i^4) ≤ (w.eta m).val := by
  unfold eta
  split
  · rw [Fr.val_mul]
    calc
      _ ≤ normalizedUpperMean x * w.r.val := by
        rw [normalizedUpperMean, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [show x i^4=x i^3*x i by ring]
        exact mul_le_mul_of_nonneg_left (hxr i) (pow_nonneg (hx i).le _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by linarith)
  · rw [Fr.val_mul, Fr.val_pow]
    exact (mass_spectral_caps (fun i => (hx i).le) hr hxr hm).2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p q : ℝ}

set_option maxHeartbeats 2000000 in
theorem sound (h : w.check m g top = true) (D : ShiftData μ x Y X L p g.val q)
    (hm0 : 1/16 ≤ m.val) (hm : mass x ≤ m.val) (ht : spectralTop x ≤ top.val)
    (ha : normalizedUpperMean x ∈ Icc w.a.val w.b.val)
    (hlo : w.lo.val ≤ L) (hhi : w.hi.val = 0 ∨ L ≤ w.hi.val) :
    (∫ ω, X ω ∂μ) ≤ p := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Fr.le_iff, Fr.lt_iff, Fr.val_zero,
    Fr.val_one, Fr.val_nat, Fr.val_div, Fr.val_mul, Fr.val_pow, decide_eq_true_eq, Nat.cast_ofNat] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,hν⟩,hb⟩,hνb⟩,hr⟩,hr'⟩,hu⟩,hxr⟩,hp⟩,hj⟩,hcost⟩,hl⟩,hfirst⟩,hlast⟩ := h
  have hr0 : 0 < w.r.val := by linarith
  have hx := radius D.hx hm0 hm ha.2 ht hr0 hxr
  have hη := eta_bound D.hx hm ha.2 hr hx
  have hη0 := le_trans (Finset.sum_nonneg (fun i _ => by positivity)) hη
  have htest : Success w.s.val g.val w.ν.val w.P.val w.H.val L := by
    have h₀ := parameter_sound hfirst
    cases hw : w.last with
    | none =>
      simp only [hw,Bool.and_eq_true,Fr.le_iff,Fr.val_mul,Fr.val_nat,Nat.cast_ofNat] at hlast
      exact h₀.right hs D.hg hν (by linarith) hlast.2 hlo
    | some t =>
      simp only [hw,Bool.and_eq_true,Fr.lt_iff,Fr.val_zero] at hlast
      exact h₀.between (parameter_sound hlast.2) hs D.hg hν (by linarith) ⟨hlo,
        hhi.resolve_left hlast.1.ne'⟩
  have htail := D.hsharp (w.r.val^2) (w.eta m).val w.b.val w.ν.val
    (by positivity) (by nlinarith) (fun i => pow_le_pow_left₀ (D.hx i).le (hx i) 2)
    hη hb ha.2 hν hνb
  obtain ⟨hg,hJ⟩ := Band.plain hj D.hx D.h2 hx hm ha
  have hH := tailCheck_sound hη0 hcost
  simp only [rate,Fr.val_mul,Fr.val_nat,Fr.val_div,Fr.val_one,Fr.val_sub,Fr.val_zero] at hg hJ
  rw [Fr.val_pow] at hH
  exact mean_reduction D hs hν hu (by norm_num : (0:ℝ)<1/2)
    (PriorData.sound hp D hs hx hm ha) hg hJ htail hH htest

end Rectangle
end SingularValueBounds.KL.GeneralUpper
