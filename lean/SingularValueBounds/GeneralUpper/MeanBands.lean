import SingularValueBounds.GeneralUpper.MeanReduction
import SingularValueBounds.GeneralUpper.MeanFinite

/-! Numerical premises for a rectangle of cubic means and log parameters. -/
open MeasureTheory Real Set
namespace SingularValueBounds.KL.GeneralUpper
open Fr (nat)

structure Band where
  value : Fr
  slope : Fr
  z₀ : Fr
  z₁ : Fr
  first : Piece
  last : Piece

def Band.check (w : Band) (s α h y l r a b m : Fr) :=
  checkSupport s α 1 h y l r a m w.value w.slope w.z₀ w.first &&
  checkSupport s α 1 h y l r b m w.value w.slope w.z₁ w.last

variable {ι : Type*} [Fintype ι] {x : ι → ℝ}

theorem Band.sound {w : Band} {s α h y l r a b m : Fr} (hc : w.check s α h y l r a b m = true)
    (hx : ∀ i, 0 < x i) (h₂ : ∑ i, (x i)^2 = 1)
    (hr : ∀ i, x i ≤ r.val) (hm : mass x ≤ m.val) (ha : normalizedUpperMean x ∈ Icc a.val b.val)
    (hh : 0 ≤ h.val) (hy : 0 ≤ y.val) (hy' : y.val ≤ 1) (hl : 0 ≤ l.val) :
    (∀ i, A x s.val α.val i < 1 ∧ (y.val = 0 ∨ 0 < A x s.val α.val i)) ∧
      cost x s.val α.val 1 h.val y.val l.val ≤ w.value.val := by
  rw [Band.check, Bool.and_eq_true] at hc
  obtain ⟨hz₀,h₀⟩ := checkSupport_sound hc.1
  obtain ⟨hz₁,h₁⟩ := checkSupport_sound hc.2
  rw [Fr.val_one] at h₀ h₁
  obtain ⟨z,hz,hs⟩ := interpolate_support h₀ h₁ hz₀ hz₁ hy hy' hh hl ha
  exact ⟨fun i => ⟨(hs _ (hx i) (hr i)).1, (hs _ (hx i) (hr i)).2.1⟩,
    sum_support hx h₂ hr hm hs hz⟩

theorem Band.plain {w : Band} {s α r a b m : Fr} (hc : w.check s α 0 0 0 r a b m = true)
    (hx : ∀ i, 0 < x i) (h₂ : ∑ i, (x i)^2 = 1)
    (hr : ∀ i, x i ≤ r.val) (hm : mass x ≤ m.val) (ha : normalizedUpperMean x ∈ Icc a.val b.val) :
    (∀ i, A x s.val α.val i < 1) ∧ J x s.val α.val ≤ w.value.val := by
  obtain ⟨h1,h2⟩ := Band.sound hc hx h₂ hr hm ha
    (by simp) (by simp) (by simp) (by simp)
  simp only [Fr.val_zero,cost_plain] at h2
  exact ⟨fun i => (h1 i).1,h2⟩

structure Weighted where
  l : Fr
  d : Fr
  L : Fr
  U : Fr
  slope : Fr
  z : Fr
  y : Fr
  first : Band
  second : Band
  residual : Piece
  logD : Fr
  expLlo : Fr
  expLhi : Fr
  expU : Fr

def Weighted.check (w : Weighted) (s r a b m P : Fr) :=
  Fr.lt 0 w.l && Fr.lt 0 w.d && Fr.lt w.L w.U && Fr.le 0 w.slope &&
  Fr.lt 0 w.y && Fr.le w.y 1 &&
  w.first.check s 0 (1/w.d) 0 0 r a b m &&
  w.second.check s 0 (1/w.d) w.y w.l r a b m &&
  checkSupport s 0 0 0 1 w.l r a m (w.U-w.slope*(b-a)) w.slope w.z w.residual &&
  upperLog w.d w.logD && Fr.certExp 128 (w.L-1) w.expLlo &&
  upperExp (w.L-1) w.expLhi && upperExp (w.U-1) w.expU &&
  Fr.le (w.expU-w.expLlo) (w.y*(w.U-w.L)*w.l*w.d) &&
  Fr.le (w.logD-1+w.expLhi/(w.l*w.d)+w.first.value) P &&
  Fr.le (w.logD-1+w.expLhi/(w.l*w.d)+(w.second.value-w.y*w.L)) P

variable {Ω : Type*} [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

set_option maxHeartbeats 1200000 in
theorem Weighted.sound {w : Weighted} {s r a b m P : Fr} (h : w.check s r a b m P = true)
    (D : ShiftData μ x Y X L p g q) (hs : 0 < s.val)
    (hr : ∀ i, x i ≤ r.val) (hm : mass x ≤ m.val) (ha : normalizedUpperMean x ∈ Icc a.val b.val) :
    Prior μ x Y s.val P.val := by
  simp only [Weighted.check,Bool.and_eq_true,Fr.le_iff,Fr.lt_iff,Fr.val_zero,
    Fr.val_one,Fr.val_sub,Fr.val_mul,Fr.val_add,Fr.val_div] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hd⟩,hLU⟩,hsl⟩,hy⟩,hy'⟩,h0⟩,h1⟩,hR⟩,hlog⟩,
    hllo⟩,hlhi⟩,hu⟩,hch⟩,hP0⟩,hP1⟩ := h
  obtain ⟨_,h₀⟩ := Band.sound h0 D.hx D.h2 hr hm ha
    (by simp; positivity) (by simp) (by simp) (by simp)
  obtain ⟨hg,h₁⟩ := Band.sound h1 D.hx D.h2 hr hm ha
    (by simp; positivity) hy.le hy' hl.le
  obtain ⟨hz,hres⟩ := checkSupport_sound hR
  simp only [Fr.val_zero,Fr.val_one,Fr.val_div,Fr.val_sub,Fr.val_mul,cost_eq,zero_mul,add_zero]
    at h₀ h₁ hg hres
  have hgap := fun i => (hg i).1
  have hA := fun i => (hg i).2.resolve_left hy.ne'
  have hR' := residual_le D.hx D.h2 hr hm hs.le hl.le hsl hz ha hgap hres
  have hw : 0 ≤ W x s.val :=
    Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hgap i).le))
  apply prior_weighted D hA hgap hl
  apply weighted_prefactor hw hl hd h₀ h₁ hR' hLU
  · have h2 := upperExp_sound hu
    have h3 := Fr.certExp_sound (by norm_num) hllo
    rw [Fr.val_sub, Fr.val_one] at h2 h3
    linarith only [h2,h3,hch]
  all_goals
    have hlog' := upperLog_sound hlog
    have hex := upperExp_sound hlhi
    rw [Fr.val_sub,Fr.val_one] at hex
    have hle := div_le_div_of_nonneg_right hex (mul_pos hl hd).le
    linarith only [hlog',hle,hP0,hP1]

inductive PriorData where
  | simple (α logα : Fr) (w : Band)
  | weighted (w : Weighted)

def PriorData.check (v : PriorData) (s r a b m P : Fr) :=
  match v with
  | .simple α logα w =>
    Fr.lt 0 α && Fr.certLog 128 α logα && Fr.le (w.value-1-logα) P &&
      w.check s α 0 0 0 r a b m
  | .weighted w => w.check s r a b m P

theorem PriorData.sound {v : PriorData} {s r a b m P : Fr} (h : v.check s r a b m P = true)
    (D : ShiftData μ x Y X L p g q) (hs : 0 < s.val)
    (hr : ∀ i, x i ≤ r.val) (hm : mass x ≤ m.val) (ha : normalizedUpperMean x ∈ Icc a.val b.val) :
    Prior μ x Y s.val P.val := by
  cases v with
  | weighted w => exact Weighted.sound h D hs hr hm ha
  | simple α logα w =>
    simp only [PriorData.check,Bool.and_eq_true,Fr.lt_iff,Fr.le_iff,Fr.val_zero,Fr.val_one,
      Fr.val_sub] at h
    obtain ⟨⟨⟨hα,hlog⟩,hP⟩,hb⟩ := h
    obtain ⟨hg,hj⟩ := Band.plain hb D.hx D.h2 hr hm ha
    exact prior_simple D hs hα hg (by linarith only [hj,hP,Fr.certLog_sound (by norm_num) hlog])

end SingularValueBounds.KL.GeneralUpper
