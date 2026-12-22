import SingularValueBounds.GeneralUpper.MomSpectrumTests
import SingularValueBounds.GeneralUpper.MomCoverageShape
import SingularValueBounds.GeneralUpper.MomCurvesGenerated

open MeasureTheory Set
open scoped Matrix BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1600000

private lemma val_two : (2:Fr).val = 2 := by change (⟨2,1⟩:Fr).val=2; norm_num
attribute [local simp] val_two

namespace MomentBlock

def baseAffine (b : MomentBlock) (r : AffineMomRow) : Fr :=
  momS*(r.bound-r.rho*b.lo^4)

def baseDirect (r : DirectMomRow) : Fr := r.exponent*r.bound

def directCoverage (r : DirectMomRow) : Bool :=
  (0:Fr).le r.lo && r.hi.le 1 && (0:Fr).le r.radius && (1-r.lo^2).le (r.radius^2) &&
  (⟨1,2⟩:Fr).le (r.lo^2) && (r.hi^3).le r.meanCap &&
     ((1-r.hi^2)^3).le ((r.meanCap-r.hi^3)^2)

def directIndex (b : MomentBlock) (c : MomentCell) :=
  b.index + if b.kind=3 ∧ (⟨13,10⟩:Fr).same c.test.s then 1 else 0

def checkCellSpectrum (b : MomentBlock) (c : MomentCell) : Bool :=
  if b.kind=2 then c.checkHigh b.lo
  else if b.kind=0 then
    match affineRows[b.index]? with
    | none => false
    | some r =>
      b.lo.same r.lo && b.hi.same r.hi &&
      c.checkTransfer (b.massCap*b.hi) momS (b.baseAffine r)
  else
    match directRows[b.directIndex c]? with
    | none => false
    | some r =>
      b.lo.same r.lo && b.hi.same r.hi &&
      (if b.kind=3 then b.hi.le r.radius && (b.massCap*b.hi).le r.meanCap
       else directCoverage r) &&
      c.checkTransfer (b.massCap*b.hi) r.exponent (baseDirect r)

def checkCellCaps (b : MomentBlock) (c : MomentCell) : Bool :=
  c.test.coeff.same b.coeff && c.test.z.same (b.hi^2) &&
  (⟨1,4⟩:Fr).le b.hi &&
  (b.massCap*b.hi^2).le c.test.etaTail &&
  ((b.massCap*b.hi^2).le c.test.etaMoment ||
    ((b.hi^2)^2+(1-b.hi^2)^2).le c.test.etaMoment)

def checkCell (b : MomentBlock) (c : MomentCell) :=
  c.test.check && b.checkCellCaps c && b.checkCellSpectrum c

/-- All spectral polynomial certificates are checked separately once. -/
def spectralEvidence : Bool :=
  affineRows.all (fun r => r.check && r.checkCoverage) && directRows.all DirectMomRow.check

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma getAffine {i : ℕ} {r : AffineMomRow}
    (hc : spectralEvidence=true) (hr : affineRows[i]?=some r) :
    r.check=true ∧ r.checkCoverage=true := by
  simp only [spectralEvidence,Bool.and_eq_true,List.all_eq_true] at hc
  have hm : r∈affineRows := List.mem_of_getElem? hr
  simpa only [Bool.and_eq_true] using hc.1 r hm

lemma getDirect {i : ℕ} {r : DirectMomRow}
    (hc : spectralEvidence=true) (hr : directRows[i]?=some r) :
    r.check=true := by
  simp only [spectralEvidence,Bool.and_eq_true,List.all_eq_true] at hc
  exact hc.2 r (List.mem_of_getElem? hr)

lemma checkCellCaps_sound {b : MomentBlock} {c : MomentCell} (hc : b.checkCellCaps c=true)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i,x i^2=1)
    (hκ : spectralTop x ∈ Icc b.lo.val b.hi.val) (hm : mass x≤b.massCap.val) :
    c.test.coeff.val=b.coeff.val ∧
    (∀ i, x i^2≤c.test.z.val) ∧
    (∑ i,x i^4)≤c.test.etaTail.val ∧ (∑ i,x i^4)≤c.test.etaMoment.val ∧
    normalizedUpperMean x ≤ (b.massCap*b.hi).val := by
  simp only [checkCellCaps,Bool.and_eq_true,Bool.or_eq_true,Fr.same_iff,Fr.le_iff,
    Fr.val_pow,Fr.val_mul,Fr.val_add,Fr.val_sub,Fr.val_one] at hc
  obtain ⟨⟨⟨⟨hcoef,hz⟩,hl⟩,hTail⟩,hMom⟩ := hc
  have htop (i : ι) := (spectralTop_coord i).trans hκ.2
  have hη := mass_spectral_caps hx (show 1/4≤b.hi.val from by simpa using hl) htop hm
  have hs (i : ι) := pow_le_pow_left₀ (hx i) (htop i) 2
  refine ⟨hcoef,fun i => (hs i).trans_eq hz.symm,hη.2.trans hTail,?_,?_⟩
  · rcases hMom with h | h
    · exact hη.2.trans h
    · exact (spectral_eta_cap hx h2 hs).trans h
  · simpa only [Fr.val_mul] using hη.1

lemma checkCellSpectrum_sound {b : MomentBlock} {c : MomentCell} (hc : b.checkCellSpectrum c=true)
    (hev : spectralEvidence=true) {x : ι → ℝ} (hx : ∀ i, 0 < x i) (h2 : ∑ i,x i^2=1)
    (hκ : spectralTop x∈Icc b.lo.val b.hi.val) (hm : normalizedUpperMean x ≤ (b.massCap*b.hi).val) :
    (∀ i, 0 < 1-2*c.test.s.val*normalizedUpperEigenvalue x i) ∧
      spectralLogCost c.test.s.val x≤c.test.spectral.val := by
  obtain ⟨top,hTop⟩ := spectralTop_exists x
  let hx0 := fun i => (hx i).le
  have hκ' := hκ
  rw [hTop] at hκ'
  by_cases h2k : b.kind=2
  · simp only [checkCellSpectrum,h2k,if_true] at hc
    exact MomentCell.checkHigh_sound hc hx0 h2 hκ'.1
  by_cases h0k : b.kind=0
  · rw [checkCellSpectrum,if_neg h2k,if_pos h0k] at hc
    generalize hR : affineRows[b.index]?=R at hc
    cases R with
    | none => simp at hc
    | some r =>
      simp only [Option.some, Bool.and_eq_true,Fr.same_iff] at hc
      obtain ⟨⟨hlo,hhi⟩,htransfer⟩ := hc
      have hκr : spectralTop x ∈ Icc r.lo.val r.hi.val := by simpa only [← hlo,← hhi] using hκ
      have hTr : x top∈Icc r.lo.val r.hi.val := hTop ▸ hκr
      obtain ⟨hr,hcoverage⟩ := getAffine hev hR
      obtain ⟨hrest,hmean⟩ := AffineMomRow.coverage_sound hcoverage hx0 h2 hTop hκr
      obtain ⟨hgap,hJ⟩ := AffineMomRow.sound hr hx h2 top hTr hrest hmean
      have hJ' : spectralLogCost momS.val x≤(b.baseAffine r).val := by
        unfold baseAffine
        simp only [Fr.val_mul,Fr.val_sub,Fr.val_pow]
        refine hJ.trans ?_
        have hρ : 0≤r.rho.val := by
          simp only [AffineMomRow.check,Bool.and_eq_true,Fr.le_iff,Fr.val_zero] at hr
          exact hr.1.1
        have hx0' : 0≤b.lo.val := by
          simp only [AffineMomRow.checkCoverage,Bool.and_eq_true,Fr.le_iff,Fr.val_zero] at hcoverage
          exact hlo ▸ hcoverage.1.1.1
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0' hκ'.1 4) hρ) _) momS_pos.le
      exact MomentCell.checkTransfer_sound htransfer hx0 h2 momS_pos hm hgap hJ'
  · rw [checkCellSpectrum,if_neg h2k,if_neg h0k] at hc
    generalize hR : directRows[b.directIndex c]?=R at hc
    cases R with
    | none => simp at hc
    | some r =>
      simp only [Option.some,Bool.and_eq_true,Fr.same_iff] at hc
      obtain ⟨⟨⟨hlo,hhi⟩,hcover⟩,htransfer⟩ := hc
      have hTr : x top∈Icc r.lo.val r.hi.val := by simpa only [← hlo,← hhi] using hκ'
      have hRestMean : (∀ i, i≠top → x i≤r.radius.val) ∧ normalizedUpperMean x≤r.meanCap.val := by
        by_cases h3k : b.kind=3
        · simp only [h3k,if_true,Bool.and_eq_true,Fr.le_iff] at hcover
          exact ⟨fun i _ => (spectralTop_coord i).trans (hκ.2.trans hcover.1),hm.trans hcover.2⟩
        · simp only [h3k,if_false,directCoverage,Bool.and_eq_true,Fr.le_iff,Fr.val_one,
            Fr.val_zero,Fr.val_pow,Fr.val_sub] at hcover
          obtain ⟨⟨⟨⟨⟨⟨hk,hl⟩,hr⟩,hr2⟩,hhalf⟩,hb⟩,hb2⟩ := hcover
          refine ⟨fun i hi => spectralTail_coord hx0 h2 hi hk hTr.1 hr hr2,?_⟩
          have hhalf' : 1/2≤r.lo.val^2 := by simpa using hhalf
          exact spectral_mean_cap_large hx0 h2
            (hhalf'.trans (pow_le_pow_left₀ hk hTr.1 2)) hTr.2 hl hb hb2
      have hr := getDirect hev hR
      obtain ⟨hgap,hJ⟩ := DirectMomRow.sound hr hx0 h2 top hTr hRestMean.1 hRestMean.2
      have ha : 0<r.exponent.val := by
        simp only [DirectMomRow.check,Bool.and_eq_true,Fr.lt_iff,Fr.val_zero] at hr
        exact hr.1.1.2
      exact MomentCell.checkTransfer_sound htransfer hx0 h2 ha hm hgap
        (by simpa only [baseDirect,Fr.val_mul] using hJ)

end MomentBlock

end
end SingularValueBounds.KL.GeneralUpper
