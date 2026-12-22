import SingularValueBounds.GeneralUpper.MomBlocks
import SingularValueBounds.GeneralUpper.MomTestsGenerated

open MeasureTheory Set

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1600000

theorem intervalsCover_sound_nonempty {A : Type*} {lo hi : A → Fr} {last start : Fr}
    {ps : List A} (hn : ps≠[]) (h : intervalsCover lo hi last start ps=true) {x : ℝ}
    (hx : start.val≤x) (hxt : x≤last.val) :
    ∃ p∈ps, x∈Icc (lo p).val (hi p).val := by
  rcases intervalsCover_sound h hx hxt with hh | he
  · cases ps with
    | nil => exact (hn rfl).elim
    | cons p ps =>
      simp only [intervalsCover,Bool.and_eq_true,Fr.le_iff] at h
      exact ⟨p,List.mem_cons_self,by rw [hh]; exact h.1⟩
  · exact he

namespace MomentBlock

def cellsFor (b : MomentBlock) (j : ℕ) : List MomentCell :=
  b.cells.filter (fun c => c.test.j==j)

def momentCover (b : MomentBlock) (j : ℕ) (last : Fr) :=
  !(b.cellsFor j).isEmpty &&
  intervalsCover (fun c : MomentCell => c.test.lo) (fun c : MomentCell => c.test.hi)
    last 1 (b.cellsFor j)

def checkCoverage (b : MomentBlock) :=
  b.cells.any (fun c => (c.test.j==2) && c.test.ray && b.momentCover 2 c.test.lo) &&
  (List.range 13).all (fun j => b.momentCover (j+3) 3)

def verify (b : MomentBlock) := b.checkCoverage && b.cells.all b.checkCell

lemma momentCover_sound {b : MomentBlock} {j : ℕ} {last : Fr}
    (h : b.momentCover j last=true) {L : ℝ} (hL : 1≤L) (hL' : L≤last.val) :
    ∃ c∈b.cells, c.test.j=j ∧ c.test.lo.val≤L ∧ L≤c.test.hi.val := by
  simp only [momentCover,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
  obtain ⟨hn,hc⟩ := h
  obtain ⟨c,hc,hI⟩ := intervalsCover_sound_nonempty (by simpa using hn) hc
    (by simpa only [Fr.val_one] using hL) hL'
  simp only [cellsFor,List.mem_filter,beq_iff_eq] at hc
  exact ⟨c,hc.1,hc.2,hI.1,hI.2⟩

lemma checkCoverage_sound {b : MomentBlock} (h : b.checkCoverage=true)
    {j : ℕ} (hj : 2≤j) (hj' : j≤15) {L : ℝ} (hL : 1≤L)
    (hL' : 3≤j → L≤3) :
    ∃ c∈b.cells, c.test.j=j ∧ c.test.lo.val≤L ∧ (c.test.ray=false → L≤c.test.hi.val) := by
  simp only [checkCoverage,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨ray,hRay,⟨hjRay,hIsRay⟩,hcr⟩,hMedium⟩ := h
  by_cases hj2 : j=2
  · subst j
    rcases le_total L ray.test.lo.val with hle | hge
    · obtain ⟨c,hc,hj,hl,hh⟩ := momentCover_sound hcr hL hle
      exact ⟨c,hc,hj,hl,fun _ => hh⟩
    · exact ⟨ray,hRay,hjRay,hge,fun h => by rw [h] at hIsRay; contradiction⟩
  · let k := j-3
    have hk : k<13 := by dsimp [k]; omega
    have he : k+3=j := by dsimp [k]; omega
    have hcheck := hMedium k hk
    rw [he] at hcheck
    have hh : (3:Fr).val=3 := by change (⟨3,1⟩:Fr).val=3; norm_num
    obtain ⟨c,hc,hj,hl,hh⟩ := momentCover_sound hcheck hL
      (by rw [hh]; exact hL' (by omega))
    exact ⟨c,hc,hj,hl,fun _ => hh⟩

def group (m g : Fr) := momentBlocks.filter (fun b => b.massCap.same m && b.coeff.same g)

def checkGroup (m g last : Fr) :=
  !(group m g).isEmpty && intervalsCover MomentBlock.lo MomentBlock.hi last 0 (group m g)

lemma checkGroup_sound {m g last : Fr} (h : checkGroup m g last=true) {k : ℝ}
    (hk : 0≤k) (hk' : k≤last.val) :
    ∃ b∈momentBlocks, b.massCap.val=m.val ∧ b.coeff.val=g.val ∧
      k∈Icc b.lo.val b.hi.val := by
  simp only [checkGroup,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
  obtain ⟨b,hb,hb'⟩ := intervalsCover_sound_nonempty (by simpa using h.1) h.2
    (by simpa only [Fr.val_zero] using hk) hk'
  simp only [group,List.mem_filter,Bool.and_eq_true,Fr.same_iff] at hb
  exact ⟨b,hb.1,hb.2.1,hb.2.2,hb'⟩

end MomentBlock

end
end SingularValueBounds.KL.GeneralUpper
