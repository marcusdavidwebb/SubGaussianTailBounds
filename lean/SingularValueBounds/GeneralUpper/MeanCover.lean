import SingularValueBounds.GeneralUpper.MeanRectangle

/-! Verified coverage of parameter rectangles, including the final unbounded range. -/
open MeasureTheory Real Set
namespace SingularValueBounds.KL.GeneralUpper

structure Strip where
  stop : Fr
  cells : List Rectangle

def coverLog (m g top a b : Fr) : Fr → List Rectangle → Bool
  | _, [] => false
  | lo, w::ws =>
    w.a.same a && w.b.same b && w.lo.same lo && w.check m g top &&
    (w.hi.same 0 || coverLog m g top a b w.hi ws)

def coverMean (m g top : Fr) : Fr → List Strip → Bool
  | start, [] => Fr.le 0 start && (Fr.le (m^3) (start^2) || Fr.le (top*m) start)
  | start, s::ss => coverLog m g top start s.stop 1 s.cells && coverMean m g top s.stop ss

def checkProfile (m g top : Fr) (ss : List Strip) :=
  Fr.le (1/Fr.nat 16) m && Fr.le (1/Fr.nat 4) top && coverMean m g top 0 ss

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : ι → ℝ} {Y : Ω → ι → ℝ} {X : Ω → ℝ} {L p g q : ℝ}

private lemma coverLog_sound {m c top a b lo : Fr} {ws : List Rectangle}
    (h : coverLog m c top a b lo ws = true) (D : ShiftData μ x Y X L p c.val q)
    (hm0 : 1/16 ≤ m.val) (hm : mass x ≤ m.val) (ht : spectralTop x ≤ top.val)
    (ha : normalizedUpperMean x ∈ Icc a.val b.val) (hl : lo.val ≤ L) :
    (∫ ω, X ω ∂μ) ≤ p := by
  induction ws generalizing lo with
  | nil => simp [coverLog] at h
  | cons w ws ih =>
    simp only [coverLog,Bool.and_eq_true,Bool.or_eq_true,Fr.same_iff,Fr.val_zero] at h
    obtain ⟨⟨⟨⟨ha',hb'⟩,hlo⟩,hc⟩,hh⟩ := h
    by_cases hhi : w.hi.val = 0 ∨ L ≤ w.hi.val
    · exact Rectangle.sound hc D hm0 hm ht (by rw [ha',hb']; exact ha)
        (hlo.le.trans hl) hhi
    · push Not at hhi
      exact ih (hh.resolve_left hhi.1) hhi.2.le

private lemma end_mean {m top b : ℝ} (hx : ∀ i, 0 < x i)
    (hm0 : 1/16 ≤ m) (hm : mass x ≤ m) (ht0 : 1/4 ≤ top) (ht : spectralTop x ≤ top)
    (hb : 0 ≤ b) (hend : m^3 ≤ b^2 ∨ top*m ≤ b) :
    normalizedUpperMean x ≤ b := by
  have hx' := fun i => (hx i).le
  rcases hend with h|h
  · have hm' : 0 ≤ m := by linarith
    have ht' := mass_spectralTop_sq hx' hm0 hm
    have ht₀ : 1/4 ≤ √m := by rw [Real.le_sqrt (by norm_num) hm']; linarith
    have htx : spectralTop x ≤ √m := by
      have hn : 0 ≤ spectralTop x := by
        obtain ⟨i,hi⟩ := spectralTop_exists x
        exact hi.symm ▸ hx' i
      exact (Real.le_sqrt hn hm').mpr ht'
    refine (mass_spectral_caps hx' ht₀ (fun i => (spectralTop_coord i).trans htx) hm).1.trans ?_
    apply (sq_le_sq₀ (by positivity) hb).mp
    rw [mul_pow, Real.sq_sqrt hm']
    linarith
  · exact (mass_spectral_caps hx' ht0 (fun i => (spectralTop_coord i).trans ht) hm).1.trans
      (by linarith)

theorem profile_sound {m c top : Fr} {ss : List Strip}
    (h : checkProfile m c top ss = true)
    (D : ShiftData μ x Y X L p c.val q) (hm : mass x ≤ m.val)
    (ht : spectralTop x ≤ top.val) : (∫ ω, X ω ∂μ) ≤ p := by
  simp only [checkProfile,Bool.and_eq_true,Fr.le_iff,Fr.val_div,Fr.val_nat,
    Fr.val_one,Nat.cast_ofNat] at h
  obtain ⟨⟨hm0,ht0⟩,hc⟩ := h
  suffices ∀ start : Fr, coverMean m c top start ss = true →
      start.val < normalizedUpperMean x → (∫ ω, X ω ∂μ) ≤ p by
    exact this 0 hc (by rw [Fr.val_zero]; exact Finset.sum_pos (fun i _ => pow_pos (D.hx i) _) Finset.univ_nonempty)
  clear hc
  intro start hh hs
  induction ss generalizing start with
  | nil =>
    simp only [coverMean, Bool.and_eq_true, Bool.or_eq_true, Fr.le_iff, Fr.val_zero,
      Fr.val_pow, Fr.val_mul] at hh
    have he := end_mean D.hx hm0 hm ht0 ht hh.1 hh.2
    exact False.elim (by linarith)
  | cons s ss ih =>
    rw [coverMean,Bool.and_eq_true] at hh
    rcases le_or_gt (normalizedUpperMean x) s.stop.val with h|h
    · exact coverLog_sound hh.1 D hm0 hm ht ⟨hs.le,h⟩ (by rw [Fr.val_one]; exact D.hL)
    exact ih _ hh.2 h

end SingularValueBounds.KL.GeneralUpper
