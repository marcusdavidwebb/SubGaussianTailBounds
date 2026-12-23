import SingularValueBounds.GeneralUpper.MomSpectral

open Set
open scoped BigOperators

namespace SingularValueBounds.KL.GeneralUpper

noncomputable section

set_option maxHeartbeats 1000000

def spectralCurveFr (s m a c d rho : Fr) : Curve Fr :=
  ⟨2*s*a,2*s,2*s*c,-2*s*d,-2*s*rho,2*s,2*s*m,-4*s,1,0,0,0,false⟩

lemma spectralCurveFr_val (s m a c d rho : Fr) :
    (spectralCurveFr s m a c d rho).map Fr.val =
      spectralCurve s.val m.val a.val c.val d.val rho.val := by
  have h2 : (2:Fr).val = 2 := by change (⟨2,1⟩:Fr).val = 2; norm_num
  have h4 : (4:Fr).val = 4 := by change (⟨4,1⟩:Fr).val = 4; norm_num
  simp only [spectralCurveFr,spectralCurve,Curve.map,Fr.val_mul,Fr.val_neg,
    h2,h4,Fr.val_one,Fr.val_zero]

lemma coordBound_of_verified {s m a c d rho lo hi : Fr} {e : Curve.Evidence}
    (hv : (spectralCurveFr s m a c d rho).verify lo hi e = true)
    (hs : 0 < s.val) {x : ℝ} (hx : x ∈ Icc lo.val hi.val) :
    coordBound s.val m.val x (a.val+x+c.val*x^2-d.val*x^3-rho.val*x^4) := by
  have h := Curve.verify_sound hv x hx
  rw [spectralCurveFr_val] at h
  exact coordBound_of_curve hs h

structure AffineMomPiece where
  lo : Fr
  hi : Fr
  left : Fr
  right : Fr
  slope : Fr
  leftRest : Curve.Evidence
  rightRest : Curve.Evidence
  leftTop : Curve.Evidence
  rightTop : Curve.Evidence

def momS : Fr := ⟨21,20⟩

lemma momS_pos : 0 < momS.val := by norm_num [momS]

def AffineMomPiece.check (lo hi r J rho : Fr) (p : AffineMomPiece) : Bool :=
  p.lo.lt p.hi &&
  (spectralCurveFr momS p.lo 0 p.left p.slope rho).verify 0 r p.leftRest &&
  (spectralCurveFr momS p.hi 0 p.right p.slope rho).verify 0 r p.rightRest &&
  (spectralCurveFr momS p.lo (J-p.left+p.slope*p.lo) p.left p.slope rho).verify lo hi p.leftTop &&
  (spectralCurveFr momS p.hi (J-p.right+p.slope*p.hi) p.right p.slope rho).verify lo hi p.rightTop

def intervalsCover {A : Type*} (lo hi : A → Fr) (last : Fr) : Fr → List A → Bool
  | start, [] => last.le start
  | start, p::ps => (lo p).le start && start.le (hi p) && intervalsCover lo hi last (hi p) ps

theorem intervalsCover_sound {A : Type*} {lo hi : A → Fr} {last start : Fr} {ps : List A}
    (h : intervalsCover lo hi last start ps = true) {x : ℝ}
    (hx : start.val ≤ x) (hxt : x ≤ last.val) :
    x = start.val ∨ ∃ p ∈ ps, x ∈ Icc (lo p).val (hi p).val := by
  induction ps generalizing start with
  | nil =>
    left
    exact le_antisymm (hxt.trans ((Fr.le_iff _ _).mp h)) hx
  | cons p ps ih =>
    simp only [intervalsCover,Bool.and_eq_true,Fr.le_iff] at h
    obtain ⟨⟨hp,hp'⟩,ht⟩ := h
    by_cases hxp : x ≤ (hi p).val
    · exact Or.inr ⟨p,List.mem_cons_self,⟨hp.trans hx,hxp⟩⟩
    · rcases ih ht (le_of_not_ge hxp) with he | ⟨q,hq,hxq⟩
      · exact (hxp he.le).elim
      · exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,hxq⟩

structure AffineMomRow where
  lo : Fr
  hi : Fr
  radius : Fr
  bound : Fr
  rho : Fr
  meanCap : Fr
  pieces : List AffineMomPiece

def AffineMomRow.check (r : AffineMomRow) : Bool :=
  (0:Fr).le r.rho &&
    intervalsCover AffineMomPiece.lo AffineMomPiece.hi r.meanCap 0 r.pieces &&
    r.pieces.all (AffineMomPiece.check r.lo r.hi r.radius r.bound r.rho)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem AffineMomRow.sound {r : AffineMomRow} (hr : r.check = true)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) (h2 : ∑ i,x i^2=1) (top : ι)
    (htop : x top ∈ Icc r.lo.val r.hi.val)
    (hrest : ∀ i, i ≠ top → x i ≤ r.radius.val)
    (hm : normalizedUpperMean x ≤ r.meanCap.val) :
    (∀ i, 0 < 1-2*momS.val*normalizedUpperEigenvalue x i) ∧
      spectralLogCost momS.val x ≤ momS.val*(r.bound.val-r.rho.val*(x top)^4) := by
  simp only [AffineMomRow.check,Bool.and_eq_true,Fr.le_iff,Fr.val_zero,List.all_eq_true] at hr
  obtain ⟨⟨hρ,hcover⟩,hchecked⟩ := hr
  have hmean : 0 < normalizedUpperMean x := Finset.sum_pos
    (fun i _ => pow_pos (hx i) 3) Finset.univ_nonempty
  rcases intervalsCover_sound hcover (show (0:Fr).val ≤ normalizedUpperMean x by simpa using hmean.le) hm with
    he | ⟨piece,hpiece,hmeanPiece⟩
  · simp at he
    exact (hmean.ne' he).elim
  have hv := hchecked piece hpiece
  simp only [AffineMomPiece.check,Bool.and_eq_true,Fr.lt_iff] at hv
  obtain ⟨⟨⟨⟨hlr,hleft⟩,hright⟩,htopLeft⟩,htopRight⟩ := hv
  have h0 (i : ι) (hi : i ≠ top) : x i ∈ Icc (0:Fr).val r.radius.val := by
    exact ⟨by simpa using (hx i).le,hrest i hi⟩
  obtain ⟨hg, hb⟩ := spectralLogCost_affine h2 momS_pos hlr hmeanPiece.1 hmeanPiece.2 top
    (fun i hi => by simpa only [Fr.val_zero,zero_add] using
      coordBound_of_verified hleft momS_pos (h0 i hi))
    (fun i hi => by simpa only [Fr.val_zero,zero_add] using
      coordBound_of_verified hright momS_pos (h0 i hi))
    (by simpa only [Fr.val_add,Fr.val_sub,Fr.val_mul] using
      coordBound_of_verified htopLeft momS_pos htop)
    (by simpa only [Fr.val_add,Fr.val_sub,Fr.val_mul] using
      coordBound_of_verified htopRight momS_pos htop)
  refine ⟨hg,hb.trans ?_⟩
  have h := Finset.single_le_sum (fun i _ => pow_nonneg (hx i).le 4) (Finset.mem_univ top)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left h hρ) _) momS_pos.le

structure DirectMomRow where
  lo : Fr
  hi : Fr
  radius : Fr
  meanCap : Fr
  exponent : Fr
  bound : Fr
  envelope : Fr
  rest : Curve.Evidence
  top : Curve.Evidence

def DirectMomRow.check (r : DirectMomRow) : Bool :=
  (0:Fr).lt r.meanCap && (0:Fr).lt r.exponent &&
    (spectralCurveFr r.exponent r.meanCap 0 r.envelope 0 0).verify 0 r.radius r.rest &&
    (spectralCurveFr r.exponent r.meanCap (r.bound-r.envelope) r.envelope 0 0).verify r.lo r.hi r.top

lemma coordBound_mono {s m b x T : ℝ} (hs : 0 < s) (hm : m ≤ b)
    (h : coordBound s b x T) : coordBound s m x T := by
  have hgap : comparisonGap s b x ≤ comparisonGap s m x := by
    unfold comparisonGap
    nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ 2*s*x^2 from by positivity)]
  exact ⟨h.1.trans_le hgap,
    (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log h.1 hgap)) (by positivity)).trans h.2⟩

omit [Nonempty ι] in
theorem DirectMomRow.sound {r : DirectMomRow} (hr : r.check = true)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h2 : ∑ i,x i^2=1) (top : ι)
    (htop : x top ∈ Icc r.lo.val r.hi.val)
    (hrest : ∀ i, i ≠ top → x i ≤ r.radius.val)
    (hm : normalizedUpperMean x ≤ r.meanCap.val) :
    (∀ i, 0 < 1-2*r.exponent.val*normalizedUpperEigenvalue x i) ∧
      spectralLogCost r.exponent.val x ≤ r.exponent.val*r.bound.val := by
  simp only [DirectMomRow.check,Bool.and_eq_true,Fr.lt_iff,Fr.val_zero] at hr
  obtain ⟨⟨⟨hcap,hs⟩,hrestCert⟩,htopCert⟩ := hr
  have hright (i : ι) (hi : i ≠ top) :
      coordBound r.exponent.val r.meanCap.val (x i) (x i+r.envelope.val*x i^2) := by
    simpa only [Fr.val_zero,zero_add,zero_mul,sub_zero] using
      coordBound_of_verified hrestCert hs ⟨by simpa using hx i,hrest i hi⟩
  have hrightTop : coordBound r.exponent.val r.meanCap.val (x top)
      (r.bound.val-r.envelope.val+x top+r.envelope.val*x top^2) := by
    simpa only [Fr.val_zero,Fr.val_sub,zero_mul,sub_zero] using
      coordBound_of_verified htopCert hs htop
  have h := spectralLogCost_affine h2 hs hcap (normalized_upper_mean_bounds hx h2).1 hm top
    (slope := 0) (rho := 0) (A := r.envelope.val) (B := r.envelope.val)
    (fun i hi => by
      simpa only [zero_mul,sub_zero] using coordBound_mono hs hcap.le (hright i hi))
    (fun i hi => by simpa only [zero_mul,sub_zero] using hright i hi)
    (by simpa only [zero_mul,zero_add,add_zero,sub_zero] using
      coordBound_mono hs hcap.le hrightTop)
    (by simpa only [zero_mul,add_zero,sub_zero] using hrightTop)
  simpa only [zero_mul,sub_zero] using h

end
end SingularValueBounds.KL.GeneralUpper
