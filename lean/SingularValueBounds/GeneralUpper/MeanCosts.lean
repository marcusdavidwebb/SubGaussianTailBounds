import SingularValueBounds.GeneralUpper.EnvelopeCheck

/-! Summing the spectral estimates and controlling the weighted prefactor. -/
open Real Set
namespace SingularValueBounds.KL.GeneralUpper
noncomputable section

variable {ι : Type*} [Fintype ι]
def A (p : ι → ℝ) (s α : ℝ) (i : ι) := tilt s α (normalizedUpperMean p) (p i)
def J (p : ι → ℝ) (s α : ℝ) :=
  ∑ i, (-log (1-A p s α i)/2 - s*p i)
def W (p : ι → ℝ) (s : ℝ) := ∑ i, (p i)^2/(1-A p s 0 i)
def R (p : ι → ℝ) (s l : ℝ) :=
  ∑ i, residualCost (2*l*(p i)^2) (A p s 0 i)/2

lemma cost_eq (p : ι → ℝ) (s h y l : ℝ) :
    cost p s 0 1 h y l = J p s 0 + h*W p s + y*R p s l := by
  unfold cost price J W R A
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma cost_plain (p : ι → ℝ) (s α : ℝ) : cost p s α 1 0 0 0 = J p s α := by
  simp [cost,price,J,A]

lemma residual_le {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (h₂ : ∑ i, (p i)^2 = 1) {s l r a b m B d z : ℝ} (hr : ∀ i, p i ≤ r) (hm : mass p ≤ m)
    (hs : 0 ≤ s) (hl : 0 ≤ l) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (ha : normalizedUpperMean p ∈ Icc a b) (hg : ∀ i, A p s 0 i < 1)
    (hsup : support s 0 0 0 1 l r a m (B-d*(b-a)) d z) :
    R p s l ≤ B := by
  have h (i : ι) : residualCost (2*l*(p i)^2) (A p s 0 i)/2 ≤
      (p i)^2 * (B + d*(p i-normalizedUpperMean p) + z*(phi (p i)-m)) := by
    obtain ⟨h₁,h₀,hcost⟩ := hsup (p i) (hp i) (hr i)
    have ht := h₀.resolve_left one_ne_zero
    have hcmp : tilt s 0 a (p i) ≤ A p s 0 i := by
      unfold A tilt
      gcongr
      exact ha.1
    have hle := antitone_residual (show 0 ≤ 2*l*(p i)^2 by positivity)
      (show tilt s 0 a (p i) ∈ Ioo (0:ℝ) 1 from ⟨ht,h₁⟩)
      (show A p s 0 i ∈ Ioo (0:ℝ) 1 from ⟨ht.trans_le hcmp,hg i⟩) hcmp
    simp only [price, zero_mul, zero_add, one_mul] at hcost
    linarith only [hle,hcost,
      mul_le_mul_of_nonneg_left ha.2 (show 0 ≤ d*(p i)^2 by positivity)]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans ?_
  have hid (i : ι) : (p i)^2 * (B + d*(p i-normalizedUpperMean p)+z*(phi (p i)-m)) =
      (B-d*normalizedUpperMean p-z*m)*(p i)^2 + d*(p i)^3 + z*((p i)^2*phi (p i)) := by ring
  simp only [hid, Finset.sum_add_distrib, ← Finset.mul_sum, h₂]
  change (B-d*normalizedUpperMean p-z*m)*1+d*normalizedUpperMean p+z*mass p ≤ B
  linarith [mul_le_mul_of_nonneg_left hm hz]

private lemma exp_chord {L U r k : ℝ} (hl : L < U) (hr : r ∈ Icc L U)
    (h : exp (U-1) - exp (L-1) ≤ k*(U-L)) :
    exp (r-1) ≤ exp (L-1)+k*(r-L) := by
  rw [← segment_eq_Icc hl.le] at hr
  obtain ⟨a,b,ha,hb,hs,he⟩ := hr
  have hc := convexOn_exp.2 (mem_univ (L-1)) (mem_univ (U-1)) ha hb hs
  simp only [smul_eq_mul] at hc he
  rw [show a*(L-1)+b*(U-1) = r-1 by linarith] at hc
  linarith only [hc, mul_le_mul_of_nonneg_left h hb,
    congrArg (fun x => x*exp (L-1)) hs, congrArg (fun x => k*x) he,
    congrArg (fun x => k*L*x) hs]

lemma weighted_prefactor {j w r l d y B₀ B₁ L U P : ℝ}
    (hw : 0 ≤ w) (hl : 0 < l) (hd : 0 < d)
    (h₀ : j + (1/d)*w ≤ B₀) (h₁ : j + (1/d)*w + y*r ≤ B₁)
    (hR : r ≤ U) (hLU : L < U)
    (hy : exp (U-1) - exp (L-1) ≤ y*(U-L)*l*d)
    (hp₀ : log d-1 + exp (L-1)/(l*d) + B₀ ≤ P)
    (hp₁ : log d-1 + exp (L-1)/(l*d) + (B₁-y*L) ≤ P) :
    j + log (w+exp (r-1)/l) ≤ P := by
  have h := log_le_sub_one_of_pos (show 0 < (w+exp (r-1)/l)/d by positivity)
  rw [log_div (by positivity) hd.ne'] at h
  have ha : (w+exp (r-1)/l)/d = (1/d)*w + exp (r-1)/(l*d) := by ring
  rw [ha] at h
  rcases le_total r L with hrl|hrl
  · have he := div_le_div_of_nonneg_right (exp_le_exp.mpr (sub_le_sub_right hrl 1))
      (show 0 ≤ l*d by positivity)
    linarith
  · have he := exp_chord hLU ⟨hrl,hR⟩ (k:=y*l*d) (by linarith)
    have hh : exp (r-1)/(l*d) ≤ exp (L-1)/(l*d)+y*(r-L) := by
      field_simp
      linarith only [he]
    linarith

end
end SingularValueBounds.KL.GeneralUpper
