import SingularValueBounds.GeneralUpper.MeanConvex
import SingularValueBounds.GeneralUpper.BarrierData

/-!
# Spectral majorants with a cubic mean and a mass constraint
-/
open Real Set
namespace SingularValueBounds.KL.GeneralUpper
noncomputable section

def tilt (s α m x : ℝ) := 2*s*(x + m*x^2 - 2*x^3) + 2*α*x^2
def phi (x : ℝ) := 1 - (max (1-4*x) 0)^2

def price (s j h y l x A : ℝ) :=
  j*(-log (1-A)/2 - s*x) + h*x^2*(1/(1-A)) + y*residualCost (2*l*x^2) A/2

def support (s α j h y l r a m B d z : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ r →
    let A := tilt s α a x
    A < 1 ∧ (y = 0 ∨ 0 < A) ∧
      price s j h y l x A ≤ x^2*(B+d*(x-a)+z*(phi x-m))

private lemma bary_pos {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) : 0 < u*a+v*b := by
  rcases hu.eq_or_lt with h|h
  · have hv' : 0 < v := by linarith
    positivity
  · positivity

private lemma price_chord {u v A B s j h y l x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u+v=1) (ha : A < 1) (hb : B < 1) (hA : y=0 ∨ 0 < A)
    (hB : y=0 ∨ 0 < B) (hy : 0 ≤ y) (hj : y ≤ j) (hh : 0 ≤ h) (hl : 0 ≤ l) :
    price s j h y l x (u*A+v*B) ≤ u*price s j h y l x A + v*price s j h y l x B := by
  have he : u*(1-A)+v*(1-B) = 1-(u*A+v*B) := by linarith
  have hi := chord_inv hu hv hs (sub_pos.mpr ha) (sub_pos.mpr hb)
  rw [he] at hi
  have ht := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr (sub_pos.mpr ha)) (mem_Ioi.mpr (sub_pos.mpr hb)) hu hv hs
  simp only [smul_eq_mul,he] at ht
  have hc : y * jointCost (2*l*x^2) (u*A+v*B) ≤
      y * (u * jointCost (2*l*x^2) A + v * jointCost (2*l*x^2) B) := by
    by_cases h0 : y = 0
    · simp [h0]
    have h := (convex_joint (show 0 ≤ 2*l*x^2 by positivity)).2
      (show A ∈ Ioo (0:ℝ) 1 from ⟨hA.resolve_left h0,ha⟩)
      (show B ∈ Ioo (0:ℝ) 1 from ⟨hB.resolve_left h0,hb⟩) hu hv hs
    exact mul_le_mul_of_nonneg_left h hy
  unfold price residualCost
  linarith only [hc, mul_le_mul_of_nonneg_left hi (show 0 ≤ h*x^2 by positivity),
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hj),
    congrArg (fun w : ℝ => w*j*s*x) hs]

set_option maxHeartbeats 1000000 in
lemma interpolate_support {s α j h y l r a b m B d z₀ z₁ u : ℝ}
    (h₀ : support s α j h y l r a m B d z₀)
    (h₁ : support s α j h y l r b m B d z₁)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hy : 0 ≤ y) (hj : y ≤ j)
    (hh : 0 ≤ h) (hl : 0 ≤ l) (hu : u ∈ Icc a b) :
    ∃ z, 0 ≤ z ∧ support s α j h y l r u m B d z := by
  rw [← segment_eq_Icc (hu.1.trans hu.2)] at hu
  obtain ⟨v,w,hv,hw,hvw,he⟩ := hu
  simp only [smul_eq_mul] at he
  refine ⟨v*z₀+w*z₁, by positivity, ?_⟩
  intro x hx hr
  obtain ⟨ha,hA,hpa⟩ := h₀ x hx hr
  obtain ⟨hb,hB,hpb⟩ := h₁ x hx hr
  have heq : tilt s α u x = v*tilt s α a x + w*tilt s α b x := by
    unfold tilt
    linarith only [congrArg (fun c : ℝ => 2*s*c*x^2) he,
      congrArg (fun c : ℝ => c*(2*s*(x-2*x^3)+2*α*x^2)) hvw]
  dsimp only
  rw [heq]
  refine ⟨?_,?_,?_⟩
  · linarith only [bary_pos (sub_pos.mpr ha) (sub_pos.mpr hb) hv hw hvw, hvw]
  · by_cases h0 : y=0
    · exact Or.inl h0
    exact Or.inr (bary_pos (hA.resolve_left h0) (hB.resolve_left h0) hv hw hvw)
  refine (price_chord hv hw hvw ha hb hA hB hy hj hh hl).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hpa hv, mul_le_mul_of_nonneg_left hpb hw,
    congrArg (fun c : ℝ => c*d*x^2) he, congrArg (fun c : ℝ => c*x^2*(B+d*x)) hvw]

variable {ι : Type*} [Fintype ι]

def cost (p : ι → ℝ) (s α j h y l : ℝ) :=
  ∑ i, price s j h y l (p i) (tilt s α (normalizedUpperMean p) (p i))

lemma sum_support {p : ι → ℝ} (hp : ∀ i, 0 < p i) (h₂ : ∑ i, (p i)^2 = 1)
    {s α j h y l r m B d z : ℝ} (hr : ∀ i, p i ≤ r) (hm : mass p ≤ m)
    (hsup : support s α j h y l r (normalizedUpperMean p) m B d z) (hz : 0 ≤ z) :
    cost p s α j h y l ≤ B := by
  have hid (i : ι) : (p i)^2 * (B + d*(p i-normalizedUpperMean p)+z*(phi (p i)-m)) =
      (B-d*normalizedUpperMean p-z*m)*(p i)^2 + d*(p i)^3 + z*((p i)^2*phi (p i)) := by ring
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hsup (p i) (hp i) (hr i)).2.2)).trans ?_
  simp only [hid, Finset.sum_add_distrib, ← Finset.mul_sum, h₂]
  change (B-d*normalizedUpperMean p-z*m)*1+d*normalizedUpperMean p+z*mass p ≤ B
  linarith [mul_le_mul_of_nonneg_left hm hz]

end
end SingularValueBounds.KL.GeneralUpper
