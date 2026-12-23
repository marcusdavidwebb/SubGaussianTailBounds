import SingularValueBounds.UnitLower.Moments
import SingularValueBounds.UnitLower.Multiplicity

/-! # Uniform moment bounds and the first rows -/

namespace SubGaussian.UnitLower

open SingularValueBounds SingularValueBounds.KL MeasureTheory Finset

noncomputable section

def envelope (θ s : ℝ) :=
  min (min s (2*halfRoot)) (min (halfRoot+1.1*θ/s) (0.315+12*θ/s))

def mixedEnvelope (θ s q : ℝ) :=
  min (envelope θ s-slack q) (halfRoot*(1-q/2-q^2)+1.1*(1-q/2)*θ/s)

lemma envelope_nonneg {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) : 0 ≤ envelope θ s := by
  have hr := halfRoot_nonneg
  unfold envelope
  positivity

lemma mixed_bounds {s θ q : ℝ} (hs : 1 ≤ s) (hθ : 0 < θ) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    -s ≤ mixedEnvelope θ s q ∧ mixedEnvelope θ s q ≤ envelope θ s := by
  have hp := zero_lt_one.trans_le hs
  have hq := pow_le_one₀ h₀ h₁ (n := 2)
  refine ⟨le_min ?_ ?_, (min_le_left _ _).trans (sub_le_self _ (slack_nonneg h₀))⟩
  · unfold slack
    linarith only [hs, envelope_nonneg hp hθ, hq, h₁]
  · have ha : 0 ≤ 1-q/2 := by linarith
    have hb : 0 ≤ 1.1*(1-q/2)*θ/s := by positivity
    linarith only [ha, hb, hs, halfRoot_bounds.2, mul_nonneg halfRoot_nonneg ha,
      mul_le_mul_of_nonneg_left hq halfRoot_nonneg]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s x u L b ρ θ : ℝ} {U D Y : Ω → ℝ}

namespace Moments

variable (h : Moments μ U D Y s x u L b ρ) (hθ : 0 < θ) (hs : s ≤ θ*ρ)

include h hθ hs

private lemma short :
    (∫ ω, U ω*denom U D Y b ω ∂μ) ≤
      ρ+(halfRoot*(retained x-imbalance x^2) + 1.1*retained x*θ/s) ∧
    (∫ ω, denom U D Y b ω ^ 2 ∂μ) ≤ (ρ+(halfRoot+1.1*θ/s))^2 := by
  have hs₀ := zero_lt_one.trans_le h.shape.hs
  have hρ := hs₀.trans_le h.rho
  have hp := h.shape.p_pos
  have hdiv : 1/ρ ≤ θ/s := (div_le_div_iff₀ hρ hs₀).mpr (by linarith)
  have hc := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 1.1*retained x)
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc] at hc
  constructor
  · refine h.mixed.trans ?_
    linarith only [hc]
  · have hr := halfRoot_nonneg
    refine h.second_short.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have hp' := h.shape.p_bounds.2
    have hc' : 0.6*retained x/ρ ≤ 1.1*retained x/ρ := by gcongr; norm_num
    have hc'' : 1.1*retained x*θ/s ≤ 1.1*θ/s := by
      apply div_le_div_of_nonneg_right _ hs₀.le
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hp') hθ.le
    linarith only [mul_le_mul_of_nonneg_left hp' hr, hc, hc', hc'']

private lemma combined {E : ℝ}
    (hE : E = ∫ ω, U ω*denom U D Y b ω ∂μ) :
    E ≤ ρ+envelope θ s-slack (imbalance x) ∧
    (∫ ω, denom U D Y b ω ^ 2 ∂μ) ≤ (ρ+envelope θ s)^2 := by
  have hs₀ := zero_lt_one.trans_le h.shape.hs
  have hρ := hs₀.trans_le h.rho
  let t := halfRoot + 1.1*θ/s
  have ht : E ≤ ρ+t-slack (imbalance x) := by
    have ht' := (h.short hθ hs).1
    unfold t
    have hc : 1.1*retained x*θ/s ≤ 1.1*θ/s := by
      apply div_le_div_of_nonneg_right _ hs₀.le
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) h.shape.p_bounds.2) hθ.le
    linarith only [hE, ht', h.shape.short_slack, hc]
  unfold envelope
  rcases le_total (min s (2*halfRoot)) (min t (0.315+12*θ/s)) with hmin | hmin
  · rw [min_eq_left hmin, hE]
    exact ⟨h.uniform, h.second_uniform⟩
  rw [min_eq_right hmin]
  rcases le_total t (0.315+12*θ/s) with ht₀ | ht₀
  · rw [min_eq_left ht₀]
    exact ⟨ht, (h.short hθ hs).2⟩
  rw [min_eq_right ht₀, hE]
  have hdiv : 1/ρ ≤ θ/s := (div_le_div_iff₀ hρ hs₀).mpr (by linarith)
  have hl : 20 ≤ ρ := by
    have hsmall : 1/ρ ≤ 1/20 := by
      unfold t at ht₀
      rw [mul_div_assoc, mul_div_assoc] at ht₀
      linarith only [ht₀, hdiv, halfRoot_bounds.2]
    rw [div_le_div_iff₀ hρ (by norm_num)] at hsmall
    linarith
  have h12 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 12)
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc] at h12
  exact ⟨(h.large hl).trans (by linarith only [h12]),
    h.second_large.trans (pow_le_pow_left₀ (by positivity) (by linarith only [h12]) 2)⟩

theorem envelope_bounds :
    (∫ ω, U ω*denom U D Y b ω ∂μ) ≤ ρ+mixedEnvelope θ s (imbalance x) ∧
    (∫ ω, denom U D Y b ω ^ 2 ∂μ) ≤ (ρ+envelope θ s)^2 := by
  obtain ⟨h₁, h₂⟩ := h.combined hθ hs rfl
  refine ⟨?_, h₂⟩
  unfold mixedEnvelope
  rw [add_min]
  exact le_min (by linarith only [h₁]) (h.short hθ hs).1

end Moments

variable {n j : ℕ} {p β : Fin n → ℝ} {O : Matrix.unitaryGroup (Fin n) ℝ}

lemma early_gain {r K : ℝ} (h : Compression p β O b) (hx : 0 ≤ x) (hx' : x^2 = ∑ i, p i ^ 4)
    (hj : 2 ≤ j) (hm : Multiplicity p j) (hK : 0 ≤ K) (hr : 0 < r) (hr' : r < 1)
    (he : n*r^2+4*r+4/j ≤ K^2*(1-r)^2) :
    x^2 ≤ 1/j ∧ b+mixedCost x b ≤ K-r*((∑ i, p i)+K) := by
  obtain ⟨I, hc, w, hw, hI⟩ := hm
  have hj₀ : 2 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj₁ : 0 < (j : ℝ) := by linarith
  obtain ⟨h₁,h₂⟩ := h.toNormalized.repeated I (by omega) hI r
  rw [hc] at h₁
  rw [hc, Fintype.card_fin] at h₂
  have hw₁ : w^2 ≤ 1/j := (le_div_iff₀ hj₁).mpr (by linarith)
  have hw₂ : w ≤ halfRoot := le_of_sq_le_sq
    (hw₁.trans (by rw [halfRoot_sq]; gcongr)) halfRoot_nonneg
  have hx₂ : x^2 ≤ w^2 := hx'.trans_le (h.toNormalized.fourth_upper hw)
  have hw₀ : 0 ≤ w := h.b_nonneg.trans (h.b_le hw)
  have ht := (h.shape hx hx').cost_max hw₂ (h.b_le hw) (le_of_sq_le_sq hx₂ hw₀)
  have h₃ : 2*w+r*(∑ i, p i) ≤ K*(1-r) :=
    le_of_sq_le_sq ((h₂.trans he).trans_eq (mul_pow _ _ _).symm)
      (mul_nonneg hK (sub_nonneg.mpr hr'.le))
  exact ⟨hx₂.trans hw₁, by linarith only [ht, h₃, h.b_le hw]⟩

end
end SubGaussian.UnitLower
