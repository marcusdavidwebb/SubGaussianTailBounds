import SingularValueBounds.LowerSupport.Basic

/-! Decimal support data are scaled by 10¹⁰, including the signed height. -/
namespace SingularValueBounds.LowerSupport
open KL

structure Support where
  m0 : ℕ
  m1 : ℕ
  θ : ℕ
  w : ℕ
  d : ℕ
  ν : ℕ
  bound : ℤ

def Support.Valid (r : Support) : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → (∑ i, x i^2) = 1 →
    (r.m0:ℝ)/10^10 ≤ normalizedUpperMean x → normalizedUpperMean x ≤ (r.m1:ℝ)/10^10 →
    (∀ i, 0 < 1-coef (r.θ/10^10) (r.ν/10^10) (normalizedUpperMean x) (x i)) ∧
    (r.d ≠ 0 → ∀ i, 0 < E (r.θ/10^10) 0 (normalizedUpperMean x) (x i)) ∧
    J x (r.θ/10^10) (r.ν/10^10) + (if r.d = 0 then 0 else prior x (r.θ/10^10) (r.d/10^10)) ≤
      (r.bound:ℝ)/10^10 - (r.w:ℝ)/10^10*((∑ i, x i^4)-(normalizedUpperMean x)^2)

end SingularValueBounds.LowerSupport
