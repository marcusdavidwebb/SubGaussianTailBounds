import SingularValueBounds.Manuscript.Construction
import SingularValueBounds.Manuscript.Tails

/-! # §2, application of Lemma 2.1 to the random barriers

`ShiftBound` quantifies over the entire deterministic input to the lemma.
The implication uses that same constant in the potential and in the MGF.
-/

open Matrix MeasureTheory ProbabilityTheory Real

noncomputable section
namespace SubGaussian.Manuscript
universe u

/-- Lemma 2.1, with the unique shifts defined and characterised in Shifts.
The two signs correspond to false (lower) and true (upper). -/
def ShiftBound (C : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] (a : Ω → Fin n → ℝ) (R : SqMat n) (K L ε θ : ℝ),
    1 ≤ K → L = log (exp 1 * K) →
    NLAlib.IsIsotropic a μ → NLAlib.IsSubgaussianVector a ⟨K^2, sq_nonneg K⟩ μ →
    R.PosDef → 0 < ε → potential (C * L) R ≤ ε →
    0 ≤ θ → θ ≤ 1 / (C * K^2 * L) → ∀ upper : Bool,
    let Y := fun ω => exp (θ * deviation upper (K^2 * ε) 1 (shift upper R (a ω)))
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ exp (C * K^2 * L * θ^2)

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} [NeZero n] {A : Ω → Matrix (Fin m) (Fin n) ℝ} {C K L ε θ : ℝ}

/-- Weight e^(θ S_k) of the kth state. -/
def weight (upper : Bool) (p θ : ℝ) (k : ℕ) (z : State n) :=
  exp (θ * deviation upper p k z.2.1)

theorem weight_update (upper : Bool) (p θ c ε : ℝ) (k : ℕ) (z : State n) (a : Fin n → ℝ) :
    weight upper p θ (k+1) (advance upper c ε z a) =
      exp (θ * deviation upper p 1 (shift upper z.1 a)) * weight upper p θ k z := by
  unfold weight
  rw [← exp_add]
  congr 1
  cases upper <;> simp [deviation, advance] <;> ring

/-- §2, integrated form of the conditional exponential estimate. -/
theorem sum_shifts (hs : ShiftBound.{u} C) (hc : 0 < C * L)
    (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) ⟨K^2, sq_nonneg K⟩ μ)
    (hK : 1 ≤ K) (hL : L = log (exp 1 * K)) (he : 0 < ε) (upper : Bool)
    (ht : 0 < θ) (ht' : θ ≤ 1 / (C * K^2 * L)) (l : List (Fin m)) (hl : l.Nodup) :
    let Z := fun ω => walk (advance upper (C * L) ε) (start n (C * L) ε) (fun i => A ω i) l
    let W := fun ω => weight upper (K^2 * ε) θ l.length (Z ω)
    Integrable W μ ∧ (∫ ω, W ω ∂μ) ≤ exp (l.length * (C * K^2 * L) * θ^2) := by
  let w := weight (n := n) upper (K^2 * ε) θ
  have hm (k : ℕ) : Measurable (w k) := by
    change Measurable (fun z : State n => exp (θ * deviation upper (K^2 * ε) k z.2.1))
    cases upper <;> simp only [deviation, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hz : w 0 (start n (C * L) ε) = 1 := by
    cases upper <;> simp [w, weight, deviation, start]
  rw [mul_assoc (l.length : ℝ), exp_nat_mul]
  refine walk_bound hi (fun i => (hsg i).aemeasurable) (measurable_advance upper hc he)
    w hm (fun _ _ => (exp_pos _).le) hz (exp_pos _).le ?_ l hl
  intro i t x
  let z := walk (advance upper (C * L) ε) (start n (C * L) ε) x t
  have hb := construct_barriers upper hc he x t
  obtain ⟨hint, hbound⟩ := hs μ (fun ω => A ω i) z.1 K L ε θ hK hL
    (hiso i) (hsg i) hb.pd he hb.potential_le ht.le ht' upper
  dsimp only [w]
  simp_rw [weight_update]
  rw [integral_mul_const]
  exact ⟨hint.mul_const _, mul_le_mul_of_nonneg_right hbound (exp_pos _).le⟩

/-- The common distance term d. The Frobenius contribution is counted
twice, once for the initial barrier and once for corrections. -/
def edge (n : ℕ) (K c : ℝ) := K * √((n : ℝ) + 2*c*√n)

omit [NeZero n] in
theorem total_distance (hK : 1 ≤ K) (hc : 0 < C * L) (he : 0 < ε) :
    distance n (C * L) ε + C * L * √n / ε = edge n K (C * L)^2 / (K^2 * ε) := by
  have hk : 0 < K := by linarith
  rw [edge, mul_pow, sq_sqrt (by positivity), distance]
  field_simp
  ring

def extreme (upper : Bool) (A : Matrix (Fin m) (Fin n) ℝ) :=
  if upper then NLAlib.singularValues A 0 else NLAlib.singularValues A (n-1)

/-- The barrier estimate for either tail and every positive value of p. -/
theorem process_bound (hs : ShiftBound.{u} C) (hc : 0 < C * L)
    (hi : iIndepFun (fun i ω => A ω i) μ)
    (hiso : ∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ)
    (hsg : ∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) ⟨K^2, sq_nonneg K⟩ μ)
    (hK : 1 ≤ K) (hL : L = log (exp 1 * K)) (upper : Bool) :
    ProcessBound μ upper m (C * K^2 * L) (edge n K (C * L)) (fun ω => extreme upper (A ω)) := by
  intro p hp
  have hk : 0 < K := by linarith
  let ε := p / K^2
  have he : 0 < ε := by unfold ε; positivity
  have heq : K^2 * ε = p := mul_div_cancel₀ p (by positivity)
  let l := (List.finRange m).reverse
  let z := fun ω => walk (advance upper (C * L) ε) (start n (C * L) ε) (fun i => A ω i) l
  have hb (ω) := construct_barriers upper hc he (fun i => A ω i) l
  refine ⟨fun ω => (z ω).2.1, fun ω => (hb ω).nonneg, ?_, ?_⟩
  · intro ω
    have hsep := terminal_separation (A ω) (barrier_separation (hb ω))
    have hcost : distance n (C*L) ε + (z ω).2.2 ≤ edge n K (C*L)^2 / p := by
      rw [← heq, ← total_distance hK hc he]
      exact add_le_add le_rfl (sum_corrections hc he (hb ω))
    change (if upper then NLAlib.singularValues (A ω) 0 ^ 2 <
      (z ω).2.1 + (distance n (C*L) ε + (z ω).2.2)
      else (z ω).2.1 - (distance n (C*L) ε + (z ω).2.2) <
        NLAlib.singularValues (A ω) (n-1) ^ 2) at hsep
    cases upper <;> simp only [extreme, Bool.false_eq_true, ↓reduceIte] at hsep ⊢ <;> linarith
  · intro x θ _ ht ht'
    have h := sum_shifts hs hc hi hiso hsg hK hL he upper ht ht' l
      (by simpa only [l, List.nodup_reverse] using List.nodup_finRange m)
    have hl : l.length = m := by simp [l]
    dsimp only [weight] at h
    rw [heq, hl] at h
    exact exponential_markov ht h.1 h.2 x

end SubGaussian.Manuscript
