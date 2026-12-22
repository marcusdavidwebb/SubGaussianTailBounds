import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cancellation and the finite perturbation sum -/

namespace SubGaussian.UpperTails

section Perturbation

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The order-j sum over distinct row indices in S. The functional F
also accepts multisets so that indices can repeat in the Newton identity. -/
noncomputable def shiftedElementary (F : Multiset ι → ℝ) (S : Finset ι) (j : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard j, F T.val

/-- The three contributions from the centred block, one scalar insertion
or a pair of cross insertions, respectively. -/
noncomputable def perturbationCoeff {m : ℕ} (F : Multiset (Fin m) → ℝ)
    (G : Fin m → Multiset (Fin m) → ℝ) (H : Fin m → Fin m → Multiset (Fin m) → ℝ)
    (j : ℕ) : ℝ :=
  shiftedElementary F univ j +
    (if 1 ≤ j then ∑ i, shiftedElementary (G i) (univ.erase i) (j-1) else 0) +
    (if 2 ≤ j then ∑ i, ∑ k ∈ Ioi i,
      shiftedElementary (H i k) ((univ.erase i).erase k) (j-2) else 0)

/-- A bound on the absolute value of a symmetric multilinear expression
and the cancellation coming from the centred argument. -/
structure CentredBound (t : ι → ℝ) (F : Multiset ι → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  norm : ∀ s, |F s| ≤ c * (s.map t).prod
  cancel : ∀ s, (∑ i, F (i ::ₘ s)) = 0

end Perturbation

section PerturbationMass

open Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

variable {F : Multiset ι → ℝ} {S : Finset ι} {i : ι} {c : ℝ} {t : ι → ℝ}

private noncomputable def mark (i : ι) (F : Multiset ι → ℝ) (s : Multiset ι) :=
  F (i ::ₘ s)

omit [DecidableEq ι] in
private lemma mark_bound (h : CentredBound t F c) (hi : 0 ≤ t i) :
    CentredBound t (mark i F) (c*t i) := by
  refine ⟨mul_nonneg h.nonneg hi, fun s => ?_, fun s => ?_⟩
  · simpa only [Multiset.map_cons, Multiset.prod_cons, mul_assoc, mark] using h.norm (i ::ₘ s)
  · unfold mark
    simp_rw [Multiset.cons_swap i]
    exact h.cancel _

omit [DecidableEq ι] [Fintype ι] in
@[simp] lemma shiftedElementary_zero (F : Multiset ι → ℝ) (S : Finset ι) :
    shiftedElementary F S 0 = F 0 := by simp [shiftedElementary]

omit [Fintype ι] in
private lemma marked_subsets (F : Multiset ι → ℝ) (hi : i ∈ S) (j : ℕ) :
    shiftedElementary (mark i F) (S.erase i) j =
      ∑ T ∈ S.powersetCard (j+1), if i ∈ T then F T.val else 0 := by
  rw [← sum_filter]
  unfold shiftedElementary
  refine sum_bij' (fun T _ => insert i T) (fun U _ => U.erase i) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨ht, ht'⟩ := mem_powersetCard.mp hT
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (ht.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem (notMem_mono ht (notMem_erase _ _)), ht']⟩,
      mem_insert_self _ _⟩
  · intro U hU
    obtain ⟨hU, hiU⟩ := mem_filter.mp hU
    obtain ⟨hu, hu'⟩ := mem_powersetCard.mp hU
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ hu,
      by rw [card_erase_of_mem hiU, hu', Nat.add_sub_cancel]⟩
  · exact fun T hT => erase_insert (notMem_mono (mem_powersetCard.mp hT).1 (notMem_erase _ _))
  · exact fun U hU => insert_erase (mem_filter.mp hU).2
  · intro T hT
    rw [insert_val_of_notMem (notMem_mono (mem_powersetCard.mp hT).1 (notMem_erase _ _))]
    rfl

omit [Fintype ι] in
private lemma partition_step (F : Multiset ι → ℝ) (hi : i ∈ S) (j : ℕ) :
    shiftedElementary F S (j+1) = shiftedElementary F (S.erase i) (j+1) +
      shiftedElementary (mark i F) (S.erase i) j := by
  have he : (S.erase i).powersetCard (j+1) = (S.powersetCard (j+1)).filter (i ∉ ·) := by
    ext T
    simp only [mem_powersetCard, mem_filter, subset_erase]
    tauto
  rw [marked_subsets F hi]
  unfold shiftedElementary
  rw [he, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun T _ => by by_cases h : i ∈ T <;> simp [h]

private lemma count_marks (F : Multiset ι → ℝ) (j : ℕ) :
    ((j:ℝ)+1) * shiftedElementary F univ (j+1) =
      ∑ i, shiftedElementary (mark i F) (univ.erase i) j := by
  simp_rw [marked_subsets F (mem_univ _)]
  rw [sum_comm, shiftedElementary, mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul,
    (mem_powersetCard.mp hT).2, Nat.cast_succ]

private lemma first_vanishes (h : CentredBound t F c) :
    shiftedElementary F univ 1 = 0 := by
  simpa only [Nat.cast_zero, zero_add, one_mul, shiftedElementary_zero, mark, h.cancel]
    using count_marks F 0

/-- Newton's identity in a form that keeps track of a missing row.
Each term is counted once per distinguished index. Cancellation removes
the linear part and leaves two occurrences of that index. -/
private lemma newton_step (h : CentredBound t F c) (j : ℕ) :
    ((j:ℝ)+2) * shiftedElementary F univ (j+2) =
      -∑ i, shiftedElementary (mark i (mark i F)) (univ.erase i) j := by
  have he : (∑ i, shiftedElementary (mark i F) univ (j+1)) = 0 := by
    unfold shiftedElementary mark
    rw [sum_comm]
    simp [h.cancel]
  have hi (i : ι) := partition_step (mark i F) (mem_univ i) j
  simp_rw [hi] at he
  rw [sum_add_distrib, ← count_marks, Nat.cast_succ, add_assoc, one_add_one_eq_two] at he
  exact eq_neg_of_add_eq_zero_left he

/-- Weighted sum of absolute values up through order K. -/
noncomputable def elementaryMass (F : Multiset ι → ℝ) (S : Finset ι) (z : ℝ) (K : ℕ) :=
  ∑ j ∈ range (K+1), z^j * |shiftedElementary F S j|

variable {z : ℝ}

omit [Fintype ι] in
private lemma omit_one (hz : 0 ≤ z) (F : Multiset ι → ℝ) (hi : i ∈ S) (K : ℕ) :
    elementaryMass F (S.erase i) z (K+1) ≤
      elementaryMass F S z (K+1) + z * elementaryMass (mark i F) (S.erase i) z K := by
  unfold elementaryMass
  rw [sum_range_succ', sum_range_succ' (fun j => z^j * |shiftedElementary F S j|),
    shiftedElementary_zero, shiftedElementary_zero, add_right_comm, mul_sum,
    ← sum_add_distrib]
  apply add_le_add_left
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc z, ← pow_succ', ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
  rw [eq_sub_of_add_eq (partition_step F hi j).symm]
  exact abs_sub _ _

private lemma full_mass_step (h : CentredBound t F c) (hz : 0 ≤ z) (K : ℕ) :
    2 * (elementaryMass F univ z (K+1) - |F 0|) ≤
      z^2 * ∑ i, elementaryMass (mark i (mark i F)) (univ.erase i) z K := by
  have he : elementaryMass F univ z (K+1) - |F 0| =
      ∑ j ∈ range K, z^(j+2) * |shiftedElementary F univ (j+2)| := by
    rw [elementaryMass, sum_range_succ', sum_range_succ', shiftedElementary_zero,
      zero_add, first_vanishes h]
    simp
  rw [he, mul_sum]
  calc
    _ ≤ ∑ j ∈ range K, z^2 * ∑ i, z^j * |shiftedElementary
        (mark i (mark i F)) (univ.erase i) j| := by
      apply sum_le_sum
      intro j _
      have hn := congrArg abs (newton_step h j)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+2), abs_neg] at hn
      have hstep : 2 * |shiftedElementary F univ (j+2)| ≤
          ∑ i, |shiftedElementary (mark i (mark i F)) (univ.erase i) j| :=
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg j))
          (abs_nonneg _)).trans (hn.trans_le (abs_sum_le_sum_abs _ _))
      rw [← mul_sum, pow_add, mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left hstep (by positivity) |>.trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (sq_nonneg _)
      rw [elementaryMass, sum_range_succ]
      exact le_add_of_nonneg_right (by positivity)

omit [DecidableEq ι] in
private lemma constant_bound (h : CentredBound t F c) : |F 0| ≤ c := by
  simpa using h.norm 0

/-- Majorants for the full series and the two kinds of omissions.
The first inequality absorbs the quadratic cost of the centred rows.
The last two restore each removed factor separately. -/
theorem elementary_mass_bounds (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 0.011)
    (hs : (∑ i, t i ^ 2) ≤ 0.027) (hz : 0 ≤ z)
    {A B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA : 1 + z^2/2 * 0.027 * B ≤ A)
    (hAB : A + z * 0.011 * B ≤ B) (hBC : B + z * 0.011 * C ≤ C)
    (K : ℕ) (h : CentredBound t F c) :
    elementaryMass F univ z K ≤ c*A ∧
    (∀ i, elementaryMass F (univ.erase i) z K ≤ c*B) ∧
    (∀ i j, i ≠ j → elementaryMass F ((univ.erase i).erase j) z K ≤ c*C) := by
  have hc := h.nonneg
  induction K generalizing F c with
  | zero =>
    have h₁ : 1 ≤ A := le_trans (le_add_of_nonneg_right (by positivity)) hA
    have h₂ : 1 ≤ B := le_trans h₁ (le_trans (le_add_of_nonneg_right (by positivity)) hAB)
    have h₃ : 1 ≤ C := le_trans h₂ (le_trans (le_add_of_nonneg_right (by positivity)) hBC)
    simp only [elementaryMass, Nat.zero_add, range_one, sum_singleton, pow_zero, one_mul,
      shiftedElementary_zero]
    exact ⟨(constant_bound h).trans (le_mul_of_one_le_right hc h₁),
      fun _ => (constant_bound h).trans (le_mul_of_one_le_right hc h₂),
      fun _ _ _ => (constant_bound h).trans (le_mul_of_one_le_right hc h₃)⟩
  | succ K ih =>
    have hf : elementaryMass F univ z (K+1) ≤ c*A := by
      have hi i := (ih (mark_bound (mark_bound h (ht i)) (ht i)) (by have := ht i; positivity)).2.1 i
      have hu : (∑ i, elementaryMass (mark i (mark i F)) (univ.erase i) z K) ≤ c*0.027*B := by
        refine (sum_le_sum (fun i _ => hi i)).trans ?_
        simp_rw [mul_assoc c (t _) (t _), ← sq]
        rw [← sum_mul, ← mul_sum]
        gcongr
      linarith only [full_mass_step h hz K, mul_le_mul_of_nonneg_left hu (sq_nonneg z),
        mul_le_mul_of_nonneg_left hA hc, constant_bound h]
    have hg (i) : elementaryMass F (univ.erase i) z (K+1) ≤ c*B := by
      have hi := (ih (mark_bound h (ht i)) (mul_nonneg hc (ht i))).2.1 i
      refine (omit_one hz F (mem_univ i) K).trans ?_
      linarith only [hf, mul_le_mul_of_nonneg_left hi hz,
        mul_le_mul_of_nonneg_left (ht' i) (show 0 ≤ z*c*B by positivity),
        mul_le_mul_of_nonneg_left hAB hc]
    refine ⟨hf, hg, fun i j hij => ?_⟩
    have hi := (ih (mark_bound h (ht j)) (mul_nonneg hc (ht j))).2.2 i j hij
    refine (omit_one hz F (show j ∈ univ.erase i from
      mem_erase.mpr ⟨hij.symm, mem_univ _⟩) K).trans ?_
    linarith only [hg i, mul_le_mul_of_nonneg_left hi hz,
      mul_le_mul_of_nonneg_left (ht' j) (show 0 ≤ z*c*C by positivity),
      mul_le_mul_of_nonneg_left hBC hc]

end PerturbationMass

section PerturbationBound

open Finset Real
variable {m n j : ℕ}

/-- The ratio mᵏ/(m)ₖ decreases as the number of rows increases. -/
private lemma falling_comparison {k : ℕ} (hkj : k ≤ j) (hjm : j ≤ m) :
    (m:ℝ)^k / (m.descFactorial k : ℝ) ≤ (j:ℝ)^k / (j.descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k < j := hkj
    have hm : k < m := hk.trans_le hjm
    have h : (m:ℝ) / ((m-k:ℕ):ℝ) ≤ (j:ℝ) / ((j-k:ℕ):ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hm)
        (by exact_mod_cast Nat.sub_pos_of_lt hk), Nat.cast_sub hk.le, Nat.cast_sub hm.le]
      linarith only [mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ m by exact_mod_cast hjm)
        (Nat.cast_nonneg (α := ℝ) k)]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      pow_succ', pow_succ', mul_div_mul_comm, mul_div_mul_comm (j:ℝ)]
    exact mul_le_mul h (ih hk.le) (by positivity) (by positivity)

private lemma falling_small (hm : 32000 ≤ m) (hj : j ≤ 20) :
    (m:ℝ)^j / (m.descFactorial j : ℝ) ≤ 1.01^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm : j < m := by omega
    have h : (m:ℝ) / ((m-j:ℕ):ℝ) ≤ 1.01 := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hjm), Nat.cast_sub hjm.le]
      linarith only [show (32000:ℝ) ≤ m by exact_mod_cast hm,
        show (j:ℝ) ≤ 20 by exact_mod_cast (by omega : j ≤ 20)]
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', pow_succ', mul_div_mul_comm]
    exact mul_le_mul h (ih (by omega)) (by positivity) (by norm_num)

/-- Use the series at 1.01 for small degrees and pay a geometric penalty
for the higher degrees by using its value at 6. -/
private lemma falling_weight (hm : 32000 ≤ m) (hj : j ≤ m) :
    (m:ℝ)^j / (m.descFactorial j : ℝ) ≤ 1.01^j + 0.000001 * 6^j := by
  rcases le_or_gt j 20 with h | h
  · exact (falling_small hm h).trans (le_add_of_nonneg_right (by positivity))
  have hh := falling_comparison le_rfl hj
  rw [Nat.descFactorial_self] at hh
  refine hh.trans ((pow_div_factorial_le_exp _ (Nat.cast_nonneg j) j).trans ?_)
  rw [show exp (j:ℝ) = exp 1 ^ j by rw [← exp_nat_mul, mul_one]]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  calc
    _ ≤ (3:ℝ)^j := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
    _ = (1/2)^j * 6^j := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h.le).trans (by norm_num)

private noncomputable def mass (z : ℝ) (N : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (N+1), z^i * |f i|

variable {z : ℝ}

private lemma mass_add (hz : 0 ≤ z) (N : ℕ) (f g : ℕ → ℝ) :
    mass z N (fun i => f i + g i) ≤ mass z N f + mass z N g := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hz _)

private lemma mass_sum {ι : Type*} (hz : 0 ≤ z) (N : ℕ)
    (s : Finset ι) (f : ι → ℕ → ℝ) :
    mass z N (fun i => ∑ j ∈ s, f j i) ≤ ∑ j ∈ s, mass z N (f j) := by
  unfold mass
  rw [sum_comm (s := s)]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hz _)

private lemma mass_shift (hz : 0 ≤ z) (N k : ℕ) (f : ℕ → ℝ) :
    mass z N (fun i => if k ≤ i then f (i-k) else 0) ≤ z^k * mass z N f := by
  unfold mass
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (show N+1 ≤ k+(N+1) by omega))
    (fun _ _ _ => by positivity)).trans_eq ?_
  rw [sum_range_add]
  have h : ∀ i ∈ range k, z^i * |if k ≤ i then f (i-k) else 0| = 0 := by
    intro i hi
    simp [not_le.mpr (mem_range.mp hi)]
  rw [sum_eq_zero h, zero_add, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, pow_add, mul_assoc]

variable {F : Multiset (Fin m) → ℝ} {G : Fin m → Multiset (Fin m) → ℝ}
    {H : Fin m → Fin m → Multiset (Fin m) → ℝ}
    {t a : Fin m → ℝ} {b : Fin m → Fin m → ℝ} {L : ℝ}

private lemma perturbation_mass (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 0.011)
    (hs : (∑ i, t i ^ 2) ≤ 0.027)
    (ha : (∑ i, a i) ≤ 0.0074*L) (hb : (∑ i, ∑ j ∈ Ioi i, b i j) ≤ 0.03375*L)
    (hf : CentredBound t F 1) (hg : ∀ i, CentredBound t (G i) (a i))
    (hh : ∀ i j, i < j → CentredBound t (H i j) (b i j))
    (hz : 0 ≤ z) {A B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA : 1 + z^2/2 * 0.027 * B ≤ A)
    (hAB : A + z * 0.011 * B ≤ B) (hBC : B + z * 0.011 * C ≤ C)
    (N : ℕ) :
    mass z N (perturbationCoeff F G H) ≤ A + z * (0.0074*L*B) + z^2 * (0.03375*L*C) := by
  let f := shiftedElementary F univ
  let g := fun i => shiftedElementary (G i) (univ.erase i)
  let h := fun i j => shiftedElementary (H i j) ((univ.erase i).erase j)
  have hgen {P : Multiset (Fin m) → ℝ} {c : ℝ} (hp : CentredBound t P c) :=
    elementary_mass_bounds ht ht' hs hz hB hC hA hAB hBC N hp
  have h₀ : mass z N f ≤ A := (hgen hf).1.trans_eq (one_mul A)
  have h₁ : mass z N (fun j => ∑ i, g i j) ≤ 0.0074 * L * B := by
    refine (mass_sum hz N univ g).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hB)
    rw [sum_mul]
    exact sum_le_sum fun i _ => (hgen (hg i)).2.1 i
  have h₂ : mass z N (fun k => ∑ i, ∑ j ∈ Ioi i, h i j k) ≤ 0.03375 * L * C := by
    refine (mass_sum hz N univ (fun i k => ∑ j ∈ Ioi i, h i j k)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hC)
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    refine (mass_sum hz N (Ioi i) (h i)).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun j hj => (hgen (hh i j (mem_Ioi.mp hj))).2.2 i j (mem_Ioi.mp hj).ne
  let g' := fun j => if 1 ≤ j then ∑ i, g i (j-1) else 0
  let h' := fun k => if 2 ≤ k then ∑ i, ∑ j ∈ Ioi i, h i j (k-2) else 0
  refine (mass_add hz N (fun j => f j + g' j) h').trans (add_le_add
    ((mass_add hz N f g').trans (add_le_add h₀ ?_)) ?_)
  · refine (mass_shift hz N 1 (fun j => ∑ i, g i j)).trans ?_
    rw [pow_one]
    exact mul_le_mul_of_nonneg_left h₁ hz
  · exact (mass_shift hz N 2 (fun k => ∑ i, ∑ j ∈ Ioi i, h i j k)).trans
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))

private lemma weighted_tail (hm : 32000 ≤ m) (hnm : n ≤ m) (f : ℕ → ℝ) (hf : f 0 = 1)
    (h₁ : mass 1.01 n f ≤ 1.0142 + 0.0435 * L) (h₂ : mass 6 n f ≤ 18)
    (hL : 0 ≤ L) :
    |∑ j ∈ range n, ((m:ℝ)^(j+1) / (m.descFactorial (j+1) : ℝ)) * f (j+1)| ≤
      0.015 + 0.044*L := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range n, (1.01^(j+1) + 0.000001 * 6^(j+1)) * |f (j+1)| := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^(j+1) / (m.descFactorial (j+1) : ℝ))]
      exact mul_le_mul_of_nonneg_right (falling_weight hm (Nat.succ_le_of_lt ((mem_range.mp hj).trans_le hnm)))
        (abs_nonneg _)
    _ ≤ _ := by
      simp only [add_mul, mul_assoc (0.000001:ℝ), sum_add_distrib, ← mul_sum]
      rw [mass, sum_range_succ', hf, pow_zero, abs_one, one_mul] at h₁ h₂
      linarith only [h₁, h₂, hL]

/-- Restore the factors m^j/(m)ⱼ in the finite expansion. This form also
allows a functional whose constant coefficient is strictly less than one. -/
theorem perturbation_bound (hm : 32000 ≤ m) (hnm : n ≤ m)
    (hL : 0 ≤ L) (hL' : L ≤ 5)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 0.011) (hs : (∑ i, t i ^ 2) ≤ 0.027)
    (ha : (∑ i, a i) ≤ 0.0074*L) (hb : (∑ i, ∑ j ∈ Ioi i, b i j) ≤ 0.03375*L)
    (hf : CentredBound t F 1) (hg : ∀ i, CentredBound t (G i) (a i))
    (hh : ∀ i j, i < j → CentredBound t (H i j) (b i j)) :
    |(∑ j ∈ range (n+1), ((m:ℝ)^j / (m.descFactorial j : ℝ)) * perturbationCoeff F G H j)
      - F 0| ≤ 0.015 + 0.044 * L := by
  let F' := fun s => if s = 0 then (1:ℝ) else F s
  have hF' : CentredBound t F' 1 := by
    refine ⟨zero_le_one, fun s => ?_, fun s => ?_⟩
    · by_cases h : s = 0
      · simp [F', h]
      · simpa [F', h] using hf.norm s
    · simpa [F'] using hf.cancel s
  let f := perturbationCoeff F' G H
  have hf₀ : f 0 = 1 := by simp [f, perturbationCoeff, F']
  have he (j : ℕ) : perturbationCoeff F G H (j+1) = f (j+1) := by
    have h : shiftedElementary F univ (j+1) = shiftedElementary F' univ (j+1) := by
      apply sum_congr rfl
      intro T hT
      have hne : T.val ≠ 0 := by
        intro hzero
        have hcard := (mem_powersetCard.mp hT).2
        rw [Finset.card_def, hzero, Multiset.card_zero] at hcard
        omega
      simp [F', hne]
    rw [perturbationCoeff, h]
    rfl
  have htest {z : ℝ} := perturbation_mass (z := z) ht ht' hs ha hb hF' hg hh
  have h₁ : mass 1.01 n f ≤ 1.0142 + 0.0435 * L := by
    refine (htest (A := 1.0142) (B := 1.026) (C := 1.038) (z := 1.01)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n).trans ?_
    linarith only [hL]
  have h₂ : mass 6 n f ≤ 18 := by
    refine (htest (A := 2.1) (B := 2.25) (C := 2.42) (z := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n).trans ?_
    linarith only [hL']
  have h₀ : perturbationCoeff F G H 0 = F 0 := by simp [perturbationCoeff]
  rw [sum_range_succ', h₀, pow_zero, Nat.descFactorial_zero, Nat.cast_one, div_one, one_mul,
    add_sub_cancel_right]
  simp_rw [he]
  exact weighted_tail hm hnm f hf₀ h₁ h₂ hL

/-- Convert the relative error into the multiplicative loss in (individual). -/
lemma perturbation_exponential (hL : 0 ≤ L) (hL' : L ≤ 5) :
    exp (-0.02 - 0.055*L) ≤ 1 - (0.015 + 0.044*L) := by
  rw [show -0.02 - 0.055*L = -(0.02 + 0.055*L) by ring, exp_neg, ← one_div,
    div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (quadratic_le_exp_of_nonneg (by positivity)) (by linarith))
  linarith only [hL, mul_le_mul_of_nonneg_left hL' hL,
    mul_le_mul_of_nonneg_left hL' (sq_nonneg L)]

end PerturbationBound

section PerturbationExpansion

open Finset

variable {m : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The coefficient with only centred increments. -/
noncomputable def blockTerms (L : R →ₗ[ℝ] ℝ) (a : R) (b : Fin m → R) (s : Multiset (Fin m)) :=
  L (a ^ (m-s.card) * (s.map b).prod)

/-- The coefficient with one distinguished-coordinate increment. -/
noncomputable def singleTerms (L : R →ₗ[ℝ] ℝ) (a : R) (b c : Fin m → R)
    (i : Fin m) (s : Multiset (Fin m)) :=
  L (a ^ (m-(s.card+1)) * (s.map b).prod * c i)

/-- The coefficient with two off-diagonal increments. -/
noncomputable def pairTerms (L : R →ₗ[ℝ] ℝ) (a : R) (b d : Fin m → R)
    (i j : Fin m) (s : Multiset (Fin m)) :=
  L (a ^ (m-(s.card+2)) * (s.map b).prod * d i * d j)

variable (L : R →ₗ[ℝ] ℝ) (a : R) (b c d : Fin m → R)
    (hcc : ∀ (r : R) i j, L (r * c i * c j) = 0)
    (hcd : ∀ (r : R) i j, L (r * c i * d j) = 0)
    (hddd : ∀ (r : R) i j k, L (r * d i * d j * d k) = 0)

include hcc hcd in
private lemma two_changes (r : R) (i j : Fin m) :
    L (r * (c i + d i) * (c j + d j)) = L (r * d i * d j) := by
  rw [mul_add r, add_mul, mul_add, mul_add, mul_right_comm r (d i) (c j)]
  simp only [map_add, hcc, hcd, zero_add, add_zero]

include hcc hcd hddd in
private lemma after_pair (f : Fin m → R) (i j : Fin m) (S : Finset (Fin m)) (r : R) :
    L ((∏ k ∈ S, (f k + (c k + d k))) * r * (c i + d i) * (c j + d j)) =
      L ((∏ k ∈ S, f k) * r * d i * d j) := by
  rw [two_changes L c d hcc hcd]
  induction S using Finset.induction_on generalizing r with
  | empty => rfl
  | @insert k S hk ih =>
    rw [prod_insert hk, prod_insert hk]
    let P := ∏ k ∈ S, (f k + (c k + d k))
    rw [show (f k + (c k + d k)) * P * r * d i * d j =
      P * (f k * r) * d i * d j + (P * r * d i) * c k * d j + P * r * d k * d i * d j
      by ring]
    rw [map_add, map_add, hcd, hddd, add_zero, add_zero]
    unfold P
    rw [ih]
    congr 1
    ring

omit [Algebra ℝ R] in
private lemma split_product (f : Fin m → R) (S : Finset (Fin m)) (j : Fin m) :
    (∏ k ∈ S.erase j, f k) =
      (∏ k ∈ S with k < j, f k) * (∏ k ∈ S with j < k, f k) := by
  have he : S.erase j = S.filter (· < j) ∪ S.filter (j < ·) := by
    ext k
    simp only [mem_erase, mem_union, mem_filter]
    grind
  rw [he, prod_union]
  exact disjoint_left.mpr fun k h₁ h₂ =>
    (not_lt_of_ge (mem_filter.mp h₁).2.le) (mem_filter.mp h₂).2

include hcc hcd hddd in
private lemma last_change (f : Fin m → R) (j : Fin m) :
    L ((c j + d j) * (∏ k : Fin m with k < j, (f k + (c k + d k))) *
      (∏ k : Fin m with j < k, f k)) =
    L ((∏ k ∈ univ.erase j, f k) * (c j + d j)) +
      ∑ i : Fin m with i < j, L ((∏ k ∈ (univ.erase i).erase j, f k) * d i * d j) := by
  let T := univ.filter (· < j)
  let r := ∏ k : Fin m with j < k, f k
  rw [prod_add_ordered _ f (fun k => c k + d k), mul_add, add_mul,
    mul_sum, sum_mul, map_add, map_sum]
  congr 1
  · rw [split_product]; congr 1; ring
  apply sum_congr rfl
  intro i hi
  have hij := (mem_filter.mp hi).2
  have h₁ : (univ.erase i).erase j = (T.erase i) ∪ univ.filter (j < ·) := by
    ext k
    simp only [T, mem_erase, mem_union, mem_filter, mem_univ, and_true, true_and]
    grind
  have h₂ : Disjoint (T.erase i) (univ.filter (j < ·)) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    exact (not_lt_of_ge (mem_filter.mp (mem_erase.mp hk).2).2.le) (mem_filter.mp hk').2
  rw [h₁, prod_union h₂, split_product f T i]
  have h := after_pair L c d hcc hcd hddd f i j (T.filter (· < i)) ((∏ k ∈ T with i < k, f k) * r)
  unfold T r at h
  refine (congrArg L ?_).trans (h.trans (congrArg L ?_)) <;> ring

private lemma swap_pairs (f : Fin m → Fin m → ℝ) :
    (∑ j, ∑ i : Fin m with i < j, f i j) = ∑ i, ∑ j ∈ Ioi i, f i j := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1
  ext j
  simp

private lemma group_degree (S : Finset (Fin m)) (k : ℕ) (hS : S.card + k = m)
    (r : R) (f : Multiset (Fin m) → ℝ)
    (hf : ∀ T : Finset (Fin m), T ⊆ S →
      f T.val = L (a ^ (m-(T.card+k)) * (∏ j ∈ T, b j) * r)) :
    L ((∏ j ∈ S, (a + b j)) * r) =
      ∑ j ∈ range (m+1), if k ≤ j then shiftedElementary f S (j-k) else 0 := by
  have he : (∏ j ∈ S, (a + b j)) = ∑ T ∈ S.powerset,
      (∏ j ∈ T, b j) * (∏ _j ∈ S \ T, a) := by
    simp_rw [add_comm a]; exact prod_add b (fun _ => a) S
  rw [he, sum_mul, map_sum, show m+1 = k+(S.card+1) by omega, sum_range_add]
  have hzero : ∀ j ∈ range k, (if k ≤ j then shiftedElementary f S (j-k) else 0) = 0 :=
    fun j hj => if_neg (not_le.mpr (mem_range.mp hj))
  rw [sum_eq_zero hzero, zero_add, sum_powerset]
  apply sum_congr rfl
  intro j _
  simp only [if_pos (Nat.le_add_right k j), Nat.add_sub_cancel_left, shiftedElementary]
  apply sum_congr rfl
  intro T hT
  have ht := (mem_powersetCard.mp hT).1
  rw [hf T ht, prod_const, card_sdiff_of_subset ht, show m - (T.card+k) = S.card - T.card by omega,
    mul_comm _ (a ^ _)]

include hcc hcd hddd in
/-- Expand the product by the last and penultimate distinguished changes.
The annihilation identities remove all terms of higher order in those changes.
The remaining factors are grouped by the number of centred increments. -/
theorem perturbation_expansion
    (hd : ∀ (S : Finset (Fin m)) i, L (a^(m-1-S.card) * (∏ k ∈ S, b k) * d i) = 0) :
    L (∏ i, (a + b i + c i + d i)) =
      ∑ j ∈ range (m+1), perturbationCoeff (blockTerms L a b)
        (singleTerms L a b c) (pairTerms L a b d) j := by
  let f := fun i => a + b i
  have h0 : L (∏ i, f i) = ∑ j ∈ range (m+1), shiftedElementary (blockTerms L a b) univ j := by
    have h := group_degree L a b univ 0 (by simp) 1 (blockTerms L a b)
      (fun T _ => by rw [Nat.add_zero, mul_one]; rfl)
    simpa [f] using h
  have h1 (i : Fin m) : L ((∏ k ∈ univ.erase i, f k) * (c i + d i)) =
      ∑ j ∈ range (m+1), if 1 ≤ j then
        shiftedElementary (singleTerms L a b c i) (univ.erase i) (j-1) else 0 := by
    refine group_degree L a b _ _ (by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      have := i.isLt; omega) _ _ ?_
    intro T _
    rw [mul_add, map_add, show m-(T.card+1) = m-1-T.card by omega, hd, add_zero, Nat.sub_sub,
      add_comm 1]
    rfl
  have h2 (i j : Fin m) (hi : i < j) :
      L ((∏ k ∈ (univ.erase i).erase j, f k) * d i * d j) =
        ∑ l ∈ range (m+1), if 2 ≤ l then
          shiftedElementary (pairTerms L a b d i j) ((univ.erase i).erase j) (l-2) else 0 := by
    rw [mul_assoc]
    refine group_degree L a b _ _ (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne_of_gt hi, mem_univ _⟩),
        card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      have := j.isLt; omega) _ _ ?_
    intro T _
    rw [← mul_assoc]; rfl
  have he : (∏ i, (a + b i + c i + d i)) = ∏ i, (f i + (c i + d i)) :=
    prod_congr rfl fun i _ => add_assoc _ _ _
  rw [he, prod_add_ordered _ f (fun j => c j + d j), map_add, map_sum]
  simp_rw [last_change L c d hcc hcd hddd f]
  rw [sum_add_distrib, swap_pairs]
  simp_rw [h0, h1]
  have he2 (i : Fin m) :
      (∑ j ∈ Ioi i, L ((∏ k ∈ (univ.erase i).erase j, f k) * d i * d j)) =
        ∑ j ∈ Ioi i, ∑ l ∈ range (m+1), if 2 ≤ l then
          shiftedElementary (pairTerms L a b d i j) ((univ.erase i).erase j) (l-2) else 0 :=
    sum_congr rfl fun j hj => h2 i j (mem_Ioi.mp hj)
  simp_rw [he2]
  rw [sum_comm (s := univ) (t := range (m+1))]
  simp_rw [sum_comm (s := Ioi _) (t := range (m+1))]
  rw [sum_comm (s := univ) (t := range (m+1)), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold perturbationCoeff
  split_ifs <;> simp_all [add_assoc]

variable {F : Multiset (Fin m) → ℝ} {G : Fin m → Multiset (Fin m) → ℝ}
    {H : Fin m → Fin m → Multiset (Fin m) → ℝ} {n : ℕ}

/-- Normalisation converting a row-subset coefficient to a common-matrix
derivative divided by m to the power of its order. The offset is 0, 1 or 2. -/
noncomputable def scaledTerms (k : ℕ) (f : Multiset (Fin m) → ℝ) (s : Multiset (Fin m)) :=
  (m.descFactorial (s.card+k) : ℝ) / (m:ℝ)^(s.card+k) * f s

private lemma scaled_elementary {j k : ℕ} (h : k ≤ j)
    (f : Multiset (Fin m) → ℝ) (S : Finset (Fin m)) :
    shiftedElementary (scaledTerms k f) S (j-k) =
      (m.descFactorial j : ℝ)/(m:ℝ)^j * shiftedElementary f S (j-k) := by
  unfold shiftedElementary
  rw [mul_sum]
  apply sum_congr rfl
  intro T hT
  have he : T.val.card + k = j := by
    rw [← Finset.card_def, (mem_powersetCard.mp hT).2, Nat.sub_add_cancel h]
  rw [scaledTerms, he]

private lemma coeff_scaled {j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m) :
    (m:ℝ)^j / (m.descFactorial j : ℝ) *
      perturbationCoeff (scaledTerms 0 F) (fun i => scaledTerms 1 (G i))
        (fun i k => scaledTerms 2 (H i k)) j =
      perturbationCoeff F G H j := by
  have h₀ : 0 < (m.descFactorial j : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hj
  have hh : (m:ℝ)^j / (m.descFactorial j : ℝ) * ((m.descFactorial j : ℝ)/(m:ℝ)^j) = 1 := by
    field_simp
  unfold perturbationCoeff
  have he := scaled_elementary (Nat.zero_le j) F univ
  rw [Nat.sub_zero] at he
  rw [mul_add, mul_add, he, ← mul_assoc, hh, one_mul]
  congr 1
  · congr 1
    split_ifs with h
    · rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [scaled_elementary h, ← mul_assoc, hh, one_mul]
    · rw [mul_zero]
  · split_ifs with h
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [scaled_elementary h, ← mul_assoc, hh, one_mul]
    · rw [mul_zero]

private lemma coeff_zero {j : ℕ} (hj : n < j)
    (hf : ∀ s : Multiset (Fin m), n < s.card → F s = 0)
    (hg : ∀ i (s : Multiset (Fin m)), n < s.card + 1 → G i s = 0)
    (hh : ∀ i k (s : Multiset (Fin m)), n < s.card + 2 → H i k s = 0) :
    perturbationCoeff F G H j = 0 := by
  have hz {d : ℕ} (hd : d ≤ j) (f : Multiset (Fin m) → ℝ) (S : Finset (Fin m))
      (h : ∀ s : Multiset (Fin m), n < s.card + d → f s = 0) :
      shiftedElementary f S (j-d) = 0 := by
    apply sum_eq_zero
    intro T hT
    exact h T.val (by rw [← Finset.card_def, (mem_powersetCard.mp hT).2, Nat.sub_add_cancel hd]; exact hj)
  unfold perturbationCoeff
  have he := hz (Nat.zero_le j) F univ (by simpa using hf)
  rw [Nat.sub_zero] at he
  rw [he, zero_add]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add 0)
  · split_ifs with h
    · exact sum_eq_zero fun i _ => hz h _ _ (hg i)
    · rfl
  · split_ifs with h
    · exact sum_eq_zero fun i _ => sum_eq_zero fun k _ => hz h _ _ (hh i k)
    · rfl

include hcc hcd hddd in
/-- Truncate above the dimension and normalise each of the three terms
for the finite perturbation estimate. -/
theorem perturbation_truncated
    (hd : ∀ (S : Finset (Fin m)) i, L (a^(m-1-S.card) * (∏ k ∈ S, b k) * d i) = 0)
    (hm : 1 ≤ m) (hnm : n ≤ m)
    (hf : ∀ s : Multiset (Fin m), n < s.card → blockTerms L a b s = 0)
    (hg : ∀ i (s : Multiset (Fin m)), n < s.card + 1 → singleTerms L a b c i s = 0)
    (hh : ∀ i j (s : Multiset (Fin m)), n < s.card + 2 → pairTerms L a b d i j s = 0) :
    L (∏ i, (a + b i + c i + d i)) =
      ∑ j ∈ range (n+1), ((m:ℝ)^j / (m.descFactorial j : ℝ)) *
        perturbationCoeff (scaledTerms 0 (blockTerms L a b))
          (fun i => scaledTerms 1 (singleTerms L a b c i))
          (fun i k => scaledTerms 2 (pairTerms L a b d i k)) j := by
  rw [perturbation_expansion L a b c d hcc hcd hddd hd]
  symm
  refine (sum_congr (s₂ := range (n+1)) rfl (fun j hj =>
    coeff_scaled hm (show j ≤ m by have := mem_range.mp hj; omega))).trans ?_
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  exact coeff_zero (show n < j by simp only [mem_range] at hj; omega) hf hg hh

end PerturbationExpansion

end SubGaussian.UpperTails
