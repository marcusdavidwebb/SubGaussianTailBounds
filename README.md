# SubGaussianTailBounds

This repository accompanies the paper *Sharp tail bounds for the extreme singular values of sub-Gaussian matrices*, by Marcus Webb and Morgan Lynch-Davies (in preparation).

## Follow the proof in the paper

**[Open the proof guide for Theorem 1.1](MANUSCRIPT.md)** to find a step
by its section, lemma or equation number. Each link in the guide's **Lean**
column opens the corresponding lines on GitHub. You can read the proofs
without installing Lean.

| In the paper | Where to look |
|---|---|
| [Theorem 1.1](MANUSCRIPT.md#theorem-11) · (1.1)–(1.2) | [`main`](lean/SingularValueBounds/Manuscript/Results.lean#L95) gives the four nonnegative constants. [`symbolic`](lean/SingularValueBounds/Manuscript/Results.lean#L88) expresses them in terms of a single $C_0$. |
| [Section 2](MANUSCRIPT.md#section-2) · From Lemma 2.1 to the tails | [`of_shift_bound`](lean/SingularValueBounds/Manuscript/Results.lean#L44) combines the [lower](lean/SingularValueBounds/Manuscript/Tails.lean#L63) and [upper](lean/SingularValueBounds/Manuscript/Tails.lean#L119) barrier estimates. |
| [Lemma 2.1](MANUSCRIPT.md#lemma-21) · (2.1)–(2.3) | [`ShiftBound`](lean/SingularValueBounds/Manuscript/Process.lean#L18) states the exponential moment bounds. [`shift_mgf`](lean/SingularValueBounds/Manuscript/Lemma.lean#L29) proves them. |
| [Section 3](MANUSCRIPT.md#section-3) · Proof of Lemma 2.1 | The scalar estimate is [Lemma 3.1](lean/SingularValueBounds/Manuscript/Scalar.lean#L102) and the quadratic estimate is [Lemma 3.2](lean/SingularValueBounds/Manuscript/Quadratic.lean#L78). |

To **check just the paper's proof** in a [configured checkout](lean/README.md#first-time-setup-and-lake-build), run

```sh
lake build SingularValueBounds.Manuscript.Results
```

The [explicit constants](#admissible-constants) in (1.3)–(1.4) come from
[separate numerical proofs](#numerical-proofs-of-13-and-14). Both approaches use the same
[theorem statement](MainTheoremStatement.lean). The proof in the paper
uses no lemmas from the numerical proofs. See [optimality of the slopes](OPTIMALITY.md)
for the proof that the displayed slopes are the smallest admissible multiples
of $0.01$.

## Theorem

Let $A$ be a random real $m \times n$ matrix, with $m \ge n \ge 1$. Write $a_i \in \mathbb{R}^n$ for its rows. Assume the rows are mutually independent with mean zero and identity covariance. They need not have the same distribution, and coordinates within a row may be dependent.

For a common parameter $K \ge 1$, assume every row satisfies the following **sub-Gaussian bound**, for every $v \in \mathbb{R}^n$ and $\theta \in \mathbb{R}$:

```math
\mathbb{E}\!\left[\exp\!\left(\theta\langle a_i,v\rangle\right)\right]
\le \exp\!\left(\frac{K^2\theta^2\lVert v\rVert_2^2}{2}\right).
```

The coordinates, their pairwise products within each row, and the exponentials above are assumed integrable. Let $\sigma_{\min}(A)$ and $\sigma_{\max}(A)$ denote the smallest and largest singular values of $A$, including zero singular values, and put $L=\log(eK)$, using the natural logarithm.

For either quartet $(\alpha,\beta,\gamma,\delta)$ in the table below and every $t \ge 0$, the following bounds hold in its stated regime:

```math
\mathbb{P}\!\left(\sigma_{\min}(A) \le
\sqrt m-K\sqrt n-\alpha KL-\beta K\sqrt L\,t\right)
\le e^{-t^2/2},
```

```math
\mathbb{P}\!\left(\sigma_{\max}(A) \ge
\sqrt m+K\sqrt n+\gamma KL+\delta K\sqrt L\,t\right)
\le e^{-t^2/2}.
```

### Admissible constants

| Regime | $\alpha$ | $\beta$ | $\gamma$ | $\delta$ |
|---|---:|---:|---:|---:|
| General: $K \ge 1$ | 2.45 | 1.58 | 1.94 | 1.12 |
| Unit: $K = 1$ | 0.42 | 1.12 | 0.00 | 1.00 |

## Optimality of the slopes

In each regime, the displayed values of $\beta$ and $\delta$ are the smallest
admissible multiples of $0.01$. Reducing either by $0.01$ fails even for a
single column, however large the fixed additive correction is. Lean verifies
both the bounds and these four obstructions.

[Exact slopes and proofs](OPTIMALITY.md) explains the real-valued optima
and what is known about the intercepts.

## Formalization and checking

Follow the [Lean setup guide](lean/README.md) for the revision you are reading.
Run the command for your chosen check from the repository root.

| What do you want to check? | Command |
|---|---|
| The argument of Theorem 1.1 in Sections 2 and 3 | `lake build SingularValueBounds.Manuscript.Results` |
| The numerical bounds in (1.3) and (1.4) | `lake build SingularValueBounds.Canonical.Results` |
| Optimality of the slopes on the grid of hundredths | `lake build SingularValueBounds.Optimality.Results` |
| All eight [literal statements](lean/SingularValueBounds/CheckStatements.lean) | `lake build` |
| Exact types, universes, axioms, independence and [proof dependencies](MANUSCRIPT.md#reading-the-verification-report) | `./lean/check-statements.sh` |
| All of the above audits plus independent kernel replay and source coverage | `./lean/verify.sh` |

Lake can reuse compiled imports. The two audit scripts require the
[external workspace](lean/README.md#environment-and-storage) and use a bounded
build scheduler. The focused audit trusts compiled imports. The full audit
replays every maintained project module. GitHub CI runs administrative checks
only.

## Proof overview

### The proof of Theorem 1.1 in Webb--Lynch-Davies' Sharp tail bounds paper

[Section 2](MANUSCRIPT.md#section-2) constructs two barriers for the growing
Gram matrix. [Section 3](MANUSCRIPT.md#section-3) proves the one-row estimate
that controls each barrier update. The resulting coefficients are
$(C_0,\sqrt{2C_0},C_0,\sqrt{C_0/2})$ for a universal $C_0>0$.

### Numerical proofs of (1.3) and (1.4)

[Canonical/Results.lean](lean/SingularValueBounds/Canonical/Results.lean)
proves `SubGaussian.Current.general` and `SubGaussian.Current.unit`.
[Constants.lean](lean/SingularValueBounds/Canonical/Constants.lean) supplies
the exact rationals displayed in the table and the generated TeX and PDF.
[Optimality/Results.lean](lean/SingularValueBounds/Optimality/Results.lean)
combines admissibility with four independent obstructions to prove the grid minima.
[Contributions](CONTRIBUTING.md) may improve the proofs, checking cost or constants.

* **Unit upper.** [The upper proof](lean/SingularValueBounds/UnitUpper/UpperTails.lean)
  combines a stopped determinant, estimates of spherical averages and a
  Gaussian tilt near the edge. It compares the tilted row moments individually,
  so the row laws can differ. The threshold is exactly $\sqrt m+\sqrt n+t$.
* **Unit lower.** [The lower proof](lean/SingularValueBounds/UnitLower/Result.lean)
  combines a trace barrier with a stopped determinant at the first lower
  crossing. In the intermediate range the kernel checks a partition of
  the dimension, aspect ratio and displacement parameters.
* **General upper.** [The row estimates](lean/SingularValueBounds/GeneralUpper/Row.lean)
  use a fourth-moment bound at slope $1.113$, higher moments and a weighted
  Gaussian comparison. [The barrier argument](lean/SingularValueBounds/GeneralUpper/BarrierResult.lean)
  combines the estimates at 16 spectral levels and rounds the slope up to $1.12$.
* **General lower.** [The compressed inverse](lean/SingularValueBounds/Lower/Spectrum.lean)
  controls the cost of a row even at a pole of the unperturbed resolvent.
  [The integrated bound](lean/SingularValueBounds/Lower/Assembly.lean)
  uses Gaussian moment recurrences and affine bounds on the lengths of
  superlevel sets to cover arbitrarily large dimensions.

Both numerical results use the measurable-row bridge in
[StatementEquivalence.lean](lean/SingularValueBounds/Canonical/StatementEquivalence.lean).
This bridge admits the zero unit upper intercept. The historical equivalences
there retain their strict positivity assumptions. The proofs preserve the
variance proxy $K^2$, ordered singular values including zeros, and equality
in both events. The [verification guide](lean/README.md#verification-policy)
describes the pinned imports and independent replay.

## Formal statement

The complete root source is reproduced below. Its pinned imported definitions
come from [NLA-lib](https://github.com/NLA-lib/NLAlib/tree/6491e7528c1b1e68e46301cde6a76ae153e8e834).
The probability bounds are real-valued under the explicit probability-measure
assumption. Statement changes, including changes through imported definitions,
require conspicuous review. Checks use the current source, without a fixed
statement hash; a source hash alone establishes no mathematical fact.

<!-- canonical-statement:start -->
```lean
import NLAlib.Probability.SubGaussianVector.Basic
import NLAlib.Matrix.Spectral.SingularValues

open MeasureTheory ProbabilityTheory

namespace SubGaussian
universe u

def GaussianSingularValueTails {Ω : Type u} {m n : ℕ} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (lower upper t : ℝ) : Prop :=
    (μ {ω | NLAlib.singularValues (A ω) (n-1) ≤ lower}).toReal ≤ Real.exp (-(t^2)/2)
      ∧ (μ {ω | NLAlib.singularValues (A ω) 0 ≥ upper}).toReal ≤ Real.exp (-(t^2)/2)

def TailBoundAt (K α β γ δ : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m n : ℕ) (A : Ω → Matrix (Fin m) (Fin n) ℝ),
    1 ≤ n → n ≤ m →
    iIndepFun (fun i ω => A ω i) μ →
    (∀ i, NLAlib.IsIsotropic (fun ω => A ω i) μ) →
    (∀ i, NLAlib.IsSubgaussianVector (fun ω => A ω i) ⟨K ^ 2, sq_nonneg K⟩ μ) →
    ∀ t : ℝ, 0 ≤ t →
    let L := Real.log (Real.exp 1 * K)
    GaussianSingularValueTails μ A (√m - K * √n - α * K * L - β * K * √L * t)
      (√m + K * √n + γ * K * L + δ * K * √L * t) t

def GeneralSingularValueTailBound (α β γ δ : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → TailBoundAt.{u} K α β γ δ

def UnitSingularValueTailBound (α β γ δ : ℝ) : Prop :=
    TailBoundAt.{u} 1 α β γ δ

end SubGaussian
```
<!-- canonical-statement:end -->

## Generated statement

[TeX](MainTheoremStatement.tex) and [PDF](MainTheoremStatement.pdf) present the
README's natural-language theorem and the current full Lean source. Regenerate
them with installed XeLaTeX:

```sh
python3 scripts/generate_theorem_tex.py
```

The command also refreshes the README's Lean block from the actual root file and
its constants table from `Constants.lean`. Use `--check` to detect drift without
writing files or running XeLaTeX. Compilation files stay in a temporary external
directory. `.latexmkrc` also supports local XeLaTeX builds without retained
auxiliary files. Generating documentation does not verify the proof.

## Credit and licence

[CONTRIBUTIONS.md](CONTRIBUTIONS.md) preserves Marcus Webb's initial contribution,
preceding work with Morgan Lynch-Davies, human/model roles, historical verification
and unresolved attribution assessments. The paper remains in preparation; cite
an exact repository revision using [CITATION.cff](CITATION.cff). Original work uses
the [Apache License 2.0](LICENSE); [LICENSING.md](LICENSING.md) records prior and
third-party terms.
