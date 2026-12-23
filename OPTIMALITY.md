# Optimality of the slopes

## What Lean proves

Consider either tail in the [theorem](README.md#theorem) on its own. Fix any
finite additive correction, independent of the dimensions and of $t$. Even
with one column, the following reductions fail.

| Regime | Lower slope $\beta$ ruled out | Upper slope $\delta$ ruled out |
|---|---:|---:|
| Unit | $\beta\le 1.11$ | $\delta\le 0.99$ |
| General | $\beta\le 1.57$ | $\delta\le 1.11$ |

The [four grid theorems](lean/SingularValueBounds/Optimality/Results.lean)
combine these obstructions with [admissibility](lean/SingularValueBounds/Canonical/Results.lean).
Each minimises one coefficient over nonnegative multiples of $0.01$ while
allowing arbitrary real values for the others. Both general counterexamples
use $K=3.57$. This suffices for a bound required to hold for every $K\ge1$,
even if the correction is a finite function of $K$ alone.

### A sparse column

For $z\ge3$, let $Y_z$ equal each of $\pm\sqrt z$ with probability $1/(2z)$
and zero otherwise. It is centred, with second moment one and fourth moment
$z$. A column of $m$ independent copies has a single [singular value](lean/SingularValueBounds/Optimality/Column.lean)
$R=(\sum_i Y_{z,i}^2)^{1/2}$, which can be zero. For the scaled Bernoulli
example and the order of the dependence on the sub-Gaussian norm, see
[Jeong, Li, Plan and Yılmaz, Proposition 4.5](https://doi.org/10.1002/cpa.22024).
Here we need explicit constants under the MGF convention.

The MGF is $1+(\cosh(\lambda\sqrt z)-1)/z$.
For $z=3$ the even moments $3^{j-1}\le (2j-1)!!$ for $j\ge1$ give the unit
proxy by series comparison. For $z=144$, [the scalar proof](lean/SingularValueBounds/Optimality/Scalar.lean)
bounds this MGF by $e^{3.57^2\lambda^2/2}$. It compares series up to
$12|\lambda|=6$ and bounds the exponent by elementary quadratics beyond that point.

For the [lower tail](lean/SingularValueBounds/Optimality/Lower.lean), take
$m=N^2$ and $t=rN$. At the forbidden endpoint $b$ in the table, choose
$r=0.9007$ for $(z,K)=(3,1)$ or $r=0.1183$ for $(144,3.57)$. In both cases
$bK\sqrt L\,r<1$ and $\log(z/(z-1))<r^2/2$, where $L=1+\log K$.
For sufficiently large $N$ the lower threshold is nonnegative, yet
$\Pr(R=0)=(1-1/z)^m>e^{-t^2/2}$.

For the [general upper tail](lean/SingularValueBounds/Optimality/Upper.lean)
use $z=144$, $K=3.57$ and $\theta=10^{-5}$. The proposed bound would hold
with threshold $A_0+bt$ for $A_0=\sqrt m+C$, some fixed $C\ge0$ and
$b=5.9745\ge1.11K\sqrt L$. At each possible length $r$, use
$t=\max(0,(r-A_0)/b)$, bounding the probability by one below $A_0$.
Completing the square and summing over at most $m+1$ lengths gives

```math
\left(1+\frac{e^{144\theta}-1}{144}\right)^m
=\mathbb E e^{\theta R^2}
\le (m+1)\exp\left(\frac{\theta A_0^2}{1-2b^2\theta}\right).
```

[Lean checks](lean/SingularValueBounds/Optimality/Moment.lean) that the
logarithm on the left divided by $m$ exceeds $0.000010007148$ and bounds
the exponent on the right by $0.000010007145 A_0^2$. Taking $m=N^2$ and using
$\log(N^2+1)\le 2N$ makes the contradiction explicit.

### A Gaussian entry

For $m=n=1$ and $K=1$ take a single standard Gaussian $X$. If $\delta<1$,
then $2+\gamma+\delta t\le t-2$ for large $t$. The interval $[t-2,t-1]$
alone contributes at least $e^{-(t-1)^2/2}/\sqrt{2\pi}>e^{-t^2/2}$
to the upper event for $|X|$. Together with admissibility this
[proves the real unit upper optimum](lean/SingularValueBounds/Optimality/UnitUpper.lean)
$\delta_*=1$ in Lean.

## Real slopes

The following characterisations give the mathematical optima. Apart from
the unit upper result above, the matching sufficiency arguments at the exact
slopes and the numerical enclosures below come from separate mathematical
work in preparation and are outside this repository's Lean proofs.

Write

```math
f_z(u)=\log\left(1+\frac{\cosh u-1}{z}\right),\qquad
K_z^2=\sup_{u>0}\frac{2zf_z(u)}{u^2},\qquad L_z=1+\log K_z .
```

Substitution of $u=|\lambda|\sqrt z$ in the MGF shows that $K_z$ is the
least admissible parameter. Variance one gives $K_z\ge1$ by expansion at zero,
so $K_3=1$. The unit lower optimum and the uniform lower optimum are

```math
\beta_*=\frac1{\sqrt{2\log(3/2)}},\qquad
B=\sup_{z\ge3}\frac1{K_z\sqrt{2L_z\log(z/(z-1))}},\qquad
1.575642788457<B<1.575642788458 .
```

Indeed, for any smaller slope one can choose $z$ (use $3$ in the unit case)
and $r>\sqrt{2\log(z/(z-1))}$ with $\beta K_z\sqrt{L_z}\,r<1$.
The same zero-column argument applies. Rounding $\beta_*$ to the nearest
hundredth gives the invalid value $1.11$.

The uniform upper optimum is

```math
D=\sup_{z\ge3}\frac{\sqrt{z-1}}{2K_z\sqrt{L_z}},\qquad
1.112446016027<D<1.112446016030 .
```

For necessity, $\operatorname{Var}(Y_z^2)=z-1$. By the central limit theorem
and the law of large numbers,

```math
R-\sqrt m=\frac{\sum_i(Y_{z,i}^2-1)/\sqrt m}{1+R/\sqrt m}
\ \Longrightarrow\ N(0,(z-1)/4).
```

First let $m$ tend to infinity at fixed $t$ in the upper bound with $K=K_z$.
The limiting law has no atoms. Then let $t$ grow. Integrating the standard
normal density over $[x,x+1]$ and applying its MGF bound give a log upper-tail
probability $-x^2/2+o(x^2)$ as $x\to\infty$. A nonpositive slope already
fails, and comparison of quadratic terms for a positive slope forces
$\delta K_z\sqrt{L_z}\ge\sqrt{z-1}/2$. Taking the supremum gives $D$.
The finite witnesses for the hundredths need not maximise either expression.

The separate sufficiency arguments give the unit lower pair
$(0.42,\beta_*)$ and allow the general pairs $(2.45,B)$ and $(1.94,D)$.
The [published intercepts](README.md#admissible-constants) are admissible.
Unit $\gamma=0$ is minimal under the nonnegativity convention. The two
$\alpha$ values and general $\gamma$ are upper bounds on the required
intercepts. Their optimality is a separate question.
