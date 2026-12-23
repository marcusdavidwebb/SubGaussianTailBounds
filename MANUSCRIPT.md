# The proof of Theorem 1.1 in Webb--Lynch-Davies' Sharp tail bounds paper

Start with the [statement](#theorem-11),
[Section 2](#section-2) or [Section 3](#section-3). For a particular equation,
search this page for its number in parentheses, for example **(3.4)**.
You can also [trace equation (2.3) from statement to use](#lemma-21)
or [check the proof locally](#check-the-proof-locally).

The **Lean** column links directly to definitions and theorems in
`SubGaussian.Manuscript`. In a theorem, read the hypotheses and conclusion
before `:=`, then the proof that follows. The **Main inputs** column links
to the results used in that step. Some rows also give useful consequences,
such as uniqueness of the shifts.

## Theorem 1.1

The two inequalities (1.1) and (1.2) hold for one universal $C_0>0$.
The [root statement](MainTheoremStatement.lean) assumes independent, centred,
isotropic rows with variance proxy $K^2$, $m\ge n\ge1$, $K\ge1$ and $t\ge0$.
Set $L=\log(eK)$.

$$
\Pr\!\left(\sigma_{\min}(A)\le\sqrt m-K\sqrt n-C_0KL-\sqrt{2C_0}\,K\sqrt L\,t\right)\le e^{-t^2/2},
$$

$$
\Pr\!\left(\sigma_{\max}(A)\ge\sqrt m+K\sqrt n+C_0KL+\sqrt{C_0/2}\,K\sqrt L\,t\right)\le e^{-t^2/2}.
$$

Lean indexes the smallest and largest singular values by $n-1$ and $0$,
respectively. Both events include equality, even at zero.
The [explicit numerical bounds](README.md#numerical-proofs-of-13-and-14) in
(1.3)–(1.4) have separate proofs. Only the root statement is shared.

| In the paper | Lean | Main inputs |
|---|---|---|
| Theorem 1.1 with four nonnegative coefficients | [`main`](lean/SingularValueBounds/Manuscript/Results.lean#L95) | [`symbolic`](lean/SingularValueBounds/Manuscript/Results.lean#L88) and nonnegativity of square roots |
| The symbolic quartet from a single constant | [`symbolic`](lean/SingularValueBounds/Manuscript/Results.lean#L88) | [`shift_lemma`](lean/SingularValueBounds/Manuscript/Lemma.lean#L53) and [`of_shift_bound`](lean/SingularValueBounds/Manuscript/Results.lean#L44) |
| §2 for any positive constant satisfying Lemma 2.1 | [`of_shift_bound`](lean/SingularValueBounds/Manuscript/Results.lean#L44) | [`process_bound`](lean/SingularValueBounds/Manuscript/Process.lean#L88), [`lower_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L63), [`upper_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L119), [`edge_le`](lean/SingularValueBounds/Manuscript/Results.lean#L16), [`slopes`](lean/SingularValueBounds/Manuscript/Results.lean#L26) |
| §1. Unit projections and the all-direction proxy use the same value of $K$ | [`unit_projection_iff`](lean/SingularValueBounds/Manuscript/Vector.lean#L18), [`projection_moments`](lean/SingularValueBounds/Manuscript/Vector.lean#L46) | Euclidean scaling including the zero vector, scalar MGF integrability and centring |

## Section 2

[**Lemma 2.1**](#lemma-21) controls the effect of one row. To prove Theorem 1.1,
[construct the two barriers](#constructing-the-barriers), bound the sums of
[corrections](#bounding-the-sum-of-corrections) and [shifts](#bounding-the-sum-of-shifts),
then [derive both tails](#tails-and-conclusion).

### Lemma 2.1

Equation **(2.3)** bounds the moment generating function of each shift.
Follow these three steps to see how the proof uses it.

1. Open [`ShiftBound`](lean/SingularValueBounds/Manuscript/Process.lean#L18). Here `C` denotes $C_0$ and `θ` denotes $\lambda$.
   At a single step, [`deviation`](lean/SingularValueBounds/Manuscript/Tails.lean#L19) with `k = 1` and [`shift`](lean/SingularValueBounds/Manuscript/Construction.lean#L44) give
   $1-(1+p)\Delta_-$ for `upper = false` and $(1-p)\Delta_+-1$ for
   `upper = true`, where $p=K^2\varepsilon$.
2. Open [`shift_mgf`](lean/SingularValueBounds/Manuscript/Lemma.lean#L29) for the proof of both bounds in [Section 3](#section-3).
   The theorem [`shift_lemma`](lean/SingularValueBounds/Manuscript/Lemma.lean#L53) chooses one constant before the row law,
   dimensions or tail parameters are supplied.
3. Open [`sum_shifts`](lean/SingularValueBounds/Manuscript/Process.lean#L44) to see how the estimate is applied to a fresh row.
   The hypothesis `hs` is Lemma 2.1. In [`of_shift_bound`](lean/SingularValueBounds/Manuscript/Results.lean#L44), the result of [`process_bound`](lean/SingularValueBounds/Manuscript/Process.lean#L88)
   is called `hb`. The proof uses `hb false` for the lower tail and `hb true`
   for the upper tail.

Write $F=\lVert R\rVert_F$, $R_s=(R^{-1}+sI)^{-1}$ and $\Phi(R)=\mathrm{tr}(R)+C_0LF$. For the shared parameters put $p=K^2\varepsilon$ and $D=C_0K^2L$.

For a deterministic positive definite $R$ and a single row $a$, the two shifts
solve a trace equation on the positive definite domain. In order from lower
to upper, the inner matrices are $R^{-1}+aa^\top-\Delta_- I$ and
$R^{-1}-aa^\top+\Delta_+ I$. **The trace is taken after inversion.**
If $\Phi(R)\le\varepsilon$ and $0\le\lambda\le 1/D$, the two exponential
moments of $\lambda(1-(1+p)\Delta_-)$ and
$\lambda((1-p)\Delta_+-1)$ are finite and at most $\exp(D\lambda^2)$.
The same $C_0$ appears in $\Phi$ and $D$.

| In the paper | Lean | Main inputs |
|---|---|---|
| (2.1) and (2.2). The lower and upper trace roots are nonnegative shifts with positive inner matrices | [`deltaMinus_spec`](lean/SingularValueBounds/Manuscript/Shifts.lean#L46), [`deltaPlus_spec`](lean/SingularValueBounds/Manuscript/Shifts.lean#L61) | [`balance_spec`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L118) at $c=0$, [`pd_inverse_anti`](lean/SingularValueBounds/Manuscript/Shifts.lean#L18), [`profile_strictAnti`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L46) |
| Uniqueness among admissible solutions | [`deltaMinus_unique`](lean/SingularValueBounds/Manuscript/Shifts.lean#L80), [`deltaPlus_unique`](lean/SingularValueBounds/Manuscript/Shifts.lean#L93) | The two specifications and [`profile_strictAnti`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L46) |
| (2.3). The two exponential moment bounds | [`shift_mgf`](lean/SingularValueBounds/Manuscript/Lemma.lean#L29) | [`ShiftBound`](lean/SingularValueBounds/Manuscript/Process.lean#L18) specifies the goal. [`shiftMGF_of_scalar`](lean/SingularValueBounds/Manuscript/Reduced.lean#L73) uses [`projection_scale`](lean/SingularValueBounds/Manuscript/Lemma.lean#L18), [`U_mean`](lean/SingularValueBounds/Manuscript/Projection.lean#L37), both shift comparisons and [`V_mgf`](lean/SingularValueBounds/Manuscript/Weights.lean#L212) |

### Constructing the barriers

Read [`advance`](lean/SingularValueBounds/Manuscript/Construction.lean#L54) as one update. In the state `z`, `z.1` is $R_k$, `z.2.1` is the
sum of the shifts and `z.2.2` is the sum of the corrections. The first
element of the list is the most recent row. The invariant [`Barrier`](lean/SingularValueBounds/Manuscript/Construction.lean#L84)
records the positive gap and the bound on the potential.

| In the paper | Lean | Main inputs |
|---|---|---|
| $H_m=A^\top A$ and strict separation at both singular-value indices | [`gram_all`](lean/SingularValueBounds/Manuscript/Spectrum.lean#L20), [`terminal_separation`](lean/SingularValueBounds/Manuscript/Spectrum.lean#L49) | [`strict_separation`](lean/SingularValueBounds/Manuscript/Spectrum.lean#L33) and `NLAlib.singularValues_sq` |
| Initial distance $(n+C_0L\sqrt n)/\varepsilon$ gives $\Phi(R_0)=\varepsilon$ | [`initial_potential`](lean/SingularValueBounds/Manuscript/Budget.lean#L41), [`start_barrier`](lean/SingularValueBounds/Manuscript/Construction.lean#L91) | [`identity_fro`](lean/SingularValueBounds/Manuscript/Budget.lean#L35), [`initialR_pos`](lean/SingularValueBounds/Manuscript/Budget.lean#L26) and [`initialR_inv`](lean/SingularValueBounds/Manuscript/Budget.lean#L29) |
| Least nonnegative correction, zero exactly when already feasible and giving equality when positive | [`correction_le_iff`](lean/SingularValueBounds/Manuscript/Correction.lean#L52), [`correction_zero_iff`](lean/SingularValueBounds/Manuscript/Correction.lean#L69), [`correction_spec`](lean/SingularValueBounds/Manuscript/Correction.lean#L60) | [`balance_spec`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L118) with $c=C_0L$ and [`profile_strictAnti`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L46) |
| The update is measurable in the previous state and next row | [`measurable_advance`](lean/SingularValueBounds/Manuscript/Construction.lean#L62) | Both measurable shifts, [`measurable_inverse`](lean/SingularValueBounds/Manuscript/Construction.lean#L31) and [`measurable_correction`](lean/SingularValueBounds/Manuscript/Correction.lean#L90) via [`continuousOn_correction`](lean/SingularValueBounds/Manuscript/Correction.lean#L74) |
| Positive gap and potential invariant at every prefix | [`advance_barrier`](lean/SingularValueBounds/Manuscript/Construction.lean#L97), [`construct_barriers`](lean/SingularValueBounds/Manuscript/Construction.lean#L126), [`barrier_separation`](lean/SingularValueBounds/Manuscript/Construction.lean#L136) | [`start_barrier`](lean/SingularValueBounds/Manuscript/Construction.lean#L91), [`shift_spec`](lean/SingularValueBounds/Manuscript/Construction.lean#L47), [`update_gap`](lean/SingularValueBounds/Manuscript/Construction.lean#L35), [`resolvent_inv`](lean/SingularValueBounds/Manuscript/Resolvent.lean#L30), [`correction_spec`](lean/SingularValueBounds/Manuscript/Correction.lean#L60) and the correction cost |

### Bounding the sum of corrections

| In the paper | Lean | Main inputs |
|---|---|---|
| Trace loss at least $\omega_k\lVert R_k\rVert_F^2$ | [`trace_loss`](lean/SingularValueBounds/Manuscript/Correction.lean#L32) | [`trace_difference`](lean/SingularValueBounds/Manuscript/Correction.lean#L28) via [`resolvent_identity`](lean/SingularValueBounds/Manuscript/Correction.lean#L19) and a common eigenbasis |
| Telescope the reciprocal slack to obtain $\sum_k\omega_k\le C_0L\sqrt n/\varepsilon$ | [`correction_cost`](lean/SingularValueBounds/Manuscript/Budget.lean#L70), [`sum_corrections`](lean/SingularValueBounds/Manuscript/Construction.lean#L140) | [`slack_bounds`](lean/SingularValueBounds/Manuscript/Budget.lean#L64), [`trace_loss`](lean/SingularValueBounds/Manuscript/Correction.lean#L32), equality for positive corrections, [`initial_slack`](lean/SingularValueBounds/Manuscript/Budget.lean#L51) and [`correction_sum`](lean/SingularValueBounds/Manuscript/Budget.lean#L85) |

### Bounding the sum of shifts

| In the paper | Lean | Main inputs |
|---|---|---|
| Integrate over the independent past and fresh row | [`independent_step`](lean/SingularValueBounds/Manuscript/Iteration.lean#L21), [`walk_bound`](lean/SingularValueBounds/Manuscript/Iteration.lean#L90) | Product of the laws, [`walk_measurable`](lean/SingularValueBounds/Manuscript/Iteration.lean#L61), [`measurable_fillPast`](lean/SingularValueBounds/Manuscript/Iteration.lean#L79), [`walk_congr`](lean/SingularValueBounds/Manuscript/Iteration.lean#L68) and independence of disjoint index sets |
| Iterate the exponential estimate for the signed deviations | [`sum_shifts`](lean/SingularValueBounds/Manuscript/Process.lean#L44) | [`walk_bound`](lean/SingularValueBounds/Manuscript/Iteration.lean#L90), [`weight_update`](lean/SingularValueBounds/Manuscript/Process.lean#L35), [`measurable_advance`](lean/SingularValueBounds/Manuscript/Construction.lean#L62), [`construct_barriers`](lean/SingularValueBounds/Manuscript/Construction.lean#L126) and [`ShiftBound`](lean/SingularValueBounds/Manuscript/Process.lean#L18) |
| Combine the terminal bound and Markov estimate separately for each $p>0$ | [`process_bound`](lean/SingularValueBounds/Manuscript/Process.lean#L88) | [`terminal_separation`](lean/SingularValueBounds/Manuscript/Spectrum.lean#L49), [`sum_corrections`](lean/SingularValueBounds/Manuscript/Construction.lean#L140), [`total_distance`](lean/SingularValueBounds/Manuscript/Process.lean#L77), [`sum_shifts`](lean/SingularValueBounds/Manuscript/Process.lean#L44) and [`exponential_markov`](lean/SingularValueBounds/Manuscript/Iteration.lean#L132) |
| Lower shift sum at $x=2\sqrt m\,r$ | [`lower_shift_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L35) | Take $\lambda=r/(D\sqrt m)$ for $0<r\le\sqrt m/2$. For larger $r$ the event is empty. |

### Tails and conclusion

Write $d=K\sqrt{n+2C_0L\sqrt n}$ and $r=K\sqrt{C_0L/2}\,t$.

| In the paper | Lean | Main inputs |
|---|---|---|
| Lower tail. Choose $p=d/(\sqrt m-d)$ for a nonnegative threshold, including zero | [`lower_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L63) | [`ProcessBound`](lean/SingularValueBounds/Manuscript/Tails.lean#L28), [`lower_shift_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L35) and nonnegativity of the singular values |
| Upper tail. Choose $s=\sqrt m+r$, $p=d/(s+d)$ | [`upper_shift_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L91), [`upper_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L119) | [`ProcessBound`](lean/SingularValueBounds/Manuscript/Tails.lean#L28), $x=s^2-m$ and $\lambda=r/(Ds)$ for every $r>0$ |
| Conclusion (1.1)–(1.2). $d\le K\sqrt n+C_0KL$, $r^2/D=t^2/2$ and the two inclusive event inclusions | [`edge_le`](lean/SingularValueBounds/Manuscript/Results.lean#L16), [`slopes`](lean/SingularValueBounds/Manuscript/Results.lean#L26), [`of_shift_bound`](lean/SingularValueBounds/Manuscript/Results.lean#L44) | Both tails for $t>0$ and the probability bound one for $t=0$ |

## Section 3

This section proves [Lemma 2.1](#lemma-21). The two inequalities in
[(3.4)](#32-shift-comparisons) control different shifts. For example,
[Section 3.5](#35-upper-shift) needs the comparison for every
$0\le s\le\Delta_+$ to control the upper tail.

[Opening](#opening-of-section-3) · [3.1 Reduction](#31-reduction) ·
[3.2 Shift comparisons](#32-shift-comparisons) · [3.3 Exponential moments](#33-exponential-moments) ·
[3.4 Lower shift](#34-lower-shift) · [3.5 Upper shift](#35-upper-shift)

### Opening of Section 3

The forms are [`U`](lean/SingularValueBounds/Manuscript/Basic.lean#L39) and [`V`](lean/SingularValueBounds/Manuscript/Basic.lean#L43). In the comparison at the lower edge, $V$ means $V_0$. In the upper tail calculation $s$ is deterministic. Set $q_s=1/F+s/2$ and $\eta=1/(12K^2F)$.

| In the paper | Lean | Main inputs |
|---|---|---|
| §§2–3. $F>0$ for $R\succ0$ and $\mathrm{tr}(R^2)=F^2$ | [`fro_pos`](lean/SingularValueBounds/Manuscript/Basic.lean#L24), [`trace_sq_eq_fro_sq`](lean/SingularValueBounds/Manuscript/Basic.lean#L27) | [`fro_eq_frobNorm`](lean/SingularValueBounds/Manuscript/Basic.lean#L21) and the Hermitian trace formula |
| Diagonalise the scalar displacement in one basis | [`basisDiag_spectral`](lean/SingularValueBounds/Manuscript/Resolvent.lean#L43), [`resolvent_basisDiag`](lean/SingularValueBounds/Manuscript/Resolvent.lean#L92) | Spectral theorem, [`basisDiag_add_scalar`](lean/SingularValueBounds/Manuscript/Resolvent.lean#L59), [`basisDiag_inv`](lean/SingularValueBounds/Manuscript/Resolvent.lean#L76) |
| §§2–3. Solve $\mathrm{tr}(T)+c\lVert T\rVert_F=\varepsilon$ for $T=(B+sI)^{-1}$ in the positive domain | [`profile_exists`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L95), [`balance_spec`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L118) | [`continuousAt_profile`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L29), [`profile_pole`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L76), [`profile_atTop`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L59) and the intermediate value theorem |
| §§2–3. Joint continuity on the positive domain and measurability after extending by zero | [`continuousOn_shifts`](lean/SingularValueBounds/Manuscript/Shifts.lean#L104), [`measurable_deltaMinus`](lean/SingularValueBounds/Manuscript/Shifts.lean#L146), [`measurable_deltaPlus`](lean/SingularValueBounds/Manuscript/Shifts.lean#L155) | [`tendsto_balance`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L195) brackets the root using [`eventually_profile`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L184) and [`quadratic_pos_open`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L144). [`measurableSet_posDef`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L167) handles the extension |
| Continuity in the row at fixed $R$ | [`continuous_deltaMinus`](lean/SingularValueBounds/Manuscript/Shifts.lean#L140), [`continuous_deltaPlus`](lean/SingularValueBounds/Manuscript/Shifts.lean#L143) | [`continuousOn_shifts`](lean/SingularValueBounds/Manuscript/Shifts.lean#L104) at fixed $R$ |
| (3.1). $U\ge0$ and $\mathbb E U=1$ | [`U_nonneg`](lean/SingularValueBounds/Manuscript/Projection.lean#L32), [`U_mean`](lean/SingularValueBounds/Manuscript/Projection.lean#L37) | Isotropy, integrability of the quadratic form and [`trace_sq_eq_fro_sq`](lean/SingularValueBounds/Manuscript/Basic.lean#L27) |
| Scale $4K^2$ for $U$ | [`U_scale`](lean/SingularValueBounds/Manuscript/Projection.lean#L101), [`projection_scale`](lean/SingularValueBounds/Manuscript/Lemma.lean#L18) | [`U_projection`](lean/SingularValueBounds/Manuscript/Projection.lean#L82), [`projection_square`](lean/SingularValueBounds/Manuscript/Projection.lean#L47) at $1/(4K^2)$ and [`convex_exp_integral`](lean/SingularValueBounds/Manuscript/Projection.lean#L59) |
| Nonnegative cap and floor, with $X_+=0$ for $p\ge1$ | [`Xminus`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L17), [`Xplus`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L21), [`Xminus_nonneg`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L24), [`Xplus_nonneg`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L28) | Nonnegative shifts and $U\ge0$ |

### 3.1 Reduction

| In the paper | Lean | Main inputs |
|---|---|---|
| Exponential integrability at a positive scale, with expectation at most two | [`PsiScale`](lean/SingularValueBounds/Manuscript/Scale.lean#L19), [`PsiScale.mono`](lean/SingularValueBounds/Manuscript/Scale.lean#L42), [`PsiScale.center`](lean/SingularValueBounds/Manuscript/Scale.lean#L75) | [`scalarExp_le`](lean/SingularValueBounds/Manuscript/Scale.lean#L28), [`PsiScale.integrable`](lean/SingularValueBounds/Manuscript/Scale.lean#L46) and Jensen's inequality |
| **Lemma 3.1** for centred $Y$ at scale $CK^2$ and $\mathbb E\lvert Y\rvert\le4$ | [`centered_scalar_mgf`](lean/SingularValueBounds/Manuscript/Scalar.lean#L102) | [`centeredThreshold`](lean/SingularValueBounds/Manuscript/Scalar.lean#L21), [`scalar_majorant`](lean/SingularValueBounds/Manuscript/Scalar.lean#L60) at cutoff $8CK^2L$ and [`scalar_cost`](lean/SingularValueBounds/Manuscript/Scalar.lean#L86) |
| (3.2). Centre at each mean, then shift to one. Lean uses the exponential form | [`shift_center_mgf`](lean/SingularValueBounds/Manuscript/ScalarCenter.lean#L18), [`reduced_shift_mgf`](lean/SingularValueBounds/Manuscript/ScalarCenter.lean#L45) | [`PsiScale.center`](lean/SingularValueBounds/Manuscript/Scale.lean#L75), [`centered_scalar_mgf`](lean/SingularValueBounds/Manuscript/Scalar.lean#L102) at $-\lambda$ and $+\lambda$ and the respective mean bounds |
| (3.3). Common scale and both means, proved in §§3.4–3.5 | [`shift_norm_mean`](lean/SingularValueBounds/Manuscript/Reduced.lean#L37) | [`scalarThreshold`](lean/SingularValueBounds/Manuscript/Reduced.lean#L21) first supplies $C_0\ge24$, then the weight threshold at 96 and centring threshold at 192 |

### 3.2 Shift comparisons

| In the paper | Lean | Main inputs |
|---|---|---|
| Both signed Sherman–Morrison formulas | [`rank_one_trace`](lean/SingularValueBounds/Manuscript/ResolventUpdate.lean#L59) | [`rank_one_denominator`](lean/SingularValueBounds/Manuscript/ResolventUpdate.lean#L23) and [`rank_one_inverse`](lean/SingularValueBounds/Manuscript/ResolventUpdate.lean#L43) |
| (3.4), left inequality. $V_s$ decreases and the endpoint gives $(1-V_s)\Delta_+\le U$ throughout $[0,\Delta_+]$ | [`V_antitone`](lean/SingularValueBounds/Manuscript/ResolventBounds.lean#L40), [`shift_comparison_plus`](lean/SingularValueBounds/Manuscript/Comparison.lean#L56) | [`resolvent_square_order`](lean/SingularValueBounds/Manuscript/ResolventBounds.lean#L25), [`upper_trace_gain`](lean/SingularValueBounds/Manuscript/Comparison.lean#L22), [`trace_product_lower`](lean/SingularValueBounds/Manuscript/ResolventBounds.lean#L47) |
| (3.4), right inequality, via (3.5). $U\le(1+V_0)\Delta_-$, including $\Delta_-F\ge1$ | [`shift_comparison_minus_factored`](lean/SingularValueBounds/Manuscript/Comparison.lean#L107), [`shift_comparison_minus`](lean/SingularValueBounds/Manuscript/Comparison.lean#L122) | [`lower_trace_loss`](lean/SingularValueBounds/Manuscript/Comparison.lean#L70), [`lower_trace_estimate`](lean/SingularValueBounds/Manuscript/Comparison.lean#L82) using [`fro_sq_mono`](lean/SingularValueBounds/Manuscript/ResolventUpdate.lean#L74) and [`trace_product_upper`](lean/SingularValueBounds/Manuscript/ResolventBounds.lean#L60) |

### 3.3 Exponential moments

| In the paper | Lean | Main inputs |
|---|---|---|
| Gaussian linearisation and diagonal MGF | [`gaussian_comparison`](lean/SingularValueBounds/Manuscript/Gaussian.lean#L50), [`diagonal_mgf`](lean/SingularValueBounds/Manuscript/Gaussian.lean#L102) | [`linear_compare`](lean/SingularValueBounds/Manuscript/Gaussian.lean#L31), Tonelli, Gaussian transforms and [`gaussian_factor`](lean/SingularValueBounds/Manuscript/Gaussian.lean#L92) |
| **Lemma 3.2** for any positive semidefinite matrix, including singular matrices, without isotropy | [`quadratic_mgf`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L78) | [`quadratic_mgf_in_basis`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L50) uses [`rotated_proxy`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L39), [`diagonal_mgf`](lean/SingularValueBounds/Manuscript/Gaussian.lean#L102), [`basisDiag_specNorm`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L25) and [`basisDiag_fro_sq_all`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L32) |
| Matrix $B$ for $q_sV_s$ satisfies $0\preceq B\preceq2I$ and $R_s+sR_s^2\preceq R$ | [`VMatrix_form`](lean/SingularValueBounds/Manuscript/Weights.lean#L20), [`VMatrix_bounds`](lean/SingularValueBounds/Manuscript/Weights.lean#L66) | [`shifted_entry`](lean/SingularValueBounds/Manuscript/Weights.lean#L41) in the common eigenbasis |
| (3.6). $\log\mathbb E\exp(q_s(V_s-p)/(6K^2))\le q_sF(3-C_0L)/6\le(3-C_0L)/6$ | [`V_log_mgf`](lean/SingularValueBounds/Manuscript/Weights.lean#L171), [`V_mgf`](lean/SingularValueBounds/Manuscript/Weights.lean#L212) | [`quadratic_mgf`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L78), [`sixth_estimate`](lean/SingularValueBounds/Manuscript/Weights.lean#L150), [`V_trace_bound`](lean/SingularValueBounds/Manuscript/Weights.lean#L126) and $C_0L\ge3$ for the last inequality |
| (3.7). $\mathbb E[W\exp(\eta(V_0-p))]\le1$ for a possibly dependent nonnegative weight | [`weighted_V_mgf`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L61) | [`PsiScale.second_moment`](lean/SingularValueBounds/Manuscript/Scale.lean#L57), [`scalar_cauchy`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L19), [`V_mgf`](lean/SingularValueBounds/Manuscript/Weights.lean#L212) at zero and [`scalar_weight_cost`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L45) |

### 3.4 Lower shift

| In the paper | Lean | Main inputs |
|---|---|---|
| Scale $8K^2$ and expectation at most two for $X_-$ | [`Xminus_scale`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L56), [`Xminus_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L70) | [`Xminus_le_twice`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L46), [`U_scale`](lean/SingularValueBounds/Manuscript/Projection.lean#L101) and [`U_mean`](lean/SingularValueBounds/Manuscript/Projection.lean#L37) |
| $\mathbb E X_-\ge1$ | [`Xminus_pointwise`](lean/SingularValueBounds/Manuscript/Means.lean#L25), [`Xminus_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L70) | Lower comparison, $\eta p/2\ge1$, [`weighted_V_mgf`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L61) and [`scalar_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L60) |

### 3.5 Upper shift

| In the paper | Lean | Main inputs |
|---|---|---|
| Upper tail at $s=t/(1-p)$ for $p<1$, $t>0$ | [`Xplus_large`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L68), [`Xplus_tail`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L96) | Upper comparison on the whole interval, [`V_mgf`](lean/SingularValueBounds/Manuscript/Weights.lean#L212) and [`scalar_markov`](lean/SingularValueBounds/Manuscript/ScalarTail.lean#L17) |
| Scale $96K^2$ for $X_+$ | [`Xplus_scale`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L118) | [`Xplus_tail`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L96), the scale for $U$ and [`PsiScale.of_tail`](lean/SingularValueBounds/Manuscript/ScalarTail.lean#L69) via [`scalar_layercake`](lean/SingularValueBounds/Manuscript/ScalarTail.lean#L29) |
| $\mathbb E X_+\le1$ | [`Xplus_pointwise`](lean/SingularValueBounds/Manuscript/Means.lean#L41), [`Xplus_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L86) | Upper comparison at zero, the floor estimate, [`weighted_V_mgf`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L61) and [`scalar_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L60) |
| Combine the estimates to prove (3.3) | [`shift_norm_mean`](lean/SingularValueBounds/Manuscript/Reduced.lean#L37) | [`Xminus_scale`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L56), [`Xplus_scale`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L118), [`Xminus_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L70), [`Xplus_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L86) and [`weighted_V_mgf`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L61) |
| Return to (2.3). Transfer both bounds to the original shifts for $0\le\lambda\le1/D$ | [`shiftMGF_of_scalar`](lean/SingularValueBounds/Manuscript/Reduced.lean#L73) | [`shift_norm_mean`](lean/SingularValueBounds/Manuscript/Reduced.lean#L37), [`reduced_shift_mgf`](lean/SingularValueBounds/Manuscript/ScalarCenter.lean#L45), [`Xminus_le_shift`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L35) and [`shift_le_Xplus`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L39) |

## Choice of the universal constant

The cutoffs use $U=a^\top R^2a/F^2$. The lower comparison variable is
$(1+p)\min(\Delta_-,U/(1+p/2))$. The upper is zero for $p\ge1$ and
$(1-p)\max(\Delta_+,U/(1-p/2))$ otherwise. Their common scale coefficient
96 is obtained before choosing $C_0$. A scale $b>0$ means integrability of
$\exp(\lvert Y\rvert/b)$ with expectation at most two. For a nonnegative
variable, the strict tail $3\exp(-t/(24K^2))$ suffices for scale $96K^2$.
Centring doubles this scale. The witness is

$$
C_0=\max\{24,\ 27+24\cdot96,\ 32\cdot192+128\cdot192^2\}.
$$

The choice precedes all data, including $K$. It serves only to prove existence.
The [numerical proofs](README.md#numerical-proofs-of-13-and-14) establish the smaller coefficients in (1.3) and (1.4) independently.

### Measurability and endpoints

Strict bracketing of the unique roots proves joint continuity in the row
and resolvent, extending the fixed-matrix continuity argument to a random past.
The least correction is the positive part of the root for the potential.
Its sublevel at $s\ge0$ is exactly feasibility at $s$. In particular, the
resolvent inverse after correction is the previous provisional inverse plus
$\omega I$. All inverse identities are used on the positive definite domain.

The iteration integrates against the joint law of the past and the new row,
which factors by independence. It needs only almost-everywhere measurability of
the given rows and a deterministic bound at every reachable state. No change
of the underlying random matrix is necessary. The positive definite gap at
every prefix yields strict spectral separation. In the lower bound, only a
strictly negative threshold is discarded. The case of a zero threshold is
proved by the barrier, so atoms at zero are covered.

### Published inputs and local arguments

* [Jeong, Li, Plan and Yılmaz (2022)](https://doi.org/10.1002/cpa.22024),
  pp. 1718–1722, Theorem 1.3, (2.4) and Remark 2.2. The scalar estimate uses
  a centred variable of scale $K^2$ with $K\ge6/5$ and first absolute moment
  at most two, with a change of constants for a fixed larger moment bound.
  Here a direct split of the exponential remainder at $8CK^2L$ proves
  Lemma 3.1 for $K\ge1$, scale $CK^2$ and first absolute moment at most four.
* [Hsu, Kakade and Zhang (2012)](https://doi.org/10.1214/ECP.v17-2079),
  p. 3, (2.1) and Remark 2.3. With zero mean, proxy $K^2$ and Gram matrix $B$,
  Gaussian linearisation bounds the log MGF of $a^\top B a$ by
  $\lambda K^2\mathrm{tr}(B)+\lambda^2K^4\lVert B\rVert_F^2/(1-2\lambda K^2\lVert B\rVert_2)$
  for $\lambda\ge0$ with $2\lambda K^2\lVert B\rVert_2<1$. The proof diagonalises
  $B$ and uses the public Gaussian transforms. In the weighted estimate the
  rescaled elementary inequality $2xy\le x^2+y^2$ gives the Cauchy–Schwarz step.
* [Srivastava and Vershynin (2013)](https://doi.org/10.1214/12-AOP760),
  pp. 3097–3098, Lemma 3.3. The rank-one inverse identity in the proof of the
  sufficient upper displacement criterion is proved for both signs here.
  Positive denominators follow from the inner matrix inequalities. The lower
  estimate clears the denominator in a common eigenbasis.
* [Chafaï and Tikhomirov (2018)](https://doi.org/10.1007/s00440-017-0778-9),
  pp. 874–875 and 886, Lemmas 3.5 and 4.7. These estimates charge their
  integer corrections to drops of the trace. Here the continuous least
  correction is charged to the drop of the reciprocal slack
  $1/(\varepsilon-\mathrm{tr}(R))$, giving $C_0L\sqrt n/\varepsilon$.

## Check the proof locally

After [setting up Lean and the dependencies](lean/README.md#first-time-setup-and-lake-build),
run this command from the repository root to check just the argument in
Sections 2 and 3.

```sh
lake build SingularValueBounds.Manuscript.Results
```

A successful build checks the entry point containing both [`symbolic`](lean/SingularValueBounds/Manuscript/Results.lean#L88) and
[`main`](lean/SingularValueBounds/Manuscript/Results.lean#L95). Lake can reuse compiled dependencies. To check a single part while
reading, substitute the module containing that step. For example, the two
inequalities in (3.4) are in `Comparison.lean`.

```sh
lake build SingularValueBounds.Manuscript.Comparison
```

For an already configured [external workspace](lean/README.md#environment-and-storage),
the bounded build of the paper's proof is

```sh
python3 -B scripts/build_lean_modules.py --work-dir "$(./lean/setup.sh)" \
  --target SingularValueBounds.Manuscript.Results
```

The [additional checks](lean/README.md#additional-verification) cover all
eight statements, including the [slope obstructions](OPTIMALITY.md). Run `./lean/check-statements.sh` for the exact statements,
axioms, imports and proof paths, or `./lean/verify.sh` for independent kernel
replay as well.

### Reading the verification report

Look for the final `PASS` line and the `CHECKED_INPUTS_SHA256` digest. For example, one
`MANUSCRIPT_PATH` line contains
`SubGaussian.Manuscript.symbolic -> SubGaussian.Manuscript.shift_lemma`.
It records the use of Lemma 2.1 in deriving the symbolic quartet.

`MANUSCRIPT_IMPORTS_COMPLETE` records the source and isolated compiled closure.
`MANUSCRIPT_PATH` lines give paths from individual proof bodies through
the project declarations they use. The [obligations](lean/Verification/ManuscriptPaths.lean)
start at the existential theorem and check the defining module of every named
destination. Corollaries such as uniqueness of each root and the zero-correction
criterion are linked in the tables for reference. The argument uses the underlying
strict monotonicity and least-correction characterisation directly. The traversal
checks syntactic occurrences in values and skips declaration types. Reviewing
the mathematical role of each step still requires reading the proofs.
