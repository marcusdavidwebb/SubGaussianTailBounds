# The resolvent proof of Theorem 1.1

Start at [`SubGaussian.Manuscript.main`](lean/SingularValueBounds/Manuscript/Results.lean).
Its witness comes from the symbolic theorem in the same file. The proof shares
only [the statement](MainTheoremStatement.lean) with the numerical proof family.
It uses Lean, Mathlib and the pinned NLA-lib directly.

The proof has two parts. A one-row estimate controls a shift that preserves
the trace of a resolvent. Applying this estimate successively to independent
rows gives the two tail bounds. A separate correction keeps the resolvent
inside the domain of the one-row estimate.

With the [pinned dependencies](lean/README.md) available, compile this proof by itself.

```sh
lake build SingularValueBounds.Manuscript.Results
```

In an already configured external workspace the bounded alternative from the repository root is

```sh
python3 -B scripts/build_lean_modules.py --work-dir "$(./lean/setup.sh)" \
  --target SingularValueBounds.Manuscript.Results
```

Run `./lean/check-statements.sh` to check the four exact types, universes,
axioms and the independence and proof paths described below. Run
`./lean/verify.sh` for independent kernel replay as well.

## Statement and proof map

For independent centred isotropic rows with sub-Gaussian variance proxy $K^2$, take $m\ge n\ge1$, $K\ge1$, $L=\log(eK)$ and $t\ge0$. There is one universal $C_0>0$ such that

$$
\Pr\!\left(\sigma_{\min}(A)\le\sqrt m-K\sqrt n-C_0KL-\sqrt{2C_0}\,K\sqrt L\,t\right)\le e^{-t^2/2},
$$

$$
\Pr\!\left(\sigma_{\max}(A)\ge\sqrt m+K\sqrt n+C_0KL+\sqrt{C_0/2}\,K\sqrt L\,t\right)\le e^{-t^2/2}.
$$

The [root statement](MainTheoremStatement.lean) uses indices $n-1$ and $0$ respectively. Both events include equality, even at zero. All declarations below are in `SubGaussian.Manuscript`. The tables give the main inputs to each step, including some useful corollaries of the argument.

| Result | Lean | Main inputs |
|---|---|---|
| Theorem 1.1 with four nonnegative coefficients | [`main`](lean/SingularValueBounds/Manuscript/Results.lean#L95) | [`symbolic`](lean/SingularValueBounds/Manuscript/Results.lean#L88) and nonnegativity of square roots |
| The symbolic quartet from a single constant | [`symbolic`](lean/SingularValueBounds/Manuscript/Results.lean#L88) | [`shift_lemma`](lean/SingularValueBounds/Manuscript/Lemma.lean#L53) and [`of_shift_bound`](lean/SingularValueBounds/Manuscript/Results.lean#L44) |
| §2 for any positive constant satisfying Lemma 2.1 | [`of_shift_bound`](lean/SingularValueBounds/Manuscript/Results.lean#L44) | [`process_bound`](lean/SingularValueBounds/Manuscript/Process.lean#L88), [`lower_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L63), [`upper_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L119), [`edge_le`](lean/SingularValueBounds/Manuscript/Results.lean#L16), [`slopes`](lean/SingularValueBounds/Manuscript/Results.lean#L26) |
| Lemma 2.1 at all sufficiently large constants | [`shift_mgf`](lean/SingularValueBounds/Manuscript/Lemma.lean#L29) | [`ShiftBound`](lean/SingularValueBounds/Manuscript/Process.lean#L18) specifies the goal. [`shiftMGF_of_scalar`](lean/SingularValueBounds/Manuscript/Reduced.lean#L73) uses [`projection_scale`](lean/SingularValueBounds/Manuscript/Lemma.lean#L18), [`U_mean`](lean/SingularValueBounds/Manuscript/Projection.lean#L37), both shift comparisons and [`V_mgf`](lean/SingularValueBounds/Manuscript/Weights.lean#L212) |

### Conventions and measurable roots

Write $F=\lVert R\rVert_F$, $R_s=(R^{-1}+sI)^{-1}$ and $\Phi(R)=\operatorname{tr}R+C_0LF$. For the shared parameters put $p=K^2\varepsilon$ and $D=C_0K^2L$.

| Step | Lean | Main inputs |
|---|---|---|
| §1. Unit projections and the all-direction proxy agree at the same witness | [`unit_projection_iff`](lean/SingularValueBounds/Manuscript/Vector.lean#L18), [`projection_moments`](lean/SingularValueBounds/Manuscript/Vector.lean#L46) | Euclidean scaling including the zero vector, scalar MGF integrability and centring |
| §§2–3. $F>0$ for $R\succ0$ and $\operatorname{tr}(R^2)=F^2$ | [`fro_pos`](lean/SingularValueBounds/Manuscript/Basic.lean#L24), [`trace_sq_eq_fro_sq`](lean/SingularValueBounds/Manuscript/Basic.lean#L27) | [`fro_eq_frobNorm`](lean/SingularValueBounds/Manuscript/Basic.lean#L21) and the Hermitian trace formula |
| §3 opening. Diagonalise the scalar displacement in one basis | [`basisDiag_spectral`](lean/SingularValueBounds/Manuscript/Resolvent.lean#L43), [`resolvent_basisDiag`](lean/SingularValueBounds/Manuscript/Resolvent.lean#L92) | Spectral theorem, [`basisDiag_add_scalar`](lean/SingularValueBounds/Manuscript/Resolvent.lean#L59), [`basisDiag_inv`](lean/SingularValueBounds/Manuscript/Resolvent.lean#L76) |
| §§2–3. Solve $\operatorname{tr}T+c\lVert T\rVert_F=\varepsilon$ for $T=(B+sI)^{-1}$ in the positive domain | [`profile_exists`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L95), [`balance_spec`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L118) | [`continuousAt_profile`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L29), [`profile_pole`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L76), [`profile_atTop`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L59) and the intermediate value theorem |
| §3 opening. Both trace roots are nonnegative shifts with positive inner matrices | [`deltaMinus_spec`](lean/SingularValueBounds/Manuscript/Shifts.lean#L46), [`deltaPlus_spec`](lean/SingularValueBounds/Manuscript/Shifts.lean#L61) | [`balance_spec`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L118) at $c=0$, [`pd_inverse_anti`](lean/SingularValueBounds/Manuscript/Shifts.lean#L18), [`profile_strictAnti`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L46) |
| §3 opening. Uniqueness among admissible solutions | [`deltaMinus_unique`](lean/SingularValueBounds/Manuscript/Shifts.lean#L80), [`deltaPlus_unique`](lean/SingularValueBounds/Manuscript/Shifts.lean#L93) | The two specifications and [`profile_strictAnti`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L46) |
| §§2–3. Joint continuity on the positive domain and measurability after extending by zero | [`continuousOn_shifts`](lean/SingularValueBounds/Manuscript/Shifts.lean#L104), [`measurable_deltaMinus`](lean/SingularValueBounds/Manuscript/Shifts.lean#L146), [`measurable_deltaPlus`](lean/SingularValueBounds/Manuscript/Shifts.lean#L155) | [`tendsto_balance`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L195) brackets the root using [`eventually_profile`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L184) and [`quadratic_pos_open`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L144). [`measurableSet_posDef`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L167) handles the extension |
| §3 opening. Continuity in the row at fixed $R$ | [`continuous_deltaMinus`](lean/SingularValueBounds/Manuscript/Shifts.lean#L140), [`continuous_deltaPlus`](lean/SingularValueBounds/Manuscript/Shifts.lean#L143) | [`continuousOn_shifts`](lean/SingularValueBounds/Manuscript/Shifts.lean#L104) at fixed $R$ |
| §3. Exponential integrability at a positive scale, with expectation at most two | [`PsiScale`](lean/SingularValueBounds/Manuscript/Scale.lean#L19), [`PsiScale.mono`](lean/SingularValueBounds/Manuscript/Scale.lean#L42), [`PsiScale.center`](lean/SingularValueBounds/Manuscript/Scale.lean#L75) | [`scalarExp_le`](lean/SingularValueBounds/Manuscript/Scale.lean#L28), [`PsiScale.integrable`](lean/SingularValueBounds/Manuscript/Scale.lean#L46) and Jensen's inequality |

### §3. Proof of Lemma 2.1

The forms are [`U`](lean/SingularValueBounds/Manuscript/Basic.lean#L39) and [`V`](lean/SingularValueBounds/Manuscript/Basic.lean#L43). In the comparison at the lower edge, $V$ means $V_0$. In the upper tail calculation $s$ is deterministic. Set $q_s=1/F+s/2$ and $\eta=1/(12K^2F)$.

| Step | Lean | Main inputs |
|---|---|---|
| Opening. $U\ge0$ and $\mathbb E U=1$ | [`U_nonneg`](lean/SingularValueBounds/Manuscript/Projection.lean#L32), [`U_mean`](lean/SingularValueBounds/Manuscript/Projection.lean#L37) | Isotropy, integrability of the quadratic form and [`trace_sq_eq_fro_sq`](lean/SingularValueBounds/Manuscript/Basic.lean#L27) |
| Opening. Scale $4K^2$ for $U$ | [`U_scale`](lean/SingularValueBounds/Manuscript/Projection.lean#L101), [`projection_scale`](lean/SingularValueBounds/Manuscript/Lemma.lean#L18) | [`U_projection`](lean/SingularValueBounds/Manuscript/Projection.lean#L82), [`projection_square`](lean/SingularValueBounds/Manuscript/Projection.lean#L47) at $1/(4K^2)$ and [`convex_exp_integral`](lean/SingularValueBounds/Manuscript/Projection.lean#L59) |
| Opening. Nonnegative cap and floor, with $X_+=0$ for $p\ge1$ | [`Xminus`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L17), [`Xplus`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L21), [`Xminus_nonneg`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L24), [`Xplus_nonneg`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L28) | Nonnegative shifts and $U\ge0$ |
| §3.1. Lemma 3.1 for centred $Y$ at scale $CK^2$ and $\mathbb E\lvert Y\rvert\le4$ | [`centered_scalar_mgf`](lean/SingularValueBounds/Manuscript/Scalar.lean#L102) | [`centeredThreshold`](lean/SingularValueBounds/Manuscript/Scalar.lean#L21), [`scalar_majorant`](lean/SingularValueBounds/Manuscript/Scalar.lean#L60) at cutoff $8CK^2L$ and [`scalar_cost`](lean/SingularValueBounds/Manuscript/Scalar.lean#L86) |
| §3.1. Centre each variable at its own mean, then shift the centre to one | [`shift_center_mgf`](lean/SingularValueBounds/Manuscript/ScalarCenter.lean#L18), [`reduced_shift_mgf`](lean/SingularValueBounds/Manuscript/ScalarCenter.lean#L45) | [`PsiScale.center`](lean/SingularValueBounds/Manuscript/Scale.lean#L75), [`centered_scalar_mgf`](lean/SingularValueBounds/Manuscript/Scalar.lean#L102) at $-\lambda$ and $+\lambda$ and the respective mean bounds |
| §3.2. Both signed Sherman–Morrison formulas | [`rank_one_trace`](lean/SingularValueBounds/Manuscript/ResolventUpdate.lean#L59) | [`rank_one_denominator`](lean/SingularValueBounds/Manuscript/ResolventUpdate.lean#L23) and [`rank_one_inverse`](lean/SingularValueBounds/Manuscript/ResolventUpdate.lean#L43) |
| §3.2. $V_s$ decreases and the endpoint gives $(1-V_s)\Delta_+\le U$ throughout $[0,\Delta_+]$ | [`V_antitone`](lean/SingularValueBounds/Manuscript/ResolventBounds.lean#L40), [`shift_comparison_plus`](lean/SingularValueBounds/Manuscript/Comparison.lean#L56) | [`resolvent_square_order`](lean/SingularValueBounds/Manuscript/ResolventBounds.lean#L25), [`upper_trace_gain`](lean/SingularValueBounds/Manuscript/Comparison.lean#L22), [`trace_product_lower`](lean/SingularValueBounds/Manuscript/ResolventBounds.lean#L47) |
| §3.2. $U\le(1+V_0)\Delta_-$, including $\Delta_-F\ge1$ | [`shift_comparison_minus_factored`](lean/SingularValueBounds/Manuscript/Comparison.lean#L107), [`shift_comparison_minus`](lean/SingularValueBounds/Manuscript/Comparison.lean#L122) | [`lower_trace_loss`](lean/SingularValueBounds/Manuscript/Comparison.lean#L70), [`lower_trace_estimate`](lean/SingularValueBounds/Manuscript/Comparison.lean#L82) using [`fro_sq_mono`](lean/SingularValueBounds/Manuscript/ResolventUpdate.lean#L74) and [`trace_product_upper`](lean/SingularValueBounds/Manuscript/ResolventBounds.lean#L60) |
| §3.3. Gaussian linearisation and diagonal MGF | [`gaussian_comparison`](lean/SingularValueBounds/Manuscript/Gaussian.lean#L50), [`diagonal_mgf`](lean/SingularValueBounds/Manuscript/Gaussian.lean#L102) | [`linear_compare`](lean/SingularValueBounds/Manuscript/Gaussian.lean#L31), Tonelli, Gaussian transforms and [`gaussian_factor`](lean/SingularValueBounds/Manuscript/Gaussian.lean#L92) |
| §3.3. Lemma 3.2 for any PSD matrix, including singular matrices, without isotropy | [`quadratic_mgf`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L78) | [`quadratic_mgf_in_basis`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L50) uses [`rotated_proxy`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L39), [`diagonal_mgf`](lean/SingularValueBounds/Manuscript/Gaussian.lean#L102), [`basisDiag_specNorm`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L25) and [`basisDiag_fro_sq_all`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L32) |
| §3.3. Matrix $B$ for $q_sV_s$ satisfies $0\preceq B\preceq2I$ and $R_s+sR_s^2\preceq R$ | [`VMatrix_form`](lean/SingularValueBounds/Manuscript/Weights.lean#L20), [`VMatrix_bounds`](lean/SingularValueBounds/Manuscript/Weights.lean#L66) | [`shifted_entry`](lean/SingularValueBounds/Manuscript/Weights.lean#L41) in the common eigenbasis |
| §3.3. $\log\mathbb E\exp(q_s(V_s-p)/(6K^2))\le q_sF(3-C_0L)/6\le(3-C_0L)/6$ | [`V_log_mgf`](lean/SingularValueBounds/Manuscript/Weights.lean#L171), [`V_mgf`](lean/SingularValueBounds/Manuscript/Weights.lean#L212) | [`quadratic_mgf`](lean/SingularValueBounds/Manuscript/Quadratic.lean#L78), [`sixth_estimate`](lean/SingularValueBounds/Manuscript/Weights.lean#L150), [`V_trace_bound`](lean/SingularValueBounds/Manuscript/Weights.lean#L126) and $C_0L\ge3$ for the last inequality |
| §3.3. $\mathbb E[W\exp(\eta(V_0-p))]\le1$ for a possibly dependent nonnegative weight | [`weighted_V_mgf`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L61) | [`PsiScale.second_moment`](lean/SingularValueBounds/Manuscript/Scale.lean#L57), [`scalar_cauchy`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L19), [`V_mgf`](lean/SingularValueBounds/Manuscript/Weights.lean#L212) at zero and [`scalar_weight_cost`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L45) |
| §3.4. Scale $8K^2$ and expectation at most two for $X_-$ | [`Xminus_scale`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L56), [`Xminus_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L70) | [`Xminus_le_twice`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L46), [`U_scale`](lean/SingularValueBounds/Manuscript/Projection.lean#L101) and [`U_mean`](lean/SingularValueBounds/Manuscript/Projection.lean#L37) |
| §3.4. $\mathbb E X_-\ge1$ | [`Xminus_pointwise`](lean/SingularValueBounds/Manuscript/Means.lean#L25), [`Xminus_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L70) | Lower comparison, $\eta p/2\ge1$, [`weighted_V_mgf`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L61) and [`scalar_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L60) |
| §3.5. Upper tail at $s=t/(1-p)$ for $p<1$, $t>0$ | [`Xplus_large`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L68), [`Xplus_tail`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L96) | Upper comparison on the whole interval, [`V_mgf`](lean/SingularValueBounds/Manuscript/Weights.lean#L212) and [`scalar_markov`](lean/SingularValueBounds/Manuscript/ScalarTail.lean#L17) |
| §3.5. Scale $96K^2$ for $X_+$ | [`Xplus_scale`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L118) | [`Xplus_tail`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L96), the scale for $U$ and [`PsiScale.of_tail`](lean/SingularValueBounds/Manuscript/ScalarTail.lean#L69) via [`scalar_layercake`](lean/SingularValueBounds/Manuscript/ScalarTail.lean#L29) |
| §3.5. $\mathbb E X_+\le1$ | [`Xplus_pointwise`](lean/SingularValueBounds/Manuscript/Means.lean#L41), [`Xplus_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L86) | Upper comparison at zero, the floor estimate, [`weighted_V_mgf`](lean/SingularValueBounds/Manuscript/ScalarWeight.lean#L61) and [`scalar_mean`](lean/SingularValueBounds/Manuscript/Means.lean#L60) |
| §§3.4–3.5. Common scale and both means | [`shift_norm_mean`](lean/SingularValueBounds/Manuscript/Reduced.lean#L37) | [`scalarThreshold`](lean/SingularValueBounds/Manuscript/Reduced.lean#L21) first supplies $C_0\ge24$, then the weight threshold at 96 and centring threshold at 192 |
| §3 completion. Transfer both bounds to the original shifts for $0\le\lambda\le1/D$ | [`shiftMGF_of_scalar`](lean/SingularValueBounds/Manuscript/Reduced.lean#L73) | [`shift_norm_mean`](lean/SingularValueBounds/Manuscript/Reduced.lean#L37), [`reduced_shift_mgf`](lean/SingularValueBounds/Manuscript/ScalarCenter.lean#L45), [`Xminus_le_shift`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L35) and [`shift_le_Xplus`](lean/SingularValueBounds/Manuscript/ScalarShifts.lean#L39) |

### §2. Proof of Theorem 1.1

The state stores the resolvent and the accumulated shifts and corrections. The list head is the latest update. `false` selects the lower edge and `true` the upper. Write $d=K\sqrt{n+2C_0L\sqrt n}$ and $r=K\sqrt{C_0L/2}\,t$.

| Paragraph and step | Lean | Main inputs |
|---|---|---|
| Constructing the barriers. $H_m=A^\top A$ and strict separation at both singular-value indices | [`gram_all`](lean/SingularValueBounds/Manuscript/Spectrum.lean#L20), [`terminal_separation`](lean/SingularValueBounds/Manuscript/Spectrum.lean#L49) | [`strict_separation`](lean/SingularValueBounds/Manuscript/Spectrum.lean#L33) and `NLAlib.singularValues_sq` |
| Initial distance $(n+C_0L\sqrt n)/\varepsilon$ gives $\Phi(R_0)=\varepsilon$ | [`initial_potential`](lean/SingularValueBounds/Manuscript/Budget.lean#L41), [`start_barrier`](lean/SingularValueBounds/Manuscript/Construction.lean#L91) | [`identity_fro`](lean/SingularValueBounds/Manuscript/Budget.lean#L35), [`initialR_pos`](lean/SingularValueBounds/Manuscript/Budget.lean#L26) and [`initialR_inv`](lean/SingularValueBounds/Manuscript/Budget.lean#L29) |
| Least nonnegative correction, zero exactly when already feasible and giving equality when positive | [`correction_le_iff`](lean/SingularValueBounds/Manuscript/Correction.lean#L52), [`correction_zero_iff`](lean/SingularValueBounds/Manuscript/Correction.lean#L69), [`correction_spec`](lean/SingularValueBounds/Manuscript/Correction.lean#L60) | [`balance_spec`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L118) with $c=C_0L$ and [`profile_strictAnti`](lean/SingularValueBounds/Manuscript/ResolventRoot.lean#L46) |
| The update is measurable in the previous state and next row | [`measurable_advance`](lean/SingularValueBounds/Manuscript/Construction.lean#L62) | Both measurable shifts, [`measurable_inverse`](lean/SingularValueBounds/Manuscript/Construction.lean#L31) and [`measurable_correction`](lean/SingularValueBounds/Manuscript/Correction.lean#L90) via [`continuousOn_correction`](lean/SingularValueBounds/Manuscript/Correction.lean#L74) |
| Positive gap and potential invariant at every prefix | [`advance_barrier`](lean/SingularValueBounds/Manuscript/Construction.lean#L97), [`construct_barriers`](lean/SingularValueBounds/Manuscript/Construction.lean#L126), [`barrier_separation`](lean/SingularValueBounds/Manuscript/Construction.lean#L136) | [`start_barrier`](lean/SingularValueBounds/Manuscript/Construction.lean#L91), [`shift_spec`](lean/SingularValueBounds/Manuscript/Construction.lean#L47), [`update_gap`](lean/SingularValueBounds/Manuscript/Construction.lean#L35), [`resolvent_inv`](lean/SingularValueBounds/Manuscript/Resolvent.lean#L30), [`correction_spec`](lean/SingularValueBounds/Manuscript/Correction.lean#L60) and the correction cost |
| Bounding the sum of corrections. Trace loss at least $\omega_k\lVert R_k\rVert_F^2$ | [`trace_loss`](lean/SingularValueBounds/Manuscript/Correction.lean#L32) | [`trace_difference`](lean/SingularValueBounds/Manuscript/Correction.lean#L28) via [`resolvent_identity`](lean/SingularValueBounds/Manuscript/Correction.lean#L19) and a common eigenbasis |
| Telescope the reciprocal slack to obtain $\sum_k\omega_k\le C_0L\sqrt n/\varepsilon$ | [`correction_cost`](lean/SingularValueBounds/Manuscript/Budget.lean#L70), [`sum_corrections`](lean/SingularValueBounds/Manuscript/Construction.lean#L140) | [`slack_bounds`](lean/SingularValueBounds/Manuscript/Budget.lean#L64), [`trace_loss`](lean/SingularValueBounds/Manuscript/Correction.lean#L32), equality for positive corrections, [`initial_slack`](lean/SingularValueBounds/Manuscript/Budget.lean#L51) and [`correction_sum`](lean/SingularValueBounds/Manuscript/Budget.lean#L85) |
| Bounding the sum of shifts. Integrate over the independent past and fresh row | [`independent_step`](lean/SingularValueBounds/Manuscript/Iteration.lean#L21), [`walk_bound`](lean/SingularValueBounds/Manuscript/Iteration.lean#L90) | Product of the laws, [`walk_measurable`](lean/SingularValueBounds/Manuscript/Iteration.lean#L61), [`measurable_fillPast`](lean/SingularValueBounds/Manuscript/Iteration.lean#L79), [`walk_congr`](lean/SingularValueBounds/Manuscript/Iteration.lean#L68) and independence of disjoint index sets |
| Iterate the exponential estimate for the signed deviations | [`sum_shifts`](lean/SingularValueBounds/Manuscript/Process.lean#L44) | [`walk_bound`](lean/SingularValueBounds/Manuscript/Iteration.lean#L90), [`weight_update`](lean/SingularValueBounds/Manuscript/Process.lean#L35), [`measurable_advance`](lean/SingularValueBounds/Manuscript/Construction.lean#L62), [`construct_barriers`](lean/SingularValueBounds/Manuscript/Construction.lean#L126) and [`ShiftBound`](lean/SingularValueBounds/Manuscript/Process.lean#L18) |
| Combine the terminal bound and Markov estimate separately for each $p>0$ | [`process_bound`](lean/SingularValueBounds/Manuscript/Process.lean#L88) | [`terminal_separation`](lean/SingularValueBounds/Manuscript/Spectrum.lean#L49), [`sum_corrections`](lean/SingularValueBounds/Manuscript/Construction.lean#L140), [`total_distance`](lean/SingularValueBounds/Manuscript/Process.lean#L77), [`sum_shifts`](lean/SingularValueBounds/Manuscript/Process.lean#L44) and [`exponential_markov`](lean/SingularValueBounds/Manuscript/Iteration.lean#L132) |
| Lower tail. Choose $p=d/(\sqrt m-d)$ when the threshold is nonnegative, including zero | [`lower_shift_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L35), [`lower_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L63) | [`ProcessBound`](lean/SingularValueBounds/Manuscript/Tails.lean#L28), $\lambda=r/(D\sqrt m)$ up to $r=\sqrt m/2$, nonnegative shift sum above it |
| Upper tail. Choose $s=\sqrt m+r$, $p=d/(s+d)$ | [`upper_shift_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L91), [`upper_tail`](lean/SingularValueBounds/Manuscript/Tails.lean#L119) | [`ProcessBound`](lean/SingularValueBounds/Manuscript/Tails.lean#L28), $x=s^2-m$ and $\lambda=r/(Ds)$ for every $r>0$ |
| Conclusion. $d\le K\sqrt n+C_0KL$, $r^2/D=t^2/2$ and the two inclusive event inclusions | [`edge_le`](lean/SingularValueBounds/Manuscript/Results.lean#L16), [`slopes`](lean/SingularValueBounds/Manuscript/Results.lean#L26), [`of_shift_bound`](lean/SingularValueBounds/Manuscript/Results.lean#L44) | Both tails for $t>0$ and the probability bound one for $t=0$ |


## What the estimates require

For a deterministic positive definite $R$ and a single row $a$, the two shifts
solve a trace equation on the positive definite domain. In order from lower
to upper, the inner matrices are $R^{-1}+aa^\top-\Delta_- I$ and
$R^{-1}-aa^\top+\Delta_+ I$. **The trace is taken after inversion.**
If $\Phi(R)\le\varepsilon$ and $0\le\lambda\le 1/D$, the two exponential
moments of $\lambda(1-(1+p)\Delta_-)$ and
$\lambda((1-p)\Delta_+-1)$ are finite and at most $\exp(D\lambda^2)$.
The same $C_0$ appears in $\Phi$ and $D$.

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
The [numerical table](README.md#admissible-constants) is unchanged.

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
  $\lambda K^2\operatorname{tr}B+\lambda^2K^4\lVert B\rVert_F^2/(1-2\lambda K^2\lVert B\rVert_2)$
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
  $1/(\varepsilon-\operatorname{tr}R)$, giving $C_0L\sqrt n/\varepsilon$.

### Reading the verification report

`MANUSCRIPT_IMPORTS_COMPLETE` records the source and isolated compiled closure.
`MANUSCRIPT_PATH` lines give paths from individual proof bodies through
the project declarations they use. The [obligations](lean/Verification/ManuscriptPaths.lean)
start at the existential theorem and check the defining module of every named
destination. Corollaries such as uniqueness of each root and the zero-correction
criterion are linked in the tables for reference. The argument uses the underlying
strict monotonicity and least-correction characterisation directly. The traversal
checks syntactic occurrences in values and skips declaration types. Reviewing
the mathematical role of each step still requires reading the proofs.
