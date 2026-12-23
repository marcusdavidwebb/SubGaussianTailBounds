# Contributions

## Initial contribution — 3 November 2026

Marcus Webb contributed the initial results for the general and unit regimes,
including the general quartet `(96/25, 79/50, 47/20, 3/2)`. He is the sole
author of the historical supplement and takes full responsibility for it; its
proof and exposition were AI-generated without his direct input. The accompanying
paper is by Marcus Webb and Morgan Lynch-Davies, whose preceding mathematical
work yielded weaker bounds.

Codex (GPT-6), parallel GPT-6.1 Sol Ultra workers and a coordinator generated
candidate mathematics, code and exposition. Lean checked proof terms, Python
performed external exact arithmetic, and Wolfram supported scalar exploration
without supplying accepted mathematical facts. Model review is not independent
human review, and paper authorship is a separate decision.

The original hybrid verification checked the analytic implication in Lean and
finite conditions in Python; it did not supply complete canonical Lean proofs.
Complete Lean proofs of the general and unit results followed. Attribution and
novelty assessments remain unresolved, including the selector/Gaussian
spectral-limit discussion and the sparse example recorded as inherited from
Jeong–Li–Plan–Yılmaz. See the [archived provenance](https://github.com/marcusdavidwebb/SubGaussianTailBounds/blob/480fa4b70f12c1362c88c7e05abce1a853f91bb9/docs/PROVENANCE.md)
for details.

## Improved singular-value bounds — 22 December 2026

Marcus Webb supplied this historical account.

> Marcus Webb directed Codex GPT-6.3 Astra throughout the development of the improved bounds and their Lean formalisation.

In this run Codex adapted supplied arguments and Lean sources. A GPT-6.2 Sol
worker separated the unit upper proof, developed the general upper barrier
and moment estimates, and proved lower spectral and moment bounds.
GPT-6.3 Astra workers developed the unit lower proof, general upper mean
bounds, lower entropy and support estimates, and reviewed the integration.
The lead developed the compressed shift identity, integrated trace budget,
Gaussian recurrence, affine coverage and verifier changes, and coordinated
the builds and replay. Lean checked proof terms. C++ and Python supported
witness search, and Python regenerates the tables. Wolfram assisted with
algebra and Lean search tools located declarations. No numerical oracle is
trusted. These model reviews do not imply human review, authorship or priority.

## Optimality of the slopes — 23 December 2026

Codex implemented the supplied one-column counterexamples. GPT-6.3 Astra
workers proved the scalar MGF inequalities, finite product construction,
zero-column obstructions and Gaussian upper obstruction, and reviewed the
proofs and verification changes. The coordinator proved the finite exponential
moment comparison for the general upper tail, combined the obstructions
with admissibility and extended the auditor, tests and documentation.

Lean checks the numerical inequalities. Python and Wolfram supported
arithmetic checks and Lean search helped locate declarations. The sparse
example has precedent in Jeong–Li–Plan–Yılmaz, as discussed above.
The exact real-slope arguments are distinguished from the formal results
in [OPTIMALITY.md](OPTIMALITY.md). Human review, authorship and priority
remain separate questions.

## The proof of Theorem 1.1 in Webb--Lynch-Davies' Sharp tail bounds paper — 23 December 2026

Marcus Webb supplied the mathematical argument from the joint manuscript
with Morgan Lynch-Davies and the specification for its independent Lean
formalisation. The [proof guide](MANUSCRIPT.md) records the source comparisons
and local proof choices. The numerical results and their constants are unchanged.

Codex coordinated the work. GPT-6.3 Astra workers developed the deterministic
resolvent and correction lemmas, the centred and weighted exponential
estimates, the Gaussian comparison and the quadratic-form bounds. They also
reviewed the proof map, implemented the import and exact-target checks, and
tested failure cases. The lead developed the adapted iteration, barrier
invariants, correction budget, spectral and tail arguments, assembled the
proof and added proof-body dependency checks. Lean checked the proof terms.
Python coordinated builds and tests. The Lean language server checked the
pinned environment and Wolfram supported scalar calculations.

The two manuscript targets compiled against the root in isolation. The
development audit traced 78 proof dependencies. Tests rejected changed
symbolic constants, altered statements, forbidden imports and an unused
lemma. The pull request records the final revision and verification results.

The model reviews do not decide human approval, authorship or priority.
The earlier attribution questions and the authors' responsibilities stand.
