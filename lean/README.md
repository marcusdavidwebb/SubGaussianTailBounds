# Checking the Lean proofs

**[Read the proof alongside the paper](../MANUSCRIPT.md)** on GitHub, or use
the commands below to have Lean check it. The [Manuscript directory](SingularValueBounds/Manuscript/) contains the proof
of Theorem 1.1. The [numerical proofs](../README.md#numerical-proofs-of-13-and-14)
establish the explicit constants separately.

## First-time setup and Lake build

Install [Elan](https://github.com/leanprover/elan) and Git. Use the same
branch or commit as the guide you are reading. On GitHub you can select the
branch, choose **Code → Download ZIP** and unpack it, or use a Git checkout.
In the directory containing `lean-toolchain` and `lakefile.toml`, run

```sh
lake exe cache get
lake build SingularValueBounds.Manuscript.Results
```

This checks the [argument in Sections 2 and 3](../MANUSCRIPT.md#section-2).
If you see `Build completed successfully`, Lake has checked the target,
possibly reusing compiled imports. To include the proofs of the numerical
constants and the slope obstructions, run `lake build` as well.

Elan selects Lean **4.33.1** from [lean-toolchain](../lean-toolchain), installing
it if necessary. Lake obtains the revisions in [lake-manifest.json](../lake-manifest.json)
and matching Mathlib build artifacts. Network access is required for this first
setup. The conventional root project stores dependencies and compiled project
outputs in `.lake` inside the checkout; other dependencies and project modules
may still need compilation. Mathlib normally stores its download cache in
`$XDG_CACHE_HOME/mathlib` or `~/.cache/mathlib`; set `MATHLIB_CACHE_DIR` to use
another external directory.

[CheckStatements.lean](SingularValueBounds/CheckStatements.lean) checks the
two numerical claims at their exact coefficients and both formulations of
[the manuscript theorem](../MANUSCRIPT.md). It applies
`SubGaussian.Current.general.{u}`, `SubGaussian.Current.unit.{u}`,
`SubGaussian.Manuscript.symbolic.{u}` and `SubGaussian.Manuscript.main.{u}`.
It also checks the four obstructions `unitLower`, `unitUpper`, `generalLower`
and `generalUpper` in `SubGaussian.Optimality`. All eight types use the
[root statement](../MainTheoremStatement.lean). This module is the default Lake
target; `lake build SingularValueBounds.CheckStatements` selects it explicitly.
A Lake build can reuse existing
compiled artifacts and does not perform the independent audits below.

## Additional verification

After configuring the [external workspace](#environment-and-storage), run these
commands from the repository root. The [report guide](../MANUSCRIPT.md#reading-the-verification-report)
explains how to recognise the manuscript checks.

```sh
./lean/check-statements.sh
./lean/verify.sh
```

These scripts require Bash, Git, Python 3.11 or newer and `shasum`, plus the
existing external setup described below. Both build the needed modules and check the
same eight exact propositions for arbitrary sample-space universes. The focused
command audits the eight results and their transitive axioms, trusting compiled
imports. The full command also builds and independently replays every maintained
proof module through Lean's kernel, checks source coverage and binds the report
to unchanged source/artifact inputs. There is no separate accepted checkout or
constants-comparison interface. Marcus reviews coefficient and policy changes.

## Environment and storage

The pinned environment is Lean **4.33.1**, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, NLA-lib
`6491e7528c1b1e68e46301cde6a76ae153e8e834`, and the exact transitive revisions in
the [root manifest](../lake-manifest.json). For an external workspace, `setup.sh`
and the verification scripts reuse existing installations and report missing or
incompatible dependencies without downloading or replacing them. An explicitly
supplied `SVB_PACKAGES_DIR` must already contain the pinned packages. Lake's cache
retrieval and builds may write compiled artifacts into that directory, so use a
project-owned package directory rather than a dependency tree shared with another
project.

A standard checkout's `.lake/packages` is inside the source tree. The audit
scripts require a separate package directory outside it. If you already have
a second checkout of this project with the pinned dependencies built, you
can set `SVB_PACKAGES_DIR` to the absolute path of that checkout's
`.lake/packages`. The project build directories stay separate.

The default external workspace is
`~/Lean/SubGaussianTailBounds/<checkout-id>/nla-4.33.1/`, where the ID depends on
the checkout path. It holds resolved Lake
configuration/manifest, `.lake/packages/`, `.lake/build/` and generated auditors.
The verification setup defaults `MATHLIB_CACHE_DIR` to `~/Library/Caches/mathlib`
on macOS. The older `~/Lean/SingularValueBounds/` Lean 4.19.0 project is separate.
Use this external workspace if the checkout is on OneDrive or should contain no
dependencies or compiled artifacts. With existing compatible dependencies, Lake
can also be invoked there explicitly:

```sh
(
  cd "$(./lean/setup.sh)"
  lake build SingularValueBounds.CheckStatements
)
```

| Variable | Purpose |
|---|---|
| `SVB_WORK_DIR` | Absolute external workspace owned by this checkout |
| `SVB_PACKAGES_DIR` | Existing packages at the exact pinned revisions |
| `SVB_ELAN_BIN` | Existing Elan executable; defaults to `~/.elan/bin/elan` |
| `SVB_BUILD_JOBS` | Concurrent module builds; default 1 |
| `SVB_REPLAY_JOBS` | Concurrent independent kernel workers; default 1 |
| `MATHLIB_CACHE_DIR` | External Mathlib download cache |

Choose concurrency to fit available memory. Both verification scripts use the
same bounded build scheduler because this pinned Lake version provides no
compiler-process concurrency limit; a direct Lake build uses Lake's own scheduler.
That direct build can use substantial memory. From the repository root,
`SVB_BUILD_JOBS=1 ./lean/check-statements.sh` offers a bounded build and the
focused audit for limited-memory machines.
Current project artifacts can be reused after Lake checks source traces; full
kernel replay always runs afresh. Measurements distinguish
project-clean builds with existing dependency artifacts from incremental checks.

## Source layout

The [manuscript entry point](SingularValueBounds/Manuscript/Results.lean) imports
the independent proof family in `Manuscript/`. It can be built alone with
`lake build SingularValueBounds.Manuscript.Results`. The
[guide](../MANUSCRIPT.md) maps the proof steps and gives a bounded build command.

For the numerical results start at [Canonical/Results.lean](SingularValueBounds/Canonical/Results.lean).
The root statement defines the propositions and
[Constants.lean](SingularValueBounds/Canonical/Constants.lean) supplies their exact
rational coefficients. `Canonical/` transfers the row and spectral statements
to the root predicates. `UnitUpper/`, `UnitLower/` and `GeneralUpper/` contain
the corresponding one-sided proofs. `Lower/` contains the common compression
and lower trace arguments and the general lower result. `TraceBarrier/`
provides the correction rule. `LowerGeometry/`, `LowerEntropy/`,
`LowerSupport/` and `LowerTable/` supply the moment, determinant and integration
estimates. `KL/` retains shared scalar and matrix lemmas.

[Optimality/Statement.lean](SingularValueBounds/Optimality/Statement.lean)
imports only the root statement. The one-column counterexamples are
independent of the admissibility proofs. [Optimality/Results.lean](SingularValueBounds/Optimality/Results.lean)
imports the admissibility proofs to show attainment of the four grid minima.
See [Optimality of the slopes](../OPTIMALITY.md) for the examples and the
scope of the formal results.

[SingularValueBounds.lean](SingularValueBounds.lean) imports all maintained
mathematical modules. `Verification/` and `scripts/` implement source enumeration,
bounded build scheduling and the independent kernel/type/axiom audits. Python
provides no mathematical oracle. Numerical generators propose exact witnesses;
the corresponding Lean modules establish the required bounds.

For documentation, `python3 scripts/generate_theorem_tex.py` combines the README
theorem with the actual root Lean source to generate TeX and PDF. It also refreshes
the README's Lean block and constants table. The root source is not hash-pinned;
`--check` detects drift without writing or compiling. See
[CONTRIBUTING.md](../CONTRIBUTING.md) for proof and review requirements.

## Numerical proof sources

From the repository root run the five read-only generator checks with
Python 3.11 or later. Omitting `--check` regenerates the corresponding
Lean files. The generators use the standard library.

```sh
python3 -B scripts/generate_unit_lower.py --check
python3 -B scripts/generate_general_upper.py --check
python3 -B scripts/generate_general_upper_moments.py --check
python3 -B scripts/generate_lower_support.py --check
python3 -B scripts/generate_general_lower.py --check
```

The unit lower generator subdivides the intermediate parameter region.
The general upper generators read `general_upper.json` and
`general_upper_moments.json` in `scripts/`. The lower support generator
reads `lower_support.txt` and constructs 708 supporting inequalities.
The last generator uses the same support indices together with
`general_lower.txt`, which stores the chosen affine levels, spectral
partitions and moment proposals. This makes regeneration independent of
the search for those proposals.

For the general lower proof, 40 closed intervals cover the reciprocal
logarithm $1/L$. Within each interval the kernel checks all 200 ranges
of the third power sum and an adaptive partition of the variance.
An omitted cell must contradict a proved spectral inequality. For each
active cell Lean checks the moment bounds, the applicability of the
selected supports and the resulting level bounds. An affine bound for
each superlevel length works for every $(\sqrt n-1)/L$ at once.
The continuous ramps and their integrated cost are proved in
[Ramps.lean](SingularValueBounds/Lower/Ramps.lean) and
[Mass.lean](SingularValueBounds/Lower/Mass.lean).

The source snapshot covers the Lean and Python implementations. It does
not include the witness text and JSON inputs, workflow, tests or rendered
documents. Check generator reproducibility and the Git revision separately.

## Verification policy

Both checks elaborate the expected propositions against the root and the
numerical constants before loading any implementation. The four negative types
expand the root predicates directly, independently of the companion aliases.
The auditor imports
with extensions disabled and private declarations available. It checks that
each target is a theorem with one universe parameter and the required kernel
type. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

Two additional checks inspect the manuscript entry point in isolation before
the combined audit. Each uses a separate process with extensions disabled.

* [Import check](../scripts/check_manuscript_imports.py). Lean parses the
  source headers and reports the actual compiled closure. Both graphs must
  include every manuscript module and the real statement. All other imports
  must belong to the existing trusted library inventory. This rejects paths
  through old project helpers, even indirectly.
* [Proof paths](Verification/ManuscriptPaths.lean). Starting at the existential
  theorem, the checker follows constants in declaration values, including
  opaque theorem bodies. It records paths to named steps and checks which
  module owns each one. This is a syntactic dependency check. The mathematical
  use of those steps also needs source review.

The verifier compares hashes of the manuscript artifacts before and after
the isolated checks and again after the combined audit. The full check retains independent replay of all project
modules, including the real statement, all three proof families, the umbrella,
the statement checks and the generated expected propositions.

The replay worker loads Mathlib and pinned NLA-lib
`6491e7528c1b1e68e46301cde6a76ae153e8e834` from compiled dependencies.
It loads the private declarations of the actual transitive imports. These
dependency artifacts are trusted. The worker continues to check the axioms
used through them. The two NLA-lib roots of the statement are
`Probability.SubGaussianVector.Basic` and `Matrix.Spectral.SingularValues`.
The unit upper proof uses six more roots. The last column counts modules
newly reached by each root in order, counting shared prerequisites once.

| Additional root under `NLAlib` | Use | Added |
|---|---|---:|
| `ForMathlib.Analysis.Calculus.Deriv.Matrix` | Differentiate the determinant in the stopping argument | 1 |
| `ForMathlib.LinearAlgebra.Matrix.CauchyBinet` | Expand minors of products | 1 |
| `ForMathlib.Topology.MetricSpace.CoveringNumbers` | Cover the unit sphere | 1 |
| `Matrix.Factorizations.ColumnVolume` | Gram determinants of column selections | 53 |
| `Matrix.Functions.LogDet` | Concavity of the log determinant | 5 |
| `Probability.SubGaussianVector.Norm` | Quadratic norm tail in a fixed direction | 8 |

The closure grows from 10,527 to 10,596 modules. All 69 additions belong
to NLA-lib. To reproduce the set comparison from the checkout, use a
configured external workspace with those dependencies built. The inventory
uses length-prefixed Lean name components, so the comparison is structural.

```sh
work="$(./lean/setup.sh)"
git show 4307ccf707865a9073d9c0de0f076394c052828d:lean/Verification/ModuleReplay.lean > "$work/Before.lean"
cp lean/Verification/ModuleReplay.lean "$work/After.lean"
(
  cd "$work"
  for version in Before After; do
    lake env lean --run "$version.lean" -- inventory > "$version.json" || exit 1
  done
  python3 - <<'PY'
import json
from pathlib import Path
def modules(version):
    return set(json.loads(Path(version + ".json").read_text())["modules"])
old, new = modules("Before"), modules("After")
added = new - old
assert old <= new and all(name.startswith("s6:NLAlib") for name in added)
print(len(old), len(new), len(added))
print(*sorted(added), sep="\n")
PY
)
```

Before any full replay the worker rejects project modules in the trusted
closure, including indirect imports. The scheduler checks that the real root
statement, the umbrella, every maintained proof and certificate, and the
generated expected specification all occur in the replay plan. It checks
artifact identity and independently replays project dependencies before
using them as seeds for another module. Split project artifacts are rejected.
