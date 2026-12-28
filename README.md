# Support-decreasing regularization and the Knudsen–Weinberger conjecture

**Tae Coshida** · [Hexagon 2612.09681v1](https://hexagonmath.org/2612.09681v1) · [Research index](https://github.com/taecoshida/mathematical-discoveries#hexagon)

How many paths must a continuous randomized planner be allowed to use? The two topologies considered here can disagree even on measures with two atoms. Theorem 1.1 compares the existence of planners at each support bound by regularizing their laws inside the original fibers. Theorem 1.2 identifies exactly which hereditary support families admit this procedure.

## Manuscript

The directory paper contains the manuscript and its self-contained LaTeX source. From paper, run the following command three times with a standard TeX Live installation.

    pdflatex -no-shell-escape -halt-on-error KW_Paper_I_Tae_Coshida.tex

## Formal results

In lean, CLAIMS.md gives the six statements and coverage.tsv lists the corresponding declarations. Start with KW.metrizable_version for the path-space equalities and KW.R.Hereditary.C05 for the characterization. The selection result compares infima. It does not assert existence of a minimizer.

The proofs use a concrete finite-law model. The correspondence with the cited literature, the discussion of compactly generated spaces, the neighborhood comparison in Section 2 and the examples are mathematical arguments in the text. For Lemma 4.1 the formal development uses a fixed positive time, sufficient for Theorem 1.2. See the scope statement in the paper.

## Reproduction

Use Linux, Bash, Python 3, Lean 4.37.1 with leanchecker, and an already built Mathlib v4.37.1 with its dependencies. Toolchains and compiled libraries are not bundled. Run the following from the root of the extracted archive. Replace the example directory with your local Mathlib root. Use a clean environment without other KW modules on the search path.

    sha256sum -c SHA256SUMS
    project="$PWD"
    cd /path/to/mathlib
    cmp lake-manifest.json "$project/lean/mathlib-manifest.json"
    lake env bash "$project/verify_release.sh"

The release wrapper verifies the manifest, including the TeX and PDF, before and after the checks. The verification script builds in a new lean/recheck/run.* directory, checks named declarations and their axiom dependencies, and invokes leanchecker on all ten proof modules. KWSemantic.lean checks an expanded statement of the hereditary theorem. KWPathsCheck.lean checks the path equalities and the stage and cost comparison for sections. The six modified C05 targets and four modified C03 targets must produce the expected type mismatches. Those mismatches test sensitivity to the target statement and do not prove that a modified mathematical proposition is false.

KWCover.lean contains shared definitions and lemmas used here. This distribution covers only the six statements listed in CLAIMS.md.

See lean/THIRD_PARTY.md and lean/COPYING-Math_XMUM.txt for the provenance of the adapted fixed point argument.
