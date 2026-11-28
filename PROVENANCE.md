# Provenance

This repository was assembled on 2026-11-22 from a private working repository
built on the Rethlas framework. Nothing mathematical was changed in the
process. This note records where each file came from and what was altered.

## Frozen files (byte-identical to the September 2026 originals)

| File here | SHA-256 | Origin |
|---|---|---|
| `checker/check_tropical_construction.py` | `ab19a6d8cff9744beee7a7c6ca8e2f9f2271182a50df492a0c43a9230c28a4b3` | written during the Rethlas generation run, 2026-09-07 |
| `docs/blueprint_verified.md` | `f3eecbe2a7507b5edd7df41060b90141841403e34b44538b735f1c1a7dde0c2d` | Rethlas generation agent output, verified 2026-09-07 |
| `docs/INDEPENDENT_AUDIT.md` | `45eab68c28eacdfde0f3f7f5fa37aa1a2d5ea556c55654d68d7234a4691d384a` | cold-start audit, 2026-09-08 |

The manuscript's Section 5 and `docs/MANUSCRIPT_CORRESPONDENCE.md` cite these
digests. The other files in `docs/` and `checker/check_independent_audit.py`
are also unmodified copies; they were simply moved.

## Path mapping

`docs/MANUSCRIPT_CORRESPONDENCE.md` and `docs/INDEPENDENT_AUDIT.md` refer to
files by their paths in the original working repository. The mapping is:

| Original path | Here |
|---|---|
| `agents/generation/data/analytic_spread_odd_cycles.md` | `docs/PROBLEM_STATEMENT.md` |
| `agents/generation/data/analytic_spread_odd_cycles.refs/BASIS_REDUCTION.md` | `docs/BASIS_REDUCTION.md` |
| `agents/generation/data/analytic_spread_odd_cycles.refs/SOURCE_STATUS.md` | `docs/SOURCE_STATUS.md` |
| `agents/generation/results/analytic_spread_odd_cycles/blueprint_verified.md` | `docs/blueprint_verified.md` |
| `agents/generation/results/analytic_spread_odd_cycles/INDEPENDENT_AUDIT.md` | `docs/INDEPENDENT_AUDIT.md` |
| `agents/generation/results/analytic_spread_odd_cycles/pilot_report.md` | `docs/pilot_report.md` |
| `agents/generation/results/analytic_spread_odd_cycles/check_tropical_construction.py` | `checker/check_tropical_construction.py` |
| `agents/generation/results/analytic_spread_odd_cycles/check_independent_audit.py` | `checker/check_independent_audit.py` |
| `agents/generation/results/analytic_spread_odd_cycles/independent_audit_checks.txt` | `docs/independent_audit_checks.txt` |
| `agents/generation/results/analytic_spread_odd_cycles/verification.json` | `docs/rethlas_verification_verdict.json` |
| `MANUSCRIPT_CORRESPONDENCE.md` (manuscript branch) | `docs/MANUSCRIPT_CORRESPONDENCE.md` |

The correspondence note names a baseline commit
`5fa5b201134e5b225f8e87acc77df57d200ddf4b`. That commit exists only in the
private working repository; it was never pushed to the public Rethlas
repository, and the files above are its mathematically relevant content.

## Deliberately excluded

* The Rethlas framework code, launcher scripts and agent prompts (available
  upstream at https://github.com/frenzymath/Rethlas under Apache 2.0).
* Structured memory and event logs of the generation and verification agents,
  and runtime metadata containing machine-specific paths.
* The pinned copy of Landsittel-Nevo arXiv:2607.07458v1 (PDF and TeX
  source). Readers should use https://arxiv.org/abs/2607.07458v1 directly.
* LaTeX build products.

## Changes made to the manuscript during assembly

The LaTeX source was taken from the author's working copy, including its
blank `pdfauthor` field. Three further edits were made, all outside the
mathematical content:

1. Section 5 (Reproducibility) previously pointed to the checker at a commit
   URL under `github.com/frenzymath/Rethlas`. That URL returned 404 because
   the commit was never pushed. It now points to `checker/` in this
   repository; the SHA-256 digest and the described check range are
   unchanged.
2. The bibliography entry for Rethlas was split into the public repository
   and the paper Ju et al., arXiv:2604.03789v2, and an entry for this
   repository was added. The acknowledgment now says "Rethlas reasoning
   agent" and "verification agent", following the terminology of that paper.

3. After the Lean formalization was added, Section 5 was retitled
   "Reproducibility and formal verification" and gained one paragraph stating
   what the Lean development proves and what it does not. The sentence in the
   acknowledgment that said no Lean certification existed was replaced by a
   pointer to that paragraph. `docs/MANUSCRIPT_CORRESPONDENCE.md` predates
   this edit and still describes the earlier acknowledgment.

No theorem, lemma, proof, or definition was edited.

## Role of Rethlas, as the records show it

* `docs/pilot_report.md`: the generation agent (model gpt-5.6-sol, effort
  xhigh) found the construction in a bounded run on 2026-09-07; two
  substantive generation turns, one full-proof verifier call.
* `docs/rethlas_verification_verdict.json`: the verification agent's verdict
  `correct`, no critical errors, no gaps, 2026-09-07.
* `docs/INDEPENDENT_AUDIT.md`: a later cold-start audit (2026-09-08) that
  reached `VALID` for the determinant theorem and for the classification
  reduction before consulting the earlier verdict.

All three are informal natural-language checks by language-model agents.
None of them involved Lean.

## Lean formalization

The files under `lean/` were written on 2026-11-22 by an AI coding assistant
(Claude) working from the manuscript and the blueprint, after the documents
above were frozen. They formalize Theorem 3.3 and the Jacobian form of
Theorem 4.2. The Lean kernel is the only check they have received; `lean/README.md` lists what is and is not
covered.

## Literature check on 2026-11-21

* arXiv abstract page of 2607.07458: only v1 listed (submitted 2026-07-08).
  Direct requests for v2 and v3 returned 404.
* arXiv API queries: author search for Landsittel (most recent:
  2607.28205, "Transcendental Hilbert-Kunz Multiplicities", 2026-07-30,
  unrelated title); full-text searches for "analytic spread" with graphs,
  "odd cycles" with "analytic spread", and "hyperconnectivity matroid",
  sorted by date. None returned a paper claiming Conjecture 1.10 or 6.8.
* OpenAlex listed zero works citing 2607.07458 (its coverage of recent arXiv
  preprints is incomplete). Semantic Scholar was rate-limited and not
  consulted.

These were keyword searches. They do not establish that the result is new.

## Prior work found on 2026-11-28

The searches above and the one of 2026-09-07 (`docs/SOURCE_STATUS.md`) missed
a preprint that already existed, and a second one appeared afterwards. Neither
is on arXiv.

* D. D. Poindexter, Jr., "Analytic Spread for a Pair of Cycles", Zenodo,
  version 0.1, doi:10.5281/zenodo.21799006, publication date 2026-08-04.
  Theorem 2.2 and Corollary 2.3 settle Conjecture 6.8 in characteristic zero,
  including the odd-odd case proved here as Theorem 3.3.
* A. C. Li, "Analytic Spread of Graph Pairs Containing Cycles", GitHub
  release v1.0.0 of crabsatellite/analytic-spread-cyclic-graph-pairs,
  published 2026-11-28. Corollaries 6.4 and 6.5 prove Conjecture 1.10 in
  every characteristic other than two.

The statements of both preprints were read on 2026-11-28; their proofs were
not checked. The manuscript and README were revised on that date to cite
them. The frozen documents in `docs/` were left as written and describe the
state of knowledge at their own dates.
