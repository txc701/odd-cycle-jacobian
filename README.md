# Odd-cycle Jacobians and bases for pairs of graphs

## Prior work (added 28 November 2026)

The two theorems below are **not new**, and this repository makes no claim of
priority.

* D. D. Poindexter, Jr., "Analytic Spread for a Pair of Cycles", Zenodo
  preprint v0.1, 4 August 2026,
  [doi:10.5281/zenodo.21799006](https://doi.org/10.5281/zenodo.21799006).
  Its Theorem 2.2 gives the rank and kernel of the cycle-pair Jacobian in
  characteristic zero and its Corollary 2.3 gives all three lines of
  Landsittel-Nevo Conjecture 6.8. The odd-odd case is Theorem 3.3 here, and
  it is earlier than this work.
* A. C. Li, "Analytic Spread of Graph Pairs Containing Cycles", preprint,
  November 2026,
  [release v1.0.0](https://github.com/crabsatellite/analytic-spread-cyclic-graph-pairs/releases/tag/v1.0.0).
  Its Corollaries 6.4 and 6.5 prove Landsittel-Nevo Conjecture 1.10 in every
  characteristic other than two, which contains Theorem 4.2 here
  (characteristic zero only).

The proofs here were found in September 2026 without knowledge of either
preprint; the literature searches of 7 September and 21 November 2026 did
not find the first one. Both were found on 28 November 2026. What this
repository offers beyond them is the Lean 4 formalization in `lean/`
(complete proofs, no `sorry`, of Theorem 3.3 and of the Jacobian form of
Theorem 4.2) and a second proof of the determinant theorem by weighted
initial forms. The two proofs have not been compared line by line.

## The result

For every pair of odd integers n, m >= 3, index variables x_{ij} by
(i, j) in Z/nZ x Z/mZ and let

    p_{ij} = x_{ij} x_{i+1,j+1} - x_{i,j+1} x_{i+1,j}

be the nm cyclically arranged 2-minors. **Theorem 3.3** of the manuscript
states that the nm-by-nm Jacobian

    A_{n,m}(X) = ( d p_{ij} / d x_{ab} )

has nonzero determinant as a polynomial in Q[x_{ij}]. The proof exhibits
explicit integer weights w_{ij} under which the lowest-weight part of
det A_{n,m}(X) is a single monomial with coefficient +-2: the initial matrix
is, up to row signs, the unsigned incidence matrix of a connected unicyclic
graph whose unique cycle has odd length m, and that incidence matrix has
determinant +-2 (Lemmas 2.1, 2.2, 3.1, 3.2).

Consequences for the ideals J_{G,H} of Landsittel and Nevo
([arXiv:2607.07458](https://arxiv.org/abs/2607.07458), "Analytic Spread via
Linear Matroids"), all in characteristic zero:

* **Theorem 4.2.** For graphs G, H on n, m >= 3 vertices, the rows of the
  Jacobian H(G,H) form a basis of the row space of H(K_n,K_m), equivalently
  l(J_{G,H}) = |E(G)||E(H)| = nm, if and only if both G and H are disjoint
  unions of odd cycles. This is the characteristic-zero case of their
  Conjecture 1.10.
* **Corollary 4.3.** l(J_{C_n,C_m}) = nm for odd n, m >= 3. This is the
  odd-odd line of their Conjecture 6.8. The two even lines (nm-1 and nm-2)
  are not addressed.

The translation from Jacobian rank to analytic spread is *not* proved here. It
is quoted from Landsittel-Nevo, Proposition 1.4 (rank of H(G,H) equals
l(J_{G,H}) over fields of characteristic zero or characteristic larger than
2^{nm}), and the value l(J_{K_n,K_m}) = nm is quoted from their Lemma 5.1
(stated as Theorem 1.6(1) in their introduction). Everything else in the
manuscript is proved directly.

## Where to find the proof

| What | File |
|---|---|
| The paper (LaTeX source and compiled PDF, 11 pages) | `manuscript/ODD_CYCLE_JACOBIAN_MANUSCRIPT.tex`, `manuscript/ODD_CYCLE_JACOBIAN_MANUSCRIPT.pdf` |
| Verified natural-language blueprint the paper was written from (Lemmas 1-3 and the Theorem) | `docs/blueprint_verified.md` |
| Statement-by-statement map from the paper to the blueprint and audit | `docs/MANUSCRIPT_CORRESPONDENCE.md` |
| Lean 4 proofs of Theorem 3.3 and Theorem 4.2 in Jacobian form (statements and file-by-file map) | `lean/README.md`, `lean/OddCycleJacobian/` |
| Reduction from the odd-cycle determinant to the basis-pair classification | `docs/BASIS_REDUCTION.md` |
| Cold-start adversarial audit of the blueprint and of the reduction | `docs/INDEPENDENT_AUDIT.md` |
| Original problem statement given to the reasoning system | `docs/PROBLEM_STATEMENT.md` |

Reading order for a mathematician: the manuscript first (Section 2 for the
initial-form lemma, Section 3 for the construction, Section 4 for the
graph-pair consequences), then `docs/MANUSCRIPT_CORRESPONDENCE.md` to see
which lines of the blueprint and audit support each statement.

## How to run the checker

Requires Python 3 only (standard library). From the repository root:

    python3 checker/check_tropical_construction.py

Expected output: `checked 28 odd pairs through 15`. For each odd pair
3 <= n <= m <= 15 the script builds the array D of Section 3, checks that
its row and column sums are zero and that all entries are nonzero, integrates
it to weights w, checks that the cyclic mixed differences of w equal D,
builds the selected graph, checks that it is connected, non-bipartite, and
has a 2-core of size exactly m, and computes the determinant of its unsigned
incidence matrix modulo the prime 1,000,003, asserting that it is +-2. Use
`--max-odd N` to extend the range and `--prime P` to change the modulus
(P must be prime; the script does not check this).

A second script with an independent implementation of the small cases is

    cd checker && python3 check_independent_audit.py

It computes exact integer determinants of A_{n,m} at the point x = 2^w for
odd n, m in {3, 5, 7}, expands all 448 nonzero Leibniz terms of the 9-by-9
case (3,3) to confirm that exactly two lowest-weight permutations survive
with total coefficient 2, and repeats the structural sweep for all 325 odd
pairs through 51. See `REPRODUCTION.md` for the exact commands run when this
repository was assembled and the output observed.

## What has and has not been verified

Four different things are in this repository, and they should not be
confused.

1. **The mathematical proof.** The manuscript gives a uniform argument for all
   odd n, m. Its logic depends on no computation. It has **not** been
   refereed by a journal or checked by a mathematician outside this project.
2. **A Lean 4 formalization of Theorem 3.3 and of Theorem 4.2 in Jacobian
   form.** `lean/` contains machine-checked proofs (standard axioms only, no
   `sorry`) of two statements. First, det A_{n,m}(X) is a nonzero polynomial
   over Q for all odd n, m >= 3 (`jacobian_det_ne_zero`). Second, for graphs
   G, H on n, m >= 3 vertices, the Jacobian H(G,H) has nm linearly
   independent rows if and only if both graphs are disjoint unions of odd
   cycles (`isBasisPair_iff`). The Lean proof of the first statement follows
   the manuscript's construction but proves Lemma 3.2 in kernel form: the
   selected incidence matrix is nonsingular. It does not certify the value
   +-2 or the unicyclic structure. **Nothing about analytic spread is
   formalized**: the step from Jacobian rank to l(J_{G,H}) is
   Landsittel-Nevo Proposition 1.4 and remains a citation. See
   `lean/README.md` for the exact statements and the list of differences.
3. **Finite computer checks.** `check_tropical_construction.py` verifies the
   construction for finitely many pairs (28 by default, 325 structurally in
   the audit script). These checks catch errors in the formulas for D, w and
   the graph; they prove nothing about the general case.
4. **Informal AI review.** The proof was found in September 2026 by the
   Rethlas generation agent (an informal reasoning agent; see Ju et al.,
   "Automated Conjecture Resolution with Formal Verification",
   [arXiv:2604.03789](https://arxiv.org/abs/2604.03789), and the
   [Rethlas repository](https://github.com/frenzymath/Rethlas)). The Rethlas
   verification agent returned the verdict `correct` with no critical errors
   and no gaps (`docs/rethlas_verification_verdict.json`,
   `docs/pilot_report.md`). A separate cold-start adversarial audit was then
   carried out without reading that verdict first; its report is
   `docs/INDEPENDENT_AUDIT.md`, with its executed commands in
   `docs/independent_audit_checks.txt`. These are natural-language reviews by
   language-model agents and were written before the Lean formalization
   existed; where they say that no Lean certification exists, they describe
   the state in September 2026.

## Status of the source paper

The manuscript cites Landsittel-Nevo arXiv:2607.07458 **v1** (submitted
8 July 2026). On 21 November 2026 the arXiv abstract page still listed only
v1, and the numbering Proposition 1.4, Theorem 1.6, Conjecture 1.10,
Conjecture 6.8 was confirmed against the v1 PDF. The paper's TeX source and
PDF are not bundled here; see `docs/SOURCE_STATUS.md` for the September 2026
check. The arXiv full-text searches of 21 November 2026 (queries recorded in
`PROVENANCE.md`) found no resolution of Conjecture 1.10 or Conjecture 6.8.
That result was incomplete: two preprints that resolve them, neither on
arXiv, are listed under "Prior work" at the top of this file.

## Repository layout

    README.md                 this file
    REPRODUCTION.md           exact commands and observed output
    PROVENANCE.md             how the files were produced and frozen
    LICENSE                   Apache License 2.0 (applies to the code)
    manuscript/               LaTeX source and compiled PDF
    checker/                  the two Python checkers
    lean/                     Lean 4 formalization (Theorems 3.3 and 4.2, Jacobian form)
    docs/                     blueprint, audit, correspondence notes, records

## License

The checker scripts are released under the Apache License 2.0 (`LICENSE`).
The license of the manuscript text is to be decided by the author before
public release.
