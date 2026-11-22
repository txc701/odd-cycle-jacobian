# Manuscript correspondence

## Frozen sources and scope

The mathematical baseline is commit `5fa5b201134e5b225f8e87acc77df57d200ddf4b`. The manuscript reconstructs the result from these frozen files:

- `agents/generation/data/analytic_spread_odd_cycles.md`
- `agents/generation/results/analytic_spread_odd_cycles/blueprint_verified.md`
- `agents/generation/results/analytic_spread_odd_cycles/INDEPENDENT_AUDIT.md`
- `agents/generation/results/analytic_spread_odd_cycles/pilot_report.md`
- `agents/generation/results/analytic_spread_odd_cycles/check_tropical_construction.py`
- `agents/generation/data/analytic_spread_odd_cycles.refs/BASIS_REDUCTION.md`
- the pinned Landsittel--Nevo source `agents/generation/data/analytic_spread_odd_cycles.refs/source/spread_arxiv_ver__1_.tex` and matching PDF.

The verified blueprint has SHA-256 digest `f3eecbe2a7507b5edd7df41060b90141841403e34b44538b735f1c1a7dde0c2d`. The independent audit has digest `45eab68c28eacdfde0f3f7f5fa37aa1a2d5ea556c55654d68d7234a4691d384a`. Neither file was changed.

## Statement-by-statement map

| Manuscript item | Frozen blueprint support | Independent audit support | Other frozen support and expository treatment |
|---|---|---|---|
| Lemma 2.1, unsigned incidence determinant | `blueprint_verified.md`, Lemma 3, lines 289--299: successive leaf expansion and the two alternating products on the residual cycle | `INDEPENDENT_AUDIT.md`, lines 231--239: leaf-column expansion, the matrix `I+P`, and determinant `1+(-1)^{m-1}` | Extracted as a separate preliminary lemma because it is used both for nonsingularity and for the cancellation coefficient. No mathematical claim was added. |
| Lemma 2.2, initial incidence matrix and noncancellation | `blueprint_verified.md`, Lemma 1, lines 1--69: logarithmic Jacobian, Laurent specialization, row normalization, and incidence initial matrix | `INDEPENDENT_AUDIT.md`, lines 93--135: derivative and normalization checks; lines 241--269: the three uniqueness questions, the two initial permutations, their common monomial, and coefficient `±2` | The blueprint's nonvanishing lemma and the audit's explicit cancellation analysis are combined. Formula (2.3) for the initial monomial is copied from audit lines 258--263. This is expository consolidation only. |
| Lemma 3.1, zero-margin array and cyclic integration | `blueprint_verified.md`, Lemma 2, lines 71--146: the complete definition of `D`, its signs and margins, and the double-prefix-sum weights | `INDEPENDENT_AUDIT.md`, lines 136--159: partition of columns, strict signs, row and column sums, and all wrap cases | The binary sign pattern `E` is introduced immediately after `D` rather than in a separate statement. The formulas and exceptional case `q=0` are unchanged. |
| Lemma 3.2, selected graph is connected odd-unicyclic | `blueprint_verified.md`, Lemma 3, lines 148--299: core-strip recurrence, extension pairs, closure, explicit cycle, and incidence consequence | `INDEPENDENT_AUDIT.md`, lines 160--191: recurrence and distinct merges; lines 192--209: arbitrary extension pairs; lines 210--239: closure, simplicity, and cycle parity | The incidence-determinant conclusion was moved to Lemma 2.1. The graph proof retains the boundary sets, label recurrence, `n=3` convention, empty ranges, `q=0` cycle, and `q>0` path. |
| Theorem 3.3, odd-cycle Jacobian determinant | `blueprint_verified.md`, Theorem, lines 301--355, especially proof lines 340--354 | `INDEPENDENT_AUDIT.md`, lines 36--56: exact theorem; lines 271--279: transpose and exceptional conditions | The theorem is stated first over `Q`, exactly as frozen, and then notes characteristic-zero scalar extension from the exhibited integer coefficient `±2`. It makes no positive-characteristic assertion. |
| Proposition 4.1, analytic spread equals Jacobian rank | Not a new blueprint result; the theorem proof does not depend on it | `INDEPENDENT_AUDIT.md`, lines 421--428: identification of the commutative-algebra dependency and its hypotheses | Quoted and explicitly attributed to Landsittel and Nevo, Proposition 1.4. The exact pinned source is `spread_arxiv_ver__1_.tex`, lines 258--260 and 823--835. Its proof is not reproduced. The accompanying complete-graph value is likewise attributed to their Theorem 1.6(1), source lines 270--287 and 995--1008. |
| Theorem 4.2, characteristic-zero graph-pair basis classification | The odd-cycle block input is `blueprint_verified.md`, Theorem, lines 301--355 | `INDEPENDENT_AUDIT.md`, lines 372--435: complete separate audit, including isolated vertices, ambient rank, leaves, degree count, even cycles, blocks, and characteristic-zero scalar extension | `BASIS_REDUCTION.md`, lines 14--35 (leaf kernel), 37--45 (degree count), 47--61 (even-cycle kernel), and 63--77 (block converse). Isolated vertices are included as in audit lines 375--377. The four audited steps are assembled into one theorem proof. |
| Corollary 4.3, Conjectures 1.10 and 6.8 | `analytic_spread_odd_cycles.md`, lines 16--51, identifies the exact determinant target and odd--odd consequence | `INDEPENDENT_AUDIT.md`, lines 23--34 and 372--435 | Landsittel--Nevo Conjecture 1.10 is in the pinned TeX at lines 309--318; Conjecture 6.8 is at lines 1243--1260. The corollary claims only characteristic-zero Conjecture 1.10 and the odd--odd line `ell(J_{C_n,C_m})=nm` of Conjecture 6.8. |

## Reproducibility and acknowledgment map

The manuscript's reproducibility section points to the exact frozen checker rather than restating or modifying it. The checker is all 200 lines of `check_tropical_construction.py`, SHA-256 `ab19a6d8cff9744beee7a7c6ca8e2f9f2271182a50df492a0c43a9230c28a4b3`. Its stated default output and limitations are supported by `pilot_report.md`, lines 79--87, and `INDEPENDENT_AUDIT.md`, lines 281--344. The manuscript describes it only as finite quality assurance and does not use its output in a proof.

The acknowledgment follows `pilot_report.md`, lines 3--8, and `INDEPENDENT_AUDIT.md`, lines 5--34 and 346--370. It records three distinct stages: discovery with Rethlas, checking by the Rethlas independent verifier, and a later cold-start adversarial audit. It explicitly says that these were informal AI-assisted checks rather than Lean or other proof-assistant certification.

## Purely expository reorganization

1. The unsigned-incidence determinant was separated from the selected-graph lemma and placed before the weight construction.
2. The independent audit's cancellation discussion was incorporated into the initial-form lemma so that the two lowest-weight permutations, their equal monomial, and their coefficient `±2` are visible at the point where they are used.
3. The explicit array `D`, its sign pattern `E`, and the integrated weights are presented in one sequence. No formula was changed.
4. The graph proof is divided into the core strip, the repeated two-interface extension, closure, and cycle length, following the blueprint's proof order but with paragraph breaks added.
5. The elementary classification reduction is presented after the determinant theorem. The Landsittel--Nevo rank/analytic-spread bridge is isolated as a quoted proposition to keep attribution explicit.
6. The two conjecture consequences are collected in a corollary, followed by an explicit scope sentence excluding even-cycle formulas and removal of characteristic hypotheses.

## Content-preservation check

- Odd integers satisfy `n,m >= 3`; after symmetry, `m=n+2q` with `q >= 0`.
- The cases `n=3`, `q=0`, and `n>m` are explicitly handled.
- The determinant claim is polynomial nonvanishing, not pointwise invertibility.
- The coefficient used to prevent cancellation is exactly `±2`.
- The classification is for basis pairs, not all independent pairs or all analytic-spread values.
- Isolated vertices, leaves, and even cycle components are excluded by the audited right-kernel arguments.
- Analytic-spread conclusions are made only in characteristic zero.
- No even--odd or even--even formula from Conjecture 6.8 is claimed.
- No claim is made that the characteristic assumptions in Landsittel--Nevo Proposition 1.4 can be removed.

The reconstruction revealed no contradiction and made no change to the frozen mathematical content.
