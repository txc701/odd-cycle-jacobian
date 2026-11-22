# Odd-cycle Jacobian determinant over the rationals

## Authoritative source and status

Stephen Landsittel and Eran Nevo, *Analytic Spread via Linear Matroids*,
arXiv:2607.07458v1 (submitted 8 July 2026), especially Proposition 1.4,
Conjecture 1.10, and Conjecture 6.8:

<https://arxiv.org/html/2607.07458v1>

Read the pinned paper and source in `analytic_spread_odd_cycles.refs/` before
external retrieval. Also read `SOURCE_STATUS.md` and `BASIS_REDUCTION.md` there.
The targeted status check dated 7 September 2026 found only v1 and no claimed
resolution; this is a search result, not a mathematical assumption.

## Main theorem target (authoritative statement)

Work over \(\mathbb Q\). For odd integers \(n,m\ge 3\), let \(x_{ij}\) be
independent variables indexed by \(i\in\mathbb Z/n\mathbb Z\) and
\(j\in\mathbb Z/m\mathbb Z\). All indices below are cyclic. Define

\[
p_{ij}=x_{ij}x_{i+1,j+1}-x_{i,j+1}x_{i+1,j},
\]

and define the \(nm\)-by-\(nm\) Jacobian

\[
A_{n,m}(X)=
\left(\frac{\partial p_{ij}}{\partial x_{ab}}\right)_{(i,j),(a,b)}.
\]

Prove or disprove that

\[
\det A_{n,m}(X)\ne 0
\quad\text{in}\quad
\mathbb Q[x_{ij}:i\in\mathbb Z/n\mathbb Z,
j\in\mathbb Z/m\mathbb Z]
\]

for every pair of odd integers \(n,m\ge 3\).

An affirmative solution requires one uniform argument for all odd \(n,m\).
A refutation requires a specific odd pair together with an exact proof that
the determinant vanishes identically, for example a nonzero kernel vector over
\(\mathbb Q(x_{ij})\). A rank-deficient numerical specialization is not a
refutation.

This is exactly the odd--odd part of Conjecture 6.8. Proposition 1.4 identifies
the relevant generic Jacobian rank with analytic spread in characteristic zero.

## Strict scope

Keep this pilot confined to the displayed determinant statement. Do not add
even-cycle rank formulae, arbitrary graph-pair rank classification, positive
characteristic, or full-paper formalization. Do not start Lean work.

Check the supplied elementary basis-pair reduction only once. A checked proof
and terminology clarification are already preserved in
`analytic_spread_odd_cycles.refs/BASIS_REDUCTION.md`; use it as context and do
not repeatedly audit it. It is not a solution of the main theorem.

## Research standards

Use exact small cases only to debug or discover structure. If useful, begin
with odd pairs \(3\le n\le m\le 7\). A full-rank integer specialization modulo
a prime proves generic full rank over \(\mathbb Q\) for that fixed pair; retain
the exact specialization, prime, and reproducible code. Finite-case results do
not prove the family theorem.

Prioritize a uniform mechanism: for example, a uniform specialization with a
controlled nonzero determinant, cyclic kernel elimination, a two-vertex cycle
extension lemma, or a relevant selected-minor/algebraic-matroid technique.
These are suggestions rather than assumptions. A perfect matching in the
sparsity pattern is insufficient unless cancellation among entries sharing
variables is controlled. Test fragile intermediate assertions and record
exactly what each failed ansatz rules out. Do not merely expand the numerical
range or collect references without a concrete use.

Follow the memory policy in `AGENTS.md`. Keep proved claims, exact computations,
conjectural steps, and failed paths clearly separated. Submit to the full-proof
verifier only after assembling a complete proof of the entire target. Do not
send unchanged partial drafts to it.

## Pilot limits and stopping rule

This run is a bounded research pilot, not an instruction to continue until the
general Rethlas stopping rule is met. The launch-time instruction supplied by
the orchestrator is controlling:

- at most two hours of wall-clock research time after setup;
- at most three generation turns total;
- at most three full-proof verifier requests, including repairs;
- exactly one generation agent and at most one verifier agent at a time;
- no recursive or exploratory subagents;
- no Danus launch, strategy consultation, automatic model upgrade, or paid
  escalation;
- stop immediately at the first exhausted limit or once a complete proof or
  exact refutation receives a verifier verdict of `correct` with no gaps.

Checkpoint substantive progress in memory and files as it occurs. At the
deadline, preserve artifacts and stop this pilot's work. Do not automatically
resume. An unresolved stop is not mathematical success.

## Required final checkpoint

Write
`results/analytic_spread_odd_cycles/pilot_report.md` in English. It must contain:

1. the exact target and source version actually read, including any numbering
   changes;
2. elapsed research time, generation and verification models, generation
   turns, full-proof verifier calls, and all available token/cost information
   (write `unknown` where billing data are unavailable);
3. mathematical progress, explicitly distinguishing proved arguments, exact
   computations, and conjectural steps;
4. failed approaches and the precise remaining obstruction;
5. exactly one recommendation from `SOLVED`, `CONTINUE_RETHLAS`,
   `DANUS_CANDIDATE`, `PARK`, or `BLOCKED_ENVIRONMENT`;
6. a concise handoff containing reusable claims, proofs, dependencies,
   failures, and distinct next tasks.

Use `SOLVED` only if a complete proof or exact refutation passed the Rethlas
verifier with no remaining gap, and describe that as informal verification,
not Lean certification. Use `DANUS_CANDIDATE` only after substantive progress
beyond the supplied reduction and small cases, with a specific remaining
bottleneck and a concrete role for coordinated lemma work. Prefer
`CONTINUE_RETHLAS` when one promising single-agent line remains; otherwise use
`PARK`. Infrastructure failure is `BLOCKED_ENVIRONMENT`.
