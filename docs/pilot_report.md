# Bounded pilot report: odd-cycle Jacobian determinant

## Outcome

The target was solved affirmatively by a uniform tropical initial-form
construction. The complete proof received a strict Rethlas verdict of
correct, with no critical errors and no gaps. This is informal proof
verification, not Lean certification.

## Exact target and source read

The target was to prove over \(\mathbb Q\) that, for every pair of odd
integers \(n,m\ge3\), the \(nm\)-by-\(nm\) Jacobian of

\[
p_{ij}=x_{ij}x_{i+1,j+1}-x_{i,j+1}x_{i+1,j}
\]

has nonzero determinant as a polynomial in the \(x_{ij}\).

The source actually read was Stephen Landsittel and Eran Nevo, *Analytic
Spread via Linear Matroids*, arXiv:2607.07458v1, submitted 8 July 2026. The
pinned PDF, extracted text, and TeX source were used. Its manuscript front
matter is dated 24 August 2026. No later arXiv version or numbering change was
found in the targeted status check of 7 September 2026. The relevant v1
numbering is Proposition 1.4, Conjecture 1.10, and Conjecture 6.8.

## Run accounting

- Initial bounded generation subprocess: 2026-09-07 16:11:51–16:38:14 UTC,
  1,583 seconds.
- User-directed resumed proof reconstruction and authoring: approximately
  17 minutes 54 seconds between the first recovered-state timestamp and the
  complete-candidate checkpoint.
- Strict verification: approximately 3 minutes 47 seconds, ending at
  2026-09-07 20:48:12 UTC.
- Approximate tracked active time: 48 minutes 4 seconds.
- Gross span from the initial launch to the verdict: 4 hours 36 minutes
  21 seconds; this includes the usage-limit and approval pause. The original
  launcher's two-hour deadline expired during that interruption, and work
  resumed only after the user's explicit resume instruction.
- Substantive generation turns: 2.
- Full-proof verifier calls: 1.
- First generation model and effort: gpt-5.6-sol, xhigh.
- Resumed host-agent model, effort, and token count: unknown because that
  metadata was not exposed to the workspace.
- Verification model and effort: gpt-5.6-sol, xhigh.
- First generation CLI tokens: 164,551.
- Verification CLI tokens: 128,107.
- Total metered CLI tokens: 292,658, excluding the resumed host-agent turn.
- Monetary cost and remaining billing data: unknown.

## Mathematical progress

### Proved arguments

1. Multiplying the Jacobian columns by their variables turns every row into
   two equal main-diagonal monomial entries and two equal negative
   cross-diagonal monomial entries. Under a strict weight vector, its leading
   matrix is a signed unsigned-incidence matrix.
2. For \(3\le n\le m\) odd, \(m=n+2q\), an explicit integer mixed-difference
   array \(D\) was constructed. It has zero row and column sums and a sign
   pattern formed from \(n-1\) reverse-permutation columns, \(q\) fixed
   two-column extension blocks, and one final column.
3. The weights are explicit:

   \[
   w_{ij}=\sum_{a<i}\sum_{b<j}D_{ab}.
   \]

   The zero margins make their mixed differences equal \(D\), including both
   cyclic wrap boundaries.
4. A boundary-component recurrence proves that the selected-edge graph is
   connected and unicyclic. Its unique cycle has length \(m\), hence is odd.
   Its unsigned incidence determinant therefore has absolute value \(2\).
5. The resulting nonzero leading coefficient proves the Jacobian determinant
   is nonzero. Transpose symmetry covers \(m<n\).

### Exact computations

The reproducible checker validates zero margins, cyclic weight integration,
signs, connectivity, the cycle core, and the incidence determinant modulo
\(1{,}000{,}003\). It passed all 28 odd pairs \(3\le n\le m\le15\).
An additional exact structural run passed all 325 odd pairs through 51.
The independent verifier separately checked 130 odd pairs while auditing the
uniform proof. These finite checks are quality assurance and are not used in
place of the quantified argument.

### Conjectural steps

There are no remaining conjectural steps inside the displayed determinant
target after strict verification. External peer review and publication-level
checking remain appropriate because this resolves a conjectural case in the
cited preprint.

## Failed approaches and resolved obstruction

- Separable or rank-one sign patterns produced isolated vertices or
  overconstrained components.
- A constant-interior array with boundary corrections was realizable but
  produced gcd-sensitive disconnected selected graphs.
- Moving cyclic-interval patterns gave many finite successes, but simple
  parameter rules failed on other odd pairs and yielded no uniform proof.
- Arbitrary good binary edge patterns were insufficient because their signs
  also had to be realizable as toroidal mixed differences.

The decisive obstruction was satisfying graph invertibility and toroidal
mixed-difference realizability simultaneously. The explicit zero-margin
extension block resolves both.

## Recommendation

SOLVED

## Concise handoff

- Main artifact: blueprint_verified.md.
- Verification artifact: verification.json; verifier run id
  20260907T204425Z_068fbdd7c0ba.
- Reproducible exact QA: check_tropical_construction.py.
- Reusable dependencies: the logarithmic-Jacobian initial-form lemma, the
  zero-margin integration formula, the strip-forest boundary recurrence, the
  odd-unicyclic incidence determinant, and transpose symmetry.
- Reusable failures: avoid separable signs, constant-interior boundary
  corrections, and pair-specific cyclic intervals unless a uniform invariant
  is supplied.
- Distinct next tasks: independently peer-review the recurrence in Lemma 3;
  simplify the presentation of the extension block; compare the result with
  the authors' conventions and communicate it with the complete proof and
  checker; archive the exact verifier report alongside the proof.
