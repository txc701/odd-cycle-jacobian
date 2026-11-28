# Reproduction record

All commands below were run on 2026-11-22 (UTC) from a fresh checkout of this
repository, on macOS with Python 3.13.0 and TeX Live 2024 (pdfTeX
3.141592653-2.6-1.40.26, Latexmk 4.83). Output is reproduced verbatim.

## 1. Compile the manuscript

    cd manuscript
    latexmk -pdf -interaction=nonstopmode -halt-on-error ODD_CYCLE_JACOBIAN_MANUSCRIPT.tex

Result: exit code 0 after two pdflatex runs; the log reports

    Output written on ODD_CYCLE_JACOBIAN_MANUSCRIPT.pdf (11 pages, 319092 bytes).

`grep "LaTeX Warning" ODD_CYCLE_JACOBIAN_MANUSCRIPT.log` returned nothing
(no undefined references or citations). SHA-256 of the compiled PDF:
`aa47f680f8f0daa437238a8885313f3799a3cf9b2632354aef0532306d77e674`.
The PDF metadata has an empty Author field (set deliberately in the source).

## 2. Run the checker with default arguments

    python3 checker/check_tropical_construction.py

Observed output (0.04 s wall clock, exit code 0):

    checked 28 odd pairs through 15

Parameter range actually checked: all odd pairs (n, m) with
3 <= n <= m <= 15, that is 28 pairs; prime modulus 1,000,003. Pairs with
n > m are covered by the transposition symmetry argued in the manuscript, not
by the script.

## 3. Run the checker on a larger range

    python3 checker/check_tropical_construction.py --max-odd 31

Observed output (0.76 s wall clock, exit code 0):

    checked 120 odd pairs through 31

## 4. Run the independent audit script

    cd checker
    python3 check_independent_audit.py

Observed output (0.29 s wall clock, exit code 0):

    (3,3): det(initial)=2; det A(2^w)=16000; shift=1
    (3,3) exhaustive: 448 permutations; 54 surviving monomials; lowest weight=6; 2 lowest permutations; one lowest monomial=(0, 3, 0, 3, 0, 0, 0, 0, 3); coefficient=2
    (3,5): det(initial)=-2; det A(2^w)=-138819236389044879360; shift=4
    (3,7): det(initial)=2; det A(2^w)=1043716511630204730993199692141157421909278720; shift=7
    (5,3): det(initial)=-2; det A(2^w)=-138819236389044879360; shift=4
    (5,5): det(initial)=-2; det A(2^w)=173700619315215224575866657346420736; shift=4
    (5,7): det(initial)=2; det A(2^w)=-1036242793341644319404183747610007862765671868978127357096909947214395755038329605718016; shift=8
    (7,3): det(initial)=2; det A(2^w)=1043716511630204730993199692141157421909278720; shift=7
    (7,5): det(initial)=2; det A(2^w)=-1036242793341644319404183747610007862765671868978127357096909947214395755038329605718016; shift=8
    (7,7): det(initial)=2; det A(2^w)=100610881018689233501705480194166943835466306255909451525487950969167432936819084364709925751430449205805543974164135335615514279936; shift=9
    supplied construction: 325 structural pairs through 51; no large incidence determinants; default modulus verified prime

This output is identical to the record of the 2026-09-08 audit run in
`docs/independent_audit_checks.txt`.

## 5. Build the Lean formalization

    cd lean
    lake exe cache get
    lake build
    lake env lean OddCycleJacobian/AxiomCheck.lean

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0` (revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`). After deleting the project's own
build products, `lake build` ended with

    Build completed successfully (3181 jobs).

and the axiom check printed

    jacobian_det_ne_zero : ∀ (n m : ℕ) [inst : NeZero n] [inst_1 : NeZero m],
      Odd n → Odd m → 3 ≤ n → 3 ≤ m → (jacobian n m).det ≠ 0
    'OddCycleJacobian.jacobian_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
    @isBasisPair_iff : ∀ {n m : ℕ} (G : SimpleGraph (Fin n)) [inst : DecidableRel G.Adj] (H : SimpleGraph (Fin m))
      [inst_1 : DecidableRel H.Adj], 3 ≤ n → 3 ≤ m → (IsBasisPair G H ↔ IsOddCycleUnion G ∧ IsOddCycleUnion H)
    'OddCycleJacobian.isBasisPair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    @rightKernelTrivial_top : ∀ {n m : ℕ}, 3 ≤ n → 3 ≤ m → RightKernelTrivial ⊤ ⊤
    'OddCycleJacobian.rightKernelTrivial_top' depends on axioms: [propext, Classical.choice, Quot.sound]
    @isBasisPair_cycleGraph_iff : ∀ {n m : ℕ},
      3 ≤ n → 3 ≤ m → (IsBasisPair (SimpleGraph.cycleGraph n) (SimpleGraph.cycleGraph m) ↔ Odd n ∧ Odd m)
    'OddCycleJacobian.isBasisPair_cycleGraph_iff' depends on axioms: [propext, Classical.choice, Quot.sound]

`grep -n "sorry\|native_decide" lean/OddCycleJacobian/*.lean` returned nothing.

## 6. What these runs do and do not show

The Python runs confirm that the formulas in Section 3 of the manuscript, as
implemented in the two scripts, behave as the manuscript says for the listed
finite ranges, and that the two lowest-weight permutations in the (3,3) case
do not cancel. They are not a proof of Theorem 3.3 and are not used by it.

The Lean build is a proof of Theorem 3.3 (determinant nonzero over Q) for all
odd n, m >= 3, and of Theorem 4.2 as a statement about Jacobian rows, relative
to the definitions in `lean/OddCycleJacobian/Defs.lean`, `Cycles.lean` and
`Basis.lean`. It does not cover analytic spread.
