# Lean formalization of the odd-cycle Jacobian theorem

Lean 4 (toolchain `leanprover/lean4:v4.35.0`) with Mathlib `v4.35.0`
(revision pinned in `lake-manifest.json`).

## What is proved

`OddCycleJacobian/Main.lean`:

```lean
theorem jacobian_det_ne_zero (n m : ℕ) [NeZero n] [NeZero m] (hn : Odd n) (hm : Odd m)
    (h3n : 3 ≤ n) (h3m : 3 ≤ m) : (jacobian n m).det ≠ 0
```

Here (`OddCycleJacobian/Defs.lean`) the variables are indexed by
`ZMod n × ZMod m`, the generator of the cell `(i, j)` is

    minor (i, j) = X (i, j) * X (i+1, j+1) - X (i, j+1) * X (i+1, j)

in `MvPolynomial (ZMod n × ZMod m) ℚ`, and `jacobian n m` is the matrix whose
entry in row `r`, column `c` is `MvPolynomial.pderiv c (minor r)`.  This is
Theorem 3.3 of the manuscript (first assertion): the determinant is a nonzero
polynomial over the rationals.

`#print axioms jacobian_det_ne_zero` reports only `propext`,
`Classical.choice` and `Quot.sound`.  The sources contain no `sorry`, no
added axioms and no `native_decide`.

## How the Lean proof relates to the manuscript

The Lean proof uses the manuscript's construction: the same array `D`, the
same integrated weights, and the same strip argument.  It is organised so that
only what the determinant theorem needs is proved.

| File | Manuscript | Content |
|---|---|---|
| `Defs.lean` | Section 2, Lemma 2.2 (first assertion) | Substituting `x_c = t^(w c)`, scaling columns by `t^(w c)` and rows by `t^(-s r)`, and evaluating at `t = 0` reduces `det ≠ 0` to: the incidence system of the selected graph has only the zero solution (`Admissible`). |
| `Pattern.lean` | Lemma 3.1 | The array `D`; all entries nonzero; every column sum and row sum is zero; the double prefix sums have cyclic mixed differences equal to `D`. |
| `Kernel.lean` | Lemma 3.2 | A vector in the kernel of the unsigned incidence matrix of the selected graph is zero.  The proof follows the anti-diagonal path, the diagonals through it, the extension pairs, the closing edge in row 1, and the attachment of the remaining vertices. |
| `Main.lean` | Theorem 3.3 | Assembles the three files for `n ≤ m` and uses the symmetry of `Admissible` under transposition for `n > m`. |

Differences from the manuscript that a reader should know:

* Lemma 3.2 is proved in **kernel form**.  Lean shows that the selected
  incidence matrix is nonsingular.  It does not show that the selected graph
  is unicyclic, that its cycle has length `m`, or that the incidence
  determinant equals `±2`.
* Consequently the second assertion of Lemma 2.2 (the lowest-weight part of
  the determinant is a single monomial with coefficient `±2`) is **not**
  formalized.  It is not needed for Theorem 3.3 over `ℚ`.
* The weights are shifted by a constant so that they are natural numbers.
  This does not change any mixed difference.
* Section 4 of the manuscript (Theorem 4.2, Corollary 4.3) and every
  statement about analytic spread are **not** formalized.

## Build

    cd lean
    lake exe cache get      # downloads the Mathlib build cache
    lake build
    lake env lean OddCycleJacobian/AxiomCheck.lean

## Provenance

The Lean files were written in November 2026 by an AI coding assistant
(Claude) working from the manuscript, and were checked only by the Lean
kernel.  No person has yet reviewed that the definitions in `Defs.lean` say
what the manuscript says; they are short, and that review is recommended.
