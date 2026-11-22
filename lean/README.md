# Lean formalization of the odd-cycle Jacobian theorem

Lean 4 (toolchain `leanprover/lean4:v4.35.0`) with Mathlib `v4.35.0`
(revision pinned in `lake-manifest.json`).

## What is proved

### Theorem 3.3 (`OddCycleJacobian/Main.lean`)

```lean
theorem jacobian_det_ne_zero (n m : ℕ) [NeZero n] [NeZero m] (hn : Odd n) (hm : Odd m)
    (h3n : 3 ≤ n) (h3m : 3 ≤ m) : (jacobian n m).det ≠ 0
```

Here (`OddCycleJacobian/Defs.lean`) the variables are indexed by
`ZMod n × ZMod m`, the generator of the cell `(i, j)` is

    minor (i, j) = X (i, j) * X (i+1, j+1) - X (i, j+1) * X (i+1, j)

in `MvPolynomial (ZMod n × ZMod m) ℚ`, and `jacobian n m` is the matrix whose
entry in row `r`, column `c` is `MvPolynomial.pderiv c (minor r)`.  This is the
first assertion of Theorem 3.3: the determinant is a nonzero polynomial over
the rationals.

### Theorem 4.2 in Jacobian form (`OddCycleJacobian/Basis.lean`)

```lean
theorem isBasisPair_iff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (hn : 3 ≤ n) (hm : 3 ≤ m) :
    IsBasisPair G H ↔ IsOddCycleUnion G ∧ IsOddCycleUnion H
```

* `pairJacobian G H` is the Jacobian of the quadrics
  `x (i,k) * x (j,l) - x (i,l) * x (j,k)`, one for each edge `{i < j}` of `G`
  and each edge `{k < l}` of `H`, with respect to the `n * m` variables, with
  entries in `MvPolynomial (Fin n × Fin m) ℚ`.
* `IsBasisPair G H` says that this matrix has `n * m` rows and that its rows
  are linearly independent over the polynomial ring.
* `IsOddCycleUnion G` (`Cycles.lean`) says that every vertex lies on a cycle
  `φ : ZMod k → V(G)` of odd length `k ≥ 3` such that `φ` is injective,
  consecutive vertices are adjacent, and a cycle vertex has no other
  neighbours.

Two companion results in the same file:

```lean
theorem rightKernelTrivial_top (hn : 3 ≤ n) (hm : 3 ≤ m) :
    RightKernelTrivial (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin m))

theorem isBasisPair_cycleGraph_iff (hn : 3 ≤ n) (hm : 3 ≤ m) :
    IsBasisPair (cycleGraph n) (cycleGraph m) ↔ Odd n ∧ Odd m
```

The first says that the Jacobian of the complete pair `(K_n, K_m)` has full
column rank `n * m`, so its row space is everything and "basis of the row
space of `H(K_n, K_m)`" means the same as `n * m` independent rows.  The
second is the statement that `(C_n, C_m)` is a basis pair exactly when both
lengths are odd.

### Axioms

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`
for all four theorems.  The sources contain no `sorry`, no added axioms and no
`native_decide`.

## How the Lean proof relates to the manuscript

The Lean proof of Theorem 3.3 uses the manuscript's construction: the same
array `D`, the same integrated weights, and the same strip argument.  It is
organised so that only what the determinant theorem needs is proved.

| File | Manuscript | Content |
|---|---|---|
| `Defs.lean` | Section 2, Lemma 2.2 (first assertion) | Substituting `x_c = t^(w c)`, scaling columns by `t^(w c)` and rows by `t^(-s r)`, and evaluating at `t = 0` reduces `det ≠ 0` to: the incidence system of the selected graph has only the zero solution (`Admissible`). |
| `Pattern.lean` | Lemma 3.1 | The array `D`; all entries nonzero; every column sum and row sum is zero; the double prefix sums have cyclic mixed differences equal to `D`. |
| `Kernel.lean` | Lemma 3.2 | A vector in the kernel of the unsigned incidence matrix of the selected graph is zero.  The proof follows the anti-diagonal path, the diagonals through it, the extension pairs, the closing edge in row 1, and the attachment of the remaining vertices. |
| `Main.lean` | Theorem 3.3 | Assembles the three files for `n ≤ m` and uses the symmetry of `Admissible` under transposition for `n > m`. |
| `Cycles.lean` | used in Theorem 4.2 | In a finite graph with all degrees equal to 2, every vertex lies on a cycle that is a connected component (longest-path argument). |
| `PairKernel.lean` | Theorem 4.2, proof | Right-kernel vectors for isolated vertices, leaves and even cycles; the degree count; vanishing of kernel vectors on products of odd cycles via Theorem 3.3. |
| `Basis.lean` | Theorem 4.2, statement | The matrix `H(G, H)`, the square-matrix criterion, the main equivalence, the complete pair, and pairs of cycles. |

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
* Theorem 4.2 is formalized as a statement about the **Jacobian**: linear
  independence of `n * m` rows over `ℚ[x]`.  The manuscript's field is any
  field of characteristic zero and its rows live over the fraction field;
  passing between these is standard and is not part of the Lean development.
* The manuscript quotes `rank H(K_n, K_m) = n * m` from Landsittel-Nevo.  The
  Lean development proves it directly (`rightKernelTrivial_top`) by covering
  the complete graphs with triangles and using the case `(3, 3)` of
  Theorem 3.3.
* **Nothing about analytic spread is formalized.**  The equivalent
  formulation `l(J_{G,H}) = |E(G)||E(H)| = nm` in Theorem 4.2 and
  Corollary 4.3 depend on Landsittel-Nevo Proposition 1.4, which is outside
  the Lean development.

## Build

    cd lean
    lake exe cache get      # downloads the Mathlib build cache
    lake build
    lake env lean OddCycleJacobian/AxiomCheck.lean

## Provenance

The Lean files were written in November 2026 by an AI coding assistant
(Claude) working from the manuscript, and were checked only by the Lean
kernel.  No person has yet reviewed that the definitions (`minor` and
`jacobian` in `Defs.lean`, `IsOddCycleUnion` in `Cycles.lean`, `pairJacobian`
and `IsBasisPair` in `Basis.lean`) say what the manuscript says; they are
short, and that review is recommended.
