import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The odd-cycle Jacobian: definitions and the initial-form reduction

For `n m : ℕ` (nonzero), variables are indexed by `ZMod n × ZMod m`.  The
generator attached to the cell `(i, j)` is the cyclic 2-minor
`x (i,j) * x (i+1,j+1) - x (i,j+1) * x (i+1,j)`, and `jacobian n m` is the
square matrix of partial derivatives of these generators.

The main result of this file, `jacobian_det_ne_zero_of_admissible`, is the Lean
form of Lemma 2.2 of the manuscript: if there are weights whose two diagonal
sums differ in every cell and whose selected incidence system has only the zero
solution, then the Jacobian determinant is a nonzero polynomial.
-/

open Matrix

namespace OddCycleJacobian

/-- Index type for variables and for generators: the discrete torus. -/
abbrev Idx (n m : ℕ) := ZMod n × ZMod m

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- The cyclic 2-minor attached to the cell `r = (i, j)`. -/
noncomputable def minor (r : Idx n m) : MvPolynomial (Idx n m) ℚ :=
  MvPolynomial.X (r.1, r.2) * MvPolynomial.X (r.1 + 1, r.2 + 1)
    - MvPolynomial.X (r.1, r.2 + 1) * MvPolynomial.X (r.1 + 1, r.2)

/-- The Jacobian matrix `A_{n,m}`: rows are generators, columns are variables. -/
noncomputable def jacobian (n m : ℕ) [NeZero n] [NeZero m] :
    Matrix (Idx n m) (Idx n m) (MvPolynomial (Idx n m) ℚ) :=
  Matrix.of fun r c => MvPolynomial.pderiv c (minor r)

/-- Natural-number weights on the torus such that (1) in every cell the two
diagonal weight sums differ, and (2) the linear system that asks a rational
vector to sum to zero over the lighter diagonal of every cell has only the zero
solution.  Condition (2) says that the unsigned incidence matrix of the
selected graph is nonsingular. -/
def Admissible (n m : ℕ) [NeZero n] [NeZero m] : Prop :=
  ∃ w : Idx n m → ℕ,
    (∀ i j, w (i, j) + w (i + 1, j + 1) ≠ w (i, j + 1) + w (i + 1, j)) ∧
    ∀ v : Idx n m → ℚ,
      (∀ i j, if w (i, j) + w (i + 1, j + 1) < w (i, j + 1) + w (i + 1, j)
        then v (i, j) + v (i + 1, j + 1) = 0 else v (i, j + 1) + v (i + 1, j) = 0) →
      v = 0

omit [NeZero n] [NeZero m] in
private lemma aux_term (t : Polynomial ℚ) (w : Idx n m → ℕ) (c p o : Idx n m) :
    t ^ w o * (if p = c then (1 : Polynomial ℚ) else 0) * t ^ w c
      = (if c = p then 1 else 0) * t ^ (w p + w o) := by
  by_cases h : p = c
  · subst h; simp [pow_add, mul_comm]
  · simp [h, Ne.symm h]

theorem jacobian_det_ne_zero_of_admissible (h : Admissible n m) :
    (jacobian n m).det ≠ 0 := by
  classical
  obtain ⟨w, hne, hker⟩ := h
  intro hdet
  set t : Polynomial ℚ := Polynomial.X with ht
  let φ : MvPolynomial (Idx n m) ℚ →+* Polynomial ℚ :=
    (MvPolynomial.aeval (fun c => t ^ w c)).toRingHom
  let a : Idx n m → ℕ := fun r => w (r.1, r.2) + w (r.1 + 1, r.2 + 1)
  let b : Idx n m → ℕ := fun r => w (r.1, r.2 + 1) + w (r.1 + 1, r.2)
  let s : Idx n m → ℕ := fun r => min (a r) (b r)
  let C : Matrix (Idx n m) (Idx n m) (Polynomial ℚ) := Matrix.of fun r c =>
    ((if c = (r.1, r.2) then 1 else 0) + (if c = (r.1 + 1, r.2 + 1) then 1 else 0))
        * t ^ (a r - s r)
      - ((if c = (r.1, r.2 + 1) then 1 else 0) + (if c = (r.1 + 1, r.2) then 1 else 0))
        * t ^ (b r - s r)
  have hsa : ∀ r, t ^ s r * t ^ (a r - s r) = t ^ a r := fun r => by
    rw [← pow_add, Nat.add_sub_cancel' (min_le_left _ _)]
  have hsb : ∀ r, t ^ s r * t ^ (b r - s r) = t ^ b r := fun r => by
    rw [← pow_add, Nat.add_sub_cancel' (min_le_right _ _)]
  have hM : φ.mapMatrix (jacobian n m) * Matrix.diagonal (fun c => t ^ w c)
      = Matrix.diagonal (fun r => t ^ s r) * C := by
    ext r c
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hφ : ∀ x, φ (MvPolynomial.X x) = t ^ w x := fun x => by simp [φ]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jacobian, Matrix.of_apply, minor, C,
      map_sub, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul,
      map_add, map_mul, hφ, apply_ite φ, map_one, map_zero]
    rw [mul_sub, mul_comm (t ^ s r) (_ * t ^ (a r - s r)), mul_assoc, mul_comm (t ^ (a r - s r)),
      hsa, mul_comm (t ^ s r) (_ * t ^ (b r - s r)), mul_assoc, mul_comm (t ^ (b r - s r)), hsb]
    simp only [sub_mul, add_mul, aux_term]
    simp only [a, b]
    ring_nf
  have hdetM : (φ.mapMatrix (jacobian n m)).det = 0 := by
    rw [← RingHom.map_det, hdet, map_zero]
  have htne : t ≠ 0 := Polynomial.X_ne_zero
  have hdetC : C.det = 0 := by
    have := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_mul, hdetM, zero_mul, Matrix.det_diagonal] at this
    rcases mul_eq_zero.mp this.symm with h0 | h0
    · exact absurd h0 (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ htne)
    · exact h0
  let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0
  have hdetC0 : (ev.mapMatrix C).det = 0 := by
    rw [← RingHom.map_det, hdetC, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetC0
  apply hv0
  apply hker
  intro i j
  have hrow := congrFun hv (i, j)
  have hne' := hne i j
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, C,
    Matrix.of_apply, map_sub, map_add, apply_ite ev, map_zero, map_pow,
    Pi.zero_apply, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib] at hrow
  have hev : ev t = 0 := by simp [ev, t]
  rw [hev] at hrow
  split_ifs with hlt
  · have h1 : a (i, j) - s (i, j) = 0 := by simp only [a, b, s]; omega
    have h2 : b (i, j) - s (i, j) ≠ 0 := by simp only [a, b, s]; omega
    simp [h1, h2] at hrow
    linarith
  · have h1 : a (i, j) - s (i, j) ≠ 0 := by simp only [a, b, s]; omega
    have h2 : b (i, j) - s (i, j) = 0 := by simp only [a, b, s]; omega
    simp [h1, h2] at hrow
    linarith

end OddCycleJacobian
