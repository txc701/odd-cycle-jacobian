import OddCycleJacobian.PairKernel
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Basis pairs of graphs (Theorem 4.2, Jacobian form)

For graphs `G` on `Fin n` and `H` on `Fin m`, `pairJacobian G H` is the
Jacobian matrix of the quadrics
`f_{e,e'} = x (i,k) * x (j,l) - x (i,l) * x (j,k)`, one for every edge
`e = {i < j}` of `G` and every edge `e' = {k < l}` of `H`, with respect to the
`n * m` variables.  `IsBasisPair G H` says that this matrix has `n * m` rows
and that its rows are linearly independent.

`isBasisPair_iff` is Theorem 4.2 of the manuscript in Jacobian form: for
`n, m ≥ 3`, `(G, H)` is a basis pair if and only if both graphs are disjoint
unions of odd cycles.  No statement about analytic spread is made.
-/

namespace OddCycleJacobian

open SimpleGraph MvPolynomial Matrix

/-! ### A square matrix criterion over a domain -/

section square

variable {ρ κ R : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]
  [CommRing R] [IsDomain R]

omit [DecidableEq κ] in
/-- For a matrix with as many rows as columns over a domain, the rows are
linearly independent if and only if the right kernel is trivial. -/
theorem linearIndependent_rows_iff_of_card_eq (M : Matrix ρ κ R)
    (hcard : Fintype.card ρ = Fintype.card κ) :
    LinearIndependent R (fun r => M r) ↔ ∀ y : κ → R, M *ᵥ y = 0 → y = 0 := by
  classical
  let e : ρ ≃ κ := Fintype.equivOfCardEq hcard
  let M' : Matrix ρ ρ R := M.submatrix id e
  have hvec : ∀ v : ρ → R, v ᵥ* M' = fun r' => (v ᵥ* M) (e r') := fun v => by
    funext r'; simp [M', Matrix.vecMul, dotProduct]
  have hmul : ∀ y : κ → R, M' *ᵥ (y ∘ e) = M *ᵥ y := fun y => by
    funext r
    simp only [M', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Function.comp]
    exact Equiv.sum_comp e (fun c => M r c * y c)
  have hLI : LinearIndependent R (fun r => M r) ↔ ∀ v : ρ → R, v ᵥ* M = 0 → v = 0 := by
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro h v hv
      funext i
      exact h v (by rw [← hv, Matrix.vecMul_eq_sum]) i
    · intro h g hg
      have := h g (by rw [Matrix.vecMul_eq_sum]; exact hg)
      exact fun i => congrFun this i
  have hdetL : M'.det ≠ 0 ↔ ∀ v : ρ → R, v ᵥ* M = 0 → v = 0 := by
    rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff]
    constructor
    · intro h v hv
      by_contra hne
      exact h ⟨v, hne, by rw [hvec, hv]; rfl⟩
    · rintro h ⟨v, hne, hv⟩
      apply hne
      apply h
      rw [hvec] at hv
      funext c
      have := congrFun hv (e.symm c)
      simpa using this
  have hdetR : M'.det ≠ 0 ↔ ∀ y : κ → R, M *ᵥ y = 0 → y = 0 := by
    rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · intro h y hy
      by_contra hne
      refine h ⟨y ∘ e, fun h0 => hne ?_, by rw [hmul, hy]⟩
      funext c
      have := congrFun h0 (e.symm c)
      simpa using this
    · rintro h ⟨y', hne, hy'⟩
      apply hne
      have h1 := h (y' ∘ e.symm) (by
        rw [← hmul]
        have : (y' ∘ e.symm) ∘ e = y' := by funext r; simp
        rw [this, hy'])
      funext r
      have := congrFun h1 (e r)
      simpa using this
  rw [hLI, ← hdetL, hdetR]

end square

/-! ### The Jacobian of a pair of graphs -/

variable {n m : ℕ}

/-- Edges of a graph on `Fin n`, written with increasing endpoints. -/
abbrev OEdge (G : SimpleGraph (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

/-- The quadric `f_{e,e'} = x (i,k) * x (j,l) - x (i,l) * x (j,k)` for
`e = (i, j)` and `e' = (k, l)`. -/
noncomputable def edgeMinor (e : Fin n × Fin n) (e' : Fin m × Fin m) :
    MvPolynomial (Fin n × Fin m) ℚ :=
  X (e.1, e'.1) * X (e.2, e'.2) - X (e.1, e'.2) * X (e.2, e'.1)

/-- The Jacobian `H(G, H)`: one row for each pair of edges, one column for each
variable. -/
noncomputable def pairJacobian (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) :
    Matrix (OEdge G × OEdge H) (Fin n × Fin m) (MvPolynomial (Fin n × Fin m) ℚ) :=
  Matrix.of fun r c => pderiv c (edgeMinor r.1.1 r.2.1)

section

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]

/-- `(G, H)` is a basis pair: the Jacobian has `n * m` rows and they are
linearly independent, that is, they form a basis of the space of row vectors of
length `n * m`. -/
def IsBasisPair : Prop :=
  Fintype.card (OEdge G × OEdge H) = n * m ∧
    LinearIndependent (MvPolynomial (Fin n × Fin m) ℚ) (fun r => pairJacobian G H r)

/-- The increasing-endpoint description of edges counts the edges. -/
theorem card_oEdge : Fintype.card (OEdge G) = G.edgeFinset.card := by
  classical
  rw [edgeFinset, Set.toFinset_card]
  refine Fintype.card_of_bijective
    (f := fun p : OEdge G => (⟨s(p.1.1, p.1.2), G.mem_edgeSet.mpr p.2.2⟩ : G.edgeSet)) ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, hab, hG1⟩ ⟨⟨c, d⟩, hcd, hG2⟩ heq
    have h' : s(a, b) = s(c, d) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; rfl
    · simp only at hab hcd
      rw [h1, h2] at hab
      exact absurd hab (not_lt.mpr hcd.le)
  · rintro ⟨e, he⟩
    revert he
    refine Sym2.ind (fun a b he => ?_) e
    have hadj : G.Adj a b := G.mem_edgeSet.mp he
    rcases lt_or_gt_of_ne hadj.ne with hlt | hlt
    · exact ⟨⟨(a, b), hlt, hadj⟩, rfl⟩
    · exact ⟨⟨(b, a), hlt, hadj.symm⟩, Subtype.ext Sym2.eq_swap⟩

omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
lemma pairJacobian_mulVec (y : Fin n × Fin m → MvPolynomial (Fin n × Fin m) ℚ)
    (r : OEdge G × OEdge H) :
    (pairJacobian G H *ᵥ y) r
      = y (r.1.1.1, r.2.1.1) * X (r.1.1.2, r.2.1.2) + y (r.1.1.2, r.2.1.2) * X (r.1.1.1, r.2.1.1)
        - y (r.1.1.1, r.2.1.2) * X (r.1.1.2, r.2.1.1)
        - y (r.1.1.2, r.2.1.1) * X (r.1.1.1, r.2.1.2) := by
  classical
  simp only [Matrix.mulVec, dotProduct, pairJacobian, Matrix.of_apply, edgeMinor, map_sub,
    Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
/-- The right kernel of `pairJacobian G H` is described by `KerCond`. -/
theorem pairJacobian_mulVec_eq_zero_iff (y : Fin n × Fin m → MvPolynomial (Fin n × Fin m) ℚ) :
    pairJacobian G H *ᵥ y = 0 ↔ KerCond G H y := by
  constructor
  · intro h i j k l hij hkl
    have row : ∀ (a b : Fin n) (c d : Fin m) (hab : a < b) (hG : G.Adj a b) (hcd : c < d)
        (hH : H.Adj c d),
        y (a, c) * X (b, d) + y (b, d) * X (a, c) - y (a, d) * X (b, c) - y (b, c) * X (a, d)
          = 0 := by
      intro a b c d hab hG hcd hH
      have := congrFun h (⟨(a, b), hab, hG⟩, ⟨(c, d), hcd, hH⟩)
      rw [pairJacobian_mulVec] at this
      exact this
    rcases lt_or_gt_of_ne hij.ne with h1 | h1 <;> rcases lt_or_gt_of_ne hkl.ne with h2 | h2
    · exact row i j k l h1 hij h2 hkl
    · linear_combination -(row i j l k h1 hij h2 hkl.symm)
    · linear_combination -(row j i k l h1 hij.symm h2 hkl)
    · linear_combination row j i l k h1 hij.symm h2 hkl.symm
  · intro h
    funext r
    rw [pairJacobian_mulVec]
    exact h _ _ _ _ r.1.2.2 r.2.2.2

/-- **Theorem 4.2, Jacobian form.**  Let `G` and `H` be graphs on `n, m ≥ 3`
vertices.  The rows of the Jacobian `H(G, H)` form a basis of the space of row
vectors of length `n * m` if and only if both `G` and `H` are disjoint unions
of odd cycles. -/
theorem isBasisPair_iff (hn : 3 ≤ n) (hm : 3 ≤ m) :
    IsBasisPair G H ↔ IsOddCycleUnion G ∧ IsOddCycleUnion H := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [← rightKernelTrivial_iff, IsBasisPair]
  have hcard : Fintype.card (OEdge G × OEdge H) = n * m ↔
      G.edgeFinset.card * H.edgeFinset.card = Fintype.card (Fin n) * Fintype.card (Fin m) := by
    rw [Fintype.card_prod, card_oEdge, card_oEdge, Fintype.card_fin, Fintype.card_fin]
  rw [hcard]
  refine and_congr_right fun hc => ?_
  rw [linearIndependent_rows_iff_of_card_eq _ (by
    rw [hcard.mpr hc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])]
  constructor
  · intro h y hy
    exact h y ((pairJacobian_mulVec_eq_zero_iff G H y).mpr hy)
  · intro h y hy
    exact h y ((pairJacobian_mulVec_eq_zero_iff G H y).mp hy)

end

/-! ### The ambient complete pair and pairs of cycles -/

/-- For `n, m ≥ 3` the Jacobian `H(K_n, K_m)` of the complete pair has trivial
right kernel, so its row space is the whole space of row vectors of length
`n * m`.  Hence a basis of that row space is the same thing as `n * m`
linearly independent rows, which is how `IsBasisPair` is phrased. -/
theorem rightKernelTrivial_top (hn : 3 ≤ n) (hm : 3 ≤ m) :
    RightKernelTrivial (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin m)) := by
  have tri : ∀ {N : ℕ} (_ : 3 ≤ N) (v : Fin N), ∃ φ : ZMod 3 → Fin N,
      Function.Injective φ ∧ (∀ a, (⊤ : SimpleGraph (Fin N)).Adj (φ a) (φ (a + 1))) ∧
        ∃ a, φ a = v := by
    intro N hN v
    let f : ZMod 3 → Fin N := fun a => Fin.castLE hN (a : Fin 3)
    have hf : Function.Injective f := fun a b h => Fin.castLE_injective hN h
    let g : ZMod 3 → Fin N := fun a => Equiv.swap (f 0) v (f a)
    have hg : Function.Injective g := (Equiv.swap (f 0) v).injective.comp hf
    refine ⟨g, hg, fun a => ?_, 0, Equiv.swap_apply_left _ _⟩
    have hne : ∀ a : ZMod 3, a ≠ a + 1 := by decide
    rw [top_adj]
    exact fun h => hne a (hg h)
  intro y hy
  funext ⟨v, u⟩
  obtain ⟨φ, hφi, hφa, a0, rfl⟩ := tri hn v
  obtain ⟨ψ, hψi, hψa, b0, rfl⟩ := tri hm u
  exact hy.eq_zero_of_oddCycles le_rfl (by decide) le_rfl (by decide) hφi hφa hψi hψa a0 b0

/-- The cycle graph on `k + 3` vertices is a disjoint union of odd cycles
exactly when its length is odd. -/
theorem isOddCycleUnion_cycleGraph_iff (k : ℕ) :
    IsOddCycleUnion (cycleGraph (k + 3)) ↔ Odd (k + 3) := by
  have hadj : ∀ a : Fin (k + 3), (cycleGraph (k + 3)).Adj a (a + 1) := fun a =>
    cycleGraph_adj'.mpr (Or.inr (by simp))
  have hclosed : ∀ a w : Fin (k + 3), (cycleGraph (k + 3)).Adj a w → w = a + 1 ∨ w = a - 1 := by
    intro a w h
    rcases cycleGraph_adj'.mp h with h1 | h1
    · right
      have : a - w = 1 := Fin.ext (by rw [h1]; simp)
      rw [← this]; abel
    · left
      have : w - a = 1 := Fin.ext (by rw [h1]; simp)
      rw [← this]; abel
  constructor
  · intro h
    obtain ⟨K, hK3, hKodd, φ, hφ, a0, -⟩ := h 0
    have : NeZero K := ⟨by omega⟩
    -- the image of `φ` is closed under adding `1`, hence is everything
    have hstep : ∀ w ∈ Set.range φ, w + 1 ∈ Set.range φ := by
      rintro _ ⟨a, rfl⟩
      rcases hφ.closed a _ (hadj (φ a)) with h1 | h1
      · exact ⟨_, h1.symm⟩
      · exact ⟨_, h1.symm⟩
    have hiter : ∀ j : ℕ, ((· + 1)^[j] (φ a0)) ∈ Set.range φ := by
      intro j
      induction j with
      | zero => exact ⟨a0, rfl⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact hstep _ ih
    have hval : ∀ (j : ℕ) (s : Fin (k + 3)), ((· + 1)^[j] s).val = (s.val + j) % (k + 3) := by
      intro j s
      induction j with
      | zero => simp [Nat.mod_eq_of_lt s.isLt]
      | succ j ih =>
        rw [Function.iterate_succ_apply', Fin.val_add, ih, Fin.val_one, Nat.mod_add_mod,
          add_assoc]
    have hsurj : Function.Surjective φ := by
      intro x
      obtain ⟨a, ha⟩ := hiter (x.val + (k + 3) - (φ a0).val)
      refine ⟨a, ha.trans (Fin.ext ?_)⟩
      have hsum : (φ a0).val + (x.val + (k + 3) - (φ a0).val) = x.val + (k + 3) := by
        have := (φ a0).isLt
        omega
      rw [hval, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    have hcard := Fintype.card_of_bijective ⟨hφ.inj, hsurj⟩
    rw [ZMod.card, Fintype.card_fin] at hcard
    rwa [hcard] at hKodd
  · intro hodd v
    refine ⟨k + 3, by omega, hodd, fun a : ZMod (k + 3) => (a : Fin (k + 3)), ?_, ⟨v, rfl⟩⟩
    exact
      { inj := fun _ _ h => h
        adj := fun a => hadj a
        closed := fun a w h => hclosed a w h }

/-- **Cycle pairs.**  For `n, m ≥ 3`, the pair of cycles `(C_n, C_m)` is a
basis pair if and only if `n` and `m` are both odd. -/
theorem isBasisPair_cycleGraph_iff (hn : 3 ≤ n) (hm : 3 ≤ m) :
    IsBasisPair (cycleGraph n) (cycleGraph m) ↔ Odd n ∧ Odd m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 3 := ⟨m - 3, by omega⟩
  rw [isBasisPair_iff _ _ hn hm, isOddCycleUnion_cycleGraph_iff, isOddCycleUnion_cycleGraph_iff]

end OddCycleJacobian
