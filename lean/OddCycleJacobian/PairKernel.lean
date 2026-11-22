import OddCycleJacobian.Main
import OddCycleJacobian.Cycles

/-!
# Right kernels of the Jacobian of a pair of graphs

For graphs `G` on `α` and `H` on `β`, a vector `y` indexed by `α × β` lies in
the right kernel of the Jacobian of the 2-minors
`x (i,k) * x (j,l) - x (i,l) * x (j,k)` (`{i,j}` an edge of `G`, `{k,l}` an
edge of `H`) exactly when `KerCond G H y` holds.  The condition does not depend
on how edges are oriented.

This file proves the order-free core of Theorem 4.2 of the manuscript:
the right kernel is trivial and `|E(G)| * |E(H)| = |α| * |β|` if and only if
both graphs are disjoint unions of odd cycles.
-/

namespace OddCycleJacobian

open SimpleGraph MvPolynomial

variable {α β : Type*}

/-- `y` is annihilated by every row of the Jacobian of the pair `(G, H)`. -/
def KerCond (G : SimpleGraph α) (H : SimpleGraph β)
    (y : α × β → MvPolynomial (α × β) ℚ) : Prop :=
  ∀ i j k l, G.Adj i j → H.Adj k l →
    y (i, k) * X (j, l) + y (j, l) * X (i, k) - y (i, l) * X (j, k) - y (j, k) * X (i, l) = 0

/-- The Jacobian of the pair `(G, H)` has trivial right kernel. -/
def RightKernelTrivial (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∀ y : α × β → MvPolynomial (α × β) ℚ, KerCond G H y → y = 0

/-- Transposition of the variable matrix. -/
theorem RightKernelTrivial.swap {G : SimpleGraph α} {H : SimpleGraph β}
    (h : RightKernelTrivial G H) : RightKernelTrivial H G := by
  intro y' hy'
  let e : MvPolynomial (β × α) ℚ ≃ₐ[ℚ] MvPolynomial (α × β) ℚ :=
    renameEquiv ℚ (Equiv.prodComm β α)
  have heX : ∀ k i, e (X (k, i)) = X (i, k) := fun k i => by simp [e]
  have hz := h (fun c => e (y' (c.2, c.1))) (by
    intro i j k l hij hkl
    have h1 := congrArg e (hy' k l i j hkl hij)
    simp only [map_sub, map_add, map_mul, heX, map_zero] at h1
    linear_combination h1)
  funext c
  have := congrFun hz (c.2, c.1)
  simpa using this

/-! ### Odd cycles give a trivial kernel -/

/-- A kernel vector vanishes on the product of two odd cycles.  Only
injectivity and adjacency of consecutive vertices are used, so the cycles need
not be connected components. -/
theorem KerCond.eq_zero_of_oddCycles {G : SimpleGraph α} {H : SimpleGraph β}
    {y : α × β → MvPolynomial (α × β) ℚ} (hy : KerCond G H y) {k l : ℕ}
    (hk3 : 3 ≤ k) (hkodd : Odd k) (hl3 : 3 ≤ l) (hlodd : Odd l)
    {φ : ZMod k → α} {ψ : ZMod l → β}
    (hφi : Function.Injective φ) (hφa : ∀ a, G.Adj (φ a) (φ (a + 1)))
    (hψi : Function.Injective ψ) (hψa : ∀ b, H.Adj (ψ b) (ψ (b + 1)))
    (a0 : ZMod k) (b0 : ZMod l) : y (φ a0, ψ b0) = 0 := by
  classical
  have : NeZero k := ⟨by omega⟩
  have : NeZero l := ⟨by omega⟩
  let σ : Idx k l → α × β := Prod.map φ ψ
  have hσ : Function.Injective σ := hφi.prodMap hψi
  let ρ : MvPolynomial (Idx k l) ℚ →+* MvPolynomial (α × β) ℚ := (rename σ).toRingHom
  have hρ : Function.Injective ρ := rename_injective σ hσ
  have hρX : ∀ c, ρ (X c) = X (σ c) := fun c => by simp [ρ]
  let N := ρ.mapMatrix (jacobian k l)
  have hdet : N.det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h0
    exact jacobian_det_ne_zero k l hkodd hlodd hk3 hl3 (hρ (by rw [h0, map_zero]))
  have hker : N.mulVec (fun c => y (σ c)) = 0 := by
    funext ⟨a, b⟩
    have h1 := hy (φ a) (φ (a + 1)) (ψ b) (ψ (b + 1)) (hφa a) (hψa b)
    simp only [Matrix.mulVec, dotProduct, N, RingHom.mapMatrix_apply, Matrix.map_apply,
      jacobian, Matrix.of_apply, minor, map_sub, Derivation.leibniz, pderiv_X, Pi.single_apply,
      smul_eq_mul, map_add, hρX, apply_ite ρ, map_zero, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply]
    simp only [σ, Prod.map_apply]
    linear_combination h1
  have hzero : (fun c => y (σ c)) = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hker⟩)
  exact congrFun hzero (a0, b0)

theorem rightKernelTrivial_of_oddCycleUnion {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : IsOddCycleUnion G) (hH : IsOddCycleUnion H) : RightKernelTrivial G H := by
  intro y hy
  funext ⟨v, u⟩
  obtain ⟨k, hk3, hkodd, φ, hφ, a0, rfl⟩ := hG v
  obtain ⟨l, hl3, hlodd, ψ, hψ, b0, rfl⟩ := hH u
  exact hy.eq_zero_of_oddCycles hk3 hkodd hl3 hlodd hφ.inj hφ.adj hψ.inj hψ.adj a0 b0

/-! ### Necessity: isolated vertices, leaves, the degree count, even cycles -/

section necessity

variable [Fintype α] [DecidableEq α] [DecidableEq β]
variable {G : SimpleGraph α} [DecidableRel G.Adj] {H : SimpleGraph β}

omit [DecidableEq β] in
/-- A trivial right kernel excludes isolated vertices and leaves of `G`. -/
theorem two_le_degree_of_rightKernelTrivial [Nonempty β] (h : RightKernelTrivial G H) (v : α) :
    2 ≤ G.degree v := by
  classical
  obtain ⟨b0⟩ := ‹Nonempty β›
  by_contra hlt
  rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
  · -- an isolated vertex gives zero columns
    have hnone : ∀ x, ¬ G.Adj v x := by
      intro x hx
      have hmem : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hx
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
      rw [h0] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    let y : α × β → MvPolynomial (α × β) ℚ := fun c => if c.1 = v then 1 else 0
    have hy : KerCond G H y := by
      intro i j k l hij hkl
      have hi : i ≠ v := fun e => hnone j (e ▸ hij)
      have hj : j ≠ v := fun e => hnone i (e ▸ hij.symm)
      simp [y, hi, hj]
    have := congrFun (h y hy) (v, b0)
    simp [y] at this
  · -- a leaf `v` with neighbour `u`: move row `v` in the direction of row `u`
    have h1 : G.degree v = 1 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree v).trans h1)
    have honly : ∀ x, G.Adj v x → x = u := by
      intro x hx
      have hmem : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hx
      rw [hu] at hmem
      simpa using hmem
    have huv : u ≠ v := by
      have hmem : u ∈ G.neighborFinset v := by rw [hu]; simp
      exact ((G.mem_neighborFinset v u).mp hmem).ne'
    let y : α × β → MvPolynomial (α × β) ℚ := fun c => if c.1 = v then X (u, c.2) else 0
    have hy : KerCond G H y := by
      intro i j k l hij hkl
      by_cases hi : i = v
      · have hj : j = u := honly j (hi ▸ hij)
        simp only [y, hi, hj, ite_true, ite_eq_right huv]
        ring
      · by_cases hj : j = v
        · have hi' : i = u := honly i (hj ▸ hij.symm)
          simp only [y, hi', hj, ite_true, ite_eq_right huv]
          ring
        · simp [y, hi, hj]
    have := congrFun (h y hy) (v, b0)
    simp [y] at this

omit [Fintype α] [DecidableEq β] [DecidableRel G.Adj] in
/-- On a cycle component of even length, alternating row scalings give a
nonzero kernel vector. -/
theorem odd_of_rightKernelTrivial_of_cycleParam [Nonempty β] (h : RightKernelTrivial G H)
    {k : ℕ} (hk : 3 ≤ k) {φ : ZMod k → α} (hφ : IsCycleParam G k φ) : Odd k := by
  classical
  obtain ⟨b0⟩ := ‹Nonempty β›
  by_contra hodd
  have hev : Even k := Nat.not_odd_iff_even.mp hodd
  have : NeZero k := ⟨by omega⟩
  let s : α → ℚ := fun i => if hi : ∃ a, φ a = i then (-1) ^ (Classical.choose hi).val else 0
  have hs : ∀ a, s (φ a) = (-1) ^ a.val := by
    intro a
    have hex : ∃ a', φ a' = φ a := ⟨a, rfl⟩
    simp only [s, dite_eq_left hex]
    rw [hφ.inj (Classical.choose_spec hex)]
  have hs0 : ∀ i, (¬ ∃ a, φ a = i) → s i = 0 := fun i hi => by simp only [s, dite_eq_right hi]
  have hflip : ∀ a, s (φ (a + 1)) = - s (φ a) := by
    intro a
    rw [hs, hs, zmod_val_succ, neg_one_pow_eq_pow_mod_two, Nat.mod_mod_of_dvd _ hev.two_dvd,
      ← neg_one_pow_eq_pow_mod_two, pow_succ]
    ring
  have hsum : ∀ i j, G.Adj i j → s i + s j = 0 := by
    intro i j hij
    by_cases hi : ∃ a, φ a = i
    · obtain ⟨a, rfl⟩ := hi
      rcases hφ.closed a j hij with rfl | rfl
      · rw [hflip]; ring
      · have := hflip (a - 1)
        rw [sub_add_cancel] at this
        rw [this]; ring
    · have hj : ¬ ∃ b, φ b = j := by
        rintro ⟨b, rfl⟩
        rcases hφ.closed b i hij.symm with rfl | rfl
        · exact hi ⟨_, rfl⟩
        · exact hi ⟨_, rfl⟩
      rw [hs0 i hi, hs0 j hj]; ring
  let y : α × β → MvPolynomial (α × β) ℚ := fun c => C (s c.1) * X c
  have hy : KerCond G H y := by
    intro i j k' l hij hkl
    have hC : (C (s i) + C (s j) : MvPolynomial (α × β) ℚ) = 0 := by
      rw [← C_add, hsum i j hij, C_0]
    simp only [y]
    linear_combination (X (i, k') * X (j, l) - X (i, l) * X (j, k')) * hC
  have := congrFun (h y hy) (φ 0, b0)
  simp [y, hs] at this

variable [Fintype β] [DecidableRel H.Adj]

/-- Trivial right kernel together with the count `|E(G)| |E(H)| = |α| |β|`
forces both graphs to be `2`-regular. -/
theorem degree_eq_two_of_rightKernelTrivial [Nonempty α] [Nonempty β]
    (hc : G.edgeFinset.card * H.edgeFinset.card = Fintype.card α * Fintype.card β)
    (h : RightKernelTrivial G H) : (∀ v, G.degree v = 2) ∧ (∀ u, H.degree u = 2) := by
  have hG := two_le_degree_of_rightKernelTrivial h
  have hH := two_le_degree_of_rightKernelTrivial h.swap
  have sG := G.sum_degrees_eq_twice_card_edges
  have sH := H.sum_degrees_eq_twice_card_edges
  have lG : 2 * Fintype.card α ≤ ∑ v, G.degree v := by
    have := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hG v)
    simpa [mul_comm] using this
  have lH : 2 * Fintype.card β ≤ ∑ u, H.degree u := by
    have := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => hH u)
    simpa [mul_comm] using this
  have pa : 0 < Fintype.card α := Fintype.card_pos
  have pb : 0 < Fintype.card β := Fintype.card_pos
  have eG : G.edgeFinset.card = Fintype.card α := by
    refine le_antisymm ?_ (by omega)
    by_contra hgt
    have h1 : (Fintype.card α + 1) * Fintype.card β ≤ G.edgeFinset.card * H.edgeFinset.card :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have eH : H.edgeFinset.card = Fintype.card β := by
    rw [eG] at hc
    exact Nat.eq_of_mul_eq_mul_left pa hc
  constructor
  · intro v
    by_contra hv
    have hlt : ∑ _v : α, 2 < ∑ v, G.degree v :=
      Finset.sum_lt_sum (fun v _ => hG v) ⟨v, Finset.mem_univ v, by have := hG v; omega⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    omega
  · intro u
    by_contra hu
    have hlt : ∑ _u : β, 2 < ∑ u, H.degree u :=
      Finset.sum_lt_sum (fun u _ => hH u) ⟨u, Finset.mem_univ u, by have := hH u; omega⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    omega

/-- A disjoint union of cycles has as many edges as vertices. -/
theorem card_edgeFinset_of_oddCycleUnion (hG : IsOddCycleUnion G) :
    G.edgeFinset.card = Fintype.card α := by
  have hdeg : ∀ v, G.degree v = 2 := by
    intro v
    obtain ⟨k, hk3, -, φ, hφ, a, rfl⟩ := hG v
    have hN : G.neighborFinset (φ a) = {φ (a + 1), φ (a - 1)} := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact hφ.closed a w
      · rintro (rfl | rfl)
        · exact hφ.adj a
        · have := hφ.adj (a - 1)
          rw [sub_add_cancel] at this
          exact this.symm
    rw [← card_neighborFinset_eq_degree, hN,
      Finset.card_pair (fun e => zmod_succ_ne_pred hk3 a (hφ.inj e))]
  have s := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at s
  omega

/-- **Theorem 4.2, order-free core.**  For finite nonempty vertex sets, the
Jacobian of the pair `(G, H)` has trivial right kernel and
`|E(G)| * |E(H)| = |V(G)| * |V(H)|` if and only if both graphs are disjoint
unions of odd cycles. -/
theorem rightKernelTrivial_iff [Nonempty α] [Nonempty β] :
    (G.edgeFinset.card * H.edgeFinset.card = Fintype.card α * Fintype.card β ∧
        RightKernelTrivial G H) ↔ (IsOddCycleUnion G ∧ IsOddCycleUnion H) := by
  constructor
  · rintro ⟨hc, h⟩
    obtain ⟨dG, dH⟩ := degree_eq_two_of_rightKernelTrivial hc h
    constructor
    · intro v
      obtain ⟨k, hk, φ, hφ, hv⟩ := exists_cycleParam G dG v
      exact ⟨k, hk, odd_of_rightKernelTrivial_of_cycleParam h hk hφ, φ, hφ, hv⟩
    · intro u
      obtain ⟨k, hk, φ, hφ, hu⟩ := exists_cycleParam H dH u
      exact ⟨k, hk, odd_of_rightKernelTrivial_of_cycleParam h.swap hk hφ, φ, hφ, hu⟩
  · rintro ⟨hG, hH⟩
    refine ⟨?_, rightKernelTrivial_of_oddCycleUnion hG hH⟩
    rw [card_edgeFinset_of_oddCycleUnion hG, card_edgeFinset_of_oddCycleUnion hH]

end necessity

end OddCycleJacobian
