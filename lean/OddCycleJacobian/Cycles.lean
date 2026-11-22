import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Disjoint unions of cycles

`IsCycleParam G k φ` says that `φ : ZMod k → α` traces a cycle of `G` that is a
whole connected component: `φ` is injective, consecutive values are adjacent,
and a vertex of the cycle has no neighbours other than its two cycle
neighbours.  `IsOddCycleUnion G` says that every vertex lies on such a cycle
of odd length `k ≥ 3`; this is the statement that `G` is a disjoint union of
odd cycles.

`exists_cycleParam` is the structure theorem used in Section 4: in a finite
graph in which every vertex has degree `2`, every vertex lies on such a cycle.
-/

namespace OddCycleJacobian

open SimpleGraph

variable {α : Type*}

/-- `φ` parametrises a cycle of `G` that is a connected component of `G`. -/
structure IsCycleParam (G : SimpleGraph α) (k : ℕ) (φ : ZMod k → α) : Prop where
  inj : Function.Injective φ
  adj : ∀ a, G.Adj (φ a) (φ (a + 1))
  closed : ∀ a w, G.Adj (φ a) w → w = φ (a + 1) ∨ w = φ (a - 1)

/-- `G` is a disjoint union of odd cycles: every vertex lies on a cycle of odd
length at least `3` that is a connected component of `G`. -/
def IsOddCycleUnion (G : SimpleGraph α) : Prop :=
  ∀ v, ∃ k, 3 ≤ k ∧ Odd k ∧ ∃ φ : ZMod k → α, IsCycleParam G k φ ∧ v ∈ Set.range φ

lemma zmod_succ_ne_pred {k : ℕ} (hk : 3 ≤ k) (a : ZMod k) : a + 1 ≠ a - 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod k) = 0 := by
    have : (2 : ZMod k) = (a + 1) - (a - 1) := by ring
    rw [h, sub_self] at this
    exact_mod_cast this
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 k).mp h2)
  omega

lemma zmod_val_succ {k : ℕ} [NeZero k] (a : ZMod k) : (a + 1).val = (a.val + 1) % k := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

section finite

variable [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- In a graph where `u` has degree `2`, two distinct neighbours of `u` are all
its neighbours. -/
lemma eq_or_eq_of_degree_two {u p q w : α} (hdeg : G.degree u = 2) (hp : G.Adj u p)
    (hq : G.Adj u q) (hpq : p ≠ q) (hw : G.Adj u w) : w = p ∨ w = q := by
  have hsub : ({p, q} : Finset α) ⊆ G.neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simpa [mem_neighborFinset]
  have hcard : (G.neighborFinset u).card ≤ ({p, q} : Finset α).card := by
    rw [Finset.card_pair hpq, card_neighborFinset_eq_degree, hdeg]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : w ∈ ({p, q} : Finset α) := by rw [heq]; simpa [mem_neighborFinset]
  simpa using this

/-- If consecutive values of an injective `φ : ZMod k → α` are adjacent and all
degrees are `2`, then `φ` is a cycle parametrisation. -/
lemma isCycleParam_of_degree_two {k : ℕ} (hk : 3 ≤ k) (hreg : ∀ v, G.degree v = 2)
    (φ : ZMod k → α) (hinj : Function.Injective φ) (hadj : ∀ a, G.Adj (φ a) (φ (a + 1))) :
    IsCycleParam G k φ where
  inj := hinj
  adj := hadj
  closed := by
    intro a w hw
    have h1 : G.Adj (φ a) (φ (a - 1)) := by
      have := hadj (a - 1)
      rw [sub_add_cancel] at this
      exact this.symm
    exact eq_or_eq_of_degree_two G (hreg _) (hadj a) h1
      (fun h => zmod_succ_ne_pred hk a (hinj h)) hw

/-- **Structure theorem.**  In a finite graph in which every vertex has degree
`2`, every vertex lies on a cycle that is a connected component. -/
theorem exists_cycleParam (hreg : ∀ v, G.degree v = 2) (v : α) :
    ∃ k, 3 ≤ k ∧ ∃ φ : ZMod k → α, IsCycleParam G k φ ∧ v ∈ Set.range φ := by
  classical
  -- a longest path starting at `v`
  obtain ⟨w, p, hp, hmax⟩ : ∃ (w : α) (p : G.Walk v w), p.IsPath ∧
      ∀ (w' : α) (p' : G.Walk v w'), p'.IsPath → p'.length ≤ p.length := by
    let P : ℕ → Prop := fun l => ∃ (w : α) (p : G.Walk v w), p.IsPath ∧ p.length = l
    have h0 : P 0 := ⟨v, Walk.nil, Walk.IsPath.nil, rfl⟩
    obtain ⟨w, p, hp, hl⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card α)) h0
    refine ⟨w, p, hp, fun w' p' hp' => ?_⟩
    rw [hl]
    exact Nat.le_findGreatest hp'.length_lt.le ⟨w', p', hp', rfl⟩
  set r := p.length with hr
  have hinj := hp.getVert_injOn
  have hend : p.getVert r = w := p.getVert_length
  -- every neighbour of the endpoint lies on the path
  have hsup : ∀ x, G.Adj w x → ∃ j, j < r ∧ p.getVert j = x := by
    intro x hx
    by_contra hcon
    have hx' : x ∉ p.support := by
      intro hmem
      obtain ⟨j, hj, hjr⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
      rcases Nat.lt_or_ge j r with h | h
      · exact hcon ⟨j, h, hj⟩
      · have hjr' : j = r := le_antisymm hjr h
        rw [hjr', hend] at hj
        exact hx.ne hj
    have := hmax _ (p.concat hx) (hp.concat hx' hx)
    rw [Walk.length_concat] at this
    omega
  -- a neighbour of the endpoint that is not its predecessor is the start
  have hkey : ∀ j, j + 1 < r → G.Adj w (p.getVert j) → j = 0 := by
    intro j hj hadj
    by_contra hj0
    have ha : G.Adj (p.getVert j) (p.getVert (j - 1)) := by
      have := p.adj_getVert_succ (i := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      exact this.symm
    have hb : G.Adj (p.getVert j) (p.getVert (j + 1)) := p.adj_getVert_succ (by omega)
    have hab : p.getVert (j - 1) ≠ p.getVert (j + 1) := fun h => by
      have := hinj (by simp; omega) (by simp; omega) h
      omega
    have hor := eq_or_eq_of_degree_two G (hreg _) ha hb hab hadj.symm
    rcases hor with h | h
    · have := hinj (x₁ := r) (x₂ := j - 1) (by simp [hr]) (by simp; omega) (hend.trans h)
      omega
    · have := hinj (x₁ := r) (x₂ := j + 1) (by simp [hr]) (by simp; omega) (hend.trans h)
      omega
  -- the two neighbours of the endpoint
  obtain ⟨x, y, hxy, hN⟩ := Finset.card_eq_two.mp
    ((G.card_neighborFinset_eq_degree w).trans (hreg w))
  have hx : G.Adj w x := (G.mem_neighborFinset w x).mp (by rw [hN]; simp)
  have hy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hN]; simp)
  obtain ⟨jx, hjx, hjx'⟩ := hsup x hx
  obtain ⟨jy, hjy, hjy'⟩ := hsup y hy
  have hjne : jx ≠ jy := fun h => hxy (by rw [← hjx', ← hjy', h])
  obtain ⟨hr2, hwv⟩ : 2 ≤ r ∧ G.Adj w v := by
    by_cases h1 : jx + 1 < r
    · have h0 := hkey jx h1 (by rw [hjx']; exact hx)
      refine ⟨by omega, ?_⟩
      rw [h0, p.getVert_zero] at hjx'
      rw [hjx']; exact hx
    · have h2 : jy + 1 < r := by omega
      have h0 := hkey jy h2 (by rw [hjy']; exact hy)
      refine ⟨by omega, ?_⟩
      rw [h0, p.getVert_zero] at hjy'
      rw [hjy']; exact hy
  -- the parametrisation
  refine ⟨r + 1, by omega, fun a => p.getVert a.val, ?_, ⟨0, by simp⟩⟩
  have hval : ∀ a : ZMod (r + 1), a.val ≤ r := fun a => Nat.lt_succ_iff.mp (ZMod.val_lt a)
  apply isCycleParam_of_degree_two G (by omega) hreg
  · intro a b hab
    exact ZMod.val_injective _ (hinj (by simpa using hval a) (by simpa using hval b) hab)
  · intro a
    simp only [zmod_val_succ]
    rcases Nat.lt_or_ge a.val r with h | h
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact p.adj_getVert_succ h
    · have har : a.val = r := le_antisymm (hval a) h
      rw [har, Nat.mod_self, hend, p.getVert_zero]
      exact hwv

end finite

end OddCycleJacobian
