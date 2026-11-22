import Mathlib.Tactic

/-!
# The explicit zero-margin array and its integration

This file is the Lean form of Lemma 3.1 of the manuscript.  `D n q i j` is the
integer array of Section 3 for `n` rows and `n + 2q` columns (rows `i < n`,
columns `j < n + 2q`).  Every row sum and every column sum of `D` is zero, all
entries are nonzero, and the double prefix sums `W` have mixed differences
equal to `D`, including across both wrap-arounds.
-/

open Finset

namespace OddCycleJacobian

/-- The array `D` of Section 3: `n - 1` core columns, `q` pairs of extension
columns, and one final column. -/
def D (n q i j : ℕ) : ℤ :=
  if j + 2 ≤ n then (if i + j = 0 ∨ i + j = n then (n : ℤ) - 1 else -1)
  else if j + 1 = n + 2 * q then
    (if i = 1 then (n : ℤ) - 1 + q * n else if i = 2 then -1 - q * n else -1)
  else if (j + n) % 2 = 1 then (if i = 1 then -((n : ℤ) - 1) else 1)
  else (if i = 2 then (n : ℤ) - 1 else -1)

/-! ### Signs of the entries -/

lemma D_core {n q i j : ℕ} (hj : j + 2 ≤ n) :
    D n q i j = if i + j = 0 ∨ i + j = n then (n : ℤ) - 1 else -1 := by
  rw [D, ite_eq_left hj]

lemma D_final {n q i j : ℕ} (_hn : 3 ≤ n) (hj : j + 1 = n + 2 * q) :
    D n q i j = if i = 1 then (n : ℤ) - 1 + q * n else if i = 2 then -1 - q * n else -1 := by
  rw [D, ite_eq_right (by omega), ite_eq_left hj]

lemma D_A {n q i j r : ℕ} (_hr : r < q) (hj : j + 1 = n + 2 * r) :
    D n q i j = if i = 1 then -((n : ℤ) - 1) else 1 := by
  rw [D, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

lemma D_B {n q i j r : ℕ} (_hr : r < q) (hj : j = n + 2 * r) :
    D n q i j = if i = 2 then (n : ℤ) - 1 else -1 := by
  rw [D, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma D_ne_zero {n q i j : ℕ} (hn : 3 ≤ n) : D n q i j ≠ 0 := by
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have hq : (0 : ℤ) ≤ (q : ℤ) * n := by positivity
  unfold D
  split_ifs <;> omega

/-! ### Column sums -/

lemma sum_single (n a : ℕ) (ha : a < n) (x y : ℤ) :
    ∑ i ∈ range n, (if i = a then x else y) = x + ((n : ℤ) - 1) * y := by
  have h : ∀ i, (if i = a then x else y) = y + (if i = a then x - y else 0) := by
    intro i; split_ifs <;> ring
  simp_rw [h, sum_add_distrib, sum_ite_eq', mem_range, ite_eq_left ha, sum_const, card_range]
  simp; ring

lemma sum_two (n a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) (x y z : ℤ) :
    ∑ i ∈ range n, (if i = a then x else if i = b then y else z)
      = x + y + ((n : ℤ) - 2) * z := by
  have h : ∀ i, (if i = a then x else if i = b then y else z)
      = z + (if i = a then x - z else 0) + (if i = b then y - z else 0) := by
    intro i
    by_cases h1 : i = a
    · subst h1
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hab]; ring
    · by_cases h2 : i = b
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
  simp_rw [h, sum_add_distrib, sum_ite_eq', mem_range, ite_eq_left ha, ite_eq_left hb, sum_const,
    card_range]
  simp; ring

theorem D_col_sum {n q j : ℕ} (hn : 3 ≤ n) (hj : j < n + 2 * q) :
    ∑ i ∈ range n, D n q i j = 0 := by
  by_cases h1 : j + 2 ≤ n
  · have key : ∀ i ∈ range n, D n q i j
        = if i = (if j = 0 then 0 else n - j) then (n : ℤ) - 1 else -1 := by
      intro i hi
      have hi' := mem_range.mp hi
      rw [D_core h1]
      by_cases h : i = (if j = 0 then 0 else n - j)
      · rw [ite_eq_left h, ite_eq_left (by split_ifs at h <;> omega)]
      · rw [ite_eq_right h, ite_eq_right (by split_ifs at h <;> omega)]
    rw [sum_congr rfl key, sum_single n _ (by split_ifs <;> omega)]
    ring
  by_cases h2 : j + 1 = n + 2 * q
  · rw [sum_congr rfl (fun i _ => D_final hn h2), sum_two n 1 2 (by omega) (by omega) (by omega)]
    ring
  by_cases h3 : (j + n) % 2 = 1
  · obtain ⟨r, hr⟩ : ∃ r, j + 1 = n + 2 * r := ⟨(j + 1 - n) / 2, by omega⟩
    rw [sum_congr rfl (fun i _ => D_A (r := r) (by omega) hr), sum_single n 1 (by omega)]
    ring
  · obtain ⟨r, hr⟩ : ∃ r, j = n + 2 * r := ⟨(j - n) / 2, by omega⟩
    rw [sum_congr rfl (fun i _ => D_B (r := r) (by omega) hr), sum_single n 2 (by omega)]
    ring

/-! ### Row sums -/

lemma sum_alternating (q : ℕ) (x y : ℤ) :
    ∑ k ∈ range (2 * q), (if k % 2 = 0 then x else y) = q * (x + y) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      ite_eq_left (by omega), ite_eq_right (by omega)]
    push_cast; ring

theorem D_row_sum {n q i : ℕ} (hn : 3 ≤ n) (hi : i < n) :
    ∑ j ∈ range (n + 2 * q), D n q i j = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  rw [show p + 1 + 2 * q = p + 2 * q + 1 by ring, sum_range_succ, sum_range_add]
  -- the core columns
  have hcore : ∑ j ∈ range p, D (p + 1) q i j = if i = 1 then -(p : ℤ) else 1 := by
    by_cases h1 : i = 1
    · rw [ite_eq_left h1]
      have key : ∀ j ∈ range p, D (p + 1) q i j = -1 := by
        intro j hj
        have hj' := mem_range.mp hj
        rw [D_core (by omega), ite_eq_right (by omega)]
      rw [sum_congr rfl key]; simp
    · rw [ite_eq_right h1]
      have key : ∀ j ∈ range p, D (p + 1) q i j
          = if j = (if i = 0 then 0 else p + 1 - i) then ((p + 1 : ℕ) : ℤ) - 1 else -1 := by
        intro j hj
        have hj' := mem_range.mp hj
        rw [D_core (by omega)]
        by_cases h : j = (if i = 0 then 0 else p + 1 - i)
        · rw [ite_eq_left h, ite_eq_left (by split_ifs at h <;> omega)]
        · rw [ite_eq_right h, ite_eq_right (by split_ifs at h <;> omega)]
      rw [sum_congr rfl key, sum_single p _ (by split_ifs <;> omega)]
      push_cast; ring
  -- the extension columns
  have hext : ∑ k ∈ range (2 * q), D (p + 1) q i (p + k)
      = q * ((if i = 1 then -(((p + 1 : ℕ) : ℤ) - 1) else 1)
          + (if i = 2 then ((p + 1 : ℕ) : ℤ) - 1 else -1)) := by
    rw [← sum_alternating]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    by_cases hpar : k % 2 = 0
    · rw [ite_eq_left hpar]
      exact D_A (r := k / 2) (by omega) (by omega)
    · rw [ite_eq_right hpar]
      exact D_B (r := k / 2) (by omega) (by omega)
  rw [hcore, hext, D_final hn (by ring)]
  push_cast
  split_ifs <;> first | omega | ring

/-! ### Integration to weights -/

/-- Double prefix sums of an array. -/
def W (F : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := ∑ a ∈ range i, ∑ b ∈ range j, F a b

lemma W_mixed (F : ℕ → ℕ → ℤ) (i j : ℕ) :
    W F i j + W F (i + 1) (j + 1) - W F i (j + 1) - W F (i + 1) j = F i j := by
  simp only [W, sum_range_succ, sum_add_distrib]
  ring

lemma W_zero_left (F : ℕ → ℕ → ℤ) (j : ℕ) : W F 0 j = 0 := by simp [W]

lemma W_zero_right (F : ℕ → ℕ → ℤ) (i : ℕ) : W F i 0 = 0 := by simp [W]

lemma W_full_rows (F : ℕ → ℕ → ℤ) {n m j : ℕ} (hj : j ≤ m)
    (hcol : ∀ b < m, ∑ a ∈ range n, F a b = 0) : W F n j = 0 := by
  rw [W, sum_comm]
  exact sum_eq_zero fun b hb => hcol b (lt_of_lt_of_le (mem_range.mp hb) hj)

lemma W_full_cols (F : ℕ → ℕ → ℤ) {n m i : ℕ} (hi : i ≤ n)
    (hrow : ∀ a < n, ∑ b ∈ range m, F a b = 0) : W F i m = 0 := by
  rw [W]
  exact sum_eq_zero fun a ha => hrow a (lt_of_lt_of_le (mem_range.mp ha) hi)

/-- With zero column sums, stepping the row index cyclically is the same as
stepping it in `ℕ`. -/
lemma W_succ_mod_left (F : ℕ → ℕ → ℤ) {n m i j : ℕ} (hi : i < n) (hj : j ≤ m)
    (hcol : ∀ b < m, ∑ a ∈ range n, F a b = 0) : W F ((i + 1) % n) j = W F (i + 1) j := by
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
  · have : i + 1 = n := by omega
    rw [this, Nat.mod_self, W_zero_left, W_full_rows F hj hcol]

lemma W_succ_mod_right (F : ℕ → ℕ → ℤ) {n m i j : ℕ} (hi : i ≤ n) (hj : j < m)
    (hrow : ∀ a < n, ∑ b ∈ range m, F a b = 0) : W F i ((j + 1) % m) = W F i (j + 1) := by
  rcases Nat.lt_or_ge (j + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h]
  · have : j + 1 = m := by omega
    rw [this, Nat.mod_self, W_zero_right, W_full_cols F hi hrow]

/-- **Lemma 3.1, integration.**  For an array with zero row and column sums,
the cyclic mixed difference of the double prefix sums is the array itself. -/
theorem W_mixed_cyclic (F : ℕ → ℕ → ℤ) {n m i j : ℕ} (hi : i < n) (hj : j < m)
    (hcol : ∀ b < m, ∑ a ∈ range n, F a b = 0)
    (hrow : ∀ a < n, ∑ b ∈ range m, F a b = 0) :
    W F i j + W F ((i + 1) % n) ((j + 1) % m) - W F i ((j + 1) % m) - W F ((i + 1) % n) j
      = F i j := by
  have hi' : (i + 1) % n ≤ n := (Nat.mod_lt _ (by omega)).le
  rw [W_succ_mod_right F hi' hj hrow, W_succ_mod_right F hi.le hj hrow,
    W_succ_mod_left F hi (by omega : j + 1 ≤ m) hcol, W_succ_mod_left F hi hj.le hcol]
  exact W_mixed F i j

end OddCycleJacobian
