import OddCycleJacobian.Defs
import OddCycleJacobian.Kernel
import OddCycleJacobian.Pattern

/-!
# The odd-cycle Jacobian determinant theorem

`jacobian_det_ne_zero` is Theorem 3.3 of the manuscript: for odd `n, m ≥ 3`
the determinant of the Jacobian of the `n * m` cyclic 2-minors is a nonzero
polynomial with rational coefficients.
-/

open Finset

namespace OddCycleJacobian

lemma eq_zero_or_self_of_dvd {n x : ℤ} (hd : n ∣ x) (h0 : 0 ≤ x) (h1 : x < 2 * n) :
    x = 0 ∨ x = n := by
  obtain ⟨c, rfl⟩ := hd
  have hn : 0 < n := by linarith
  have hc0 : 0 ≤ c := by by_contra h; push Not at h; nlinarith
  have hc1 : c < 2 := by by_contra h; push Not at h; nlinarith
  interval_cases c <;> simp

lemma rowfacts (n : ℕ) [NeZero n] (i : ℤ) :
    ∃ c : ℤ, i = ((i : ZMod n).val : ℤ) + c * n ∧ (i : ZMod n).val < n :=
  ⟨i / n, by rw [ZMod.val_intCast]; have := Int.emod_add_mul_ediv i n; linarith, ZMod.val_lt _⟩

lemma val_succ {n : ℕ} [NeZero n] (a : ZMod n) : (a + 1).val = (a.val + 1) % n := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

/-- Transposition: admissibility is symmetric in the two cycle lengths. -/
theorem Admissible.swap {n m : ℕ} [NeZero n] [NeZero m] (h : Admissible n m) :
    Admissible m n := by
  obtain ⟨w, hne, hker⟩ := h
  refine ⟨fun x => w (x.2, x.1), fun i j => ?_, fun v hv => ?_⟩
  · have := hne j i
    simp only
    omega
  · have hz := hker (fun x => v (x.2, x.1)) (fun j i => by
      have h1 := hv i j
      simp only at h1 ⊢
      by_cases hlt : w (j, i) + w (j + 1, i + 1) < w (j, i + 1) + w (j + 1, i)
      · rw [ite_eq_left hlt]; rw [ite_eq_left (by omega)] at h1; exact h1
      · rw [ite_eq_right hlt]; rw [ite_eq_right (by omega)] at h1; linarith)
    funext x
    exact congrFun hz (x.2, x.1)

section core

variable (n q : ℕ) [NeZero n] [NeZero (n + 2 * q)]

/-- The integrated weights, before shifting them to be nonnegative. -/
def Wz (x : Idx n (n + 2 * q)) : ℤ := W (D n q) x.1.val x.2.val

/-- A common shift that makes all weights nonnegative. -/
def shift : ℕ := ∑ x : Idx n (n + 2 * q), (Wz n q x).natAbs

/-- The weights of Lemma 3.1, shifted by a constant. -/
def wt (x : Idx n (n + 2 * q)) : ℕ := (Wz n q x + shift n q).toNat

lemma wt_cast (x : Idx n (n + 2 * q)) : (wt n q x : ℤ) = Wz n q x + shift n q := by
  have h1 : (Wz n q x).natAbs ≤ shift n q :=
    Finset.single_le_sum (f := fun x => (Wz n q x).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
  rw [wt, Int.toNat_of_nonneg (by omega)]

lemma wt_mixed (h3 : 3 ≤ n) (i : ZMod n) (j : ZMod (n + 2 * q)) :
    (wt n q (i, j) : ℤ) + wt n q (i + 1, j + 1) - wt n q (i, j + 1) - wt n q (i + 1, j)
      = D n q i.val j.val := by
  have key := W_mixed_cyclic (D n q) (ZMod.val_lt i) (ZMod.val_lt j)
    (fun b hb => D_col_sum h3 hb) (fun a ha => D_row_sum h3 ha)
  simp only [wt_cast, Wz, val_succ]
  linarith

/-- **Lemmas 3.1 and 3.2 combined.**  For odd `n ≥ 3` and any `q`, the pair
`(n, n + 2q)` admits weights with nonsingular selected incidence system. -/
theorem admissible_core (h3 : 3 ≤ n) (hodd : Odd n) : Admissible n (n + 2 * q) := by
  refine ⟨wt n q, fun i j heq => ?_, fun v hv => ?_⟩
  · have h1 := wt_mixed n q h3 i j
    have h2 := D_ne_zero (q := q) (i := i.val) (j := j.val) h3
    omega
  have hv' : ∀ (a : ZMod n) (b : ZMod (n + 2 * q)),
      (D n q a.val b.val < 0 → v (a, b) + v (a + 1, b + 1) = 0) ∧
      (0 < D n q a.val b.val → v (a, b + 1) + v (a + 1, b) = 0) := by
    intro a b
    have h1 := hv a b
    have h2 := wt_mixed n q h3 a b
    constructor
    · intro hneg; rw [ite_eq_left (by omega)] at h1; exact h1
    · intro hpos; rw [ite_eq_right (by omega)] at h1; exact h1
  obtain ⟨h, hh⟩ := hodd
  have h3' : (3 : ℤ) ≤ n := by exact_mod_cast h3
  have hqn : (0 : ℤ) ≤ (q : ℤ) * n := by positivity
  let g : ℤ → ℤ → ℚ := fun i j => (-1 : ℚ) ^ j * v ((i : ZMod n), (j : ZMod (n + 2 * q)))
  have gdef : ∀ i j, g i j = (-1 : ℚ) ^ j * v ((i : ZMod n), (j : ZMod (n + 2 * q))) :=
    fun _ _ => rfl
  have cellneg : ∀ i j : ℤ,
      D n q (i : ZMod n).val (j : ZMod (n + 2 * q)).val < 0 → g i j = g (i + 1) (j + 1) := by
    intro i j hD
    have := (hv' _ _).1 hD
    rw [gdef, gdef, zpow_add_one₀ (by norm_num)]
    push_cast
    linear_combination ((-1 : ℚ) ^ j) * this
  have cellpos : ∀ i j : ℤ,
      0 < D n q (i : ZMod n).val (j : ZMod (n + 2 * q)).val → g i (j + 1) = g (i + 1) j := by
    intro i j hD
    have := (hv' _ _).2 hD
    rw [gdef, gdef, zpow_add_one₀ (by norm_num)]
    push_cast
    linear_combination (-(-1 : ℚ) ^ j) * this
  have hvalj : ∀ j : ℤ, 0 ≤ j → j < n + 2 * q →
      (((j : ZMod (n + 2 * q)).val : ℕ) : ℤ) = j := by
    intro j h0 h1
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h0 (by push_cast; omega)
  have hval1 : (((1 : ℤ) : ZMod n).val : ℤ) = 1 := by
    rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt (by norm_num) (by omega)
  have hval2 : (((2 : ℤ) : ZMod n).val : ℤ) = 2 := by
    rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt (by norm_num) (by omega)
  have gwrap : ∀ i : ℤ, g i ((n : ℤ) + 2 * q) = - g i 0 := by
    intro i
    have hm0 : (((n : ℤ) + 2 * q : ℤ) : ZMod (n + 2 * q)) = 0 := by
      have := ZMod.natCast_self (n + 2 * q)
      push_cast at this ⊢
      exact this
    have hoddm : Odd ((n : ℤ) + 2 * q) := ⟨(h : ℤ) + q, by rw [hh]; push_cast; ring⟩
    rw [gdef, gdef, hm0, hoddm.neg_one_zpow]
    simp
  have R : Rules (n : ℤ) (h : ℤ) (q : ℤ) g := {
    hn := by rw [hh]; push_cast; ring
    hh := by omega
    hq := by omega
    per := by
      intro i j
      rw [gdef, gdef]
      simp
    C0 := by
      intro i j h0 h1 hnd
      apply cellneg
      obtain ⟨c, hc, hlt⟩ := rowfacts n i
      have hj := hvalj j h0 (by omega)
      rw [D_core (by omega), ite_eq_right]
      · norm_num
      · rintro (hor | hor)
        · have hz : ((i : ZMod n).val : ℤ) + (j : ZMod (n + 2 * q)).val = 0 := by
            exact_mod_cast hor
          exact hnd ⟨c, by linear_combination hc - hj + hz⟩
        · have hz : ((i : ZMod n).val : ℤ) + (j : ZMod (n + 2 * q)).val = n := by
            exact_mod_cast hor
          exact hnd ⟨c + 1, by linear_combination hc - hj + hz⟩
    C1 := by
      intro j h0 h1
      have hc := cellpos (-j) j (by
        obtain ⟨c, hc, hlt⟩ := rowfacts n (-j)
        have hj := hvalj j h0 (by omega)
        have hor := eq_zero_or_self_of_dvd (n := (n : ℤ))
          (x := ((-j : ℤ) : ZMod n).val + (j : ZMod (n + 2 * q)).val)
          ⟨-c, by linear_combination -hc + hj⟩ (by positivity) (by omega)
        rw [D_core (by omega), ite_eq_left (by omega)]
        omega)
      rw [hc]
      exact g_eq (by ring) rfl
    A0 := by
      intro r i h0 h1 hnd
      have hj := hvalj (n - 1 + 2 * r) (by omega) (by omega)
      have hc := cellpos i (n - 1 + 2 * r) (by
        obtain ⟨c, hc, hlt⟩ := rowfacts n i
        rw [D_A (r := r.toNat) (by omega) (by omega), ite_eq_right]
        · norm_num
        · intro h1'
          have hz : ((i : ZMod n).val : ℤ) = 1 := by exact_mod_cast h1'
          exact hnd ⟨c, by linear_combination hc + hz⟩)
      rw [← hc]
      exact g_eq rfl (by ring)
    A1 := by
      intro r h0 h1
      have hj := hvalj (n - 1 + 2 * r) (by omega) (by omega)
      have hc := cellneg 1 (n - 1 + 2 * r) (by
        rw [D_A (r := r.toNat) (by omega) (by omega), ite_eq_left (by omega)]
        omega)
      rw [hc]
      exact g_eq (by ring) (by ring)
    B0 := by
      intro r i h0 h1 hnd
      have hj := hvalj (n + 2 * r) (by omega) (by omega)
      have hc := cellneg i (n + 2 * r) (by
        obtain ⟨c, hc, hlt⟩ := rowfacts n i
        rw [D_B (r := r.toNat) (by omega) (by omega), ite_eq_right]
        · norm_num
        · intro h1'
          have hz : ((i : ZMod n).val : ℤ) = 2 := by exact_mod_cast h1'
          exact hnd ⟨c, by linear_combination hc + hz⟩)
      rw [hc]
      exact g_eq rfl (by ring)
    B1 := by
      intro r h0 h1
      have hj := hvalj (n + 2 * r) (by omega) (by omega)
      have hc := cellpos 2 (n + 2 * r) (by
        rw [D_B (r := r.toNat) (by omega) (by omega), ite_eq_left (by omega)]
        omega)
      exact (g_eq rfl (by ring)).trans (hc.trans (g_eq (by ring) rfl))
    W0 := by
      intro i hnd
      have hj := hvalj (n + 2 * q - 1) (by omega) (by omega)
      have hc := cellneg i (n + 2 * q - 1) (by
        obtain ⟨c, hc, hlt⟩ := rowfacts n i
        rw [D_final h3 (by omega), ite_eq_right]
        · split_ifs <;> omega
        · intro h1'
          have hz : ((i : ZMod n).val : ℤ) = 1 := by exact_mod_cast h1'
          exact hnd ⟨c, by linear_combination hc + hz⟩)
      rw [hc, ← gwrap]
      exact g_eq rfl (by ring)
    W1 := by
      have hj := hvalj (n + 2 * q - 1) (by omega) (by omega)
      have hc := cellpos 1 (n + 2 * q - 1) (by
        rw [D_final h3 (by omega), ite_eq_left (by omega)]
        omega)
      have hw := gwrap 1
      rw [show (n : ℤ) + 2 * q = n + 2 * q - 1 + 1 by ring, hc] at hw
      have e : g (1 + 1) ((n : ℤ) + 2 * q - 1) = g 2 (n + 2 * q - 1) := g_eq (by norm_num) rfl
      rw [e] at hw
      linarith }
  funext x
  obtain ⟨a, b⟩ := x
  have hz := R.eq_zero a.val b.val (by positivity) (by have := ZMod.val_lt b; omega)
  rw [gdef, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
  exact (mul_eq_zero.mp hz).resolve_left (zpow_ne_zero _ (by norm_num))

end core

/-- **Theorem 3.3.**  For every pair of odd integers `n, m ≥ 3`, the Jacobian
of the cyclic 2-minors on `ZMod n × ZMod m` has nonzero determinant in
`ℚ[x_{ij}]`. -/
theorem jacobian_det_ne_zero (n m : ℕ) [NeZero n] [NeZero m] (hn : Odd n) (hm : Odd m)
    (h3n : 3 ≤ n) (h3m : 3 ≤ m) : (jacobian n m).det ≠ 0 := by
  apply jacobian_det_ne_zero_of_admissible
  rcases le_total n m with hle | hle
  · obtain ⟨q, rfl⟩ : ∃ q, m = n + 2 * q := by
      obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hm; exact ⟨b - a, by omega⟩
    exact admissible_core n q h3n hn
  · obtain ⟨q, rfl⟩ : ∃ q, n = m + 2 * q := by
      obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hm; exact ⟨a - b, by omega⟩
    exact (admissible_core m q h3m hm).swap

end OddCycleJacobian
