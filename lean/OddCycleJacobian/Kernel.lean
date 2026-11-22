import Mathlib.Tactic

/-!
# The selected incidence system has only the zero solution

This file is the Lean form of Lemma 3.2 of the manuscript, stated as linear
algebra.  A function `g : ℤ → ℤ → ℚ` (rows are read modulo `n`, columns run
over `0, …, n + 2q - 1`) satisfies `Rules n h q g` when it is constant along
every edge of the selected graph inside the open strip and changes sign along
the edges that cross from the last column back to column `0`.  Such a `g` is
the column-sign twist `(-1)^j * v (i, j)` of a vector `v` in the kernel of the
unsigned incidence matrix of the selected graph.

`Rules.eq_zero` shows that `g` vanishes on the whole strip.  The argument
follows the manuscript: an anti-diagonal path and the diagonals through it
give a central set (rows `1, 2, 4, …, 2h` on both boundaries of the core
strip), every pair of extension columns preserves that set, the edge in row
`1` of the last column closes an odd cycle and forces the central value to be
zero, and all remaining vertices are attached to the central set.
-/

namespace OddCycleJacobian

lemma not_dvd_of_between {n e : ℤ} (x c : ℤ) (he : e = x + c * n) (h0 : 0 < x) (h1 : x < n) :
    ¬ n ∣ e := by
  intro hd
  rw [he] at hd
  have h2 : n ∣ x := (dvd_add_left (dvd_mul_left n c)).mp hd
  have := Int.le_of_dvd h0 h2
  omega

lemma exists_rep {n : ℤ} (hn : 0 < n) (x : ℤ) : ∃ k c : ℤ, 0 ≤ k ∧ k < n ∧ x = k + c * n :=
  ⟨x % n, x / n, Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn, by
    have := Int.emod_add_mul_ediv x n; linarith⟩

lemma g_eq {g : ℤ → ℤ → ℚ} {a a' b b' : ℤ} (ha : a = a') (hb : b = b') : g a b = g a' b' := by
  rw [ha, hb]

/-- The edge rules of the selected graph, written for the column-sign twisted
kernel vector `g`.  Here `n = 2h + 1` is the number of rows and `n + 2q` the
number of columns. -/
structure Rules (n h q : ℤ) (g : ℤ → ℤ → ℚ) : Prop where
  hn : n = 2 * h + 1
  hh : 1 ≤ h
  hq : 0 ≤ q
  /-- rows are cyclic -/
  per : ∀ i j, g (i + n) j = g i j
  /-- core cells with negative mixed difference: the main diagonal is selected -/
  C0 : ∀ i j, 0 ≤ j → j ≤ n - 2 → ¬ n ∣ (i + j) → g i j = g (i + 1) (j + 1)
  /-- core cells with positive mixed difference: the anti-diagonal is selected -/
  C1 : ∀ j, 0 ≤ j → j ≤ n - 2 → g (-j) (j + 1) = g (1 - j) j
  /-- first column of an extension pair, rows other than `1` -/
  A0 : ∀ r i, 0 ≤ r → r < q → ¬ n ∣ (i - 1) → g i (n + 2 * r) = g (i + 1) (n - 1 + 2 * r)
  /-- first column of an extension pair, row `1` -/
  A1 : ∀ r, 0 ≤ r → r < q → g 1 (n - 1 + 2 * r) = g 2 (n + 2 * r)
  /-- second column of an extension pair, rows other than `2` -/
  B0 : ∀ r i, 0 ≤ r → r < q → ¬ n ∣ (i - 2) → g i (n + 2 * r) = g (i + 1) (n + 1 + 2 * r)
  /-- second column of an extension pair, row `2` -/
  B1 : ∀ r, 0 ≤ r → r < q → g 2 (n + 1 + 2 * r) = g 3 (n + 2 * r)
  /-- final column, rows other than `1`; the sign records the wrap-around -/
  W0 : ∀ i, ¬ n ∣ (i - 1) → g i (n + 2 * q - 1) = - g (i + 1) 0
  /-- final column, row `1`: the edge that closes the odd cycle -/
  W1 : g 1 0 = - g 2 (n + 2 * q - 1)

namespace Rules

variable {n h q : ℤ} {g : ℤ → ℤ → ℚ}

lemma perc (R : Rules n h q g) (c i j : ℤ) : g (i + c * n) j = g i j := by
  induction c using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := R.per (i + k * n) j
    rw [← ih, ← this]; exact g_eq (by ring) rfl
  | pred k ih =>
    have := R.per (i + (-(k : ℤ) - 1) * n) j
    rw [← ih, ← this]; exact g_eq (by ring) rfl

lemma perc' (R : Rules n h q g) {i i' j j' : ℤ} (c : ℤ) (hi : i = i' + c * n) (hj : j = j') :
    g i j = g i' j' := by
  rw [hi, hj]; exact R.perc c i' j'

/-- The anti-diagonal path through the core strip. -/
lemma K1 (R : Rules n h q g) (k : ℕ) (hk : (k : ℤ) ≤ n - 1) : g (1 - k) k = g 1 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := R.C1 k (by omega) (by push_cast at hk; omega)
    have h2 := ih (by push_cast at hk; omega)
    rw [← h2, ← h1]
    exact g_eq (by push_cast; ring) (by push_cast; ring)

lemma K1z (R : Rules n h q g) (j : ℤ) (h0 : 0 ≤ j) (h1 : j ≤ n - 1) : g (1 - j) j = g 1 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact R.K1 k h1

/-- Diagonals leaving the anti-diagonal path to the right. -/
lemma K2 (R : Rules n h q g) (s : ℕ) : ∀ j : ℤ, (s : ℤ) ≤ h → 0 ≤ j → j + s ≤ n - 1 →
    g (1 - j + s) (j + s) = g 1 0 := by
  have hn := R.hn
  induction s with
  | zero => intro j _ h0 h1; simpa using R.K1z j h0 (by simpa using h1)
  | succ s ih =>
    intro j hs h0 h1
    push_cast at hs h1
    have h2 := ih j (by omega) h0 (by omega)
    have h3 := R.C0 (1 - j + s) (j + s) (by omega) (by omega)
      (not_dvd_of_between (1 + 2 * s) 0 (by ring) (by omega) (by omega))
    rw [← h2, h3]
    exact g_eq (by push_cast; ring) (by push_cast; ring)

/-- Diagonals leaving the anti-diagonal path to the left. -/
lemma K3 (R : Rules n h q g) (s : ℕ) : ∀ j : ℤ, (s : ℤ) ≤ h → (s : ℤ) ≤ j → j ≤ n - 1 →
    g (1 - j - s) (j - s) = g 1 0 := by
  have hn := R.hn
  induction s with
  | zero => intro j _ h0 h1; simpa using R.K1z j (by simpa using h0) h1
  | succ s ih =>
    intro j hs h0 h1
    push_cast at hs h0
    have h2 := ih j (by omega) (by omega) h1
    have h3 := R.C0 (1 - j - s - 1) (j - s - 1) (by omega) (by omega)
      (not_dvd_of_between (n - 2 * s - 1) (-1) (by ring) (by omega) (by omega))
    rw [← h2, ← show g (1 - j - s - 1 + 1) (j - s - 1 + 1) = g (1 - j - s) (j - s) from
      g_eq (by ring) (by ring), ← h3]
    exact g_eq (by push_cast; ring) (by push_cast; ring)

/-- Central rows on the left boundary. -/
lemma Z0 (R : Rules n h q g) (s : ℤ) (h0 : 0 ≤ s) (h1 : s ≤ h) : g (2 + 2 * s) 0 = g 1 0 := by
  have hn := R.hn
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ h - s by omega)
  have h2 := R.K3 k (h - s) (by omega) (by omega) (by omega)
  rw [← h2]
  exact R.perc' 1 (by rw [← hk, hn]; ring) (by rw [← hk]; ring)

/-- Central rows on the right boundary of the core strip. -/
lemma Zn (R : Rules n h q g) (s : ℤ) (h0 : 0 ≤ s) (h1 : s ≤ h) :
    g (2 + 2 * s) (n - 1) = g 1 0 := by
  have hn := R.hn
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  have h2 := R.K2 k (n - 1 - s) (by omega) (by omega) (by omega)
  rw [← h2]
  exact R.perc' 1 (by rw [← hk]; ring) (by rw [← hk]; ring)

/-- Across one pair of extension columns, rows other than `2` and `3` keep
their value. -/
lemma comp (R : Rules n h q g) (r x : ℤ) (h0 : 0 ≤ r) (h1 : r < q)
    (d2 : ¬ n ∣ (x - 2)) (d3 : ¬ n ∣ (x - 3)) :
    g x (n + 1 + 2 * r) = g x (n - 1 + 2 * r) := by
  have hA := R.A0 r (x - 1) h0 h1 (by rwa [show x - 1 - 1 = x - 2 by ring])
  have hB := R.B0 r (x - 1) h0 h1 (by rwa [show x - 1 - 2 = x - 3 by ring])
  rw [show x - 1 + 1 = x by ring] at hA hB
  rw [← hA, ← hB]

/-- The central rows stay central along all extension pairs. -/
lemma K4 (R : Rules n h q g) (r : ℕ) : (r : ℤ) ≤ q → ∀ s : ℤ, 0 ≤ s → s ≤ h →
    g (2 + 2 * s) (n - 1 + 2 * r) = g 1 0 := by
  have hn := R.hn
  have hh := R.hh
  induction r with
  | zero => intro _ s h0 h1; simpa using R.Zn s h0 h1
  | succ r ih =>
    intro hr s h0 h1
    push_cast at hr
    have ih' := ih (by omega)
    have hcol : (n - 1 + 2 * ((r + 1 : ℕ) : ℤ)) = n + 1 + 2 * r := by push_cast; ring
    rw [hcol]
    rcases eq_or_lt_of_le h0 with hs | hs
    · subst hs
      have hB := R.B1 r (by omega) (by omega)
      have hA := R.A0 r 3 (by omega) (by omega)
        (not_dvd_of_between 2 0 (by ring) (by omega) (by omega))
      have h4 := ih' 1 (by omega) hh
      rw [show (2 : ℤ) + 2 * 0 = 2 by ring, hB, hA, ← h4]
      exact g_eq (by ring) rfl
    · rw [R.comp r (2 + 2 * s) (by omega) (by omega)
        (not_dvd_of_between (2 * s) 0 (by ring) (by omega) (by omega))
        (not_dvd_of_between (2 * s - 1) 0 (by ring) (by omega) (by omega))]
      exact ih' s h0 h1

lemma K4z (R : Rules n h q g) (r : ℤ) (hr0 : 0 ≤ r) (hr : r ≤ q) (s : ℤ) (h0 : 0 ≤ s)
    (h1 : s ≤ h) : g (2 + 2 * s) (n - 1 + 2 * r) = g 1 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  exact R.K4 k hr s h0 h1

/-- The odd cycle forces the central value to vanish. -/
lemma K5 (R : Rules n h q g) : g 1 0 = 0 := by
  have h1 := R.W1
  have h2 := R.K4z q R.hq le_rfl 0 le_rfl (by have := R.hh; omega)
  rw [show (2 : ℤ) + 2 * 0 = 2 by ring, show n - 1 + 2 * q = n + 2 * q - 1 by ring] at h2
  rw [h2] at h1
  linarith

lemma central (R : Rules n h q g) (r : ℤ) (hr0 : 0 ≤ r) (hr : r ≤ q) (s : ℤ) (h0 : 0 ≤ s)
    (h1 : s ≤ h) : g (2 + 2 * s) (n - 1 + 2 * r) = 0 := by
  rw [R.K4z r hr0 hr s h0 h1, R.K5]

/-- Column `0` vanishes. -/
lemma K6 (R : Rules n h q g) (i : ℤ) : g i 0 = 0 := by
  have hn := R.hn
  have hh := R.hh
  have hq := R.hq
  obtain ⟨i0, c, hi0, hi1, hi⟩ := exists_rep (show 0 < n by omega) i
  rw [R.perc' c hi rfl]
  have hlast : ∀ s : ℤ, 0 ≤ s → s ≤ h → g (2 + 2 * s) (n + 2 * q - 1) = 0 := fun s h0 h1 => by
    have := R.central q hq le_rfl s h0 h1
    rwa [show n - 1 + 2 * q = n + 2 * q - 1 by ring] at this
  obtain ⟨t, ht⟩ : ∃ t : ℤ, i0 = 2 * t ∨ i0 = 2 * t + 1 := ⟨i0 / 2, by omega⟩
  rcases ht with ht | ht
  · rcases eq_or_lt_of_le (show 0 ≤ t by omega) with h0 | h0
    · -- row 0
      have hw := R.W0 (-1) (not_dvd_of_between (n - 2) (-1) (by ring) (by omega) (by omega))
      have hz := hlast (h - 1) (by omega) (by omega)
      have e : g (-1) (n + 2 * q - 1) = g (2 + 2 * (h - 1)) (n + 2 * q - 1) :=
        (R.perc' 1 (by rw [hn]; ring) rfl).symm
      rw [e, hz] at hw
      have : g (-1 + 1) 0 = 0 := by linarith
      rw [← this]
      exact g_eq (by omega) rfl
    · -- even rows 2, 4, …, 2h
      rw [← R.K5, ← R.Z0 (t - 1) (by omega) (by omega)]
      exact g_eq (by omega) rfl
  · rcases eq_or_lt_of_le (show 0 ≤ t by omega) with h0 | h0
    · -- row 1
      rw [← R.K5]; exact g_eq (by omega) rfl
    · -- odd rows 3, 5, …, 2h - 1
      have hw := R.W0 (2 * t) (not_dvd_of_between (2 * t - 1) 0 (by ring) (by omega) (by omega))
      have hz := hlast (t - 1) (by omega) (by omega)
      rw [show 2 + 2 * (t - 1) = 2 * t by ring] at hz
      rw [hz] at hw
      have : g (2 * t + 1) 0 = 0 := by linarith
      rw [← this]
      exact g_eq ht rfl

/-- The last column vanishes. -/
lemma K7 (R : Rules n h q g) (i : ℤ) : g i (n + 2 * q - 1) = 0 := by
  have hn := R.hn
  have hh := R.hh
  by_cases d : n ∣ (i - 1)
  · obtain ⟨c, hc⟩ := d
    have := R.central q R.hq le_rfl h (by omega) le_rfl
    rw [← this]
    exact R.perc' (c - 1) (by rw [hn] at hc ⊢; linear_combination hc) (by ring)
  · rw [R.W0 i d, R.K6]; simp

/-- Every boundary column `n - 1 + 2r` of an extension pair vanishes. -/
lemma K8 (R : Rules n h q g) (k : ℕ) : (k : ℤ) ≤ q → ∀ i : ℤ,
    g i (n - 1 + 2 * (q - k)) = 0 := by
  have hn := R.hn
  have hh := R.hh
  induction k with
  | zero =>
    intro _ i
    rw [← R.K7 i]; exact g_eq rfl (by push_cast; ring)
  | succ k ih =>
    intro hk i
    push_cast at hk
    have ih' := ih (by omega)
    set r : ℤ := q - (k + 1) with hr
    have hr0 : 0 ≤ r := by omega
    have hr1 : r < q := by omega
    have hcol : (n - 1 + 2 * (q - ((k + 1 : ℕ) : ℤ))) = n - 1 + 2 * r := by push_cast; ring
    rw [hcol]
    by_cases d2 : n ∣ (i - 2)
    · obtain ⟨c, hc⟩ := d2
      have := R.central r hr0 hr1.le 0 le_rfl (by omega)
      rw [← this]
      exact R.perc' c (by linear_combination hc) rfl
    by_cases d3 : n ∣ (i - 3)
    · obtain ⟨c, hc⟩ := d3
      have hA0 := R.A0 r 2 hr0 hr1 (not_dvd_of_between 1 0 (by ring) (by omega) (by omega))
      have hA1 := R.A1 r hr0 hr1
      have h1 : g 1 (n - 1 + 2 * r) = 0 := by
        have := R.central r hr0 hr1.le h (by omega) le_rfl
        rw [← this]
        exact R.perc' (-1) (by rw [hn]; ring) rfl
      have h3 : g 3 (n - 1 + 2 * r) = 0 := by
        rw [← h1, hA1, hA0]; exact g_eq (by ring) rfl
      rw [← h3]
      exact R.perc' c (by linear_combination hc) rfl
    · rw [← R.comp r i hr0 hr1 d2 d3, ← ih' i]
      exact g_eq rfl (by rw [hr]; ring)

lemma K8z (R : Rules n h q g) (r : ℤ) (hr0 : 0 ≤ r) (hr : r ≤ q) (i : ℤ) :
    g i (n - 1 + 2 * r) = 0 := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q - r by omega)
  have := R.K8 k (by omega) i
  rw [← this]; exact g_eq rfl (by rw [← hk]; ring)

/-- Every middle column `n + 2r` of an extension pair vanishes. -/
lemma K9 (R : Rules n h q g) (r : ℤ) (hr0 : 0 ≤ r) (hr : r < q) (i : ℤ) :
    g i (n + 2 * r) = 0 := by
  have hn := R.hn
  have hh := R.hh
  by_cases d : n ∣ (i - 1)
  · obtain ⟨c, hc⟩ := d
    have hB := R.B0 r 1 hr0 hr (not_dvd_of_between (n - 1) (-1) (by ring) (by omega) (by omega))
    have := R.K8z (r + 1) (by omega) (by omega) 2
    rw [R.perc' c (show i = 1 + c * n by linear_combination hc) rfl, hB, ← this]
    exact g_eq (by ring) (by ring)
  · rw [R.A0 r i hr0 hr d]; exact R.K8z r hr0 hr.le _

/-- Following a diagonal inside the core strip. -/
lemma Dchain (R : Rules n h q g) (t : ℕ) : ∀ i j : ℤ, 0 ≤ j → j + t ≤ n - 1 →
    (∀ u : ℤ, 0 ≤ u → u < t → ¬ n ∣ (i + j + 2 * u)) → g i j = g (i + t) (j + t) := by
  induction t with
  | zero => intro i j _ _ _; simp
  | succ t ih =>
    intro i j h0 h1 hd
    push_cast at h1
    have h2 := ih i j h0 (by omega) (fun u hu0 hu1 => hd u hu0 (by push_cast; omega))
    have h3 := R.C0 (i + t) (j + t) (by omega) (by omega)
      (by have := hd t (by omega) (by push_cast; omega)
          rwa [show i + t + (j + t) = i + j + 2 * t by ring])
    rw [h2, h3]
    exact g_eq (by push_cast; ring) (by push_cast; ring)

/-- The core strip vanishes. -/
lemma K10 (R : Rules n h q g) (i j : ℤ) (hj0 : 0 ≤ j) (hj1 : j ≤ n - 1) : g i j = 0 := by
  have hn := R.hn
  have hh := R.hh
  obtain ⟨k, c, hk0, hk1, hk⟩ := exists_rep (show 0 < n by omega) (i + j)
  obtain ⟨e, he⟩ : ∃ e : ℤ, k = 2 * e ∨ k = 2 * e + 1 := ⟨k / 2, by omega⟩
  -- Case A: `i + j ≡ 1 + 2s` with `0 ≤ s ≤ h`; follow the diagonal to the left.
  have caseA : ∀ s c' : ℤ, 0 ≤ s → s ≤ h → i + j = 1 + 2 * s + c' * n → g i j = 0 := by
    intro s c' hs0 hs1 hc
    obtain ⟨sN, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    by_cases hsj : (sN : ℤ) ≤ j
    · have hD := R.Dchain sN (i - sN) (j - sN) (by omega) (by omega) (fun u hu0 hu1 =>
        not_dvd_of_between (1 + 2 * u) c' (by linear_combination hc) (by omega) (by omega))
      have hK := R.K1z (j - sN) (by omega) (by omega)
      rw [show g i j = g (i - sN + sN) (j - sN + sN) from g_eq (by ring) (by ring), ← hD,
        ← R.K5, ← hK]
      exact R.perc' c' (by linear_combination hc) rfl
    · obtain ⟨jN, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
      have hD := R.Dchain jN (i - jN) 0 le_rfl (by omega) (fun u hu0 hu1 =>
        not_dvd_of_between (1 + 2 * (sN - jN + u)) c' (by linear_combination hc)
          (by omega) (by omega))
      rw [show g i jN = g (i - jN + jN) (0 + jN) from g_eq (by ring) (by ring), ← hD]
      exact R.K6 _
  rcases he with he | he
  · rcases eq_or_lt_of_le (show 0 ≤ e by omega) with h0 | h0
    · -- `i + j ≡ 0`
      exact caseA h (c - 1) (by omega) le_rfl (by rw [hk, he, ← h0, hn]; ring)
    · -- Case B: `i + j ≡ 2e` with `1 ≤ e ≤ h`; follow the diagonal to the right.
      obtain ⟨t0, ht0⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ h + 1 - e by omega)
      by_cases hjt : j + (h + 1 - e) ≤ n - 1
      · have hD := R.Dchain t0 i j hj0 (by omega) (fun u hu0 hu1 =>
          not_dvd_of_between (2 * e + 2 * u) c (by rw [hk, he]; ring) (by omega) (by omega))
        have hK := R.K1z (j + t0) (by omega) (by omega)
        rw [hD, ← R.K5, ← hK]
        exact R.perc' (c + 1) (by rw [hn] at hk ⊢; linear_combination hk + he - 2 * ht0) rfl
      · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n - 1 - j by omega)
        have hD := R.Dchain t i j hj0 (by omega) (fun u hu0 hu1 =>
          not_dvd_of_between (2 * e + 2 * u) c (by rw [hk, he]; ring) (by omega) (by omega))
        have hZ := R.K8z 0 le_rfl R.hq (i + t)
        rw [hD, ← hZ]
        exact g_eq rfl (by rw [← ht]; ring)
  · exact caseA e c (by omega) (by omega) (by rw [hk, he]; ring)

/-- **Lemma 3.2, kernel form.**  A function satisfying the edge rules of the
selected graph vanishes on the whole strip of `n + 2q` columns. -/
theorem eq_zero (R : Rules n h q g) (i j : ℤ) (hj0 : 0 ≤ j) (hj1 : j ≤ n + 2 * q - 1) :
    g i j = 0 := by
  by_cases hj : j ≤ n - 1
  · exact R.K10 i j hj0 hj
  · obtain ⟨r, hr⟩ : ∃ r : ℤ, j - (n - 1) = 2 * r ∨ j - (n - 1) = 2 * r + 1 :=
      ⟨(j - (n - 1)) / 2, by omega⟩
    rcases hr with hr | hr
    · rw [show j = n - 1 + 2 * r by omega]
      exact R.K8z r (by omega) (by omega) i
    · rw [show j = n + 2 * r by omega]
      exact R.K9 r (by omega) (by omega) i

end Rules

end OddCycleJacobian
