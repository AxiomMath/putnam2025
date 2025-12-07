import Mathlib

open BigOperators Finset Matrix

/-- Values are monotone increasing down columns -/
lemma mono_down {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (i : Fin (m + 1)) (j : Fin (m + 2)) :
    A (Fin.castSucc i) j ≤ A (Fin.succ i) j := by
  rcases hb i j with h | h <;> omega

/-- Values are monotone increasing rightward in rows -/
lemma mono_right {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i : Fin (m + 2)) (j : Fin (m + 1)) :
    A i (Fin.castSucc j) ≤ A i (Fin.succ j) := by
  rcases hc i j with h | h <;> omega

/-- Monotonicity for multiple steps down a column -/
lemma mono_down_le {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (i i' : Fin (m + 2)) (j : Fin (m + 2)) (hi : i ≤ i') : A i j ≤ A i' j := by
  induction i' using Fin.induction with
  | zero =>
    have hi0 : i = 0 := Fin.le_zero_iff.mp hi
    rw [hi0]
  | succ k ih =>
    by_cases hik : i ≤ Fin.castSucc k
    ·
      have h1 := ih hik
      have h2 := mono_down hb k j
      omega
    ·
      push_neg at hik
      have heq : i = Fin.succ k := by
        apply Fin.eq_of_val_eq
        have h1 : (Fin.castSucc k : ℕ) < i := hik
        have h2 : (i : ℕ) ≤ (Fin.succ k : ℕ) := hi
        simp only [Fin.val_succ, Fin.coe_castSucc] at h1 h2 ⊢
        omega
      rw [heq]

/-- If entry is positive, all entries below are positive (downward closure) -/
lemma pos_of_pos_above {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    {i i' : Fin (m + 2)} {j : Fin (m + 2)}
    (h : A i j > 0) (hi : i ≤ i') : A i' j > 0 := by
  have hmono := mono_down_le hb i i' j hi
  omega

/-- Monotonicity for multiple steps right in a row -/
lemma mono_right_le {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i : Fin (m + 2)) (j j' : Fin (m + 2)) (hj : j ≤ j') : A i j ≤ A i j' := by
  induction j' using Fin.induction with
  | zero =>
    have hj0 : j = 0 := Fin.le_zero_iff.mp hj
    rw [hj0]
  | succ k ih =>
    by_cases hjk : j ≤ Fin.castSucc k
    ·
      have h1 := ih hjk
      have h2 := mono_right hc i k
      omega
    ·
      push_neg at hjk
      have heq : j = Fin.succ k := by
        apply Fin.eq_of_val_eq
        have h1 : (Fin.castSucc k : ℕ) < j := hjk
        have h2 : (j : ℕ) ≤ (Fin.succ k : ℕ) := hj
        simp only [Fin.val_succ, Fin.coe_castSucc] at h1 h2 ⊢
        omega
      rw [heq]

/-- If entry is positive, all entries to the right are positive (rightward closure) -/
lemma pos_of_pos_left {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    {i : Fin (m + 2)} {j j' : Fin (m + 2)}
    (h : A i j > 0) (hj : j ≤ j') : A i j' > 0 := by
  have hmono := mono_right_le hc i j j' hj
  omega

/-- The first nonzero entry in a column equals 1 -/
lemma first_nonzero_col_eq_one {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    {i j : Fin (m + 2)} (hpos : A i j > 0)
    (hfirst : ∀ i' : Fin (m + 2), i' < i → A i' j = 0) : A i j = 1 := by
  by_cases hi : i = 0
  ·
    subst hi
    have hj_gt_m : (j : ℕ) > m := by
      by_contra h_le
      push_neg at h_le
      have := ha 0 j (by simp; omega)
      omega
    have hj_eq : j = Fin.last (m + 1) := by
      apply Fin.eq_of_val_eq
      simp [Fin.last]
      have hj_le := Fin.is_le j
      omega
    subst hj_eq
    have h0m : A 0 (Fin.castSucc (Fin.last m)) = 0 := by
      apply ha
      simp [Fin.last, Fin.coe_castSucc]
    have hstep := hc 0 (Fin.last m)
    simp only [Fin.succ_last] at hstep
    rcases hstep with h | h
    ·
      rw [h, h0m] at hpos
      omega
    ·
      rw [h, h0m]
  ·
    obtain ⟨i', hi'⟩ := Fin.eq_succ_of_ne_zero hi
    subst hi'
    have h_above_zero : A (Fin.castSucc i') j = 0 := by
      apply hfirst
      exact Fin.castSucc_lt_succ i'
    have hstep := hb i' j
    rcases hstep with h | h
    ·
      rw [h] at hpos
      omega
    ·
      rw [h, h_above_zero]

/-- The first nonzero entry in a row equals 1 -/
lemma first_nonzero_row_eq_one {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    {i j : Fin (m + 2)} (hpos : A i j > 0)
    (hfirst : ∀ j' : Fin (m + 2), j' < j → A i j' = 0) : A i j = 1 := by
  by_cases hj : j = 0
  ·
    subst hj
    have hi_gt_m : (i : ℕ) > m := by
      by_contra h_le
      push_neg at h_le
      have := ha i 0 (by simp; omega)
      omega
    have hi_eq : i = Fin.last (m + 1) := by
      apply Fin.eq_of_val_eq
      simp [Fin.last]
      have hi_le := Fin.is_le i
      omega
    subst hi_eq
    have hm0 : A (Fin.castSucc (Fin.last m)) 0 = 0 := by
      apply ha
      simp [Fin.last, Fin.coe_castSucc]
    have hstep := hb (Fin.last m) 0
    simp only [Fin.succ_last] at hstep
    rcases hstep with h | h
    ·
      rw [h, hm0] at hpos
      omega
    ·
      rw [h, hm0]
  ·
    obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero hj
    subst hj'
    have h_left_zero : A i (Fin.castSucc j') = 0 := by
      apply hfirst
      exact Fin.castSucc_lt_succ j'
    have hstep := hc i j'
    rcases hstep with h | h
    ·
      rw [h] at hpos
      omega
    ·
      rw [h, h_left_zero]

/-- Each step down increases by at most 1 -/
lemma step_down_le {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (i : Fin (m + 1)) (j : Fin (m + 2)) :
    A (Fin.succ i) j ≤ A (Fin.castSucc i) j + 1 := by
  rcases hb i j with h | h <;> omega

/-- Each step right increases by at most 1 -/
lemma step_right_le {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i : Fin (m + 2)) (j : Fin (m + 1)) :
    A i (Fin.succ j) ≤ A i (Fin.castSucc j) + 1 := by
  rcases hc i j with h | h <;> omega

/-- Entry bounded by path length down -/
lemma entry_le_path_down {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (i i' : Fin (m + 2)) (j : Fin (m + 2)) (hi : i ≤ i') :
    A i' j ≤ A i j + ((i' : ℕ) - (i : ℕ)) := by
  induction i' using Fin.induction with
  | zero =>
    have hi0 : i = 0 := Fin.le_zero_iff.mp hi
    rw [hi0]; simp
  | succ k ih =>
    by_cases hik : i ≤ Fin.castSucc k
    · have h1 := ih hik
      have h2 := step_down_le hb k j
      have hcs : (Fin.castSucc k : ℕ) = (k : ℕ) := Fin.coe_castSucc k
      have hsucc : (Fin.succ k : ℕ) = (k : ℕ) + 1 := Fin.val_succ k
      have hi_le : (i : ℕ) ≤ (k : ℕ) := by
        rw [← hcs]
        exact hik
      omega
    · push_neg at hik
      have heq : i = Fin.succ k := by
        apply Fin.eq_of_val_eq
        have h1 : (Fin.castSucc k : ℕ) < i := hik
        have h2 : (i : ℕ) ≤ (Fin.succ k : ℕ) := hi
        simp only [Fin.val_succ, Fin.coe_castSucc] at h1 h2 ⊢
        omega
      rw [heq]; simp

/-- Entry bounded by path length right -/
lemma entry_le_path_right {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i : Fin (m + 2)) (j j' : Fin (m + 2)) (hj : j ≤ j') :
    A i j' ≤ A i j + ((j' : ℕ) - (j : ℕ)) := by
  induction j' using Fin.induction with
  | zero =>
    have hj0 : j = 0 := Fin.le_zero_iff.mp hj
    rw [hj0]; simp
  | succ k ih =>
    by_cases hjk : j ≤ Fin.castSucc k
    · have h1 := ih hjk
      have h2 := step_right_le hc i k
      have hcs : (Fin.castSucc k : ℕ) = (k : ℕ) := Fin.coe_castSucc k
      have hsucc : (Fin.succ k : ℕ) = (k : ℕ) + 1 := Fin.val_succ k
      have hj_le : (j : ℕ) ≤ (k : ℕ) := by
        rw [← hcs]
        exact hjk
      omega
    · push_neg at hjk
      have heq : j = Fin.succ k := by
        apply Fin.eq_of_val_eq
        have h1 : (Fin.castSucc k : ℕ) < j := hjk
        have h2 : (j : ℕ) ≤ (Fin.succ k : ℕ) := hj
        simp only [Fin.val_succ, Fin.coe_castSucc] at h1 h2 ⊢
        omega
      rw [heq]; simp

/-- Entry bounded by total path length from any smaller position -/
lemma entry_le_path {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (p i : Fin (m + 2)) (q j : Fin (m + 2)) (hp : p ≤ i) (hq : q ≤ j) :
    A i j ≤ A p q + ((i : ℕ) - (p : ℕ)) + ((j : ℕ) - (q : ℕ)) := by
  have h1 := entry_le_path_down hb p i q hp
  have h2 := entry_le_path_right hc i q j hq
  omega

/-- Key lemma: Entry value is bounded by distance from zero-boundary -/
lemma entry_le_dist_from_zero {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i j : Fin (m + 2)) (hpos : A i j > 0) :
    A i j ≤ (i : ℕ) + (j : ℕ) - m := by
  have hij_gt_m : (i : ℕ) + (j : ℕ) > m := by
    by_contra h_le
    push_neg at h_le
    have := ha i j h_le
    omega
  by_cases hi_le : (i : ℕ) ≤ m
  ·
    have hq_def : m - (i : ℕ) < m + 2 := by omega
    let q : Fin (m + 2) := ⟨m - (i : ℕ), hq_def⟩
    have hq_le_j : q ≤ j := by
      simp only [q, Fin.le_def]
      omega
    have hpq_sum : (i : ℕ) + (q : ℕ) ≤ m := by simp only [q]; omega
    have h_zero : A i q = 0 := ha i q hpq_sum
    have h_path := entry_le_path hb hc i i q j (le_refl i) hq_le_j
    simp only [Nat.sub_self, add_zero] at h_path
    rw [h_zero] at h_path
    simp only [zero_add] at h_path
    calc A i j ≤ (j : ℕ) - (q : ℕ) := h_path
      _ = (j : ℕ) - (m - (i : ℕ)) := by simp [q]
      _ = (i : ℕ) + (j : ℕ) - m := by omega
  ·
    push_neg at hi_le
    have hi_eq : (i : ℕ) = m + 1 := by
      have h := Fin.is_le i
      omega
    have hp_def : m < m + 2 := by omega
    let p : Fin (m + 2) := ⟨m, hp_def⟩
    have hp_le_i : p ≤ i := by simp [p, Fin.le_def, hi_eq]
    have hpq_sum : (p : ℕ) + ((0 : Fin (m + 2)) : ℕ) ≤ m := by simp [p]
    have h_zero : A p 0 = 0 := ha p 0 hpq_sum
    have hq_le_j : (0 : Fin (m + 2)) ≤ j := Fin.zero_le j
    have h_path := entry_le_path hb hc p i 0 j hp_le_i hq_le_j
    rw [h_zero] at h_path
    simp only [zero_add, Fin.val_zero, Nat.sub_zero] at h_path
    calc A i j ≤ (i : ℕ) - (p : ℕ) + (j : ℕ) := h_path
      _ = (i : ℕ) - m + (j : ℕ) := by simp [p]
      _ = (i : ℕ) + (j : ℕ) - m := by omega

/-- Column sum is bounded by triangular number of nonzero count -/
lemma col_sum_bound {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (j : Fin (m + 2)) :
    let t_j := (univ.filter (fun i : Fin (m + 2) => A i j ≠ 0)).card
    ∑ i : Fin (m + 2), A i j ≤ t_j * (t_j + 1) / 2 := by
  set S := univ.filter (fun i : Fin (m + 2) => A i j ≠ 0) with hS_def
  intro t_j
  have h_sum_eq : ∑ i : Fin (m + 2), A i j = ∑ i ∈ S, A i j := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun i => A i j ≠ 0)]
    simp only [not_not, hS_def]
    have : ∑ i ∈ univ.filter (fun i => A i j = 0), A i j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    linarith
  rw [h_sum_eq]
  by_cases hS_empty : S.card = 0
  ·
    have hS_eq_empty : S = ∅ := Finset.card_eq_zero.mp hS_empty
    rw [hS_eq_empty]
    simp only [Finset.sum_empty, Nat.zero_le]
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS_empty)
  obtain ⟨i0, hi0_mem, hi0_min⟩ := S.exists_min_image id hS_nonempty
  have hi0_nonzero : A i0 j ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
  have hi0_pos : A i0 j > 0 := Nat.pos_of_ne_zero hi0_nonzero
  have h_above_zero : ∀ i' : Fin (m + 2), i' < i0 → A i' j = 0 := by
    intro i' hi'
    by_contra h_nonzero
    have hi'_mem : i' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i', h_nonzero⟩
    have := hi0_min i' hi'_mem
    simp at this
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hi' this)
  have hi0_eq_one : A i0 j = 1 := first_nonzero_col_eq_one ha hb hc hi0_pos h_above_zero
  have h_pos_below : ∀ i : Fin (m + 2), i0 ≤ i → A i j > 0 := fun i hi => pos_of_pos_above hb hi0_pos hi
  have hS_char : S = univ.filter (fun i => i0 ≤ i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS_def]
    constructor
    · intro h_nonzero
      by_contra h_lt
      push_neg at h_lt
      have := h_above_zero i h_lt
      exact h_nonzero this
    · intro hi0_le
      have := h_pos_below i hi0_le
      omega
  have h_entry_bound : ∀ i ∈ S, A i j ≤ (i : ℕ) - (i0 : ℕ) + 1 := by
    intro i hi
    have hi0_le : i0 ≤ i := by
      rw [hS_char] at hi
      exact (Finset.mem_filter.mp hi).2
    have := entry_le_path_down hb i0 i j hi0_le
    rw [hi0_eq_one] at this
    omega
  have h_sum_le : ∑ i ∈ S, A i j ≤ ∑ i ∈ S, ((i : ℕ) - (i0 : ℕ) + 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact h_entry_bound i hi
  have hi0_bound : (i0 : ℕ) ≤ m + 1 := Fin.is_le i0
  have hS_card : S.card = m + 2 - (i0 : ℕ) := by
    rw [hS_char]
    have heq : univ.filter (fun i : Fin (m + 2) => i0 ≤ i) = Finset.Icc i0 (Fin.last (m + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_last, and_true]
    rw [heq, Fin.card_Icc, Fin.last, Fin.val_mk]
  have ht_j : t_j = m + 2 - (i0 : ℕ) := hS_card
  have h_sum_reindex : ∑ i ∈ S, ((i : ℕ) - (i0 : ℕ) + 1) = ∑ k ∈ Finset.range t_j, (k + 1) := by
    rw [hS_char, ht_j]
    refine Finset.sum_bij' (fun (i : Fin (m + 2)) _ => (i : ℕ) - (i0 : ℕ))
                           (fun (k : ℕ) (hk : k ∈ Finset.range (m + 2 - (i0 : ℕ))) =>
                             (⟨k + (i0 : ℕ), by simp only [Finset.mem_range] at hk; omega⟩ : Fin (m + 2)))
                           ?_ ?_ ?_ ?_ ?_
    ·
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]
      have hi_bound := Fin.is_le i
      omega
    ·
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_mk]
      omega
    ·
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    ·
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Fin.val_mk]
      omega
    ·
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      ring
  have h_sum_compute : ∑ k ∈ Finset.range t_j, (k + 1) = t_j * (t_j + 1) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [Finset.sum_range_id]
    cases ht : t_j with
    | zero => rfl
    | succ n =>
      have hdiv2 : 2 ∣ n * (n + 1) := by
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (n + 1), by rw [hk]; ring⟩
        · exact ⟨(k + 1) * n, by rw [hk]; ring⟩
      have key : n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
        have h1 : n * (n + 1) + 2 * (n + 1) = (n + 2) * (n + 1) := by ring
        have h2 : 2 ∣ (n + 2) * (n + 1) := by
          rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          ·
            exact ⟨k * (n + 2), by rw [hk]; ring⟩
          ·
            have hn : n = 2 * k := by omega
            exact ⟨(k + 1) * (n + 1), by rw [hn]; ring⟩
        have h3 : n * (n + 1) / 2 + (n + 1) = (n * (n + 1) + 2 * (n + 1)) / 2 := by
          have := Nat.div_add_mod (n * (n + 1)) 2
          have hmod : n * (n + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv2
          have hdiv_eq : n * (n + 1) / 2 * 2 = n * (n + 1) := by omega
          omega
        rw [h3, h1]
        conv_rhs => rw [mul_comm]
      have h_comm : n * (n + 1) = (n + 1) * n := by ring
      rw [h_comm] at key
      exact key
  calc ∑ i ∈ S, A i j
      ≤ ∑ i ∈ S, ((i : ℕ) - (i0 : ℕ) + 1) := h_sum_le
    _ = ∑ k ∈ Finset.range t_j, (k + 1) := h_sum_reindex
    _ = t_j * (t_j + 1) / 2 := h_sum_compute

/-- Sum of (m+2-i) over nonzero positions in column j equals triangular number -/
lemma col_weight_sum_eq {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (j : Fin (m + 2)) :
    let t_j := (univ.filter (fun i : Fin (m + 2) => A i j ≠ 0)).card
    ∑ i ∈ univ.filter (fun i : Fin (m + 2) => A i j ≠ 0), (m + 2 - (i : ℕ)) =
    t_j * (t_j + 1) / 2 := by
  set S := univ.filter (fun i : Fin (m + 2) => A i j ≠ 0) with hS_def
  intro t_j
  by_cases hS_empty : S.card = 0
  ·
    have hS_eq_empty : S = ∅ := Finset.card_eq_zero.mp hS_empty
    have ht_j_zero : t_j = 0 := hS_empty
    simp only [hS_eq_empty, Finset.sum_empty, ht_j_zero, Nat.zero_mul, Nat.zero_div]
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS_empty)
  obtain ⟨i0, hi0_mem, hi0_min⟩ := S.exists_min_image id hS_nonempty
  have hi0_nonzero : A i0 j ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
  have hi0_pos : A i0 j > 0 := Nat.pos_of_ne_zero hi0_nonzero
  have h_above_zero : ∀ i' : Fin (m + 2), i' < i0 → A i' j = 0 := by
    intro i' hi'
    by_contra h_nonzero
    have hi'_mem : i' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i', h_nonzero⟩
    have := hi0_min i' hi'_mem
    simp at this
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hi' this)
  have h_pos_below : ∀ i : Fin (m + 2), i0 ≤ i → A i j > 0 := fun i hi => pos_of_pos_above hb hi0_pos hi
  have hS_char : S = univ.filter (fun i => i0 ≤ i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS_def]
    constructor
    · intro h_nonzero
      by_contra h_lt
      push_neg at h_lt
      have := h_above_zero i h_lt
      exact h_nonzero this
    · intro hi0_le
      have := h_pos_below i hi0_le
      omega
  have hi0_bound : (i0 : ℕ) ≤ m + 1 := Fin.is_le i0
  have hS_card : S.card = m + 2 - (i0 : ℕ) := by
    rw [hS_char]
    have heq : univ.filter (fun i : Fin (m + 2) => i0 ≤ i) = Finset.Icc i0 (Fin.last (m + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_last, and_true]
    rw [heq, Fin.card_Icc, Fin.last, Fin.val_mk]
  have ht_j : t_j = m + 2 - (i0 : ℕ) := hS_card
  have h_sum_reindex : ∑ i ∈ S, (m + 2 - (i : ℕ)) = ∑ k ∈ Finset.range t_j, (k + 1) := by
    rw [hS_char, ht_j]
    refine Finset.sum_bij' (fun (i : Fin (m + 2)) _ => m + 1 - (i : ℕ))
                           (fun (k : ℕ) (hk : k ∈ Finset.range (m + 2 - (i0 : ℕ))) =>
                             (⟨m + 1 - k, by simp only [Finset.mem_range] at hk; omega⟩ : Fin (m + 2)))
                           ?_ ?_ ?_ ?_ ?_
    ·
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]
      have hi_bound := Fin.is_le i
      omega
    ·
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_mk]
      omega
    ·
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      apply Fin.ext
      simp only [Fin.val_mk]
      have hi_bound := Fin.is_le i
      omega
    ·
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Fin.val_mk]
      omega
    ·
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi_bound : (i : ℕ) ≤ m + 1 := Fin.is_le i
      have h1 : m + 2 - (i : ℕ) = (m + 1 - (i : ℕ)) + 1 := by omega
      rw [h1]
  have h_sum_compute : ∑ k ∈ Finset.range t_j, (k + 1) = t_j * (t_j + 1) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [Finset.sum_range_id]
    cases ht : t_j with
    | zero => rfl
    | succ n =>
      have hdiv2 : 2 ∣ n * (n + 1) := by
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (n + 1), by rw [hk]; ring⟩
        · exact ⟨(k + 1) * n, by rw [hk]; ring⟩
      have key : n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
        have h1 : n * (n + 1) + 2 * (n + 1) = (n + 2) * (n + 1) := by ring
        have h2 : 2 ∣ (n + 2) * (n + 1) := by
          rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          ·
            exact ⟨k * (n + 2), by rw [hk]; ring⟩
          ·
            have hn : n = 2 * k := by omega
            exact ⟨(k + 1) * (n + 1), by rw [hn]; ring⟩
        have h3 : n * (n + 1) / 2 + (n + 1) = (n * (n + 1) + 2 * (n + 1)) / 2 := by
          have := Nat.div_add_mod (n * (n + 1)) 2
          have hmod : n * (n + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv2
          have hdiv_eq : n * (n + 1) / 2 * 2 = n * (n + 1) := by omega
          omega
        rw [h3, h1]
        conv_rhs => rw [mul_comm]
      have h_comm : n * (n + 1) = (n + 1) * n := by ring
      rw [h_comm] at key
      exact key
  rw [h_sum_reindex, h_sum_compute]

/-- Row sum is bounded by triangular number of nonzero count -/
lemma row_sum_bound {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i : Fin (m + 2)) :
    let r_i := (univ.filter (fun j : Fin (m + 2) => A i j ≠ 0)).card
    ∑ j : Fin (m + 2), A i j ≤ r_i * (r_i + 1) / 2 := by
  set S := univ.filter (fun j : Fin (m + 2) => A i j ≠ 0) with hS_def
  intro r_i
  have h_sum_eq : ∑ j : Fin (m + 2), A i j = ∑ j ∈ S, A i j := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun j => A i j ≠ 0)]
    simp only [not_not, hS_def]
    have : ∑ j ∈ univ.filter (fun j => A i j = 0), A i j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    linarith
  rw [h_sum_eq]
  by_cases hS_empty : S.card = 0
  ·
    have hS_eq_empty : S = ∅ := Finset.card_eq_zero.mp hS_empty
    rw [hS_eq_empty]
    simp only [Finset.sum_empty, Nat.zero_le]
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS_empty)
  obtain ⟨j0, hj0_mem, hj0_min⟩ := S.exists_min_image id hS_nonempty
  have hj0_nonzero : A i j0 ≠ 0 := (Finset.mem_filter.mp hj0_mem).2
  have hj0_pos : A i j0 > 0 := Nat.pos_of_ne_zero hj0_nonzero
  have h_left_zero : ∀ j' : Fin (m + 2), j' < j0 → A i j' = 0 := by
    intro j' hj'
    by_contra h_nonzero
    have hj'_mem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j', h_nonzero⟩
    have := hj0_min j' hj'_mem
    simp at this
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hj' this)
  have hj0_eq_one : A i j0 = 1 := first_nonzero_row_eq_one ha hb hc hj0_pos h_left_zero
  have h_pos_right : ∀ j : Fin (m + 2), j0 ≤ j → A i j > 0 := fun j hj => pos_of_pos_left hc hj0_pos hj
  have hS_char : S = univ.filter (fun j => j0 ≤ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS_def]
    constructor
    · intro h_nonzero
      by_contra h_lt
      push_neg at h_lt
      have := h_left_zero j h_lt
      exact h_nonzero this
    · intro hj0_le
      have := h_pos_right j hj0_le
      omega
  have h_entry_bound : ∀ j ∈ S, A i j ≤ (j : ℕ) - (j0 : ℕ) + 1 := by
    intro j hj
    have hj0_le : j0 ≤ j := by
      rw [hS_char] at hj
      exact (Finset.mem_filter.mp hj).2
    have := entry_le_path_right hc i j0 j hj0_le
    rw [hj0_eq_one] at this
    omega
  have h_sum_le : ∑ j ∈ S, A i j ≤ ∑ j ∈ S, ((j : ℕ) - (j0 : ℕ) + 1) := by
    apply Finset.sum_le_sum
    intro j hj
    exact h_entry_bound j hj
  have hj0_bound : (j0 : ℕ) ≤ m + 1 := Fin.is_le j0
  have hS_card : S.card = m + 2 - (j0 : ℕ) := by
    rw [hS_char]
    have heq : univ.filter (fun j : Fin (m + 2) => j0 ≤ j) = Finset.Icc j0 (Fin.last (m + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_last, and_true]
    rw [heq, Fin.card_Icc, Fin.last, Fin.val_mk]
  have hr_i : r_i = m + 2 - (j0 : ℕ) := hS_card
  have h_sum_reindex : ∑ j ∈ S, ((j : ℕ) - (j0 : ℕ) + 1) = ∑ k ∈ Finset.range r_i, (k + 1) := by
    rw [hS_char, hr_i]
    refine Finset.sum_bij' (fun (j : Fin (m + 2)) _ => (j : ℕ) - (j0 : ℕ))
                           (fun (k : ℕ) (hk : k ∈ Finset.range (m + 2 - (j0 : ℕ))) =>
                             (⟨k + (j0 : ℕ), by simp only [Finset.mem_range] at hk; omega⟩ : Fin (m + 2)))
                           ?_ ?_ ?_ ?_ ?_
    ·
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_range]
      have hj_bound := Fin.is_le j
      omega
    ·
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_mk]
      omega
    ·
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    ·
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Fin.val_mk]
      omega
    ·
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      ring
  have h_sum_compute : ∑ k ∈ Finset.range r_i, (k + 1) = r_i * (r_i + 1) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [Finset.sum_range_id]
    cases hr : r_i with
    | zero => rfl
    | succ n =>
      have hdiv2 : 2 ∣ n * (n + 1) := by
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (n + 1), by rw [hk]; ring⟩
        · exact ⟨(k + 1) * n, by rw [hk]; ring⟩
      have key : n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
        have h1 : n * (n + 1) + 2 * (n + 1) = (n + 2) * (n + 1) := by ring
        have h2 : 2 ∣ (n + 2) * (n + 1) := by
          rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          ·
            exact ⟨k * (n + 2), by rw [hk]; ring⟩
          ·
            have hn : n = 2 * k := by omega
            exact ⟨(k + 1) * (n + 1), by rw [hn]; ring⟩
        have h3 : n * (n + 1) / 2 + (n + 1) = (n * (n + 1) + 2 * (n + 1)) / 2 := by
          have := Nat.div_add_mod (n * (n + 1)) 2
          have hmod : n * (n + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv2
          have hdiv_eq : n * (n + 1) / 2 * 2 = n * (n + 1) := by omega
          omega
        rw [h3, h1]
        conv_rhs => rw [mul_comm]
      have h_comm : n * (n + 1) = (n + 1) * n := by ring
      rw [h_comm] at key
      exact key
  calc ∑ j ∈ S, A i j
      ≤ ∑ j ∈ S, ((j : ℕ) - (j0 : ℕ) + 1) := h_sum_le
    _ = ∑ k ∈ Finset.range r_i, (k + 1) := h_sum_reindex
    _ = r_i * (r_i + 1) / 2 := h_sum_compute

/-- Sum of (m+2-j) over nonzero positions in row i equals triangular number -/
lemma row_weight_sum_eq {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (i : Fin (m + 2)) :
    let r_i := (univ.filter (fun j : Fin (m + 2) => A i j ≠ 0)).card
    ∑ j ∈ univ.filter (fun j : Fin (m + 2) => A i j ≠ 0), (m + 2 - (j : ℕ)) =
    r_i * (r_i + 1) / 2 := by
  set S := univ.filter (fun j : Fin (m + 2) => A i j ≠ 0) with hS_def
  intro r_i
  by_cases hS_empty : S.card = 0
  ·
    have hS_eq_empty : S = ∅ := Finset.card_eq_zero.mp hS_empty
    have hr_i_zero : r_i = 0 := hS_empty
    simp only [hS_eq_empty, Finset.sum_empty, hr_i_zero, Nat.zero_mul, Nat.zero_div]
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS_empty)
  obtain ⟨j0, hj0_mem, hj0_min⟩ := S.exists_min_image id hS_nonempty
  have hj0_nonzero : A i j0 ≠ 0 := (Finset.mem_filter.mp hj0_mem).2
  have hj0_pos : A i j0 > 0 := Nat.pos_of_ne_zero hj0_nonzero
  have h_left_zero : ∀ j' : Fin (m + 2), j' < j0 → A i j' = 0 := by
    intro j' hj'
    by_contra h_nonzero
    have hj'_mem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j', h_nonzero⟩
    have := hj0_min j' hj'_mem
    simp at this
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hj' this)
  have h_pos_right : ∀ j : Fin (m + 2), j0 ≤ j → A i j > 0 := fun j hj => pos_of_pos_left hc hj0_pos hj
  have hS_char : S = univ.filter (fun j => j0 ≤ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS_def]
    constructor
    · intro h_nonzero
      by_contra h_lt
      push_neg at h_lt
      have := h_left_zero j h_lt
      exact h_nonzero this
    · intro hj0_le
      have := h_pos_right j hj0_le
      omega
  have hj0_bound : (j0 : ℕ) ≤ m + 1 := Fin.is_le j0
  have hS_card : S.card = m + 2 - (j0 : ℕ) := by
    rw [hS_char]
    have heq : univ.filter (fun j : Fin (m + 2) => j0 ≤ j) = Finset.Icc j0 (Fin.last (m + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_last, and_true]
    rw [heq, Fin.card_Icc, Fin.last, Fin.val_mk]
  have hr_i : r_i = m + 2 - (j0 : ℕ) := hS_card
  have h_sum_reindex : ∑ j ∈ S, (m + 2 - (j : ℕ)) = ∑ k ∈ Finset.range r_i, (k + 1) := by
    rw [hS_char, hr_i]
    refine Finset.sum_bij' (fun (j : Fin (m + 2)) _ => m + 1 - (j : ℕ))
                           (fun (k : ℕ) (hk : k ∈ Finset.range (m + 2 - (j0 : ℕ))) =>
                             (⟨m + 1 - k, by simp only [Finset.mem_range] at hk; omega⟩ : Fin (m + 2)))
                           ?_ ?_ ?_ ?_ ?_
    ·
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_range]
      have hj_bound := Fin.is_le j
      omega
    ·
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_mk]
      omega
    ·
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      apply Fin.ext
      simp only [Fin.val_mk]
      have hj_bound := Fin.is_le j
      omega
    ·
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Fin.val_mk]
      omega
    ·
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj_bound : (j : ℕ) ≤ m + 1 := Fin.is_le j
      have h1 : m + 2 - (j : ℕ) = (m + 1 - (j : ℕ)) + 1 := by omega
      rw [h1]
  have h_sum_compute : ∑ k ∈ Finset.range r_i, (k + 1) = r_i * (r_i + 1) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [Finset.sum_range_id]
    cases hr : r_i with
    | zero => rfl
    | succ n =>
      have hdiv2 : 2 ∣ n * (n + 1) := by
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (n + 1), by rw [hk]; ring⟩
        · exact ⟨(k + 1) * n, by rw [hk]; ring⟩
      have key : n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
        have h1 : n * (n + 1) + 2 * (n + 1) = (n + 2) * (n + 1) := by ring
        have h2 : 2 ∣ (n + 2) * (n + 1) := by
          rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          ·
            exact ⟨k * (n + 2), by rw [hk]; ring⟩
          ·
            have hn : n = 2 * k := by omega
            exact ⟨(k + 1) * (n + 1), by rw [hn]; ring⟩
        have h3 : n * (n + 1) / 2 + (n + 1) = (n * (n + 1) + 2 * (n + 1)) / 2 := by
          have := Nat.div_add_mod (n * (n + 1)) 2
          have hmod : n * (n + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv2
          have hdiv_eq : n * (n + 1) / 2 * 2 = n * (n + 1) := by omega
          omega
        rw [h3, h1]
        conv_rhs => rw [mul_comm]
      have h_comm : n * (n + 1) = (n + 1) * n := by ring
      rw [h_comm] at key
      exact key
  rw [h_sum_reindex, h_sum_compute]

/-- Bound B1: S ≤ Σ_{P} (m + 2 - i) -/
lemma bound_B1 {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1) :
    let P := (univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => A p.1 p.2 ≠ 0)
    ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j ≤
    ∑ p ∈ P, (m + 2 - (p.1 : ℕ)) := by
  intro P
  rw [Finset.sum_comm]
  have h_rhs_rearrange : ∑ p ∈ P, (m + 2 - (p.1 : ℕ)) =
      ∑ j : Fin (m + 2), ∑ i ∈ univ.filter (fun i : Fin (m + 2) => A i j ≠ 0), (m + 2 - (i : ℕ)) := by
    have h1 : ∑ p ∈ P, (m + 2 - (p.1 : ℕ)) =
        ∑ j : Fin (m + 2), ∑ p ∈ P.filter (fun p => p.2 = j), (m + 2 - (p.1 : ℕ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := Prod.snd)]
      intro p _; exact Finset.mem_univ _
    rw [h1]
    congr 1
    ext j
    apply Finset.sum_bij' (fun (p : Fin (m + 2) × Fin (m + 2)) _ => p.1) (fun i _ => (i, j))
    ·
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨hP, hpj⟩ := hp
      rw [Finset.mem_filter] at hP
      rw [← hpj]; exact hP.2
    ·
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi⟩
      · trivial
    ·
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      ext <;> simp [hp.2]
    · intro i _; rfl
    · intro p _; rfl
  rw [h_rhs_rearrange]
  apply Finset.sum_le_sum
  intro j _
  set t_j := (univ.filter (fun i : Fin (m + 2) => A i j ≠ 0)).card with ht_j_def
  have h_col_bound := col_sum_bound ha hb hc j
  have h_col_weight := col_weight_sum_eq hb j
  calc ∑ i : Fin (m + 2), A i j
      ≤ t_j * (t_j + 1) / 2 := h_col_bound
    _ = ∑ i ∈ univ.filter (fun i : Fin (m + 2) => A i j ≠ 0), (m + 2 - (i : ℕ)) := h_col_weight.symm

/-- Bound B2: S ≤ Σ_{P} (m + 2 - j) -/
lemma bound_B2 {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1) :
    let P := (univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => A p.1 p.2 ≠ 0)
    ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j ≤
    ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) := by
  intro P
  have h_rhs_rearrange : ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) =
      ∑ i : Fin (m + 2), ∑ j ∈ univ.filter (fun j : Fin (m + 2) => A i j ≠ 0), (m + 2 - (j : ℕ)) := by
    have h1 : ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) =
        ∑ i : Fin (m + 2), ∑ p ∈ P.filter (fun p => p.1 = i), (m + 2 - (p.2 : ℕ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := Prod.fst)]
      intro p _; exact Finset.mem_univ _
    rw [h1]
    congr 1
    ext i
    apply Finset.sum_bij' (fun (p : Fin (m + 2) × Fin (m + 2)) _ => p.2) (fun j _ => (i, j))
    ·
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨hP, hpi⟩ := hp
      rw [Finset.mem_filter] at hP
      rw [← hpi]; exact hP.2
    ·
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj⟩
      · trivial
    ·
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      ext <;> simp [hp.2]
    · intro j _; rfl
    · intro p _; rfl
  rw [h_rhs_rearrange]
  apply Finset.sum_le_sum
  intro i _
  set r_i := (univ.filter (fun j : Fin (m + 2) => A i j ≠ 0)).card with hr_i_def
  have h_row_bound := row_sum_bound ha hb hc i
  have h_row_weight := row_weight_sum_eq hc i
  calc ∑ j : Fin (m + 2), A i j
      ≤ r_i * (r_i + 1) / 2 := h_row_bound
    _ = ∑ j ∈ univ.filter (fun j : Fin (m + 2) => A i j ≠ 0), (m + 2 - (j : ℕ)) := h_row_weight.symm

/-- Bound B3: S ≤ Σ_{P} (i + j - m) -/
lemma bound_B3 {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ}
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1) :
    let P := (univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => A p.1 p.2 ≠ 0)
    ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j ≤
    ∑ p ∈ P, ((p.1 : ℕ) + (p.2 : ℕ) - m) := by
  intro P
  have h_sum_product : ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j =
      ∑ p ∈ univ ×ˢ univ, A p.1 p.2 := by
    rw [Finset.sum_product']
  rw [h_sum_product, Finset.univ_product_univ]
  have h_sum_eq : ∑ p : Fin (m + 2) × Fin (m + 2), A p.1 p.2 = ∑ p ∈ P, A p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun p => A p.1 p.2 ≠ 0)]
    simp only [not_not]
    have h_zero : ∑ p ∈ univ.filter (fun p : Fin (m + 2) × Fin (m + 2) => A p.1 p.2 = 0), A p.1 p.2 = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    simp only [h_zero, add_zero]
    rfl
  rw [h_sum_eq]
  apply Finset.sum_le_sum
  intro p hp
  have h_nonzero : A p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
  have h_pos : A p.1 p.2 > 0 := Nat.pos_of_ne_zero h_nonzero
  exact entry_le_dist_from_zero ha hb hc p.1 p.2 h_pos

/-- The three weights sum to m + 4 for any position (i, j) with i + j > m -/
lemma weight_sum_eq {m : ℕ} (i j : Fin (m + 2)) (h : (i : ℕ) + (j : ℕ) > m) :
    (m + 2 - (i : ℕ)) + (m + 2 - (j : ℕ)) + ((i : ℕ) + (j : ℕ) - m) = m + 4 := by
  have hi : (i : ℕ) ≤ m + 1 := Fin.is_le i
  have hj : (j : ℕ) ≤ m + 1 := Fin.is_le j
  omega

/--
For $n \geq 2$, let $A = [a_{i,j}]_{i,j=1}^n$ be an $n$-by-$n$ matrix of nonnegative integers such that:
(a) $a_{i,j} = 0$ when $i + j \leq n$;
(b) $a_{i+1,j} \in \{a_{i,j}, a_{i,j} + 1\}$ when $1 \leq i \leq n-1$ and $1 \leq j \leq n$; and
(c) $a_{i,j+1} \in \{a_{i,j}, a_{i,j} + 1\}$ when $1 \leq i \leq n$ and $1 \leq j \leq n-1$.

Let $S$ be the sum of the entries of $A$, and let $N$ be the number of nonzero entries of $A$.
Prove that $S \leq \frac{(n+2)N}{3}$.

Note: We parameterize by $m$ where $n = m + 2$, so $m \geq 0$ and the matrix is $(m+2) \times (m+2)$.
With 0-indexing (indices $0, \ldots, m+1$), the conditions become:
(a) $a_{i,j} = 0$ when $i + j \leq m$ (since original $i + j \leq n$ with 1-indexing becomes $(i'+1) + (j'+1) \leq m+2$)
(b) $a_{i+1,j} \in \{a_{i,j}, a_{i,j}+1\}$ when $i \leq m$
(c) $a_{i,j+1} \in \{a_{i,j}, a_{i,j}+1\}$ when $j \leq m$
-/
theorem putnam_2025_b4
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (S : ℕ)
    (hS : S = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j)
    (N : ℕ)
    (hN : N = #{p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0}) :
    3 * S ≤ (m + 4) * N := by
  /-
  Proof strategy:
  1. Use three bounds: B1, B2, B3 (from helper lemmas)
  2. Add them: 3S ≤ Σ_P [(m+2-i) + (m+2-j) + (i+j-m)]
  3. Use algebraic identity: (m+2-i) + (m+2-j) + (i+j-m) = m+4
  4. Conclude: 3S ≤ (m+4) * |P| = (m+4) * N
  -/
  let P := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => A p.1 p.2 ≠ 0)
  have hN' : N = P.card := hN
  have hB1 : ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j ≤
      ∑ p ∈ P, (m + 2 - (p.1 : ℕ)) := bound_B1 ha hb hc
  have hB2 : ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j ≤
      ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) := bound_B2 ha hb hc
  have hB3 : ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j ≤
      ∑ p ∈ P, ((p.1 : ℕ) + (p.2 : ℕ) - m) := bound_B3 ha hb hc
  rw [hS]
  have h_add : 3 * ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j ≤
      ∑ p ∈ P, (m + 2 - (p.1 : ℕ)) +
      ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) +
      ∑ p ∈ P, ((p.1 : ℕ) + (p.2 : ℕ) - m) := by omega
  have h_combine : ∑ p ∈ P, (m + 2 - (p.1 : ℕ)) +
      ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) +
      ∑ p ∈ P, ((p.1 : ℕ) + (p.2 : ℕ) - m) =
      ∑ p ∈ P, ((m + 2 - (p.1 : ℕ)) + (m + 2 - (p.2 : ℕ)) + ((p.1 : ℕ) + (p.2 : ℕ) - m)) := by
    simp only [← Finset.sum_add_distrib]
  have h_weights : ∀ p ∈ P, (m + 2 - (p.1 : ℕ)) + (m + 2 - (p.2 : ℕ)) + ((p.1 : ℕ) + (p.2 : ℕ) - m) = m + 4 := by
    intro p hp
    have h_nonzero : A p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    have h_gt_m : (p.1 : ℕ) + (p.2 : ℕ) > m := by
      by_contra h_le
      push_neg at h_le
      exact h_nonzero (ha p.1 p.2 h_le)
    exact weight_sum_eq p.1 p.2 h_gt_m
  have h_sum_eq : ∑ p ∈ P, ((m + 2 - (p.1 : ℕ)) + (m + 2 - (p.2 : ℕ)) + ((p.1 : ℕ) + (p.2 : ℕ) - m)) =
      (m + 4) * P.card := by
    rw [Finset.sum_congr rfl h_weights]
    simp [Finset.sum_const, smul_eq_mul, mul_comm]
  calc 3 * ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j
      ≤ ∑ p ∈ P, (m + 2 - (p.1 : ℕ)) +
        ∑ p ∈ P, (m + 2 - (p.2 : ℕ)) +
        ∑ p ∈ P, ((p.1 : ℕ) + (p.2 : ℕ) - m) := h_add
    _ = ∑ p ∈ P, ((m + 2 - (p.1 : ℕ)) + (m + 2 - (p.2 : ℕ)) + ((p.1 : ℕ) + (p.2 : ℕ) - m)) := h_combine
    _ = (m + 4) * P.card := h_sum_eq
    _ = (m + 4) * N := by rw [hN']
