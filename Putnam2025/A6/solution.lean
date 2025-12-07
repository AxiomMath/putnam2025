import Mathlib

abbrev b : ℕ → ℤ
| 0 => 0
| n + 1 => 2 * (b n) ^ 2 + b n + 1

/-- u_n = 2 * b_n satisfies the recurrence u_{n+1} = u_n^2 + u_n + 2 -/
def u (n : ℕ) : ℤ := 2 * b n

/-- P_n = ∏_{j < n} (2 * u_j + 1) is the derivative of the n-fold composition of f at 0 -/
def P (n : ℕ) : ℤ := ∏ j ∈ Finset.range n, (2 * u j + 1)

/-- The key congruence: u_{n+j} ≡ u_j (mod u_n) for all j.
    Proof by induction on j:
    - Base: u_n ≡ u_0 = 0 (mod u_n) ✓
    - Step: If u_{n+j} ≡ u_j (mod u_n), then
      u_{n+j+1} = u_{n+j}^2 + u_{n+j} + 2 ≡ u_j^2 + u_j + 2 = u_{j+1} (mod u_n).
    This is the foundation for showing Q_n ≡ P_n (mod 2*u_n). -/
lemma u_mod_u (n j : ℕ) : (u n : ℤ) ∣ u (n + j) - u j := by
  have h_recurrence : ∀ (m : ℕ), u (m + 1) = u m ^ 2 + u m + 2 := by
    intro m
    simp only [u]
    simp [b, pow_two]
    ring_nf
  induction j with
  | zero => simp [u]
  | succ k ih =>
    have h₁ : u (n + k.succ) - u k.succ = (u (n + k) - u k) * (u (n + k) + u k + 1) := by
      have h₂ := h_recurrence (n + k)
      have h₃ := h_recurrence k
      have h₄ : u (n + k.succ) = u (n + k + 1) := by simp [Nat.add_assoc, Nat.succ_eq_add_one]
      have h₅ : u k.succ = u (k + 1) := by simp [Nat.succ_eq_add_one]
      rw [h₄, h₅]
      have h₆ : u (n + k + 1) = u (n + k) ^ 2 + u (n + k) + 2 := by
        have h₇ := h_recurrence (n + k)
        simp [Nat.add_assoc] at h₇ ⊢
        linarith
      have h₇ : u (k + 1) = u k ^ 2 + u k + 2 := by
        have h₈ := h_recurrence k
        simp [Nat.add_assoc] at h₈ ⊢
        linarith
      rw [h₆, h₇]
      ring_nf
    have h₂ : (u n : ℤ) ∣ (u (n + k) - u k : ℤ) := ih
    have h₃ : (u n : ℤ) ∣ (u (n + k) - u k : ℤ) * (u (n + k) + u k + 1 : ℤ) :=
      dvd_mul_of_dvd_left h₂ _
    rw [h₁]
    exact h₃

/-- Stronger congruence: u_{n+j} ≡ u_j + u_n * P_j (mod u_n^2).
    This follows from Taylor expansion: f^j(x) = u_j + P_j * x + O(x^2).
    Evaluating at x = u_n: f^j(u_n) = u_{n+j} ≡ u_j + P_j * u_n (mod u_n^2).
    Proof by induction on j, using the chain rule for derivatives. -/
lemma u_taylor_congr (n j : ℕ) : (u n)^2 ∣ u (n + j) - u j - u n * P j := by
  have h_base : (u n)^2 ∣ u (n + 0) - u 0 - u n * P 0 := by
    have h₁ : u (n + 0) = u n := by simp [add_zero]
    have h₂ : u 0 = 0 := by simp [u, b]
    have h₃ : P 0 = 1 := by simp [P]
    have h₄ : u (n + 0) - u 0 - u n * P 0 = 0 := by rw [h₁, h₂, h₃]; ring_nf
    rw [h₄]; use 0; ring_nf
  have h_inductive_step : ∀ (m : ℕ), (u n)^2 ∣ u (n + m) - u m - u n * P m → (u n)^2 ∣ u (n + (m + 1)) - u (m + 1) - u n * P (m + 1) := by
    intro m ih
    have h₁ : u (n + (m + 1)) = (u (n + m))^2 + u (n + m) + 2 := by
      have h₁₁ : ∀ (k : ℕ), u (k + 1) = (u k)^2 + u k + 2 := by intro k; simp [u, b, pow_two]; ring_nf
      have h₁₂ : u (n + (m + 1)) = u ((n + m) + 1) := by ring_nf
      rw [h₁₂]; have h₁₃ := h₁₁ (n + m); ring_nf at h₁₃ ⊢; linarith
    have h₂ : u (m + 1) = (u m)^2 + u m + 2 := by
      have h₂₁ : ∀ (k : ℕ), u (k + 1) = (u k)^2 + u k + 2 := by intro k; simp [u, b, pow_two]; ring_nf
      have h₂₂ := h₂₁ m; ring_nf at h₂₂ ⊢; linarith
    have h₃ : P (m + 1) = P m * (2 * u m + 1) := by simp [P, Finset.prod_range_succ]
    obtain ⟨k, hk⟩ := ih
    have h₄ : u (n + m) = u m + u n * P m + k * (u n)^2 := by linarith
    have h₅ : u (n + (m + 1)) - u (m + 1) - u n * P (m + 1) = (u n)^2 * ((P m)^2 + 2 * u m * k + 2 * P m * k * u n + k^2 * (u n)^2 + k) := by
      rw [h₁, h₂, h₃]; have h₅₁ : u (n + m) = u m + u n * P m + k * (u n)^2 := h₄; rw [h₅₁]; ring_nf
    have h₆ : (u n)^2 ∣ u (n + (m + 1)) - u (m + 1) - u n * P (m + 1) := by
      rw [h₅]; use ((P m)^2 + 2 * u m * k + 2 * P m * k * u n + k^2 * (u n)^2 + k)
    exact h₆
  have h_main : (u n)^2 ∣ u (n + j) - u j - u n * P j := by
    have h₁ : ∀ (m : ℕ), (u n)^2 ∣ u (n + m) - u m - u n * P m := by
      intro m; induction m with
      | zero => exact h_base
      | succ m ih => exact h_inductive_step m ih
    exact h₁ j
  exact h_main

/-- For any n, P_n is odd (since each factor 2*u_j + 1 is odd, and a product of odds is odd).
    This ensures P_n ± 1 is even and nonzero, giving finite 2-adic multiplicity. -/
lemma P_odd (n : ℕ) : Odd (P n) := by
  unfold P
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    apply Odd.mul ih
    exact ⟨u k, by ring⟩

/-- Product splitting: P_{n+m} = P_n * Q where Q = ∏_{j=n}^{n+m-1} (2*u_j + 1).
    This follows from Finset.prod_range_add. -/
lemma P_split (n m : ℕ) :
    P (n + m) = P n * ∏ j ∈ Finset.range m, (2 * u (n + j) + 1) := by
  have h1 : P (n + m) = ∏ j ∈ Finset.range (n + m), (2 * u j + 1) := by rw [P]
  have h2 : ∏ j ∈ Finset.range (n + m), (2 * u j + 1) = (∏ j ∈ Finset.range n, (2 * u j + 1)) * (∏ j ∈ Finset.range m, (2 * u (j + n) + 1)) := by
    rw [Finset.prod_range_add]
    simp [add_comm, add_assoc, add_left_comm]
  have h3 : (∏ j ∈ Finset.range n, (2 * u j + 1)) = P n := by rw [P]
  have h4 : (∏ j ∈ Finset.range m, (2 * u (j + n) + 1)) = ∏ j ∈ Finset.range m, (2 * u (n + j) + 1) := by
    apply Finset.prod_congr rfl
    intro j _
    have h : j + n = n + j := by ring
    rw [h]
  calc
    P (n + m) = ∏ j ∈ Finset.range (n + m), (2 * u j + 1) := h1
    _ = (∏ j ∈ Finset.range n, (2 * u j + 1)) * (∏ j ∈ Finset.range m, (2 * u (j + n) + 1)) := by rw [h2]
    _ = (∏ j ∈ Finset.range n, (2 * u j + 1)) * (∏ j ∈ Finset.range m, (2 * u (n + j) + 1)) := by rw [h4]
    _ = P n * ∏ j ∈ Finset.range m, (2 * u (n + j) + 1) := by rw [h3]

/-- Product congruence lemma: if each factor is congruent mod M, then products are congruent.
    Specifically, if M | (a_j - b_j) for all j, then M | ∏ a_j - ∏ b_j. -/
lemma prod_congr_mod (M : ℤ) (n : ℕ) (a b : ℕ → ℤ)
    (h : ∀ j < n, M ∣ a j - b j) :
    M ∣ (∏ j ∈ Finset.range n, a j) - (∏ j ∈ Finset.range n, b j) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    set A := ∏ j ∈ Finset.range k, a j with hA
    set B := ∏ j ∈ Finset.range k, b j with hB
    have hdiff : A * a k - B * b k = (A - B) * a k + B * (a k - b k) := by ring
    rw [hdiff]
    apply dvd_add
    · have hih : M ∣ A - B := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      exact dvd_mul_of_dvd_left hih (a k)
    · have hk : M ∣ a k - b k := h k (Nat.lt_succ_self k)
      exact dvd_mul_of_dvd_right hk B

/-- The key algebraic identity for P-doubling: P_{2n} = P_n * (P_n + 2*u_n*Δ) for some integer Δ.
    Proof: Let Q_n = ∏_{j=n}^{2n-1} (2*u_j + 1). Then P_{2n} = P_n * Q_n.
    Since u_{n+j} ≡ u_j (mod u_n), we have 2*u_{n+j} + 1 ≡ 2*u_j + 1 (mod 2*u_n).
    Thus Q_n ≡ P_n (mod 2*u_n), so Q_n = P_n + 2*u_n*Δ for some integer Δ. -/
lemma P_doubling (n : ℕ) : ∃ Δ : ℤ, P (2 * n) = P n * (P n + 2 * u n * Δ) := by
  have h_split : P (2 * n) = P n * ∏ j ∈ Finset.range n, (2 * u (n + j) + 1) := by
    have h := P_split n n
    have hn : n + n = 2 * n := by ring
    rw [hn] at h
    exact h
  set Q := ∏ j ∈ Finset.range n, (2 * u (n + j) + 1) with hQ_def
  have h_factor_congr : ∀ j, (2 * u n : ℤ) ∣ (2 * u (n + j) + 1) - (2 * u j + 1) := by
    intro j
    have h := u_mod_u n j
    have heq : (2 * u (n + j) + 1) - (2 * u j + 1) = 2 * (u (n + j) - u j) := by ring
    rw [heq]
    obtain ⟨c, hc⟩ := h
    use c
    linarith
  have h_prod_congr : (2 * u n : ℤ) ∣ Q - P n := by
    unfold Q
    have hP : P n = ∏ j ∈ Finset.range n, (2 * u j + 1) := rfl
    rw [hP]
    apply prod_congr_mod
    intro j _
    exact h_factor_congr j
  obtain ⟨Δ, hΔ⟩ := h_prod_congr
  use Δ
  rw [h_split]
  congr 1
  linarith

/-- The Taylor expansion formula: u_{2n} = u_n + P_n * u_n + u_n^2 * K for some integer K.
    Equivalently: u_{2n} - 2*u_n = u_n * (P_n - 1) + u_n^2 * K.
    This follows from u_taylor_congr with j = n:
    u_{2n} - u_n - u_n * P_n ≡ 0 (mod u_n^2).
    The specific K depends on higher derivatives of f^n but we only need its existence. -/
lemma taylor_formula (n : ℕ) :
    ∃ K : ℤ, u (2 * n) - 2 * u n = u n * (P n - 1) + (u n)^2 * K := by
  have h := u_taylor_congr n n
  have hn : n + n = 2 * n := by ring
  rw [hn] at h
  obtain ⟨K, hK⟩ := h
  use K
  linarith

/-- Rearranged form of taylor_formula for val_u_doubling -/
lemma taylor_formula_alt (n : ℕ) :
    ∃ K : ℤ, u (2 * n) = u n * (1 + P n) + (u n)^2 * K := by
  obtain ⟨K, hK⟩ := taylor_formula n
  use K
  linarith

/-- Property 1 base case: v_2(u_2) = v_2(8) = 3 = 1 + 2. -/
lemma val_u_two : emultiplicity 2 (u 2) = 3 := by
  have hu2 : u 2 = 8 := by decide
  rw [hu2]
  have h8 : (8 : ℤ) = ∏ _ ∈ Finset.range 3, (2 : ℤ) := by norm_num
  rw [h8]
  rw [Finset.emultiplicity_prod Int.prime_two]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hfin : FiniteMultiplicity (2 : ℤ) 2 :=
    FiniteMultiplicity.of_prime_left Int.prime_two (by norm_num : (2 : ℤ) ≠ 0)
  rw [FiniteMultiplicity.emultiplicity_self hfin]
  norm_num

/-- P 2 = 5 -/
lemma P_two_eq : P 2 = 5 := by
  unfold P u b
  rfl

/-- P 2 - 1 = 4 -/
lemma P_two_sub_one_eq : P 2 - 1 = 4 := by
  rw [P_two_eq]
  rfl

/-- emultiplicity 2 4 = 2 -/
lemma emult_two_four : emultiplicity (2 : ℤ) 4 = 2 := by
  have h1 : (2 : ℤ) ^ 2 ∣ 4 := by norm_num
  have h2 : ¬ (2 : ℤ) ^ 3 ∣ 4 := by norm_num
  rw [emultiplicity_eq_of_dvd_of_not_dvd h1 h2]
  rfl

/-- Property 2 base case: v_2(P_2 - 1) = v_2(5 - 1) = v_2(4) = 2 = 1 + 1. -/
lemma val_P_two_sub_one : emultiplicity 2 (P 2 - 1) = 2 := by
  rw [P_two_sub_one_eq]
  exact emult_two_four

/-- Property 3 base case: v_2(P_2 + 1) = v_2(5 + 1) = v_2(6) = 1. -/
lemma val_P_two_add_one : emultiplicity 2 (P 2 + 1) = 1 := by
  have h : P 2 + 1 = 6 := by simp [P, Finset.prod_range_succ, u, b]
  rw [h]
  rw [show (1 : ℕ∞) = (1 : ℕ) from rfl]
  apply emultiplicity_eq_of_dvd_of_not_dvd
  · decide
  · decide

/-- v_2(P_n) = 0 since P_n is odd -/
lemma emult_P_eq_zero (n : ℕ) : emultiplicity 2 (P n) = 0 := by
  have hodd := P_odd n
  rw [emultiplicity_eq_zero]
  intro ⟨c, hc⟩
  have hodd' : Odd (P n) := hodd
  rw [hc] at hodd'
  have heven : Even ((2 : ℤ) * c) := ⟨c, by ring⟩
  have hnodd := Int.not_odd_iff_even.mpr heven
  exact hnodd hodd'

/-- Property 2 inductive step: Given the three properties for k, derive v_2(P_{2n} - 1) = k + 2.

    Proof: By P_doubling, P_{2n} = P_n * (P_n + 2*u_n*Δ) = P_n^2 + 2*u_n*Δ*P_n.
    Thus P_{2n} - 1 = (P_n^2 - 1) + 2*u_n*Δ*P_n = (P_n - 1)(P_n + 1) + 2*u_n*Δ*P_n.

    First term: v_2((P_n - 1)(P_n + 1)) = v_2(P_n - 1) + v_2(P_n + 1) = (k+1) + 1 = k+2.
    Second term: v_2(2*u_n*Δ*P_n) ≥ 1 + v_2(u_n) + 0 = 1 + (k+2) = k+3.
    (P_n is odd so v_2(P_n) = 0.)

    Since k+3 > k+2, the valuation of the sum is min = k+2. -/
lemma val_P_doubling_sub_one (k : ℕ) (_hk : 1 ≤ k) (n : ℕ) (_hn : n = 2^k)
    (h1 : emultiplicity 2 (u n) = k + 2)
    (h2 : emultiplicity 2 (P n - 1) = k + 1)
    (h3 : emultiplicity 2 (P n + 1) = 1)
    (h_alg : ∃ Δ : ℤ, P (2 * n) = P n * (P n + 2 * u n * Δ)) :
    emultiplicity 2 (P (2 * n) - 1) = k + 2 := by
  obtain ⟨Δ, hΔ⟩ := h_alg
  have hp2 : Prime (2 : ℤ) := Int.prime_two
  have hval_first : emultiplicity 2 ((P n - 1) * (P n + 1)) = k + 2 := by
    rw [emultiplicity_mul hp2, h2, h3]
    norm_cast
  by_cases hΔ0 : Δ = 0
  · simp only [hΔ0, mul_zero, add_zero] at hΔ
    have hP2n : P (2 * n) - 1 = P n * P n - 1 := by rw [hΔ]
    have heq : P n * P n - 1 = (P n - 1) * (P n + 1) := by ring
    rw [hP2n, heq]
    exact hval_first
  · have heq : P (2 * n) - 1 = (P n - 1) * (P n + 1) + 2 * u n * Δ * P n := by
      rw [hΔ]; ring
    have hP_odd : emultiplicity 2 (P n) = 0 := emult_P_eq_zero n
    have hval_2un : emultiplicity 2 (2 * u n) = k + 3 := by
      rw [emultiplicity_mul hp2]
      have h2val : emultiplicity 2 (2 : ℤ) = 1 := by
        have hfin : FiniteMultiplicity (2 : ℤ) 2 :=
          FiniteMultiplicity.of_prime_left Int.prime_two (by norm_num : (2 : ℤ) ≠ 0)
        rw [FiniteMultiplicity.emultiplicity_self hfin]
      rw [h2val, h1]
      norm_cast
      ring
    have hval_second_ge : emultiplicity 2 (2 * u n * Δ * P n) ≥ k + 3 := by
      have h2unΔ : 2 * u n * Δ * P n = (2 * u n) * (Δ * P n) := by ring
      rw [h2unΔ, emultiplicity_mul hp2, hval_2un]
      have hge : emultiplicity 2 (Δ * P n) ≥ 0 := bot_le
      have hadd : (k : ℕ∞) + 3 + emultiplicity 2 (Δ * P n) ≥ (k : ℕ∞) + 3 + 0 := by
        apply add_le_add_left hge
      simp only [add_zero] at hadd
      exact hadd
    have hineq : (k : ℕ∞) + 2 < (k : ℕ∞) + 3 := by
      have h1' : (k : ℕ∞) + 2 = ↑(k + 2) := by norm_cast
      have h2' : (k : ℕ∞) + 3 = ↑(k + 3) := by norm_cast
      rw [h1', h2']
      norm_cast
      omega
    have hlt : emultiplicity 2 ((P n - 1) * (P n + 1)) < emultiplicity 2 (2 * u n * Δ * P n) := by
      calc emultiplicity 2 ((P n - 1) * (P n + 1))
          = k + 2 := hval_first
        _ < k + 3 := hineq
        _ ≤ emultiplicity 2 (2 * u n * Δ * P n) := hval_second_ge
    rw [heq, add_comm]
    rw [emultiplicity_add_of_gt hlt]
    exact hval_first

/-- Property 3 inductive step: If v_2(P_{2n} - 1) = k + 2 ≥ 3 (since k ≥ 1), then v_2(P_{2n} + 1) = 1.

    Proof: Since k + 2 ≥ 3, we have 8 | (P_{2n} - 1), so P_{2n} ≡ 1 (mod 8).
    Thus P_{2n} + 1 ≡ 2 (mod 8), so v_2(P_{2n} + 1) = 1. -/
lemma val_P_doubling_add_one (k : ℕ) (_hk : 1 ≤ k) (n : ℕ) (_hn : n = 2^k)
    (h : emultiplicity 2 (P (2 * n) - 1) = k + 2) :
    emultiplicity 2 (P (2 * n) + 1) = 1 := by
  have hk3 : 3 ≤ k + 2 := by omega
  have h8_dvd : (8 : ℤ) ∣ P (2 * n) - 1 := by
    have : (2 : ℤ) ^ 3 ∣ P (2 * n) - 1 := by
      apply pow_dvd_of_le_emultiplicity
      simp only [h]
      norm_cast
    simpa using this
  have h_mod8 : P (2 * n) + 1 ≡ 2 [ZMOD 8] := by
    have h1 : P (2 * n) ≡ 1 [ZMOD 8] := by
      have := Int.modEq_zero_iff_dvd.mpr h8_dvd
      calc P (2 * n) = P (2 * n) - 1 + 1 := by ring
        _ ≡ 0 + 1 [ZMOD 8] := Int.ModEq.add this (Int.ModEq.refl 1)
        _ = 1 := by ring
    calc P (2 * n) + 1 ≡ 1 + 1 [ZMOD 8] := Int.ModEq.add h1 (Int.ModEq.refl 1)
      _ = 2 := by ring
  have h2_dvd : (2 : ℤ) ∣ P (2 * n) + 1 := by
    have h_mod2 : P (2 * n) + 1 ≡ 2 [ZMOD 2] := Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 8) h_mod8
    have : P (2 * n) + 1 ≡ 0 [ZMOD 2] := by
      calc P (2 * n) + 1 ≡ 2 [ZMOD 2] := h_mod2
        _ ≡ 0 [ZMOD 2] := by decide
    exact Int.modEq_zero_iff_dvd.mp this
  have h4_ndvd : ¬(4 : ℤ) ∣ P (2 * n) + 1 := by
    intro h4
    have h0 : P (2 * n) + 1 ≡ 0 [ZMOD 4] := Int.modEq_zero_iff_dvd.mpr h4
    have h_mod4 : P (2 * n) + 1 ≡ 2 [ZMOD 4] := Int.ModEq.of_dvd (by norm_num : (4 : ℤ) ∣ 8) h_mod8
    have : (0 : ℤ) ≡ 2 [ZMOD 4] := h0.symm.trans h_mod4
    have : (4 : ℤ) ∣ 2 - 0 := Int.ModEq.dvd this
    simp at this
  rw [show (1 : ℕ∞) = ↑(1 : ℕ) by rfl]
  apply emultiplicity_eq_of_dvd_of_not_dvd
  · simpa using h2_dvd
  · simpa using h4_ndvd

/-- Property 1 inductive step: Given v_2(u_n) = k+2 and v_2(P_n + 1) = 1, derive v_2(u_{2n}) = k+3.

    Proof: By Taylor, u_{2n} = u_n + P_n * u_n + u_n^2 * K = u_n * (1 + P_n) + u_n^2 * K.

    First term: v_2(u_n * (1 + P_n)) = v_2(u_n) + v_2(P_n + 1) = (k+2) + 1 = k+3.
    Second term: v_2(u_n^2 * K) ≥ 2 * v_2(u_n) = 2(k+2) = 2k+4.

    Since 2k+4 > k+3 (for k ≥ 1), the valuation of the sum is k+3. -/
lemma val_u_doubling (k : ℕ) (_hk : 1 ≤ k) (n : ℕ) (_hn : n = 2^k)
    (h1 : emultiplicity 2 (u n) = k + 2)
    (h3 : emultiplicity 2 (P n + 1) = 1)
    (h_taylor : ∃ K : ℤ, u (2 * n) = u n * (1 + P n) + (u n)^2 * K) :
    emultiplicity 2 (u (2 * n)) = k + 3 := by
  obtain ⟨K, hK⟩ := h_taylor
  rw [hK]
  have hp2 : Prime (2 : ℤ) := Int.prime_two
  have h3' : emultiplicity 2 (1 + P n) = 1 := by rw [add_comm]; exact h3
  have hval_first : emultiplicity 2 (u n * (1 + P n)) = k + 3 := by
    rw [emultiplicity_mul hp2, h1, h3']
    norm_cast
  by_cases hK0 : K = 0
  · simp [hK0, hval_first]
  · have hval_sq : emultiplicity 2 ((u n)^2) = 2 * (k + 2) := by
      rw [emultiplicity_pow hp2, h1]
      ring
    have hval_second_ge : emultiplicity 2 ((u n)^2 * K) ≥ 2 * (k + 2) := by
      calc emultiplicity 2 ((u n)^2 * K)
          = emultiplicity 2 ((u n)^2) + emultiplicity 2 K := emultiplicity_mul hp2
        _ ≥ emultiplicity 2 ((u n)^2) + 0 := by
            apply add_le_add_left
            exact bot_le
        _ = 2 * (k + 2) := by simp [hval_sq]
    have hineq : (k : ℕ∞) + 3 < 2 * ((k : ℕ∞) + 2) := by
      have h1 : (2 : ℕ∞) * ((k : ℕ∞) + 2) = 2 * k + 4 := by ring
      rw [h1]
      have h2 : (k : ℕ∞) + 3 = ↑(k + 3) := by norm_cast
      have h3 : (2 : ℕ∞) * k + 4 = ↑(2 * k + 4) := by norm_cast
      rw [h2, h3]
      norm_cast
      omega
    have hlt : emultiplicity 2 (u n * (1 + P n)) < emultiplicity 2 ((u n)^2 * K) := by
      calc emultiplicity 2 (u n * (1 + P n))
          = k + 3 := hval_first
        _ < 2 * (k + 2) := hineq
        _ ≤ emultiplicity 2 ((u n)^2 * K) := hval_second_ge
    rw [add_comm]
    rw [emultiplicity_add_of_gt hlt]
    exact hval_first

/-- The three properties hold simultaneously for all k ≥ 1.
    For n_k = 2^k:
    (1) v_2(u_{n_k}) = k + 2
    (2) v_2(P_{n_k} - 1) = k + 1
    (3) v_2(P_{n_k} + 1) = 1

    Proof by strong induction on k:
    - Base case k = 1: val_u_two, val_P_two_sub_one, val_P_two_add_one.
    - Inductive step: Use val_P_doubling_sub_one, val_P_doubling_add_one, val_u_doubling
      with the algebraic identities P_doubling and taylor_formula. -/
lemma three_properties (k : ℕ) (hk : 1 ≤ k) :
    emultiplicity 2 (u (2^k)) = k + 2 ∧
    emultiplicity 2 (P (2^k) - 1) = k + 1 ∧
    emultiplicity 2 (P (2^k) + 1) = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => omega
    | 1 =>
      constructor
      · exact val_u_two
      · constructor
        · exact val_P_two_sub_one
        · exact val_P_two_add_one
    | k' + 2 =>
      have hkm1 : 1 ≤ k' + 1 := by omega
      have ihkm1 := ih (k' + 1) (by omega) hkm1
      obtain ⟨ih_u, ih_P_sub, ih_P_add⟩ := ihkm1
      have hpow : (2 : ℕ)^(k' + 2) = 2 * 2^(k' + 1) := by
        rw [pow_succ]
        ring
      constructor
      · have : emultiplicity 2 (u (2 * 2^(k' + 1))) = (k' + 1) + 3 := by
          apply val_u_doubling (k' + 1) hkm1 (2^(k' + 1)) rfl ih_u ih_P_add (taylor_formula_alt (2^(k' + 1)))
        rw [hpow]
        convert this using 1
      constructor
      · have : emultiplicity 2 (P (2 * 2^(k' + 1)) - 1) = (k' + 1) + 2 := by
          apply val_P_doubling_sub_one (k' + 1) hkm1 (2^(k' + 1)) rfl ih_u ih_P_sub ih_P_add (P_doubling (2^(k' + 1)))
        rw [hpow]
        convert this using 1
      · have hP_sub : emultiplicity 2 (P (2 * 2^(k' + 1)) - 1) = (k' + 1) + 2 := by
          apply val_P_doubling_sub_one (k' + 1) hkm1 (2^(k' + 1)) rfl ih_u ih_P_sub ih_P_add (P_doubling (2^(k' + 1)))
        have : emultiplicity 2 (P (2 * 2^(k' + 1)) + 1) = 1 := by
          apply val_P_doubling_add_one (k' + 1) hkm1 (2^(k' + 1)) rfl hP_sub
        rw [hpow]
        exact this

/-- 2^k ≥ 1 for all k. -/
lemma two_pow_pos (k : ℕ) : 1 ≤ 2^k := Nat.one_le_pow k 2 (by omega)

/-- emultiplicity 2 2 = 1. -/
lemma emultiplicity_two_two : emultiplicity (2 : ℤ) 2 = 1 := by
  have hp : Prime (2 : ℤ) := Int.prime_two
  have h := emultiplicity_pow_self (p := (2 : ℤ)) (by norm_num) (hp.not_unit)
  have h1 := h 1
  simp at h1
  exact h1

/-- u(2^{k+1}) - 2*u(2^k) = 2*(b(2^{k+1}) - 2*b(2^k)). -/
lemma u_diff_eq_two_mul_b_diff (k : ℕ) :
    u (2^(k+1)) - 2 * u (2^k) = 2 * (b (2^(k+1)) - 2 * b (2^k)) := by
  simp only [u]; ring

/-- The 2-adic valuation of u_{2n} - 2*u_n for n = 2^k is 2k + 3.

    Proof: By taylor_formula, u_{2n} - 2*u_n = u_n * (P_n - 1) + u_n^2 * K.

    First term: v_2(u_n * (P_n - 1)) = v_2(u_n) + v_2(P_n - 1) = (k+2) + (k+1) = 2k+3.
    Second term: v_2(u_n^2 * K) ≥ 2 * v_2(u_n) = 2(k+2) = 2k+4.

    Since 2k+4 > 2k+3, the valuation is 2k+3. -/
lemma val_u_diff (k : ℕ) (hk : 1 ≤ k) :
    emultiplicity 2 (u (2^(k+1)) - 2 * u (2^k)) = 2 * k + 3 := by
  have hn : 2^(k+1) = 2 * 2^k := by ring
  rw [hn]
  obtain ⟨K, hK⟩ := taylor_formula (2^k)
  rw [hK]
  have hp2 : Prime (2 : ℤ) := Int.prime_two
  have h_val_u : emultiplicity 2 (u (2^k)) = k + 2 := (three_properties k hk).1
  have h_val_P_sub : emultiplicity 2 (P (2^k) - 1) = k + 1 := (three_properties k hk).2.1
  have h_first : emultiplicity 2 (u (2^k) * (P (2^k) - 1)) = 2 * k + 3 := by
    rw [emultiplicity_mul hp2, h_val_u, h_val_P_sub]
    norm_cast
    ring
  by_cases hK0 : K = 0
  · simp only [hK0, mul_zero, add_zero]
    exact h_first
  · have h_val_sq : emultiplicity 2 ((u (2^k))^2) = 2 * (k + 2) := by
      rw [emultiplicity_pow hp2, h_val_u]
      ring
    have h_val_second_ge : emultiplicity 2 ((u (2^k))^2 * K) ≥ 2 * (k + 2) := by
      calc emultiplicity 2 ((u (2^k))^2 * K)
          = emultiplicity 2 ((u (2^k))^2) + emultiplicity 2 K := emultiplicity_mul hp2
        _ ≥ emultiplicity 2 ((u (2^k))^2) + 0 := by apply add_le_add_left; exact bot_le
        _ = 2 * (k + 2) := by simp [h_val_sq]
    have hineq : (2 : ℕ∞) * k + 3 < 2 * (k + 2) := by
      have h1 : (2 : ℕ∞) * (k + 2) = 2 * k + 4 := by ring
      rw [h1]
      norm_cast
      omega
    have hlt : emultiplicity 2 (u (2^k) * (P (2^k) - 1)) < emultiplicity 2 ((u (2^k))^2 * K) := by
      calc emultiplicity 2 (u (2^k) * (P (2^k) - 1))
          = 2 * k + 3 := h_first
        _ < 2 * (k + 2) := hineq
        _ ≤ emultiplicity 2 ((u (2^k))^2 * K) := h_val_second_ge
    rw [add_comm]
    rw [emultiplicity_add_of_gt hlt]
    exact h_first

/-- The expression b_{2^{k+1}} - 2*b_{2^k} is nonzero for k ≥ 1.
    This follows from val_u_diff: since v_2(...) = 2k+3 < ∞, the expression is nonzero. -/
lemma b_diff_ne_zero (k : ℕ) (_hk : 1 ≤ k) :
    b (2^(k+1)) - 2 * b (2^k) ≠ 0 := by
  have h_mod : ∀ (n : ℕ), 1 ≤ n → (b n) % 3 = 1 := by
    intro n hn
    induction' hn with n _ IH
    · norm_num [b]
    · simp_all [b, pow_two, Int.mul_emod, Int.add_emod]
  have h_b2k : (b (2 ^ k)) % 3 = 1 := h_mod (2 ^ k) (two_pow_pos k)
  have h_b2k1 : (b (2 ^ (k + 1))) % 3 = 1 := h_mod (2 ^ (k + 1)) (two_pow_pos (k + 1))
  have h_main : (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) % 3 = 2 := by
    have h₇ : (b (2 ^ (k + 1)) : ℤ) % 3 = 1 := by exact_mod_cast h_b2k1
    have h₈ : (b (2 ^ k) : ℤ) % 3 = 1 := by exact_mod_cast h_b2k
    have h₉ : (2 * (b (2 ^ k) : ℤ)) % 3 = 2 := by
      have h₁₀ : (2 * (b (2 ^ k) : ℤ)) % 3 = (2 * ((b (2 ^ k) : ℤ) % 3)) % 3 := by
        simp [Int.mul_emod, Int.emod_emod]
      rw [h₁₀, h₈]; norm_num
    have h₁₁ : (b (2 ^ (k + 1)) - 2 * b (2 ^ k) : ℤ) % 3 = ((b (2 ^ (k + 1)) : ℤ) % 3 - (2 * (b (2 ^ k) : ℤ)) % 3) % 3 := by
      simp [Int.sub_emod, Int.mul_emod]
    rw [h₁₁, h₇, h₉]; norm_num
  intro h
  omega

/-- v_2(b(2^{k+1}) - 2*b(2^k)) = 2k + 2. -/
lemma val_b_diff (k : ℕ) (hk : 1 ≤ k) :
    emultiplicity 2 (b (2^(k+1)) - 2 * b (2^k)) = 2 * k + 2 := by
  have h1 : u (2^(k+1)) - 2 * u (2^k) = 2 * (b (2^(k+1)) - 2 * b (2^k)) := u_diff_eq_two_mul_b_diff k
  have h2 : emultiplicity 2 (u (2^(k+1)) - 2 * u (2^k)) = 2 * k + 3 := val_u_diff k hk
  have hne : b (2^(k+1)) - 2 * b (2^k) ≠ 0 := b_diff_ne_zero k hk
  have hp2 : Prime (2 : ℤ) := Int.prime_two
  rw [h1] at h2
  rw [emultiplicity_mul hp2] at h2
  rw [emultiplicity_two_two] at h2
  have hne_top : emultiplicity 2 (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) ≠ ⊤ :=
    FiniteMultiplicity.emultiplicity_ne_top (FiniteMultiplicity.of_prime_left hp2 hne)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_top
  rw [← hm]
  have h2' : (1 : ℕ∞) + m = (2 : ℕ∞) * k + 3 := by rw [← hm] at h2; exact h2
  have h3 : (1 : ℕ∞) + m = (1 + m : ℕ) := by norm_cast
  have h4 : (2 : ℕ∞) * k + 3 = (2 * k + 3 : ℕ) := by norm_cast
  rw [h3, h4] at h2'
  have h5 : (1 + m : ℕ) = (2 * k + 3 : ℕ) := WithTop.coe_injective h2'
  have h6 : m = 2 * k + 2 := by omega
  simp [h6]

/-- The main divisibility: 2^{2k+2} divides b_{2^{k+1}} - 2*b_{2^k}.

    Proof: v_2(u_{2^{k+1}} - 2*u_{2^k}) = 2k+3 by val_u_diff.
    Since 2 * (b - 2b) = u - 2u, we have v_2(b - 2b) = (2k+3) - 1 = 2k+2.
    Thus 2^{2k+2} | (b_{2^{k+1}} - 2*b_{2^k}). -/
lemma dvd_part (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ (2 * k + 2) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) := by
  have hval : emultiplicity 2 (b (2^(k+1)) - 2 * b (2^k)) = 2 * k + 2 := val_b_diff k hk
  have hle : (2 * k + 2 : ℕ) ≤ emultiplicity 2 (b (2^(k+1)) - 2 * b (2^k)) := by
    rw [hval]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_refl]
  exact pow_dvd_of_le_emultiplicity hle

/-- The non-divisibility: 2^{2k+3} does not divide b_{2^{k+1}} - 2*b_{2^k}.

    Proof: v_2(b_{2^{k+1}} - 2*b_{2^k}) = 2k+2 < 2k+3, so 2^{2k+3} ∤ (...). -/
lemma not_dvd_part (k : ℕ) (hk : 1 ≤ k) :
    ¬((2 ^ (2 * k + 3) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k))) := by
  have hval : emultiplicity 2 (b (2^(k+1)) - 2 * b (2^k)) = 2 * k + 2 := val_b_diff k hk
  have hne : b (2^(k+1)) - 2 * b (2^k) ≠ 0 := b_diff_ne_zero k hk
  have hp2 : Prime (2 : ℤ) := Int.prime_two
  have hfin : FiniteMultiplicity 2 (b (2^(k+1)) - 2 * b (2^k)) :=
    FiniteMultiplicity.of_prime_left hp2 hne
  have hval' : multiplicity 2 (b (2^(k+1)) - 2 * b (2^k)) = 2 * k + 2 := by
    have h := hfin.emultiplicity_eq_iff_multiplicity_eq (n := 2 * k + 2)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    exact h.mp hval
  have hiff := hfin.multiplicity_eq_iff (n := 2 * k + 2)
  rw [hval'] at hiff
  have ⟨_, hndvd⟩ := hiff.mp rfl
  have heq : 2 * k + 2 + 1 = 2 * k + 3 := by omega
  rw [heq] at hndvd
  exact hndvd

theorem putnam_2025_a6 (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ (2 * k + 2) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) ∧
    ¬((2 ^ (2 * k + 3) : ℤ) ∣ (b (2 ^ (k + 1)) - 2 * b (2 ^ k))) := by
  exact ⟨dvd_part k hk, not_dvd_part k hk⟩
