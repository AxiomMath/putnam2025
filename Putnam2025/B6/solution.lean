import Mathlib
import Mathlib.Tactic

open Real

noncomputable abbrev putnam_2025_b6_solution : ℝ := 1 / 4

/-- The set of valid exponents r: those for which there exists g : ℕ → ℕ satisfying
    the functional inequality g(n+1) - g(n) ≥ (g(g(n)))^r for all positive n.

    This is the target set in the IsGreatest statement. -/
def validExponentSet : Set ℝ :=
  {r : ℝ | ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧
    ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)}

theorem g_ge_n (g : ℕ → ℕ)
    (hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hg_mono : ∀ n : ℕ, 0 < n → g n < g (n + 1)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ g n := by
  have h_base : 1 ≤ g 1 := by
    have h₁ : 0 < g 1 := hg_pos 1 (by norm_num)
    have h₂ : 1 ≤ g 1 := by
      by_contra h
      omega
    exact h₂

  have h_inductive_step : ∀ (k : ℕ), 1 ≤ k → k ≤ g k → k + 1 ≤ g (k + 1) := by
    intro k hk h_ik
    have h₁ : g k < g (k + 1) := hg_mono k (by omega)
    have h₂ : k + 1 ≤ g (k + 1) := by
      have h₃ : k < g (k + 1) := by
        omega
      have h₄ : k + 1 ≤ g (k + 1) := by
        omega
      exact h₄
    exact h₂

  have h_main : ∀ (n : ℕ), 1 ≤ n → n ≤ g n := by
    intro n hn
    induction' hn with n hn IH
    ·
      exact h_base
    ·
      exact h_inductive_step n hn IH

  exact h_main

theorem g_succ_gt_sq (g : ℕ → ℕ) (n : ℕ)
    (hgn_pos : 0 < g n)
    (hdiff : (g n : ℝ) ^ 2 ≤ (g (n + 1) : ℝ) - (g n : ℝ)) :
    (g n : ℝ) ^ 2 < (g (n + 1) : ℝ) := by
  have h_lt_sum : (g n : ℝ) ^ 2 < (g n : ℝ) ^ 2 + (g n : ℝ) := by
    have h₁ : 0 < (g n : ℝ) := by exact_mod_cast hgn_pos
    have h₃ : (g n : ℝ) ^ 2 < (g n : ℝ) ^ 2 + (g n : ℝ) := by
      linarith
    exact h₃

  have h_main : (g n : ℝ) ^ 2 < (g (n + 1) : ℝ) := by
    linarith

  exact h_main

theorem iterated_squaring_bound (g : ℕ → ℕ) (M : ℕ)
    (hM_pos : 0 < M)
    (_hgM_ge_2 : 2 ≤ g M)
    (hsquare : ∀ n : ℕ, M ≤ n → 0 < n → (g n : ℝ) ^ 2 < (g (n + 1) : ℝ)) :
    ∀ m n : ℕ, M ≤ m → m < n → (g m : ℝ) ^ (2 ^ (n - m)) < (g n : ℝ) := by
  have h_main : ∀ (m : ℕ), M ≤ m → ∀ (k : ℕ), 0 < k → (g m : ℝ) ^ (2 ^ k) < (g (m + k) : ℝ) := by
    intro m hm k hk
    have h₁ : ∀ (k : ℕ), 0 < k → (g m : ℝ) ^ (2 ^ k) < (g (m + k) : ℝ) := by
      intro k hk
      induction' hk with k _ IH
      ·
        have h₂ : M ≤ m := hm
        have h₃ : 0 < m := by
          omega
        have h₄ : (g m : ℝ) ^ 2 < (g (m + 1) : ℝ) := by
          have h₅ : M ≤ m := hm
          have h₆ : 0 < m := by omega
          have h₇ : (g m : ℝ) ^ 2 < (g (m + 1) : ℝ) := by
            exact hsquare m h₅ h₆
          exact h₇
        norm_num at h₄ ⊢
        try simp_all [pow_succ]
      ·
        have h₂ : (g m : ℝ) ^ (2 ^ (k + 1)) < (g (m + (k + 1)) : ℝ) := by
          have h₃ : (g m : ℝ) ^ (2 ^ (k + 1)) = ((g m : ℝ) ^ (2 ^ k)) ^ 2 := by
            calc
              (g m : ℝ) ^ (2 ^ (k + 1)) = (g m : ℝ) ^ (2 ^ k * 2) := by
                rw [show 2 ^ (k + 1) = 2 ^ k * 2 by
                  ring_nf]
              _ = ((g m : ℝ) ^ (2 ^ k)) ^ 2 := by
                rw [show (2 ^ k * 2 : ℕ) = 2 ^ k + 2 ^ k by ring]
                rw [pow_add]
                ring_nf
          rw [h₃]
          have h₄ : ((g m : ℝ) ^ (2 ^ k)) ^ 2 < (g (m + k) : ℝ) ^ 2 := by
            have h₅ : 0 ≤ (g m : ℝ) ^ (2 ^ k) := by positivity
            have h₈ : ((g m : ℝ) ^ (2 ^ k)) ^ 2 < (g (m + k) : ℝ) ^ 2 := by
              nlinarith
            exact h₈
          have h₅ : (g (m + k) : ℝ) ^ 2 < (g (m + k + 1) : ℝ) := by
            have h₆ : M ≤ (m + k : ℕ) := by
              omega
            have h₇ : 0 < (m + k : ℕ) := by
              omega
            have h₈ : (g (m + k) : ℝ) ^ 2 < (g ((m + k) + 1) : ℝ) := by
              exact hsquare (m + k) h₆ (by exact_mod_cast h₇)
            simpa [add_assoc] using h₈
          have h₆ : ((g m : ℝ) ^ (2 ^ k)) ^ 2 < (g (m + k + 1) : ℝ) := by
            calc
              ((g m : ℝ) ^ (2 ^ k)) ^ 2 < (g (m + k) : ℝ) ^ 2 := h₄
              _ < (g (m + k + 1) : ℝ) := h₅
          have h₇ : (g (m + k + 1) : ℝ) = (g (m + (k + 1)) : ℝ) := by
            ring_nf
          rw [h₇] at h₆
          exact h₆
        exact h₂
    exact h₁ k hk
  have h_final : ∀ m n : ℕ, M ≤ m → m < n → (g m : ℝ) ^ (2 ^ (n - m)) < (g n : ℝ) := by
    intro m n hm hmn
    have h₁ : 0 < n - m := by
      omega
    have h₂ : (g m : ℝ) ^ (2 ^ (n - m)) < (g (m + (n - m)) : ℝ) := by
      have h₃ : 0 < n - m := h₁
      have h₄ : (g m : ℝ) ^ (2 ^ (n - m)) < (g (m + (n - m)) : ℝ) := h_main m hm (n - m) h₃
      exact h₄
    have h₃ : m + (n - m) = n := by
      omega
    rw [h₃] at h₂
    exact h₂
  exact h_final

theorem diff_ge_sq_from_domination (g : ℕ → ℕ) (r : ℝ)
    (hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hg_ineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (_hg_mono : ∀ n : ℕ, 0 < n → g n < g (n + 1))
    (hr : 1 / 4 < r)
    (hg_dominates : ∀ p : ℝ, 0 < p → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → (n : ℝ) ^ p ≤ g n) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, M ≤ n → 0 < n → (g n : ℝ) ^ 2 ≤ (g (n + 1) : ℝ) - (g n : ℝ) := by
  have h_p1 : ∃ (N1 : ℕ), ∀ (n : ℕ), N1 ≤ n → 0 < n → (n : ℝ) ≤ g n := by
    have h1 : ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → 0 < n → (n : ℝ) ^ (1 : ℝ) ≤ g n := by
      have h3 : ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → 0 < n → (n : ℝ) ^ (1 : ℝ) ≤ g n := by
        apply hg_dominates 1 (by norm_num)
      exact h3
    obtain ⟨N1, hN1⟩ := h1
    refine' ⟨N1, _⟩
    intro n hn hn'
    have h4 : (n : ℝ) ^ (1 : ℝ) ≤ g n := hN1 n hn hn'
    have h5 : (n : ℝ) ^ (1 : ℝ) = (n : ℝ) := by
      norm_cast
      field_simp [Real.rpow_one]
    rw [h5] at h4
    have h6 : (n : ℝ) ≤ (g n : ℝ) := by
      exact_mod_cast h4
    exact_mod_cast h6

  have h_p2r' : ∃ (N2r : ℕ), ∀ (m : ℕ), N2r ≤ m → 0 < m → (m : ℝ) ^ ((2 : ℝ) / r) ≤ g m := by
    have h₁ : ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → 0 < n → (n : ℝ) ^ ((2 : ℝ) / r) ≤ g n := by
      have h₂ : (2 : ℝ) / r > 0 := by positivity
      have h₃ : ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → 0 < n → (n : ℝ) ^ ((2 : ℝ) / r) ≤ g n := by
        apply hg_dominates ((2 : ℝ) / r) h₂
      exact h₃
    obtain ⟨N2r, hN2r⟩ := h₁
    refine' ⟨N2r, _⟩
    intro m hm hm'
    exact hN2r m hm hm'

  have h_main : ∃ (M : ℕ), 0 < M ∧ ∀ (n : ℕ), M ≤ n → 0 < n → (g n : ℝ) ^ 2 ≤ (g (n + 1) : ℝ) - (g n : ℝ) := by
    obtain ⟨N1, hN1⟩ := h_p1
    obtain ⟨N2r, hN2r⟩ := h_p2r'
    use max (max N1 N2r) 1
    constructor
    ·
      have h₁ : 0 < max (max N1 N2r) 1 := by
        have h₃ : (1 : ℕ) ≤ max (max N1 N2r) 1 := by simp [le_max_right]
        omega
      exact h₁
    ·
      intro n hn hn'
      have h₄ : (n : ℕ) ≥ N1 := by
        have h₆ : (N1 : ℕ) ≤ max N1 N2r := by
          apply le_max_left
        have h₇ : (max N1 N2r : ℕ) ≤ max (max N1 N2r) 1 := by
          apply le_max_left
        have h₈ : (N1 : ℕ) ≤ n := by
          linarith
        exact_mod_cast h₈
      have h₅ : (n : ℕ) ≥ N2r := by
        have h₇ : (N2r : ℕ) ≤ max N1 N2r := by
          apply le_max_right
        have h₈ : (max N1 N2r : ℕ) ≤ max (max N1 N2r) 1 := by
          apply le_max_left
        have h₉ : (N2r : ℕ) ≤ n := by
          linarith
        exact_mod_cast h₉
      have h₇ : (n : ℝ) ≤ g n := by
        have h₈ : (n : ℕ) ≥ N1 := h₄
        have h₁₀ : (n : ℝ) ≤ g n := by
          have h₁₁ := hN1 n (by exact_mod_cast h₈) (by positivity)
          exact_mod_cast h₁₁
        exact h₁₀
      have h₈ : (g n : ℕ) ≥ N2r := by
        have h₁₀ : (g n : ℕ) ≥ n := by
          have h₁₁ : (n : ℝ) ≤ g n := h₇
          have h₁₂ : (n : ℕ) ≤ g n := by
            norm_cast at h₁₁ ⊢
          exact_mod_cast h₁₂
        have h₁₁ : (g n : ℕ) ≥ N2r := by
          linarith
        exact_mod_cast h₁₁
      have h₉ : 0 < (g n : ℕ) := by
        have h₁₁ : 0 < g n := hg_pos n (by positivity)
        exact_mod_cast h₁₁
      have h₁₀ : ((g n : ℕ) : ℝ) ^ ((2 : ℝ) / r) ≤ (g (g n) : ℝ) := by
        have h₁₁ : (N2r : ℕ) ≤ (g n : ℕ) := by
          exact_mod_cast h₈
        have h₁₃ : ((g n : ℕ) : ℝ) ^ ((2 : ℝ) / r) ≤ (g (g n) : ℝ) := by
          have h₁₄ := hN2r (g n) (by exact_mod_cast h₁₁) (by positivity)
          exact_mod_cast h₁₄
        exact h₁₃
      have h₁₃ : 0 < r := by
        by_contra h
        linarith
      have h₁₄ : ( ( (g n : ℕ) : ℝ) ^ ((2 : ℝ) / r) ) ^ r ≤ ( (g (g n) : ℝ) ) ^ r := by
        have h₁₇ : ((g n : ℕ) : ℝ) ^ ((2 : ℝ) / r) ≤ (g (g n) : ℝ) := h₁₀
        exact Real.rpow_le_rpow (by positivity) h₁₇ (by linarith)
      have h₁₅ : ( ( (g n : ℕ) : ℝ) ^ ((2 : ℝ) / r) ) ^ r = ( (g n : ℕ) : ℝ) ^ 2 := by
        have h₁₆ : ( ( (g n : ℕ) : ℝ) ^ ((2 : ℝ) / r) ) ^ r = ( (g n : ℕ) : ℝ) ^ (((2 : ℝ) / r) * r) := by
          rw [← Real.rpow_mul (by positivity)]
        rw [h₁₆]
        have h₁₇ : ((2 : ℝ) / r) * r = 2 := by
          field_simp [h₁₃.ne']
        rw [h₁₇]
        norm_cast
      have h₁₆ : ( (g (g n) : ℝ) ) ^ r ≤ (g (n + 1) : ℝ) - (g n : ℝ) := by
        have h₁₈ : ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ) := by
          have h₁₉ := hg_ineq n (by positivity)
          simpa using h₁₉
        exact h₁₈
      have h₁₇ : ( (g n : ℕ) : ℝ) ^ 2 ≤ (g (n + 1) : ℝ) - (g n : ℝ) := by
        calc
          ( (g n : ℕ) : ℝ) ^ 2 = ( ( (g n : ℕ) : ℝ) ^ ((2 : ℝ) / r) ) ^ r := by rw [h₁₅]
          _ ≤ ( (g (g n) : ℝ) ) ^ r := h₁₄
          _ ≤ (g (n + 1) : ℝ) - (g n : ℝ) := h₁₆
      exact_mod_cast h₁₇
  exact h_main

/-- Helper: 2 * k < 2 ^ k for k ≥ 4 -/
lemma two_mul_lt_two_pow (k : ℕ) (hk : 4 ≤ k) : 2 * k < 2 ^ k := by
  induction k with
  | zero => omega
  | succ n IH =>
    cases Nat.lt_or_ge n 4 with
    | inl h =>
      have : n + 1 = 4 := by omega
      simp only [this]
      norm_num
    | inr h =>
      have IH' := IH h
      calc 2 * (n + 1) = 2 * n + 2 := by ring
        _ < 2 ^ n + 2 := by omega
        _ ≤ 2 ^ n + 2 ^ n := by
          have : 2 ≤ 2 ^ n := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ n)
          omega
        _ = 2 ^ (n + 1) := by ring

/-- For any A : ℕ, there exists k₀ such that for all k ≥ k₀, we have 2^{2^k} > A + k.
    This follows from the fact that 2^{2^k} grows doubly exponentially while A + k is linear. -/
lemma two_pow_two_pow_unbounded (A : ℕ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → A + k < 2 ^ (2 ^ k) := by
  use max A 4
  intro k hk
  have h_k_ge_4 : 4 ≤ k := le_trans (le_max_right A 4) hk
  have h_k_ge_A : A ≤ k := le_trans (le_max_left A 4) hk
  have h_pow : 2 * k < 2 ^ (2 ^ k) := by
    have h1 : 2 ^ k ≤ 2 ^ (2 ^ k) := by
      apply Nat.pow_le_pow_right (by omega : 1 ≤ 2)
      have : k < 2 ^ k := @Nat.lt_two_pow_self k
      omega
    have h2 : 2 * k < 2 ^ k := two_mul_lt_two_pow k h_k_ge_4
    omega
  omega

/-- g(n) - n → ∞ as n → ∞.

    From the squaring property g(n+1) > (g(n))^2, we can show that
    g(n) grows at least doubly exponentially, hence g(n) - n → ∞. -/
theorem g_minus_n_unbounded (g : ℕ → ℕ) (M : ℕ)
    (hM_pos : 0 < M)
    (hgM_ge_2 : 2 ≤ g M)
    (hsquare : ∀ n : ℕ, M ≤ n → 0 < n → (g n : ℝ) ^ 2 < (g (n + 1) : ℝ)) :
    ∀ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ n → C + n < g n := by
  intro C
  obtain ⟨k₀, hk₀⟩ := two_pow_two_pow_unbounded (C + M)
  use max (M + 1) (M + k₀)
  intro n hn hMn
  have hk : k₀ ≤ n - M := by omega
  have hMn_strict : M < n := by omega
  have h_iter := iterated_squaring_bound g M hM_pos hgM_ge_2 hsquare M n (le_refl M) hMn_strict
  have h_two_le : (2 : ℝ) ^ (2 ^ (n - M)) ≤ (g M : ℝ) ^ (2 ^ (n - M)) := by
    apply pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    exact_mod_cast hgM_ge_2
  have h_bound : (2 : ℝ) ^ (2 ^ (n - M)) < (g n : ℝ) := lt_of_le_of_lt h_two_le h_iter
  have h_unbdd := hk₀ (n - M) hk
  have h1 : (C + n : ℕ) < 2 ^ 2 ^ (n - M) := by omega
  have h_cast : (C + n : ℝ) < (2 : ℝ) ^ (2 ^ (n - M)) := by exact_mod_cast h1
  have h_final : (C + n : ℝ) < (g n : ℝ) := lt_trans h_cast h_bound
  exact_mod_cast h_final

/-- Helper lemma: 2^k > K for sufficiently large k when K > 0. -/
lemma two_pow_eventually_gt (K : ℝ) (_hK : 0 < K) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → K < 2 ^ k := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt K
  use k₀
  intro k hk
  calc K < ↑k₀ := hk₀
    _ ≤ ↑k := by exact Nat.cast_le.mpr hk
    _ < 2 ^ k := by
      have : k < 2 ^ k := @Nat.lt_two_pow_self k
      exact_mod_cast this

/-- Power domination of g(g(n)) over g(n+1).
    For any K > 0, eventually (g(n+1))^K < g(g(n)). -/
lemma power_domination (g : ℕ → ℕ) (M : ℕ)
    (hM_pos : 0 < M)
    (hgM_ge_2 : 2 ≤ g M)
    (hsquare : ∀ n : ℕ, M ≤ n → 0 < n → (g n : ℝ) ^ 2 < (g (n + 1) : ℝ))
    (_hg_mono : ∀ n : ℕ, 0 < n → g n < g (n + 1))
    (hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hg_ge_n : ∀ n : ℕ, 1 ≤ n → n ≤ g n) :
    ∀ K : ℝ, 0 < K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ n → 0 < n →
      (g (n + 1) : ℝ) ^ K < (g (g n) : ℝ) := by
  intro K hK
  obtain ⟨k₀, hk₀⟩ := two_pow_eventually_gt K hK
  obtain ⟨N₁, hN₁⟩ := g_minus_n_unbounded g M hM_pos hgM_ge_2 hsquare (k₀ + 1)
  use max N₁ (M + 1)
  intro n hn hMn hn_pos
  have hn_ge_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have h_gap : k₀ + 1 + n < g n := hN₁ n hn_ge_N₁ hMn
  have h_gn_minus : k₀ ≤ g n - (n + 1) := by omega
  have hn1_lt_gn : n + 1 < g n := by omega
  have hM_le_n1 : M ≤ n + 1 := by omega
  have h_iter := iterated_squaring_bound g M hM_pos hgM_ge_2 hsquare (n + 1) (g n) hM_le_n1 hn1_lt_gn
  have hgn1_pos : 0 < g (n + 1) := hg_pos (n + 1) (by omega)
  have hgn1_ge_2 : 2 ≤ g (n + 1) := by
    have : n + 1 ≤ g (n + 1) := hg_ge_n (n + 1) (by omega)
    omega
  have hgn1_gt_1 : (1 : ℝ) < g (n + 1) := by
    calc (1 : ℝ) < 2 := by norm_num
      _ ≤ g (n + 1) := by exact_mod_cast hgn1_ge_2
  have h_exp_bound : K < (2 : ℝ) ^ (g n - (n + 1)) := by
    calc K < 2 ^ k₀ := hk₀ k₀ (le_refl k₀)
      _ ≤ 2 ^ (g n - (n + 1)) := by
        apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        exact h_gn_minus
  have h_exp_ineq : (g (n + 1) : ℝ) ^ K < (g (n + 1) : ℝ) ^ ((2 : ℕ) ^ (g n - (n + 1))) := by
    have h1 : K < (2 ^ (g n - (n + 1)) : ℕ) := by
      calc K < (2 : ℝ) ^ (g n - (n + 1)) := h_exp_bound
        _ = ((2 : ℕ) ^ (g n - (n + 1)) : ℕ) := by norm_cast
    have h2 : K < ((2 ^ (g n - (n + 1)) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : (g (n + 1) : ℝ) ^ K < (g (n + 1) : ℝ) ^ ((2 ^ (g n - (n + 1)) : ℕ) : ℝ) := by
      exact (Real.rpow_lt_rpow_left_iff hgn1_gt_1).mpr h2
    rw [Real.rpow_natCast] at h3
    exact h3
  calc (g (n + 1) : ℝ) ^ K
      < (g (n + 1) : ℝ) ^ ((2 : ℕ) ^ (g n - (n + 1))) := h_exp_ineq
    _ < (g (g n) : ℝ) := h_iter

/-- Eventually (g(g(n)))^r > g(n+1), contradicting the functional inequality. -/
theorem eventual_violation (g : ℕ → ℕ) (r : ℝ) (M : ℕ)
    (hM_pos : 0 < M)
    (hgM_ge_2 : 2 ≤ g M)
    (hsquare : ∀ n : ℕ, M ≤ n → 0 < n → (g n : ℝ) ^ 2 < (g (n + 1) : ℝ))
    (hg_mono : ∀ n : ℕ, 0 < n → g n < g (n + 1))
    (hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hg_ge_n : ∀ n : ℕ, 1 ≤ n → n ≤ g n)
    (hr_pos : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ M ≤ n ∧ (g (n + 1) : ℝ) < ((g (g n) : ℝ) ^ r) := by
  have hK_pos : 0 < 1/r := by positivity
  obtain ⟨N, hN⟩ := power_domination g M hM_pos hgM_ge_2 hsquare hg_mono hg_pos hg_ge_n (1/r) hK_pos
  let n := max N (max M 1)
  have hn_ge_N : N ≤ n := le_max_left _ _
  have hn_ge_M : M ≤ n := le_trans (le_max_left M 1) (le_max_right N _)
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 1) (le_trans (le_max_right M 1) (le_max_right N _))
  have h1 : (g (n + 1) : ℝ) ^ (1/r) < (g (g n) : ℝ) := hN n hn_ge_N hn_ge_M hn_pos
  have hgn1_pos : 0 < (g (n + 1) : ℝ) := by
    have : 0 < g (n + 1) := hg_pos (n + 1) (by omega)
    exact Nat.cast_pos.mpr this
  have h2 : ((g (n + 1) : ℝ) ^ (1/r)) ^ r < ((g (g n) : ℝ)) ^ r := by
    apply Real.rpow_lt_rpow (le_of_lt (by positivity : 0 < (g (n + 1) : ℝ) ^ (1/r))) h1 hr_pos
  have h3 : ((g (n + 1) : ℝ) ^ (1/r)) ^ r = (g (n + 1) : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    rw [one_div_mul_cancel hr_pos.ne']
    exact Real.rpow_one _
  rw [h3] at h2
  exact ⟨n, hn_pos, hn_ge_M, h2⟩

/-- Main theorem: If g dominates all polynomials and satisfies the functional
    inequality with r > 1/4, we derive False.

    Proof outline:
    1. Use diff_ge_sq_from_domination to get M where (g(n))^2 ≤ g(n+1) - g(n)
    2. Use g_succ_gt_sq to get g(n+1) > (g(n))^2 for n ≥ M
    3. Establish g_ge_n, then take M' = max(M, 2) so g(M') ≥ 2
    4. Use eventual_violation to find n where (g(g(n)))^r > g(n+1)
    5. This contradicts the functional inequality since
       (g(g(n)))^r ≤ g(n+1) - g(n) < g(n+1). -/
theorem super_polynomial_contradiction (g : ℕ → ℕ) (r : ℝ)
    (hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hg_ineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (hg_mono : ∀ n : ℕ, 0 < n → g n < g (n + 1))
    (hr : 1 / 4 < r)
    (hg_dominates : ∀ p : ℝ, 0 < p → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → (n : ℝ) ^ p ≤ g n) :
    False := by
  obtain ⟨M₁, _, hdiff_sq⟩ := diff_ge_sq_from_domination g r hg_pos hg_ineq hg_mono hr hg_dominates

  have hsucc_gt_sq : ∀ n : ℕ, M₁ ≤ n → 0 < n → (g n : ℝ) ^ 2 < (g (n + 1) : ℝ) := by
    intro n hn hn_pos
    have hgn_pos := hg_pos n hn_pos
    exact g_succ_gt_sq g n hgn_pos (hdiff_sq n hn hn_pos)

  have hg_ge_n := g_ge_n g hg_pos hg_mono

  let M := max M₁ 2
  have hM_ge_M₁ : M₁ ≤ M := le_max_left M₁ 2
  have hM_ge_2 : 2 ≤ M := le_max_right M₁ 2
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hM_ge_2

  have hgM_ge_M : M ≤ g M := hg_ge_n M (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM_pos))
  have hgM_ge_2 : 2 ≤ g M := le_trans hM_ge_2 hgM_ge_M

  have hsquare : ∀ n : ℕ, M ≤ n → 0 < n → (g n : ℝ) ^ 2 < (g (n + 1) : ℝ) := by
    intro n hn hn_pos
    exact hsucc_gt_sq n (le_trans hM_ge_M₁ hn) hn_pos

  have hr_pos : 0 < r := by linarith

  obtain ⟨n, hn_pos, _, hviolate⟩ := eventual_violation g r M hM_pos hgM_ge_2 hsquare hg_mono hg_pos hg_ge_n hr_pos


  have hfunc := hg_ineq n hn_pos
  linarith

theorem strict_mono_implies_ge_id (g : ℕ → ℕ)
    (hg_mono : ∀ n : ℕ, 0 < n → g n < g (n + 1))
    (hg_1 : 1 ≤ g 1) :
    ∀ n : ℕ, 0 < n → n ≤ g n := by
  have h_inductive_step : ∀ (k : ℕ), 0 < k → k ≤ g k → k + 1 ≤ g (k + 1) := by
    intro k hk_pos hk_ineq
    have h_mono : g k < g (k + 1) := hg_mono k hk_pos
    have h_final : k + 1 ≤ g (k + 1) := by
      omega
    exact h_final

  have h_main : ∀ (n : ℕ), 0 < n → n ≤ g n := by
    intro n hn
    induction' hn with n hn IH
    ·
      exact hg_1
    ·
      have h₁ : n + 1 ≤ g (n + 1) := h_inductive_step n hn IH
      exact h₁

  exact h_main

theorem functional_ineq_implies_strict_mono (g : ℕ → ℕ) (r : ℝ)
    (hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hg_ineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (hr_nonneg : 0 ≤ r) :
    ∀ n : ℕ, 0 < n → g n < g (n + 1) := by
  have h_main : ∀ (n : ℕ), 0 < n → g n < g (n + 1) := by
    intro n hn
    have h₁ : 0 < g n := hg_pos n hn
    have h₂ : 0 < g (g n) := hg_pos (g n) (by
      have h₃ : 0 < g n := h₁
      have h₄ : 0 < (g n : ℕ) := by exact_mod_cast h₃
      exact h₄
    )
    have h₃ : (1 : ℝ) ≤ (g (g n) : ℝ) := by
      have h₄ : 1 ≤ (g (g n) : ℕ) := by
        have h₆ : 1 ≤ g (g n) := by
          omega
        exact h₆
      exact_mod_cast h₄
    have h₄ : (1 : ℝ) ≤ (g (g n) : ℝ) ^ r := by
      exact one_le_rpow (by linarith) (by linarith)
    have h₅ : ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ) := hg_ineq n hn
    have h₈ : g (n + 1) ≥ g n + 1 := by
      have h₁₀ : (g (n + 1) : ℕ) ≥ (g n : ℕ) + 1 := by
        by_contra h
        have h₁₂ : (g (n + 1) : ℕ) ≤ (g n : ℕ) := by
          omega
        have h₁₃ : (g (n + 1) : ℝ) ≤ (g n : ℝ) := by
          norm_cast at h₁₂ ⊢
        linarith
      exact_mod_cast h₁₀
    have h₉ : g n < g (n + 1) := by
      omega
    exact h₉
  exact h_main

theorem recurrence_diverges (r : ℝ) (hr : 1 / 4 < r) :
    ∀ M : ℝ, ∃ k : ℕ, M < (Nat.iterate (fun α => 1 + r * α ^ 2) k 1) := by
  have h_quadratic_bound : ∀ (x : ℝ), r * x ^ 2 - x + 1 ≥ (4 * r - 1) / (4 * r) := by
    intro x
    have h₁ : 0 < r := by linarith
    have h₄ : r * x ^ 2 - x + 1 - (4 * r - 1) / (4 * r) = r * (x - 1 / (2 * r)) ^ 2 := by
      field_simp [h₁.ne']
      ring_nf
    have h₅ : r * (x - 1 / (2 * r)) ^ 2 ≥ 0 := by
      nlinarith
    linarith

  have h_step_bound : ∀ (k : ℕ), (Nat.iterate (fun α => 1 + r * α ^ 2) (k + 1) 1) - (Nat.iterate (fun α => 1 + r * α ^ 2) k 1) ≥ (4 * r - 1) / (4 * r) := by
    intro k
    have h₁ : (Nat.iterate (fun α => 1 + r * α ^ 2) (k + 1) 1) - (Nat.iterate (fun α => 1 + r * α ^ 2) k 1) = r * (Nat.iterate (fun α => 1 + r * α ^ 2) k 1) ^ 2 - (Nat.iterate (fun α => 1 + r * α ^ 2) k 1) + 1 := by
      simp [Function.iterate_succ_apply']
      ring_nf
    rw [h₁]
    have h₂ : r * (Nat.iterate (fun α => 1 + r * α ^ 2) k 1 : ℝ) ^ 2 - (Nat.iterate (fun α => 1 + r * α ^ 2) k 1 : ℝ) + 1 ≥ (4 * r - 1) / (4 * r) := by
      have h₃ : ∀ (x : ℝ), r * x ^ 2 - x + 1 ≥ (4 * r - 1) / (4 * r) := h_quadratic_bound
      have h₄ : r * (Nat.iterate (fun α => 1 + r * α ^ 2) k 1 : ℝ) ^ 2 - (Nat.iterate (fun α => 1 + r * α ^ 2) k 1 : ℝ) + 1 ≥ (4 * r - 1) / (4 * r) := by
        specialize h₃ ((Nat.iterate (fun α => 1 + r * α ^ 2) k 1 : ℝ))
        exact h₃
      exact h₄
    linarith

  have h_iterate_lower_bound : ∀ (k : ℕ), (Nat.iterate (fun α => 1 + r * α ^ 2) k 1) ≥ 1 + (k : ℝ) * ((4 * r - 1) / (4 * r)) := by
    intro k
    have h₁ : ∀ (n : ℕ), (Nat.iterate (fun α => 1 + r * α ^ 2) n 1 : ℝ) ≥ 1 + (n : ℝ) * ((4 * r - 1) / (4 * r)) := by
      intro n
      induction n with
      | zero =>
        norm_num [Function.iterate_zero]
      | succ n ih =>
        have h₂ : (Nat.iterate (fun α => 1 + r * α ^ 2) (n + 1) 1 : ℝ) - (Nat.iterate (fun α => 1 + r * α ^ 2) n 1 : ℝ) ≥ (4 * r - 1) / (4 * r) := by
          exact_mod_cast h_step_bound n
        have h₃ : (Nat.iterate (fun α => 1 + r * α ^ 2) (n + 1) 1 : ℝ) ≥ (Nat.iterate (fun α => 1 + r * α ^ 2) n 1 : ℝ) + (4 * r - 1) / (4 * r) := by linarith
        calc
          (Nat.iterate (fun α => 1 + r * α ^ 2) (n + 1) 1 : ℝ) ≥ (Nat.iterate (fun α => 1 + r * α ^ 2) n 1 : ℝ) + (4 * r - 1) / (4 * r) := h₃
          _ ≥ (1 + (n : ℝ) * ((4 * r - 1) / (4 * r))) + (4 * r - 1) / (4 * r) := by linarith
          _ = 1 + ((n : ℝ) + 1) * ((4 * r - 1) / (4 * r)) := by ring
          _ = 1 + ((n + 1 : ℕ) : ℝ) * ((4 * r - 1) / (4 * r)) := by
            norm_cast
    exact_mod_cast h₁ k

  have h_main : ∀ (M : ℝ), ∃ (k : ℕ), M < (Nat.iterate (fun α => 1 + r * α ^ 2) k 1) := by
    intro M
    have h₁ : 0 < (4 * r - 1 : ℝ) := by
      linarith
    have h₂ : 0 < (4 * r : ℝ) := by positivity
    have h₃ : 0 < (4 * r - 1 : ℝ) / (4 * r : ℝ) := by
      apply div_pos
      · exact h₁
      · exact h₂
    have h₄ : ∃ (k : ℕ), (M - 1 : ℝ) / ((4 * r - 1 : ℝ) / (4 * r : ℝ)) < k := by
      obtain ⟨k, hk⟩ := exists_nat_gt ((M - 1 : ℝ) / ((4 * r - 1 : ℝ) / (4 * r : ℝ)))
      refine' ⟨k, _⟩
      exact_mod_cast hk
    obtain ⟨k, hk⟩ := h₄
    have h₆ : M < (Nat.iterate (fun α => 1 + r * α ^ 2) k 1 : ℝ) := by
      have h₇ : (Nat.iterate (fun α => 1 + r * α ^ 2) k 1 : ℝ) ≥ 1 + (k : ℝ) * ((4 * r - 1) / (4 * r)) := h_iterate_lower_bound k
      have h₉ : (M - 1 : ℝ) < (k : ℝ) * ((4 * r - 1 : ℝ) / (4 * r : ℝ)) := by
        calc
          (M - 1 : ℝ) = ((M - 1 : ℝ) / ((4 * r - 1 : ℝ) / (4 * r : ℝ))) * ((4 * r - 1 : ℝ) / (4 * r : ℝ)) := by
            field_simp [h₁.ne', h₂.ne']
          _ < (k : ℝ) * ((4 * r - 1 : ℝ) / (4 * r : ℝ)) := by
            nlinarith
      linarith
    exact ⟨k, by exact_mod_cast h₆⟩

  exact h_main

/-- The key inequality for the construction: (n⁴)^{1/4} ≤ (n+1)² - n².
    For g(n) = n²:
    - The left side is (g(g(n)))^{1/4} = (n⁴)^{1/4} = n (by rpow_fourth_root_of_fourth_power).
    - The right side is g(n+1) - g(n) = (n+1)² - n² = 2n + 1.
    - We need n ≤ 2n + 1, which holds for all n ≥ 0. -/
lemma construction_inequality (n : ℕ) (hn : 0 < n) :
    (((n : ℝ) ^ 4) ^ (1 / 4 : ℝ)) ≤ (((n + 1) ^ 2 : ℕ) : ℝ) - ((n ^ 2 : ℕ) : ℝ) := by
  have h_left : (((n : ℝ) ^ 4) ^ (1 / 4 : ℝ)) = (n : ℝ) := by
    have h₃ : (((n : ℝ) ^ 4 : ℝ) : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
      have h₄ : Real.log ((((n : ℝ) ^ 4 : ℝ) : ℝ) ^ (1 / 4 : ℝ)) = Real.log (n : ℝ) := by
        have h₅ : Real.log ((((n : ℝ) ^ 4 : ℝ) : ℝ) ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log ((n : ℝ) ^ 4) := by
          rw [Real.log_rpow (by positivity)]
        rw [h₅]
        have h₆ : Real.log ((n : ℝ) ^ 4) = 4 * Real.log (n : ℝ) := by
          rw [Real.log_pow]
          norm_num
        rw [h₆]
        ring_nf
      have h₈ : (((n : ℝ) ^ 4 : ℝ) : ℝ) ^ (1 / 4 : ℝ) > 0 := by positivity
      have h₉ : (n : ℝ) > 0 := by positivity
      have h₁₀ : (((n : ℝ) ^ 4 : ℝ) : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
        apply Real.log_injOn_pos (Set.mem_Ioi.mpr h₈) (Set.mem_Ioi.mpr h₉)
        linarith
      exact h₁₀
    simpa using h₃

  have h_right : (((n + 1) ^ 2 : ℕ) : ℝ) - ((n ^ 2 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
    have h₁ : (((n + 1 : ℕ) ^ 2 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 := by
      norm_cast
    have h₂ : (((n : ℕ) ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
      norm_cast
    rw [h₁, h₂]
    ring_nf

  have h_ineq : (n : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    linarith

  have h_main : (((n : ℝ) ^ 4) ^ (1 / 4 : ℝ)) ≤ (((n + 1) ^ 2 : ℕ) : ℝ) - ((n ^ 2 : ℕ) : ℝ) := by
    rw [h_left]
    rw [h_right]
    exact h_ineq

  exact h_main

/-- 1/4 is in the set of valid exponents. The witness is g(n) = n².

    For g(n) = n²:
    - g(g(n)) = g(n²) = (n²)² = n⁴
    - g(n+1) - g(n) = (n+1)² - n² = 2n + 1
    - (g(g(n)))^{1/4} = (n⁴)^{1/4} = n
    - We need n ≤ 2n + 1, which is true for all positive n.

    Combines nat_sq_pos_of_pos and construction_inequality. -/
theorem quarter_in_validExponentSet : (1 / 4 : ℝ) ∈ validExponentSet := by
  refine ⟨fun n => n ^ 2, ?_, ?_⟩
  ·
    intro n hn
    exact pow_pos hn 2
  ·
    intro n hn
    have h_gg : (fun n => n ^ 2) ((fun n => n ^ 2) n) = n ^ 4 := by ring
    have h_gn1 : (fun n => n ^ 2) (n + 1) = (n + 1) ^ 2 := rfl
    have h_gn : (fun n => n ^ 2) n = n ^ 2 := rfl
    simp only [h_gg, h_gn1, h_gn]
    have h_cast : ((n ^ 4 : ℕ) : ℝ) = (n : ℝ) ^ 4 := by norm_cast
    rw [h_cast]
    exact construction_inequality n hn

/-- For n ≥ 1 and α ≥ 1, we have n^α ≥ n.
    This follows from monotonicity of rpow in the exponent for base ≥ 1. -/
lemma rpow_ge_self_of_ge_one (n : ℕ) (α : ℝ) (hn : 1 ≤ n) (hα : 1 ≤ α) :
    (n : ℝ) ≤ (n : ℝ) ^ α := by
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := by rw [rpow_one]
    _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hn_ge_one hα

/-- For n ≥ N₀ where g(n) ≥ n^α for all n ≥ N₀, we have g(n) ≥ N₀.
    This follows from g(n) ≥ n^α ≥ n ≥ N₀ when α ≥ 1. -/
lemma g_ge_threshold (g : ℕ → ℕ) (α : ℝ) (N₀ : ℕ) (hα : 1 ≤ α)
    (hg_lower : ∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ α ≤ g n) (n : ℕ) (hn : N₀ ≤ n) (hn_pos : 0 < n) :
    N₀ ≤ g n := by
  have h1 : (n : ℝ) ^ α ≤ (g n : ℝ) := hg_lower n hn
  have hn_ge_one : 1 ≤ n := hn_pos
  have h2 : (n : ℝ) ≤ (n : ℝ) ^ α := rpow_ge_self_of_ge_one n α hn_ge_one hα
  have h3 : (n : ℝ) ≤ (g n : ℝ) := le_trans h2 h1
  have h4 : n ≤ g n := by exact_mod_cast h3
  exact le_trans hn h4

/-- Main bound: g(g(n)) ≥ n^{α²} for large n.
    Uses the hypothesis that g(m) ≥ m^α for m ≥ N₀, applied twice. -/
lemma gog_lower_bound (g : ℕ → ℕ) (α : ℝ) (N₀ : ℕ) (hα : 1 ≤ α)
    (hg_lower : ∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ α ≤ g n)
    (_hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (n : ℕ) (hn : N₀ ≤ n) (hn_pos : 0 < n) :
    (n : ℝ) ^ (α ^ 2) ≤ (g (g n) : ℝ) := by
  have hgn_ge_N₀ : N₀ ≤ g n := g_ge_threshold g α N₀ hα hg_lower n hn hn_pos
  have hgn_lower : (n : ℝ) ^ α ≤ (g n : ℝ) := hg_lower n hn
  have hggn_lower : ((g n) : ℝ) ^ α ≤ (g (g n) : ℝ) := hg_lower (g n) hgn_ge_N₀
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hα_nonneg : (0 : ℝ) ≤ α := le_trans zero_le_one hα
  have h_nalpha_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ α := Real.rpow_nonneg hn_nonneg α
  have h_pow_mono : ((n : ℝ) ^ α) ^ α ≤ ((g n) : ℝ) ^ α :=
    Real.rpow_le_rpow h_nalpha_nonneg hgn_lower hα_nonneg
  have h_exp_eq : (n : ℝ) ^ (α ^ 2) = ((n : ℝ) ^ α) ^ α := by
    rw [sq]
    rw [← Real.rpow_mul hn_nonneg α α]
  calc (n : ℝ) ^ (α ^ 2)
      = ((n : ℝ) ^ α) ^ α := h_exp_eq
    _ ≤ ((g n) : ℝ) ^ α := h_pow_mono
    _ ≤ (g (g n) : ℝ) := hggn_lower

/-- Lower bound on differences: g(n+1) - g(n) ≥ n^{rα²} for n ≥ N₀.
    Uses the functional inequality and gog_lower_bound. -/
lemma diff_lower_bound (g : ℕ → ℕ) (r α : ℝ) (N₀ : ℕ)
    (hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hg_ineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (hr_pos : 0 < r) (hα : 1 ≤ α)
    (hg_lower : ∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ α ≤ g n)
    (n : ℕ) (hn : N₀ ≤ n) (hn_pos : 0 < n) :
    (n : ℝ) ^ (r * α ^ 2) ≤ (g (n + 1) : ℝ) - (g n : ℝ) := by
  have h_gog : (n : ℝ) ^ (α ^ 2) ≤ (g (g n) : ℝ) :=
    gog_lower_bound g α N₀ hα hg_lower hg_pos n hn hn_pos
  have h_ineq : ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ) := hg_ineq n hn_pos
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h_exp_eq : (n : ℝ) ^ (r * α ^ 2) = ((n : ℝ) ^ (α ^ 2)) ^ r := by
    rw [← Real.rpow_mul hn_nonneg (α ^ 2) r]
    ring_nf
  have h_nalpha2_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ (α ^ 2) := Real.rpow_nonneg hn_nonneg (α ^ 2)
  have hr_nonneg : (0 : ℝ) ≤ r := le_of_lt hr_pos
  have h_pow_mono : ((n : ℝ) ^ (α ^ 2)) ^ r ≤ ((g (g n) : ℝ)) ^ r :=
    Real.rpow_le_rpow h_nalpha2_nonneg h_gog hr_nonneg
  calc (n : ℝ) ^ (r * α ^ 2)
      = ((n : ℝ) ^ (α ^ 2)) ^ r := h_exp_eq
    _ ≤ ((g (g n) : ℝ)) ^ r := h_pow_mono
    _ ≤ (g (n + 1) : ℝ) - (g n : ℝ) := h_ineq

/-- Sum of power lower bound: for β > 0, the sum Σ_{k=M}^{n-1} k^β is at least
    some constant times n^{1+β} for large enough n. -/
lemma sum_powers_lower_bound (β : ℝ) (M : ℕ) (hβ : 0 < β) (_hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∃ N' : ℕ, ∀ n : ℕ, N' ≤ n →
      c * (n : ℝ) ^ (1 + β) ≤ ∑ k ∈ Finset.Ico M n, (k : ℝ) ^ β := by
  use (1/8 : ℝ) ^ (1 + β)
  constructor
  · positivity
  use max (4 * M) 8
  intro n hn
  have hn_ge_4M : 4 * M ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge_8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 0 < n := by omega
  let M' := n / 2
  have hM'_ge_M : M ≤ M' := by simp only [M']; omega
  have hM'_lt_n : M' < n := by simp only [M']; omega
  have hM'_ge_n4 : n / 4 ≤ M' := by simp only [M']; omega
  have hcard : (Finset.Ico M' n).card = n - M' := Nat.card_Ico M' n
  have hcard_ge : n / 4 ≤ (Finset.Ico M' n).card := by rw [hcard]; simp only [M']; omega
  have hn4_ge_2 : 2 ≤ n / 4 := by omega
  have hn4_pos : 0 < n / 4 := by omega
  have hn4_real_bound : (n : ℝ) / 8 ≤ ((n / 4 : ℕ) : ℝ) := by
    have h2 : n - 3 ≤ 4 * (n / 4) := by
      omega
    have h3 : ((n - 3 : ℕ) : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast h2
    have hn_ge_3 : 3 ≤ n := by omega
    calc (n : ℝ) / 8 = (((n - 3 : ℕ) : ℝ) + 3) / 8 := by rw [Nat.cast_sub hn_ge_3]; ring
      _ = ((n - 3 : ℕ) : ℝ) / 8 + 3/8 := by ring
      _ ≤ (4 * ((n / 4 : ℕ) : ℝ)) / 8 + 3/8 := by linarith
      _ = ((n / 4 : ℕ) : ℝ) / 2 + 3/8 := by ring
      _ ≤ ((n / 4 : ℕ) : ℝ) := by
          have : (2 : ℝ) ≤ ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hn4_ge_2
          linarith
  have hk_lower : ∀ k ∈ Finset.Ico M' n, n / 4 ≤ k := by
    intro k hk; have := (Finset.mem_Ico.mp hk).1; omega
  have hk_lower_real : ∀ k ∈ Finset.Ico M' n, ((n / 4 : ℕ) : ℝ) ^ β ≤ (k : ℝ) ^ β := fun k hk =>
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hk_lower k hk) (le_of_lt hβ)
  have hsum_lower : ((Finset.Ico M' n).card : ℝ) * ((n / 4 : ℕ) : ℝ) ^ β ≤
      ∑ k ∈ Finset.Ico M' n, (k : ℝ) ^ β := by
    have h := Finset.card_nsmul_le_sum (Finset.Ico M' n) (fun k => (k : ℝ) ^ β) (((n / 4 : ℕ) : ℝ) ^ β) hk_lower_real
    simp only [nsmul_eq_mul] at h
    exact h
  have hcard_lower : ((n / 4 : ℕ) : ℝ) * ((n / 4 : ℕ) : ℝ) ^ β ≤
      ((Finset.Ico M' n).card : ℝ) * ((n / 4 : ℕ) : ℝ) ^ β :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ge) (by positivity)
  have hsubset : Finset.Ico M' n ⊆ Finset.Ico M n := Finset.Ico_subset_Ico hM'_ge_M (le_refl n)
  have hsum_ge : ∑ k ∈ Finset.Ico M' n, (k : ℝ) ^ β ≤ ∑ k ∈ Finset.Ico M n, (k : ℝ) ^ β :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun i _ _ => by positivity)
  have hn4_cast_pos : (0 : ℝ) < ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hn4_pos
  have hfinal_step1 : ((n / 4 : ℕ) : ℝ) ^ (1 + β) ≤ ∑ k ∈ Finset.Ico M n, (k : ℝ) ^ β := by
    have hrpow_split : ((n / 4 : ℕ) : ℝ) ^ (1 + β) = ((n / 4 : ℕ) : ℝ) * ((n / 4 : ℕ) : ℝ) ^ β := by
      rw [rpow_add hn4_cast_pos, rpow_one]
    calc ((n / 4 : ℕ) : ℝ) ^ (1 + β) = ((n / 4 : ℕ) : ℝ) * ((n / 4 : ℕ) : ℝ) ^ β := hrpow_split
      _ ≤ ((Finset.Ico M' n).card : ℝ) * ((n / 4 : ℕ) : ℝ) ^ β := hcard_lower
      _ ≤ ∑ k ∈ Finset.Ico M' n, (k : ℝ) ^ β := hsum_lower
      _ ≤ ∑ k ∈ Finset.Ico M n, (k : ℝ) ^ β := hsum_ge
  have hn_pos_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hfinal_step2 : (1/8 : ℝ) ^ (1 + β) * (n : ℝ) ^ (1 + β) ≤ ((n / 4 : ℕ) : ℝ) ^ (1 + β) := by
    have h_eq : (1/8 : ℝ) ^ (1 + β) * (n : ℝ) ^ (1 + β) = ((n : ℝ) / 8) ^ (1 + β) := by
      rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 1/8) (by linarith : (0:ℝ) ≤ n)]
      ring_nf
    rw [h_eq]
    apply Real.rpow_le_rpow (by positivity) hn4_real_bound
    linarith [hβ]
  linarith [hfinal_step1, hfinal_step2]

/-- Telescoping: g(n) - g(M) equals the sum of differences (in ℝ). -/
lemma telescoping_sum_real (g : ℕ → ℕ) (M n : ℕ) (hMn : M ≤ n) :
    (g n : ℝ) - (g M : ℝ) = ∑ k ∈ Finset.Ico M n, ((g (k + 1) : ℝ) - (g k : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMn
  clear hMn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right M d)]
    simp only [Nat.add_eq, Nat.succ_eq_add_one]
    rw [← ih]
    ring

/-- The growth boosting lemma: if g satisfies the functional inequality with exponent r > 0,
    g(n) ≥ n^α for all sufficiently large n (where α ≥ 1), and g is strictly increasing,
    then g(n) ≥ c·n^{1+rα²} for all sufficiently large n (for some constant c > 0).

    Key insight:
    1. For large n, g(g(n)) ≥ (g(n))^α ≥ (n^α)^α = n^{α²}
    2. So Δ_n = g(n+1) - g(n) ≥ (g(g(n)))^r ≥ n^{rα²}
    3. Summing gives g(n) ≥ Σ_{k=N}^{n-1} k^{rα²} ≥ c·n^{1+rα²}

    The "exponent" α can thus be boosted to 1+rα². -/
theorem growth_boosting (g : ℕ → ℕ) (r α : ℝ)
    (hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hg_ineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (_hg_mono : ∀ n : ℕ, 0 < n → g n < g (n + 1))
    (hr_pos : 0 < r) (hα_ge_one : 1 ≤ α)
    (hg_lower : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ α ≤ g n) :
    ∃ N' : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, N' ≤ n → c * (n : ℝ) ^ (1 + r * α ^ 2) ≤ g n := by
  obtain ⟨N₀, hN₀⟩ := hg_lower
  let β := r * α ^ 2
  have hβ_pos : 0 < β := by positivity
  let M := max N₀ 1
  have hM_pos : 0 < M := by simp [M]
  have hM_ge_N₀ : N₀ ≤ M := le_max_left _ _
  obtain ⟨c₀, hc₀_pos, N₁, hsum⟩ := sum_powers_lower_bound β M hβ_pos hM_pos
  use max N₁ M
  use c₀
  constructor
  · exact hc₀_pos
  · intro n hn
    have hn_ge_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_ge_M : M ≤ n := le_trans (le_max_right _ _) hn
    have hsum_applied := hsum n hn_ge_N₁
    have hdiff_sum : ∑ k ∈ Finset.Ico M n, (k : ℝ) ^ β ≤
        ∑ k ∈ Finset.Ico M n, ((g (k + 1) : ℝ) - (g k : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk_mem := Finset.mem_Ico.mp hk
      have hk_ge_N₀ : N₀ ≤ k := le_trans hM_ge_N₀ hk_mem.1
      have hk_pos : 0 < k := lt_of_lt_of_le hM_pos hk_mem.1
      exact diff_lower_bound g r α N₀ hg_pos hg_ineq hr_pos hα_ge_one hN₀ k hk_ge_N₀ hk_pos
    have htelescope := telescoping_sum_real g M n hn_ge_M
    calc c₀ * (n : ℝ) ^ (1 + r * α ^ 2)
        = c₀ * (n : ℝ) ^ (1 + β) := by rfl
      _ ≤ ∑ k ∈ Finset.Ico M n, (k : ℝ) ^ β := hsum_applied
      _ ≤ ∑ k ∈ Finset.Ico M n, ((g (k + 1) : ℝ) - (g k : ℝ)) := hdiff_sum
      _ = (g n : ℝ) - (g M : ℝ) := htelescope.symm
      _ ≤ (g n : ℝ) := by
        linarith

/-- The smaller exponent sequence: β_k = Nat.iterate (fun β => 1 + s * β²) k 1.
    This is the same as alphaSeq but with parameter s instead of r.
    We use s = (r + 1/4) / 2 which satisfies 1/4 < s < r when r > 1/4. -/
def betaSeq (s : ℝ) (k : ℕ) : ℝ := Nat.iterate (fun β => 1 + s * β ^ 2) k 1

/-- β_k ≥ 1 for all k, by induction. -/
lemma betaSeq_ge_one (s : ℝ) (hs : 0 < s) (k : ℕ) : 1 ≤ betaSeq s k := by
  induction k with
  | zero => simp [betaSeq]
  | succ k ih =>
    simp only [betaSeq, Function.iterate_succ_apply']
    have h1 : 0 ≤ s * (betaSeq s k) ^ 2 := by positivity
    have h2 : betaSeq s k = (fun β => 1 + s * β ^ 2)^[k] 1 := rfl
    rw [← h2]
    linarith

/-- Key lemma: for any c > 0 and β > α, there exists M such that n^α ≤ c * n^β for all n ≥ M.
    This allows us to absorb constants at the cost of a smaller exponent.
    Mathlib has tendsto_rpow_neg_atTop which we use for the limit argument. -/
lemma constant_absorption (c : ℝ) (β α : ℝ) (hc : 0 < c) (hβα : α < β) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → 0 < n → (n : ℝ) ^ α ≤ c * (n : ℝ) ^ β := by
  have hβα' : 0 < β - α := by linarith
  have h_tendsto : Filter.Tendsto (fun x : ℝ => x ^ (-(β - α))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hβα'
  have h_tendsto_nat : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(β - α))) Filter.atTop (nhds 0) :=
    h_tendsto.comp tendsto_natCast_atTop_atTop
  have h_eq : ∀ n : ℕ, (n : ℝ) ^ (α - β) = (n : ℝ) ^ (-(β - α)) := fun n => by ring_nf
  have h_tendsto' : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (α - β)) Filter.atTop (nhds 0) := by
    convert h_tendsto_nat using 1
    ext n
    exact h_eq n
  rw [Metric.tendsto_atTop] at h_tendsto'
  specialize h_tendsto' c hc
  obtain ⟨N, hN⟩ := h_tendsto'
  use max N 1
  intro n hn hn_pos
  have hN_le : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos' : (0 : ℝ) < n := by exact_mod_cast hn_pos
  specialize hN n hN_le
  rw [Real.dist_eq, sub_zero, abs_of_pos] at hN
  · have h1 : (n : ℝ) ^ α = (n : ℝ) ^ β * (n : ℝ) ^ (α - β) := by
      rw [← rpow_add hn_pos']
      congr 1
      ring
    have h2 : (n : ℝ) ^ β * (n : ℝ) ^ (α - β) ≤ (n : ℝ) ^ β * c := by
      have hβpos : 0 < (n : ℝ) ^ β := rpow_pos_of_pos hn_pos' β
      nlinarith
    calc (n : ℝ) ^ α = (n : ℝ) ^ β * (n : ℝ) ^ (α - β) := h1
      _ ≤ (n : ℝ) ^ β * c := h2
      _ = c * (n : ℝ) ^ β := by ring
  · apply rpow_pos_of_pos hn_pos'

/-- Core inductive lemma: for each k, there exists N_k such that g(n) ≥ n^{β_k} for n ≥ N_k,
    where β_k = betaSeq s k = Nat.iterate (fun β => 1 + s * β²) k 1. -/
theorem iterated_monic_bound (g : ℕ → ℕ) (r s : ℝ)
    (hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hg_ineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (hg_mono : ∀ n : ℕ, 0 < n → g n < g (n + 1))
    (hr_pos : 0 < r) (hs_pos : 0 < s) (hs_lt_r : s < r)
    (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → (n : ℝ) ^ (betaSeq s k) ≤ g n := by
  induction k with
  | zero =>
    use 1
    intro n _ hn_pos
    have hg_1 : 1 ≤ g 1 := by
      have h := hg_pos 1 (by norm_num : 0 < 1)
      omega
    have h := strict_mono_implies_ge_id g hg_mono hg_1 n hn_pos
    simp only [betaSeq, Function.iterate_zero, id]
    have : (n : ℝ) ^ (1 : ℝ) = n := rpow_one n
    rw [this]
    exact_mod_cast h
  | succ k ih =>
    obtain ⟨N_k, hN_k⟩ := ih
    have hβk_ge_one : 1 ≤ betaSeq s k := betaSeq_ge_one s hs_pos k
    have hg_lower : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (betaSeq s k) ≤ g n := by
      use max N_k 1
      intro n hn
      have hn_ge_Nk : N_k ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num : 0 < 1) (le_trans (le_max_right _ _) hn)
      exact hN_k n hn_ge_Nk hn_pos
    obtain ⟨N', c, hc_pos, hgrowth⟩ := growth_boosting g r (betaSeq s k) hg_pos hg_ineq hg_mono hr_pos hβk_ge_one hg_lower
    have hβ_succ : betaSeq s (k + 1) = 1 + s * (betaSeq s k) ^ 2 := by
      simp only [betaSeq, Function.iterate_succ_apply']
    have hβk_sq_pos : 0 < (betaSeq s k) ^ 2 := by positivity
    have hexp_lt : betaSeq s (k + 1) < 1 + r * (betaSeq s k) ^ 2 := by
      rw [hβ_succ]
      have : s * (betaSeq s k) ^ 2 < r * (betaSeq s k) ^ 2 := by nlinarith
      linarith
    obtain ⟨M, habsorb⟩ := constant_absorption c (1 + r * (betaSeq s k) ^ 2) (betaSeq s (k + 1)) hc_pos hexp_lt
    use max N' M
    intro n hn hn_pos
    have hn_ge_N' : N' ≤ n := le_trans (le_max_left _ _) hn
    have hn_ge_M : M ≤ n := le_trans (le_max_right _ _) hn
    have h1 : (n : ℝ) ^ (betaSeq s (k + 1)) ≤ c * (n : ℝ) ^ (1 + r * (betaSeq s k) ^ 2) :=
      habsorb n hn_ge_M hn_pos
    have h2 : c * (n : ℝ) ^ (1 + r * (betaSeq s k) ^ 2) ≤ g n := hgrowth n hn_ge_N'
    linarith

/-- If g satisfies the functional inequality for r > 1/4, then g eventually dominates
    every polynomial. That is, for any exponent p > 0, there exists N such that
    n^p ≤ g(n) for all n ≥ N.

    Proof strategy:
    1. Choose s = (r + 1/4) / 2, so 1/4 < s < r.
    2. The sequence β_k = betaSeq s k diverges by recurrence_diverges_s.
    3. By iterated_monic_bound, g(n) ≥ n^{β_k} for large n.
    4. For any p > 0, find K with β_K > p, then g(n) ≥ n^{β_K} ≥ n^p for large n. -/
theorem dominates_all_polynomials (g : ℕ → ℕ) (r : ℝ)
    (hg_pos : ∀ n : ℕ, 0 < n → 0 < g n)
    (hg_ineq : ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ))
    (hr : 1 / 4 < r) :
    ∀ p : ℝ, 0 < p → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → (n : ℝ) ^ p ≤ g n := by
  intro p _
  have hr_pos : 0 < r := by linarith
  have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
  have hg_mono : ∀ n : ℕ, 0 < n → g n < g (n + 1) :=
    functional_ineq_implies_strict_mono g r hg_pos hg_ineq hr_nonneg
  let s := (r + 1 / 4) / 2
  have hs_pos : 0 < s := by simp [s]; linarith
  have hs_gt_quarter : 1 / 4 < s := by simp [s]; linarith
  have hs_lt_r : s < r := by simp [s]; linarith
  obtain ⟨K, hK⟩ := recurrence_diverges s hs_gt_quarter p
  obtain ⟨N_K, hbound⟩ := iterated_monic_bound g r s hg_pos hg_ineq hg_mono hr_pos hs_pos hs_lt_r K
  use N_K
  intro n hn hn_pos
  have hbound_n := hbound n hn hn_pos
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  have h_exp_mono : (n : ℝ) ^ p ≤ (n : ℝ) ^ (betaSeq s K) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge_one (le_of_lt hK)
  linarith

/-- Main impossibility result: For r > 1/4, no function g : ℕ → ℕ can satisfy
    the functional inequality g(n+1) - g(n) ≥ (g(g(n)))^r for all positive n.

    Proof outline:
    1. Any such g is strictly increasing (functional_ineq_implies_strict_mono)
    2. Hence g(n) ≥ n (strict_mono_implies_ge_id)
    3. For r > 1/4, g dominates all polynomials (dominates_all_polynomials)
    4. But this leads to a contradiction (super_polynomial_contradiction) -/
lemma no_valid_g_for_large_r (r : ℝ) (hr : 1 / 4 < r) :
    ¬∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧
      ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ) := by
  intro ⟨g, hg_pos, hg_ineq⟩
  have hr_nonneg : 0 ≤ r := by linarith
  have hg_mono : ∀ n : ℕ, 0 < n → g n < g (n + 1) :=
    functional_ineq_implies_strict_mono g r hg_pos hg_ineq hr_nonneg
  have hg_dominates : ∀ p : ℝ, 0 < p → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → (n : ℝ) ^ p ≤ g n :=
    dominates_all_polynomials g r hg_pos hg_ineq hr
  exact super_polynomial_contradiction g r hg_pos hg_ineq hg_mono hr hg_dominates

/-- 1/4 is an upper bound for the set of valid exponents.

    We show that for all r in the set, r ≤ 1/4.
    Equivalently, if r > 1/4, then r is not in the set.
    This follows directly from no_valid_g_for_large_r. -/
lemma quarter_is_upper_bound : (1 / 4 : ℝ) ∈ upperBounds validExponentSet := by
  intro r hr
  by_contra h_gt
  push_neg at h_gt
  exact no_valid_g_for_large_r r h_gt hr

/--
Let $\mathbb{N} = \{1, 2, 3, \ldots\}$. Find the largest real constant $r$ such that
there exists a function $g: \mathbb{N} \to \mathbb{N}$ such that
$$g(n+1) - g(n) \geq (g(g(n)))^r$$
for all $n \in \mathbb{N}$.
-/
theorem putnam_2025_b6 :
    IsGreatest
      {r : ℝ | ∃ g : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < g n) ∧
        ∀ n : ℕ, 0 < n → ((g (g n) : ℝ) ^ r) ≤ (g (n + 1) : ℝ) - (g n : ℝ)}
      putnam_2025_b6_solution := by
  constructor
  ·
    exact quarter_in_validExponentSet
  ·
    exact quarter_is_upper_bound
