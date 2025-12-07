import Mathlib

open Finset

abbrev putnam_2025_b3_solution : Bool := true

/-- Helper: 2025^m - 15^m equals 15^m * (135^m - 1) -/
lemma pow_diff_factor (m : ℕ) : 2025^m - 15^m = 15^m * (135^m - 1) := by
  have h : (2025 : ℕ) = 15 * 135 := by decide
  cases m with
  | zero => simp
  | succ m =>
    have h2025 : 2025^(m+1) = 15^(m+1) * 135^(m+1) := by
      conv_lhs => rw [h, Nat.mul_pow]
    calc 2025^(m+1) - 15^(m+1)
        = 15^(m+1) * 135^(m+1) - 15^(m+1) := by rw [h2025]
      _ = 15^(m+1) * 135^(m+1) - 15^(m+1) * 1 := by simp
      _ = 15^(m+1) * (135^(m+1) - 1) := by rw [← Nat.mul_sub]

/-- The 3-adic valuation of n -/
abbrev v3 (n : ℕ) : ℕ := padicValNat 3 n

/-- The 5-adic valuation of n -/
abbrev v5 (n : ℕ) : ℕ := padicValNat 5 n

/-- The part of n coprime to 15: n / (3^v3(n) * 5^v5(n)) -/
noncomputable abbrev coprimeToFifteen (n : ℕ) : ℕ := n / (3^(v3 n) * 5^(v5 n))

/-- 3^(v3 n) * 5^(v5 n) divides n -/
lemma pow35_dvd (n : ℕ) : 3^(v3 n) * 5^(v5 n) ∣ n := by
  have h3 : 3^(v3 n) ∣ n := pow_padicValNat_dvd
  have h5 : 5^(v5 n) ∣ n := pow_padicValNat_dvd
  have hcop35 : Nat.Coprime 3 5 := by decide
  have hcop : Nat.Coprime (3^(v3 n)) (5^(v5 n)) := Nat.Coprime.pow (v3 n) (v5 n) hcop35
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3 h5

/-- n = 3^(v3 n) * 5^(v5 n) * coprimeToFifteen n -/
lemma n_eq_factorization (n : ℕ) (_hn : 0 < n) :
    n = 3^(v3 n) * 5^(v5 n) * coprimeToFifteen n := by
  have hdvd := pow35_dvd n
  rw [coprimeToFifteen]
  rw [Nat.mul_div_cancel' hdvd]

/-- coprimeToFifteen n is coprime to 15 -/
lemma coprimeToFifteen_coprime (n : ℕ) (hn : 0 < n) : Nat.Coprime (coprimeToFifteen n) 15 := by
  rw [Nat.coprime_comm]
  have h15 : (15 : ℕ) = 3 * 5 := by decide
  rw [h15]
  apply Nat.Coprime.mul
  ·
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3dvd
    have hn_eq : n = 3^(v3 n) * 5^(v5 n) * coprimeToFifteen n := n_eq_factorization n hn
    obtain ⟨c, hc⟩ := h3dvd
    have h3pow : 3^(v3 n + 1) ∣ n := by
      have hdvd : 3^(v3 n + 1) ∣ 3^(v3 n) * 5^(v5 n) * coprimeToFifteen n := by
        rw [hc]
        use 5^(v5 n) * c
        ring
      rwa [← hn_eq] at hdvd
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h_contra : ¬ 3^(v3 n + 1) ∣ n := pow_succ_padicValNat_not_dvd (by omega : n ≠ 0)
    exact h_contra h3pow
  ·
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_five]
    intro h5dvd
    have hn_eq : n = 3^(v3 n) * 5^(v5 n) * coprimeToFifteen n := n_eq_factorization n hn
    obtain ⟨c, hc⟩ := h5dvd
    have h5pow : 5^(v5 n + 1) ∣ n := by
      have hdvd : 5^(v5 n + 1) ∣ 3^(v3 n) * 5^(v5 n) * coprimeToFifteen n := by
        rw [hc]
        use 3^(v3 n) * c
        ring
      rwa [← hn_eq] at hdvd
    haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have h_contra : ¬ 5^(v5 n + 1) ∣ n := pow_succ_padicValNat_not_dvd (by omega : n ≠ 0)
    exact h_contra h5pow

/-- For a pure power of 3 and 5, i.e., n = 3^a * 5^b, max(a,b) < n when a+b ≥ 1 -/
lemma max_valuation_lt_pow (a b : ℕ) (hab : 1 ≤ a + b) : max a b < 3^a * 5^b := by
  have h3 : ∀ n : ℕ, n < 3^n := fun n => Nat.lt_pow_self (by omega : 1 < 3)
  have h5 : ∀ n : ℕ, n < 5^n := fun n => Nat.lt_pow_self (by omega : 1 < 5)
  match a, b with
  | 0, b =>
    simp at hab ⊢
    calc b < 5^b := h5 b
  | a + 1, 0 =>
    simp
    calc a + 1 < 3^(a+1) := h3 (a + 1)
  | a + 1, b + 1 =>
    have ha' : 3^(a+1) ≥ 3 := by
      have : 3^1 = 3 := by norm_num
      calc 3^(a+1) ≥ 3^1 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 3 := this
    have hb' : 5^(b+1) ≥ 5 := by
      have : 5^1 = 5 := by norm_num
      calc 5^(b+1) ≥ 5^1 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 5 := this
    have hmax : max (a+1) (b+1) ≤ (a+1) + (b+1) := Nat.max_le.mpr ⟨by omega, by omega⟩
    have hsum_lt : (a+1) + (b+1) < 3^(a+1) + 5^(b+1) := by
      have h1 : (a+1) < 3^(a+1) := h3 (a + 1)
      have h2 : (b+1) < 5^(b+1) := h5 (b + 1)
      omega
    have hsum_le_prod : 3^(a+1) + 5^(b+1) ≤ 3^(a+1) * 5^(b+1) := by
      have : 5^(b+1) ≥ 1 := Nat.one_le_pow (b+1) 5 (by omega)
      have : 3^(a+1) ≥ 1 := Nat.one_le_pow (a+1) 3 (by omega)
      nlinarith
    omega

/-- 135 is coprime to any k that is coprime to 15 -/
lemma coprime_135_of_coprime_15 {k : ℕ} (hk : Nat.Coprime k 15) : Nat.Coprime k 135 := by
  have h135 : (135 : ℕ) = 27 * 5 := by decide
  have h27 : (27 : ℕ) = 3^3 := by decide
  have hk3 : Nat.Coprime k 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 15) hk
  have hk5 : Nat.Coprime k 5 := Nat.Coprime.coprime_dvd_right (by decide : 5 ∣ 15) hk
  have hk27 : Nat.Coprime k 27 := by
    rw [h27]
    exact Nat.Coprime.pow_right 3 hk3
  rw [h135]
  exact Nat.Coprime.mul_right hk27 hk5

/-- The multiplicative order of 135 mod k is less than k for k > 1 coprime to 135 -/
lemma orderOf_135_lt {k : ℕ} (hk : 1 < k) (hcop : Nat.Coprime k 135) :
    orderOf (135 : ZMod k) < k := by
  haveI : NeZero k := ⟨by omega⟩
  have hcop' : (135 : ℕ).Coprime k := hcop.symm
  let u : (ZMod k)ˣ := ZMod.unitOfCoprime 135 hcop'
  have hu_val : (u : ZMod k) = (135 : ZMod k) := by
    simp [u, ZMod.unitOfCoprime]
  have h_order_eq : orderOf (135 : ZMod k) = orderOf u := by
    rw [← hu_val]
    exact @orderOf_units (ZMod k) _ u
  have h_dvd : orderOf u ∣ k.totient := by
    have h := @orderOf_dvd_card (ZMod k)ˣ _ _ u
    rw [ZMod.card_units_eq_totient] at h
    exact h
  have h_tot_lt : k.totient < k := Nat.totient_lt k hk
  have h_tot_pos : 0 < k.totient := Nat.totient_pos.mpr (by omega)
  rw [h_order_eq]
  exact Nat.lt_of_le_of_lt (Nat.le_of_dvd h_tot_pos h_dvd) h_tot_lt

/-- The key divisibility condition: n | 2025^m - 15^m when the valuations and order align -/
lemma divisibility_condition (n m : ℕ) (hn : 0 < n) (_hm : 0 < m)
    (h3 : v3 n ≤ m) (h5 : v5 n ≤ m)
    (hk : coprimeToFifteen n = 1 ∨
          (1 < coprimeToFifteen n ∧ orderOf (135 : ZMod (coprimeToFifteen n)) ∣ m)) :
    n ∣ 2025^m - 15^m := by
  rw [pow_diff_factor]
  have hn_eq : n = 3^(v3 n) * 5^(v5 n) * coprimeToFifteen n := n_eq_factorization n hn
  have h15 : (15 : ℕ) = 3 * 5 := by decide
  have h15m : (15 : ℕ)^m = 3^m * 5^m := by rw [h15, Nat.mul_pow]
  have h3_dvd : 3^(v3 n) ∣ 3^m := Nat.pow_dvd_pow 3 h3
  have h5_dvd : 5^(v5 n) ∣ 5^m := Nat.pow_dvd_pow 5 h5
  have h35_dvd_15m : 3^(v3 n) * 5^(v5 n) ∣ 15^m := by
    rw [h15m]
    exact Nat.mul_dvd_mul h3_dvd h5_dvd
  let k := coprimeToFifteen n
  cases hk with
  | inl hk_eq_1 =>
    rw [hn_eq, hk_eq_1, mul_one]
    exact dvd_mul_of_dvd_left h35_dvd_15m _
  | inr hk_case =>
    have hord_dvd := hk_case.2
    haveI : NeZero k := ⟨by omega⟩
    have hk_dvd : k ∣ 135^m - 1 := by
      have h135m_eq_1 : (135 : ZMod k)^m = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one]
        exact hord_dvd
      rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
      have h135m_ge_1 : 135^m ≥ 1 := Nat.one_le_pow m 135 (by omega)
      simp only [Nat.cast_sub h135m_ge_1, Nat.cast_pow, Nat.cast_one]
      calc (135 : ZMod k)^m - 1 = 1 - 1 := by rw [h135m_eq_1]
        _ = 0 := by ring
    rw [hn_eq]
    exact Nat.mul_dvd_mul h35_dvd_15m hk_dvd

/-- coprimeToFifteen n is positive for positive n -/
lemma coprimeToFifteen_pos (n : ℕ) (hn : 0 < n) : 0 < coprimeToFifteen n := by
  have hdvd := pow35_dvd n
  have h35_pos : 0 < 3^(v3 n) * 5^(v5 n) := by
    have h3 : 0 < 3^(v3 n) := Nat.pow_pos (by omega : 0 < 3)
    have h5 : 0 < 5^(v5 n) := Nat.pow_pos (by omega : 0 < 5)
    exact Nat.mul_pos h3 h5
  exact Nat.div_pos (Nat.le_of_dvd hn hdvd) h35_pos

/-- For n ≥ 2, there exists 1 ≤ m < n such that n divides 2025^m - 15^m -/
lemma exists_witness (n : ℕ) (hn : 2 ≤ n) : ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n ∣ 2025^m - 15^m := by
  have hn_pos : 0 < n := by omega
  let a := v3 n
  let b := v5 n
  let k := coprimeToFifteen n
  have hk_pos : 0 < k := coprimeToFifteen_pos n hn_pos
  have hk_coprime : Nat.Coprime k 15 := coprimeToFifteen_coprime n hn_pos
  have hk_coprime_135 : Nat.Coprime k 135 := coprime_135_of_coprime_15 hk_coprime
  have hn_eq : n = 3^a * 5^b * k := n_eq_factorization n hn_pos

  by_cases hk_eq_1 : k = 1
  ·
    have hn_pure : n = 3^a * 5^b := by rw [hn_eq, hk_eq_1, mul_one]
    have hab_pos : 1 ≤ a + b := by
      by_contra h
      push_neg at h
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      rw [ha0, hb0] at hn_pure
      simp at hn_pure
      omega
    let m := max a b
    have hm_pos : 1 ≤ m := by
      show 1 ≤ max a b
      rcases Nat.eq_or_lt_of_le (Nat.zero_le a) with ha0 | ha_pos
      · rw [← ha0] at hab_pos; simp at hab_pos; simp [hab_pos]
      · exact le_max_of_le_left (by omega : 1 ≤ a)
    have hm_lt_n : m < n := by rw [hn_pure]; exact max_valuation_lt_pow a b hab_pos
    have ha_le_m : a ≤ m := Nat.le_max_left a b
    have hb_le_m : b ≤ m := Nat.le_max_right a b
    have hdiv : n ∣ 2025^m - 15^m := by
      apply divisibility_condition n m hn_pos (by omega : 0 < m) ha_le_m hb_le_m
      left; exact hk_eq_1
    exact ⟨m, hm_pos, hm_lt_n, hdiv⟩
  ·
    have hk_gt_1 : 1 < k := by omega
    haveI hkNZ : NeZero k := ⟨by omega⟩
    let d := orderOf (135 : ZMod k)
    have hd_pos : 0 < d := by
      have hcop' : (135 : ℕ).Coprime k := hk_coprime_135.symm
      let u : (ZMod k)ˣ := ZMod.unitOfCoprime 135 hcop'
      have hu_val : (u : ZMod k) = (135 : ZMod k) := by simp [u, ZMod.unitOfCoprime]
      have h_order_eq : orderOf (135 : ZMod k) = orderOf u := by
        rw [← hu_val]; exact @orderOf_units (ZMod k) _ u
      show 0 < orderOf (135 : ZMod k)
      rw [h_order_eq]
      exact orderOf_pos u
    have hd_lt_k : d < k := orderOf_135_lt hk_gt_1 hk_coprime_135

    let maxab := max a b
    let q := max 1 ((maxab + d - 1) / d)
    let m := d * q

    have hm_pos : 1 ≤ m := by
      have hq_ge_1 : 1 ≤ q := le_max_left 1 _
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

    have hd_dvd_m : d ∣ m := ⟨q, rfl⟩

    have hmaxab_le_m : maxab ≤ m := by
      by_cases hmaxab_0 : maxab = 0
      · simp only [hmaxab_0]; exact Nat.zero_le m
      · have hceil_ge : (maxab + d - 1) / d ≥ 1 := by
          apply Nat.one_le_div_iff hd_pos |>.mpr; omega
        have hq_eq : q = (maxab + d - 1) / d := max_eq_right hceil_ge
        have h2 : maxab ≤ (maxab + d - 1) / d * d := by
          have hmod : (maxab + d - 1) % d < d := Nat.mod_lt _ hd_pos
          have hdm' : (maxab + d - 1) / d * d + (maxab + d - 1) % d = maxab + d - 1 := by
            have := Nat.div_add_mod (maxab + d - 1) d
            linarith
          omega
        calc maxab ≤ (maxab + d - 1) / d * d := h2
          _ = d * ((maxab + d - 1) / d) := by ring
          _ = d * q := by rw [← hq_eq]
          _ = m := rfl

    have ha_le_m : a ≤ m := (le_max_left a b).trans hmaxab_le_m
    have hb_le_m : b ≤ m := (le_max_right a b).trans hmaxab_le_m

    have hm_lt_n : m < n := by
      rw [hn_eq]
      by_cases hmaxab_0 : maxab = 0
      · have ha0 : a = 0 := by have := le_max_left a b; omega
        have hb0 : b = 0 := by have := le_max_right a b; omega
        simp only [ha0, hb0, pow_zero, one_mul]
        have hq1 : q = 1 := by
          have h1 : (0 + d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
          show max 1 ((maxab + d - 1) / d) = 1
          rw [hmaxab_0, h1]
          rfl
        calc m = d * q := rfl
          _ = d * 1 := by rw [hq1]
          _ = d := by ring
          _ < k := hd_lt_k
      · have hmaxab_pos : 0 < maxab := by omega
        have hceil_ge : (maxab + d - 1) / d ≥ 1 := by
          apply Nat.one_le_div_iff hd_pos |>.mpr; omega
        have hq_eq : q = (maxab + d - 1) / d := max_eq_right hceil_ge
        have hab_pos : 1 ≤ a + b := by
          by_contra h; push_neg at h
          have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by omega
          simp only [max, ha0, hb0] at hmaxab_0; omega
        have hmaxab_lt_35 : maxab < 3^a * 5^b := max_valuation_lt_pow a b hab_pos
        have hm_le : m ≤ maxab + d := by
          have := Nat.div_mul_le_self (maxab + d - 1) d
          calc m = d * q := rfl
            _ = d * ((maxab + d - 1) / d) := by rw [hq_eq]
            _ = ((maxab + d - 1) / d) * d := by ring
            _ ≤ maxab + d - 1 := this
            _ ≤ maxab + d := by omega
        have h35k : 3^a * 5^b + k ≤ 3^a * 5^b * k := by nlinarith
        calc m ≤ maxab + d := hm_le
          _ < 3^a * 5^b + k := by omega
          _ ≤ 3^a * 5^b * k := h35k

    have hdiv : n ∣ 2025^m - 15^m := by
      apply divisibility_condition n m hn_pos (by omega : 0 < m) ha_le_m hb_le_m
      right; exact ⟨hk_gt_1, hd_dvd_m⟩
    exact ⟨m, hm_pos, hm_lt_n, hdiv⟩

/-- Main theorem -/
theorem putnam_2025_b3 :
    putnam_2025_b3_solution = true ↔
    ∀ S : Set ℕ,
      S.Nonempty →
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ (2025 ^ n - 15 ^ n) → d ∈ S) →
      S = {n : ℕ | 0 < n} := by
  simp only [putnam_2025_b3_solution, decide_eq_true_eq]
  constructor
  · intro _
    intro S hS_nonempty hS_pos hS_closed
    ext n
    simp only [Set.mem_setOf_eq]
    constructor
    · exact hS_pos n
    · intro hn_pos
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        cases n with
        | zero => omega
        | succ n =>
          cases n with
          | zero =>
            obtain ⟨k, hk_mem⟩ := hS_nonempty
            exact hS_closed k hk_mem 1 (by omega) (Nat.one_dvd _)
          | succ m =>
            have hn_ge_2 : m + 2 ≥ 2 := by omega
            obtain ⟨w, hw_pos, hw_lt, hw_dvd⟩ := exists_witness (m + 2) hn_ge_2
            have hw_in_S : w ∈ S := ih w hw_lt (by omega)
            exact hS_closed w hw_in_S (m + 2) (by omega) hw_dvd
  · intro _
    trivial
