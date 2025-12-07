import Mathlib

/-- The odd part of a natural number: n / 2^(v_2(n)) where v_2 is the 2-adic valuation.
    This gives the largest odd divisor of n. For n = 0, we define oddPart(0) = 0. -/
noncomputable def oddPart (n : ℕ) : ℕ := if n = 0 then 0 else n / 2 ^ n.factorization 2

/-- gcd(2m+1, 2n+1) is always odd, since it divides the odd number 2m+1.
    Uses Mathlib's `Odd.of_dvd_nat`. -/
lemma odd_gcd_2m1_2n1 (m n : ℕ) : Odd (Nat.gcd (2 * m + 1) (2 * n + 1)) := by
  have h1 : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hdvd : Nat.gcd (2 * m + 1) (2 * n + 1) ∣ 2 * m + 1 := Nat.gcd_dvd_left _ _
  exact h1.of_dvd_nat hdvd

/-- gcd(2m+1, 2n+1) divides 2(m-n).
    This follows from gcd dividing both 2m+1 and 2n+1, hence their difference.
    Uses `Nat.gcd_dvd_left`, `Nat.gcd_dvd_right`, and `dvd_sub`. -/
lemma gcd_dvd_two_mul_diff (m n : ℕ) :
    (Nat.gcd (2 * m + 1) (2 * n + 1) : ℤ) ∣ 2 * ((m : ℤ) - (n : ℤ)) := by
  have h1 : (Nat.gcd (2 * m + 1) (2 * n + 1) : ℤ) ∣ (2 * m + 1 : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_left _ _
  have h2 : (Nat.gcd (2 * m + 1) (2 * n + 1) : ℤ) ∣ (2 * n + 1 : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right _ _
  have hdiff := dvd_sub h1 h2
  convert hdiff using 1
  ring

/-- gcd(2m+1, 2n+1) divides (m-n).
    Since gcd is odd and divides 2(m-n), it must divide (m-n).
    Uses `Int.dvd_of_dvd_mul_right_of_gcd_one` with the coprimality of odd numbers with 2. -/
lemma gcd_2m1_2n1_dvd_diff (m n : ℕ) :
    (Nat.gcd (2 * m + 1) (2 * n + 1) : ℤ) ∣ ((m : ℤ) - (n : ℤ)) := by
  have hdvd2 := gcd_dvd_two_mul_diff m n
  have hodd := odd_gcd_2m1_2n1 m n
  have hcoprime : (Nat.gcd (2 * m + 1) (2 * n + 1)).Coprime 2 := hodd.coprime_two_right
  have hgcd_int : Int.gcd (Nat.gcd (2 * m + 1) (2 * n + 1) : ℤ) 2 = 1 := by
    have : Int.gcd (Nat.gcd (2 * m + 1) (2 * n + 1) : ℤ) 2 =
           Int.gcd (Nat.gcd (2 * m + 1) (2 * n + 1)) 2 := by
      simp only [Int.gcd_natCast_natCast, Int.ofNat_eq_coe, Int.natAbs_natCast]
    rw [this]
    exact_mod_cast hcoprime.gcd_eq_one
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hdvd2 hgcd_int

theorem oddPart_pos {n : ℕ} (hn : n ≠ 0) : 0 < oddPart n := by
  have h_n_pos : 0 < n := by
    by_contra h
    have h₁ : n = 0 := by
      omega
    contradiction

  have h_main : 0 < n / 2 ^ n.factorization 2 := by
    have h₁ : 2 ^ n.factorization 2 ∣ n := by
      have h₂ : (2 : ℕ) ^ n.factorization 2 ∣ n := by
        apply Nat.ordProj_dvd
      exact h₂
    have h₃ : n / 2 ^ n.factorization 2 > 0 := by
      have h₄ : 2 ^ n.factorization 2 ∣ n := h₁
      have h₇ : n / 2 ^ n.factorization 2 > 0 := by
        have h₈ : n / 2 ^ n.factorization 2 * 2 ^ n.factorization 2 = n := by
          apply Nat.div_mul_cancel h₄
        have h₉ : n / 2 ^ n.factorization 2 = 0 → False := by
          intro h₉
          rw [h₉] at h₈
          linarith
        by_contra h₁₀
        have h₁₁ : n / 2 ^ n.factorization 2 = 0 := by
          have h₁₃ : n / 2 ^ n.factorization 2 ≥ 0 := by
            apply Nat.zero_le
          omega
        exact h₉ h₁₁
      exact h₇
    omega

  have h_final : 0 < oddPart n := by
    have h₁ : oddPart n = n / 2 ^ n.factorization 2 := by
      rw [oddPart]
      simp [hn]
    rw [h₁]
    exact h_main

  exact h_final

theorem odd_dvd_oddPart_of_dvd {g d : ℕ} (hg_odd : Odd g) (hg_dvd : g ∣ d) :
    g ∣ oddPart d := by
  have h_main : g ∣ oddPart d := by
    by_cases h : d = 0
    ·
      simp [h, oddPart]
    ·
      have h₁ : d ≠ 0 := h
      have h₂ : oddPart d = d / 2 ^ d.factorization 2 := by
        simp [h₁, oddPart]
      rw [h₂]
      have h₃ : 2 ^ d.factorization 2 ∣ d := by
        have h₄ : 2 ^ d.factorization 2 ∣ d := by
          apply Nat.ordProj_dvd
        exact h₄
      have h₄ : g ∣ d := hg_dvd
      have h₅ : Nat.Coprime g (2 ^ d.factorization 2) := by
        have h₆ : g % 2 = 1 := by
          cases' hg_odd with k hk
          omega
        have h₇ : Nat.Coprime g 2 := by
          have h₈ : g % 2 = 1 := h₆
          have h₉ : Nat.gcd g 2 = 1 := by
            have h₁₀ : Nat.gcd g 2 ∣ 2 := Nat.gcd_dvd_right g 2
            have h₁₁ : Nat.gcd g 2 ∣ g := Nat.gcd_dvd_left g 2
            have h₁₂ : Nat.gcd g 2 ≤ 2 := Nat.le_of_dvd (by decide) h₁₀
            interval_cases Nat.gcd g 2 <;> norm_num at h₈ ⊢ <;>
              (try omega)
          exact by
            simpa [Nat.coprime_iff_gcd_eq_one] using h₉
        have h₈ : Nat.Coprime g (2 ^ d.factorization 2) := by
          have h₉ : Nat.Coprime g 2 := h₇
          have h₁₀ : Nat.Coprime g (2 ^ d.factorization 2) := by
            apply h₉.pow_right
          exact h₁₀
        exact h₈
      have h₆ : g ∣ d / 2 ^ d.factorization 2 := by
        have h₇ : g ∣ 2 ^ d.factorization 2 * (d / 2 ^ d.factorization 2) := by
          have h₈ : 2 ^ d.factorization 2 * (d / 2 ^ d.factorization 2) = d := by
            have h₉ : 2 ^ d.factorization 2 ∣ d := h₃
            have h₁₀ : 2 ^ d.factorization 2 * (d / 2 ^ d.factorization 2) = d := by
              apply Nat.mul_div_cancel'
              exact h₉
            exact h₁₀
          rw [h₈] at *
          exact hg_dvd
        have h₈ : g ∣ d / 2 ^ d.factorization 2 := by
          have h₉ : Nat.Coprime g (2 ^ d.factorization 2) := h₅
          have h₁₀ : g ∣ 2 ^ d.factorization 2 * (d / 2 ^ d.factorization 2) := h₇
          exact Nat.Coprime.dvd_of_dvd_mul_left h₉ h₁₀
        exact h₈
      exact h₆
  exact h_main

/-- g_k divides oddPart(|m_k - n_k|).
    Combines: g_k divides |m_k - n_k| (from gcd_2m1_2n1_dvd_diff) and
    g_k is odd (from odd_gcd_2m1_2n1), hence g_k divides oddPart by odd_dvd_oddPart_of_dvd. -/
lemma gcd_dvd_oddPart (m n : ℕ → ℕ) (k : ℕ) :
    let g := Nat.gcd (2 * m k + 1) (2 * n k + 1)
    let diff := ((m k : ℤ) - (n k : ℤ)).natAbs
    g ∣ oddPart diff := by
  intro g diff
  apply odd_dvd_oddPart_of_dvd (odd_gcd_2m1_2n1 (m k) (n k))
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (gcd_2m1_2n1_dvd_diff (m k) (n k)))

/-- The difference |m_k - n_k| is always nonzero.
    This follows from the recurrence preserving the property m_k ≠ n_k:
    - Base: m_0 ≠ n_0 by hypothesis
    - Step: If m_k ≠ n_k, then 2m_k + 1 ≠ 2n_k + 1, so their quotients by g_k are different -/
theorem diff_ne_zero
    (m n : ℕ → ℕ)
    (_hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_distinct : m 0 ≠ n 0)
    (_h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1))
    (k : ℕ) : ((m k : ℤ) - (n k : ℤ)).natAbs ≠ 0 := by
  suffices h : m k ≠ n k by
    simp only [ne_eq, Int.natAbs_eq_zero, sub_eq_zero, Int.ofNat_inj]
    exact h
  induction k with
  | zero => exact h_distinct
  | succ k ih =>
    have h_odd_ne : 2 * m k + 1 ≠ 2 * n k + 1 := by omega
    have h_rhs_ne_one : (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1) ≠ 1 := by
      intro heq
      have hpos1 : (0 : ℚ) < 2 * (m k : ℚ) + 1 := by positivity
      have hpos2 : (0 : ℚ) < 2 * (n k : ℚ) + 1 := by positivity
      rw [div_eq_one_iff_eq hpos2.ne'] at heq
      have : (2 * m k + 1 : ℕ) = (2 * n k + 1 : ℕ) := by
        have heq' : (2 * m k + 1 : ℚ) = (2 * n k + 1 : ℚ) := heq
        exact_mod_cast heq'
      exact h_odd_ne this
    have h_lhs_ne_one : (m (k + 1) : ℚ) / (n (k + 1) : ℚ) ≠ 1 := by
      rw [h_recurrence k]
      exact h_rhs_ne_one
    intro heq
    apply h_lhs_ne_one
    rw [heq]
    have hpos : (0 : ℚ) < n (k + 1) := by exact_mod_cast hn (k + 1)
    exact div_self hpos.ne'

/-- Key lemma: coprime ratio equality implies specific values.
    If a/b = c/d with gcd(a,b) = 1, then a = c/gcd(c,d) and b = d/gcd(c,d). -/
lemma ratio_coprime_implies_div (a b c d : ℕ)
    (hb : 0 < b) (hd : 0 < d)
    (h_coprime : Nat.Coprime a b)
    (h_eq : (a : ℚ) / b = (c : ℚ) / d) :
    a = c / Nat.gcd c d ∧ b = d / Nat.gcd c d := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have h_cross : (a : ℚ) * d = (c : ℚ) * b := by
    rw [div_eq_div_iff hb' hd'] at h_eq
    linarith
  have h_cross_nat : a * d = c * b := by exact_mod_cast h_cross
  let g := Nat.gcd c d
  let c' := c / g
  let d' := d / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c hd
  have hg_dvd_c : g ∣ c := Nat.gcd_dvd_left c d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right c d
  have hc_eq : c = c' * g := by rw [Nat.div_mul_cancel hg_dvd_c]
  have hd_eq : d = d' * g := by rw [Nat.div_mul_cancel hg_dvd_d]
  have h_coprime_cd' : Nat.Coprime c' d' := Nat.coprime_div_gcd_div_gcd hg_pos
  have h_cross' : a * d' = c' * b := by
    have h1 : a * d = a * (d' * g) := by rw [hd_eq]
    have h2 : c * b = (c' * g) * b := by rw [hc_eq]
    rw [h1, h2] at h_cross_nat
    have h3 : a * (d' * g) = (a * d') * g := by ring
    have h4 : (c' * g) * b = (c' * b) * g := by ring
    rw [h3, h4] at h_cross_nat
    exact Nat.eq_of_mul_eq_mul_right hg_pos h_cross_nat
  have ha_dvd_c' : a ∣ c' := by
    have h1 : a ∣ c' * b := ⟨d', by linarith [h_cross']⟩
    exact h_coprime.dvd_of_dvd_mul_right h1
  have hb_dvd_d' : b ∣ d' := by
    have h1 : b ∣ a * d' := ⟨c', by linarith [h_cross']⟩
    exact h_coprime.symm.dvd_of_dvd_mul_left h1
  have hc'_dvd_a : c' ∣ a := by
    have h1 : c' ∣ a * d' := ⟨b, by linarith [h_cross']⟩
    exact h_coprime_cd'.dvd_of_dvd_mul_right h1
  have hd'_dvd_b : d' ∣ b := by
    have h1 : d' ∣ c' * b := ⟨a, by linarith [h_cross']⟩
    exact h_coprime_cd'.symm.dvd_of_dvd_mul_left h1
  exact ⟨Nat.dvd_antisymm ha_dvd_c' hc'_dvd_a, Nat.dvd_antisymm hb_dvd_d' hd'_dvd_b⟩

/-- From the rational equality m(k+1)/n(k+1) = (2m+1)/(2n+1) and coprimality of m(k+1), n(k+1),
    we can derive that m(k+1) = (2m+1)/g and n(k+1) = (2n+1)/g where g = gcd(2m+1, 2n+1).
    This lemma extracts m(k+1) = (2m+1)/g. -/
lemma m_eq_div_gcd
    (m n : ℕ → ℕ)
    (_hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1))
    (k : ℕ) :
    let g := Nat.gcd (2 * m k + 1) (2 * n k + 1)
    m (k + 1) = (2 * m k + 1) / g := by
  intro g
  have hcoprime_k1 : Nat.Coprime (m (k + 1)) (n (k + 1)) := h_coprime (k + 1) (Nat.succ_pos k)
  have hn_pos : 0 < n (k + 1) := hn (k + 1)
  have h2n1_pos : 0 < 2 * n k + 1 := by omega
  have h_eq : (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = ((2 * m k + 1 : ℕ) : ℚ) / ((2 * n k + 1 : ℕ) : ℚ) := by
    have := h_recurrence k
    convert this using 2 <;> simp
  have h := ratio_coprime_implies_div (m (k + 1)) (n (k + 1)) (2 * m k + 1) (2 * n k + 1)
              hn_pos h2n1_pos hcoprime_k1 h_eq
  exact h.1

/-- From the rational equality m(k+1)/n(k+1) = (2m+1)/(2n+1) and coprimality of m(k+1), n(k+1),
    we can derive that m(k+1) = (2m+1)/g and n(k+1) = (2n+1)/g where g = gcd(2m+1, 2n+1).
    This lemma extracts n(k+1) = (2n+1)/g. -/
lemma n_eq_div_gcd
    (m n : ℕ → ℕ)
    (_hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1))
    (k : ℕ) :
    let g := Nat.gcd (2 * m k + 1) (2 * n k + 1)
    n (k + 1) = (2 * n k + 1) / g := by
  intro g
  have hcoprime_k1 : Nat.Coprime (m (k + 1)) (n (k + 1)) := h_coprime (k + 1) (Nat.succ_pos k)
  have hn_pos : 0 < n (k + 1) := hn (k + 1)
  have h2n1_pos : 0 < 2 * n k + 1 := by omega
  have h_eq : (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = ((2 * m k + 1 : ℕ) : ℚ) / ((2 * n k + 1 : ℕ) : ℚ) := by
    have := h_recurrence k
    convert this using 2 <;> simp
  have h := ratio_coprime_implies_div (m (k + 1)) (n (k + 1)) (2 * m k + 1) (2 * n k + 1)
              hn_pos h2n1_pos hcoprime_k1 h_eq
  exact h.2

/-- The difference of divisions equals division of differences when both numerators
    are divisible by the denominator. -/
lemma div_sub_div_eq_sub_div (a b g : ℕ) (hga : g ∣ a) (hgb : g ∣ b) :
    a / g - b / g = (a - b) / g := by
  obtain ⟨ka, hka⟩ := hga
  obtain ⟨kb, hkb⟩ := hgb
  subst hka hkb
  by_cases hg : g = 0
  · simp [hg]
  · simp only [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg)]
    have h1 : g * ka - g * kb = g * (ka - kb) := by rw [Nat.mul_sub]
    rw [h1, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg)]

/-- The key recurrence: |m_{k+1} - n_{k+1}| = 2|m_k - n_k| / g_k.
    This follows from the fact that m_{k+1} = (2m_k + 1)/g_k, n_{k+1} = (2n_k + 1)/g_k
    since the fraction is in lowest terms (m_{k+1} and n_{k+1} are coprime).
    The difference is: m_{k+1} - n_{k+1} = (2m_k + 1 - 2n_k - 1)/g_k = 2(m_k - n_k)/g_k. -/
theorem diff_recurrence
    (m n : ℕ → ℕ)
    (hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1))
    (k : ℕ) :
    let g := Nat.gcd (2 * m k + 1) (2 * n k + 1)
    let diff := fun i => ((m i : ℤ) - (n i : ℤ)).natAbs
    diff (k + 1) = 2 * diff k / g := by
  intro g diff
  have hm_eq : m (k + 1) = (2 * m k + 1) / g := m_eq_div_gcd m n hm hn h_coprime h_recurrence k
  have hn_eq : n (k + 1) = (2 * n k + 1) / g := n_eq_div_gcd m n hm hn h_coprime h_recurrence k
  have hg_dvd_m : g ∣ 2 * m k + 1 := Nat.gcd_dvd_left _ _
  have hg_dvd_n : g ∣ 2 * n k + 1 := Nat.gcd_dvd_right _ _
  by_cases hmn : m k ≥ n k
  ·
    have hmn' : 2 * m k + 1 ≥ 2 * n k + 1 := by omega
    have hmn_div : (2 * m k + 1) / g ≥ (2 * n k + 1) / g := Nat.div_le_div_right hmn'
    have diff_k1_eq : diff (k + 1) = m (k + 1) - n (k + 1) := by
      simp only [diff]
      rw [hm_eq, hn_eq]
      rw [Int.natAbs_natCast_sub_natCast_of_ge hmn_div]
    have diff_k_eq : diff k = m k - n k := by
      simp only [diff]
      rw [Int.natAbs_natCast_sub_natCast_of_ge hmn]
    rw [diff_k1_eq, diff_k_eq, hm_eq, hn_eq]
    rw [div_sub_div_eq_sub_div _ _ _ hg_dvd_m hg_dvd_n]
    congr 1
    omega
  ·
    push_neg at hmn
    have hmn' : 2 * m k + 1 < 2 * n k + 1 := by omega
    have hmn_div : (2 * m k + 1) / g < (2 * n k + 1) / g :=
      Nat.div_lt_div_of_lt_of_dvd hg_dvd_n hmn'
    have diff_k1_eq : diff (k + 1) = n (k + 1) - m (k + 1) := by
      simp only [diff]
      rw [hm_eq, hn_eq]
      rw [Int.natAbs_natCast_sub_natCast_of_le (le_of_lt hmn_div)]
    have diff_k_eq : diff k = n k - m k := by
      simp only [diff]
      rw [Int.natAbs_natCast_sub_natCast_of_le (le_of_lt hmn)]
    rw [diff_k1_eq, diff_k_eq, hm_eq, hn_eq]
    rw [div_sub_div_eq_sub_div _ _ _ hg_dvd_n hg_dvd_m]
    congr 1
    omega

/-- oddPart is odd for nonzero n -/
lemma oddPart_odd (n : ℕ) (hn : n ≠ 0) : Odd (oddPart n) := by
  unfold oddPart
  simp only [hn, ↓reduceIte]
  have h2_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hquot_pos : 0 < n / 2 ^ n.factorization 2 := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h2_dvd)
    (Nat.pow_pos (by norm_num : 0 < 2))
  have hquot_ne_zero : n / 2 ^ n.factorization 2 ≠ 0 := Nat.pos_iff_ne_zero.mp hquot_pos
  have hfact : (n / 2 ^ n.factorization 2).factorization 2 = 0 := by
    rw [Nat.factorization_div h2_dvd]
    simp only [Finsupp.tsub_apply, Nat.Prime.factorization_pow Nat.prime_two,
               Finsupp.single_eq_same, tsub_self]
  have h2_ndvd : ¬ 2 ∣ n / 2 ^ n.factorization 2 := by
    rw [Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hquot_ne_zero]
    omega
  exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h2_ndvd)

/-- Key lemma: n = 2^(v_2(n)) * oddPart n -/
lemma mul_oddPart_eq (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.factorization 2 * oddPart n = n := by
  unfold oddPart
  simp only [hn, ↓reduceIte]
  exact Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)

/-- Key lemma: oddPart(2 * n / g) = oddPart(n) / g when g is odd and divides oddPart(n) -/
lemma oddPart_two_mul_div {n g : ℕ} (hn : n ≠ 0) (hg_pos : 0 < g) (_hg_odd : Odd g)
    (hg_dvd : g ∣ oddPart n) :
    oddPart (2 * n / g) = oddPart n / g := by
  set a := n.factorization 2 with ha_def
  set b := oddPart n with hb_def
  have hn_eq : n = 2 ^ a * b := by
    rw [hb_def]
    exact (mul_oddPart_eq n hn).symm
  obtain ⟨q, hq⟩ := hg_dvd
  have hb_eq : b = g * q := hq
  have hn_eq2 : n = 2 ^ a * g * q := by rw [hn_eq, hb_eq]; ring
  have h2n : 2 * n = 2 ^ (a + 1) * g * q := by rw [hn_eq2, pow_succ']; ring
  have hg_dvd_2n : g ∣ 2 * n := by
    rw [h2n]
    use 2 ^ (a + 1) * q
    ring
  have hdiv : 2 * n / g = 2 ^ (a + 1) * q := by
    rw [h2n]
    have : 2 ^ (a + 1) * g * q = g * (2 ^ (a + 1) * q) := by ring
    rw [this, Nat.mul_div_cancel_left _ hg_pos]
  have hb_odd : Odd b := oddPart_odd n hn
  have hq_odd : Odd q := by rw [hb_eq] at hb_odd; exact Nat.Odd.of_mul_right hb_odd
  by_cases hq_zero : q = 0
  · exfalso
    rw [hq_zero] at hb_eq
    simp at hb_eq
    have hb_pos : 0 < b := by
      rw [hb_def]
      unfold oddPart
      simp only [hn, ↓reduceIte]
      have h1 : 0 < n := Nat.pos_of_ne_zero hn
      have h2 : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
      have h3 : 2 ^ n.factorization 2 ≤ n := Nat.le_of_dvd h1 h2
      have h4 : 0 < 2 ^ n.factorization 2 := Nat.pow_pos (by norm_num : 0 < 2)
      exact Nat.div_pos h3 h4
    omega
  · have hprod_ne_zero : 2 ^ (a + 1) * q ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hq_zero
    have hfact : (2 ^ (a + 1) * q).factorization 2 = a + 1 := by
      rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hq_zero]
      simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
                 Finsupp.single_eq_same]
      have hq_fact : q.factorization 2 = 0 := by
        have h2_ndvd_q : ¬ 2 ∣ q := hq_odd.not_two_dvd_nat
        rw [Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hq_zero] at h2_ndvd_q
        omega
      omega
    have hoddPart_result : oddPart (2 ^ (a + 1) * q) = q := by
      unfold oddPart
      simp only [hprod_ne_zero, ↓reduceIte, hfact]
      exact Nat.mul_div_cancel_left q (pow_pos (by norm_num) (a + 1))
    rw [hdiv, hoddPart_result, hb_eq]
    exact (Nat.mul_div_cancel_left q hg_pos).symm

/-- The oddPart recurrence: b(k+1) = b(k) / g -/
lemma oddPart_recurrence
    (m n : ℕ → ℕ)
    (hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_distinct : m 0 ≠ n 0)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1))
    (k : ℕ) :
    let g := Nat.gcd (2 * m k + 1) (2 * n k + 1)
    let diff := fun i => ((m i : ℤ) - (n i : ℤ)).natAbs
    let b := fun i => oddPart (diff i)
    b (k + 1) = b k / g := by
  intro g diff b
  have hdiff_rec := diff_recurrence m n hm hn h_coprime h_recurrence k
  simp only at hdiff_rec
  have hdiff_ne : diff k ≠ 0 := diff_ne_zero m n hm hn h_distinct h_coprime h_recurrence k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega : 0 < 2 * m k + 1)
  have hg_odd : Odd g := odd_gcd_2m1_2n1 (m k) (n k)
  have hg_dvd_bk : g ∣ b k := gcd_dvd_oddPart m n k
  simp only [b, diff]
  rw [hdiff_rec]
  exact oddPart_two_mul_div hdiff_ne hg_pos hg_odd hg_dvd_bk

/-- The odd part at step k divides the initial odd part. -/
lemma oddPart_divides_initial
    (m n : ℕ → ℕ)
    (hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_distinct : m 0 ≠ n 0)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1))
    (k : ℕ) :
    let diff := fun i => ((m i : ℤ) - (n i : ℤ)).natAbs
    let b := fun i => oddPart (diff i)
    b k ∣ b 0 := by
  intro diff b
  induction k with
  | zero => exact dvd_refl _
  | succ k' ih =>
    have hrec := oddPart_recurrence m n hm hn h_distinct h_coprime h_recurrence k'
    simp only at hrec
    have hg_dvd_bk' : Nat.gcd (2 * m k' + 1) (2 * n k' + 1) ∣ b k' := gcd_dvd_oddPart m n k'
    have hdvd_bk' : b (k' + 1) ∣ b k' := by
      simp only [b, diff]
      rw [hrec]
      exact Nat.div_dvd_of_dvd hg_dvd_bk'
    exact Nat.dvd_trans hdvd_bk' ih

/-- The image of all k under k ↦ b_k is contained in {1, ..., b_0}. -/
theorem oddPart_image_bounded
    (m n : ℕ → ℕ)
    (hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_distinct : m 0 ≠ n 0)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
    let diff := fun i => ((m i : ℤ) - (n i : ℤ)).natAbs
    let b := fun i => oddPart (diff i)
    let b0 := b 0
    ∀ k, b k ∈ Set.Icc 1 b0 := by
  intro diff b b0 k
  have hdiff_ne : diff k ≠ 0 := diff_ne_zero m n hm hn h_distinct h_coprime h_recurrence k
  have hdiff0_ne : diff 0 ≠ 0 := diff_ne_zero m n hm hn h_distinct h_coprime h_recurrence 0
  have hbk_pos : 0 < b k := oddPart_pos hdiff_ne
  have hb0_pos : 0 < b0 := oddPart_pos hdiff0_ne
  have hdvd : b k ∣ b0 := oddPart_divides_initial m n hm hn h_distinct h_coprime h_recurrence k
  rw [Set.mem_Icc]
  exact ⟨hbk_pos, Nat.le_of_dvd hb0_pos hdvd⟩

/-- The sequence (b_k) is non-increasing: b_{k+1} ≤ b_k.
    This follows from b_{k+1} = b_k / g_k where g_k ≥ 1. -/
theorem oddPart_nonincreasing
    (m n : ℕ → ℕ)
    (hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_distinct : m 0 ≠ n 0)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1))
    (k : ℕ) :
    let diff := fun i => ((m i : ℤ) - (n i : ℤ)).natAbs
    let b := fun i => oddPart (diff i)
    b (k + 1) ≤ b k := by
  have hrec := oddPart_recurrence m n hm hn h_distinct h_coprime h_recurrence k
  simp only at hrec ⊢
  rw [hrec]
  exact Nat.div_le_self _ _

/-- When g_k > 1, the odd part strictly decreases: b_{k+1} < b_k.

    Proof:
    - By oddPart_recurrence: b(k+1) = b(k) / g_k
    - By diff_ne_zero + oddPart_pos: b(k) > 0
    - By Nat.div_lt_self with b(k) > 0 and g_k > 1: b(k) / g_k < b(k) -/
lemma oddPart_strict_decrease
    (m n : ℕ → ℕ)
    (hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_distinct : m 0 ≠ n 0)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1))
    (k : ℕ)
    (hgk : Nat.gcd (2 * m k + 1) (2 * n k + 1) > 1) :
    let diff := fun i => ((m i : ℤ) - (n i : ℤ)).natAbs
    let b := fun i => oddPart (diff i)
    b (k + 1) < b k := by
  intro diff b
  have hrec := oddPart_recurrence m n hm hn h_distinct h_coprime h_recurrence k
  simp only at hrec ⊢
  show oddPart (diff (k + 1)) < oddPart (diff k)
  rw [show diff (k + 1) = ((m (k + 1) : ℤ) - (n (k + 1) : ℤ)).natAbs from rfl]
  rw [show diff k = ((m k : ℤ) - (n k : ℤ)).natAbs from rfl]
  rw [hrec]
  have hdiff_ne : ((m k : ℤ) - (n k : ℤ)).natAbs ≠ 0 :=
    diff_ne_zero m n hm hn h_distinct h_coprime h_recurrence k
  have hb_pos : 0 < oddPart ((m k : ℤ) - (n k : ℤ)).natAbs := oddPart_pos hdiff_ne
  exact Nat.div_lt_self hb_pos hgk

/-- The sequence b is antitone (non-increasing).
    This follows from oddPart_nonincreasing by induction using antitone_iff_forall_lt. -/
lemma b_antitone
    (m n : ℕ → ℕ)
    (hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_distinct : m 0 ≠ n 0)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
    let diff := fun i => ((m i : ℤ) - (n i : ℤ)).natAbs
    let b := fun i => oddPart (diff i)
    Antitone b := by
  intro diff b
  have hstep : ∀ k, b (k + 1) ≤ b k :=
    fun k => oddPart_nonincreasing m n hm hn h_distinct h_coprime h_recurrence k
  rw [antitone_iff_forall_lt]
  intro i j hij
  induction hij with
  | refl => exact hstep i
  | step _ ih => exact le_trans (hstep _) ih

/-- The map k ↦ b_k is injective on the "bad" set S = {k : gcd(2m_k+1, 2n_k+1) ≠ 1}.

    Proof: Let k₁ < k₂ both be in S.
    - Since k₁ ∈ S, g_{k₁} ≠ 1, hence g_{k₁} > 1 (gcd is always ≥ 1)
    - By oddPart_strict_decrease: b_{k₁+1} < b_{k₁}
    - Since (b_j) is non-increasing: b_{k₂} ≤ b_{k₁+1} (using k₁ + 1 ≤ k₂)
    - Therefore b_{k₂} ≤ b_{k₁+1} < b_{k₁}, so b_{k₁} ≠ b_{k₂}.

    The symmetric case k₂ < k₁ works similarly using k₂ ∈ S. -/
theorem injOn_oddPart_bad_set
    (m n : ℕ → ℕ)
    (hm : ∀ k : ℕ, 0 < m k)
    (hn : ∀ k : ℕ, 0 < n k)
    (h_distinct : m 0 ≠ n 0)
    (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
    (h_recurrence : ∀ k : ℕ,
      (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
    let diff := fun i => ((m i : ℤ) - (n i : ℤ)).natAbs
    let b := fun i => oddPart (diff i)
    let S := {k : ℕ | Nat.gcd (2 * m k + 1) (2 * n k + 1) ≠ 1}
    Set.InjOn b S := by
  intro diff b S
  have hantitone : Antitone b := b_antitone m n hm hn h_distinct h_coprime h_recurrence
  intro k₁ hk₁ k₂ hk₂ hbeq
  by_contra hne
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  ·
    have hgcd_ne_one : Nat.gcd (2 * m k₁ + 1) (2 * n k₁ + 1) ≠ 1 := hk₁
    have hgcd_pos : 0 < Nat.gcd (2 * m k₁ + 1) (2 * n k₁ + 1) :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    have hgcd_gt_one : Nat.gcd (2 * m k₁ + 1) (2 * n k₁ + 1) > 1 := by omega
    have hstrict : b (k₁ + 1) < b k₁ :=
      oddPart_strict_decrease m n hm hn h_distinct h_coprime h_recurrence k₁ hgcd_gt_one
    have hle : b k₂ ≤ b (k₁ + 1) := hantitone (Nat.succ_le_of_lt hlt)
    have hlt' : b k₂ < b k₁ := lt_of_le_of_lt hle hstrict
    omega
  · exact hne heq
  · have hgcd_ne_one : Nat.gcd (2 * m k₂ + 1) (2 * n k₂ + 1) ≠ 1 := hk₂
    have hgcd_pos : 0 < Nat.gcd (2 * m k₂ + 1) (2 * n k₂ + 1) :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    have hgcd_gt_one : Nat.gcd (2 * m k₂ + 1) (2 * n k₂ + 1) > 1 := by omega
    have hstrict : b (k₂ + 1) < b k₂ :=
      oddPart_strict_decrease m n hm hn h_distinct h_coprime h_recurrence k₂ hgcd_gt_one
    have hle : b k₁ ≤ b (k₂ + 1) := hantitone (Nat.succ_le_of_lt hgt)
    have hlt' : b k₁ < b k₂ := lt_of_le_of_lt hle hstrict
    omega

/--
Let $m_0$ and $n_0$ be distinct positive integers. For every positive integer $k$,
define $m_k$ and $n_k$ to be the relatively prime positive integers such that
$$\frac{m_k}{n_k} = \frac{2m_{k-1} + 1}{2n_{k-1} + 1}.$$
Prove that $2m_k + 1$ and $2n_k + 1$ are relatively prime for all but finitely many
positive integers $k$.
-/
theorem putnam_2025_a1
  (m n : ℕ → ℕ)
  (hm : ∀ k : ℕ, 0 < m k)
  (hn : ∀ k : ℕ, 0 < n k)
  (h_distinct : m 0 ≠ n 0)
  (h_coprime : ∀ k : ℕ, 0 < k → Nat.Coprime (m k) (n k))
  (h_recurrence : ∀ k : ℕ,
    (m (k + 1) : ℚ) / (n (k + 1) : ℚ) = (2 * (m k : ℚ) + 1) / (2 * (n k : ℚ) + 1)) :
  {k : ℕ | ¬Nat.Coprime (2 * m k + 1) (2 * n k + 1)}.Finite := by
  have bad_eq : {k : ℕ | ¬Nat.Coprime (2 * m k + 1) (2 * n k + 1)} =
                {k : ℕ | Nat.gcd (2 * m k + 1) (2 * n k + 1) ≠ 1} := by
    ext k
    simp only [Set.mem_setOf_eq, Nat.Coprime, ne_eq]
  rw [bad_eq]

  let diff : ℕ → ℕ := fun k => ((m k : ℤ) - (n k : ℤ)).natAbs
  let b : ℕ → ℕ := fun k => oddPart (diff k)
  let b0 := b 0
  let S := {k : ℕ | Nat.gcd (2 * m k + 1) (2 * n k + 1) ≠ 1}

  have himage_bdd : b '' S ⊆ Set.Icc 1 b0 := by
    intro y hy
    obtain ⟨k, _, hbk⟩ := hy
    rw [← hbk]
    exact oddPart_image_bounded m n hm hn h_distinct h_coprime h_recurrence k

  have hIcc_finite : (Set.Icc 1 b0).Finite := Set.finite_Icc 1 b0

  have himage_finite : (b '' S).Finite := Set.Finite.subset hIcc_finite himage_bdd

  have hinj : Set.InjOn b S := injOn_oddPart_bad_set m n hm hn h_distinct h_coprime h_recurrence

  exact Set.Finite.of_finite_image himage_finite hinj
