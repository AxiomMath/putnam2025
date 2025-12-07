import Mathlib

open Real

open Real Set

noncomputable abbrev putnam_2025_a2_solution : ℝ × ℝ := (1 / π, 4 / π ^ 2)

theorem lower_bound_of_upper_set (b' : ℝ)
    (hb' : b' ∈ {b : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b * x * (π - x)}) :
    4 / π ^ 2 ≤ b' := by
  have h_pi_div_two_in_Icc : (Real.pi / 2 : ℝ) ∈ Set.Icc 0 Real.pi := by
    constructor
    ·
      linarith [Real.pi_pos]
    ·
      linarith [Real.pi_pos, Real.pi_gt_three]

  have h_sin_pi_div_two : Real.sin (Real.pi / 2) = 1 := by
    norm_num [Real.sin_pi_div_two]

  have h_main_ineq : (1 : ℝ) ≤ b' * (Real.pi / 2) * (Real.pi - Real.pi / 2) := by
    have h₁ : Real.sin (Real.pi / 2) ≤ b' * (Real.pi / 2) * (Real.pi - Real.pi / 2) := by
      have h₂ : ∀ x ∈ Set.Icc 0 Real.pi, Real.sin x ≤ b' * x * (Real.pi - x) := hb'
      have h₃ : Real.sin (Real.pi / 2) ≤ b' * (Real.pi / 2) * (Real.pi - Real.pi / 2) :=
        h₂ (Real.pi / 2) h_pi_div_two_in_Icc
      exact h₃
    linarith

  have h_simplify : (1 : ℝ) ≤ b' * (Real.pi ^ 2 / 4) := by
    have h₁ : (1 : ℝ) ≤ b' * (Real.pi / 2) * (Real.pi - Real.pi / 2) := h_main_ineq
    have h₂ : b' * (Real.pi / 2) * (Real.pi - Real.pi / 2) = b' * (Real.pi ^ 2 / 4) := by
      have h₃ : (Real.pi - Real.pi / 2 : ℝ) = Real.pi / 2 := by
        ring
      rw [h₃]
      ring_nf
    rw [h₂] at h₁
    linarith

  have h_final : 4 / Real.pi ^ 2 ≤ b' := by
    have h₄ : 4 / Real.pi ^ 2 ≤ b' := by
      calc
        4 / Real.pi ^ 2 = (4 : ℝ) / Real.pi ^ 2 := by ring
        _ ≤ b' := by
          have h₈ : (4 : ℝ) / Real.pi ^ 2 ≤ b' := by
            calc
              (4 : ℝ) / Real.pi ^ 2 = 4 / Real.pi ^ 2 := by ring
              _ = 1 / (Real.pi ^ 2 / 4) := by
                field_simp
              _ ≤ b' := by
                have h₉ : 0 < Real.pi ^ 2 / 4 := by positivity
                calc
                  1 / (Real.pi ^ 2 / 4) ≤ (b' * (Real.pi ^ 2 / 4)) / (Real.pi ^ 2 / 4) := by
                    gcongr
                  _ = b' := by
                    field_simp [h₉.ne']
          exact h₈
    exact h₄

  exact h_final

theorem upper_bound_of_lower_set (a' : ℝ)
    (ha' : a' ∈ {a : ℝ | ∀ x ∈ Set.Icc 0 π, a * x * (π - x) ≤ sin x}) :
    a' ≤ 1 / π := by
  have h_main : a' ≤ 1 / π := by
    by_contra h
    have h₁ : a' > 1 / π := by linarith
    have h₂ : a' > 0 := by
      have : (1 : ℝ) / π > 0 := by positivity
      linarith
    have h₃ : 0 < π - 1 / a' := by
      have h₄ : 1 / a' < π := by
        have h₁₀ : 1 / a' < π := by
          calc
            1 / a' < 1 / (1 / π) := by
              apply one_div_lt_one_div_of_lt
              · positivity
              · linarith
            _ = π := by field_simp
        exact h₁₀
      linarith
    have h₅ : (π - 1 / a') / 2 < π / 2 := by
      have h₇ : 0 < 1 / a' := by
        have : 0 < a' := h₂
        positivity
      linarith
    have h₆ : (π - 1 / a') / 2 ∈ Set.Icc 0 π := by
      constructor
      ·
        linarith
      ·
        linarith
    have h₇ : a' * ((π - 1 / a') / 2) * (π - (π - 1 / a') / 2) > ((π - 1 / a') / 2) := by
      have h₁₀ : π - (π - 1 / a') / 2 = (π + 1 / a') / 2 := by
        ring
      have h₁₁ : a' * (π - (π - 1 / a') / 2) = (a' * π + 1) / 2 := by
        rw [h₁₀]
        field_simp
        ring
      have h₁₂ : (a' * π + 1) / 2 > 1 := by
        have h₁₃ : a' * π > 1 := by
          have h₁₅ : 0 < π := by linarith [Real.pi_pos]
          have h₁₆ : a' * π > 1 := by
            calc
              a' * π > (1 / π) * π := by gcongr
              _ = 1 := by field_simp [h₁₅.ne']
          exact h₁₆
        linarith
      calc
        a' * ((π - 1 / a') / 2) * (π - (π - 1 / a') / 2) = ((π - 1 / a') / 2) * (a' * (π - (π - 1 / a') / 2)) := by ring
        _ = ((π - 1 / a') / 2) * ((a' * π + 1) / 2) := by rw [h₁₁]
        _ > ((π - 1 / a') / 2) * 1 := by
          nlinarith
        _ = ((π - 1 / a') / 2) := by ring
    have h₈ : a' * ((π - 1 / a') / 2) * (π - (π - 1 / a') / 2) ≤ Real.sin ((π - 1 / a') / 2) := by
      have h₉ : a' * ((π - 1 / a') / 2) * (π - (π - 1 / a') / 2) ≤ Real.sin ((π - 1 / a') / 2) := by
        have h₁₀ : ((π - 1 / a') / 2) ∈ Set.Icc 0 π := h₆
        have h₁₁ : a' * ((π - 1 / a') / 2) * (π - ((π - 1 / a') / 2)) ≤ Real.sin ((π - 1 / a') / 2) := ha' (((π - 1 / a') / 2)) h₁₀
        exact h₁₁
      exact h₉
    have h₉ : Real.sin ((π - 1 / a') / 2) < ((π - 1 / a') / 2) := by
      have h₁₂ : Real.sin ((π - 1 / a') / 2) < (π - 1 / a') / 2 := by
        have h₁₃ : Real.sin ((π - 1 / a') / 2) < (π - 1 / a') / 2 := by
          apply Real.sin_lt
          linarith [Real.pi_pos, Real.pi_div_two_pos]
        exact h₁₃
      exact h₁₂
    linarith
  exact h_main

/-- Cosine lies above its secant line from (0, 1) to (π/2, 0).
    This follows from the concavity of cos on [-π/2, π/2]. -/
lemma cos_ge_secant (x : ℝ) (hx0 : 0 ≤ x) (hxπ2 : x ≤ π / 2) :
    cos x ≥ 1 - 2 * x / π := by
  have hπ_pos : (0 : ℝ) < π := pi_pos
  have hπ2_pos : 0 < π / 2 := by positivity
  have hconcave : ConcaveOn ℝ (Icc (-(π/2)) (π/2)) cos := strictConcaveOn_cos_Icc.concaveOn
  have h0_mem : (0 : ℝ) ∈ Icc (-(π/2)) (π/2) := by constructor <;> linarith [hπ2_pos]
  have hπ2_mem : π / 2 ∈ Icc (-(π/2)) (π/2) := by constructor <;> linarith [hπ2_pos]
  have ha : 0 ≤ 1 - 2 * x / π := by
    have h1 : 2 * x ≤ π := by linarith
    have h2 : 2 * x / π ≤ 1 := by
      rw [div_le_one hπ_pos]
      exact h1
    linarith
  have hb : 0 ≤ 2 * x / π := by positivity
  have hab : (1 - 2 * x / π) + 2 * x / π = 1 := by ring
  have key := hconcave.2 h0_mem hπ2_mem ha hb hab
  simp only [cos_zero, cos_pi_div_two, smul_eq_mul, mul_one, mul_zero, add_zero] at key
  have harg : 0 + 2 * x / π * (π / 2) = x := by field_simp
  rw [harg] at key
  exact key

/-- Helper: Lower bound for x ∈ [0, π/2] -/
lemma lower_bound_ineq_left (x : ℝ) (hx0 : 0 ≤ x) (hxπ2 : x ≤ π / 2) :
    (1 / π) * x * (π - x) ≤ sin x := by
  have hπ_ne : π ≠ 0 := pi_ne_zero

  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp

  suffices h : 0 ≤ sin x - x + x^2 / π by
    calc (1 / π) * x * (π - x) = x - x^2 / π := by field_simp; ring
      _ ≤ sin x := by linarith

  have hderiv_nonneg : ∀ t ∈ interior (Icc 0 x), 0 ≤ deriv (fun t => sin t - t + t^2 / π) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc 0 (π / 2) := ⟨le_of_lt ht.1, (le_of_lt ht.2).trans hxπ2⟩
    have hderiv_val : deriv (fun t => sin t - t + t^2 / π) t = cos t - 1 + 2 * t / π := by
      have hd1 : HasDerivAt sin (cos t) t := hasDerivAt_sin t
      have hd2 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
      have hd3 : HasDerivAt (fun t : ℝ => t^2) (2 * t) t := by
        have := hasDerivAt_pow 2 t
        simp at this
        exact this
      have hd4 : HasDerivAt (fun t : ℝ => t^2 / π) (2 * t / π) t := hd3.div_const π
      have hd5 : HasDerivAt (fun t => sin t - t) (cos t - 1) t := hd1.sub hd2
      have hd6 : HasDerivAt (fun t => sin t - t + t^2 / π) (cos t - 1 + 2 * t / π) t := hd5.add hd4
      exact hd6.deriv
    rw [hderiv_val]
    have := cos_ge_secant t ht'.1 ht'.2
    linarith

  have hcont : ContinuousOn (fun t => sin t - t + t^2 / π) (Icc 0 x) :=
    (continuous_sin.sub continuous_id).add (continuous_pow 2 |>.div_const π) |>.continuousOn

  have hdiff : DifferentiableOn ℝ (fun t => sin t - t + t^2 / π) (interior (Icc 0 x)) := by
    apply DifferentiableOn.add
    · apply DifferentiableOn.sub
      · exact differentiable_sin.differentiableOn
      · exact differentiable_id.differentiableOn
    · exact (differentiable_pow 2).div_const π |>.differentiableOn

  have hmono : MonotoneOn (fun t => sin t - t + t^2 / π) (Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff hderiv_nonneg

  have h0_mem : (0 : ℝ) ∈ Icc 0 x := ⟨le_refl 0, le_of_lt hx_pos⟩
  have hx_mem : x ∈ Icc 0 x := ⟨le_of_lt hx_pos, le_refl x⟩

  have := hmono h0_mem hx_mem (le_of_lt hx_pos)
  simp only [sin_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at this
  exact this

/-- Helper: Lower bound for x ∈ (π/2, π] using symmetry -/
lemma lower_bound_ineq_right (x : ℝ) (hxπ2 : π / 2 < x) (hxπ : x ≤ π) :
    (1 / π) * x * (π - x) ≤ sin x := by
  have hy0 : 0 ≤ π - x := by linarith
  have hyπ2 : π - x ≤ π / 2 := by linarith [pi_pos]
  have hsin_sym : sin x = sin (π - x) := (sin_pi_sub x).symm
  have hlhs_sym : (1 / π) * x * (π - x) = (1 / π) * (π - x) * (π - (π - x)) := by ring
  rw [hsin_sym, hlhs_sym]
  exact lower_bound_ineq_left (π - x) hy0 hyπ2

/-- The lower bound inequality: (1/π) · x · (π - x) ≤ sin(x) for all x ∈ [0, π]. -/
theorem lower_bound_ineq (x : ℝ) (hx : x ∈ Set.Icc 0 π) :
    (1 / π) * x * (π - x) ≤ sin x := by
  rcases hx with ⟨hx0, hxπ⟩
  by_cases hxmid : x ≤ π / 2
  · exact lower_bound_ineq_left x hx0 hxmid
  · push_neg at hxmid
    exact lower_bound_ineq_right x hxmid hxπ

/-- 1/π is in the set of valid lower bounds.
    This follows directly from lower_bound_ineq. -/
lemma one_div_pi_mem_lower_set :
    (1 / π) ∈ {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} := by
  intro x hx
  exact lower_bound_ineq x hx

/-- 1/π is the greatest element of the set of valid lower bounds.

    Proof: By one_div_pi_mem_lower_set, 1/π is in the set.
    By upper_bound_of_lower_set, every element of the set is ≤ 1/π.
    Therefore 1/π is the greatest element. -/
lemma isGreatest_lower_bound :
    IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} (1 / π) := by
  constructor
  · exact one_div_pi_mem_lower_set
  · intro a' ha'
    exact upper_bound_of_lower_set a' ha'

/-- The auxiliary function h(y) = cos(y) - 1 + (4/π²)y² -/
noncomputable def h (y : ℝ) : ℝ := cos y - 1 + (4 / π ^ 2) * y ^ 2

/-- h(0) = 0 -/
lemma h_zero : h 0 = 0 := by
  simp only [h, cos_zero, mul_zero, sq, add_zero, sub_self]

/-- h(π/2) = 0 -/
lemma h_pi_div_two : h (π / 2) = 0 := by
  unfold h
  rw [cos_pi_div_two]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- h is differentiable -/
lemma h_differentiable : Differentiable ℝ h := by
  unfold h
  fun_prop

/-- h is continuous -/
lemma h_continuous : Continuous h := h_differentiable.continuous

/-- The derivative of h is h'(y) = -sin(y) + (8/π²)y -/
lemma h_deriv (y : ℝ) : deriv h y = -sin y + (8 / π ^ 2) * y := by
  have h1 : HasDerivAt (fun y => cos y) (-sin y) y := hasDerivAt_cos y
  have h2 : HasDerivAt (fun _ => (1 : ℝ)) 0 y := hasDerivAt_const y 1
  have h3 : HasDerivAt (fun y => y ^ 2) (2 * y) y := by
    have := hasDerivAt_pow 2 y
    simp only [Nat.cast_ofNat, Nat.sub_self, pow_zero, mul_one] at this
    convert this using 1
    ring
  have h4 : HasDerivAt (fun y => cos y - 1) (-sin y) y := by
    have := h1.sub h2
    simp at this
    exact this
  have h5 : HasDerivAt (fun y => (4 / π ^ 2) * y ^ 2) ((4 / π ^ 2) * (2 * y)) y := h3.const_mul _
  have h6 : HasDerivAt h (-sin y + (4 / π ^ 2) * (2 * y)) y := by
    unfold h
    exact h4.add h5
  rw [h6.deriv]
  ring

/-- h'' = -cos + 8/π² -/
lemma h_second_deriv (y : ℝ) : deriv (deriv h) y = -cos y + 8 / π ^ 2 := by
  have heq : deriv h = fun y => -sin y + (8 / π ^ 2) * y := funext h_deriv
  rw [heq]
  have hsin : HasDerivAt (fun y => -sin y) (-cos y) y := (hasDerivAt_sin y).neg
  have hlin : HasDerivAt (fun y => (8 / π ^ 2) * y) (8 / π ^ 2) y := by
    convert (hasDerivAt_id y).const_mul (8 / π ^ 2) using 1
    ring
  have hsum : HasDerivAt (fun y => -sin y + (8 / π ^ 2) * y) (-cos y + (8 / π ^ 2)) y := hsin.add hlin
  rw [hsum.deriv]

/-- At a critical point y ∈ (0, π/2), sin(y) = (8/π²)y -/
lemma critical_point_eq (y : ℝ) (_hy : y ∈ Ioo 0 (π / 2)) (hcrit : deriv h y = 0) :
    sin y = (8 / π ^ 2) * y := by
  rw [h_deriv] at hcrit
  linarith

/-- Key lemma: At any critical point y ∈ (0, π/2), we have cos(y) < 8/π².
    This implies h''(y) = -cos(y) + 8/π² > 0, so y is a local minimum. -/
lemma cos_lt_at_critical (y : ℝ) (hy : y ∈ Ioo 0 (π / 2))
    (hcrit : deriv h y = 0) : cos y < 8 / π ^ 2 := by
  have hsin_eq : sin y = (8 / π ^ 2) * y := critical_point_eq y hy hcrit
  have hy_pos : 0 < y := hy.1
  have hy_lt_pi2 : y < π / 2 := hy.2

  have hsinc_gt_cos : sin y / y > cos y := by
    have hf_pos : sin y - y * cos y > 0 := by
      have hf : ∀ t ∈ Icc (0 : ℝ) y, HasDerivAt (fun u => sin u - u * cos u) (t * sin t) t := by
        intro t _
        have h1 : HasDerivAt sin (cos t) t := hasDerivAt_sin t
        have h2 : HasDerivAt (fun u => u * cos u) (cos t + t * (-sin t)) t := by
          have := HasDerivAt.mul (hasDerivAt_id t) (hasDerivAt_cos t)
          simp only [id_eq, one_mul] at this
          exact this
        have := h1.sub h2
        convert this using 1
        ring
      have hmono : StrictMonoOn (fun t => sin t - t * cos t) (Icc 0 y) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc 0 y)
        · fun_prop
        intro t ht
        rw [interior_Icc] at ht
        have ht_pos : t > 0 := ht.1
        have ht_lt_y : t < y := ht.2
        have ht_lt_pi : t < π := by linarith [hy_lt_pi2, pi_pos]
        have hsin_t_pos : sin t > 0 := sin_pos_of_pos_of_lt_pi ht_pos ht_lt_pi
        have := (hf t (Ioo_subset_Icc_self ht)).deriv
        rw [this]
        exact mul_pos ht_pos hsin_t_pos
      have h0_mem : (0 : ℝ) ∈ Icc 0 y := ⟨le_refl _, le_of_lt hy_pos⟩
      have hy_mem : y ∈ Icc 0 y := ⟨le_of_lt hy_pos, le_refl _⟩
      have := hmono h0_mem hy_mem hy_pos
      simp only [sin_zero, mul_zero, cos_zero, sub_zero] at this
      linarith
    have h2 : sin y / y > cos y := by
      rw [gt_iff_lt, ← sub_pos]
      have : sin y / y - cos y = (sin y - y * cos y) / y := by field_simp
      rw [this]
      exact div_pos hf_pos hy_pos
    exact h2

  have hsinc_eq : sin y / y = 8 / π ^ 2 := by
    rw [hsin_eq]
    field_simp
    ring
  linarith

/-- Key lemma: At any critical point y ∈ (0, π/2), we have h''(y) > 0.
    This means the critical point is a local minimum, not a maximum. -/
lemma h_second_deriv_pos_at_critical (y : ℝ) (hy : y ∈ Ioo 0 (π / 2))
    (hcrit : deriv h y = 0) : 0 < deriv (deriv h) y := by
  rw [h_second_deriv]
  have hcos_lt : cos y < 8 / π ^ 2 := cos_lt_at_critical y hy hcrit
  linarith

/-- h achieves its maximum on [0, π/2] -/
lemma h_achieves_max : ∃ y_max ∈ Icc 0 (π / 2), IsMaxOn h (Icc 0 (π / 2)) y_max := by
  have hcomp : IsCompact (Icc (0 : ℝ) (π / 2)) := isCompact_Icc
  have hne : (Icc (0 : ℝ) (π / 2)).Nonempty := ⟨0, by constructor <;> linarith [pi_pos]⟩
  exact hcomp.exists_isMaxOn hne h_continuous.continuousOn

/-- The key lemma: h(y) ≤ 0 for all y ∈ [0, π/2]. -/
lemma h_nonpos_on_Icc : ∀ y ∈ Icc 0 (π / 2), h y ≤ 0 := by
  intro y hy
  obtain ⟨y_max, hy_max_mem, hy_max_is_max⟩ := h_achieves_max
  have hle : h y ≤ h y_max := hy_max_is_max hy

  by_cases hmax_bdry : y_max = 0 ∨ y_max = π / 2
  · cases hmax_bdry with
    | inl h0 => rw [h0, h_zero] at hle; exact hle
    | inr hpi => rw [hpi, h_pi_div_two] at hle; exact hle
  · push_neg at hmax_bdry
    have hy_max_interior : y_max ∈ Ioo 0 (π / 2) := ⟨
      lt_of_le_of_ne hy_max_mem.1 (Ne.symm hmax_bdry.1),
      lt_of_le_of_ne hy_max_mem.2 hmax_bdry.2⟩

    have hlocal_max : IsLocalMax h y_max :=
      hy_max_is_max.isLocalMax (Icc_mem_nhds hy_max_interior.1 hy_max_interior.2)

    have hderiv_zero : deriv h y_max = 0 := hlocal_max.deriv_eq_zero

    have h_second_pos : 0 < deriv (deriv h) y_max :=
      h_second_deriv_pos_at_critical y_max hy_max_interior hderiv_zero

    exfalso

    have h_deriv_cont : Continuous (deriv h) := by
      have heq : deriv h = fun y => -sin y + (8 / π ^ 2) * y := funext h_deriv
      rw [heq]; fun_prop

    have h_second_deriv_cont : Continuous (deriv (deriv h)) := by
      have heq : deriv (deriv h) = fun y => -cos y + 8 / π ^ 2 := funext h_second_deriv
      rw [heq]; fun_prop

    obtain ⟨δ, hδ_pos, hδ_deriv⟩ := Metric.continuousAt_iff.mp
      h_second_deriv_cont.continuousAt (deriv (deriv h) y_max / 2) (by linarith)

    have hy_max_pos : 0 < y_max := hy_max_interior.1
    let y' := y_max - min (δ/2) (y_max/2)

    have hy'_lt : y' < y_max := by
      simp only [y']
      have : 0 < min (δ/2) (y_max/2) := lt_min (by linarith) (by linarith)
      linarith

    have hy'_pos : 0 < y' := by
      simp only [y']
      have hmin_le : min (δ/2) (y_max/2) ≤ y_max/2 := min_le_right _ _
      linarith

    have h'_strictMono : StrictMonoOn (deriv h) (Icc y' y_max) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc y' y_max)
      · exact h_deriv_cont.continuousOn
      · intro z hz
        rw [interior_Icc] at hz
        have hz_in_ball : dist z y_max < δ := by
          rw [Real.dist_eq]
          have : z - y_max < 0 := by linarith [hz.2]
          rw [abs_of_neg this]
          calc -(z - y_max) = y_max - z := by ring
            _ < y_max - y' := by linarith [hz.1]
            _ = min (δ/2) (y_max/2) := by simp only [y']; ring
            _ ≤ δ/2 := min_le_left _ _
            _ < δ := by linarith
        have := hδ_deriv hz_in_ball
        rw [Real.dist_eq, abs_sub_lt_iff] at this
        linarith

    have h_at_y'_in_interval : y' ∈ Icc 0 (π / 2) := ⟨le_of_lt hy'_pos, le_of_lt (lt_of_lt_of_le hy'_lt hy_max_mem.2)⟩

    have h_y'_gt : h y' > h y_max := by
      have hcont_on : ContinuousOn h (Icc y' y_max) := h_differentiable.continuous.continuousOn
      have hdiff_on : DifferentiableOn ℝ h (Ioo y' y_max) := h_differentiable.differentiableOn
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope h hy'_lt hcont_on hdiff_on

      have hc'_neg : deriv h c < 0 := by
        have hc_mem' : c ∈ Icc y' y_max := Ioo_subset_Icc_self hc_mem
        have hymax_mem : y_max ∈ Icc y' y_max := ⟨le_of_lt hy'_lt, le_refl _⟩
        calc deriv h c < deriv h y_max := h'_strictMono hc_mem' hymax_mem hc_mem.2
          _ = 0 := hderiv_zero

      have hpos : y_max - y' > 0 := by linarith
      have hdiff_eq : h y_max - h y' = deriv h c * (y_max - y') := by
        have hne : y_max - y' ≠ 0 := by linarith
        field_simp [hne] at hc_eq ⊢
        linarith
      have hneg : h y_max - h y' < 0 := by rw [hdiff_eq]; exact mul_neg_of_neg_of_pos hc'_neg hpos
      linarith

    have h_y'_le : h y' ≤ h y_max := hy_max_is_max h_at_y'_in_interval
    linarith

theorem cos_le_one_sub_four_div_pi_sq_mul_sq (y : ℝ) (hy : y ∈ Icc 0 (π / 2)) :
    cos y ≤ 1 - (4 / π ^ 2) * y ^ 2 := by
  have := h_nonpos_on_Icc y hy
  unfold h at this
  linarith

/-- The upper bound holds on [0, π/2]. -/
lemma upper_bound_first_half (x : ℝ) (hx : x ∈ Icc 0 (π / 2)) :
    sin x ≤ (4 / π ^ 2) * x * (π - x) := by
  let y := π / 2 - x
  have hy_mem : y ∈ Icc 0 (π / 2) := by
    constructor
    · simp only [y]; linarith [hx.2]
    · simp only [y]; linarith [hx.1]
  have hsin : sin x = cos y := by
    simp only [y]
    rw [cos_pi_div_two_sub]
  have hrhs : (4 / π ^ 2) * x * (π - x) = 1 - (4 / π ^ 2) * y ^ 2 := by
    simp only [y]
    have hp : π ≠ 0 := pi_ne_zero
    have hp2 : π ^ 2 ≠ 0 := pow_ne_zero 2 hp
    field_simp
    ring
  rw [hsin, hrhs]
  exact cos_le_one_sub_four_div_pi_sq_mul_sq y hy_mem

/-- The upper bound holds on [π/2, π]. -/
lemma upper_bound_second_half (x : ℝ) (hx : x ∈ Icc (π / 2) π) :
    sin x ≤ (4 / π ^ 2) * x * (π - x) := by
  let y := x - π / 2
  have hy_mem : y ∈ Icc 0 (π / 2) := by
    constructor
    · simp only [y]; linarith [hx.1]
    · simp only [y]; linarith [hx.2]
  have hsin : sin x = cos y := by
    simp only [y]
    have : x = π / 2 + (x - π / 2) := by ring
    rw [this, sin_add, sin_pi_div_two, cos_pi_div_two]
    ring
  have hrhs : (4 / π ^ 2) * x * (π - x) = 1 - (4 / π ^ 2) * y ^ 2 := by
    simp only [y]
    have hp : π ≠ 0 := pi_ne_zero
    have hp2 : π ^ 2 ≠ 0 := pow_ne_zero 2 hp
    field_simp
    ring
  rw [hsin, hrhs]
  exact cos_le_one_sub_four_div_pi_sq_mul_sq y hy_mem

/-- The upper bound inequality: sin(x) ≤ (4/π²) · x · (π - x) for all x ∈ [0, π]. -/
lemma upper_bound_ineq (x : ℝ) (hx : x ∈ Set.Icc 0 π) :
    sin x ≤ (4 / π ^ 2) * x * (π - x) := by
  obtain ⟨hx0, hxpi⟩ := hx
  rcases le_or_gt x (π / 2) with hle | hgt
  · exact upper_bound_first_half x ⟨hx0, hle⟩
  · exact upper_bound_second_half x ⟨le_of_lt hgt, hxpi⟩

/-- 4/π² is in the set of valid upper bounds.
    This follows directly from upper_bound_ineq. -/
lemma four_div_pi_sq_mem_upper_set :
    (4 / π ^ 2) ∈ {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} := by
  intro x hx
  exact upper_bound_ineq x hx

/-- 4/π² is the least element of the set of valid upper bounds.

    Proof: By four_div_pi_sq_mem_upper_set, 4/π² is in the set.
    By lower_bound_of_upper_set, every element of the set is ≥ 4/π².
    Therefore 4/π² is the least element. -/
lemma isLeast_upper_bound :
    IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} (4 / π ^ 2) := by
  constructor
  · exact four_div_pi_sq_mem_upper_set
  · intro b' hb'
    exact lower_bound_of_upper_set b' hb'

theorem putnam_2025_a2 (a b : ℝ) :
    ((a, b) = putnam_2025_a2_solution) ↔
    (IsGreatest {a' : ℝ | ∀ x ∈ Set.Icc 0 π, a' * x * (π - x) ≤ sin x} a ∧
     IsLeast {b' : ℝ | ∀ x ∈ Set.Icc 0 π, sin x ≤ b' * x * (π - x)} b) := by
  constructor
  ·
    intro h
    simp only [Prod.mk.injEq, putnam_2025_a2_solution] at h
    obtain ⟨ha, hb⟩ := h
    rw [ha, hb]
    exact ⟨isGreatest_lower_bound, isLeast_upper_bound⟩
  ·
    intro ⟨ha_greatest, hb_least⟩
    have ha : a = 1 / π := by
      apply le_antisymm
      · exact upper_bound_of_lower_set a ha_greatest.1
      · exact ha_greatest.2 one_div_pi_mem_lower_set
    have hb : b = 4 / π ^ 2 := by
      apply le_antisymm
      · exact hb_least.2 four_div_pi_sq_mem_upper_set
      · exact lower_bound_of_upper_set b hb_least.1
    simp only [Prod.mk.injEq, putnam_2025_a2_solution]
    exact ⟨ha, hb⟩
