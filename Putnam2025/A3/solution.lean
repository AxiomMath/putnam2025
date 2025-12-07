import Mathlib

open Finset Function

abbrev GameString (n : ℕ) := Fin n → Fin 3

abbrev initialState (n : ℕ) : GameString n := fun _ => 0

abbrev isValidMove {n : ℕ} (s1 s2 : GameString n) : Prop :=
  (∃! i : Fin n, s1 i ≠ s2 i) ∧
  ∀ i : Fin n, s1 i ≠ s2 i →
    ((s1 i).val + 1 = (s2 i).val ∨ (s2 i).val + 1 = (s1 i).val)

abbrev IsValidGamePlay {n : ℕ} (play : List (GameString n)) : Prop :=
  play.Chain isValidMove (initialState n) ∧
  (initialState n :: play).Nodup

abbrev IsMaximalPlay {n : ℕ} (play : List (GameString n)) : Prop :=
  IsValidGamePlay play ∧
  ∀ s, ¬IsValidGamePlay (play ++ [s])

inductive HasWinningStrategy (n : ℕ) : List (GameString n) → Prop where
  | win (play : List (GameString n)) (s : GameString n) :
      IsValidGamePlay (play ++ [s]) →
      (∀ s', IsValidGamePlay (play ++ [s, s']) → HasWinningStrategy n (play ++ [s, s'])) →
      HasWinningStrategy n play

abbrev AliceHasWinningStrategy (n : ℕ) : Prop := HasWinningStrategy n []

abbrev putnam_2025_a3_solution : ℕ → Bool := fun _ => false

def GameString.parity {n : ℕ} (s : GameString n) : ℕ :=
  ∑ i : Fin n, (s i).val

def GameString.evenParity {n : ℕ} (s : GameString n) : Prop :=
  s.parity % 2 = 0

def GameString.oddParity {n : ℕ} (s : GameString n) : Prop :=
  s.parity % 2 = 1

instance {n : ℕ} : DecidablePred (@GameString.evenParity n) := fun s =>
  decidable_of_iff (s.parity % 2 = 0) Iff.rfl

instance {n : ℕ} : DecidablePred (@GameString.oddParity n) := fun s =>
  decidable_of_iff (s.parity % 2 = 1) Iff.rfl

noncomputable instance {n : ℕ} (s1 s2 : GameString n) : Decidable (isValidMove s1 s2) :=
  Classical.propDecidable _

/-- The initial state (all zeros) has even parity since sum of zeros is 0.
    Direct computation: parity = Σᵢ 0 = 0, and 0 % 2 = 0. -/
lemma initialState_evenParity (n : ℕ) : (initialState n).evenParity := by
  unfold GameString.evenParity GameString.parity initialState
  simp only [Fin.val_zero, Finset.sum_const_zero, Nat.zero_mod]

/-- A valid move changes exactly one coordinate by ±1, which changes the parity.
    If s1 has even parity and s1 → s2 is valid, then s2 has odd parity.
    This follows from the fact that the sum changes by ±1, hence parity flips. -/
lemma isValidMove_changes_parity {n : ℕ} (s1 s2 : GameString n) (h : isValidMove s1 s2) :
    s1.evenParity ↔ s2.oddParity := by
  obtain ⟨⟨i, hi_diff, hi_unique⟩, hdiff⟩ := h
  have heq : ∀ j, j ≠ i → s1 j = s2 j := by
    intro j hj
    by_contra hne
    exact hj (hi_unique j hne)
  unfold GameString.evenParity GameString.oddParity GameString.parity
  have hsum : ∑ j : Fin n, (s2 j).val = ∑ j : Fin n, (s1 j).val + 1 ∨
              ∑ j : Fin n, (s1 j).val = ∑ j : Fin n, (s2 j).val + 1 := by
    have eq1 : ∑ j : Fin n, (s1 j).val = (s1 i).val + ∑ j ∈ Finset.univ.erase i, (s1 j).val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have eq2 : ∑ j : Fin n, (s2 j).val = (s2 i).val + ∑ j ∈ Finset.univ.erase i, (s2 j).val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have heq_sum : ∑ j ∈ Finset.univ.erase i, (s1 j).val = ∑ j ∈ Finset.univ.erase i, (s2 j).val := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_erase] at hj
      congr 1
      exact heq j hj.1
    rw [eq1, eq2, heq_sum]
    cases hdiff i hi_diff with
    | inl h => left; omega
    | inr h => right; omega
  cases hsum with
  | inl h => omega
  | inr h => omega

/-- The set of all game strings with even parity -/
def evenParityStrings (n : ℕ) : Finset (GameString n) :=
  Finset.univ.filter GameString.evenParity

/-- The set of all game strings with odd parity -/
def oddParityStrings (n : ℕ) : Finset (GameString n) :=
  Finset.univ.filter GameString.oddParity

/-- The union of even and odd parity strings is all strings -/
lemma evenParityStrings_union_oddParityStrings (n : ℕ) :
    evenParityStrings n ∪ oddParityStrings n = Finset.univ := by
  ext s
  simp only [evenParityStrings, oddParityStrings, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  unfold GameString.evenParity GameString.oddParity
  constructor
  · intro _; trivial
  · intro _
    have h : s.parity % 2 = 0 ∨ s.parity % 2 = 1 := Nat.mod_two_eq_zero_or_one s.parity
    exact h

/-- Even and odd parity strings are disjoint -/
lemma evenParityStrings_disjoint_oddParityStrings (n : ℕ) :
    Disjoint (evenParityStrings n) (oddParityStrings n) := by
  rw [Finset.disjoint_left]
  intro s hs_even hs_odd
  simp only [evenParityStrings, oddParityStrings, Finset.mem_filter] at hs_even hs_odd
  have he := hs_even.2
  have ho := hs_odd.2
  unfold GameString.evenParity at he
  unfold GameString.oddParity at ho
  omega

/-- Key lemma: parity of cons equals first digit plus tail parity -/
lemma parity_cons (n : ℕ) (v : Fin 3) (t : GameString n) :
    GameString.parity (Fin.cons v t) = v.val + t.parity := by
  unfold GameString.parity
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The equivalence between Fin 3 × GameString n and GameString (n + 1) -/
def consEquivConst (n : ℕ) : Fin 3 × GameString n ≃ GameString (n + 1) :=
  Fin.consEquiv (fun _ => Fin 3)

lemma consEquivConst_apply (n : ℕ) (p : Fin 3 × GameString n) :
    consEquivConst n p = Fin.cons p.1 p.2 := rfl

/-- The recurrence relation for even parity strings:
    E(n+1) = 2 * E(n) + O(n)
    because strings with first digit 0 or 2 (even) have same parity as tail,
    while strings with first digit 1 (odd) have opposite parity -/
lemma card_evenParity_succ (n : ℕ) :
    (evenParityStrings (n + 1)).card =
      2 * (evenParityStrings n).card + (oddParityStrings n).card := by
  simp only [evenParityStrings, oddParityStrings, card_filter]
  have eq1 : ∑ i : GameString (n + 1), (if i.evenParity then 1 else 0) =
             ∑ p : Fin 3 × GameString n, (if GameString.evenParity (Fin.cons p.1 p.2) then 1 else 0) := by
    symm
    apply Fintype.sum_equiv (consEquivConst n)
    intro p
    simp only [consEquivConst_apply]
  rw [eq1]
  rw [Fintype.sum_prod_type]
  have key : ∀ v : Fin 3, ∀ t : GameString n,
      GameString.evenParity (Fin.cons v t) ↔
        ((v.val % 2 = 0 ∧ t.evenParity) ∨ (v.val % 2 = 1 ∧ t.oddParity)) := by
    intro v t
    unfold GameString.evenParity GameString.oddParity
    rw [parity_cons]
    have := Nat.add_mod v.val t.parity 2
    omega
  simp_rw [key]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.isValue, Nat.zero_mod, Fin.val_one, Nat.one_mod, Fin.val_two,
    true_and, one_ne_zero, false_and, or_false, false_or]
  norm_num
  ring

/-- The recurrence relation for odd parity strings:
    O(n+1) = 2 * O(n) + E(n) -/
lemma card_oddParity_succ (n : ℕ) :
    (oddParityStrings (n + 1)).card =
      2 * (oddParityStrings n).card + (evenParityStrings n).card := by
  simp only [evenParityStrings, oddParityStrings, card_filter]
  have eq1 : ∑ i : GameString (n + 1), (if i.oddParity then 1 else 0) =
             ∑ p : Fin 3 × GameString n, (if GameString.oddParity (Fin.cons p.1 p.2) then 1 else 0) := by
    symm
    apply Fintype.sum_equiv (consEquivConst n)
    intro p
    simp only [consEquivConst_apply]
  rw [eq1]
  rw [Fintype.sum_prod_type]
  have key : ∀ v : Fin 3, ∀ t : GameString n,
      GameString.oddParity (Fin.cons v t) ↔
        ((v.val % 2 = 0 ∧ t.oddParity) ∨ (v.val % 2 = 1 ∧ t.evenParity)) := by
    intro v t
    unfold GameString.oddParity GameString.evenParity
    rw [parity_cons]
    have := Nat.add_mod v.val t.parity 2
    omega
  simp_rw [key]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.isValue, Nat.zero_mod, Fin.val_one, Nat.one_mod, Fin.val_two,
    true_and, one_ne_zero, false_and, or_false, false_or]
  norm_num
  ring

/-- Base case: E(0) = 1 (the unique empty function has parity 0) -/
lemma card_evenParity_zero : (evenParityStrings 0).card = 1 := by
  simp only [evenParityStrings, card_filter]
  rw [Finset.sum_eq_single (fun _ : Fin 0 => (0 : Fin 3))]
  · simp only [GameString.evenParity, GameString.parity, Fintype.sum_empty, Nat.zero_mod, ↓reduceIte]
  · intro b _ hb
    exfalso
    apply hb
    ext i
    exact i.elim0
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Base case: O(0) = 0 -/
lemma card_oddParity_zero : (oddParityStrings 0).card = 0 := by
  simp only [oddParityStrings, card_filter]
  rw [Finset.sum_eq_single (fun _ : Fin 0 => (0 : Fin 3))]
  · simp only [GameString.oddParity, GameString.parity, Fintype.sum_empty, Nat.zero_mod]
    decide
  · intro b _ hb
    exfalso
    apply hb
    ext i
    exact i.elim0
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The number of even parity strings is (3^n + 1)/2 and odd is (3^n - 1)/2.
    Thus |even| = |odd| + 1.
    Proof by induction: E(1)=2, O(1)=1.
    Recurrence: E(n+1) = 2E(n) + O(n), O(n+1) = 2O(n) + E(n).
    So E(n) - O(n) = E(n-1) - O(n-1) = 1 for all n ≥ 0. -/
lemma card_even_minus_odd (n : ℕ) :
    (evenParityStrings n).card = (oddParityStrings n).card + 1 := by
  induction n with
  | zero =>
    rw [card_evenParity_zero, card_oddParity_zero]
  | succ n ih =>
    rw [card_evenParity_succ, card_oddParity_succ]
    omega

/-- The set of even parity strings excluding the initial state -/
def evenParityStrings' (n : ℕ) : Finset (GameString n) :=
  (evenParityStrings n).erase (initialState n)

/-- Cardinality of evenParityStrings' equals oddParityStrings.
    Since origin is in evenParityStrings, removing it gives |E| - 1 = |O|. -/
lemma card_evenParityStrings'_eq_oddParityStrings (n : ℕ) :
    (evenParityStrings' n).card = (oddParityStrings n).card := by
  unfold evenParityStrings'
  rw [Finset.card_erase_of_mem]
  · have h := card_even_minus_odd n
    omega
  · simp only [evenParityStrings, mem_filter, mem_univ, true_and]
    exact initialState_evenParity n

def GameString.head {n : ℕ} (s : GameString (n + 1)) : Fin 3 := s 0
def GameString.tail {n : ℕ} (s : GameString (n + 1)) : GameString n := fun i => s i.succ
def GameString.cons {n : ℕ} (d : Fin 3) (t : GameString n) : GameString (n + 1) := Fin.cons d t

@[simp] lemma GameString.head_cons {n : ℕ} (d : Fin 3) (t : GameString n) :
    (GameString.cons d t).head = d := by simp [head, cons, Fin.cons_zero]

@[simp] lemma GameString.tail_cons {n : ℕ} (d : Fin 3) (t : GameString n) :
    (GameString.cons d t).tail = t := by ext i; simp [tail, cons, Fin.cons_succ]

@[simp] lemma GameString.cons_head_tail {n : ℕ} (s : GameString (n + 1)) :
    GameString.cons s.head s.tail = s := by
  ext i; cases' i using Fin.cases with i <;> simp [cons, head, tail, Fin.cons_zero, Fin.cons_succ]

lemma GameString.parity_cons' {n : ℕ} (d : Fin 3) (t : GameString n) :
    (GameString.cons d t).parity = d.val + t.parity := by
  unfold parity cons; rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]

lemma GameString.oddParity_cons_iff {n : ℕ} (d : Fin 3) (t : GameString n) :
    (GameString.cons d t).oddParity ↔
    (d.val % 2 = 0 ∧ t.oddParity) ∨ (d.val % 2 = 1 ∧ t.evenParity) := by
  unfold oddParity evenParity; rw [parity_cons']
  have hd : d.val % 2 = 0 ∨ d.val % 2 = 1 := Nat.mod_two_eq_zero_or_one d.val
  constructor <;> intro h <;> cases hd <;> omega

lemma GameString.evenParity_cons_iff {n : ℕ} (d : Fin 3) (t : GameString n) :
    (GameString.cons d t).evenParity ↔
    (d.val % 2 = 0 ∧ t.evenParity) ∨ (d.val % 2 = 1 ∧ t.oddParity) := by
  unfold oddParity evenParity; rw [parity_cons']
  have hd : d.val % 2 = 0 ∨ d.val % 2 = 1 := Nat.mod_two_eq_zero_or_one d.val
  constructor <;> intro h <;> cases hd <;> omega

lemma initialState_cons (n : ℕ) : initialState (n + 1) = GameString.cons 0 (initialState n) := by
  ext i; cases' i using Fin.cases with i <;> simp [initialState, GameString.cons, Fin.cons_zero, Fin.cons_succ]

lemma initialState_mem_evenParityStrings (n : ℕ) : initialState n ∈ evenParityStrings n := by
  simp [evenParityStrings, initialState_evenParity]

/-- isValidMove is symmetric. -/
lemma isValidMove_symm {n : ℕ} (s1 s2 : GameString n) (h : isValidMove s1 s2) : isValidMove s2 s1 := by
  obtain ⟨⟨i, hi_diff, hi_unique⟩, hdiff⟩ := h
  constructor
  · use i; constructor; exact hi_diff.symm; intro j hj; exact hi_unique j hj.symm
  · intro j hj; have := hdiff j hj.symm; omega

/-- Valid move when changing head digit only. -/
lemma isValidMove_head_change {n : ℕ} (d1 d2 : Fin 3) (t : GameString n)
    (hd : d1.val + 1 = d2.val ∨ d2.val + 1 = d1.val) (hne : d1 ≠ d2) :
    isValidMove (GameString.cons d1 t) (GameString.cons d2 t) := by
  constructor
  · use 0; constructor; simp [GameString.cons, Fin.cons_zero, hne]
    intro j hj; cases' j using Fin.cases with j; rfl; simp [GameString.cons, Fin.cons_succ] at hj
  · intro i hi; cases' i using Fin.cases with i
    · simp [GameString.cons, Fin.cons_zero] at hi ⊢; exact hd
    · simp [GameString.cons, Fin.cons_succ] at hi

/-- Valid move when changing tail only. -/
lemma isValidMove_tail_change {n : ℕ} (d : Fin 3) (t1 t2 : GameString n) (h : isValidMove t1 t2) :
    isValidMove (GameString.cons d t1) (GameString.cons d t2) := by
  obtain ⟨⟨i, hi_diff, hi_unique⟩, hdiff⟩ := h
  constructor
  · use i.succ; constructor; simp [GameString.cons, Fin.cons_succ, hi_diff]
    intro j hj; cases' j using Fin.cases with j
    · simp [GameString.cons, Fin.cons_zero] at hj
    · simp [GameString.cons, Fin.cons_succ] at hj; exact congrArg Fin.succ (hi_unique j hj)
  · intro j hj; cases' j using Fin.cases with j
    · simp [GameString.cons, Fin.cons_zero] at hj
    · simp [GameString.cons, Fin.cons_succ] at hj ⊢; exact hdiff j hj

lemma oddParity_of_head_tail {n : ℕ} (s : GameString (n+1)) :
    s.oddParity ↔
    (s.head.val % 2 = 0 ∧ s.tail.oddParity) ∨ (s.head.val % 2 = 1 ∧ s.tail.evenParity) := by
  have h := GameString.oddParity_cons_iff s.head s.tail; simp at h; exact h

lemma evenParity_of_head_tail {n : ℕ} (s : GameString (n+1)) :
    s.evenParity ↔
    (s.head.val % 2 = 0 ∧ s.tail.evenParity) ∨ (s.head.val % 2 = 1 ∧ s.tail.oddParity) := by
  have h := GameString.evenParity_cons_iff s.head s.tail; simp at h; exact h

lemma Fin3_trichotomy (d : Fin 3) : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp

/-- M_n restricted to odd strings is surjective onto E'_n (even strings minus origin).
    This follows from cardinality: M_n is injective, |O_n| = |E'_n|, so M_n is bijective. -/
lemma exists_odd_preimage {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (t : GameString n) (ht_even : t.evenParity) (ht_ne_init : t ≠ initialState n) :
    ∃ s, s.oddParity ∧ M_n s = t := by
  let imageSet : Finset (GameString n) := (oddParityStrings n).image M_n
  have himage_sub : imageSet ⊆ evenParityStrings' n := by
    intro x hx; rw [Finset.mem_image] at hx; obtain ⟨s, hs_mem, rfl⟩ := hx
    rw [oddParityStrings, Finset.mem_filter] at hs_mem
    rw [evenParityStrings', evenParityStrings, Finset.mem_erase, Finset.mem_filter]
    exact ⟨hM_not_init s hs_mem.2, Finset.mem_univ _, hM_even s hs_mem.2⟩
  have hinj : Set.InjOn M_n (oddParityStrings n : Set (GameString n)) := by
    intro s hs t ht heq; rw [oddParityStrings, Finset.coe_filter] at hs ht
    exact hM_inj s t hs.2 ht.2 heq
  have hcard_image : imageSet.card = (oddParityStrings n).card := Finset.card_image_of_injOn hinj
  have hcard_eq : imageSet.card = (evenParityStrings' n).card := by
    rw [hcard_image, card_evenParityStrings'_eq_oddParityStrings]
  have heq_sets : imageSet = evenParityStrings' n :=
    Finset.eq_of_subset_of_card_le himage_sub (le_of_eq hcard_eq.symm)
  have ht_mem : t ∈ evenParityStrings' n := by
    rw [evenParityStrings', evenParityStrings, Finset.mem_erase, Finset.mem_filter]
    exact ⟨ht_ne_init, Finset.mem_univ _, ht_even⟩
  rw [← heq_sets] at ht_mem; rw [Finset.mem_image] at ht_mem
  obtain ⟨s, hs_mem, hs_eq⟩ := ht_mem
  rw [oddParityStrings, Finset.mem_filter] at hs_mem
  exact ⟨s, hs_mem.2, hs_eq⟩

lemma oddParity_one_iff (s : GameString 1) : s.oddParity ↔ s 0 = 1 := by
  unfold GameString.oddParity GameString.parity
  simp only [Fin.sum_univ_one]
  constructor
  · intro h
    have hcase : (s 0).val = 0 ∨ (s 0).val = 1 ∨ (s 0).val = 2 := by omega
    rcases hcase with h0 | h1 | h2; simp [h0] at h; exact Fin.ext h1; simp [h2] at h
  · intro h; simp only [h]; rfl

def const2 : GameString 1 := fun _ => 2
def const1 : GameString 1 := fun _ => 1

lemma const2_evenParity : const2.evenParity := by
  unfold GameString.evenParity GameString.parity const2; simp

lemma const2_ne_initial : const2 ≠ initialState 1 := by
  intro h; have h0 := congrFun h 0; simp [initialState, const2] at h0

lemma isValidMove_const1_const2 : isValidMove const1 const2 := by
  unfold const1 const2; constructor
  · use 0; constructor; simp; intro j _; exact Fin.ext (Nat.lt_one_iff.mp j.isLt)
  · intro i _; left; rfl

/-- Base case: For n=1, the only odd string is (1), and M(1) = (2). -/
lemma exists_matching_base :
    ∃ M : GameString 1 → GameString 1,
      (∀ s, s.oddParity → isValidMove s (M s)) ∧
      (∀ s, s.oddParity → (M s).evenParity) ∧
      (∀ s, s.oddParity → M s ≠ initialState 1) ∧
      (∀ s t, s.oddParity → t.oddParity → M s = M t → s = t) := by
  use fun _ => const2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have h1 : s 0 = 1 := (oddParity_one_iff s).mp hs
    have hs_eq : s = const1 := by
      ext i; have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); simp only [hi, h1, const1]
    rw [hs_eq]; exact isValidMove_const1_const2
  · intro _ _; exact const2_evenParity
  · intro _ _; exact const2_ne_initial
  · intro s t hs ht _
    have h1s : s 0 = 1 := (oddParity_one_iff s).mp hs
    have h1t : t 0 = 1 := (oddParity_one_iff t).mp ht
    ext i; have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt); simp only [hi, h1s, h1t]

/-- For a string (1, tail) with tail even and tail ≠ init, there exists an odd preimage. -/
lemma exists_preimage_for_case3 {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (tail : GameString n) (htail_even : tail.evenParity) (htail_ne_init : tail ≠ initialState n) :
    ∃ pre, pre.oddParity ∧ M_n pre = tail :=
  exists_odd_preimage M_n hM_even hM_not_init hM_inj tail htail_even htail_ne_init

/-- The matching function for the inductive step. -/
noncomputable def matchingSucc {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (s : GameString (n + 1)) : GameString (n + 1) :=
  let d := s.head
  let tail := s.tail
  if d = 0 then GameString.cons 0 (M_n tail)
  else if d = 2 then GameString.cons 2 (M_n tail)
  else
    if htail_init : tail = initialState n then GameString.cons 2 (initialState n)
    else
      if htail_even : tail.evenParity then
        GameString.cons 1 (Classical.choose (exists_preimage_for_case3 M_n hM_even hM_not_init hM_inj
          tail htail_even htail_init))
      else s

lemma head_0_oddParity_iff' {n : ℕ} (s : GameString (n+1)) (hhead : s.head = 0) :
    s.oddParity ↔ s.tail.oddParity := by rw [oddParity_of_head_tail]; simp [hhead]

lemma head_2_oddParity_iff' {n : ℕ} (s : GameString (n+1)) (hhead : s.head = 2) :
    s.oddParity ↔ s.tail.oddParity := by rw [oddParity_of_head_tail]; simp [hhead]

lemma head_1_oddParity_iff' {n : ℕ} (s : GameString (n+1)) (hhead : s.head = 1) :
    s.oddParity ↔ s.tail.evenParity := by rw [oddParity_of_head_tail]; simp [hhead]

lemma matchingSucc_valid {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_valid : ∀ s, s.oddParity → isValidMove s (M_n s))
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (s : GameString (n + 1)) (hs : s.oddParity) :
    isValidMove s (matchingSucc M_n hM_even hM_not_init hM_inj s) := by
  rcases Fin3_trichotomy s.head with hhead0 | hhead1 | hhead2
  · have htail_odd : s.tail.oddParity := (head_0_oddParity_iff' s hhead0).mp hs
    unfold matchingSucc
    simp only [hhead0, ↓reduceIte]
    have hvalid_tail := hM_valid s.tail htail_odd
    have := isValidMove_tail_change 0 s.tail (M_n s.tail) hvalid_tail
    conv_lhs => rw [← GameString.cons_head_tail s, hhead0]
    exact this
  · have htail_even : s.tail.evenParity := (head_1_oddParity_iff' s hhead1).mp hs
    unfold matchingSucc
    simp only [hhead1]
    have hne01 : (1 : Fin 3) ≠ 0 := by decide
    have hne12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [hne01, ↓reduceIte, hne12]
    by_cases htail_init : s.tail = initialState n
    · simp only [htail_init, ↓reduceDIte]
      conv_lhs => rw [← GameString.cons_head_tail s, hhead1, htail_init]
      exact isValidMove_head_change 1 2 (initialState n) (Or.inl rfl) (by decide)
    · simp only [htail_init, ↓reduceDIte, htail_even, ↓reduceIte]
      let pre := Classical.choose (exists_preimage_for_case3 M_n hM_even hM_not_init hM_inj s.tail htail_even htail_init)
      have hpre_spec := Classical.choose_spec (exists_preimage_for_case3 M_n hM_even hM_not_init hM_inj s.tail htail_even htail_init)
      have hpre_odd : pre.oddParity := hpre_spec.1
      have hpre_eq : M_n pre = s.tail := hpre_spec.2
      have hvalid_pre := hM_valid pre hpre_odd
      rw [hpre_eq] at hvalid_pre
      have hvalid_sym := isValidMove_symm pre s.tail hvalid_pre
      have := isValidMove_tail_change 1 s.tail pre hvalid_sym
      conv_lhs => rw [← GameString.cons_head_tail s, hhead1]
      exact this
  · have htail_odd : s.tail.oddParity := (head_2_oddParity_iff' s hhead2).mp hs
    unfold matchingSucc
    simp only [hhead2]
    have hne20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [hne20, ↓reduceIte]
    have hvalid_tail := hM_valid s.tail htail_odd
    have := isValidMove_tail_change 2 s.tail (M_n s.tail) hvalid_tail
    conv_lhs => rw [← GameString.cons_head_tail s, hhead2]
    exact this

lemma matchingSucc_even {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (s : GameString (n + 1)) (hs : s.oddParity) :
    (matchingSucc M_n hM_even hM_not_init hM_inj s).evenParity := by
  unfold matchingSucc
  simp only []
  rcases Fin3_trichotomy s.head with h0 | h1 | h2
  · simp only [h0, ↓reduceIte]
    have htail_odd : s.tail.oddParity := by
      rw [oddParity_of_head_tail] at hs
      simp [h0] at hs
      exact hs
    rw [GameString.evenParity_cons_iff]
    left
    exact ⟨rfl, hM_even s.tail htail_odd⟩
  · simp only [h1]
    have hne0 : (1 : Fin 3) ≠ 0 := by decide
    simp only [hne0, ↓reduceIte]
    have hne2 : (1 : Fin 3) ≠ 2 := by decide
    simp only [hne2, ↓reduceIte]
    have htail_even : s.tail.evenParity := by
      rw [oddParity_of_head_tail] at hs
      simp [h1] at hs
      exact hs
    split_ifs with htail_init
    · rw [GameString.evenParity_cons_iff]
      left
      exact ⟨rfl, initialState_evenParity n⟩
    · have hpre_spec := Classical.choose_spec (exists_preimage_for_case3 M_n hM_even hM_not_init hM_inj
        s.tail htail_even htail_init)
      rw [GameString.evenParity_cons_iff]
      right
      exact ⟨rfl, hpre_spec.1⟩
  · simp only [h2]
    have hne0 : (2 : Fin 3) ≠ 0 := by decide
    simp only [hne0, ↓reduceIte]
    have htail_odd : s.tail.oddParity := by
      rw [oddParity_of_head_tail] at hs
      simp [h2] at hs
      exact hs
    rw [GameString.evenParity_cons_iff]
    left
    exact ⟨rfl, hM_even s.tail htail_odd⟩

lemma cons_eq_cons_iff {n : ℕ} (d1 d2 : Fin 3) (t1 t2 : GameString n) :
    GameString.cons d1 t1 = GameString.cons d2 t2 ↔ d1 = d2 ∧ t1 = t2 := by
  simp only [GameString.cons]
  constructor
  · intro h
    constructor
    · have := congrFun h 0
      simp only [Fin.cons_zero] at this
      exact this
    · funext i
      have := congrFun h i.succ
      simp only [Fin.cons_succ] at this
      exact this
  · intro ⟨hd, ht⟩
    rw [hd, ht]

lemma cons_ne_initialState_of_head_ne_zero {n : ℕ} (d : Fin 3) (t : GameString n) (hd : d ≠ 0) :
    GameString.cons d t ≠ initialState (n + 1) := by
  rw [initialState_cons]
  intro h
  rw [cons_eq_cons_iff] at h
  exact hd h.1

lemma cons_ne_initialState_of_tail_ne_init {n : ℕ} (t : GameString n) (ht : t ≠ initialState n) :
    GameString.cons 0 t ≠ initialState (n + 1) := by
  rw [initialState_cons]
  intro h
  rw [cons_eq_cons_iff] at h
  exact ht h.2

lemma odd_head_0_tail_odd {n : ℕ} (s : GameString (n + 1)) (hs : s.oddParity) (hhead : s.head = 0) :
    s.tail.oddParity := by
  have key := s.cons_head_tail
  rw [← key] at hs
  unfold GameString.oddParity at hs ⊢
  rw [GameString.parity_cons'] at hs
  simp [hhead] at hs
  exact hs

lemma odd_head_1_tail_even {n : ℕ} (s : GameString (n + 1)) (hs : s.oddParity) (hhead : s.head = 1) :
    s.tail.evenParity := by
  have key := s.cons_head_tail
  rw [← key] at hs
  unfold GameString.oddParity at hs
  rw [GameString.parity_cons'] at hs
  unfold GameString.evenParity
  simp [hhead] at hs
  omega

lemma matchingSucc_not_init {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (s : GameString (n + 1)) (hs : s.oddParity) :
    matchingSucc M_n hM_even hM_not_init hM_inj s ≠ initialState (n + 1) := by
  unfold matchingSucc
  simp only
  rcases Fin3_trichotomy s.head with hd0 | hd1 | hd2
  · simp only [hd0, ite_true]
    have htail_odd : s.tail.oddParity := odd_head_0_tail_odd s hs hd0
    have hMtail_ne_init : M_n s.tail ≠ initialState n := hM_not_init s.tail htail_odd
    exact cons_ne_initialState_of_tail_ne_init (M_n s.tail) hMtail_ne_init
  · have h1_ne_0 : (1 : Fin 3) ≠ 0 := by decide
    have h1_ne_2 : (1 : Fin 3) ≠ 2 := by decide
    simp only [hd1, h1_ne_0, ite_false, h1_ne_2]
    have htail_even : s.tail.evenParity := odd_head_1_tail_even s hs hd1
    split_ifs with htail_init
    · exact cons_ne_initialState_of_head_ne_zero 2 (initialState n) (by decide)
    · exact cons_ne_initialState_of_head_ne_zero 1 _ (by decide)
  · have h2_ne_0 : (2 : Fin 3) ≠ 0 := by decide
    simp only [hd2, h2_ne_0, ite_false, ite_true]
    exact cons_ne_initialState_of_head_ne_zero 2 (M_n s.tail) (by decide)

lemma tail_odd_of_head_even {n : ℕ} (s : GameString (n + 1)) (hs : s.oddParity)
    (hhead : s.head = 0 ∨ s.head = 2) : s.tail.oddParity := by
  rw [oddParity_of_head_tail] at hs
  rcases hhead with h0 | h2
  · simp [h0] at hs; exact hs
  · simp [h2] at hs; exact hs

lemma tail_even_of_head_1 {n : ℕ} (s : GameString (n + 1)) (hs : s.oddParity)
    (hhead : s.head = 1) : s.tail.evenParity := by
  rw [oddParity_of_head_tail] at hs
  simp [hhead] at hs; exact hs

lemma matchingSucc_head0 {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (s : GameString (n + 1)) (hs0 : s.head = 0) :
    matchingSucc M_n hM_even hM_not_init hM_inj s = GameString.cons 0 (M_n s.tail) := by
  unfold matchingSucc; simp only [hs0, ↓reduceIte]

lemma matchingSucc_head2 {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (s : GameString (n + 1)) (hs2 : s.head = 2) :
    matchingSucc M_n hM_even hM_not_init hM_inj s = GameString.cons 2 (M_n s.tail) := by
  unfold matchingSucc
  have h0 : ¬(2 : Fin 3) = 0 := by decide
  simp only [hs2, h0, ↓reduceIte]

lemma matchingSucc_head1_init {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (s : GameString (n + 1)) (hs1 : s.head = 1) (hinit : s.tail = initialState n) :
    matchingSucc M_n hM_even hM_not_init hM_inj s = GameString.cons 2 (initialState n) := by
  unfold matchingSucc
  have h0 : ¬(1 : Fin 3) = 0 := by decide
  have h2 : ¬(1 : Fin 3) = 2 := by decide
  simp only [hs1, h0, h2, hinit, ↓reduceIte, dite_true]

lemma matchingSucc_head1_not_init {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (s : GameString (n + 1)) (hs1 : s.head = 1) (hninit : s.tail ≠ initialState n)
    (htail_even : s.tail.evenParity) :
    matchingSucc M_n hM_even hM_not_init hM_inj s =
      GameString.cons 1 (Classical.choose (exists_preimage_for_case3 M_n hM_even hM_not_init hM_inj
        s.tail htail_even hninit)) := by
  unfold matchingSucc
  have h0 : ¬(1 : Fin 3) = 0 := by decide
  have h2 : ¬(1 : Fin 3) = 2 := by decide
  simp only [hs1, h0, h2, ↓reduceIte, hninit, dite_false, htail_even, dite_true]

lemma matchingSucc_inj {n : ℕ}
    (M_n : GameString n → GameString n)
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t)
    (s t : GameString (n + 1)) (hs : s.oddParity) (ht : t.oddParity)
    (heq : matchingSucc M_n hM_even hM_not_init hM_inj s = matchingSucc M_n hM_even hM_not_init hM_inj t) :
    s = t := by
  have hs_eq : s = GameString.cons s.head s.tail := (GameString.cons_head_tail s).symm
  have ht_eq : t = GameString.cons t.head t.tail := (GameString.cons_head_tail t).symm
  rcases Fin3_trichotomy s.head with hs0 | hs1 | hs2
  all_goals rcases Fin3_trichotomy t.head with ht0 | ht1 | ht2

  · have hs_tail_odd : s.tail.oddParity := tail_odd_of_head_even s hs (Or.inl hs0)
    have ht_tail_odd : t.tail.oddParity := tail_odd_of_head_even t ht (Or.inl ht0)
    rw [matchingSucc_head0 M_n hM_even hM_not_init hM_inj s hs0,
        matchingSucc_head0 M_n hM_even hM_not_init hM_inj t ht0] at heq
    have htail_eq : M_n s.tail = M_n t.tail := by
      have h := congrArg GameString.tail heq; simp at h; exact h
    have stail_eq := hM_inj s.tail t.tail hs_tail_odd ht_tail_odd htail_eq
    rw [hs_eq, ht_eq, hs0, ht0, stail_eq]

  · have ht_tail_even : t.tail.evenParity := tail_even_of_head_1 t ht ht1
    rw [matchingSucc_head0 M_n hM_even hM_not_init hM_inj s hs0] at heq
    by_cases htinit : t.tail = initialState n
    · rw [matchingSucc_head1_init M_n hM_even hM_not_init hM_inj t ht1 htinit] at heq
      have hhead := congrArg GameString.head heq; simp at hhead
    · rw [matchingSucc_head1_not_init M_n hM_even hM_not_init hM_inj t ht1 htinit ht_tail_even] at heq
      have hhead := congrArg GameString.head heq; simp at hhead

  · rw [matchingSucc_head0 M_n hM_even hM_not_init hM_inj s hs0,
        matchingSucc_head2 M_n hM_even hM_not_init hM_inj t ht2] at heq
    have hhead := congrArg GameString.head heq; simp at hhead

  · have hs_tail_even : s.tail.evenParity := tail_even_of_head_1 s hs hs1
    rw [matchingSucc_head0 M_n hM_even hM_not_init hM_inj t ht0] at heq
    by_cases hsinit : s.tail = initialState n
    · rw [matchingSucc_head1_init M_n hM_even hM_not_init hM_inj s hs1 hsinit] at heq
      have hhead := congrArg GameString.head heq; simp at hhead
    · rw [matchingSucc_head1_not_init M_n hM_even hM_not_init hM_inj s hs1 hsinit hs_tail_even] at heq
      have hhead := congrArg GameString.head heq; simp at hhead

  · have hs_tail_even : s.tail.evenParity := tail_even_of_head_1 s hs hs1
    have ht_tail_even : t.tail.evenParity := tail_even_of_head_1 t ht ht1
    by_cases hsinit : s.tail = initialState n
    · by_cases htinit : t.tail = initialState n
      · rw [hs_eq, ht_eq, hs1, ht1, hsinit, htinit]
      · rw [matchingSucc_head1_init M_n hM_even hM_not_init hM_inj s hs1 hsinit,
            matchingSucc_head1_not_init M_n hM_even hM_not_init hM_inj t ht1 htinit ht_tail_even] at heq
        have hhead := congrArg GameString.head heq; simp at hhead
    · by_cases htinit : t.tail = initialState n
      · rw [matchingSucc_head1_not_init M_n hM_even hM_not_init hM_inj s hs1 hsinit hs_tail_even,
            matchingSucc_head1_init M_n hM_even hM_not_init hM_inj t ht1 htinit] at heq
        have hhead := congrArg GameString.head heq; simp at hhead
      · rw [matchingSucc_head1_not_init M_n hM_even hM_not_init hM_inj s hs1 hsinit hs_tail_even,
            matchingSucc_head1_not_init M_n hM_even hM_not_init hM_inj t ht1 htinit ht_tail_even] at heq
        have hpre_eq : Classical.choose (exists_preimage_for_case3 M_n hM_even hM_not_init hM_inj
            s.tail hs_tail_even hsinit) = Classical.choose (exists_preimage_for_case3 M_n hM_even hM_not_init hM_inj
            t.tail ht_tail_even htinit) := by
          have h := congrArg GameString.tail heq; simp at h; exact h
        have hspec_s := Classical.choose_spec (exists_preimage_for_case3 M_n hM_even hM_not_init hM_inj
          s.tail hs_tail_even hsinit)
        have hspec_t := Classical.choose_spec (exists_preimage_for_case3 M_n hM_even hM_not_init hM_inj
          t.tail ht_tail_even htinit)
        have stail_eq : s.tail = t.tail := by
          rw [← hspec_s.2, ← hspec_t.2, hpre_eq]
        rw [hs_eq, ht_eq, hs1, ht1, stail_eq]

  · have hs_tail_even : s.tail.evenParity := tail_even_of_head_1 s hs hs1
    have ht_tail_odd : t.tail.oddParity := tail_odd_of_head_even t ht (Or.inr ht2)
    rw [matchingSucc_head2 M_n hM_even hM_not_init hM_inj t ht2] at heq
    by_cases hsinit : s.tail = initialState n
    · rw [matchingSucc_head1_init M_n hM_even hM_not_init hM_inj s hs1 hsinit] at heq
      have htail := congrArg GameString.tail heq; simp at htail
      exact absurd htail.symm (hM_not_init t.tail ht_tail_odd)
    · rw [matchingSucc_head1_not_init M_n hM_even hM_not_init hM_inj s hs1 hsinit hs_tail_even] at heq
      have hhead := congrArg GameString.head heq; simp at hhead

  · rw [matchingSucc_head2 M_n hM_even hM_not_init hM_inj s hs2,
        matchingSucc_head0 M_n hM_even hM_not_init hM_inj t ht0] at heq
    have hhead := congrArg GameString.head heq; simp at hhead

  · have hs_tail_odd : s.tail.oddParity := tail_odd_of_head_even s hs (Or.inr hs2)
    have ht_tail_even : t.tail.evenParity := tail_even_of_head_1 t ht ht1
    rw [matchingSucc_head2 M_n hM_even hM_not_init hM_inj s hs2] at heq
    by_cases htinit : t.tail = initialState n
    · rw [matchingSucc_head1_init M_n hM_even hM_not_init hM_inj t ht1 htinit] at heq
      have htail := congrArg GameString.tail heq; simp at htail
      exact absurd htail (hM_not_init s.tail hs_tail_odd)
    · rw [matchingSucc_head1_not_init M_n hM_even hM_not_init hM_inj t ht1 htinit ht_tail_even] at heq
      have hhead := congrArg GameString.head heq; simp at hhead

  · have hs_tail_odd : s.tail.oddParity := tail_odd_of_head_even s hs (Or.inr hs2)
    have ht_tail_odd : t.tail.oddParity := tail_odd_of_head_even t ht (Or.inr ht2)
    rw [matchingSucc_head2 M_n hM_even hM_not_init hM_inj s hs2,
        matchingSucc_head2 M_n hM_even hM_not_init hM_inj t ht2] at heq
    have htail_eq : M_n s.tail = M_n t.tail := by
      have h := congrArg GameString.tail heq; simp at h; exact h
    have stail_eq := hM_inj s.tail t.tail hs_tail_odd ht_tail_odd htail_eq
    rw [hs_eq, ht_eq, hs2, ht2, stail_eq]

/-- Inductive step: Given M_n with all properties, construct M_{n+1} with all properties. -/
lemma exists_matching_step (n : ℕ) (_hn : 1 ≤ n)
    (M_n : GameString n → GameString n)
    (hM_valid : ∀ s, s.oddParity → isValidMove s (M_n s))
    (hM_even : ∀ s, s.oddParity → (M_n s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M_n s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M_n s = M_n t → s = t) :
    ∃ M : GameString (n + 1) → GameString (n + 1),
      (∀ s, s.oddParity → isValidMove s (M s)) ∧
      (∀ s, s.oddParity → (M s).evenParity) ∧
      (∀ s, s.oddParity → M s ≠ initialState (n + 1)) ∧
      (∀ s t, s.oddParity → t.oddParity → M s = M t → s = t) := by
  use matchingSucc M_n hM_even hM_not_init hM_inj
  exact ⟨matchingSucc_valid M_n hM_valid hM_even hM_not_init hM_inj,
         matchingSucc_even M_n hM_even hM_not_init hM_inj,
         matchingSucc_not_init M_n hM_even hM_not_init hM_inj,
         matchingSucc_inj M_n hM_even hM_not_init hM_inj⟩

/-- There exists a perfect matching from odd parity strings to even' parity strings. -/
lemma exists_perfect_matching (n : ℕ) (hn : 1 ≤ n) :
    ∃ M : GameString n → GameString n,
      (∀ s, s.oddParity → isValidMove s (M s)) ∧
      (∀ s, s.oddParity → (M s).evenParity) ∧
      (∀ s, s.oddParity → M s ≠ initialState n) ∧
      (∀ s t, s.oddParity → t.oddParity → M s = M t → s = t) := by
  induction n, hn using Nat.le_induction with
  | base => exact exists_matching_base
  | succ n hn ih =>
    obtain ⟨M_n, hM_valid, hM_even, hM_not_init, hM_inj⟩ := ih
    exact exists_matching_step n hn M_n hM_valid hM_even hM_not_init hM_inj

/-- A valid game play has bounded length < 3^n since all visited states are distinct
    and there are only 3^n possible states. -/
lemma valid_game_play_length_bound {n : ℕ} (play : List (GameString n))
    (h : IsValidGamePlay play) : play.length < 3^n := by
  have hnodup : (initialState n :: play).Nodup := h.2
  have hcard : (initialState n :: play).length ≤ (Finset.univ : Finset (GameString n)).card := by
    rw [List.length_cons]
    apply List.Nodup.length_le_card hnodup
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, List.length_cons] at hcard
  omega

/-- The initial state (all zeros) has parity 0, hence even parity. -/
lemma initialState_parity (n : ℕ) : (initialState n).parity = 0 := by
  unfold initialState GameString.parity
  simp

/-- A valid move changes the parity by exactly 1 (mod 2), so it flips the parity.
    This follows from the fact that exactly one position changes by ±1. -/
lemma isValidMove_parity_add_one_mod_two {n : ℕ} (s1 s2 : GameString n) (h : isValidMove s1 s2) :
    s2.parity % 2 = (s1.parity + 1) % 2 := by
  obtain ⟨⟨i, hi_neq, hi_unique⟩, hdiff⟩ := h
  have hdiff_i := hdiff i hi_neq
  unfold GameString.parity
  have heq : ∀ j, j ≠ i → s1 j = s2 j := by
    intro j hj
    by_contra hne
    exact hj (hi_unique j hne)
  have h1 : (s1 i).val + ∑ j ∈ Finset.univ.erase i, (s1 j).val = ∑ j : Fin n, (s1 j).val :=
    Finset.add_sum_erase _ (fun j => (s1 j).val) (Finset.mem_univ i)
  have h2 : (s2 i).val + ∑ j ∈ Finset.univ.erase i, (s2 j).val = ∑ j : Fin n, (s2 j).val :=
    Finset.add_sum_erase _ (fun j => (s2 j).val) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, (s1 j).val = ∑ j ∈ Finset.univ.erase i, (s2 j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [heq j hji]
  rw [← h1, ← h2, h3]
  cases hdiff_i with
  | inl h_up => omega
  | inr h_down => omega

/-- Key lemma: In a chain of valid moves starting from state a, the parity of the
    final state equals (a.parity + chain_length) mod 2.
    This captures the alternating nature of parity through valid moves. -/
lemma chain_parity_mod_two {n : ℕ} (play : List (GameString n)) (a : GameString n)
    (hchain : List.Chain isValidMove a play) :
    (play.getLast?.getD a).parity % 2 = (a.parity + play.length) % 2 := by
  induction play generalizing a with
  | nil =>
    simp [Option.getD]
  | cons s rest ih =>
    rw [List.chain_cons] at hchain
    obtain ⟨hmove, hrest⟩ := hchain
    simp only [List.length_cons]
    have hlast : (s :: rest).getLast?.getD a = rest.getLast?.getD s := by
      cases rest with
      | nil => simp [List.getLast?]
      | cons t rest' =>
        simp only [List.getLast?_cons_cons, Option.getD_some]
        rfl
    rw [hlast]
    have ih_s := ih s hrest
    rw [ih_s]
    have hparity := isValidMove_parity_add_one_mod_two a s hmove
    omega

/-- After a play of even length, the current position (last element or initial if empty)
    has even parity. This follows from parity alternation: initial is even,
    each move flips parity, so after even moves we're at even parity.
    Proof by induction on the play length. -/
lemma even_length_even_parity {n : ℕ} (play : List (GameString n))
    (hvalid : IsValidGamePlay play) (heven : Even play.length) :
    (play.getLast?.getD (initialState n)).evenParity := by
  obtain ⟨hchain, _⟩ := hvalid
  have h := chain_parity_mod_two play (initialState n) hchain
  rw [initialState_parity, zero_add] at h
  obtain ⟨k, hk⟩ := heven
  unfold GameString.evenParity
  rw [h, hk]
  omega

/-- Helper lemma: For a nonempty list, getLast?.getD always returns getLast. -/
lemma List.getLast?_getD_of_ne_nil {α : Type*} (l : List α) (d : α) (hl : l ≠ []) :
    l.getLast?.getD d = l.getLast hl := by
  simp [List.getLast?_eq_getLast, hl]

/-- Generalized parity tracking lemma:
    The parity of the last element (or default) equals (start.parity + length) mod 2.
    This captures the alternating parity property along a chain of valid moves. -/
lemma chain_parity_at_last {n : ℕ} (start : GameString n) (play : List (GameString n))
    (hchain : play.Chain isValidMove start) :
    (play.getLast?.getD start).parity % 2 = (start.parity + play.length) % 2 := by
  induction play generalizing start with
  | nil =>
    simp only [List.getLast?_nil, Option.getD_none, List.length_nil, Nat.add_zero]
  | cons a rest ih =>
    simp only [List.length_cons]
    have hfirst : isValidMove start a := List.chain_cons.mp hchain |>.1
    have hrest : rest.Chain isValidMove a := List.chain_cons.mp hchain |>.2
    have ih_applied := ih a hrest
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.getD_some, List.length_nil, Nat.add_zero]
      have hparity := isValidMove_changes_parity start a hfirst
      unfold GameString.evenParity GameString.oddParity at hparity
      omega
    | cons b rest' =>
      simp only [List.getLast?_cons_cons]
      have hne1 : (b :: rest') ≠ [] := List.cons_ne_nil b rest'
      rw [List.getLast?_getD_of_ne_nil (b :: rest') start hne1]
      rw [List.getLast?_getD_of_ne_nil (b :: rest') a hne1] at ih_applied
      have hparity := isValidMove_changes_parity start a hfirst
      unfold GameString.evenParity GameString.oddParity at hparity
      simp only [List.length_cons] at ih_applied ⊢
      omega

/-- After a play of odd length, the current position has odd parity.
    This follows from parity alternation starting from even (initial state).
    Proof by induction on the play length. -/
lemma odd_length_odd_parity {n : ℕ} (play : List (GameString n))
    (hvalid : IsValidGamePlay play) (hodd : Odd play.length) :
    (play.getLast?.getD (initialState n)).oddParity := by
  obtain ⟨hchain, _⟩ := hvalid
  have h := chain_parity_at_last (initialState n) play hchain
  have hinit : (initialState n).parity = 0 := by
    unfold GameString.parity initialState
    simp only [Fin.val_zero, Finset.sum_const_zero]
  rw [hinit, Nat.zero_add] at h
  unfold GameString.oddParity
  rw [h]
  exact Nat.odd_iff.mp hodd

/-- If Alice makes a move (at even-length position), the resulting string has odd parity.
    After appending b to an even-length play, the new play has odd length,
    and the last element b has odd parity. -/
lemma alice_moves_to_odd {n : ℕ} (play : List (GameString n)) (b : GameString n)
    (hvalid : IsValidGamePlay (play ++ [b]))
    (heven : Even play.length) : b.oddParity := by
  have hodd : Odd (play ++ [b]).length := by
    simp only [List.length_append, List.length_singleton]
    obtain ⟨k, hk⟩ := heven
    exact ⟨k, by omega⟩
  have hparity := odd_length_odd_parity (play ++ [b]) hvalid hodd
  have hlast : (play ++ [b]).getLast? = some b := List.getLast?_concat
  simp only [hlast, Option.getD_some] at hparity
  exact hparity

/-- Definition: A play is an M-play if Bob always responds with M.
    Formally: for every 0 ≤ i < play.length/2, play[2i+1] = M(play[2i]).
    This is encoded by requiring the play to have even length and
    specific structure.

    For the proof, we use: an M-play of length 2k has the form
    [a₁, M(a₁), a₂, M(a₂), ..., aₖ, M(aₖ)] where each aᵢ is odd. -/
def isMPlay {n : ℕ} (M : GameString n → GameString n) : List (GameString n) → Prop
  | [] => True
  | [_] => False
  | a :: b :: rest => b = M a ∧ isMPlay M rest

/-- The visited odd strings in an M-play are exactly every other element starting from index 0.
    In [a₁, M(a₁), a₂, M(a₂), ...], the odd strings are {a₁, a₂, ...}. -/
def oddStringsIn {n : ℕ} : List (GameString n) → List (GameString n)
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: oddStringsIn rest

/-- The visited even strings (Bob's responses) in an M-play.
    In [a₁, M(a₁), a₂, M(a₂), ...], these are {M(a₁), M(a₂), ...}. -/
def evenStringsIn {n : ℕ} : List (GameString n) → List (GameString n)
  | [] => []
  | [_] => []
  | _ :: b :: rest => b :: evenStringsIn rest

/-- In a valid M-play, the even strings visited are exactly M applied to odd strings.
    This is the key structural invariant.
    Proof: by definition of isMPlay, evenStringsIn play = M '' oddStringsIn play. -/
lemma MPlay_even_eq_M_odd {n : ℕ} (M : GameString n → GameString n)
    (play : List (GameString n)) (hM : isMPlay M play) :
    evenStringsIn play = (oddStringsIn play).map M := by
  match play with
  | [] =>
    rfl
  | [a] =>
    exact (hM : False).elim
  | a :: b :: rest =>
    obtain ⟨hb, hrest⟩ := hM
    simp only [evenStringsIn, oddStringsIn, List.map_cons]
    rw [hb]
    congr 1
    exact MPlay_even_eq_M_odd M rest hrest

/-- Odd parity is the negation of even parity. -/
lemma oddParity_iff_not_evenParity' {n : ℕ} (s : GameString n) :
    s.oddParity ↔ ¬s.evenParity := by
  unfold GameString.evenParity GameString.oddParity
  omega

/-- Even parity is the negation of odd parity. -/
lemma evenParity_iff_not_oddParity' {n : ℕ} (s : GameString n) :
    s.evenParity ↔ ¬s.oddParity := by
  unfold GameString.evenParity GameString.oddParity
  omega

/-- Generalized helper: In a chain starting from an even-parity state,
    all elements in oddStringsIn have odd parity.
    This allows recursion where the "starting point" is the second element. -/
lemma chain_evenStart_oddStrings_odd {n : ℕ} (M : GameString n → GameString n)
    (s₀ : GameString n) (h_even : s₀.evenParity)
    (l : List (GameString n)) (hchain : l.Chain isValidMove s₀) (hMplay : isMPlay M l) :
    ∀ s ∈ oddStringsIn l, s.oddParity := by
  generalize hl : l.length = len
  induction len using Nat.strong_induction_on generalizing l s₀ with
  | _ len ih =>
    match l with
    | [] =>
      intro s hs
      simp [oddStringsIn] at hs
    | [a] =>
      simp [isMPlay] at hMplay
    | a :: b :: rest =>
      intro s hs
      simp only [oddStringsIn, List.mem_cons] at hs
      have hchain_decomp := List.chain_cons.mp hchain
      have hchain_a : isValidMove s₀ a := hchain_decomp.1
      have hchain_rest : (b :: rest).Chain isValidMove a := hchain_decomp.2
      have hchain_decomp' := List.chain_cons.mp hchain_rest
      have hchain_b : isValidMove a b := hchain_decomp'.1
      have hchain_rest' : rest.Chain isValidMove b := hchain_decomp'.2
      have ha_odd : a.oddParity := (isValidMove_changes_parity s₀ a hchain_a).mp h_even
      have hb_even : b.evenParity := by
        have h := isValidMove_changes_parity a b hchain_b
        rw [evenParity_iff_not_oddParity']
        intro hb_odd
        have ha_even := h.mpr hb_odd
        rw [oddParity_iff_not_evenParity'] at ha_odd
        exact ha_odd ha_even
      have hMplay_decomp : b = M a ∧ isMPlay M rest := hMplay
      have hrest_mplay : isMPlay M rest := hMplay_decomp.2
      cases hs with
      | inl hs_eq =>
        rw [hs_eq]
        exact ha_odd
      | inr hs_rest =>
        have hlen_rest : rest.length < len := by
          simp only [List.length_cons] at hl
          omega
        exact ih rest.length hlen_rest b hb_even rest hchain_rest' hrest_mplay rfl s hs_rest

/-- In a valid M-play, all odd strings visited have odd parity.
    Follows from: Alice plays at even-length positions, her moves have odd parity.
    Proof by induction on M-play structure. -/
lemma MPlay_oddStrings_have_odd_parity {n : ℕ} (M : GameString n → GameString n)
    (_hM_valid : ∀ s, s.oddParity → isValidMove s (M s))
    (play : List (GameString n)) (hplay : IsValidGamePlay play) (hMplay : isMPlay M play) :
    ∀ s ∈ oddStringsIn play, s.oddParity := by
  have h_init_even : (initialState n).evenParity := initialState_evenParity n
  have hchain : play.Chain isValidMove (initialState n) := hplay.1
  exact chain_evenStart_oddStrings_odd M (initialState n) h_init_even play hchain hMplay

/-- Elements of oddStringsIn are elements of the original list -/
lemma oddStringsIn_subset {n : ℕ} (play : List (GameString n)) :
    ∀ x ∈ oddStringsIn play, x ∈ play := by
  intro x hx
  match play with
  | [] =>
    simp only [oddStringsIn] at hx
    nomatch hx
  | [a] =>
    simp only [oddStringsIn, List.mem_singleton] at hx
    simp only [List.mem_singleton]
    exact hx
  | a :: b :: rest =>
    simp only [oddStringsIn, List.mem_cons] at hx
    simp only [List.mem_cons]
    rcases hx with rfl | hx_rest
    · left; rfl
    · right; right
      exact oddStringsIn_subset rest x hx_rest

/-- Elements of evenStringsIn are elements of the original list -/
lemma evenStringsIn_subset {n : ℕ} (play : List (GameString n)) :
    ∀ x ∈ evenStringsIn play, x ∈ play := by
  intro x hx
  match play with
  | [] =>
    simp only [evenStringsIn] at hx
    nomatch hx
  | [a] =>
    simp only [evenStringsIn] at hx
    nomatch hx
  | a :: b :: rest =>
    simp only [evenStringsIn, List.mem_cons] at hx
    simp only [List.mem_cons]
    rcases hx with rfl | hx_rest
    · right; left; rfl
    · right; right
      exact evenStringsIn_subset rest x hx_rest

/-- For an M-play, every element is in oddStringsIn or evenStringsIn -/
lemma mem_play_of_MPlay {n : ℕ} (M : GameString n → GameString n)
    (play : List (GameString n)) (hMplay : isMPlay M play) :
    ∀ x ∈ play, x ∈ oddStringsIn play ∨ x ∈ evenStringsIn play := by
  intro x hx
  match play, hMplay with
  | [], _ =>
    nomatch hx
  | [a], hM =>
    exact hM.elim
  | a :: b :: rest, hM =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx_rest
    ·
      left
      simp only [oddStringsIn, List.mem_cons, true_or]
    ·
      right
      simp only [evenStringsIn, List.mem_cons, true_or]
    ·
      have hrest : isMPlay M rest := hM.2
      have ih := mem_play_of_MPlay M rest hrest x hx_rest
      rcases ih with hodd | heven
      · left
        simp only [oddStringsIn, List.mem_cons]
        right; exact hodd
      · right
        simp only [evenStringsIn, List.mem_cons]
        right; exact heven

/-- If s has odd parity and t has even parity, then s ≠ t -/
lemma odd_ne_even' {n : ℕ} (s t : GameString n)
    (hs : s.oddParity) (ht : t.evenParity) : s ≠ t := by
  intro heq
  rw [heq] at hs
  unfold GameString.oddParity at hs
  unfold GameString.evenParity at ht
  omega

/-- Last element of play ++ [b] is not in initialState :: play (from Nodup) -/
lemma last_not_mem_of_valid_append {n : ℕ} (play : List (GameString n)) (b : GameString n)
    (hvalid : IsValidGamePlay (play ++ [b])) :
    b ∉ initialState n :: play := by
  have hnodup := hvalid.2
  intro hmem
  simp only [List.cons_append] at hnodup
  rw [List.nodup_cons] at hnodup
  simp only [List.mem_cons] at hmem
  cases hmem with
  | inl heq =>
    subst heq
    have hinit : initialState n ∈ play ++ [initialState n] := by
      simp only [List.mem_append, List.mem_singleton, or_true]
    exact hnodup.1 hinit
  | inr hmem_play =>
    have hnodup2 := hnodup.2
    rw [List.nodup_append] at hnodup2
    have hb_in_single : b ∈ [b] := List.mem_singleton_self b
    have hdisj := hnodup2.2.2
    exact hdisj hmem_play hb_in_single

/-- Key lemma: In a valid M-play, if Alice plays a fresh odd string b,
    then M(b) is also fresh (not in origin :: play ++ [b]).

    The proof uses the M-play invariant:
    - The visited even strings (except origin) are {M(a₁), ..., M(aₖ)}
    - Since b is fresh (b ∉ {a₁, ..., aₖ}) and M is injective, M(b) ∉ {M(a₁), ..., M(aₖ)}
    - M(b) ≠ origin by definition of M
    - M(b) ≠ b since they have different parities
    - M(b) ∉ {a₁, ..., aₖ} since those are odd and M(b) is even -/
lemma MPlay_M_response_fresh {n : ℕ} (M : GameString n → GameString n)
    (hM_valid : ∀ s, s.oddParity → isValidMove s (M s))
    (hM_even : ∀ s, s.oddParity → (M s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M s = M t → s = t)
    (play : List (GameString n))
    (hplay : IsValidGamePlay play)
    (hMplay : isMPlay M play)
    (b : GameString n)
    (hb_valid : IsValidGamePlay (play ++ [b]))
    (hb_odd : b.oddParity) :
    M b ∉ initialState n :: play ++ [b] := by
  have hb_fresh : b ∉ initialState n :: play := last_not_mem_of_valid_append play b hb_valid
  have hb_not_in_play : b ∉ play := fun h => hb_fresh (List.mem_cons_of_mem _ h)

  have hMb_even : (M b).evenParity := hM_even b hb_odd

  intro hMb_mem
  simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hMb_mem

  rcases hMb_mem with (hcase1 | hcase2) | (hcase3 | hcase4)

  · exact hM_not_init b hb_odd hcase1

  ·
    have hcases := mem_play_of_MPlay M play hMplay (M b) hcase2
    rcases hcases with hMb_odd_strings | hMb_even_strings
    ·
      have hodd := MPlay_oddStrings_have_odd_parity M hM_valid play hplay hMplay (M b) hMb_odd_strings
      exact odd_ne_even' (M b) (M b) hodd hMb_even rfl
    ·
      rw [MPlay_even_eq_M_odd M play hMplay] at hMb_even_strings
      simp only [List.mem_map] at hMb_even_strings
      obtain ⟨ai, hai_mem, hai_eq⟩ := hMb_even_strings
      have hai_odd := MPlay_oddStrings_have_odd_parity M hM_valid play hplay hMplay ai hai_mem
      have hb_eq_ai := hM_inj b ai hb_odd hai_odd hai_eq.symm
      have hai_in_play := oddStringsIn_subset play ai hai_mem
      rw [hb_eq_ai] at hb_not_in_play
      exact hb_not_in_play hai_in_play

  · exact odd_ne_even' b (M b) hb_odd hMb_even hcase3.symm

  · nomatch hcase4

/-- Bob can respond with M(b) in an M-play.
    If play is a valid M-play of even length and Alice plays b making play ++ [b] valid,
    then play ++ [b, M(b)] is also valid.

    Proof:
    1. M(b) is a neighbor of b (from M's definition)
    2. M(b) is fresh (from MPlay_M_response_fresh)
    Therefore play ++ [b, M(b)] satisfies IsValidGamePlay. -/
lemma bob_can_respond_in_MPlay {n : ℕ} (M : GameString n → GameString n)
    (hM_valid : ∀ s, s.oddParity → isValidMove s (M s))
    (hM_even : ∀ s, s.oddParity → (M s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M s = M t → s = t)
    (play : List (GameString n))
    (hplay : IsValidGamePlay play)
    (hMplay : isMPlay M play)
    (heven_len : Even play.length)
    (b : GameString n)
    (hb_valid : IsValidGamePlay (play ++ [b])) :
    IsValidGamePlay (play ++ [b, M b]) := by
  have hb_odd : b.oddParity := alice_moves_to_odd play b hb_valid heven_len
  have hmove : isValidMove b (M b) := hM_valid b hb_odd
  have hfresh : M b ∉ initialState n :: play ++ [b] :=
    MPlay_M_response_fresh M hM_valid hM_even hM_not_init hM_inj play hplay hMplay b hb_valid hb_odd
  constructor
  · have hchain1 := hb_valid.1
    rw [List.chain_append_cons_cons]
    exact ⟨hchain1, hmove, List.Chain.nil⟩
  · have hnodup1 := hb_valid.2
    have eq1 : play ++ [b, M b] = play ++ [b] ++ [M b] := by simp
    rw [eq1, ← List.cons_append]
    apply List.Nodup.append hnodup1
    · exact List.nodup_singleton _
    · rw [List.disjoint_singleton]
      exact hfresh

/-- play ++ [b, M b] is still an M-play.
    If play is an M-play and we extend with [b, M b], the result is an M-play.
    This follows from the definition of isMPlay.

    Proof by structural induction on play:
    - Case []: [b, M b] is an M-play by definition
    - Case [x]: isMPlay M [x] = False, so vacuously true
    - Case a :: c :: rest: Use IH on rest -/
lemma MPlay_extends {n : ℕ} (M : GameString n → GameString n)
    (play : List (GameString n)) (hMplay : isMPlay M play)
    (b : GameString n) :
    isMPlay M (play ++ [b, M b]) := by
  match play, hMplay with
  | [], _ =>
    simp only [List.nil_append, isMPlay]
    trivial
  | [x], h =>
    simp only [isMPlay] at h
  | a :: c :: rest, ⟨hc, hrest⟩ =>
    simp only [List.cons_append, isMPlay]
    exact ⟨hc, MPlay_extends M rest hrest b⟩

/-- Bob wins from any M-play of even length.
    Proof by strong induction on remaining moves (3^n - play.length).

    Base: If all 3^n strings visited, Alice is stuck.
    Induction: If Alice has winning strategy, she can make move b.
    - b has odd parity (since play has even length)
    - By bob_can_respond_in_MPlay, play ++ [b, M(b)] is valid
    - play ++ [b, M(b)] is still an M-play (by MPlay_extends)
    - By IH (fewer remaining moves), Alice has no winning strategy from there
    - But Alice's strategy says she wins after Bob's response
    - Contradiction. -/
lemma bob_wins_in_MPlay {n : ℕ} (_hn : 1 ≤ n)
    (M : GameString n → GameString n)
    (hM_valid : ∀ s, s.oddParity → isValidMove s (M s))
    (hM_even : ∀ s, s.oddParity → (M s).evenParity)
    (hM_not_init : ∀ s, s.oddParity → M s ≠ initialState n)
    (hM_inj : ∀ s t, s.oddParity → t.oddParity → M s = M t → s = t)
    (play : List (GameString n))
    (hplay : IsValidGamePlay play)
    (hMplay : isMPlay M play)
    (heven : Even play.length) :
    ¬ HasWinningStrategy n play := by
  have hbound := valid_game_play_length_bound play hplay
  generalize hr : 3^n - play.length = remaining at *
  induction remaining using Nat.strong_induction_on generalizing play with
  | _ remaining ih =>
    intro hwin
    obtain ⟨_, b, hb_valid, hb_wins⟩ := hwin
    have hbob := bob_can_respond_in_MPlay M hM_valid hM_even hM_not_init hM_inj
                  play hplay hMplay heven b hb_valid
    have hMplay' := MPlay_extends M play hMplay b
    have heven' : Even (play ++ [b, M b]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      obtain ⟨k, hk⟩ := heven
      use k + 1
      omega
    have hremaining' : 3^n - (play ++ [b, M b]).length < remaining := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hbound' := valid_game_play_length_bound _ hbob
    have hwin' := hb_wins (M b) hbob
    exact ih _ hremaining' (play ++ [b, M b]) hbob hMplay' heven' hbound' rfl hwin'

/-- Main theorem: Alice does not have a winning strategy.
    Obtain the perfect matching M and apply bob_wins_in_MPlay
    to the empty play (which is trivially an M-play of even length 0). -/
lemma not_alice_has_winning_strategy (n : ℕ) (hn : 1 ≤ n) :
    ¬ AliceHasWinningStrategy n := by
  obtain ⟨M, hM_valid, hM_even, hM_not_init, hM_inj⟩ := exists_perfect_matching n hn
  have hMplay_empty : isMPlay M [] := trivial
  exact bob_wins_in_MPlay hn M hM_valid hM_even hM_not_init hM_inj []
    ⟨List.Chain.nil, List.nodup_singleton _⟩ hMplay_empty ⟨0, rfl⟩

theorem putnam_2025_a3 (n : ℕ) (hn : 1 ≤ n) :
    putnam_2025_a3_solution n = true ↔ AliceHasWinningStrategy n := by
  simp only [putnam_2025_a3_solution]
  constructor
  · intro h
    exact False.elim (Bool.false_ne_true h)
  · intro h
    exact False.elim (not_alice_has_winning_strategy n hn h)
