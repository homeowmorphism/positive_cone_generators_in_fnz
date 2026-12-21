module

public import F2ZPositiveCone.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Option.Basic

@[expose] public section

/-! A finite, computable, synchronous product-certificate scanner. Its only
mathematical completeness input says every predicate containing the seeds and
closed under the fixed rules contains all labels. No search success is assumed. -/
namespace F2nZPositiveCone.UpperScan

variable {I : Type*}

/-- Concatenate available predecessor words in their given order, retaining
all repeated factors. An unavailable predecessor aborts this attempt. -/
def assemble (table : I → Option (List I)) : List I → Option (List I)
  | [] => some []
  | i :: rest =>
      match table i, assemble table rest with
      | some u, some v => some (u ++ v)
      | _, _ => none

/-- A synchronous round consults only the old table and preserves old words. -/
def step (rules : I → List I) (table : I → Option (List I)) (i : I) : Option (List I) :=
  match table i with
  | some word => some word
  | none => assemble table (rules i)

variable [DecidableEq I]

def initial (seeds : Finset I) (i : I) : Option (List I) :=
  if i ∈ seeds then some [i] else none

/-- Exactly n synchronous rounds. -/
def scan (seeds : Finset I) (rules : I → List I) : ℕ → I → Option (List I)
  | 0 => initial seeds
  | n + 1 => step rules (scan seeds rules n)

omit [DecidableEq I] in
theorem assemble_complete (table : I → Option (List I)) (L : List I)
    (hL : ∀ i ∈ L, ∃ word, table i = some word) :
    ∃ word, assemble table L = some word := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons i rest ih =>
    obtain ⟨u, hu⟩ := hL i (by simp)
    obtain ⟨v, hv⟩ := ih (fun j hj => hL j (by simp [hj]))
    exact ⟨u ++ v, by simp [assemble, hu, hv]⟩

omit [DecidableEq I] in
theorem step_retains (rules : I → List I) (table : I → Option (List I))
    (i : I) (word : List I) (h : table i = some word) :
    step rules table i = some word := by simp [step, h]

theorem scan_seed (seeds : Finset I) (rules : I → List I)
    (i : I) (hi : i ∈ seeds) (n : ℕ) : scan seeds rules n i = some [i] := by
  induction n with
  | zero => simp [scan, initial, hi]
  | succ n ih => exact step_retains rules _ i [i] ih

variable [Fintype I]

def known (table : I → Option (List I)) : Finset I :=
  Finset.univ.filter (fun i => (table i).isSome)

omit [DecidableEq I] in
theorem mem_known (table : I → Option (List I)) (i : I) :
    i ∈ known table ↔ ∃ word, table i = some word := by
  cases h : table i <;> simp [known, h]

omit [DecidableEq I] in
theorem known_step_mono (rules : I → List I) (table : I → Option (List I)) :
    known table ⊆ known (step rules table) := by
  intro i hi
  obtain ⟨word, hw⟩ := (mem_known table i).mp hi
  exact (mem_known _ i).mpr ⟨word, step_retains rules table i word hw⟩

omit [DecidableEq I] in
theorem known_step_rule (rules : I → List I) (table : I → Option (List I)) (i : I)
    (hi : ∀ j ∈ rules i, j ∈ known table) : i ∈ known (step rules table) := by
  apply (mem_known _ i).mpr
  cases h : table i with
  | some word => exact ⟨word, by simp [step, h]⟩
  | none =>
    obtain ⟨word, hw⟩ := assemble_complete table (rules i)
      (fun j hj => (mem_known table j).mp (hi j hj))
    exact ⟨word, by simp [step, h, hw]⟩

/-- Closure completeness is a proposition proved separately for the concrete
finite rule system. It carries no assumed product words or success bound. -/
def Complete (seeds : Finset I) (rules : I → List I) : Prop :=
  ∀ P : I → Prop, (∀ i ∈ seeds, P i) →
    (∀ i, (∀ j ∈ rules i, P j) → P i) → ∀ i, P i

theorem stable_is_complete (seeds : Finset I) (rules : I → List I)
    (hcomplete : Complete seeds rules) (n : ℕ)
    (hstable : known (scan seeds rules n) = known (scan seeds rules (n + 1))) :
    known (scan seeds rules n) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  apply hcomplete
  · intro i hi
    exact (mem_known _ i).mpr ⟨[i], scan_seed seeds rules i hi n⟩
  · intro i hi
    rw [hstable]
    exact known_step_rule rules _ i hi

theorem known_next_card (seeds : Finset I) (rules : I → List I)
    (hcomplete : Complete seeds rules) (n : ℕ)
    (hnot : known (scan seeds rules n) ≠ Finset.univ) :
    (known (scan seeds rules n)).card < (known (scan seeds rules (n + 1))).card := by
  have hsub := known_step_mono rules (scan seeds rules n)
  by_contra h
  have hle : (known (scan seeds rules (n + 1))).card ≤
      (known (scan seeds rules n)).card := by omega
  have he := Finset.eq_of_subset_of_card_le hsub hle
  exact hnot (stable_is_complete seeds rules hcomplete n he)

theorem known_growth (seeds : Finset I) (rules : I → List I)
    (hcomplete : Complete seeds rules) (n : ℕ) :
    n ≤ (known (scan seeds rules n)).card ∨ known (scan seeds rules n) = Finset.univ := by
  induction n with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ n ih =>
    by_cases hfull : known (scan seeds rules n) = Finset.univ
    · right
      apply Finset.eq_univ_of_forall
      intro i
      apply known_step_mono rules (scan seeds rules n)
      simp [hfull]
    · left
      have hprev : n ≤ (known (scan seeds rules n)).card := ih.resolve_right hfull
      have hnext := known_next_card seeds rules hcomplete n hfull
      omega

/-- At most card(I)+1 rounds suffice, by strict growth at every nonfinal round. -/
theorem scan_success (seeds : Finset I) (rules : I → List I)
    (hcomplete : Complete seeds rules) (i : I) :
    ∃ word, scan seeds rules (Fintype.card I + 1) i = some word := by
  have hfull : known (scan seeds rules (Fintype.card I + 1)) = Finset.univ := by
    rcases known_growth seeds rules hcomplete (Fintype.card I + 1) with h | h
    · have hbound := Finset.card_le_card
        (Finset.subset_univ (known (scan seeds rules (Fintype.card I + 1))))
      simp only [Finset.card_univ] at hbound
      omega
    · exact h
  apply (mem_known _ i).mp
  simp [hfull]

/-- The successful word is computed by the scanner. The empty default is
proved unreachable by `scan_success`; no classical witness is extracted. -/
def certificate (seeds : Finset I) (rules : I → List I) (i : I) : List I :=
  (scan seeds rules (Fintype.card I + 1) i).getD []

section Soundness
variable {M : Type*} [Monoid M]

/-- The three invariants carried by every successful table entry. -/
def Good (seeds : Finset I) (eval : I → M) (i : I) (word : List I) : Prop :=
  word ≠ [] ∧ (∀ a ∈ word, a ∈ seeds) ∧ (word.map eval).prod = eval i

omit [DecidableEq I] [Fintype I] in
theorem assemble_sound (seeds : Finset I) (eval : I → M)
    (table : I → Option (List I))
    (htable : ∀ i word, table i = some word → Good seeds eval i word)
    (L word : List I) (hw : assemble table L = some word) :
    (∀ a ∈ word, a ∈ seeds) ∧ (word.map eval).prod = (L.map eval).prod ∧
      (L ≠ [] → word ≠ []) := by
  induction L generalizing word with
  | nil =>
    simp only [assemble, Option.some.injEq] at hw
    subst word
    simp
  | cons i rest ih =>
    cases hi : table i with
    | none => simp [assemble, hi] at hw
    | some u =>
      cases hv : assemble table rest with
      | none => simp [assemble, hi, hv] at hw
      | some v =>
        simp only [assemble, hi, hv, Option.some.injEq] at hw
        subst word
        have hu := htable i u hi
        have hr := ih v hv
        refine ⟨?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hu.2.1 a ha
          · exact hr.1 a ha
        · simp only [List.map_append, List.prod_append, hu.2.2, hr.2.1,
            List.map_cons, List.prod_cons]
        · intro _ he
          exact hu.1 (List.append_eq_nil_iff.mp he).1

omit [Fintype I] in
theorem initial_sound (seeds : Finset I) (eval : I → M)
    (i : I) (word : List I) (hw : initial seeds i = some word) :
    Good seeds eval i word := by
  by_cases hi : i ∈ seeds
  · simp [initial, hi] at hw
    subst word
    simp [Good, hi]
  · simp [initial, hi] at hw

omit [DecidableEq I] [Fintype I] in
theorem step_sound (seeds : Finset I) (rules : I → List I) (eval : I → M)
    (hne : ∀ i, rules i ≠ [])
    (hvalue : ∀ i, ((rules i).map eval).prod = eval i)
    (table : I → Option (List I))
    (htable : ∀ i word, table i = some word → Good seeds eval i word)
    (i : I) (word : List I) (hw : step rules table i = some word) :
    Good seeds eval i word := by
  cases hi : table i with
  | some u =>
    simp only [step, hi, Option.some.injEq] at hw
    subst word
    exact htable i u hi
  | none =>
    have hass : assemble table (rules i) = some word := by simpa [step, hi] using hw
    have h := assemble_sound seeds eval table htable (rules i) word hass
    exact ⟨h.2.2 (hne i), h.1, h.2.1.trans (hvalue i)⟩

omit [Fintype I] in
theorem scan_sound (seeds : Finset I) (rules : I → List I) (eval : I → M)
    (hne : ∀ i, rules i ≠ [])
    (hvalue : ∀ i, ((rules i).map eval).prod = eval i)
    (n : ℕ) : ∀ i word, scan seeds rules n i = some word → Good seeds eval i word := by
  induction n with
  | zero => exact initial_sound seeds eval
  | succ n ih => exact step_sound seeds rules eval hne hvalue _ ih

/-- Full checked specification of the finite product algorithm. -/
theorem certificate_spec (seeds : Finset I) (rules : I → List I) (eval : I → M)
    (hcomplete : Complete seeds rules)
    (hne : ∀ i, rules i ≠ [])
    (hvalue : ∀ i, ((rules i).map eval).prod = eval i) (i : I) :
    (certificate seeds rules i) ≠ [] ∧
      (∀ a ∈ certificate seeds rules i, a ∈ seeds) ∧
      ((certificate seeds rules i).map eval).prod = eval i := by
  obtain ⟨word, hw⟩ := scan_success seeds rules hcomplete i
  have h := scan_sound seeds rules eval hne hvalue (Fintype.card I + 1) i word hw
  simpa only [certificate, hw, Option.getD_some, Good] using h

end Soundness
end F2nZPositiveCone.UpperScan
