module

public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Generation by nonempty products

`PosGen A` is semigroup generation: a witness is a nonempty list of elements of `A`
whose product is the required element. The nonempty condition distinguishes this
from monoid generation, which would include the identity via the empty word.

The proofs below turn the operations used in the main argument into a small interface:
`subset_posGen` inserts a generator; `posGen_mul` concatenates words; `posGen_le`
replaces generators by words; and `posGen_image` transports words through a homomorphism.
The equality `posGen_eq_closure` connects these explicit witnesses to mathlib's
subsemigroup closure, where induction is available.
-/

namespace F2ZPositiveCone

/-- Products of a nonempty finite list of members of `A`. -/
def PosGen {M : Type*} [Monoid M] (A : Set M) : Set M :=
  {g | ∃ L : List M, L ≠ [] ∧ (∀ a ∈ L, a ∈ A) ∧ L.prod = g}

variable {M N : Type*} [Monoid M] [Monoid N]

theorem subset_posGen {A : Set M} : A ⊆ PosGen A := by
  intro a ha
  exact ⟨[a], List.cons_ne_nil _ _, by simpa using ha, by simp⟩

theorem posGen_mul {A : Set M} {a b : M}
    (ha : a ∈ PosGen A) (hb : b ∈ PosGen A) : a * b ∈ PosGen A := by
  obtain ⟨leftWord, left_nonempty, left_letters, rfl⟩ := ha
  obtain ⟨rightWord, _, right_letters, rfl⟩ := hb
  refine ⟨leftWord ++ rightWord, ?_, ?_, List.prod_append⟩
  · intro empty_concatenation
    exact left_nonempty (List.append_eq_nil_iff.mp empty_concatenation).1
  · intro letter letter_mem
    rcases List.mem_append.mp letter_mem with in_left | in_right
    · exact left_letters letter in_left
    · exact right_letters letter in_right

/-- This proves that library semigroup closure has exactly our nonempty semantics. -/
theorem posGen_eq_closure (A : Set M) :
    PosGen A = (Subsemigroup.closure A : Set M) := by
  apply Set.Subset.antisymm
  · rintro g ⟨L, hL, hLA, rfl⟩
    induction L with
    | nil => exact (hL rfl).elim
    | cons a L ih =>
      cases L with
      | nil => simpa using Subsemigroup.subset_closure (hLA a (by simp))
      | cons b L =>
        exact (Subsemigroup.closure A).mul_mem
          (Subsemigroup.subset_closure (hLA a (by simp)))
          (ih (by simp) (fun c hc => hLA c (by simp [hc])))
  · intro g hg
    induction hg using Subsemigroup.closure_induction with
    | mem a ha => exact subset_posGen ha
    | mul a b ha hb ia ib => exact posGen_mul ia ib

theorem posGen_mono {A B : Set M} (h : A ⊆ B) : PosGen A ⊆ PosGen B := by
  rintro g ⟨L, hn, hL, hp⟩
  exact ⟨L, hn, fun a ha => h (hL a ha), hp⟩

theorem posGen_idem (A : Set M) : PosGen (PosGen A) = PosGen A := by
  simp only [posGen_eq_closure, Subsemigroup.closure_eq]

theorem posGen_le {A B : Set M} (h : A ⊆ PosGen B) : PosGen A ⊆ PosGen B := by
  rw [← posGen_idem B]
  exact posGen_mono h

theorem posGen_image (f : M →* N) (A : Set M) :
    PosGen (f '' A) = f '' PosGen A := by
  apply Set.Subset.antisymm
  · intro g hg
    rw [posGen_eq_closure] at hg
    induction hg using Subsemigroup.closure_induction with
    | mem a ha =>
      obtain ⟨a, ha, rfl⟩ := ha
      exact ⟨a, subset_posGen ha, rfl⟩
    | mul a b ha hb ia ib =>
      obtain ⟨a, hpa, rfl⟩ := ia
      obtain ⟨b, hpb, rfl⟩ := ib
      exact ⟨a * b, posGen_mul hpa hpb, f.map_mul a b⟩
  · rintro _ ⟨g, ⟨L, hL, hA, rfl⟩, rfl⟩
    refine ⟨L.map f, ?_, ?_, ?_⟩
    · simpa using hL
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact ⟨a, hA a ha, rfl⟩
    · exact (map_list_prod f L).symm

end F2ZPositiveCone
