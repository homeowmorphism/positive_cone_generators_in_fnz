module

public import FnZMinGenerators.LowerBound
public import FnZMinGenerators.Existence

@[expose] public section

/-!
# Palomar proofs: the number of generators of a positive cone of Fₙ × ℤ

The definition and theorem types below match `Challenge.lean`. Their proofs use
`FnZMinGenerators.LowerBound` (Lemma 4.1 of the addendum) and
`FnZMinGenerators.Existence`, which joins this project's generation theorem to the
formalization of arXiv:2608.31103.
-/

namespace Palomar

universe u

/-- A strict positive cone for a left order on a group: it is a subsemigroup
excluding the identity, and every nonidentity element or its inverse belongs to it. -/
def IsPositiveCone {G : Type u} [Group G] (P : Subsemigroup G) : Prop :=
  (1 : G) ∉ P ∧ ∀ g : G, g = 1 ∨ g ∈ P ∨ g⁻¹ ∈ P

/-- Addendum, Theorem 1.1(2): a finite set that generates a strict positive cone
of Fₙ × ℤ under nonempty products has at least n + 2 elements. -/
theorem card_ge_of_isPositiveCone :
    ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (FreeGroup (Fin n) × Multiplicative ℤ),
        IsPositiveCone
          (Subsemigroup.closure (S : Set (FreeGroup (Fin n) × Multiplicative ℤ))) →
        n + 2 ≤ S.card :=
  fun n hn S hS ↦ FnZMinGenerators.card_ge_of_isPositiveCone n hn S hS

/-- Addendum, Theorem 1.1(1), in the form that needs no auxiliary definitions:
for every even integer n ≥ 2, some set of exactly n + 2 elements generates a
strict positive cone of Fₙ × ℤ under nonempty products. -/
theorem exists_isPositiveCone_card_eq :
    ∀ n : ℕ, 2 ≤ n → Even n →
      ∃ S : Finset (FreeGroup (Fin n) × Multiplicative ℤ), S.card = n + 2 ∧
        IsPositiveCone
          (Subsemigroup.closure (S : Set (FreeGroup (Fin n) × Multiplicative ℤ))) :=
  fun n hn hEven ↦ FnZMinGenerators.exists_isPositiveCone_card_eq n hn hEven

end Palomar
