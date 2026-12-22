module

public import Mathlib

@[expose] public section

/-!
# Palomar statements: the number of generators of a positive cone of Fₙ × ℤ

These statements formalize Theorem 1.1 of Hang Lu Su, *The minimum number of
generators of a positive cone in Fₙ × ℤ* (hexagon:2612.06051v1), an addendum to
*Finitely generated positive cones in Fₙ × ℤ* (arXiv:2608.31103): the minimum
number of semigroup generators of a positive cone of Fₙ × ℤ is n + 2.
This module specifies the claims using only Mathlib and the definition below.
The corresponding proofs are in `Solution.lean`.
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
        n + 2 ≤ S.card := by
  sorry

/-- Addendum, Theorem 1.1(1), in the form that needs no auxiliary definitions:
for every even integer n ≥ 2, some set of exactly n + 2 elements generates a
strict positive cone of Fₙ × ℤ under nonempty products. -/
theorem exists_isPositiveCone_card_eq :
    ∀ n : ℕ, 2 ≤ n → Even n →
      ∃ S : Finset (FreeGroup (Fin n) × Multiplicative ℤ), S.card = n + 2 ∧
        IsPositiveCone
          (Subsemigroup.closure (S : Set (FreeGroup (Fin n) × Multiplicative ℤ))) := by
  sorry

end Palomar
