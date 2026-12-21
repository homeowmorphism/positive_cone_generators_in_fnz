module

public import F2ZPositiveCone.SourceBridge
public import F2ZPositiveCone.Minimality

@[expose] public section

/-!
# The minimum number of generators of P

Start with `source_exact_minimum` for the theorem, or `verified_source_result` for
both generating sets and the lower bound on arbitrary sets. `PosGen` always means
nonempty products; `Finset.card` counts a finite set and `Set.encard` also handles
infinite sets.

The proof has three mathematical ingredients:
* `PosGen_S_eq_T` in the file `Coordinates.lean`: three product identities
  reduce seven generators to four (all declarations share namespace `F2ZPositiveCone`).
* `q_PosGen_T_surjective` in `Abelianization.lean`: the positive image is all of `ℤ³`.
* `min_card_of_image_univ` in `Minimality.lean`: three generators cannot have that image.

Here `P` is the image under `psi : H ≃* G` of the elements of `H` represented by
nonempty positive words in `a` and `b`, where `H` is the kernel of the residue map
on `Γ₂ = ⟨a, b | ba²b = a⟩`. The theorem `PosGen_T_eq_P` in `SourceBridge.lean`
proves that `T` generates this set.
-/

namespace F2ZPositiveCone

/-- Every vector in ℤ³ is the image under `q` of an element of `P`. -/
theorem q_P_surjective : ∀ v : Fin 3 → ℤ,
    ∃ g ∈ P, Multiplicative.toAdd (q g) = v := by
  simpa only [PosGen_T_eq_P] using q_PosGen_T_surjective

theorem q_image_P : q '' P = Set.univ := by
  rw [← PosGen_T_eq_P, q_image_PosGen_T]

/-- Every finite semigroup generating set of `P` has at least four elements. -/
theorem source_min_card (A : Finset G)
    (hA : PosGen (A : Set G) = P) : 4 ≤ A.card :=
  coordinate_min_card A (hA.trans PosGen_T_eq_P.symm)

/-- The same lower bound for finite or infinite generating sets, using `Set.encard`. -/
theorem source_min_encard (A : Set G)
    (hA : PosGen A = P) : 4 ≤ A.encard :=
  coordinate_min_encard A (hA.trans PosGen_T_eq_P.symm)

/-- Every semigroup generating set of `P` contains four distinct elements. -/
theorem source_four_element_subset (A : Set G)
    (hA : PosGen A = P) :
    ∃ F : Finset G, (F : Set G) ⊆ A ∧ F.card = 4 :=
  coordinate_four_element_subset A (hA.trans PosGen_T_eq_P.symm)

theorem fewer_than_four_cannot_generate (A : Set G) (hA : A.encard < 4) :
    PosGen A ≠ P := by
  intro h
  exact (not_lt_of_ge (source_min_encard A h)) hA

/-- The four elements of `S` generate `P`, and no smaller set does. -/
theorem source_exact_minimum :
    S.card = 4 ∧ (S : Set G) ⊆ P ∧ PosGen (S : Set G) = P ∧
      ∀ A : Finset G, PosGen (A : Set G) = P → 4 ≤ A.card := by
  refine ⟨S_card, S_subset_P, ?_, ?_⟩
  · exact PosGen_S_eq_P
  · exact source_min_card

/-- Both `T` and `S` generate `P`. They have seven and four elements, respectively,
and every semigroup generating set of `P` contains at least four elements. -/
theorem verified_source_result :
    T.card = 7 ∧ S.card = 4 ∧ (S : Set G) ⊆ P ∧
      PosGen (S : Set G) = PosGen (T : Set G) ∧ PosGen (T : Set G) = P ∧
      (∀ A : Finset G, PosGen (A : Set G) = P → 4 ≤ A.card) ∧
      (∀ A : Set G, PosGen A = P →
        ∃ F : Finset G, (F : Set G) ⊆ A ∧ F.card = 4) :=
  ⟨T_card, S_card, S_subset_P, PosGen_S_eq_T, PosGen_T_eq_P,
    source_min_card, source_four_element_subset⟩

end F2ZPositiveCone
