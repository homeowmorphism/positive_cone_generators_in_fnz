module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic
public import Mathlib.Data.Set.Card
public import F2ZPositiveCone.Abelianization

@[expose] public section

/-!
# Why three positive generators cannot suffice

The lower bound has three steps. Surjectivity onto `ℤ³` makes the generator images span
`ℚ³`. If there were at most three generators, their images would therefore be a basis.
The linear functional taking value `1` on each basis vector would then be positive on
every nonempty positive word. But surjectivity supplies such a word with image zero.

The addendum instead expresses the negative of a basis vector as a nonnegative sum
and contradicts independence. Lean uses the same independence obstruction through
the functional and a nonempty zero-image word.

The two private lemmas below isolate the spanning and word-length steps. The remaining
theorems apply this obstruction to finite and arbitrary generating sets of our cone.
-/

namespace F2ZPositiveCone

-- View the integer image in a rational vector space, where dimension is available.
private def rationalImage {M : Type*} [Monoid M]
    (q : M →* Multiplicative (Fin 3 → ℤ)) (g : M) : Fin 3 → ℚ :=
  fun i => (Multiplicative.toAdd (q g) i : ℚ)

-- Full positive image forces the generator images to span the rational vector space.
private theorem rationalImage_span_eq_top {M : Type*} [Monoid M]
    (A : Finset M) (q : M →* Multiplicative (Fin 3 → ℤ))
    (hsurj : ∀ v : Fin 3 → ℤ, ∃ g ∈ PosGen (A : Set M),
      Multiplicative.toAdd (q g) = v) :
    Submodule.span ℚ (Set.range fun a : A => rationalImage q a.val) = ⊤ := by
  classical
  let r := rationalImage q
  have image_one : r 1 = 0 := by
    ext i
    simp [r, rationalImage]
  have image_mul : ∀ g h, r (g * h) = r g + r h := by
    intro g h
    ext i
    simp [r, rationalImage]
  let V := Submodule.span ℚ (Set.range fun a : A => r a.val)

  -- A product maps to a sum, so its image stays in the span of its letters.
  have word_image_mem : ∀ word : List M, (∀ a ∈ word, a ∈ A) → r word.prod ∈ V := by
    intro word
    induction word with
    | nil => intro _; simp [image_one]
    | cons a word ih =>
      intro letters_mem
      simp only [List.prod_cons, image_mul]
      exact V.add_mem (Submodule.subset_span ⟨⟨a, letters_mem a (by simp)⟩, rfl⟩)
        (ih fun b hb => letters_mem b (by simp [hb]))

  -- Each standard basis vector has an integer preimage represented by such a word.
  apply top_unique
  rw [← (Pi.basisFun ℚ (Fin 3)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨g, ⟨word, _, letters_mem, rfl⟩, image_eq⟩ := hsurj (Pi.single i 1)
  have rational_image_eq : r word.prod = (Pi.basisFun ℚ (Fin 3)) i := by
    ext j
    simp only [r, rationalImage, image_eq, Pi.basisFun_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [← rational_image_eq]
  exact word_image_mem word letters_mem

-- A linear functional taking value `1` on every generator counts letters, so it is
-- strictly positive on every nonempty positive word.
private theorem functional_pos_on_posGen {M : Type*} [Monoid M]
    (A : Finset M) (q : M →* Multiplicative (Fin 3 → ℤ))
    (f : (Fin 3 → ℚ) →ₗ[ℚ] ℚ)
    (generator_value : ∀ a ∈ A, f (rationalImage q a) = 1)
    {g : M} (hg : g ∈ PosGen (A : Set M)) :
    0 < f (rationalImage q g) := by
  let r := rationalImage q
  have image_one : r 1 = 0 := by
    ext i
    simp [r, rationalImage]
  have image_mul : ∀ g h, r (g * h) = r g + r h := by
    intro g h
    ext i
    simp [r, rationalImage]
  have word_value : ∀ word : List M, (∀ a ∈ word, a ∈ A) →
      f (r word.prod) = (word.length : ℚ) := by
    intro word
    induction word with
    | nil => simp [image_one]
    | cons a word ih =>
      intro letters_mem
      rw [List.prod_cons, image_mul, map_add, generator_value a (letters_mem a (by simp)),
        ih (fun b hb => letters_mem b (by simp [hb]))]
      simp [Nat.cast_add, add_comm]
  obtain ⟨word, nonempty, letters_mem, rfl⟩ := hg
  change 0 < f (r word.prod)
  rw [word_value word letters_mem]
  exact_mod_cast (List.length_pos_of_ne_nil nonempty)

/-- The dimension obstruction uses the image of the whole positive semigroup. -/
theorem min_card_of_image_univ {M : Type*} [Monoid M]
    (A : Finset M) (q : M →* Multiplicative (Fin 3 → ℤ))
    (hsurj : ∀ v : Fin 3 → ℤ, ∃ g ∈ PosGen (A : Set M),
      Multiplicative.toAdd (q g) = v) :
    4 ≤ A.card := by
  classical
  by_contra fewer_than_four
  let r := rationalImage q

  -- A spanning family of at most three vectors in ℚ³ must be a basis.
  have spans : ⊤ ≤ Submodule.span ℚ (Set.range fun a : A => r a.val) := by
    rw [rationalImage_span_eq_top A q hsurj]
  have card_le_dimension : Fintype.card A ≤ Module.finrank ℚ (Fin 3 → ℚ) := by
    simpa using (show A.card ≤ 3 by omega)
  have independent : LinearIndependent ℚ (fun a : A => r a.val) :=
    linearIndependent_of_top_le_span_of_card_le_finrank spans card_le_dimension
  let basis : Module.Basis A ℚ (Fin 3 → ℚ) := Module.Basis.mk independent spans

  -- Prescribe value 1 on the basis; linearity then measures the length of positive words.
  let lengthFunctional : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := basis.constr ℚ (fun _ => 1)
  have generator_value : ∀ a ∈ A, lengthFunctional (r a) = 1 := by
    intro a ha
    have value := basis.constr_basis ℚ (fun _ => (1 : ℚ)) ⟨a, ha⟩
    simpa [basis, lengthFunctional] using value

  -- Surjectivity includes zero, but a nonempty positive word has positive value.
  obtain ⟨g, positive_word, image_zero⟩ := hsurj 0
  have positive_value : 0 < lengthFunctional (r g) :=
    functional_pos_on_posGen A q lengthFunctional generator_value positive_word
  have rational_image_zero : r g = 0 := by
    ext i
    simp [r, rationalImage, image_zero]
  simp [rational_image_zero] at positive_value

/-- Infinite sets are handled by `encard`, whose infinite value is top. -/
theorem min_encard_of_image_univ {M : Type*} [Monoid M]
    (A : Set M) (q : M →* Multiplicative (Fin 3 → ℤ))
    (hsurj : ∀ v : Fin 3 → ℤ, ∃ g ∈ PosGen A,
      Multiplicative.toAdd (q g) = v) :
    4 ≤ A.encard := by
  classical
  by_contra hn
  have hlt : A.encard < 4 := lt_of_not_ge hn
  have hfin : A.Finite := Set.finite_of_encard_le_coe (k := 4) hlt.le
  have hcard := min_card_of_image_univ hfin.toFinset q (by simpa using hsurj)
  rw [hfin.encard_eq_coe_toFinset_card] at hlt
  have hcard' : (4 : ℕ∞) ≤ hfin.toFinset.card := by exact_mod_cast hcard
  exact (not_lt_of_ge hcard') hlt

/-- Every such generating set contains four distinct elements. -/
theorem four_element_subset_of_image_univ {M : Type*} [Monoid M]
    (A : Set M) (q : M →* Multiplicative (Fin 3 → ℤ))
    (hsurj : ∀ v : Fin 3 → ℤ, ∃ g ∈ PosGen A,
      Multiplicative.toAdd (q g) = v) :
    ∃ F : Finset M, (F : Set M) ⊆ A ∧ F.card = 4 := by
  classical
  obtain ⟨B, hBA, hB⟩ := Set.exists_subset_encard_eq
    (min_encard_of_image_univ A q hsurj)
  have hfin : B.Finite := Set.finite_of_encard_eq_coe (k := 4) hB
  refine ⟨hfin.toFinset, by simpa using hBA, ?_⟩
  rw [hfin.encard_eq_coe_toFinset_card] at hB
  exact_mod_cast hB

/-- Every finite set generating `PosGen T` as a semigroup has at least four elements.
Its elements may be any members of `G`. -/
theorem coordinate_min_card (A : Finset G)
    (hA : PosGen (A : Set G) = PosGen (T : Set G)) : 4 ≤ A.card :=
  min_card_of_image_univ A q (by simpa [hA] using q_PosGen_T_surjective)

/-- The lower bound extends to arbitrary, including infinite, generating sets. -/
theorem coordinate_min_encard (A : Set G)
    (hA : PosGen A = PosGen (T : Set G)) : 4 ≤ A.encard :=
  min_encard_of_image_univ A q (by simpa [hA] using q_PosGen_T_surjective)

/-- An arbitrary semigroup generating set contains four distinct members, expressed as a
four-element finite subset. -/
theorem coordinate_four_element_subset (A : Set G)
    (hA : PosGen A = PosGen (T : Set G)) :
    ∃ F : Finset G, (F : Set G) ⊆ A ∧ F.card = 4 :=
  four_element_subset_of_image_univ A q (by simpa [hA] using q_PosGen_T_surjective)

/-- The minimum number of semigroup generators of `PosGen T` is four.
The equality `PosGen T = P` is proved in `SourceBridge.lean`. -/
theorem coordinate_exact_minimum :
    S.card = 4 ∧ PosGen (S : Set G) = PosGen (T : Set G) ∧
      ∀ A : Finset G, PosGen (A : Set G) = PosGen (T : Set G) → 4 ≤ A.card :=
  ⟨S_card, PosGen_S_eq_T, coordinate_min_card⟩

end F2ZPositiveCone
