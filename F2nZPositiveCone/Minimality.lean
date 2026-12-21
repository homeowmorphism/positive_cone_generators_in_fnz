module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic
public import Mathlib.Data.Set.Card
public import F2ZPositiveCone.Basic

@[expose] public section

/-!
Dimension-general adaptation of the checked base project
`F2ZPositiveCone/Minimality.lean`. The source-specific cone is not assumed here.
The proof uses rational span only for the cardinal obstruction; its hypothesis
requires the full integer lattice image with nonempty word witnesses.
-/

namespace F2nZPositiveCone

open F2ZPositiveCone

/-- The dimension obstruction uses the image of the whole positive semigroup. -/
theorem min_card_of_image_univ {M : Type*} [Monoid M]
    (r : ℕ) (A : Finset M) (q : M →* Multiplicative (Fin r → ℤ))
    (hsurj : ∀ v : Fin r → ℤ, ∃ g ∈ PosGen (A : Set M),
      Multiplicative.toAdd (q g) = v) :
    r + 1 ≤ A.card := by
  classical
  let vector : M → (Fin r → ℚ) := fun g i => (Multiplicative.toAdd (q g) i : ℚ)
  have vector_one : vector 1 = 0 := by
    ext i
    simp [vector]
  have vector_mul : ∀ g h, vector (g * h) = vector g + vector h := by
    intro g h
    ext i
    simp [vector]
  let V := Submodule.span ℚ (Set.range fun a : A => vector a.val)
  have vector_prod_mem : ∀ L : List M, (∀ a ∈ L, a ∈ A) → vector L.prod ∈ V := by
    intro L
    induction L with
    | nil => intro _; simp [vector_one]
    | cons a L ih =>
      intro hL
      simp only [List.prod_cons, vector_mul]
      exact V.add_mem (Submodule.subset_span ⟨⟨a, hL a (by simp)⟩, rfl⟩)
        (ih fun b hb => hL b (by simp [hb]))
  have hspan : ⊤ ≤ V := by
    rw [← (Pi.basisFun ℚ (Fin r)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨g, ⟨L, _, hL, rfl⟩, hg⟩ := hsurj (Pi.single i 1)
    have h := vector_prod_mem L hL
    have heq : vector L.prod = (Pi.basisFun ℚ (Fin r)) i := by
      ext j
      simp only [vector, hg, Pi.basisFun_apply]
      by_cases hij : i = j <;> simp [hij]
    rw [← heq]
    exact h
  by_contra hcard
  have hle : Fintype.card A ≤ Module.finrank ℚ (Fin r → ℚ) := by
    simpa using (show A.card ≤ r by omega)
  have hli : LinearIndependent ℚ (fun a : A => vector a.val) :=
    linearIndependent_of_top_le_span_of_card_le_finrank hspan hle
  let b : Module.Basis A ℚ (Fin r → ℚ) := Module.Basis.mk hli hspan
  let f : (Fin r → ℚ) →ₗ[ℚ] ℚ := b.constr ℚ (fun _ => 1)
  have hf : ∀ a ∈ A, f (vector a) = 1 := by
    intro a ha
    have h := b.constr_basis ℚ (fun _ => (1 : ℚ)) ⟨a, ha⟩
    simpa [b, f] using h
  have hfprod : ∀ L : List M, (∀ a ∈ L, a ∈ A) →
      f (vector L.prod) = (L.length : ℚ) := by
    intro L
    induction L with
    | nil => simp [vector_one]
    | cons a L ih =>
      intro hL
      rw [List.prod_cons, vector_mul, map_add, hf a (hL a (by simp)),
        ih (fun c hc => hL c (by simp [hc]))]
      simp [Nat.cast_add, add_comm]
  obtain ⟨g, ⟨L, hne, hL, rfl⟩, hg⟩ := hsurj 0
  have hr : vector L.prod = 0 := by ext i; simp [vector, hg]
  have hz : (L.length : ℚ) = 0 := by simpa [hr] using (hfprod L hL).symm
  have : L.length = 0 := by exact_mod_cast hz
  exact hne (List.length_eq_zero_iff.mp this)

/-- Infinite sets are handled by `encard`, whose infinite value is top. -/
theorem min_encard_of_image_univ {M : Type*} [Monoid M]
    (r : ℕ) (A : Set M) (q : M →* Multiplicative (Fin r → ℤ))
    (hsurj : ∀ v : Fin r → ℤ, ∃ g ∈ PosGen A,
      Multiplicative.toAdd (q g) = v) :
    (r + 1 : ℕ) ≤ A.encard := by
  classical
  by_contra hn
  have hlt : A.encard < (r + 1 : ℕ) := lt_of_not_ge hn
  have hfin : A.Finite := Set.finite_of_encard_le_coe (k := r + 1) hlt.le
  have hcard := min_card_of_image_univ r hfin.toFinset q (by simpa using hsurj)
  rw [hfin.encard_eq_coe_toFinset_card] at hlt
  have hcard' : ((r + 1 : ℕ) : ℕ∞) ≤ hfin.toFinset.card := by exact_mod_cast hcard
  exact (not_lt_of_ge hcard') hlt

/-- Every such generating set contains an actual finite subset of size `r + 1`. -/
theorem finite_subset_of_image_univ {M : Type*} [Monoid M]
    (r : ℕ) (A : Set M) (q : M →* Multiplicative (Fin r → ℤ))
    (hsurj : ∀ v : Fin r → ℤ, ∃ g ∈ PosGen A,
      Multiplicative.toAdd (q g) = v) :
    ∃ F : Finset M, (F : Set M) ⊆ A ∧ F.card = r + 1 := by
  classical
  obtain ⟨B, hBA, hB⟩ := Set.exists_subset_encard_eq
    (min_encard_of_image_univ r A q hsurj)
  have hfin : B.Finite := Set.finite_of_encard_eq_coe (k := r + 1) hB
  refine ⟨hfin.toFinset, by simpa using hBA, ?_⟩
  rw [hfin.encard_eq_coe_toFinset_card] at hB
  exact_mod_cast hB

end F2nZPositiveCone
