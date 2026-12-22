module

public import Mathlib

@[expose] public section

/-!
# A lower bound for the number of generators of a positive cone

Lemma 4.1 of Hang Lu Su, *The minimum number of generators of a positive cone in Fₙ × ℤ*
(hexagon:2612.06051v1), an addendum to *Finitely generated positive cones in Fₙ × ℤ*
(arXiv:2608.31103): if a positive cone of a group `G` is generated as a semigroup by a finite
set `S`, and `G` has a homomorphism to a rational vector space of dimension `r ≥ 2` whose image
spans, then `S` has at least `r + 1` elements.

The proof is the one in the addendum. If `S` had at most `r` elements, the images of `S` would
be a basis. Take the linear functional with value one on each basis vector. It is positive on
the cone, but it vanishes on `s₁ * s₂⁻¹` for distinct `s₁, s₂ ∈ S`, and that element or its
inverse lies in the cone.
-/

namespace FnZMinGenerators

universe u

/-- A strict positive cone for a left order on a group: it is a subsemigroup
excluding the identity, and every nonidentity element or its inverse belongs to it.
This is the definition used in the Palomar statements for arXiv:2608.31103. -/
def IsPositiveCone {G : Type u} [Group G] (P : Subsemigroup G) : Prop :=
  (1 : G) ∉ P ∧ ∀ g : G, g = 1 ∨ g ∈ P ∨ g⁻¹ ∈ P

/-- The general lower bound: a finite set that generates a positive cone of `G` has at least
`r + 1` elements, whenever `G` maps to `ℚ^r` with spanning image and `r ≥ 2`. -/
theorem card_ge_of_isPositiveCone_of_span {G : Type u} [Group G] (r : ℕ) (hr : 2 ≤ r)
    (f : G →* Multiplicative (Fin r → ℚ))
    (hf : ⊤ ≤ Submodule.span ℚ (Set.range fun g : G ↦ Multiplicative.toAdd (f g)))
    (S : Finset G) (hS : IsPositiveCone (Subsemigroup.closure (S : Set G))) :
    r + 1 ≤ S.card := by
  classical
  let vec : G → (Fin r → ℚ) := fun g ↦ Multiplicative.toAdd (f g)
  have vec_one : vec 1 = 0 := by simp [vec]
  have vec_mul : ∀ g h, vec (g * h) = vec g + vec h := by
    intro g h
    simp [vec]
  have vec_inv : ∀ g, vec g⁻¹ = -vec g := by
    intro g
    simp [vec]
  let V := Submodule.span ℚ (Set.range fun a : S ↦ vec a.val)
  -- The images of `S` span, because `S` generates `G` as a group.
  have cone_mem : ∀ g ∈ Subsemigroup.closure (S : Set G), vec g ∈ V := by
    intro g hg
    induction hg using Subsemigroup.closure_induction with
    | mem a ha => exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    | mul a b ha hb ia ib =>
      rw [vec_mul]
      exact V.add_mem ia ib
  have all_mem : ∀ g, vec g ∈ V := by
    intro g
    rcases hS.2 g with rfl | hg | hg
    · rw [vec_one]
      exact V.zero_mem
    · exact cone_mem g hg
    · have h := V.neg_mem (cone_mem g⁻¹ hg)
      rwa [vec_inv, neg_neg] at h
  have spans : ⊤ ≤ V := by
    refine hf.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨g, rfl⟩
    exact all_mem g
  by_contra few
  -- With at most `r` elements, the images of `S` form a basis.
  have card_le : Fintype.card S ≤ Module.finrank ℚ (Fin r → ℚ) := by
    simpa using (show S.card ≤ r by omega)
  have independent : LinearIndependent ℚ (fun a : S ↦ vec a.val) :=
    linearIndependent_of_top_le_span_of_card_le_finrank spans card_le
  let basis : Module.Basis S ℚ (Fin r → ℚ) := Module.Basis.mk independent spans
  have card_eq : S.card = r := by
    have h := Module.finrank_eq_card_basis basis
    simpa using h.symm
  -- The functional with value one on each basis vector is positive on the cone.
  let length : (Fin r → ℚ) →ₗ[ℚ] ℚ := basis.constr ℚ (fun _ ↦ 1)
  have length_gen : ∀ a ∈ S, length (vec a) = 1 := by
    intro a ha
    have h := basis.constr_basis ℚ (fun _ ↦ (1 : ℚ)) ⟨a, ha⟩
    simpa [basis, length] using h
  have length_pos : ∀ g ∈ Subsemigroup.closure (S : Set G), 0 < length (vec g) := by
    intro g hg
    induction hg using Subsemigroup.closure_induction with
    | mem a ha =>
      rw [length_gen a ha]
      exact one_pos
    | mul a b ha hb ia ib =>
      rw [vec_mul, map_add]
      exact add_pos ia ib
  -- It vanishes on `s₁ * s₂⁻¹`, which is not the identity.
  obtain ⟨s₁, hs₁, s₂, hs₂, distinct⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have length_zero : length (vec (s₁ * s₂⁻¹)) = 0 := by
    rw [vec_mul, vec_inv, map_add, map_neg, length_gen s₁ hs₁, length_gen s₂ hs₂]
    ring
  rcases hS.2 (s₁ * s₂⁻¹) with h | h | h
  · exact distinct (mul_inv_eq_one.mp h)
  · have pos := length_pos _ h
    rw [length_zero] at pos
    exact lt_irrefl _ pos
  · have pos := length_pos _ h
    rw [vec_inv, map_neg, length_zero, neg_zero] at pos
    exact lt_irrefl _ pos

/-- The abelianisation of `Fₙ × ℤ`, with rational coefficients: the first `n` coordinates are
the exponent sums of the free generators and the last one is the `ℤ` coordinate. -/
def abelianisation (n : ℕ) :
    FreeGroup (Fin n) × Multiplicative ℤ →* Multiplicative (Fin (n + 1) → ℚ) :=
  MonoidHom.coprod
    (FreeGroup.lift fun i ↦ Multiplicative.ofAdd (Pi.single (Fin.castSucc i) (1 : ℚ)))
    (zpowersHom (Multiplicative (Fin (n + 1) → ℚ))
      (Multiplicative.ofAdd (Pi.single (Fin.last n) (1 : ℚ))))

theorem abelianisation_span (n : ℕ) :
    ⊤ ≤ Submodule.span ℚ (Set.range fun g : FreeGroup (Fin n) × Multiplicative ℤ ↦
      Multiplicative.toAdd (abelianisation n g)) := by
  rw [← (Pi.basisFun ℚ (Fin (n + 1))).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  apply Submodule.subset_span
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact ⟨(1, Multiplicative.ofAdd 1), by simp [abelianisation]⟩
  · exact ⟨(FreeGroup.of i, 1), by simp [abelianisation]⟩

/-- Addendum, Theorem 1.1(2): a finite set that generates a positive cone of `Fₙ × ℤ` has at
least `n + 2` elements. -/
theorem card_ge_of_isPositiveCone (n : ℕ) (hn : 1 ≤ n)
    (S : Finset (FreeGroup (Fin n) × Multiplicative ℤ))
    (hS : IsPositiveCone (Subsemigroup.closure (S : Set (FreeGroup (Fin n) × Multiplicative ℤ)))) :
    n + 2 ≤ S.card :=
  card_ge_of_isPositiveCone_of_span (n + 1) (by omega) (abelianisation n)
    (abelianisation_span n) S hS

end FnZMinGenerators
