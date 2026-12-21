module

public import F2ZPositiveCone.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

/-!
A positive zero relation upgrades full group generation to full nonempty
semigroup generation in an arbitrary abelian group. Lists retain multiplicities.
For integer lattices use `Multiplicative (Fin r → ℤ)`.
-/

namespace F2nZPositiveCone

open F2ZPositiveCone

/-- A nonempty list with product one supplies a nonempty positive expression
for each inverse generator. Appending the original list keeps the expression
nonempty even when erasing its only entry would give an empty list. -/
theorem inverse_mem_posGen_of_zero_product {A : Type*} [CommGroup A]
    (L : List A) (hne : L ≠ []) (hzero : L.prod = 1)
    {a : A} (ha : a ∈ L) : a⁻¹ ∈ PosGen {b | b ∈ L} := by
  classical
  have he : (L.erase a).prod = a⁻¹ := by
    have h := congrArg (fun b => a⁻¹ * b) ((List.prod_erase ha).trans hzero)
    simpa using h
  refine ⟨L.erase a ++ L, ?_, ?_, ?_⟩
  · intro h
    exact hne (List.append_eq_nil_iff.mp h).2
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_of_mem_erase hb
    · exact hb
  · simp [List.prod_append, he, hzero]

/-- Full group generation and a nonempty positive zero relation imply full
nonempty semigroup generation. No rational-span hypothesis replaces the
integer/group generation assumption. -/
theorem posGen_eq_univ_of_zero_product {A : Type*} [CommGroup A]
    (L : List A) (hne : L ≠ []) (hzero : L.prod = 1)
    (hgen : Subgroup.closure {a | a ∈ L} = ⊤) :
    PosGen {a | a ∈ L} = Set.univ := by
  have hunit : (1 : A) ∈ PosGen {a | a ∈ L} :=
    ⟨L, hne, fun _ h => h, hzero⟩
  have hclosure : ∀ a ∈ Subgroup.closure {a | a ∈ L},
      a ∈ PosGen {a | a ∈ L} ∧ a⁻¹ ∈ PosGen {a | a ∈ L} := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      exact ⟨subset_posGen ha, inverse_mem_posGen_of_zero_product L hne hzero ha⟩
    | one => simpa using And.intro hunit hunit
    | mul a b ha hb ia ib =>
      exact ⟨posGen_mul ia.1 ib.1, by
        rw [mul_inv_rev]
        exact posGen_mul ib.2 ia.2⟩
    | inv a ha ia => simpa using And.intro ia.2 ia.1
  apply Set.eq_univ_of_forall
  intro a
  exact (hclosure a (by rw [hgen]; trivial)).1

/-- A source list generating its group, whose image has a positive zero
relation, maps onto every point of a surjective abelian quotient through
nonempty positive words. -/
theorem image_posGen_eq_univ_of_zero_product
    {G A : Type*} [Group G] [CommGroup A]
    (q : G →* A) (L : List G) (hne : L ≠ [])
    (hzero : (L.map q).prod = 1)
    (hgen : Subgroup.closure {g | g ∈ L} = ⊤)
    (hq : Function.Surjective q) :
    q '' PosGen {g | g ∈ L} = Set.univ := by
  have hmap : {a | a ∈ L.map q} = q '' {g | g ∈ L} := by
    ext a
    simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  have hmapgen : Subgroup.closure {a | a ∈ L.map q} = ⊤ := by
    rw [hmap, ← MonoidHom.map_closure, hgen]
    exact Subgroup.map_top_of_surjective q hq
  have hresult := posGen_eq_univ_of_zero_product (L.map q)
    (by simpa using hne) hzero hmapgen
  rw [hmap, posGen_image] at hresult
  exact hresult

end F2nZPositiveCone
