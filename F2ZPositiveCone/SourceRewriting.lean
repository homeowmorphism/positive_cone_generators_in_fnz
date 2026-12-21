module

public import F2ZPositiveCone.SourcePresentation

@[expose] public section

/-!
Adapted from `positive_cones_in_fnz` commit
`7bd2b0439aeded2e2bb0f1a778dc51c2e58c490a`, file `FnZPositiveCones/Schreier/Positive.lean`.
The complete required dependency closure is copied into this project and rebuilt.

# Positive Schreier rewriting

Right cosets have the form `K * g`. This file defines representatives and
Schreier factors and proves telescoping. The source-specific semigroup argument
in SourcePositive retains the first factor; no identity-exclusion assumption is needed.
-/

namespace F2ZPositiveCone.Source

universe u
variable {G : Type u} [Group G] {K : Subgroup G} {T : Set G}

/-- The representative of the right coset `K * g`. -/
noncomputable def rightRep (hT : Subgroup.IsComplement (K : Set G) T) (g : G) : G :=
  hT.toRightFun g

theorem rightRep_mem (hT : Subgroup.IsComplement (K : Set G) T) (g : G) :
    rightRep hT g ∈ T :=
  (hT.toRightFun g).property

theorem mul_rightRep_inv_mem (hT : Subgroup.IsComplement (K : Set G) T) (g : G) :
    g * (rightRep hT g)⁻¹ ∈ K :=
  hT.mul_inv_toRightFun_mem g

theorem rightRep_eq_of_mem (hT : Subgroup.IsComplement (K : Set G) T)
    {g t : G} (ht : t ∈ T) (hgt : g * t⁻¹ ∈ K) : rightRep hT g = t := by
  have hu := (Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hT) g
  have he : hT.toRightFun g = (⟨t, ht⟩ : T) :=
    hu.unique (mul_rightRep_inv_mem hT g) hgt
  exact congrArg Subtype.val he

@[simp] theorem rightRep_of_mem (hT : Subgroup.IsComplement (K : Set G) T)
    {t : G} (ht : t ∈ T) : rightRep hT t = t :=
  rightRep_eq_of_mem hT ht (by simp)

@[simp] theorem rightRep_one (hT : Subgroup.IsComplement (K : Set G) T)
    (hT1 : (1 : G) ∈ T) : rightRep hT 1 = 1 :=
  rightRep_of_mem hT hT1

theorem rightRep_of_mem_subgroup (hT : Subgroup.IsComplement (K : Set G) T)
    (hT1 : (1 : G) ∈ T) {g : G} (hg : g ∈ K) : rightRep hT g = 1 :=
  rightRep_eq_of_mem hT hT1 (by simpa using hg)

theorem rightRep_eq_iff (hT : Subgroup.IsComplement (K : Set G) T) (g h : G) :
    rightRep hT g = rightRep hT h ↔ g * h⁻¹ ∈ K := by
  constructor
  · intro he
    have hm := K.mul_mem (mul_rightRep_inv_mem hT g)
      (K.inv_mem (mul_rightRep_inv_mem hT h))
    simpa [he, mul_assoc] using hm
  · intro hgh
    apply rightRep_eq_of_mem hT (rightRep_mem hT h)
    have hm := K.mul_mem hgh (mul_rightRep_inv_mem hT h)
    simpa [mul_assoc] using hm

theorem rightRep_mul (hT : Subgroup.IsComplement (K : Set G) T) (g h : G) :
    rightRep hT (rightRep hT g * h) = rightRep hT (g * h) := by
  apply (rightRep_eq_iff hT _ _).2
  have hm := K.inv_mem (mul_rightRep_inv_mem hT g)
  simpa [mul_assoc] using hm

/-- The subgroup-valued Schreier factor. -/
noncomputable def schreierDelta (hT : Subgroup.IsComplement (K : Set G) T)
    (t p : G) : K :=
  ⟨t * p * (rightRep hT (t * p))⁻¹, mul_rightRep_inv_mem hT (t * p)⟩

theorem schreierDelta_mul (hT : Subgroup.IsComplement (K : Set G) T) (t p q : G) :
    schreierDelta hT t (p * q) =
      schreierDelta hT t p * schreierDelta hT (rightRep hT (t * p)) q := by
  apply Subtype.ext
  simp only [schreierDelta, Subgroup.coe_mul]
  rw [rightRep_mul]
  simp [mul_assoc]

@[simp] theorem schreierDelta_one_subgroup
    (hT : Subgroup.IsComplement (K : Set G) T) (hT1 : (1 : G) ∈ T) (p : K) :
    schreierDelta hT 1 (p : G) = p := by
  apply Subtype.ext
  simp [schreierDelta, rightRep_of_mem_subgroup hT hT1 p.property]


end F2ZPositiveCone.Source
