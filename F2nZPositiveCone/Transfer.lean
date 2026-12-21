module

public import F2ZPositiveCone.SourceRewriting
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Transfer for a right transversal. Normality is never assumed. -/
namespace F2nZPositiveCone

open F2ZPositiveCone.Source
open scoped BigOperators

variable {G : Type*} [Group G] {K : Subgroup G} {R : Set G}
  (hR : Subgroup.IsComplement (K : Set G) R)

/-- Right multiplication permutes the chosen representatives. -/
noncomputable def representativePerm (h : G) : Equiv.Perm R where
  toFun t := ⟨rightRep hR (t.val * h), rightRep_mem hR _⟩
  invFun t := ⟨rightRep hR (t.val * h⁻¹), rightRep_mem hR _⟩
  left_inv t := by
    apply Subtype.ext
    change rightRep hR (rightRep hR (t.val * h) * h⁻¹) = t.val
    rw [rightRep_mul, mul_inv_cancel_right, rightRep_of_mem hR t.property]
  right_inv t := by
    apply Subtype.ext
    change rightRep hR (rightRep hR (t.val * h⁻¹) * h) = t.val
    rw [rightRep_mul, inv_mul_cancel_right, rightRep_of_mem hR t.property]

@[simp] theorem representativePerm_val (h : G) (t : R) :
    (representativePerm hR h t).val = rightRep hR (t.val * h) := rfl

theorem representativePerm_mul (h₁ h₂ : G) (t : R) :
    representativePerm hR (h₁ * h₂) t =
      representativePerm hR h₂ (representativePerm hR h₁ t) := by
  apply Subtype.ext
  simp only [representativePerm_val, rightRep_mul, mul_assoc]

/-- The subgroup-valued cocycle for right cosets. -/
noncomputable def rightCocycle (t : R) (h : G) : K := schreierDelta hR t.val h

theorem rightCocycle_mul (t : R) (h₁ h₂ : G) :
    rightCocycle hR t (h₁ * h₂) =
      rightCocycle hR t h₁ * rightCocycle hR (representativePerm hR h₁ t) h₂ :=
  schreierDelta_mul hR t.val h₁ h₂

@[simp] theorem rightCocycle_one (t : R) : rightCocycle hR t 1 = 1 := by
  apply Subtype.ext
  simp [rightCocycle, schreierDelta]

variable [Fintype R] {A : Type*} [CommGroup A]

/-- In additive wrappers this product is the sum of the abelianized cocycle. -/
noncomputable def rightTransfer (q : K →* A) : G →* A where
  toFun h := ∏ t : R, q (rightCocycle hR t h)
  map_one' := by simp
  map_mul' h₁ h₂ := by
    simp only [rightCocycle_mul, map_mul, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp (representativePerm hR h₁) (fun t => q (rightCocycle hR t h₂))

theorem rightTransfer_apply (q : K →* A) (h : G) :
    rightTransfer hR q h = ∏ t : R, q (rightCocycle hR t h) := rfl

theorem rightTransfer_commutator (q : K →* A) (x y : G) :
    rightTransfer hR q (y⁻¹ * x⁻¹ * y * x) = 1 := by
  simp [map_mul, map_inv, mul_comm]

end F2nZPositiveCone
