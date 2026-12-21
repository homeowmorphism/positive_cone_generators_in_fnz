module

public import F2nZPositiveCone.SourceTransfer

@[expose] public section

/-! Explicit finite-index permutations and cocycles of the actual power transversal. -/
namespace F2nZPositiveCone

open F2ZPositiveCone (H B)
open F2ZPositiveCone.Source

variable (d : ℕ) [NeZero d] (hd : Odd d)

/-- tau(-,h) is a permutation, transported from the proved right-coset action. -/
noncomputable def powerTau (h : H) : Fin d ≃ Fin d :=
  (powerRepresentativeEquiv d hd).trans
    ((representativePerm (powerTransversal_complement d hd) h).trans
      (powerRepresentativeEquiv d hd).symm)

theorem powerTau_representative (h : H) (k : Fin d) :
    B ^ (powerTau d hd h k).val =
      rightRep (powerTransversal_complement d hd) (B ^ k.val * h) := by
  have he := (powerRepresentativeEquiv d hd).apply_symm_apply
    (representativePerm (powerTransversal_complement d hd) h (powerRepresentativeEquiv d hd k))
  exact congrArg Subtype.val he

theorem powerTau_mul (h₁ h₂ : H) (k : Fin d) :
    powerTau d hd (h₁ * h₂) k = powerTau d hd h₂ (powerTau d hd h₁ k) := by
  apply (powerRepresentativeEquiv d hd).injective
  apply Subtype.ext
  change B ^ (powerTau d hd (h₁ * h₂) k).val =
    B ^ (powerTau d hd h₂ (powerTau d hd h₁ k)).val
  rw [powerTau_representative, powerTau_representative, powerTau_representative,
    rightRep_mul, mul_assoc]

/-- C(k,h) in the actual subgroup, without a normality assumption. -/
noncomputable def sourceCocycle (k : Fin d) (h : H) : sourceSubgroup d :=
  schreierDelta (powerTransversal_complement d hd) (B ^ k.val) h

theorem sourceCocycle_value (k : Fin d) (h : H) :
    (sourceCocycle d hd k h : H) = B ^ k.val * h * (B ^ (powerTau d hd h k).val)⁻¹ := by
  change B ^ k.val * h * (rightRep _ (B ^ k.val * h))⁻¹ = _
  rw [powerTau_representative]

theorem sourceCocycle_mul (k : Fin d) (h₁ h₂ : H) :
    sourceCocycle d hd k (h₁ * h₂) =
      sourceCocycle d hd k h₁ * sourceCocycle d hd (powerTau d hd h₁ k) h₂ := by
  unfold sourceCocycle
  rw [schreierDelta_mul, powerTau_representative]

theorem sourceTransfer_cocycle {A : Type*} [CommGroup A]
    (q : sourceSubgroup d →* A) (h : H) :
    sourceTransfer d hd q h = ∏ k : Fin d, q (sourceCocycle d hd k h) :=
  sourceTransfer_apply d hd q h

end F2nZPositiveCone
