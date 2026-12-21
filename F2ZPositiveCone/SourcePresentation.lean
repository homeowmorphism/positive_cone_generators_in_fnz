module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Adapted from `positive_cones_in_fnz` commit
`7bd2b0439aeded2e2bb0f1a778dc51c2e58c490a`, `FnZPositiveCones/Interfaces.lean`.
Only the exact source presentation and needed direct-product definition are retained. -/

namespace F2ZPositiveCone.Source

/-- The infinite cyclic factor is multiplicative in a direct product of groups. -/
abbrev FnZ (n : ℕ) := FreeGroup (Fin n) × Multiplicative ℤ

/-- The two generators `a` and `b` of `Gamma2`. -/
inductive GammaLetter
  | a
  | b
  deriving DecidableEq

/-- The relation b a² b = a encoded as a relator equal to one. -/
def gammaRelator : FreeGroup GammaLetter :=
  FreeGroup.of GammaLetter.b * FreeGroup.of GammaLetter.a ^ (2 : ℕ) *
    FreeGroup.of GammaLetter.b * (FreeGroup.of GammaLetter.a)⁻¹

/-- The single defining relator of `Gamma2`. -/
def gammaRelations : Set (FreeGroup GammaLetter) := {gammaRelator}

/-- The actual presented group Γ₂ = ⟨a, b | b a² b = a⟩. -/
abbrev Gamma2 := PresentedGroup gammaRelations

/-- The generator `a` of `Gamma2`. -/
def aGamma : Gamma2 := PresentedGroup.of GammaLetter.a

/-- The generator `b` of `Gamma2`. -/
def bGamma : Gamma2 := PresentedGroup.of GammaLetter.b

/-- The semigroup P₂ = ⟨a, b⟩⁺ of `Gamma2`: all nonempty products of a and b. -/
def basePositiveClosure : Subsemigroup Gamma2 :=
  Subsemigroup.closure ({aGamma, bGamma} : Set Gamma2)


end F2ZPositiveCone.Source
