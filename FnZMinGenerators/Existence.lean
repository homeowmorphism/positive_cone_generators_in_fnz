module

public import F2nZPositiveCone
public import FnZPositiveCones.External.BaseCone
public import FnZMinGenerators.LowerBound

@[expose] public section

/-!
# A positive cone of `Fₙ × ℤ` with `n + 2` generators

This file joins two existing developments.

* `F2nZPositiveCone` proves that an explicit set `S k` of `2k + 2` elements generates, as a
  semigroup, the image `Q k` in `F₂ₖ × ℤ` of the positive words in `a` and `b` that lie in the
  subgroup `K`. It does not prove that `Q k` is a positive cone.
* `FnZPositiveCones` (the formalisation of arXiv:2608.31103) proves that `⟨a, b⟩⁺` is a positive
  cone of `Γ₂ = ⟨a, b | ba²b = a⟩`.

The two libraries define `Γ₂` separately, with the same presentation. We move the cone property
across the evident pair of homomorphisms, and then restrict it to `K` and transport it to
`F₂ₖ × ℤ` elementwise.
-/

namespace FnZMinGenerators

open F2ZPositiveCone (PosGen posGen_eq_closure)

/-! ## The two copies of `Γ₂` -/

namespace Bridge

open F2ZPositiveCone.Source in
/-- Generators of the Palomar copy of `Γ₂`, sent to this project's copy. -/
def toSourceLetter : FnZPositiveCones.GammaLetter → Gamma2
  | .a => aGamma
  | .b => bGamma

open FnZPositiveCones in
/-- Generators of this project's copy of `Γ₂`, sent to the Palomar copy. -/
def toPalomarLetter : F2ZPositiveCone.Source.GammaLetter → Gamma2
  | .a => aGamma
  | .b => bGamma

theorem toSourceLetter_relations (r : FreeGroup FnZPositiveCones.GammaLetter)
    (hr : r ∈ FnZPositiveCones.gammaRelations) : FreeGroup.lift toSourceLetter r = 1 := by
  have hr' : r = FnZPositiveCones.gammaRelator := by
    simpa [FnZPositiveCones.gammaRelations] using hr
  subst hr'
  simp only [FnZPositiveCones.gammaRelator, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of,
    toSourceLetter]
  exact mul_inv_eq_one.mpr F2ZPositiveCone.Source.gamma_relation

theorem toPalomarLetter_relations (r : FreeGroup F2ZPositiveCone.Source.GammaLetter)
    (hr : r ∈ F2ZPositiveCone.Source.gammaRelations) : FreeGroup.lift toPalomarLetter r = 1 := by
  have hr' : r = F2ZPositiveCone.Source.gammaRelator := by
    simpa [F2ZPositiveCone.Source.gammaRelations] using hr
  subst hr'
  simp only [F2ZPositiveCone.Source.gammaRelator, map_mul, map_pow, map_inv,
    FreeGroup.lift_apply_of, toPalomarLetter]
  exact mul_inv_eq_one.mpr FnZPositiveCones.gamma_relation

/-- The homomorphism from the Palomar copy of `Γ₂` to this project's copy. -/
def toSource : FnZPositiveCones.Gamma2 →* F2ZPositiveCone.Source.Gamma2 :=
  PresentedGroup.toGroup toSourceLetter_relations

/-- The homomorphism from this project's copy of `Γ₂` to the Palomar copy. -/
def toPalomar : F2ZPositiveCone.Source.Gamma2 →* FnZPositiveCones.Gamma2 :=
  PresentedGroup.toGroup toPalomarLetter_relations

@[simp] theorem toSource_a : toSource FnZPositiveCones.aGamma = F2ZPositiveCone.Source.aGamma :=
  PresentedGroup.toGroup.of _

@[simp] theorem toSource_b : toSource FnZPositiveCones.bGamma = F2ZPositiveCone.Source.bGamma :=
  PresentedGroup.toGroup.of _

@[simp] theorem toPalomar_a : toPalomar F2ZPositiveCone.Source.aGamma = FnZPositiveCones.aGamma :=
  PresentedGroup.toGroup.of _

@[simp] theorem toPalomar_b : toPalomar F2ZPositiveCone.Source.bGamma = FnZPositiveCones.bGamma :=
  PresentedGroup.toGroup.of _

theorem toSource_comp_toPalomar :
    toSource.comp toPalomar = MonoidHom.id F2ZPositiveCone.Source.Gamma2 := by
  apply PresentedGroup.ext
  intro x
  cases x
  · exact toSource_a
  · exact toSource_b

@[simp] theorem toSource_toPalomar (g : F2ZPositiveCone.Source.Gamma2) :
    toSource (toPalomar g) = g :=
  DFunLike.congr_fun toSource_comp_toPalomar g

/-- `⟨a, b⟩⁺` in this project's copy of `Γ₂`. -/
abbrev sourceCone : Subsemigroup F2ZPositiveCone.Source.Gamma2 :=
  Subsemigroup.closure
    ({F2ZPositiveCone.Source.aGamma, F2ZPositiveCone.Source.bGamma} :
      Set F2ZPositiveCone.Source.Gamma2)

theorem toPalomar_mem {g : F2ZPositiveCone.Source.Gamma2} (hg : g ∈ sourceCone) :
    toPalomar g ∈ FnZPositiveCones.basePositiveClosure := by
  induction hg using Subsemigroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [toPalomar_a]
      exact Subsemigroup.subset_closure (by simp)
    · rw [toPalomar_b]
      exact Subsemigroup.subset_closure (by simp)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact Subsemigroup.mul_mem _ hx hy

theorem toSource_mem {g : FnZPositiveCones.Gamma2}
    (hg : g ∈ FnZPositiveCones.basePositiveClosure) : toSource g ∈ sourceCone := by
  induction hg using Subsemigroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [toSource_a]
      exact Subsemigroup.subset_closure (by simp)
    · rw [toSource_b]
      exact Subsemigroup.subset_closure (by simp)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact Subsemigroup.mul_mem _ hx hy

/-- The identity is not a positive word, in this project's copy of `Γ₂`. -/
theorem sourceCone_one_not_mem : (1 : F2ZPositiveCone.Source.Gamma2) ∉ sourceCone := by
  intro h
  have h' := toPalomar_mem h
  rw [map_one] at h'
  exact FnZPositiveCones.baseCone.1 h'

/-- Every element of this project's copy of `Γ₂` is trivial, positive, or has positive
inverse. -/
theorem sourceCone_total (g : F2ZPositiveCone.Source.Gamma2) :
    g = 1 ∨ g ∈ sourceCone ∨ g⁻¹ ∈ sourceCone := by
  rcases FnZPositiveCones.baseCone.2 (toPalomar g) with h | h | h
  · left
    have h' := congrArg toSource h
    rwa [toSource_toPalomar, map_one] at h'
  · right; left
    have h' := toSource_mem h
    rwa [toSource_toPalomar] at h'
  · right; right
    have h' := toSource_mem h
    rwa [map_inv, toSource_toPalomar] at h'

end Bridge

/-! ## The cone generated by `S k` is a positive cone -/

open F2nZPositiveCone in
/-- The semigroup generated by the `2k + 2` elements of `S k` is a positive cone of
`F₂ₖ × ℤ`. -/
theorem isPositiveCone_closure_S (k : ℕ) (hk : 1 ≤ k) :
    IsPositiveCone (Subsemigroup.closure (S k : Set (G k))) := by
  have closure_eq : (Subsemigroup.closure (S k : Set (G k)) : Set (G k)) = Q k hk := by
    rw [← posGen_eq_closure, posGen_S k hk]
  have mem_iff : ∀ g : G k, g ∈ Subsemigroup.closure (S k : Set (G k)) ↔ g ∈ Q k hk := by
    intro g
    rw [← closure_eq]
    rfl
  -- Membership of `x : K` in the source cone, as a statement in `Γ₂`.
  have source_mem : ∀ x : K k hk, x ∈ PSource k hk ↔
      ((x : F2ZPositiveCone.H) : F2ZPositiveCone.Gamma2) ∈ Bridge.sourceCone := by
    intro x
    change ((x : F2ZPositiveCone.H) : F2ZPositiveCone.Gamma2) ∈
      PosGen ({F2ZPositiveCone.a, F2ZPositiveCone.b} : Set F2ZPositiveCone.Gamma2) ↔ _
    rw [posGen_eq_closure]
    rfl
  refine ⟨?_, ?_⟩
  · intro h
    rw [mem_iff] at h
    obtain ⟨x, hx, hx1⟩ := h
    have x_one : x = 1 := (Psi k hk).injective (hx1.trans (map_one _).symm)
    rw [source_mem, x_one] at hx
    exact Bridge.sourceCone_one_not_mem (by simpa using hx)
  · intro g
    obtain ⟨x, rfl⟩ := (Psi k hk).surjective g
    rcases Bridge.sourceCone_total ((x : F2ZPositiveCone.H) : F2ZPositiveCone.Gamma2)
      with h | h | h
    · left
      have x_one : x = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        simpa using h
      rw [x_one, map_one]
    · right; left
      rw [mem_iff]
      exact ⟨x, (source_mem x).mpr h, rfl⟩
    · right; right
      rw [mem_iff]
      refine ⟨x⁻¹, (source_mem x⁻¹).mpr ?_, map_inv _ _⟩
      simpa using h

/-- Addendum, Theorem 1.1(1), in the form that needs no auxiliary definitions: for even
`n ≥ 2`, some set of `n + 2` elements generates a positive cone of `Fₙ × ℤ`. -/
theorem exists_isPositiveCone_card_eq (n : ℕ) (hn : 2 ≤ n) (hEven : Even n) :
    ∃ S : Finset (FreeGroup (Fin n) × Multiplicative ℤ), S.card = n + 2 ∧
      IsPositiveCone
        (Subsemigroup.closure (S : Set (FreeGroup (Fin n) × Multiplicative ℤ))) := by
  obtain ⟨k, hk⟩ := hEven
  have n_eq : n = 2 * k := by omega
  subst n_eq
  have hk1 : 1 ≤ k := by omega
  exact ⟨F2nZPositiveCone.S k, F2nZPositiveCone.S_card k hk1, isPositiveCone_closure_S k hk1⟩

end FnZMinGenerators
