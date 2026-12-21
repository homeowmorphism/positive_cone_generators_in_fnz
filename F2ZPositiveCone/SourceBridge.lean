module

public import F2ZPositiveCone.Coordinates
public import F2ZPositiveCone.SourceConversions
public import F2ZPositiveCone.SourcePositive

@[expose] public section

/-! The group `Γ₂ = ⟨a, b | ba²b = a⟩`, the isomorphism `H ≃ F₂ × ℤ`,
and the equality `PosGen T = P`. -/
namespace F2ZPositiveCone

/-- The group `Γ₂ = ⟨a, b | ba²b = a⟩`. -/
abbrev Gamma2 := Source.Gamma2
abbrev a : Gamma2 := Source.aGamma
abbrev b : Gamma2 := Source.bGamma
abbrev phi : Gamma2 →* Multiplicative (ZMod 6) := Source.gamma_phi
/-- The kernel of `phi : Γ₂ → ℤ/6ℤ`, where `phi a = 4` and `phi b = 1`. -/
abbrev H : Subgroup Gamma2 := Source.gammaH

theorem source_relation : b * a ^ 2 * b = a := Source.gamma_relation
@[simp] theorem phi_a : phi a = Multiplicative.ofAdd 4 := Source.gamma_phi_a
@[simp] theorem phi_b : phi b = Multiplicative.ofAdd 1 := Source.gamma_phi_b
theorem phi_surjective : Function.Surjective phi := Source.gamma_phi_surjective

def X : H := Source.gammaX
def C : H := Source.gammaY0
def Z : H := Source.gammaZ

def u0 : H := Source.gammaA 0
def u1 : H := Source.gammaA 1
def u2 : H := Source.gammaA 2
def u3 : H := Source.gammaA 3
def u4 : H := Source.gammaA 4
def u5 : H := Source.gammaA 5
def B : H := Source.gammaC

@[simp] theorem X_coe : (X : Gamma2) = a * b ^ 2 := rfl
@[simp] theorem C_coe : (C : Gamma2) = a ^ 2 * b ^ 2 * a ^ 2 := rfl
@[simp] theorem Z_coe : (Z : Gamma2) = a ^ 3 := rfl
@[simp] theorem u0_coe : (u0 : Gamma2) = a * b ^ 2 := by simp [u0, Source.gammaA, a, b]
@[simp] theorem u1_coe : (u1 : Gamma2) = b⁻¹ * a * b ^ 3 := by simp [u1, Source.gammaA, a, b]
@[simp] theorem u2_coe : (u2 : Gamma2) = b ^ (-2 : ℤ) * a * b ^ 4 := by simp [u2, Source.gammaA, a, b]
@[simp] theorem u3_coe : (u3 : Gamma2) = b ^ (-3 : ℤ) * a * b ^ 5 := by simp [u3, Source.gammaA, a, b]
@[simp] theorem u4_coe : (u4 : Gamma2) = b ^ (-4 : ℤ) * a := by simp [u4, Source.gammaA, a, b]
@[simp] theorem u5_coe : (u5 : Gamma2) = b ^ (-5 : ℤ) * a * b := by simp [u5, Source.gammaA, a, b]
@[simp] theorem B_coe : (B : Gamma2) = b ^ 6 := rfl

theorem X_mem_H : a * b ^ 2 ∈ H := X.property
theorem C_mem_H : a ^ 2 * b ^ 2 * a ^ 2 ∈ H := C.property
theorem Z_mem_H : a ^ 3 ∈ H := Z.property

theorem u0_mem_H : a * b ^ 2 ∈ H := u0_coe ▸ u0.property
theorem u1_mem_H : b⁻¹ * a * b ^ 3 ∈ H := u1_coe ▸ u1.property
theorem u2_mem_H : b ^ (-2 : ℤ) * a * b ^ 4 ∈ H := u2_coe ▸ u2.property
theorem u3_mem_H : b ^ (-3 : ℤ) * a * b ^ 5 ∈ H := u3_coe ▸ u3.property
theorem u4_mem_H : b ^ (-4 : ℤ) * a ∈ H := u4_coe ▸ u4.property
theorem u5_mem_H : b ^ (-5 : ℤ) * a * b ∈ H := u5_coe ▸ u5.property
theorem B_mem_H : b ^ 6 ∈ H := B_coe ▸ B.property

/-- The isomorphism `H ≃ F₂ × ℤ` sending `X`, `C`, `Z` to `x`, `y`, `z`. -/
noncomputable def psi : H ≃* G := Source.H_marked_product_equiv

@[simp] theorem psi_X : psi X = x := Source.H_marked_product_equiv_X
@[simp] theorem psi_C : psi C = y := Source.H_marked_product_equiv_Y
@[simp] theorem psi_Z : psi Z = z := Source.H_marked_product_equiv_Z

theorem marked_isomorphism_exists :
    ∃ e : H ≃* G, e X = x ∧ e C = y ∧ e Z = z :=
  ⟨psi, psi_X, psi_C, psi_Z⟩

@[simp] theorem psi_u0 : psi u0 = t0 := Source.psi_u0
@[simp] theorem psi_u1 : psi u1 = t1 := Source.psi_u1
@[simp] theorem psi_u2 : psi u2 = t2 := Source.psi_u2
@[simp] theorem psi_u3 : psi u3 = t3 := Source.psi_u3
@[simp] theorem psi_u4 : psi u4 = t4 := Source.psi_u4
@[simp] theorem psi_u5 : psi u5 = t5 := Source.psi_u5
@[simp] theorem psi_B : psi B = tB := Source.psi_B

/-- Elements of `H` represented by nonempty words in `a` and `b`, without inverses. -/
def P_H : Set H := {h | (h : Gamma2) ∈ PosGen ({a, b} : Set Gamma2)}

/-- The image of `P_H` under the isomorphism `psi : H ≃ F₂ × ℤ`. -/
def P : Set G := psi '' P_H

/-- The seven Schreier generators `u0`, …, `u5`, `B` in `H`. -/
def Y : Set H := Source.gammaGenerators

theorem Y_eq : Y = {u0, u1, u2, u3, u4, u5, B} := by
  ext h
  constructor
  · rintro (⟨i, rfl⟩ | hh)
    · fin_cases i <;> simp [u0, u1, u2, u3, u4, u5]
    · have hh' : h = B := hh
      simp [hh']
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inl ⟨3, rfl⟩
    · exact Or.inl ⟨4, rfl⟩
    · exact Or.inl ⟨5, rfl⟩
    · exact Or.inr rfl

theorem PosGen_Y_eq_P_H : PosGen Y = P_H := by
  rw [Y, posGen_eq_closure, Source.gammaH_positive_generators]
  ext h
  change (h : Gamma2) ∈ Source.basePositiveClosure ↔
    (h : Gamma2) ∈ PosGen ({a, b} : Set Gamma2)
  rw [posGen_eq_closure]
  rfl

theorem psi_Y_eq_T : psi '' Y = (T : Set G) := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    change h ∈ Source.gammaGenerators at hh
    rcases hh with ⟨i, rfl⟩ | hh
    · fin_cases i
      · change psi u0 ∈ (T : Set G); rw [psi_u0]; simp [T]
      · change psi u1 ∈ (T : Set G); rw [psi_u1]; simp [T]
      · change psi u2 ∈ (T : Set G); rw [psi_u2]; simp [T]
      · change psi u3 ∈ (T : Set G); rw [psi_u3]; simp [T]
      · change psi u4 ∈ (T : Set G); rw [psi_u4]; simp [T]
      · change psi u5 ∈ (T : Set G); rw [psi_u5]; simp [T]
    · have hh' : h = Source.gammaC := hh
      subst h
      change psi B ∈ (T : Set G)
      rw [psi_B]
      simp [T]
  · intro hg
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨u0, Or.inl ⟨0, rfl⟩, psi_u0⟩
    · exact ⟨u1, Or.inl ⟨1, rfl⟩, psi_u1⟩
    · exact ⟨u2, Or.inl ⟨2, rfl⟩, psi_u2⟩
    · exact ⟨u3, Or.inl ⟨3, rfl⟩, psi_u3⟩
    · exact ⟨u4, Or.inl ⟨4, rfl⟩, psi_u4⟩
    · exact ⟨u5, Or.inl ⟨5, rfl⟩, psi_u5⟩
    · exact ⟨B, Or.inr rfl, psi_B⟩

/-- The seven elements of `T` generate `P` as a semigroup. -/
theorem PosGen_T_eq_P : PosGen (T : Set G) = P := by
  rw [← psi_Y_eq_T]
  change PosGen (psi.toMonoidHom '' Y) = P
  rw [posGen_image, PosGen_Y_eq_P_H]
  rfl

theorem PosGen_S_eq_P : PosGen (S : Set G) = P :=
  PosGen_S_eq_T.trans PosGen_T_eq_P

theorem S_subset_P : (S : Set G) ⊆ P := by
  rw [← PosGen_S_eq_P]
  exact subset_posGen

end F2ZPositiveCone
