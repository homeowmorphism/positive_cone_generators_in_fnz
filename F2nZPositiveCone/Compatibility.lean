module

public import F2nZPositiveCone.Coordinates

@[expose] public section

/-! Literal recovery of the completed rank-two construction at degree one. -/
namespace F2nZPositiveCone

open F2ZPositiveCone (H psi PosGen)
open F2ZPositiveCone.Source

@[simp] theorem sourceSubgroup_one_mem (h : H) : h ∈ sourceSubgroup 1 := by
  rw [mem_sourceSubgroup]
  exact Subsingleton.elim _ _

@[simp] theorem sourceSubgroup_one : sourceSubgroup 1 = ⊤ := by
  ext h
  exact iff_of_true (sourceSubgroup_one_mem h) (Subgroup.mem_top h)

@[simp] theorem K_one (hn : 1 ≤ 1) : K 1 hn = ⊤ := sourceSubgroup_one

@[simp] theorem L_one (hn : 1 ≤ 1) : L 1 hn = ⊤ := by
  ext w
  change modularRightAction 1 0 w = 0 ↔ True
  exact iff_of_true (Subsingleton.elim _ _) trivial

/-- The source identification at degree one is the inclusion into the original H. -/
def sourceOneEquiv : sourceSubgroup 1 ≃* H where
  toFun := Subtype.val
  invFun h := ⟨h, sourceSubgroup_one_mem h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem sourceOneEquiv_apply (k : sourceSubgroup 1) : sourceOneEquiv k = k.val := rfl

@[simp] theorem coordinateIso_one (hd : Odd 1) (k : sourceSubgroup 1) :
    coordinateIso 1 hd k = psi k.val := by
  apply Prod.ext
  · exact treeRho_one _
  · rfl

@[simp] theorem sourceEntry_one_coe (hd : Odd 1) (k : Fin 1) (s : Fin 6) :
    (sourceEntry 1 hd k s : H) = gammaA s := by
  have hk : k.val = 0 := by have := k.isLt; omega
  change F2ZPositiveCone.B ^ k.val * gammaA s *
    (rightRep (powerTransversal_complement 1 hd)
      (F2ZPositiveCone.B ^ k.val * gammaA s))⁻¹ = gammaA s
  rw [hk, pow_zero, one_mul,
    rightRep_of_mem_subgroup _ (powerTransversal_one 1) (sourceSubgroup_one_mem _),
    inv_one, mul_one]

@[simp] theorem sourceWrap_one_coe : (sourceWrap 1 : H) = F2ZPositiveCone.B := by
  simp [sourceWrap]

/-- The lifted family is the original seven source elements, without a relabeling. -/
theorem sourceFamily_one (hd : Odd 1) :
    sourceOneEquiv '' sourceFamily 1 hd = F2ZPositiveCone.Y := by
  ext h
  constructor
  · rintro ⟨k, (⟨⟨v, s⟩, rfl⟩ | rfl), rfl⟩
    · exact Or.inl ⟨s, (sourceEntry_one_coe hd v s).symm⟩
    · exact Or.inr sourceWrap_one_coe
  · rintro (⟨s, rfl⟩ | rfl)
    · exact ⟨sourceEntry 1 hd 0 s, sourceEntry_mem_family 1 hd 0 s,
        sourceEntry_one_coe hd 0 s⟩
    · exact ⟨sourceWrap 1, sourceWrap_mem_family 1 hd, sourceWrap_one_coe⟩

@[simp] theorem degreeCone_one (hd : Odd 1) : degreeCone 1 hd = F2ZPositiveCone.P := by
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.val, hk, (coordinateIso_one hd k).symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨sourceOneEquiv.symm h, hh, coordinateIso_one hd _⟩

@[simp] theorem degreeFamily_one (hd : Odd 1) :
    degreeFamily 1 hd = (F2ZPositiveCone.T : Set F2ZPositiveCone.G) := by
  rw [← F2ZPositiveCone.psi_Y_eq_T, ← sourceFamily_one hd, Set.image_image]
  apply Set.image_congr
  intro k _
  exact coordinateIso_one hd k

/-- An explicit display of all seven degree-one coordinate entries. -/
theorem degreeFamily_one_literal (hd : Odd 1) :
    degreeFamily 1 hd = {F2ZPositiveCone.t0, F2ZPositiveCone.t1, F2ZPositiveCone.t2,
      F2ZPositiveCone.t3, F2ZPositiveCone.t4, F2ZPositiveCone.t5, F2ZPositiveCone.tB} := by
  rw [degreeFamily_one]
  simp [F2ZPositiveCone.T]

@[simp] theorem degreeModelEquiv_one (hn : 1 ≤ 1) (g : DegreeGroup (degree 1)) :
    degreeModelEquiv 1 hn g = g := by
  have he : finCongr (degree_add_one 1 hn) = Equiv.refl (Fin 2) := by
    ext i
    rfl
  change ((FreeGroup.freeGroupCongr (finCongr (degree_add_one 1 hn))).prodCongr
    (MulEquiv.refl (Multiplicative ℤ))) g = g
  rw [he]
  change ((FreeGroup.freeGroupCongr (Equiv.refl (Fin 2))).prodCongr
    (MulEquiv.refl (Multiplicative ℤ))) g = g
  rw [FreeGroup.freeGroupCongr_refl]
  rfl

@[simp] theorem Psi_one (hn : 1 ≤ 1) (k : K 1 hn) : Psi 1 hn k = psi k.val := by
  unfold Psi
  change degreeModelEquiv 1 hn _ = _
  rw [degreeModelEquiv_one]
  exact coordinateIso_one (by decide) k

@[simp] theorem Q_one (hn : 1 ≤ 1) : Q 1 hn = F2ZPositiveCone.P := by
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.val, hk, (Psi_one hn k).symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, sourceSubgroup_one_mem h⟩, hh, Psi_one hn _⟩

/-- The n=1 branch of the uniform candidate. -/
def baseSeed : Finset (DegreeGroup 1) :=
  {F2ZPositiveCone.t0, F2ZPositiveCone.t2, F2ZPositiveCone.t4, F2ZPositiveCone.tB}

@[simp] theorem baseSeed_literal : baseSeed =
    {F2ZPositiveCone.t0, F2ZPositiveCone.t2, F2ZPositiveCone.t4, F2ZPositiveCone.tB} := rfl

@[simp] theorem baseSeed_eq : baseSeed = F2ZPositiveCone.S := rfl

@[simp] theorem baseSeed_card : baseSeed.card = 4 := F2ZPositiveCone.S_card

theorem baseSeed_subset_degreeFamily (hd : Odd 1) :
    (baseSeed : Set (DegreeGroup 1)) ⊆ degreeFamily 1 hd := by
  rw [degreeFamily_one, baseSeed_eq]
  exact F2ZPositiveCone.S_subset_T

theorem baseSeed_subset_degreeCone (hd : Odd 1) :
    (baseSeed : Set (DegreeGroup 1)) ⊆ degreeCone 1 hd := by
  rw [degreeCone_one, baseSeed_eq]
  exact F2ZPositiveCone.S_subset_P

theorem posGen_baseSeed (hd : Odd 1) :
    PosGen (baseSeed : Set (DegreeGroup 1)) = degreeCone 1 hd := by
  rw [degreeCone_one, baseSeed_eq]
  exact F2ZPositiveCone.PosGen_S_eq_P

def baseTable : Fin 7 → DegreeGroup 1 :=
  ![F2ZPositiveCone.t0, F2ZPositiveCone.t1, F2ZPositiveCone.t2, F2ZPositiveCone.t3,
    F2ZPositiveCone.t4, F2ZPositiveCone.t5, F2ZPositiveCone.tB]

/-- The original seven literal positive products, including singleton products. -/
def baseCertificate : Fin 7 → List (DegreeGroup 1) :=
  ![[F2ZPositiveCone.t0], [F2ZPositiveCone.t0, F2ZPositiveCone.t2], [F2ZPositiveCone.t2],
    [F2ZPositiveCone.t2, F2ZPositiveCone.t4, F2ZPositiveCone.tB], [F2ZPositiveCone.t4],
    [F2ZPositiveCone.t4, F2ZPositiveCone.t0], [F2ZPositiveCone.tB]]

theorem baseCertificate_spec (i : Fin 7) :
    baseCertificate i ≠ [] ∧ (∀ a ∈ baseCertificate i, a ∈ baseSeed) ∧
      (baseCertificate i).prod = baseTable i := by
  fin_cases i <;>
    simp [baseCertificate, baseTable, baseSeed, F2ZPositiveCone.s1,
      F2ZPositiveCone.s2, F2ZPositiveCone.s3, F2ZPositiveCone.s4,
      F2ZPositiveCone.t1_product, F2ZPositiveCone.t3_product,
      F2ZPositiveCone.t5_product, mul_assoc]

end F2nZPositiveCone
