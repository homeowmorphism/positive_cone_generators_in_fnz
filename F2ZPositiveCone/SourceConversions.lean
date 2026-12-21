module

public import F2ZPositiveCone.SourceIsomorphism

@[expose] public section

namespace F2ZPositiveCone.Source

/-- Each conversion is checked in the actual direct product after constructing psi. -/
@[simp] theorem psi_u0 : H_marked_product_equiv (gammaA 0) = productX := by
  rw [← gammaX_word, H_marked_product_equiv_X]

@[simp] theorem psi_u2 : H_marked_product_equiv (gammaA 2) =
    productX⁻¹ * productY * productX * productZ⁻¹ := by
  rw [gammaA_two_expansion, map_mul, map_mul, map_mul, map_inv, map_inv,
    H_marked_product_equiv_X, H_marked_product_equiv_Y, H_marked_product_equiv_Z]
  apply Prod.ext <;> simp [productX, productY, productZ]

@[simp] theorem psi_u1 : H_marked_product_equiv (gammaA 1) =
    productY * productX * productZ⁻¹ := by
  rw [gammaA_one_expansion, map_mul, H_marked_product_equiv_X, psi_u2]
  group

@[simp] theorem psi_u4 : H_marked_product_equiv (gammaA 4) =
    productX⁻¹ * productY⁻¹ * productZ ^ 2 := by
  rw [gammaA_four_expansion, map_mul, map_mul, map_inv, map_inv, psi_u2,
    H_marked_product_equiv_X, H_marked_product_equiv_Z]
  apply Prod.ext <;> simp [productX, productY, productZ, pow_two]
  group

@[simp] theorem psi_u5 : H_marked_product_equiv (gammaA 5) =
    productX⁻¹ * productY⁻¹ * productX * productZ ^ 2 := by
  rw [gammaA_five_expansion, map_mul, psi_u4, H_marked_product_equiv_X]
  apply Prod.ext <;> simp [productX, productY, productZ]

@[simp] theorem psi_u3 : H_marked_product_equiv (gammaA 3) =
    productX⁻¹ * productY⁻¹ * productX⁻¹ * productY * productX := by
  rw [gammaA_three_expansion, map_mul, map_inv, psi_u1, psi_u2]
  apply Prod.ext <;> simp [productX, productY, productZ]
  group

@[simp] theorem psi_B : H_marked_product_equiv gammaC =
    productY⁻¹ * productX⁻¹ * productY * productX * productZ⁻¹ := psi_C

theorem psi_gammaA (s : Fin 6) : H_marked_product_equiv (gammaA s) = sixAlpha s := by
  fin_cases s <;> simp [sixAlpha]

/-- The seven members in order, with membership in H built into the codomain. -/
def sourceGenerator : Fin 7 → gammaH :=
  ![gammaA 0, gammaA 1, gammaA 2, gammaA 3, gammaA 4, gammaA 5, gammaC]

theorem sourceGenerator_coe :
    (fun i => (sourceGenerator i : Gamma2)) =
      ![aGamma * bGamma ^ 2,
        bGamma ^ (-1 : ℤ) * aGamma * bGamma ^ 3,
        bGamma ^ (-2 : ℤ) * aGamma * bGamma ^ 4,
        bGamma ^ (-3 : ℤ) * aGamma * bGamma ^ 5,
        bGamma ^ (-4 : ℤ) * aGamma,
        bGamma ^ (-5 : ℤ) * aGamma * bGamma,
        bGamma ^ 6] := by
  funext i
  fin_cases i <;> simp [sourceGenerator, gammaA, gammaC]

end F2ZPositiveCone.Source
