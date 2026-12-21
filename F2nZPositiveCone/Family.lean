module

public import F2nZPositiveCone.Schreier
public import F2nZPositiveCone.Distinctness
public import F2nZPositiveCone.LowerBound

@[expose] public section

/-! The literal nonidentity source table and its coordinate image, at every n. -/
namespace F2nZPositiveCone

open F2ZPositiveCone (PosGen)

/-- All nonidentity entries of the actual seven-column source table. -/
def Y (n : ℕ) (hn : 1 ≤ n) : Set (K n hn) :=
  {h | h ≠ 1 ∧ ∃ k : Fin (degree n), ∃ s : Fin 7,
    @sourceFullTable (degree n) (degreeNeZero n hn) (degree_odd n hn) k s = h}

theorem Y_eq_sourceFamily (n : ℕ) (hn : 1 ≤ n) :
    Y n hn = @sourceFamily (degree n) (degreeNeZero n hn) (degree_odd n hn) :=
  (@sourceFamily_eq_nonidentity_table (degree n) (degreeNeZero n hn) (degree_odd n hn)).symm

/-- The finite coordinate image; label injectivity is proved before counting it. -/
noncomputable def T (n : ℕ) (hn : 1 ≤ n) : Finset (G n) := by
  classical
  exact (@sourceFamilyFinset (degree n) (degreeNeZero n hn) (degree_odd n hn)).image (Psi n hn)

noncomputable def Tentry (n : ℕ) (hn : 1 ≤ n) (k : Fin (degree n)) (s : Fin 6) : G n :=
  Psi n hn (@sourceEntry (degree n) (degreeNeZero n hn) (degree_odd n hn) k s)

noncomputable def W (n : ℕ) (hn : 1 ≤ n) : G n :=
  Psi n hn (@sourceWrap (degree n) (degreeNeZero n hn))

theorem T_coe (n : ℕ) (hn : 1 ≤ n) : (T n hn : Set (G n)) = Psi n hn '' Y n hn := by
  classical
  simp only [T, Finset.coe_image, sourceFamilyFinset_coe, Y_eq_sourceFamily]

theorem T_explicit (n : ℕ) (hn : 1 ≤ n) :
    (T n hn : Set (G n)) = Set.range (fun p : Fin (degree n) × Fin 6 =>
      Tentry n hn p.1 p.2) ∪ {W n hn} := by
  rw [T_coe, Y_eq_sourceFamily]
  simp [sourceFamily, Tentry, W, ← Set.range_comp']

theorem T_card (n : ℕ) (hn : 1 ≤ n) : (T n hn).card = 12 * n - 5 := by
  classical
  rw [T, Finset.card_image_of_injective _ (Psi n hn).injective,
    sourceFamilyFinset_card]
  unfold degree
  omega

theorem identity_table_count (n : ℕ) (hn : 1 ≤ n) :
    (@sourceIdentityEntries (degree n) (degreeNeZero n hn) (degree_odd n hn)).card = 2 * n - 2 := by
  rw [sourceIdentityEntries_card]
  unfold degree
  omega

theorem posGen_Y (n : ℕ) (hn : 1 ≤ n) : PosGen (Y n hn) = PSource n hn := by
  rw [Y_eq_sourceFamily]
  exact @posGen_sourceFamily_eq (degree n) (degreeNeZero n hn) (degree_odd n hn)

theorem posGen_T (n : ℕ) (hn : 1 ≤ n) : PosGen (T n hn : Set (G n)) = Q n hn := by
  rw [T_coe]
  change PosGen ((Psi n hn).toMonoidHom '' Y n hn) = _
  rw [F2ZPositiveCone.posGen_image, posGen_Y]
  rfl

theorem T_subset_Q (n : ℕ) (hn : 1 ≤ n) : (T n hn : Set (G n)) ⊆ Q n hn := by
  rw [← posGen_T]
  exact F2ZPositiveCone.subset_posGen

section Wrap
variable (d : ℕ) [NeZero d]

theorem psi_sourceWrap : F2ZPositiveCone.psi (sourceWrap d : F2ZPositiveCone.H) =
    (coverG ^ d, Multiplicative.ofAdd (-(d : ℤ))) := by
  change F2ZPositiveCone.psi (F2ZPositiveCone.B ^ d) = _
  rw [map_pow, F2ZPositiveCone.psi_B]
  apply Prod.ext
  · simp [F2ZPositiveCone.tB, F2ZPositiveCone.x, F2ZPositiveCone.y,
      F2ZPositiveCone.z, coverG, freeX, freeY]
  · apply Multiplicative.toAdd.injective
    simp [F2ZPositiveCone.tB, F2ZPositiveCone.x, F2ZPositiveCone.y, F2ZPositiveCone.z]

theorem wrapFreeWord_mem : coverG ^ d ∈ coverSubgroup d := by
  have h := (sourceWrap d).property
  change (F2ZPositiveCone.psi (sourceWrap d : F2ZPositiveCone.H)).1 ∈ coverSubgroup d at h
  simpa only [psi_sourceWrap] using h

theorem coordinate_wrap (hd : Odd d) : coordinateIso d hd (sourceWrap d) =
    (treeRho d ⟨coverG ^ d, wrapFreeWord_mem d⟩, Multiplicative.ofAdd (-(d : ℤ))) := by
  apply Prod.ext
  · rw [coordinateIso_fst]
    congr 1
    apply Subtype.ext
    exact congrArg Prod.fst (psi_sourceWrap d)
  · rw [coordinateIso_snd, psi_sourceWrap]

/-- The wrap uses the same terminating marked normal-form procedure. -/
def reducedWrap : List (Fin (d + 1) × Bool) × ℤ :=
  ((treeRewriteProcedure d (coverG ^ d).toWord).2, -(d : ℤ))

theorem reducedWrap_correct (hd : Odd d) : reducedWrap d =
    degreeNormalCoordinates d (coordinateIso d hd (sourceWrap d)) := by
  rw [coordinate_wrap]
  unfold reducedWrap degreeNormalCoordinates
  rw [treeRewriteProcedure_loop d (⟨coverG ^ d, wrapFreeWord_mem d⟩ : coverSubgroup d)]
  rfl

theorem reducedWrap_reduced (hd : Odd d) : FreeGroup.IsReduced (reducedWrap d).1 := by
  rw [reducedWrap_correct d hd]
  exact degreeNormalCoordinates_reduced _ _

theorem coordinate_central (hd : Odd d) : coordinateIso d hd (sourceCentral d) =
    (1, Multiplicative.ofAdd 1) := by
  apply Prod.ext
  · rw [coordinateIso_fst]
    have he : (⟨(F2ZPositiveCone.psi (sourceCentral d : F2ZPositiveCone.H)).1,
        (sourceCentral d).property⟩ : coverSubgroup d) = 1 := by
      apply Subtype.ext
      change (F2ZPositiveCone.psi F2ZPositiveCone.Z).1 = 1
      rw [F2ZPositiveCone.psi_Z]
      rfl
    rw [he, map_one]
  · rw [coordinateIso_snd]
    change (F2ZPositiveCone.psi F2ZPositiveCone.Z).2 = _
    rw [F2ZPositiveCone.psi_Z]
    rfl
end Wrap

theorem Psi_central (n : ℕ) (hn : 1 ≤ n) :
    Psi n hn (@sourceCentral (degree n) (degreeNeZero n hn)) = z n := by
  change degreeModelEquiv n hn
    (@coordinateIso (degree n) (degreeNeZero n hn) (degree_odd n hn) _) = _
  rw [coordinate_central]
  simp [degreeModelEquiv, MulEquiv.prodCongr, z]

theorem q_W (n : ℕ) (hn : 1 ≤ n) :
    q n (W n hn) = Multiplicative.ofAdd
      (Fin.snoc (fun _ : Fin (2 * n) => 0) (-(degree n : ℤ))) := by
  have h := @sourceWrap_abelian_image (degree n) (degreeNeZero n hn)
    (Multiplicative (Fin (2 * n + 1) → ℤ)) _ (degree_odd n hn)
    ((q n).comp (Psi n hn).toMonoidHom)
  change q n (W n hn) = (q n (Psi n hn _) ^ degree n)⁻¹ at h
  rw [h, Psi_central, q_z]
  apply Multiplicative.toAdd.injective
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

end F2nZPositiveCone
