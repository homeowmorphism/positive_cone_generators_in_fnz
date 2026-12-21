module

public import F2nZPositiveCone.TreeBasis
public import F2nZPositiveCone.SourcePositive

@[expose] public section

/-! The marked coordinate map is constructed from the actual source restriction.
The requested subset is defined as an image of source-positive words. -/
namespace F2nZPositiveCone

open F2ZPositiveCone (H psi PosGen)

abbrev DegreeGroup (d : ℕ) := FreeGroup (Fin (d + 1)) × Multiplicative ℤ
abbrev G (n : ℕ) := FreeGroup (Fin (2 * n)) × Multiplicative ℤ

variable (d : ℕ) [NeZero d]

/-- Restrict the existing psi to its exact stabilizer preimage. -/
noncomputable def sourceRestriction : sourceSubgroup d ≃* coverSubgroup d × Multiplicative ℤ where
  toFun k := (⟨(psi k.val).1, k.property⟩, (psi k.val).2)
  invFun p := ⟨psi.symm (p.1.val, p.2), by
    change (psi (psi.symm (p.1.val, p.2))).1 ∈ coverSubgroup d
    simp⟩
  left_inv k := by
    apply Subtype.ext
    exact psi.symm_apply_apply k.val
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (psi.apply_symm_apply (p.1.val, p.2))
    · change (psi (psi.symm (p.1.val, p.2))).2 = p.2
      simp
  map_mul' k l := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (psi.map_mul k.val l.val)
    · change (psi (k.val * l.val)).2 = (psi k.val).2 * (psi l.val).2
      rw [map_mul]
      rfl

def chi (hd : Odd d) : coverSubgroup d × Multiplicative ℤ ≃* DegreeGroup d :=
  MulEquiv.prodCongr (treeBasisEquiv d hd) (MulEquiv.refl _)

noncomputable def coordinateIso (hd : Odd d) : sourceSubgroup d ≃* DegreeGroup d :=
  (sourceRestriction d).trans (chi d hd)

@[simp] theorem coordinateIso_fst (hd : Odd d) (k : sourceSubgroup d) :
    (coordinateIso d hd k).1 = treeRho d ⟨(psi k.val).1, k.property⟩ := rfl

@[simp] theorem coordinateIso_snd (hd : Odd d) (k : sourceSubgroup d) :
    (coordinateIso d hd k).2 = (psi k.val).2 := rfl

/-- The cone-like subset is source defined before proving generation. -/
def degreeCone (hd : Odd d) : Set (DegreeGroup d) :=
  coordinateIso d hd '' sourcePositive d

def degreeFamily (hd : Odd d) : Set (DegreeGroup d) :=
  coordinateIso d hd '' sourceFamily d hd

theorem posGen_degreeFamily_eq (hd : Odd d) : PosGen (degreeFamily d hd) = degreeCone d hd := by
  change PosGen ((coordinateIso d hd).toMonoidHom '' sourceFamily d hd) = _
  rw [F2ZPositiveCone.posGen_image, posGen_sourceFamily_eq]
  rfl

/-- Terminating reduced coordinates with the unchanged infinite central exponent. -/
def degreeNormalCoordinates (g : DegreeGroup d) : List (Fin (d + 1) × Bool) × ℤ :=
  (g.1.toWord, Multiplicative.toAdd g.2)

omit [NeZero d] in
theorem degreeNormalCoordinates_reduced (g : DegreeGroup d) :
    FreeGroup.IsReduced (degreeNormalCoordinates d g).1 := FreeGroup.isReduced_toWord

omit [NeZero d] in
theorem degreeNormalCoordinates_reconstruct (g : DegreeGroup d) :
    (FreeGroup.mk (degreeNormalCoordinates d g).1,
      Multiplicative.ofAdd (degreeNormalCoordinates d g).2) = g := by
  simp [degreeNormalCoordinates, FreeGroup.mk_toWord]

def degree (n : ℕ) := 2 * n - 1

theorem degree_pos (n : ℕ) (hn : 1 ≤ n) : 0 < degree n := by unfold degree; omega
theorem degree_odd (n : ℕ) (hn : 1 ≤ n) : Odd (degree n) := by
  refine ⟨n - 1, ?_⟩
  unfold degree
  omega
theorem degree_add_one (n : ℕ) (hn : 1 ≤ n) : degree n + 1 = 2 * n := by
  unfold degree
  omega

theorem degreeNeZero (n : ℕ) (hn : 1 ≤ n) : NeZero (degree n) := ⟨Nat.ne_of_gt (degree_pos n hn)⟩

/-- The requested stabilizer, in its checked modular model. -/
def L (n : ℕ) (hn : 1 ≤ n) : Subgroup (FreeGroup (Fin 2)) :=
  @coverSubgroup (degree n) (degreeNeZero n hn)

/-- The modular model is exactly the stabilizer of physical vertex zero. -/
theorem mem_L_iff (n : ℕ) (hn : 1 ≤ n) (w : FreeGroup (Fin 2)) :
    w ∈ L n hn ↔
      @sourceRightAction (degree n) (degreeNeZero n hn) ⟨0, degree_pos n hn⟩ w =
        ⟨0, degree_pos n hn⟩ :=
  (@sourceRightAction_zero_iff (degree n) (degreeNeZero n hn) w).symm

theorem L_index (n : ℕ) (hn : 1 ≤ n) : (L n hn).index = 2 * n - 1 :=
  @cover_stabilizer_index (degree n) (degreeNeZero n hn)

/-- The actual source subgroup of H. -/
noncomputable abbrev K (n : ℕ) (hn : 1 ≤ n) : Subgroup H :=
  @sourceSubgroup (degree n) (degreeNeZero n hn)

theorem K_index (n : ℕ) (hn : 1 ≤ n) : (K n hn).index = 2 * n - 1 :=
  @sourceSubgroup_index (degree n) (degreeNeZero n hn)

def PSource (n : ℕ) (hn : 1 ≤ n) : Set (K n hn) :=
  @sourcePositive (degree n) (degreeNeZero n hn)

/-- Reindexing sends zero-based index i to the same i, using d+1=2n. -/
def degreeModelEquiv (n : ℕ) (hn : 1 ≤ n) : DegreeGroup (degree n) ≃* G n :=
  MulEquiv.prodCongr (FreeGroup.freeGroupCongr (finCongr (degree_add_one n hn))) (MulEquiv.refl _)

noncomputable def Psi (n : ℕ) (hn : 1 ≤ n) : K n hn ≃* G n :=
  (@coordinateIso (degree n) (degreeNeZero n hn) (degree_odd n hn)).trans (degreeModelEquiv n hn)

/-- Q_n is the image of the prescribed source-positive subset under the constructed map. -/
def Q (n : ℕ) (hn : 1 ≤ n) : Set (G n) := Psi n hn '' PSource n hn

end F2nZPositiveCone
