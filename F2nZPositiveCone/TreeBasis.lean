module

public import F2nZPositiveCone.SourceCoordinates
public import F2ZPositiveCone.SourceActions
public import F2ZPositiveCone.SourceRewriting
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

@[expose] public section

/-! The prescribed alternating-tree basis. Indices are zero-based: index zero is
`x`; middle index `j` is `p_(j-1) ell_(j-1)^2 p_(j-1)^-1`; the last
index `d` is `p_(d-1) y p_(d-1)^-1`. Throughout, `d` is positive and odd. -/
namespace F2nZPositiveCone

open F2ZPositiveCone.Source

variable (d : ℕ) [NeZero d]

abbrev TreeFree := FreeGroup (Fin (d + 1))

def treeLetter (i : ℕ) : FreeGroup (Fin 2) :=
  if i % 2 = 0 then freeY else freeX

@[simp] theorem treePath_succ (i : ℕ) :
    sourceAlternatingWord (i + 1) = sourceAlternatingWord i * treeLetter i := rfl

/-- The positive reverse edge has its own generator, not an inverse tree edge. -/
def treeWeightX (v : Fin d) : TreeFree d :=
  if v.val = 0 then FreeGroup.of 0
  else if v.val % 2 = 0 then FreeGroup.of v.castSucc else 1

def treeWeightY (v : Fin d) : TreeFree d :=
  if v.val + 1 = d then FreeGroup.of (Fin.last d)
  else if v.val % 2 = 1 then FreeGroup.of v.castSucc else 1

def treeDelta (i : Fin 2) : Equiv.Perm (ZMod d) :=
  if i = 0 then modularReflectionX d else modularReflectionY d

def treeWeight (i : Fin 2) (s : ZMod d) : TreeFree d :=
  if i = 0 then treeWeightX d (modularSourceEquiv d s)
  else treeWeightY d (modularSourceEquiv d s)

/-- A free-group lift makes free cancellation hold before any loop restriction. -/
def treeWeightedLift : FreeGroup (Fin 2) →* weightedPermGroup (ZMod d) (TreeFree d) :=
  freeWeightedLift (treeDelta d) (treeWeight d)

theorem treeWeighted_stateHom :
    weightedStateHom.comp (treeWeightedLift d) = modularReflectionAction d := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> ext s <;>
    simp [treeWeightedLift, freeWeightedLift, treeDelta, weightedStateHom,
      weightedStatePerm, weightedGenerator, weightedPerm,
      modularReflectionAction, modularReflectionX, modularReflectionY]

theorem treeWeighted_state (s : ZMod d) (w : FreeGroup (Fin 2)) :
    weightedStateAction (treeWeightedLift d) s w = modularRightAction d s w := by
  change weightedStateHom (treeWeightedLift d w⁻¹) s = modularReflectionAction d w⁻¹ s
  exact congrArg (fun f : Equiv.Perm (ZMod d) => f s)
    (DFunLike.congr_fun (treeWeighted_stateHom d) w⁻¹)

@[simp] theorem treeWeighted_x (s : ZMod d) (h : TreeFree d) :
    weightedRightAction (treeWeightedLift d) (s, h) freeX =
      (-s, h * treeWeightX d (modularSourceEquiv d s)) := by
  simp [treeWeightedLift, freeX, freeWeightedLift_generator, treeDelta,
    treeWeight, modularReflectionX]

@[simp] theorem treeWeighted_y (s : ZMod d) (h : TreeFree d) :
    weightedRightAction (treeWeightedLift d) (s, h) freeY =
      (-s - 1, h * treeWeightY d (modularSourceEquiv d s)) := by
  simp [treeWeightedLift, freeY, freeWeightedLift_generator, treeDelta,
    treeWeight, modularReflectionY]

theorem treeWeighted_forward (i : ℕ) (hi : i + 1 < d) (h : TreeFree d) :
    weightedRightAction (treeWeightedLift d)
      ((modularSourceEquiv d).symm ⟨i, by omega⟩, h) (treeLetter i) =
      ((modularSourceEquiv d).symm ⟨i + 1, hi⟩, h) := by
  by_cases he : i % 2 = 0
  · rw [treeLetter, ite_eq_left he, treeWeighted_y]
    apply Prod.ext
    · apply (modularSourceEquiv d).injective
      rw [sourceRelabel_conjugates_y]
      simp only [Equiv.apply_symm_apply]
      apply Fin.ext
      rw [staggeredY_val]
      dsimp
      split_ifs <;> omega
    · simp [treeWeightY, he, show i + 1 ≠ d by omega]
  · rw [treeLetter, ite_eq_right he, treeWeighted_x]
    apply Prod.ext
    · apply (modularSourceEquiv d).injective
      rw [sourceRelabel_conjugates_x]
      simp only [Equiv.apply_symm_apply]
      apply Fin.ext
      rw [staggeredX_val]
      dsimp
      split_ifs
      omega
    · simp [treeWeightX, he, show i ≠ 0 by omega]

theorem treeWeighted_reverse (hd : Odd d) (i : ℕ) (hi : i + 1 < d) (h : TreeFree d) :
    weightedRightAction (treeWeightedLift d)
      ((modularSourceEquiv d).symm ⟨i + 1, hi⟩, h) (treeLetter i) =
      ((modularSourceEquiv d).symm ⟨i, by omega⟩,
        h * FreeGroup.of ⟨i + 1, by omega⟩) := by
  by_cases he : i % 2 = 0
  · rw [treeLetter, ite_eq_left he, treeWeighted_y]
    apply Prod.ext
    · apply (modularSourceEquiv d).injective
      rw [sourceRelabel_conjugates_y]
      simp only [Equiv.apply_symm_apply]
      apply Fin.ext
      rw [staggeredY_val]
      dsimp
      split_ifs <;> omega
    · have hp : (i + 1) % 2 = 1 := by omega
      have hdmod : d % 2 = 1 := Nat.odd_iff.mp hd
      simp [treeWeightY, hp, show i + 1 + 1 ≠ d by omega]
  · rw [treeLetter, ite_eq_right he, treeWeighted_x]
    apply Prod.ext
    · apply (modularSourceEquiv d).injective
      rw [sourceRelabel_conjugates_x]
      simp only [Equiv.apply_symm_apply]
      apply Fin.ext
      rw [staggeredX_val]
      dsimp
      split_ifs <;> omega
    · have hp : (i + 1) % 2 = 0 := by omega
      simp [treeWeightX, hp]

theorem treeWeighted_path (i : ℕ) (hi : i < d) (h : TreeFree d) :
    weightedRightAction (treeWeightedLift d) (0, h) (sourceAlternatingWord i) =
      ((modularSourceEquiv d).symm ⟨i, hi⟩, h) := by
  induction i with
  | zero =>
    simpa only [sourceAlternatingWord, weightedRightAction_one] using
      congrArg (fun s : ZMod d => (s, h)) (modularSourceEquiv_symm_zero d).symm
  | succ i ih =>
    rw [treePath_succ, weightedRightAction_mul, ih (by omega)]
    exact treeWeighted_forward d i hi h

theorem treeWeighted_path_inverse (i : ℕ) (hi : i < d) (h : TreeFree d) :
    weightedRightAction (treeWeightedLift d)
      ((modularSourceEquiv d).symm ⟨i, hi⟩, h) (sourceAlternatingWord i)⁻¹ = (0, h) := by
  have he := weightedRightAction_mul (treeWeightedLift d) (0, h)
    (sourceAlternatingWord i) (sourceAlternatingWord i)⁻¹
  rw [mul_inv_cancel, weightedRightAction_one, treeWeighted_path d i hi h] at he
  exact he.symm

theorem treeWeighted_last_y (hd : Odd d) (h : TreeFree d) :
    weightedRightAction (treeWeightedLift d)
      ((modularSourceEquiv d).symm ⟨d - 1, by have := NeZero.ne d; omega⟩, h) freeY =
      ((modularSourceEquiv d).symm ⟨d - 1, by have := NeZero.ne d; omega⟩,
        h * FreeGroup.of (Fin.last d)) := by
  rw [treeWeighted_y]
  apply Prod.ext
  · apply (modularSourceEquiv d).injective
    rw [sourceRelabel_conjugates_y]
    simp only [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [staggeredY_val]
    obtain ⟨k, hk⟩ := hd
    dsimp
    split_ifs <;> omega
  · simp [treeWeightY, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))]

/-- Exact source words of the required marked free basis. -/
def treeBasisWord (j : Fin (d + 1)) : FreeGroup (Fin 2) :=
  if j.val = 0 then freeX
  else if j.val = d then
    sourceAlternatingWord (d - 1) * freeY * (sourceAlternatingWord (d - 1))⁻¹
  else sourceAlternatingWord (j.val - 1) * treeLetter (j.val - 1) ^ 2 *
    (sourceAlternatingWord (j.val - 1))⁻¹

theorem treeWeighted_basisWord (hd : Odd d) (j : Fin (d + 1)) (h : TreeFree d) :
    weightedRightAction (treeWeightedLift d) (0, h) (treeBasisWord d j) =
      (0, h * FreeGroup.of j) := by
  unfold treeBasisWord
  split_ifs with h0 hlast
  · have hj : j = 0 := Fin.ext h0
    subst j
    simp [treeWeightX]
  · have hj : j = Fin.last d := Fin.ext hlast
    subst j
    rw [weightedRightAction_mul, weightedRightAction_mul,
      treeWeighted_path d (d - 1) (by have := NeZero.ne d; omega),
      treeWeighted_last_y d hd,
      treeWeighted_path_inverse d (d - 1) (by have := NeZero.ne d; omega)]
  · have hi : j.val - 1 + 1 < d := by have := j.isLt; omega
    rw [pow_two, weightedRightAction_mul, weightedRightAction_mul,
      weightedRightAction_mul, treeWeighted_path d (j.val - 1) (by omega),
      treeWeighted_forward d (j.val - 1) hi,
      treeWeighted_reverse d hd (j.val - 1) hi,
      treeWeighted_path_inverse d (j.val - 1) (by omega)]
    congr 2
    apply congrArg FreeGroup.of
    apply Fin.ext
    dsimp
    omega

/-- Every prescribed basis word lies in the independently defined stabilizer. -/
theorem treeBasisWord_mem (hd : Odd d) (j : Fin (d + 1)) :
    treeBasisWord d j ∈ coverSubgroup d := by
  rw [mem_coverSubgroup, ← treeWeighted_state]
  exact congrArg Prod.fst (treeWeighted_basisWord d hd j 1)

def treeBasisElement (hd : Odd d) (j : Fin (d + 1)) : coverSubgroup d :=
  ⟨treeBasisWord d j, treeBasisWord_mem d hd j⟩

def treeBasisEvaluation : TreeFree d →* FreeGroup (Fin 2) :=
  FreeGroup.lift (treeBasisWord d)

def treeBasisLift (hd : Odd d) : TreeFree d →* coverSubgroup d :=
  FreeGroup.lift (treeBasisElement d hd)

@[simp] theorem treeBasisLift_coe (hd : Odd d) (w : TreeFree d) :
    (treeBasisLift d hd w : FreeGroup (Fin 2)) = treeBasisEvaluation d w := by
  have he : (coverSubgroup d).subtype.comp (treeBasisLift d hd) = treeBasisEvaluation d := by
    apply FreeGroup.ext_hom
    intro j
    simp [treeBasisLift, treeBasisEvaluation, treeBasisElement]
  exact DFunLike.congr_fun he w

def treeStabilizerMap : coverSubgroup d →*
    weightedStabilizer (treeWeightedLift d) (0 : ZMod d) :=
  Subgroup.inclusion (by
    intro w hw
    change weightedStateAction (treeWeightedLift d) 0 w = 0
    rw [treeWeighted_state]
    exact hw)

/-- The loop rewrite; it is a homomorphism on exactly the zero stabilizer. -/
def treeRho : coverSubgroup d →* TreeFree d :=
  (stabilizerWeightHom (treeWeightedLift d) 0).comp (treeStabilizerMap d)

@[simp] theorem treeRho_apply (w : coverSubgroup d) :
    treeRho d w = (weightedRightAction (treeWeightedLift d) (0, 1) w.val).2 := rfl

@[simp] theorem treeRho_basisElement (hd : Odd d) (j : Fin (d + 1)) :
    treeRho d (treeBasisElement d hd j) = FreeGroup.of j := by
  rw [treeRho_apply]
  change (weightedRightAction (treeWeightedLift d) (0, 1) (treeBasisWord d j)).2 = _
  rw [treeWeighted_basisWord d hd]
  simp

 theorem treeRho_lift (hd : Odd d) :
    (treeRho d).comp (treeBasisLift d hd) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro j
  simp only [MonoidHom.comp_apply, treeBasisLift, FreeGroup.lift_apply_of, MonoidHom.id_apply]
  exact treeRho_basisElement d hd j

def treeEdgeState (i : Fin 2) (v : Fin d) : Fin d :=
  if i = 0 then staggeredX d v else staggeredY d v

def treeEdgeWeight (i : Fin 2) (v : Fin d) : TreeFree d :=
  if i = 0 then treeWeightX d v else treeWeightY d v

/-- Exact evaluation of every positive edge in the original infinite free group. -/
theorem treeEdge_evaluation (hd : Odd d) (i : Fin 2) (v : Fin d) :
    treeBasisEvaluation d (treeEdgeWeight d i v) =
      sourceAlternatingWord v.val * FreeGroup.of i *
        (sourceAlternatingWord (treeEdgeState d i v).val)⁻¹ := by
  fin_cases i
  · simp only [treeEdgeWeight, treeEdgeState]
    change treeBasisEvaluation d (treeWeightX d v) =
      sourceAlternatingWord v.val * freeX * (sourceAlternatingWord (staggeredX d v).val)⁻¹
    by_cases h0 : v.val = 0
    · have hs : (staggeredX d v).val = 0 := by simp [staggeredX_val, h0]
      simp [treeWeightX, h0, hs, treeBasisEvaluation, treeBasisWord, sourceAlternatingWord]
    · by_cases hp : v.val % 2 = 0
      · have hs : (staggeredX d v).val = v.val - 1 := by simp [staggeredX_val, hp, h0]
        have hp' : (v.val - 1) % 2 ≠ 0 := by omega
        have hstep : sourceAlternatingWord v.val = sourceAlternatingWord (v.val - 1) * freeX := by
          conv_lhs => rw [show v.val = (v.val - 1) + 1 by omega]
          simp [treePath_succ, treeLetter, hp']
        simp only [treeWeightX, h0, ite_false, hp, ite_true, treeBasisEvaluation,
          FreeGroup.lift_apply_of]
        rw [treeBasisWord]
        simp only [Fin.val_castSucc, h0, ite_false, show v.val ≠ d from Nat.ne_of_lt v.isLt,
          treeLetter, hp', ite_false]
        rw [hs, hstep]
        simp [pow_two, mul_assoc]
      · have hs : (staggeredX d v).val = v.val + 1 := by
          have hdmod : d % 2 = 1 := Nat.odd_iff.mp hd
          simp [staggeredX_val, hp, show v.val + 1 < d by omega]
        simp only [treeWeightX, h0, ite_false, hp, map_one]
        rw [hs, treePath_succ, treeLetter, ite_eq_right hp]
        group
  · simp only [treeEdgeWeight, treeEdgeState]
    change treeBasisEvaluation d (treeWeightY d v) =
      sourceAlternatingWord v.val * freeY * (sourceAlternatingWord (staggeredY d v).val)⁻¹
    by_cases ht : v.val + 1 = d
    · have hp : v.val % 2 = 0 := by
        have hdmod : d % 2 = 1 := Nat.odd_iff.mp hd
        omega
      have hv : v.val = d - 1 := by omega
      have hs : (staggeredY d v).val = v.val := by simp [staggeredY_val, hp, ht]
      simp [treeWeightY, hs, hv, treeBasisEvaluation, treeBasisWord, NeZero.ne d,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))]
    · by_cases hp : v.val % 2 = 1
      · have hs : (staggeredY d v).val = v.val - 1 := by simp [staggeredY_val, hp]
        have h0 : v.val ≠ 0 := by omega
        have hp' : (v.val - 1) % 2 = 0 := by omega
        have hstep : sourceAlternatingWord v.val = sourceAlternatingWord (v.val - 1) * freeY := by
          conv_lhs => rw [show v.val = (v.val - 1) + 1 by omega]
          simp [treePath_succ, treeLetter, hp']
        simp only [treeWeightY, ht, ite_false, hp, ite_true, treeBasisEvaluation,
          FreeGroup.lift_apply_of]
        rw [treeBasisWord]
        simp only [Fin.val_castSucc, h0, ite_false, show v.val ≠ d from Nat.ne_of_lt v.isLt,
          treeLetter, hp', ite_true]
        rw [hs, hstep]
        simp [pow_two, mul_assoc]
      · have hp' : v.val % 2 = 0 := by omega
        have hs : (staggeredY d v).val = v.val + 1 := by
          simp [staggeredY_val, hp, show v.val + 1 < d by omega]
        simp only [treeWeightY, ht, ite_false, hp, map_one]
        rw [hs, treePath_succ, treeLetter, ite_eq_left hp']
        group

/-- The signed inverse edge emits the inverse of the positive reverse edge. -/
theorem treeEdge_inverse_evaluation (hd : Odd d) (i : Fin 2) (v : Fin d) :
    treeBasisEvaluation d (treeEdgeWeight d i v)⁻¹ =
      sourceAlternatingWord (treeEdgeState d i v).val * (FreeGroup.of i)⁻¹ *
        (sourceAlternatingWord v.val)⁻¹ := by
  rw [map_inv, treeEdge_evaluation d hd]
  group

def treeRep (v : Fin d) : FreeGroup (Fin 2) := sourceAlternatingWord v.val

def treeTransversal : Set (FreeGroup (Fin 2)) := Set.range (treeRep d)

theorem treeTransversal_complement :
    Subgroup.IsComplement (coverSubgroup d : Set (FreeGroup (Fin 2))) (treeTransversal d) := by
  rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
  intro g
  let v := modularSourceEquiv d (modularRightAction d 0 g)
  have hv : modularRightAction d 0 (treeRep d v) = modularRightAction d 0 g := by
    rw [treeRep, sourceAlternatingWord_state]
    exact (modularSourceEquiv d).symm_apply_apply _
  refine ⟨⟨treeRep d v, ⟨v, rfl⟩⟩, ?_, ?_⟩
  · exact (modularRightAction_eq_iff_mul_inv_mem d _ _).1 hv.symm
  · rintro ⟨t, ⟨u, rfl⟩⟩ ht
    apply Subtype.ext
    have hu := (modularRightAction_eq_iff_mul_inv_mem d _ _).2 ht
    have he : u = v := by
      apply (modularSourceEquiv d).symm.injective
      simpa [treeRep, sourceAlternatingWord_state] using hu.symm.trans hv.symm
    exact congrArg (treeRep d) he

theorem treeTransversal_one : (1 : FreeGroup (Fin 2)) ∈ treeTransversal d := by
  exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, rfl⟩

theorem treeEdgeState_action (i : Fin 2) (v : Fin d) :
    modularSourceEquiv d (modularRightAction d ((modularSourceEquiv d).symm v)
      (FreeGroup.of i)) = treeEdgeState d i v := by
  fin_cases i
  · change modularSourceEquiv d (modularRightAction d _ freeX) = staggeredX d v
    rw [modularRightAction_x, sourceRelabel_conjugates_x, Equiv.apply_symm_apply]
  · change modularSourceEquiv d (modularRightAction d _ freeY) = staggeredY d v
    rw [modularRightAction_y, sourceRelabel_conjugates_y, Equiv.apply_symm_apply]

theorem treeRep_generator (i : Fin 2) (v : Fin d) :
    rightRep (treeTransversal_complement d) (treeRep d v * FreeGroup.of i) =
      treeRep d (treeEdgeState d i v) := by
  apply rightRep_eq_of_mem (treeTransversal_complement d) (Set.mem_range_self _)
  apply (modularRightAction_eq_iff_mul_inv_mem d _ _).1
  apply (modularSourceEquiv d).injective
  rw [modularRightAction_mul]
  simp only [treeRep, sourceAlternatingWord_state, Equiv.apply_symm_apply]
  exact treeEdgeState_action d i v

theorem treeSchreier_generator (hd : Odd d) (i : Fin 2) (v : Fin d) :
    schreierDelta (treeTransversal_complement d) (treeRep d v) (FreeGroup.of i) =
      treeBasisLift d hd (treeEdgeWeight d i v) := by
  apply Subtype.ext
  change treeRep d v * FreeGroup.of i *
      (rightRep (treeTransversal_complement d) (treeRep d v * FreeGroup.of i))⁻¹ = _
  rw [treeRep_generator, treeBasisLift_coe, treeEdge_evaluation d hd]
  rfl

theorem treeBasisLift_surjective (hd : Odd d) : Function.Surjective (treeBasisLift d hd) := by
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  have h := Subgroup.closure_mul_image_eq_top (treeTransversal_complement d)
    (treeTransversal_one d) (FreeGroup.closure_range_of (Fin 2))
  rw [← h]
  apply (Subgroup.closure_le _).2
  rintro k ⟨g, ⟨t, ht, s, hs, rfl⟩, rfl⟩
  rcases ht with ⟨v, rfl⟩
  rcases hs with ⟨i, rfl⟩
  change schreierDelta (treeTransversal_complement d) (treeRep d v) (FreeGroup.of i) ∈ _
  rw [treeSchreier_generator d hd]
  exact ⟨_, rfl⟩

theorem treeBasisLift_injective (hd : Odd d) : Function.Injective (treeBasisLift d hd) := by
  apply Function.LeftInverse.injective (g := treeRho d)
  intro w
  exact DFunLike.congr_fun (treeRho_lift d hd) w

theorem treeLift_rho (hd : Odd d) (w : coverSubgroup d) :
    treeBasisLift d hd (treeRho d w) = w := by
  obtain ⟨v, rfl⟩ := treeBasisLift_surjective d hd w
  rw [show treeRho d (treeBasisLift d hd v) = v from DFunLike.congr_fun (treeRho_lift d hd) v]

/-- Constructed marked equivalence; neither inverse law is assumed. -/
def treeBasisEquiv (hd : Odd d) : coverSubgroup d ≃* TreeFree d where
  toFun := treeRho d
  invFun := treeBasisLift d hd
  left_inv := treeLift_rho d hd
  right_inv w := DFunLike.congr_fun (treeRho_lift d hd) w
  map_mul' := map_mul (treeRho d)

def prescribedTreeBasis (hd : Odd d) : FreeGroupBasis (Fin (d + 1)) (coverSubgroup d) :=
  FreeGroupBasis.ofRepr (treeBasisEquiv d hd)

@[simp] theorem treeBasisEquiv_marking (hd : Odd d) (j : Fin (d + 1)) :
    treeBasisEquiv d hd (treeBasisElement d hd j) = FreeGroup.of j :=
  treeRho_basisElement d hd j

@[simp] theorem prescribedTreeBasis_marking (hd : Odd d) (j : Fin (d + 1)) :
    prescribedTreeBasis d hd j = treeBasisElement d hd j := by
  change treeBasisLift d hd (FreeGroup.of j) = treeBasisElement d hd j
  exact FreeGroup.lift_apply_of

/-- A terminating reduced normal-form procedure for each loop. -/
def treeReducedWord (w : coverSubgroup d) : List (Fin (d + 1) × Bool) :=
  (treeRho d w).toWord

theorem treeReducedWord_correct (hd : Odd d) (w : coverSubgroup d) :
    treeBasisEvaluation d (FreeGroup.mk (treeReducedWord d w)) = w.val := by
  rw [treeReducedWord, FreeGroup.mk_toWord, ← treeBasisLift_coe d hd, treeLift_rho]


theorem treeReducedWord_reduced (w : coverSubgroup d) :
    FreeGroup.IsReduced (treeReducedWord d w) := FreeGroup.isReduced_toWord

/-- Finite input words are read by the weighted action and normalized by mathlib's terminating reducer. -/
def treeRewriteProcedure (L : List (Fin 2 × Bool)) : ZMod d × List (Fin (d + 1) × Bool) :=
  let p := weightedRightAction (treeWeightedLift d) (0, 1) (FreeGroup.mk L)
  (p.1, p.2.toWord)

theorem treeRewriteProcedure_cancel {L R : List (Fin 2 × Bool)} (h : FreeGroup.Red.Step L R) :
    treeRewriteProcedure d L = treeRewriteProcedure d R := by
  have he : FreeGroup.mk L = FreeGroup.mk R := Quot.sound h
  simp only [treeRewriteProcedure, he]

theorem treeRewriteProcedure_loop (w : coverSubgroup d) :
    treeRewriteProcedure d w.val.toWord = (0, treeReducedWord d w) := by
  simp only [treeRewriteProcedure, FreeGroup.mk_toWord, treeReducedWord, treeRho_apply]
  apply Prod.ext
  · change weightedStateAction (treeWeightedLift d) 0 w.val = 0
    rw [treeWeighted_state]
    exact w.property
  · rfl

@[simp] theorem treeBasisWord_one (j : Fin 2) : treeBasisWord 1 j = FreeGroup.of j := by
  fin_cases j <;> simp [treeBasisWord, sourceAlternatingWord, freeX, freeY]

theorem treeBasisEvaluation_one : treeBasisEvaluation 1 = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro j
  simp [treeBasisEvaluation]

@[simp] theorem treeRho_one (w : coverSubgroup 1) : treeRho 1 w = w.val := by
  have he := congrArg (fun a : coverSubgroup 1 => a.val) (treeLift_rho 1 (by decide) w)
  simpa [treeBasisLift_coe, treeBasisEvaluation_one] using he

@[simp] theorem treeBasisEquiv_one (w : coverSubgroup 1) :
    treeBasisEquiv 1 (by decide) w = w.val := treeRho_one w

end F2nZPositiveCone
