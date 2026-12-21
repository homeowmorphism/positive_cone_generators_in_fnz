module

public import F2nZPositiveCone.Schreier
public import F2nZPositiveCone.SourceTransfer

@[expose] public section

namespace F2nZPositiveCone

open F2ZPositiveCone (H B)
open F2ZPositiveCone.Source

variable (d : ℕ) [NeZero d]

/-- The explicit power index n*h(v) modulo d. -/
def vertexPowerIndex (v : Fin d) : Fin d :=
  (modularFinEquiv d).symm ((halfDegree d : ZMod d) * (modularSourceEquiv d).symm v)

/-- Physical height in the cyclic order 0,2,...,d-1,d-2,...,1. -/
def vertexHeight (v : Fin d) : ℕ :=
  if v.val % 2 = 0 then v.val / 2 else d - (v.val + 1) / 2

theorem vertexHeight_coordinate (v : Fin d) :
    (modularSourceEquiv d).symm v = (vertexHeight d v : ZMod d) := by
  change ((sourceRelabelInvFn d v).val : ZMod d) = _
  rw [sourceRelabelInvFn_val]
  rfl

theorem vertexPowerIndex_cast (v : Fin d) :
    ((vertexPowerIndex d v).val : ZMod d) =
      (halfDegree d : ZMod d) * (modularSourceEquiv d).symm v :=
  (modularFinEquiv d).apply_symm_apply _

theorem vertexPowerIndex_formula (v : Fin d) :
    ((vertexPowerIndex d v).val : ZMod d) =
      (halfDegree d : ZMod d) * (vertexHeight d v : ZMod d) := by
  rw [vertexPowerIndex_cast, vertexHeight_coordinate]

theorem vertexPowerIndex_state (hd : Odd d) (v : Fin d) :
    modularRightAction d 0 (markedProjection (B ^ (vertexPowerIndex d v).val)) =
      (modularSourceEquiv d).symm v := by
  rw [B_power_state, vertexPowerIndex_cast, ← mul_assoc, two_halfDegree_mod d hd, one_mul]

theorem vertexPowerIndex_physical_state (hd : Odd d) (v : Fin d) :
    sourceRightAction d ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      (markedProjection (B ^ (vertexPowerIndex d v).val)) = v := by
  simp only [sourceRightAction, modularSourceEquiv_symm_zero, vertexPowerIndex_state d hd,
    Equiv.apply_symm_apply]

def powerVertex (k : Fin d) : Fin d := modularSourceEquiv d (2 * (k.val : ZMod d))

def powerVertexEquiv (hd : Odd d) : Fin d ≃ Fin d where
  toFun := powerVertex d
  invFun := vertexPowerIndex d
  left_inv k := by
    apply (modularFinEquiv d).injective
    change ((vertexPowerIndex d (powerVertex d k)).val : ZMod d) = (k.val : ZMod d)
    rw [vertexPowerIndex_cast]
    simp only [powerVertex, Equiv.symm_apply_apply]
    rw [← mul_assoc, mul_comm (halfDegree d : ZMod d) 2, two_halfDegree_mod d hd, one_mul]
  right_inv v := by
    unfold powerVertex
    rw [vertexPowerIndex_cast, ← mul_assoc, two_halfDegree_mod d hd, one_mul,
      Equiv.apply_symm_apply]

def vertexRepresentative (v : Fin d) : H := B ^ (vertexPowerIndex d v).val

theorem vertexRepresentative_mem (v : Fin d) : vertexRepresentative d v ∈ powerTransversal d :=
  ⟨vertexPowerIndex d v, rfl⟩

theorem vertexRepresentative_next (hd : Odd d) (v : Fin d) (h : H) :
    rightRep (powerTransversal_complement d hd) (vertexRepresentative d v * h) =
      vertexRepresentative d (sourceRightAction d v (markedProjection h)) := by
  apply rightRep_eq_of_mem (powerTransversal_complement d hd) (vertexRepresentative_mem d _)
  rw [sourceSubgroup_mul_inv_mem_iff, map_mul, modularRightAction_mul]
  change modularRightAction d
    (modularRightAction d 0 (markedProjection (B ^ (vertexPowerIndex d v).val)))
    (markedProjection h) =
      modularRightAction d 0 (markedProjection (B ^ (vertexPowerIndex d _).val))
  rw [vertexPowerIndex_state d hd, vertexPowerIndex_state d hd]
  simp [sourceRightAction]

noncomputable def vertexCocycle (hd : Odd d) (v : Fin d) (h : H) : sourceSubgroup d :=
  schreierDelta (powerTransversal_complement d hd) (vertexRepresentative d v) h

theorem vertexCocycle_mul (hd : Odd d) (v : Fin d) (h₁ h₂ : H) :
    vertexCocycle d hd v (h₁ * h₂) = vertexCocycle d hd v h₁ *
      vertexCocycle d hd (sourceRightAction d v (markedProjection h₁)) h₂ := by
  unfold vertexCocycle
  rw [schreierDelta_mul, vertexRepresentative_next d hd]

noncomputable def vertexEntry (hd : Odd d) (v : Fin d) (s : Fin 6) : DegreeGroup d :=
  coordinateIso d hd (sourceEntry d hd (vertexPowerIndex d v) s)

theorem vertexEntry_reduced_coordinates (hd : Odd d) (v : Fin d) (s : Fin 6) :
    degreeNormalCoordinates d (vertexEntry d hd v s) =
      reducedEntry d (vertexPowerIndex d v) s :=
  (reducedEntry_correct d hd _ _).symm

noncomputable def vertexWrap (hd : Odd d) : DegreeGroup d :=
  coordinateIso d hd (sourceWrap d)

def vertexWrapFlag (v : Fin d) : Bool := decide ((vertexPowerIndex d v).val + 1 = d)

noncomputable def vertexDelta (hd : Odd d) (v : Fin d) : DegreeGroup d :=
  if vertexWrapFlag d v then vertexWrap d hd else 1

@[simp] theorem coordinate_vertexCocycle_A (hd : Odd d) (v : Fin d) (s : Fin 6) :
    coordinateIso d hd (vertexCocycle d hd v (gammaA s)) = vertexEntry d hd v s := rfl

theorem coordinate_vertexCocycle_B (hd : Odd d) (v : Fin d) :
    coordinateIso d hd (vertexCocycle d hd v B) = vertexDelta d hd v := by
  unfold vertexCocycle vertexRepresentative vertexDelta vertexWrapFlag
  by_cases h : (vertexPowerIndex d v).val + 1 = d
  · simp only [h, decide_true, ite_true]
    rw [B_schreier_wrap d hd _ h]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rw [B_schreier_before d hd _ (by have := (vertexPowerIndex d v).isLt; omega), map_one]

@[simp] theorem sourceRightAction_x_inv (v : Fin d) :
    sourceRightAction d v freeX⁻¹ = staggeredX d v := by
  simp [sourceRightAction, sourceRelabel_conjugates_x]

@[simp] theorem sourceRightAction_y_inv (v : Fin d) :
    sourceRightAction d v freeY⁻¹ = staggeredY d v := by
  simp [sourceRightAction, sourceRelabel_conjugates_y]

omit [NeZero d] in
@[simp] theorem staggeredX_twice (v : Fin d) : staggeredX d (staggeredX d v) = v :=
  staggeredXFn_involutive d v

omit [NeZero d] in
@[simp] theorem staggeredY_twice (v : Fin d) : staggeredY d (staggeredY d v) = v :=
  staggeredYFn_involutive d v

def vertexTheta (v : Fin d) := staggeredX d (staggeredY d v)
def vertexThetaInv (v : Fin d) := staggeredY d (staggeredX d v)
def vertexA (v : Fin d) := staggeredX d (staggeredY d (staggeredX d v))
def vertexC (v : Fin d) := staggeredX d (staggeredY d (staggeredX d (staggeredY d (staggeredX d v))))

theorem vertex_base_actions (v : Fin d) (s : Fin 6) :
    sourceRightAction d v (markedProjection (gammaA s)) =
      ![staggeredX d v, vertexTheta d v, vertexA d v, vertexC d v,
        vertexThetaInv d v, vertexA d v] s := by
  rw [markedProjection_A]
  fin_cases s <;> simp [baseFreeWord, sourceRightAction_mul, vertexTheta,
    vertexThetaInv, vertexA, vertexC]

theorem vertex_B_action (v : Fin d) : sourceRightAction d v (markedProjection B) =
    vertexTheta d (vertexTheta d v) := by
  simp [coverG, sourceRightAction_mul, vertexTheta]

theorem vertex_rule0 (hd : Odd d) (v : Fin d) :
    vertexEntry d hd v 0 = vertexDelta d hd v *
      vertexEntry d hd (vertexTheta d (vertexTheta d v)) 5 *
      vertexEntry d hd (staggeredY d v) 1 := by
  change coordinateIso d hd (vertexCocycle d hd v (gammaA 0)) = _
  rw [gammaA_zero_relation, vertexCocycle_mul, vertexCocycle_mul, map_mul, map_mul]
  change coordinateIso d hd (vertexCocycle d hd v B) *
    coordinateIso d hd (vertexCocycle d hd (sourceRightAction d v (markedProjection B)) (gammaA 5)) *
    coordinateIso d hd (vertexCocycle d hd
      (sourceRightAction d v (markedProjection (B * gammaA 5))) (gammaA 1)) = _
  rw [coordinate_vertexCocycle_B, vertex_B_action]
  simp [map_mul, sourceRightAction_mul, baseFreeWord, coverG, vertexTheta]

theorem vertex_rule1 (hd : Odd d) (v : Fin d) :
    vertexEntry d hd v 1 = vertexEntry d hd v 0 * vertexEntry d hd (staggeredX d v) 2 := by
  change coordinateIso d hd (vertexCocycle d hd v (gammaA 1)) = _
  rw [gammaA_one_relation, vertexCocycle_mul, map_mul, vertex_base_actions]
  rfl

theorem vertex_rule2 (hd : Odd d) (v : Fin d) :
    vertexEntry d hd v 2 = vertexEntry d hd v 1 * vertexEntry d hd (vertexTheta d v) 3 := by
  change coordinateIso d hd (vertexCocycle d hd v (gammaA 2)) = _
  rw [gammaA_two_relation, vertexCocycle_mul, map_mul, vertex_base_actions]
  rfl

theorem vertex_rule3 (hd : Odd d) (v : Fin d) :
    vertexEntry d hd v 3 = vertexEntry d hd v 2 * vertexEntry d hd (vertexA d v) 4 *
      vertexDelta d hd (staggeredX d v) := by
  change coordinateIso d hd (vertexCocycle d hd v (gammaA 3)) = _
  rw [gammaA_three_relation, vertexCocycle_mul, vertexCocycle_mul, map_mul, map_mul]
  change coordinateIso d hd (vertexCocycle d hd v (gammaA 2)) *
    coordinateIso d hd (vertexCocycle d hd
      (sourceRightAction d v (markedProjection (gammaA 2))) (gammaA 4)) *
    coordinateIso d hd (vertexCocycle d hd
      (sourceRightAction d v (markedProjection (gammaA 2 * gammaA 4))) B) = _
  rw [coordinate_vertexCocycle_B]
  simp [map_mul, sourceRightAction_mul, baseFreeWord, vertexA]

theorem vertex_rule4 (hd : Odd d) (v : Fin d) :
    vertexEntry d hd v 4 = vertexEntry d hd v 3 * vertexEntry d hd (vertexC d v) 5 := by
  change coordinateIso d hd (vertexCocycle d hd v (gammaA 4)) = _
  rw [gammaA_four_relation, vertexCocycle_mul, map_mul, vertex_base_actions]
  rfl

theorem vertex_rule5 (hd : Odd d) (v : Fin d) :
    vertexEntry d hd v 5 = vertexEntry d hd v 4 * vertexEntry d hd (vertexThetaInv d v) 0 := by
  change coordinateIso d hd (vertexCocycle d hd v (gammaA 5)) = _
  rw [gammaA_five_relation, vertexCocycle_mul, map_mul, vertex_base_actions]
  rfl

end F2nZPositiveCone
