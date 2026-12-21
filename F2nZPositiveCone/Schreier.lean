module

public import F2nZPositiveCone.Coordinates

@[expose] public section

/-! Exact six-column transitions and reduced coordinates in the prescribed basis. -/
namespace F2nZPositiveCone

open F2ZPositiveCone (H B psi)
open F2ZPositiveCone.Source

def baseFreeWord : Fin 6 → FreeGroup (Fin 2) :=
  ![freeX, freeY * freeX, freeX⁻¹ * freeY * freeX,
    freeX⁻¹ * freeY⁻¹ * freeX⁻¹ * freeY * freeX,
    freeX⁻¹ * freeY⁻¹, freeX⁻¹ * freeY⁻¹ * freeX]

def baseExponent : Fin 6 → ℤ := ![0, -1, -1, 0, 2, 2]

theorem psi_baseEntry (s : Fin 6) :
    psi (gammaA s) = (baseFreeWord s, Multiplicative.ofAdd (baseExponent s)) := by
  fin_cases s
  · change psi F2ZPositiveCone.u0 = _
    rw [F2ZPositiveCone.psi_u0]
    rfl
  · change psi F2ZPositiveCone.u1 = _
    rw [F2ZPositiveCone.psi_u1]
    rfl
  · change psi F2ZPositiveCone.u2 = _
    rw [F2ZPositiveCone.psi_u2]
    rfl
  · change psi F2ZPositiveCone.u3 = _
    rw [F2ZPositiveCone.psi_u3]
    rfl
  · change psi F2ZPositiveCone.u4 = _
    rw [F2ZPositiveCone.psi_u4]
    rfl
  · change psi F2ZPositiveCone.u5 = _
    rw [F2ZPositiveCone.psi_u5]
    rfl

@[simp] theorem markedProjection_A (s : Fin 6) : markedProjection (gammaA s) = baseFreeWord s :=
  congrArg Prod.fst (psi_baseEntry s)

variable (d : ℕ) [NeZero d]

def halfDegree : ℕ := (d + 1) / 2

omit [NeZero d] in
theorem two_halfDegree (hd : Odd d) : 2 * halfDegree d = d + 1 := by
  obtain ⟨k, hk⟩ := hd
  unfold halfDegree
  omega

omit [NeZero d] in
theorem two_halfDegree_mod (hd : Odd d) : (2 : ZMod d) * (halfDegree d : ZMod d) = 1 := by
  have h := congrArg (fun k : ℕ => (k : ZMod d)) (two_halfDegree d hd)
  simpa using h

def transitionResidue (k : Fin d) : Fin 6 → ZMod d :=
  ![-(k.val : ZMod d), (k.val : ZMod d) + halfDegree d,
    (halfDegree d : ZMod d) - k.val, 1 - (k.val : ZMod d),
    (k.val : ZMod d) - halfDegree d, (halfDegree d : ZMod d) - k.val]

def transition (k : Fin d) (s : Fin 6) : Fin d :=
  (modularFinEquiv d).symm (transitionResidue d k s)

@[simp] theorem transition_cast (k : Fin d) (s : Fin 6) :
    ((transition d k s).val : ZMod d) = transitionResidue d k s :=
  (modularFinEquiv d).apply_symm_apply _

theorem baseFreeWord_action (v : ZMod d) (s : Fin 6) :
    modularRightAction d v (baseFreeWord s) = ![-v, v+1, 1-v, 2-v, v-1, 1-v] s := by
  fin_cases s <;> simp [baseFreeWord, modularRightAction_mul] <;> ring

theorem transition_action (hd : Odd d) (k : Fin d) (s : Fin 6) :
    modularRightAction d (2 * (k.val : ZMod d)) (baseFreeWord s) =
      2 * ((transition d k s).val : ZMod d) := by
  rw [baseFreeWord_action, transition_cast]
  have hh := two_halfDegree_mod d hd
  fin_cases s <;> simp [transitionResidue, mul_add, mul_sub, mul_neg, hh]

theorem powerRep_A (hd : Odd d) (k : Fin d) (s : Fin 6) :
    rightRep (powerTransversal_complement d hd) (B ^ k.val * gammaA s) =
      B ^ (transition d k s).val := by
  apply rightRep_eq_of_mem (powerTransversal_complement d hd) ⟨transition d k s, rfl⟩
  rw [sourceSubgroup_mul_inv_mem_iff, map_mul, modularRightAction_mul,
    B_power_state, markedProjection_A, B_power_state]
  exact transition_action d hd k s

def transitionB (k : Fin d) : Fin d :=
  (modularFinEquiv d).symm ((k.val : ZMod d) + 1)

theorem powerRep_B (hd : Odd d) (k : Fin d) :
    rightRep (powerTransversal_complement d hd) (B ^ k.val * B) =
      B ^ (transitionB d k).val := by
  apply rightRep_eq_of_mem (powerTransversal_complement d hd) ⟨transitionB d k, rfl⟩
  rw [sourceSubgroup_mul_inv_mem_iff, map_mul, modularRightAction_mul,
    B_power_state, markedProjection_B, modularRightAction_g, B_power_state]
  have hc : ((transitionB d k).val : ZMod d) = (k.val : ZMod d) + 1 :=
    (modularFinEquiv d).apply_symm_apply _
  rw [hc]
  ring

theorem sourceEntry_value (hd : Odd d) (k : Fin d) (s : Fin 6) :
    (sourceEntry d hd k s : H) = B ^ k.val * gammaA s * (B ^ (transition d k s).val)⁻¹ := by
  change B ^ k.val * gammaA s * (rightRep _ (B ^ k.val * gammaA s))⁻¹ = _
  rw [powerRep_A d hd]

def entryFreeWord (k : Fin d) (s : Fin 6) : FreeGroup (Fin 2) :=
  coverG ^ k.val * baseFreeWord s * (coverG ^ (transition d k s).val)⁻¹

def entryExponent (k : Fin d) (s : Fin 6) : ℤ :=
  baseExponent s - (k.val : ℤ) + ((transition d k s).val : ℤ)

theorem psi_sourceEntry (hd : Odd d) (k : Fin d) (s : Fin 6) :
    psi (sourceEntry d hd k s : H) =
      (entryFreeWord d k s, Multiplicative.ofAdd (entryExponent d k s)) := by
  rw [sourceEntry_value, map_mul, map_mul, map_inv, map_pow, map_pow,
    psi_baseEntry, F2ZPositiveCone.psi_B]
  apply Prod.ext
  · simp [entryFreeWord, F2ZPositiveCone.tB, F2ZPositiveCone.x,
      F2ZPositiveCone.y, F2ZPositiveCone.z, coverG, freeX, freeY]
  · apply Multiplicative.toAdd.injective
    simp [entryExponent, F2ZPositiveCone.tB, F2ZPositiveCone.x,
      F2ZPositiveCone.y, F2ZPositiveCone.z]
    ring

theorem entryFreeWord_mem (hd : Odd d) (k : Fin d) (s : Fin 6) :
    entryFreeWord d k s ∈ coverSubgroup d := by
  have h := (sourceEntry d hd k s).property
  change (psi (sourceEntry d hd k s : H)).1 ∈ coverSubgroup d at h
  simpa only [psi_sourceEntry] using h

theorem coordinate_entry (hd : Odd d) (k : Fin d) (s : Fin 6) :
    coordinateIso d hd (sourceEntry d hd k s) =
      (treeRho d ⟨entryFreeWord d k s, entryFreeWord_mem d hd k s⟩,
        Multiplicative.ofAdd (entryExponent d k s)) := by
  apply Prod.ext
  · rw [coordinateIso_fst]
    congr 1
    apply Subtype.ext
    exact congrArg Prod.fst (psi_sourceEntry d hd k s)
  · rw [coordinateIso_snd, psi_sourceEntry]

/-- A computable procedure on (d,k,s), before the noncomputable source map. -/
def reducedEntry (k : Fin d) (s : Fin 6) : List (Fin (d + 1) × Bool) × ℤ :=
  ((treeRewriteProcedure d (entryFreeWord d k s).toWord).2, entryExponent d k s)

theorem reducedEntry_correct (hd : Odd d) (k : Fin d) (s : Fin 6) :
    reducedEntry d k s = degreeNormalCoordinates d (coordinateIso d hd (sourceEntry d hd k s)) := by
  rw [coordinate_entry]
  unfold reducedEntry degreeNormalCoordinates
  have h := treeRewriteProcedure_loop d
    (⟨entryFreeWord d k s, entryFreeWord_mem d hd k s⟩ : coverSubgroup d)
  rw [h]
  rfl

theorem reducedEntry_reduced (hd : Odd d) (k : Fin d) (s : Fin 6) :
    FreeGroup.IsReduced (reducedEntry d k s).1 := by
  rw [reducedEntry_correct d hd]
  exact degreeNormalCoordinates_reduced _ _

theorem halfDegree_degree (n : ℕ) (hn : 1 ≤ n) : halfDegree (degree n) = n := by
  unfold halfDegree degree
  omega

end F2nZPositiveCone
