module

public import F2nZPositiveCone.Modular
public import F2ZPositiveCone.SourceBridge

@[expose] public section

/-! The actual stabilizer lift and its power transversal. The transversal and
sandwich proofs adapt `Construction/Subgroup.lean` from
`positive_cones_in_fnz` revision 7bd2b0439aeded2e2bb0f1a778dc51c2e58c490a.
The projection here is fixed to the previously constructed marked isomorphism;
no positive-cone or isomorphism hypothesis is imported. -/

namespace F2nZPositiveCone

open F2ZPositiveCone (H psi P_H B)
open F2ZPositiveCone.Source

/-- Free coordinates of the existing, constructed, marked source map. -/
noncomputable def markedProjection : H →* FreeGroup (Fin 2) :=
  (MonoidHom.fst _ _).comp psi.toMonoidHom

theorem markedProjection_surjective : Function.Surjective markedProjection := by
  intro w
  obtain ⟨h, hh⟩ := psi.surjective (w, 1)
  exact ⟨h, congrArg Prod.fst hh⟩

@[simp] theorem markedProjection_B : markedProjection B = coverG := by
  change (psi B).1 = coverG
  rw [F2ZPositiveCone.psi_B]
  rfl

variable (d : ℕ) [NeZero d]

/-- Stabilizer lifted through the prescribed source isomorphism. -/
noncomputable def sourceSubgroup : Subgroup H := (coverSubgroup d).comap markedProjection

@[simp] theorem mem_sourceSubgroup (h : H) :
    h ∈ sourceSubgroup d ↔ modularRightAction d 0 (markedProjection h) = 0 := Iff.rfl

/-- Defined from source positive words, independently of all proposed generators. -/
def sourcePositive : Set (sourceSubgroup d) := {h | (h : H) ∈ P_H}

theorem sourceSubgroup_index : (sourceSubgroup d).index = d :=
  ((coverSubgroup d).index_comap_of_surjective markedProjection_surjective).trans
    (cover_stabilizer_index d)

theorem sourceSubgroup_mul_inv_mem_iff (w v : H) :
    w * v⁻¹ ∈ sourceSubgroup d ↔
      modularRightAction d 0 (markedProjection w) =
        modularRightAction d 0 (markedProjection v) := by
  change markedProjection (w * v⁻¹) ∈ coverSubgroup d ↔ _
  rw [map_mul, map_inv, modularRightAction_eq_iff_mul_inv_mem]

/-- The specified powers of B, not the coordinate generating family. -/
def powerTransversal : Set H := Set.range (fun k : Fin d => B ^ k.val)

theorem powerTransversal_one : (1 : H) ∈ powerTransversal d :=
  ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, by simp⟩

theorem B_power_state (k : ℕ) :
    modularRightAction d 0 (markedProjection (B ^ k)) = 2 * (k : ZMod d) := by
  simp

theorem B_degree_mem : B ^ d ∈ sourceSubgroup d := by
  rw [mem_sourceSubgroup, B_power_state]
  simp

theorem powerTransversal_complement (hd : Odd d) :
    Subgroup.IsComplement (sourceSubgroup d : Set H) (powerTransversal d) := by
  rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
  intro w
  obtain ⟨k, hk⟩ := (doubling_fin_bijective d hd).surjective
    (modularRightAction d 0 (markedProjection w))
  refine ⟨⟨B ^ k.val, ⟨k, rfl⟩⟩, ?_, ?_⟩
  · change w * (B ^ k.val)⁻¹ ∈ sourceSubgroup d
    rw [sourceSubgroup_mul_inv_mem_iff, B_power_state]
    exact hk.symm
  · rintro ⟨t, ⟨j, rfl⟩⟩ hj
    apply Subtype.ext
    have hj' := (sourceSubgroup_mul_inv_mem_iff d _ _).mp hj
    rw [B_power_state] at hj'
    have he : j = k := (doubling_fin_bijective d hd).injective (hj'.symm.trans hk.symm)
    exact congrArg (fun i : Fin d => B ^ i.val) he

/-- Exact source computation with integer, rather than truncated, subtraction. -/
theorem B_A_sandwich (k k' : ℕ) (s : Fin 6) :
    (((B ^ k * gammaA s * (B ^ k')⁻¹ : H) : Gamma2)) =
      bGamma ^ (6 * (k : ℤ) - s.val) * aGamma *
        bGamma ^ (((s.val + 2) % 6 : ℕ) - 6 * (k' : ℤ)) := by
  change (((gammaC ^ k * gammaA s * (gammaC ^ k')⁻¹ : H) : Gamma2)) = _
  simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv, gammaC_coe, gammaA_coe]
  push_cast
  group
  push_cast
  group

noncomputable def sourceEntry (hd : Odd d) (k : Fin d) (s : Fin 6) : sourceSubgroup d :=
  schreierDelta (powerTransversal_complement d hd) (B ^ k.val) (gammaA s)

def sourceWrap : sourceSubgroup d := ⟨B ^ d, B_degree_mem d⟩

/-- All six sandwich columns and the single wrap, retaining their explicit indexing.
The later distinctness proof identifies this with the nonidentity table. -/
def sourceFamily (hd : Odd d) : Set (sourceSubgroup d) :=
  Set.range (fun p : Fin d × Fin 6 => sourceEntry d hd p.1 p.2) ∪ {sourceWrap d}

theorem sourceEntry_mem_family (hd : Odd d) (k : Fin d) (s : Fin 6) :
    sourceEntry d hd k s ∈ sourceFamily d hd := Or.inl ⟨(k, s), rfl⟩

theorem sourceWrap_mem_family (hd : Odd d) : sourceWrap d ∈ sourceFamily d hd :=
  Or.inr rfl

theorem sourceEntry_positive (hd : Odd d) (k : Fin d) (s : Fin 6) :
    sourceEntry d hd k s ∈ sourcePositive d := by
  have hrep := rightRep_mem (powerTransversal_complement d hd) (B ^ k.val * gammaA s)
  obtain ⟨k', hk'⟩ := hrep
  change (((B ^ k.val * gammaA s *
    (rightRep (powerTransversal_complement d hd) (B ^ k.val * gammaA s))⁻¹ : H) :
      Gamma2)) ∈ F2ZPositiveCone.PosGen ({aGamma, bGamma} : Set Gamma2)
  rw [F2ZPositiveCone.posGen_eq_closure, ← hk', B_A_sandwich]
  exact gamma_sandwich_mem _ _

theorem sourceWrap_positive : sourceWrap d ∈ sourcePositive d := by
  change ((B ^ d : H) : Gamma2) ∈ F2ZPositiveCone.PosGen ({aGamma, bGamma} : Set Gamma2)
  rw [F2ZPositiveCone.posGen_eq_closure]
  change (bGamma ^ 6) ^ d ∈ basePositiveClosure
  rw [← pow_mul]
  exact gamma_positive_power_mem (6 * d) (by have := NeZero.ne d; omega)

theorem B_schreier_before (hd : Odd d) (k : Fin d) (hk : k.val + 1 < d) :
    schreierDelta (powerTransversal_complement d hd) (B ^ k.val) B = 1 := by
  apply Subtype.ext
  change B ^ k.val * B *
    (rightRep (powerTransversal_complement d hd) (B ^ k.val * B))⁻¹ = 1
  have hmem : B ^ k.val * B ∈ powerTransversal d :=
    ⟨⟨k.val + 1, hk⟩, pow_succ _ _⟩
  rw [rightRep_of_mem _ hmem, mul_inv_cancel]

theorem B_schreier_wrap (hd : Odd d) (k : Fin d) (hk : k.val + 1 = d) :
    schreierDelta (powerTransversal_complement d hd) (B ^ k.val) B = sourceWrap d := by
  apply Subtype.ext
  change B ^ k.val * B *
    (rightRep (powerTransversal_complement d hd) (B ^ k.val * B))⁻¹ = B ^ d
  rw [← pow_succ, hk, rightRep_of_mem_subgroup _ (powerTransversal_one d)
    (B_degree_mem d), inv_one, mul_one]

end F2nZPositiveCone
