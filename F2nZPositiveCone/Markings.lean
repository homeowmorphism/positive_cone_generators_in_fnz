module

public import F2nZPositiveCone.Family
public import F2nZPositiveCone.Vertex

@[expose] public section

/-! Uniform marked-basis, source-sandwich, and indexed-transfer endpoints.
The mathematical generator c_(i+1) has Lean index i : Fin (2*n). -/
namespace F2nZPositiveCone

open F2ZPositiveCone (H psi)

/-- The prescribed source free basis, reindexed only by degree(n)+1=2n. -/
def markedBasis (n : ℕ) (hn : 1 ≤ n) : FreeGroupBasis (Fin (2 * n)) (L n hn) :=
  (@prescribedTreeBasis (degree n) (degreeNeZero n hn) (degree_odd n hn)).reindex
    (finCongr (degree_add_one n hn))

/-- A literal word formula for each marked basis element. -/
theorem markedBasis_word (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) :
    (markedBasis n hn i : FreeGroup (Fin 2)) =
      if i.val = 0 then freeX
      else if i.val = degree n then
        sourceAlternatingWord (degree n - 1) * freeY *
          (sourceAlternatingWord (degree n - 1))⁻¹
      else sourceAlternatingWord (i.val - 1) * treeLetter (i.val - 1) ^ 2 *
        (sourceAlternatingWord (i.val - 1))⁻¹ := by
  change (@prescribedTreeBasis (degree n) (degreeNeZero n hn) (degree_odd n hn)
    ((finCongr (degree_add_one n hn)).symm i) : FreeGroup (Fin 2)) = _
  rw [prescribedTreeBasis_marking]
  rfl

theorem markedBasis_first (n : ℕ) (hn : 1 ≤ n) :
    (markedBasis n hn ⟨0, by omega⟩ : FreeGroup (Fin 2)) = freeX := by
  rw [markedBasis_word]
  simp

/-- The strict bound makes the middle family empty at n=1. -/
theorem markedBasis_middle (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : i + 1 < degree n) :
    (markedBasis n hn ⟨i + 1, by have := degree_add_one n hn; omega⟩ :
      FreeGroup (Fin 2)) =
      sourceAlternatingWord i * treeLetter i ^ 2 * (sourceAlternatingWord i)⁻¹ := by
  rw [markedBasis_word]
  simp [show i + 1 ≠ degree n by omega]

theorem markedBasis_last (n : ℕ) (hn : 1 ≤ n) :
    (markedBasis n hn ⟨degree n, by have := degree_add_one n hn; omega⟩ :
      FreeGroup (Fin 2)) =
      sourceAlternatingWord (degree n - 1) * freeY *
        (sourceAlternatingWord (degree n - 1))⁻¹ := by
  rw [markedBasis_word]
  simp [Nat.ne_of_gt (degree_pos n hn)]

/-- The required marked equivalence extends the constructed loop rewrite and
leaves the infinite integer central coordinate unchanged. -/
def markedChi (n : ℕ) (hn : 1 ≤ n) : L n hn × Multiplicative ℤ ≃* G n :=
  (@chi (degree n) (degreeNeZero n hn) (degree_odd n hn)).trans (degreeModelEquiv n hn)

theorem markedChi_basis (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) :
    markedChi n hn (markedBasis n hn i, 1) = x n i := by
  change ((markedBasis n hn).repr (markedBasis n hn i), 1) = (FreeGroup.of i, 1)
  rw [FreeGroupBasis.repr_apply_coe]

theorem markedChi_central (n : ℕ) (hn : 1 ≤ n) :
    markedChi n hn (1, Multiplicative.ofAdd 1) = z n := by
  apply Prod.ext
  · change (FreeGroup.freeGroupCongr (finCongr (degree_add_one n hn)))
      (@treeBasisEquiv (degree n) (degreeNeZero n hn) (degree_odd n hn) 1) = 1
    rw [map_one, map_one]
  · rfl

theorem markedChi_snd (n : ℕ) (hn : 1 ≤ n) (p : L n hn × Multiplicative ℤ) :
    (markedChi n hn p).2 = p.2 := rfl

theorem Psi_factorization (n : ℕ) (hn : 1 ≤ n) :
    Psi n hn = (@sourceRestriction (degree n) (degreeNeZero n hn)).trans (markedChi n hn) := rfl

/-- These source elements are defined through the actual checked restriction of psi. -/
noncomputable def sourceMarkedBasis (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) : K n hn :=
  (@sourceRestriction (degree n) (degreeNeZero n hn)).symm (markedBasis n hn i, 1)

theorem Psi_markedBasis (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) :
    Psi n hn (sourceMarkedBasis n hn i) = x n i := by
  rw [Psi_factorization]
  change markedChi n hn ((@sourceRestriction (degree n) (degreeNeZero n hn))
    ((@sourceRestriction (degree n) (degreeNeZero n hn)).symm _)) = _
  rw [MulEquiv.apply_symm_apply]
  exact markedChi_basis n hn i

theorem psi_sourceMarkedBasis (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 * n)) :
    psi (sourceMarkedBasis n hn i : H) = ((markedBasis n hn i : FreeGroup (Fin 2)), 1) := by
  change psi (psi.symm _) = _
  exact psi.apply_symm_apply _

/-- The exact source sandwich, including the proved outgoing residue. -/
theorem sourceEntry_sandwich (d : ℕ) [NeZero d] (hd : Odd d) (k : Fin d) (s : Fin 6) :
    ((sourceEntry d hd k s : H) : F2ZPositiveCone.Source.Gamma2) =
      F2ZPositiveCone.Source.bGamma ^ (6 * (k.val : ℤ) - s.val) *
      F2ZPositiveCone.Source.aGamma *
      F2ZPositiveCone.Source.bGamma ^
        (((s.val + 2) % 6 : ℕ) - 6 * ((transition d k s).val : ℤ)) := by
  rw [sourceEntry_value]
  exact B_A_sandwich k.val (transition d k s).val s

/-- All six outgoing residues, specialized to the requested n convention. -/
theorem transition_degree_cast (n : ℕ) (hn : 1 ≤ n) (k : Fin (degree n)) (s : Fin 6) :
    ((@transition (degree n) (degreeNeZero n hn) k s).val : ZMod (degree n)) =
      ![-(k.val : ZMod (degree n)), (k.val : ZMod (degree n)) + n,
        (n : ZMod (degree n)) - k.val, 1 - (k.val : ZMod (degree n)),
        (k.val : ZMod (degree n)) - n, (n : ZMod (degree n)) - k.val] s := by
  rw [transition_cast]
  simp only [transitionResidue, halfDegree_degree n hn]

/-- The transfer relation retains all three occurrences at every coset and
one wrap occurrence; it is an equality only in the additive abelian target. -/
theorem indexed_transfer_zero_sum (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.sum (fun k : Fin (degree n) =>
      (Multiplicative.toAdd (q n (Tentry n hn k 0)) +
       Multiplicative.toAdd (q n (Tentry n hn k 2))) +
      Multiplicative.toAdd (q n (Tentry n hn k 4)))) +
      Multiplicative.toAdd (q n (W n hn)) = 0 := by
  exact @sourceTransfer_zero_sum (degree n) (degreeNeZero n hn)
    (Fin (2 * n + 1) → ℤ) _ (degree_odd n hn) ((q n).comp (Psi n hn).toMonoidHom)

theorem q_W_additive (n : ℕ) (hn : 1 ≤ n) :
    Multiplicative.toAdd (q n (W n hn)) =
      Fin.snoc (fun _ : Fin (2 * n) => (0 : ℤ)) (-(degree n : ℤ)) := by
  rw [q_W]
  rfl

/-- Freely reduced words and the exact infinite integer central exponent. -/
def normalCoordinates (n : ℕ) (g : G n) : List (Fin (2 * n) × Bool) × ℤ :=
  (g.1.toWord, Multiplicative.toAdd g.2)

theorem normalCoordinates_reconstruct (n : ℕ) (g : G n) :
    (FreeGroup.mk (normalCoordinates n g).1,
      Multiplicative.ofAdd (normalCoordinates n g).2) = g := by
  simp [normalCoordinates, FreeGroup.mk_toWord]

theorem normalCoordinates_reduced (n : ℕ) (g : G n) :
    FreeGroup.IsReduced (normalCoordinates n g).1 := FreeGroup.isReduced_toWord

/-- This terminating procedure runs the checked tree-edge rewrite and then
renames zero-based letters using only degree(n)+1=2n. -/
def reducedTentry (n : ℕ) (hn : 1 ≤ n) (k : Fin (degree n)) (s : Fin 6) :
    List (Fin (2 * n) × Bool) × ℤ :=
  let p := @reducedEntry (degree n) (degreeNeZero n hn) k s
  (((FreeGroup.freeGroupCongr (finCongr (degree_add_one n hn)))
    (FreeGroup.mk p.1)).toWord, p.2)

theorem reducedTentry_exponent (n : ℕ) (hn : 1 ≤ n) (k : Fin (degree n)) (s : Fin 6) :
    (reducedTentry n hn k s).2 = baseExponent s - (k.val : ℤ) +
      ((@transition (degree n) (degreeNeZero n hn) k s).val : ℤ) := rfl

theorem reducedTentry_correct (n : ℕ) (hn : 1 ≤ n) (k : Fin (degree n)) (s : Fin 6) :
    reducedTentry n hn k s = normalCoordinates n (Tentry n hn k s) := by
  dsimp only [reducedTentry]
  rw [@reducedEntry_correct (degree n) (degreeNeZero n hn) (degree_odd n hn) k s]
  simp only [degreeNormalCoordinates, FreeGroup.mk_toWord]
  rfl

theorem reducedTentry_reconstruct (n : ℕ) (hn : 1 ≤ n) (k : Fin (degree n)) (s : Fin 6) :
    (FreeGroup.mk (reducedTentry n hn k s).1,
      Multiplicative.ofAdd (reducedTentry n hn k s).2) = Tentry n hn k s := by
  rw [reducedTentry_correct, normalCoordinates_reconstruct]

theorem reducedTentry_reduced (n : ℕ) (hn : 1 ≤ n) (k : Fin (degree n)) (s : Fin 6) :
    FreeGroup.IsReduced (reducedTentry n hn k s).1 := by
  rw [reducedTentry_correct]
  exact normalCoordinates_reduced _ _

/-- The wrap uses the same terminating rewrite procedure. -/
def reducedW (n : ℕ) (hn : 1 ≤ n) : List (Fin (2 * n) × Bool) × ℤ :=
  let p := @reducedWrap (degree n) (degreeNeZero n hn)
  (((FreeGroup.freeGroupCongr (finCongr (degree_add_one n hn)))
    (FreeGroup.mk p.1)).toWord, p.2)

theorem reducedW_exponent (n : ℕ) (hn : 1 ≤ n) :
    (reducedW n hn).2 = -(degree n : ℤ) := rfl

theorem reducedW_correct (n : ℕ) (hn : 1 ≤ n) :
    reducedW n hn = normalCoordinates n (W n hn) := by
  dsimp only [reducedW]
  rw [@reducedWrap_correct (degree n) (degreeNeZero n hn) (degree_odd n hn)]
  simp only [degreeNormalCoordinates, FreeGroup.mk_toWord]
  rfl

theorem reducedW_reconstruct (n : ℕ) (hn : 1 ≤ n) :
    (FreeGroup.mk (reducedW n hn).1, Multiplicative.ofAdd (reducedW n hn).2) = W n hn := by
  rw [reducedW_correct, normalCoordinates_reconstruct]

theorem reducedW_reduced (n : ℕ) (hn : 1 ≤ n) :
    FreeGroup.IsReduced (reducedW n hn).1 := by
  rw [reducedW_correct]
  exact normalCoordinates_reduced _ _

/-- The physical vertex uses the proved least-residue power representative. -/
def physicalIndex (n : ℕ) (hn : 1 ≤ n) (v : Fin (degree n)) : Fin (degree n) :=
  @vertexPowerIndex (degree n) (degreeNeZero n hn) v

theorem physicalIndex_formula (n : ℕ) (hn : 1 ≤ n) (v : Fin (degree n)) :
    ((physicalIndex n hn v).val : ZMod (degree n)) =
      (n : ZMod (degree n)) *
        ((if v.val % 2 = 0 then v.val / 2 else degree n - (v.val + 1) / 2 : ℕ) :
          ZMod (degree n)) := by
  change ((@vertexPowerIndex (degree n) (degreeNeZero n hn) v).val : ZMod (degree n)) = _
  rw [vertexPowerIndex_formula, halfDegree_degree n hn]
  rfl

theorem physicalRepresentative_state (n : ℕ) (hn : 1 ≤ n) (v : Fin (degree n)) :
    @sourceRightAction (degree n) (degreeNeZero n hn) ⟨0, degree_pos n hn⟩
      (markedProjection (F2ZPositiveCone.B ^ (physicalIndex n hn v).val)) = v :=
  @vertexPowerIndex_physical_state (degree n) (degreeNeZero n hn) (degree_odd n hn) v

noncomputable def E (n : ℕ) (hn : 1 ≤ n) (v : Fin (degree n)) (s : Fin 6) : G n :=
  Tentry n hn (physicalIndex n hn v) s

theorem E_reduced_coordinates (n : ℕ) (hn : 1 ≤ n) (v : Fin (degree n)) (s : Fin 6) :
    normalCoordinates n (E n hn v s) = reducedTentry n hn (physicalIndex n hn v) s :=
  (reducedTentry_correct n hn (physicalIndex n hn v) s).symm

end F2nZPositiveCone
