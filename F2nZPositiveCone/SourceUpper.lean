module

public import F2nZPositiveCone.Vertex
public import F2nZPositiveCone.Distinctness
public import F2nZPositiveCone.Upper
public import F2nZPositiveCone.UpperScan

@[expose] public section

/-! The uniform finite rule system evaluated in the actual marked source cover. -/
namespace F2nZPositiveCone

open F2ZPositiveCone (PosGen)

variable (N : ℕ)

theorem upperOdd : Odd (2 * N + 1) := ⟨N, rfl⟩

noncomputable def upperValue : Upper.Node N → DegreeGroup (2 * N + 1) :=
  Upper.value N (vertexEntry (2 * N + 1) (upperOdd N)) (vertexWrap (2 * N + 1) (upperOdd N))

def upperWrap : Fin (2 * N + 1) → Bool := vertexWrapFlag (2 * N + 1)

theorem upperValue_injective : Function.Injective (upperValue N) := by
  let e : Upper.Node N ≃ Upper.Node N := Equiv.sumCongr
    (Equiv.prodCongr (powerVertexEquiv (2 * N + 1) (upperOdd N)).symm (Equiv.refl _)) (Equiv.refl _)
  have he (i : Upper.Node N) : upperValue N i =
      coordinateIso (2 * N + 1) (upperOdd N) (sourceLabel (2 * N + 1) (upperOdd N) (e i)) := by
    cases i <;> rfl
  intro i j hij
  apply e.injective
  apply sourceLabel_injective (2 * N + 1) (upperOdd N)
  apply (coordinateIso (2 * N + 1) (upperOdd N)).injective
  rwa [← he, ← he]

theorem upperValue_range : Set.range (upperValue N) = degreeFamily (2 * N + 1) (upperOdd N) := by
  ext g
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | inl p => exact ⟨sourceEntry _ _ (vertexPowerIndex _ p.1) p.2,
        sourceEntry_mem_family _ _ _ _, rfl⟩
    | inr _ => exact ⟨sourceWrap _, sourceWrap_mem_family _ _, rfl⟩
  · rintro ⟨h, (⟨⟨k, s⟩, rfl⟩ | rfl), rfl⟩
    · refine ⟨Sum.inl (powerVertex (2 * N + 1) k, s), ?_⟩
      change coordinateIso _ _ (sourceEntry _ _ (vertexPowerIndex _ (powerVertex _ k)) s) = _
      have hk : vertexPowerIndex (2 * N + 1) (powerVertex (2 * N + 1) k) = k :=
        (powerVertexEquiv (2 * N + 1) (upperOdd N)).left_inv k
      rw [hk]
    · exact ⟨Sum.inr (), rfl⟩

theorem upperTheta_val (v : Fin (2 * N + 1)) :
    Upper.theta N v.val = (vertexTheta (2 * N + 1) v).val := by
  unfold Upper.theta vertexTheta
  rw [Upper.Y_source, Upper.X_source]

theorem upperThetaInv_val (v : Fin (2 * N + 1)) :
    Upper.thetaInv N v.val = (vertexThetaInv (2 * N + 1) v).val := by
  unfold Upper.thetaInv vertexThetaInv
  rw [Upper.X_source, Upper.Y_source]

theorem upperA_val (v : Fin (2 * N + 1)) :
    Upper.A N v.val = (vertexA (2 * N + 1) v).val := by
  unfold Upper.A vertexA
  rw [Upper.X_source, Upper.Y_source, Upper.X_source]

theorem upperC_val (v : Fin (2 * N + 1)) :
    Upper.C N v.val = (vertexC (2 * N + 1) v).val := by
  unfold Upper.C vertexC
  rw [Upper.X_source, Upper.Y_source, Upper.X_source, Upper.Y_source, Upper.X_source]

/-- All six finite rules are the checked ordered source identities. -/
theorem upperRules_value (i : Upper.Node N) :
    ((Upper.rules N (upperWrap N) i).map (upperValue N)).prod = upperValue N i := by
  apply Upper.rules_value
  · intro v hv
    let u : Fin (2 * N + 1) := ⟨v, by omega⟩
    have hvu : v = u.val := rfl
    rw [hvu]
    simpa [Upper.extendedE, Upper.deltaValue, upperWrap, Upper.vertex_val,
      upperTheta_val, Upper.Y_source, vertexDelta] using
      vertex_rule0 (2 * N + 1) (upperOdd N) u
  · intro v hv
    let u : Fin (2 * N + 1) := ⟨v, by omega⟩
    have hvu : v = u.val := rfl
    rw [hvu]
    simpa [Upper.extendedE, Upper.vertex_val, Upper.X_source] using
      vertex_rule1 (2 * N + 1) (upperOdd N) u
  · intro v hv
    let u : Fin (2 * N + 1) := ⟨v, by omega⟩
    have hvu : v = u.val := rfl
    rw [hvu]
    simpa [Upper.extendedE, Upper.vertex_val, upperTheta_val] using
      vertex_rule2 (2 * N + 1) (upperOdd N) u
  · intro v hv
    let u : Fin (2 * N + 1) := ⟨v, by omega⟩
    have hvu : v = u.val := rfl
    rw [hvu]
    simpa [Upper.extendedE, Upper.deltaValue, upperWrap, Upper.vertex_val,
      upperA_val, Upper.X_source, vertexDelta] using
      vertex_rule3 (2 * N + 1) (upperOdd N) u
  · intro v hv
    let u : Fin (2 * N + 1) := ⟨v, by omega⟩
    have hvu : v = u.val := rfl
    rw [hvu]
    simpa [Upper.extendedE, Upper.vertex_val, upperC_val] using
      vertex_rule4 (2 * N + 1) (upperOdd N) u
  · intro v hv
    let u : Fin (2 * N + 1) := ⟨v, by omega⟩
    have hvu : v = u.val := rfl
    rw [hvu]
    simpa [Upper.extendedE, Upper.vertex_val, upperThetaInv_val] using
      vertex_rule5 (2 * N + 1) (upperOdd N) u

/-- The source-specific minimum family at degree 2N+1, N≥1. -/
noncomputable def upperSeed : Finset (DegreeGroup (2 * N + 1)) := by
  classical
  exact (Upper.seedLabels N).image (upperValue N)

theorem upperSeed_coe : (upperSeed N : Set (DegreeGroup (2 * N + 1))) =
    upperValue N '' (Upper.seedLabels N : Set (Upper.Node N)) := by
  classical
  exact Finset.coe_image

theorem upperSeed_card (hN : 1 ≤ N) : (upperSeed N).card = 2 * N + 4 := by
  classical
  rw [upperSeed, Finset.card_image_of_injective _ (upperValue_injective N), Upper.seedLabels_card N hN]

theorem upperSeed_subset_family : (upperSeed N : Set (DegreeGroup (2 * N + 1))) ⊆
    degreeFamily (2 * N + 1) (upperOdd N) := by
  rw [upperSeed_coe, ← upperValue_range]
  exact Set.image_subset_range _ _

theorem posGen_upperSeed (hN : 1 ≤ N) :
    PosGen (upperSeed N : Set (DegreeGroup (2 * N + 1))) = degreeCone (2 * N + 1) (upperOdd N) := by
  rw [← posGen_degreeFamily_eq]
  apply Set.Subset.antisymm
  · exact F2ZPositiveCone.posGen_mono (upperSeed_subset_family N)
  · apply F2ZPositiveCone.posGen_le
    rw [← upperValue_range, upperSeed_coe]
    rintro g ⟨i, rfl⟩
    exact Upper.positive_generation N hN (upperWrap N) (upperValue N) (upperRules_value N) i

/-- Executable label lists: at most (6(2N+1)+1)+1 synchronous rounds. -/
def upperCertificate (i : Upper.Node N) : List (Upper.Node N) :=
  UpperScan.certificate (Upper.seedLabels N) (Upper.rules N (upperWrap N)) i

theorem upperCertificate_spec (hN : 1 ≤ N) (i : Upper.Node N) :
    upperCertificate N i ≠ [] ∧
      (∀ a ∈ upperCertificate N i, a ∈ Upper.seedLabels N) ∧
      ((upperCertificate N i).map (upperValue N)).prod = upperValue N i := by
  exact UpperScan.certificate_spec _ _ _
    (Upper.rules_complete N hN (upperWrap N))
    (Upper.rules_nonempty N (upperWrap N)) (upperRules_value N) i

end F2nZPositiveCone
