module

public import F2nZPositiveCone.Family
public import F2nZPositiveCone.SourceUpper
public import F2nZPositiveCone.Compatibility

@[expose] public section

/-! The exact source-specific minimum, with the prescribed family at every n≥1. -/
namespace F2nZPositiveCone

open F2ZPositiveCone (PosGen)

theorem degree_succ (N : ℕ) : degree (N + 1) = 2 * N + 1 := by unfold degree; omega

/-- The zero-based free labels are preserved when d=2N+1 and n=N+1. -/
def successorModelEquiv (N : ℕ) : DegreeGroup (2 * N + 1) ≃* G (N + 1) :=
  MulEquiv.prodCongr (FreeGroup.freeGroupCongr (finCongr (by omega : 2 * N + 1 + 1 = 2 * (N + 1))))
    (MulEquiv.refl _)

theorem Q_degree_image (n : ℕ) (hn : 1 ≤ n) :
    degreeModelEquiv n hn '' @degreeCone (degree n) (degreeNeZero n hn) (degree_odd n hn) = Q n hn := by
  rw [degreeCone, Set.image_image]
  rfl

theorem T_degree_image (n : ℕ) (hn : 1 ≤ n) :
    degreeModelEquiv n hn '' @degreeFamily (degree n) (degreeNeZero n hn) (degree_odd n hn) =
      (T n hn : Set (G n)) := by
  rw [T_coe, Y_eq_sourceFamily, degreeFamily, Set.image_image]
  rfl

theorem Q_reindexed (n : ℕ) (hn : 1 ≤ n) (d : ℕ) [NeZero d] (hd : Odd d)
    (he : d = degree n) (hr : d + 1 = 2 * n) :
    (MulEquiv.prodCongr (FreeGroup.freeGroupCongr (finCongr hr)) (MulEquiv.refl (Multiplicative ℤ))) ''
      degreeCone d hd = Q n hn := by
  subst d
  exact Q_degree_image n hn

theorem T_reindexed (n : ℕ) (hn : 1 ≤ n) (d : ℕ) [NeZero d] (hd : Odd d)
    (he : d = degree n) (hr : d + 1 = 2 * n) :
    (MulEquiv.prodCongr (FreeGroup.freeGroupCongr (finCongr hr)) (MulEquiv.refl (Multiplicative ℤ))) ''
      degreeFamily d hd = (T n hn : Set (G n)) := by
  subst d
  exact T_degree_image n hn

theorem Q_successor (N : ℕ) (hn : 1 ≤ N + 1) :
    successorModelEquiv N '' degreeCone (2 * N + 1) (upperOdd N) = Q (N + 1) hn :=
  Q_reindexed (N + 1) hn (2 * N + 1) (upperOdd N) (degree_succ N).symm _

theorem T_successor (N : ℕ) (hn : 1 ≤ N + 1) :
    successorModelEquiv N '' degreeFamily (2 * N + 1) (upperOdd N) =
      (T (N + 1) hn : Set (G (N + 1))) :=
  T_reindexed (N + 1) hn (2 * N + 1) (upperOdd N) (degree_succ N).symm _

/-- The prescribed candidate. At n=1 it is the established four; at n≥2
it is the exact physical seed table, with the same free labels. -/
noncomputable def S : (n : ℕ) → Finset (G n)
  | 0 => ∅
  | 1 => baseSeed
  | N + 2 => by
      classical
      exact (upperSeed (N + 1)).image (successorModelEquiv (N + 1))

@[simp] theorem S_one : S 1 = F2ZPositiveCone.S := rfl

theorem S_successor_successor (N : ℕ) :
    (S (N + 2) : Set (G (N + 2))) =
      successorModelEquiv (N + 1) '' (upperSeed (N + 1) : Set (DegreeGroup (2 * (N + 1) + 1))) := by
  classical
  exact Finset.coe_image

theorem S_card (n : ℕ) (hn : 1 ≤ n) : (S n).card = 2 * n + 2 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => exact baseSeed_card
    | succ N =>
      change ((upperSeed (N + 1)).image (successorModelEquiv (N + 1))).card = _
      rw [Finset.card_image_of_injective _ (successorModelEquiv (N + 1)).injective,
        upperSeed_card (N + 1) (by omega)]
      omega

theorem T_one (hn : 1 ≤ 1) : T 1 hn = F2ZPositiveCone.T := by
  apply Finset.coe_injective
  rw [← T_degree_image]
  have he : (degreeModelEquiv 1 hn : DegreeGroup 1 → G 1) = id := by
    funext g
    exact degreeModelEquiv_one hn g
  rw [he]
  change (id : DegreeGroup 1 → DegreeGroup 1) '' degreeFamily 1 (degree_odd 1 hn) = _
  rw [Set.image_id]
  exact degreeFamily_one (degree_odd 1 hn)

theorem S_subset_T (n : ℕ) (hn : 1 ≤ n) : (S n : Set (G n)) ⊆ (T n hn : Set (G n)) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [T_one, S_one]
      exact F2ZPositiveCone.S_subset_T
    | succ N =>
      rw [S_successor_successor, ← T_successor (N + 1) hn]
      exact Set.image_mono (upperSeed_subset_family (N + 1))

theorem S_subset_Q (n : ℕ) (hn : 1 ≤ n) : (S n : Set (G n)) ⊆ Q n hn :=
  (S_subset_T n hn).trans (T_subset_Q n hn)

theorem posGen_S (n : ℕ) (hn : 1 ≤ n) : PosGen (S n : Set (G n)) = Q n hn := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => rw [S_one, Q_one]; exact F2ZPositiveCone.PosGen_S_eq_P
    | succ N =>
      rw [S_successor_successor]
      change PosGen ((successorModelEquiv (N + 1)).toMonoidHom '' (upperSeed (N + 1) : Set _)) = _
      rw [F2ZPositiveCone.posGen_image, posGen_upperSeed (N + 1) (by omega)]
      exact Q_successor (N + 1) hn

/-- Every generator of the full table has a nonempty ordered S-product. -/
theorem T_nonempty_decomposition (n : ℕ) (hn : 1 ≤ n) (g : G n) (hg : g ∈ T n hn) :
    ∃ L : List (G n), L ≠ [] ∧ (∀ a ∈ L, a ∈ S n) ∧ L.prod = g := by
  have h : g ∈ PosGen (S n : Set (G n)) := by
    rw [posGen_S]
    exact T_subset_Q n hn hg
  exact h

/-- Explicit finite table labels, physical for n≥2 and the original seven at n=1. -/
abbrev TableLabel : ℕ → Type
  | 0 => Fin 0
  | 1 => Fin 7
  | N + 2 => Upper.Node (N + 1)

noncomputable def tableValue : (n : ℕ) → TableLabel n → G n
  | 0, i => Fin.elim0 i
  | 1, i => baseTable i
  | N + 2, i => successorModelEquiv (N + 1) (upperValue (N + 1) i)

/-- Computable label products, independent of the noncomputable source isomorphism. -/
def certificateLabels : (n : ℕ) → TableLabel n → List (TableLabel n)
  | 0, i => Fin.elim0 i
  | 1, i => ![[0], [0, 2], [2], [2, 4, 6], [4], [4, 0], [6]] i
  | N + 2, i => upperCertificate (N + 1) i

theorem tableValue_range (n : ℕ) (hn : 1 ≤ n) :
    Set.range (tableValue n) = (T n hn : Set (G n)) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [T_one]
      change Set.range baseTable = _
      ext g
      simp [baseTable, F2ZPositiveCone.T, or_comm, or_left_comm]
    | succ N =>
      change Set.range (fun i => successorModelEquiv (N + 1) (upperValue (N + 1) i)) = _
      rw [Set.range_comp', upperValue_range, T_successor]

theorem certificateLabels_spec (n : ℕ) (hn : 1 ≤ n) (i : TableLabel n) :
    certificateLabels n i ≠ [] ∧
      (∀ a ∈ certificateLabels n i, tableValue n a ∈ S n) ∧
      ((certificateLabels n i).map (tableValue n)).prod = tableValue n i := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      have he : (certificateLabels 1 i).map (tableValue 1) = baseCertificate i := by
        fin_cases i <;> rfl
      have h := baseCertificate_spec i
      refine ⟨?_, ?_, ?_⟩
      · intro hz
        rw [← he, hz, List.map_nil] at h
        exact h.1 rfl
      · intro a ha
        apply h.2.1
        rw [← he]
        exact List.mem_map.mpr ⟨a, ha, rfl⟩
      · simpa only [he, tableValue] using h.2.2
    | succ N =>
      have h := upperCertificate_spec (N + 1) (by omega) i
      refine ⟨h.1, ?_, ?_⟩
      · intro a ha
        change successorModelEquiv (N + 1) (upperValue (N + 1) a) ∈
          (upperSeed (N + 1)).image (successorModelEquiv (N + 1))
        apply Finset.mem_image.mpr
        refine ⟨upperValue (N + 1) a, ?_, rfl⟩
        exact Finset.mem_image.mpr ⟨a, h.2.1 a ha, rfl⟩
      · change ((upperCertificate (N + 1) i).map
          (fun a => successorModelEquiv (N + 1) (upperValue (N + 1) a))).prod = _
        simpa only [map_list_prod, List.map_map, Function.comp_def, tableValue] using
          congrArg (successorModelEquiv (N + 1)) h.2.2

/-- The source-specific exact minimum: the displayed S attains the global
minimum over arbitrary finite generators, with no hypothesis beyond n≥1. -/
theorem source_exact_minimum (n : ℕ) (hn : 1 ≤ n) :
    (S n).card = 2 * n + 2 ∧
    (S n : Set (G n)) ⊆ Q n hn ∧
    PosGen (S n : Set (G n)) = Q n hn ∧
    (∀ A : Finset (G n), PosGen (A : Set (G n)) = Q n hn → 2 * n + 2 ≤ A.card) ∧
    (∀ A : Set (G n), PosGen A = Q n hn →
      ∃ F : Finset (G n), (F : Set (G n)) ⊆ A ∧ F.card = 2 * n + 2) :=
  ⟨S_card n hn, S_subset_Q n hn, posGen_S n hn,
    source_min_card n hn, source_finite_subset n hn⟩

alias exact_minimum := source_exact_minimum

end F2nZPositiveCone
