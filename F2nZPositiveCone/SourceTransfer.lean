module

public import F2nZPositiveCone.SourcePositive
public import F2nZPositiveCone.Transfer
public import F2nZPositiveCone.PositiveLattice
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! The transfer zero relation and group generation for the actual source
stabilizer. All abelian targets are generic here; marked integer coordinates
are a later specialization. No positive-cone trichotomy is used. -/
namespace F2nZPositiveCone

open F2ZPositiveCone (H B Z PosGen)
open F2ZPositiveCone.Source
open scoped BigOperators Pointwise

variable (d : ℕ) [NeZero d]

/-- The prescribed power representatives, with their exact finite indexing. -/
noncomputable def powerRepresentativeEquiv (hd : Odd d) : Fin d ≃ powerTransversal d :=
  Equiv.ofBijective (fun k => ⟨B ^ k.val, ⟨k, rfl⟩⟩) (by
    constructor
    · intro i j hij
      apply (doubling_fin_bijective d hd).injective
      have h := congrArg (fun t : powerTransversal d =>
        modularRightAction d 0 (markedProjection t.val)) hij
      simpa only [B_power_state] using h
    · rintro ⟨t, ⟨i, rfl⟩⟩
      exact ⟨i, rfl⟩)

/-- Transfer over the actual finite power transversal. -/
noncomputable def sourceTransfer {A : Type*} [CommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* A) : H →* A := by
  letI : Fintype (powerTransversal d) := Fintype.ofEquiv (Fin d)
    (powerRepresentativeEquiv d hd)
  exact rightTransfer (powerTransversal_complement d hd) q

theorem sourceTransfer_apply {A : Type*} [CommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* A) (h : H) :
    sourceTransfer d hd q h = ∏ k : Fin d,
      q (schreierDelta (powerTransversal_complement d hd) (B ^ k.val) h) := by
  let : Fintype (powerTransversal d) := Fintype.ofEquiv (Fin d)
    (powerRepresentativeEquiv d hd)
  change (∏ t : powerTransversal d, q (rightCocycle _ t h)) = _
  exact (Fintype.prod_equiv (powerRepresentativeEquiv d hd)
    (fun k => q (schreierDelta _ (B ^ k.val) h))
    (fun t => q (rightCocycle _ t h)) (fun _ => rfl)).symm

theorem sourceTransfer_A {A : Type*} [CommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* A) (s : Fin 6) :
    sourceTransfer d hd q (gammaA s) = ∏ k : Fin d, q (sourceEntry d hd k s) :=
  sourceTransfer_apply d hd q (gammaA s)

theorem sourceTransfer_B {A : Type*} [CommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* A) :
    sourceTransfer d hd q B = q (sourceWrap d) := by
  classical
  rw [sourceTransfer_apply]
  let last : Fin d := ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) (by decide)⟩
  have hlast : last.val + 1 = d := by
    dsimp [last]
    have := Nat.pos_of_ne_zero (NeZero.ne d)
    omega
  have hf (k : Fin d) :
      q (schreierDelta (powerTransversal_complement d hd) (B ^ k.val) B) =
        if k = last then q (sourceWrap d) else 1 := by
    by_cases hk : k = last
    · subst k
      rw [B_schreier_wrap d hd last hlast]
      simp
    · have hbefore : k.val + 1 < d := by
        have hneq : k.val ≠ last.val := fun h => hk (Fin.ext h)
        have := k.isLt
        omega
      rw [B_schreier_before d hd k hbefore]
      simp [hk]
  simp_rw [hf]
  simp

/-- The central marked source element lies in every cover stabilizer. -/
def sourceCentral : sourceSubgroup d := ⟨Z, by
  rw [mem_sourceSubgroup]
  have hz : markedProjection Z = 1 := by
    change (F2ZPositiveCone.psi Z).1 = 1
    rw [F2ZPositiveCone.psi_Z]
    rfl
  rw [hz, modularRightAction_one]⟩

theorem sourceCentral_schreier (hd : Odd d) (k : Fin d) :
    schreierDelta (powerTransversal_complement d hd) (B ^ k.val) Z =
      sourceCentral d := by
  have hc : Commute Z (B ^ k.val) := gammaZ_commute _
  have he : B ^ k.val * Z * (B ^ k.val)⁻¹ = Z := by
    rw [← hc.eq]
    simp [mul_assoc]
  have hrep : rightRep (powerTransversal_complement d hd) (B ^ k.val * Z) =
      B ^ k.val :=
    rightRep_eq_of_mem _ ⟨k, rfl⟩ (by rw [he]; exact (sourceCentral d).property)
  apply Subtype.ext
  change B ^ k.val * Z *
    (rightRep (powerTransversal_complement d hd) (B ^ k.val * Z))⁻¹ = Z
  rw [hrep, he]

theorem sourceTransfer_Z {A : Type*} [CommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* A) :
    sourceTransfer d hd q Z = q (sourceCentral d) ^ d := by
  rw [sourceTransfer_apply]
  calc
    _ = ∏ _k : Fin d, q (sourceCentral d) := by
      apply Finset.prod_congr rfl
      intro k _
      exact congrArg q (sourceCentral_schreier d hd k)
    _ = _ := by simp

/-- The exact four-source positive product is a commutator in H. -/
theorem base_four_product_commutator :
    gammaA 0 * gammaA 2 * gammaA 4 * gammaC =
      gammaY0⁻¹ * gammaX⁻¹ * gammaY0 * gammaX := by
  rw [← gammaZ_word]
  apply H_marked_product_equiv.injective
  simp only [map_mul, map_inv, H_marked_product_equiv_X,
    H_marked_product_equiv_Y, H_marked_product_equiv_Z, psi_C]
  apply Prod.ext <;> simp [productX, productY, productZ]

/-- The full indexed positive zero relation. Multiplicity is retained at
all d representatives, and the wrap occurs exactly once. -/
theorem sourceTransfer_zero_product {A : Type*} [CommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* A) :
    (∏ k : Fin d, q (sourceEntry d hd k 0) * q (sourceEntry d hd k 2) *
      q (sourceEntry d hd k 4)) * q (sourceWrap d) = 1 := by
  have h := congrArg (sourceTransfer d hd q) base_four_product_commutator
  change sourceTransfer d hd q (gammaA 0 * gammaA 2 * gammaA 4 * B) = _ at h
  simp only [map_mul, map_inv, sourceTransfer_A, sourceTransfer_B] at h
  have hc : (sourceTransfer d hd q) gammaY0⁻¹ *
      (sourceTransfer d hd q) gammaX⁻¹ * (sourceTransfer d hd q) gammaY0 *
      (sourceTransfer d hd q) gammaX = 1 := by
    simp [map_inv, mul_comm]
  simp only [map_inv] at hc
  rw [hc] at h
  simpa only [Finset.prod_mul_distrib] using h

/-- In any abelian quotient of the subgroup, the wrap has the negative
of d times the central image (written multiplicatively). -/
theorem sourceWrap_abelian_image {A : Type*} [CommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* A) :
    q (sourceWrap d) = (q (sourceCentral d) ^ d)⁻¹ := by
  have h := congrArg (sourceTransfer d hd q) base_four_product_commutator
  rw [← gammaZ_word] at h
  change sourceTransfer d hd q (Z * B) = _ at h
  simp only [map_mul, map_inv, sourceTransfer_Z, sourceTransfer_B] at h
  have hc : (sourceTransfer d hd q) gammaY0⁻¹ *
      (sourceTransfer d hd q) gammaX⁻¹ * (sourceTransfer d hd q) gammaY0 *
      (sourceTransfer d hd q) gammaX = 1 := by
    simp [map_inv, mul_comm]
  simp only [map_inv] at hc
  rw [hc] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

/-- The transfer zero relation in literal additive notation. -/
theorem sourceTransfer_zero_sum {A : Type*} [AddCommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* Multiplicative A) :
    (Finset.univ.sum (fun k : Fin d =>
      (Multiplicative.toAdd (q (sourceEntry d hd k 0)) +
       Multiplicative.toAdd (q (sourceEntry d hd k 2))) +
      Multiplicative.toAdd (q (sourceEntry d hd k 4)))) +
      Multiplicative.toAdd (q (sourceWrap d)) = 0 := by
  have h := congrArg Multiplicative.toAdd (sourceTransfer_zero_product d hd q)
  simpa only [toAdd_mul, toAdd_prod,
    toAdd_one] using h

/-- The wrap image is the negative of d times the unchanged central image. -/
theorem sourceWrap_additive_image {A : Type*} [AddCommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* Multiplicative A) :
    Multiplicative.toAdd (q (sourceWrap d)) =
      -(d • Multiplicative.toAdd (q (sourceCentral d))) := by
  have h := congrArg Multiplicative.toAdd (sourceWrap_abelian_image d hd q)
  simpa only [toAdd_inv, toAdd_pow] using h

/-- Four actual source elements; defined independently of any cover. -/
def baseFour : Set H := {gammaA 0, gammaA 2, gammaA 4, gammaC}

theorem baseFour_group_generation : Subgroup.closure baseFour = ⊤ := by
  have h0 : gammaA 0 ∈ Subgroup.closure baseFour :=
    Subgroup.subset_closure (by simp [baseFour])
  have h2 : gammaA 2 ∈ Subgroup.closure baseFour :=
    Subgroup.subset_closure (by simp [baseFour])
  have h4 : gammaA 4 ∈ Subgroup.closure baseFour :=
    Subgroup.subset_closure (by simp [baseFour])
  have hB : gammaC ∈ Subgroup.closure baseFour :=
    Subgroup.subset_closure (by simp [baseFour])
  apply top_unique
  rw [← gammaH_generators]
  apply (Subgroup.closure_le _).mpr
  rintro h (⟨s, rfl⟩ | hh)
  · fin_cases s
    · exact h0
    · change gammaA 1 ∈ Subgroup.closure baseFour
      rw [gammaA_one_relation]
      exact Subgroup.mul_mem _ h0 h2
    · exact h2
    · change gammaA 3 ∈ Subgroup.closure baseFour
      rw [gammaA_three_relation]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h2 h4) hB
    · exact h4
    · change gammaA 5 ∈ Subgroup.closure baseFour
      rw [gammaA_five_relation]
      exact Subgroup.mul_mem _ h4 h0
  · have he : h = gammaC := hh
    simpa [he] using hB

/-- The 3d+1 lifted positive entries, listed by their three columns and
then the wrap. This ordering retains every indexed multiplicity. -/
noncomputable def sourceEvenList (hd : Odd d) : List (sourceSubgroup d) :=
  List.ofFn (fun k : Fin d => sourceEntry d hd k 0) ++
  List.ofFn (fun k : Fin d => sourceEntry d hd k 2) ++
  List.ofFn (fun k : Fin d => sourceEntry d hd k 4) ++ [sourceWrap d]

theorem sourceEvenList_length (hd : Odd d) : (sourceEvenList d hd).length = 3 * d + 1 := by
  simp [sourceEvenList]
  omega

theorem sourceEvenList_nonempty (hd : Odd d) : sourceEvenList d hd ≠ [] := by
  simp [sourceEvenList]

theorem sourceEvenList_mem (hd : Odd d) (h : sourceSubgroup d) :
    h ∈ sourceEvenList d hd ↔
      (∃ k, sourceEntry d hd k 0 = h) ∨
      (∃ k, sourceEntry d hd k 2 = h) ∨
      (∃ k, sourceEntry d hd k 4 = h) ∨ h = sourceWrap d := by
  simp [sourceEvenList]

theorem sourceEvenList_zero_product {A : Type*} [CommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* A) :
    ((sourceEvenList d hd).map q).prod = 1 := by
  simpa only [sourceEvenList, List.map_append, List.prod_append, List.map_ofFn,
    List.prod_ofFn, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Function.comp_apply, Finset.prod_mul_distrib] using sourceTransfer_zero_product d hd q

/-- Ordinary group Schreier rewriting proves generation of the entire
subgroup by the lifted four-family list, without trichotomy. -/
theorem sourceEvenList_group_generation (hd : Odd d) :
    Subgroup.closure {h | h ∈ sourceEvenList d hd} = ⊤ := by
  have hgen := Subgroup.closure_mul_image_eq_top (powerTransversal_complement d hd)
    (powerTransversal_one d) baseFour_group_generation
  apply top_unique
  rw [← hgen]
  apply (Subgroup.closure_le _).mpr
  rintro h ⟨g, ⟨t, ht, v, hv, rfl⟩, rfl⟩
  rcases ht with ⟨k, rfl⟩
  change schreierDelta (powerTransversal_complement d hd) (B ^ k.val) v ∈ _
  simp only [baseFour, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact Subgroup.subset_closure ((sourceEvenList_mem d hd _).mpr (Or.inl ⟨k, rfl⟩))
  · exact Subgroup.subset_closure ((sourceEvenList_mem d hd _).mpr
      (Or.inr (Or.inl ⟨k, rfl⟩)))
  · exact Subgroup.subset_closure ((sourceEvenList_mem d hd _).mpr
      (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))
  · change schreierDelta (powerTransversal_complement d hd) (B ^ k.val) B ∈ _
    by_cases hk : k.val + 1 < d
    · rw [B_schreier_before d hd k hk]
      exact Subgroup.one_mem _
    · have he : k.val + 1 = d := by have := k.isLt; omega
      rw [B_schreier_wrap d hd k he]
      exact Subgroup.subset_closure ((sourceEvenList_mem d hd _).mpr
        (Or.inr (Or.inr (Or.inr rfl))))

/-- The lifted list has full positive image in every surjective abelian
quotient. Specialization to the marked integer lattice requires its actual
surjective marked exponent map, not a rational-span hypothesis. -/
theorem sourceEvenList_full_abelian_image {A : Type*} [CommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* A) (hq : Function.Surjective q) :
    q '' PosGen {h | h ∈ sourceEvenList d hd} = Set.univ :=
  image_posGen_eq_univ_of_zero_product q (sourceEvenList d hd)
    (sourceEvenList_nonempty d hd) (sourceEvenList_zero_product d hd q)
    (sourceEvenList_group_generation d hd) hq

/-- Each entry of the lifted list is one of the actual positive Schreier entries. -/
theorem sourceEvenList_subset_family (hd : Odd d) :
    {h | h ∈ sourceEvenList d hd} ⊆ sourceFamily d hd := by
  intro h hh
  rcases (sourceEvenList_mem d hd h).mp hh with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · exact sourceEntry_mem_family d hd k 0
  · exact sourceEntry_mem_family d hd k 2
  · exact sourceEntry_mem_family d hd k 4
  · exact sourceWrap_mem_family d hd

private theorem even_schreier_mem (hd : Odd d) (t : H) (ht : t ∈ powerTransversal d)
    (s : Fin 6) (hs : s = 0 ∨ s = 2 ∨ s = 4) :
    schreierDelta (powerTransversal_complement d hd) t (gammaA s) ∈
      PosGen {h | h ∈ sourceEvenList d hd} := by
  obtain ⟨k, rfl⟩ := ht
  apply F2ZPositiveCone.subset_posGen
  apply (sourceEvenList_mem d hd _).mpr
  rcases hs with rfl | rfl | rfl
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr (Or.inl ⟨k, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))

private theorem even_B_schreier_weak (hd : Odd d) (t : H)
    (ht : t ∈ powerTransversal d) :
    schreierDelta (powerTransversal_complement d hd) t B = 1 ∨
      schreierDelta (powerTransversal_complement d hd) t B ∈
        PosGen {h | h ∈ sourceEvenList d hd} := by
  obtain ⟨k, rfl⟩ := ht
  by_cases hk : k.val + 1 < d
  · exact Or.inl (B_schreier_before d hd k hk)
  · right
    rw [B_schreier_wrap d hd k (by omega)]
    exact F2ZPositiveCone.subset_posGen
      ((sourceEvenList_mem d hd _).mpr (Or.inr (Or.inr (Or.inr rfl))))

/-- The three omitted columns are ordered products of the even columns
and an optional wrap. Every such expression keeps at least two entries. -/
theorem source_schreier_mem_even (hd : Odd d) (t : H) (ht : t ∈ powerTransversal d)
    (s : Fin 6) :
    schreierDelta (powerTransversal_complement d hd) t (gammaA s) ∈
      PosGen {h | h ∈ sourceEvenList d hd} := by
  fin_cases s
  · exact even_schreier_mem d hd t ht 0 (Or.inl rfl)
  · change schreierDelta _ t (gammaA 1) ∈ _
    rw [gammaA_one_relation, schreierDelta_mul]
    exact F2ZPositiveCone.posGen_mul
      (even_schreier_mem d hd t ht 0 (Or.inl rfl))
      (even_schreier_mem d hd _ (rightRep_mem _ _) 2 (Or.inr (Or.inl rfl)))
  · exact even_schreier_mem d hd t ht 2 (Or.inr (Or.inl rfl))
  · change schreierDelta _ t (gammaA 3) ∈ _
    rw [gammaA_three_relation, schreierDelta_mul]
    have he : schreierDelta (powerTransversal_complement d hd) t (gammaA 2 * gammaA 4) ∈
        PosGen {h | h ∈ sourceEvenList d hd} := by
      rw [schreierDelta_mul]
      exact F2ZPositiveCone.posGen_mul
        (even_schreier_mem d hd t ht 2 (Or.inr (Or.inl rfl)))
        (even_schreier_mem d hd _ (rightRep_mem _ _) 4 (Or.inr (Or.inr rfl)))
    rcases even_B_schreier_weak d hd _ (rightRep_mem _ _) with hb | hb
    · have hb' : schreierDelta (powerTransversal_complement d hd)
          (rightRep (powerTransversal_complement d hd) (t * (gammaA 2 * gammaA 4))) gammaC = 1 := hb
      rw [hb', mul_one]
      exact he
    · exact F2ZPositiveCone.posGen_mul he hb
  · exact even_schreier_mem d hd t ht 4 (Or.inr (Or.inr rfl))
  · change schreierDelta _ t (gammaA 5) ∈ _
    rw [gammaA_five_relation, schreierDelta_mul]
    exact F2ZPositiveCone.posGen_mul
      (even_schreier_mem d hd t ht 4 (Or.inr (Or.inr rfl)))
      (even_schreier_mem d hd _ (rightRep_mem _ _) 0 (Or.inl rfl))

/-- The lifted four-family list generates the exact source positive subset
with nonempty words, using structural source rewriting and ordered lifts. -/
theorem posGen_sourceEvenList_eq (hd : Odd d) :
    PosGen {h | h ∈ sourceEvenList d hd} = sourcePositive d := by
  rw [← posGen_sourceFamily_eq d hd]
  apply Set.Subset.antisymm
  · exact F2ZPositiveCone.posGen_mono (sourceEvenList_subset_family d hd)
  · apply F2ZPositiveCone.posGen_le
    rintro h (⟨⟨k, s⟩, rfl⟩ | rfl)
    · exact source_schreier_mem_even d hd (B ^ k.val) ⟨k, rfl⟩ s
    · exact F2ZPositiveCone.subset_posGen
        ((sourceEvenList_mem d hd _).mpr (Or.inr (Or.inr (Or.inr rfl))))

/-- Source positivity has full image in every surjective abelian quotient
of this actual subgroup. No cone trichotomy is assumed. -/
theorem sourcePositive_full_abelian_image {A : Type*} [CommGroup A]
    (hd : Odd d) (q : sourceSubgroup d →* A) (hq : Function.Surjective q) :
    q '' sourcePositive d = Set.univ := by
  rw [← posGen_sourceEvenList_eq d hd]
  exact sourceEvenList_full_abelian_image d hd q hq

end F2nZPositiveCone
