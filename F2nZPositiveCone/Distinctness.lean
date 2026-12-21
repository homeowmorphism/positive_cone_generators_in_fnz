module

public import F2nZPositiveCone.Source
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-! Infinite integer linear permutations separate the actual source Schreier
entries. They are used only to prove inequality, never to infer source equality. -/
namespace F2nZPositiveCone

open F2ZPositiveCone (H B)
open F2ZPositiveCone.Source
open scoped Pointwise

/-- The source a matrix, acting on integer column vectors. -/
def separatorA : Equiv.Perm (ℤ × ℤ) where
  toFun v := (-v.2, v.1 + v.2)
  invFun v := (v.1 + v.2, -v.1)
  left_inv v := by ext <;> dsimp <;> omega
  right_inv v := by ext <;> dsimp <;> omega

/-- Integer shear; the source b matrix is the shear with parameter one. -/
def integerShear (p : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun v := (v.1, v.2 - p * v.1)
  invFun v := (v.1, v.2 + p * v.1)
  left_inv v := by
    apply Prod.ext
    · rfl
    · dsimp
      ring
  right_inv v := by
    apply Prod.ext
    · rfl
    · dsimp
      ring

@[simp] theorem integerShear_apply (p : ℤ) (u v : ℤ) :
    integerShear p (u, v) = (u, v - p * u) := rfl

theorem integerShear_add (p q : ℤ) :
    integerShear (p + q) = integerShear p * integerShear q := by
  apply Equiv.ext
  intro v
  apply Prod.ext
  · rfl
  · change v.2 - (p + q) * v.1 = v.2 - q * v.1 - p * v.1
    ring

def integerShearHom : Multiplicative ℤ →* Equiv.Perm (ℤ × ℤ) where
  toFun p := integerShear p.toAdd
  map_one' := by ext v <;> simp [integerShear]
  map_mul' p q := integerShear_add p.toAdd q.toAdd

theorem integerShear_zpow (p : ℤ) : integerShear 1 ^ p = integerShear p := by
  have h := (map_zpow integerShearHom (Multiplicative.ofAdd 1) p).symm
  simpa [integerShearHom] using h

def separatorLetters : GammaLetter → Equiv.Perm (ℤ × ℤ)
  | .a => separatorA
  | .b => integerShear 1

theorem separator_relator (r : FreeGroup GammaLetter) (hr : r ∈ gammaRelations) :
    FreeGroup.lift separatorLetters r = 1 := by
  have he : r = gammaRelator := by simpa [gammaRelations] using hr
  subst r
  simp only [gammaRelator, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
  apply mul_inv_eq_one.mpr
  change integerShear 1 * separatorA ^ 2 * integerShear 1 = separatorA
  ext v <;> simp [pow_two, Equiv.Perm.mul_apply, separatorA, integerShear]

/-- A homomorphism from the genuine presentation, with its relator checked. -/
def sourceSeparator : Gamma2 →* Equiv.Perm (ℤ × ℤ) :=
  PresentedGroup.toGroup separator_relator

@[simp] theorem sourceSeparator_a : sourceSeparator aGamma = separatorA :=
  PresentedGroup.toGroup.of _

@[simp] theorem sourceSeparator_b : sourceSeparator bGamma = integerShear 1 :=
  PresentedGroup.toGroup.of _

theorem sourceSeparator_b_zpow (p : ℤ) (u v : ℤ) :
    sourceSeparator (bGamma ^ p) (u, v) = (u, v - p * u) := by
  rw [map_zpow, sourceSeparator_b, integerShear_zpow]
  rfl

theorem sourceSeparator_b_pow (p : ℕ) (u v : ℤ) :
    sourceSeparator (bGamma ^ p) (u, v) = (u, v - (p : ℤ) * u) := by
  simpa only [zpow_natCast] using sourceSeparator_b_zpow (p : ℤ) u v

theorem sourceSeparator_sandwich (p q u v : ℤ) :
    sourceSeparator (bGamma ^ p * aGamma * bGamma ^ q) (u, v) =
      (q * u - v, u + v - q * u - p * (q * u - v)) := by
  simp only [map_mul, Equiv.Perm.mul_apply, sourceSeparator_b_zpow,
    sourceSeparator_a]
  change sourceSeparator (bGamma ^ p) (-(v - q * u), u + (v - q * u)) = _
  rw [sourceSeparator_b_zpow]
  congr 1 <;> ring

@[simp] theorem sourceSeparator_sandwich_zero_one (p q : ℤ) :
    sourceSeparator (bGamma ^ p * aGamma * bGamma ^ q) (0, 1) = (-1, p + 1) := by
  rw [sourceSeparator_sandwich]
  simp [add_comm]

@[simp] theorem sourceSeparator_sandwich_one_zero (p q : ℤ) :
    sourceSeparator (bGamma ^ p * aGamma * bGamma ^ q) (1, 0) = (q, 1 - q - p * q) := by
  rw [sourceSeparator_sandwich]
  simp

variable (d : ℕ) [NeZero d]

/-- The right exponent depends on the representative; the left exponent
6k-s already distinguishes all six-column labels. -/
theorem sourceEntry_sandwich_exists (hd : Odd d) (k : Fin d) (s : Fin 6) :
    ∃ q : ℤ, (((sourceEntry d hd k s : sourceSubgroup d) : H) : Gamma2) =
      bGamma ^ (6 * (k.val : ℤ) - s.val) * aGamma * bGamma ^ q := by
  obtain ⟨k', hk'⟩ := rightRep_mem (powerTransversal_complement d hd)
    (B ^ k.val * gammaA s)
  refine ⟨(((s.val + 2) % 6 : ℕ) : ℤ) - 6 * (k'.val : ℤ), ?_⟩
  change (((B ^ k.val * gammaA s *
    (rightRep (powerTransversal_complement d hd) (B ^ k.val * gammaA s))⁻¹ : H) :
      Gamma2)) = _
  rw [← hk', B_A_sandwich]

theorem sourceEntry_separator_zero_one (hd : Odd d) (k : Fin d) (s : Fin 6) :
    sourceSeparator (((sourceEntry d hd k s : sourceSubgroup d) : H) : Gamma2) (0, 1) =
      (-1, 6 * (k.val : ℤ) - s.val + 1) := by
  obtain ⟨q, hq⟩ := sourceEntry_sandwich_exists d hd k s
  rw [hq, sourceSeparator_sandwich_zero_one]

theorem sourceEntry_ne_one (hd : Odd d) (k : Fin d) (s : Fin 6) :
    sourceEntry d hd k s ≠ 1 := by
  intro h
  have he := sourceEntry_separator_zero_one d hd k s
  rw [h] at he
  have hx := congrArg Prod.fst he
  norm_num at hx

theorem sourceEntry_injective (hd : Odd d) :
    Function.Injective (fun p : Fin d × Fin 6 => sourceEntry d hd p.1 p.2) := by
  rintro ⟨k, s⟩ ⟨l, t⟩ h
  have he := congrArg (fun h : sourceSubgroup d =>
    (sourceSeparator ((h : H) : Gamma2) (0, 1)).2) h
  simp only [sourceEntry_separator_zero_one] at he
  have hs := s.isLt
  have ht := t.isLt
  have hk : k.val = l.val := by omega
  have hst : s.val = t.val := by omega
  exact Prod.ext (Fin.ext hk) (Fin.ext hst)

theorem sourceWrap_separator (u v : ℤ) :
    sourceSeparator (((sourceWrap d : sourceSubgroup d) : H) : Gamma2) (u, v) =
      (u, v - 6 * (d : ℤ) * u) := by
  change sourceSeparator ((bGamma ^ 6) ^ d) (u, v) = _
  rw [← pow_mul, sourceSeparator_b_pow]
  simp [Nat.cast_mul, mul_assoc]

theorem sourceWrap_ne_one : sourceWrap d ≠ 1 := by
  intro h
  have he := sourceWrap_separator d 1 0
  rw [h] at he
  have hy := congrArg Prod.snd he
  have hd := NeZero.ne d
  norm_num at hy
  omega

theorem sourceEntry_ne_wrap (hd : Odd d) (k : Fin d) (s : Fin 6) :
    sourceEntry d hd k s ≠ sourceWrap d := by
  intro h
  have he := sourceEntry_separator_zero_one d hd k s
  rw [h, sourceWrap_separator] at he
  have hx := congrArg Prod.fst he
  norm_num at hx

/-- The complete nonidentity table labels: six columns, then one wrap. -/
noncomputable def sourceLabel (hd : Odd d) : (Fin d × Fin 6) ⊕ Unit → sourceSubgroup d
  | Sum.inl (k, s) => sourceEntry d hd k s
  | Sum.inr _ => sourceWrap d

theorem sourceLabel_injective (hd : Odd d) : Function.Injective (sourceLabel d hd) := by
  intro p q hpq
  cases p with
  | inl p =>
    cases q with
    | inl q => exact congrArg Sum.inl (sourceEntry_injective d hd hpq)
    | inr q => exact (sourceEntry_ne_wrap d hd p.1 p.2 hpq).elim
  | inr p =>
    cases q with
    | inl q => exact (sourceEntry_ne_wrap d hd q.1 q.2 hpq.symm).elim
    | inr q => cases p; cases q; rfl

theorem sourceLabel_ne_one (hd : Odd d) (p : (Fin d × Fin 6) ⊕ Unit) :
    sourceLabel d hd p ≠ 1 := by
  cases p with
  | inl p => exact sourceEntry_ne_one d hd p.1 p.2
  | inr _ => exact sourceWrap_ne_one d

theorem sourceLabel_range (hd : Odd d) : Set.range (sourceLabel d hd) = sourceFamily d hd := by
  ext h
  constructor
  · rintro ⟨p, rfl⟩
    cases p with
    | inl p => exact sourceEntry_mem_family d hd p.1 p.2
    | inr _ => exact sourceWrap_mem_family d hd
  · rintro (⟨p, rfl⟩ | rfl)
    · exact ⟨Sum.inl p, rfl⟩
    · exact ⟨Sum.inr (), rfl⟩

noncomputable def sourceFamilyFinset (hd : Odd d) : Finset (sourceSubgroup d) := by
  classical
  exact Finset.univ.image (sourceLabel d hd)

theorem sourceFamilyFinset_coe (hd : Odd d) :
    (sourceFamilyFinset d hd : Set (sourceSubgroup d)) = sourceFamily d hd := by
  classical
  simpa [sourceFamilyFinset] using sourceLabel_range d hd

theorem sourceFamilyFinset_card (hd : Odd d) : (sourceFamilyFinset d hd).card = 6 * d + 1 := by
  classical
  rw [sourceFamilyFinset, Finset.card_image_of_injective _ (sourceLabel_injective d hd)]
  simp [mul_comm]

/-- The complete seven-column table, including its identity B entries. -/
noncomputable def sourceFullTable (hd : Odd d) (k : Fin d) (s : Fin 7) :
    sourceSubgroup d :=
  if hs : s.val < 6 then sourceEntry d hd k ⟨s.val, hs⟩
  else schreierDelta (powerTransversal_complement d hd) (B ^ k.val) B

theorem sourceB_schreier_eq_one_iff (hd : Odd d) (k : Fin d) :
    schreierDelta (powerTransversal_complement d hd) (B ^ k.val) B = 1 ↔
      k.val + 1 < d := by
  by_cases hk : k.val + 1 < d
  · simp [B_schreier_before d hd k hk, hk]
  · have he : k.val + 1 = d := by have := k.isLt; omega
    rw [B_schreier_wrap d hd k he]
    simp [sourceWrap_ne_one d, hk]

theorem sourceFullTable_eq_one_iff (hd : Odd d) (k : Fin d) (s : Fin 7) :
    sourceFullTable d hd k s = 1 ↔ s.val = 6 ∧ k.val + 1 < d := by
  unfold sourceFullTable
  split_ifs with hs
  · constructor
    · intro h
      exact (sourceEntry_ne_one d hd k ⟨s.val, hs⟩ h).elim
    · rintro ⟨h, _⟩
      omega
  · have hs6 : s.val = 6 := by have := s.isLt; omega
    simpa [hs6] using sourceB_schreier_eq_one_iff d hd k

noncomputable def sourceBIdentityRows (hd : Odd d) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter (fun k =>
    schreierDelta (powerTransversal_complement d hd) (B ^ k.val) B = 1)

theorem sourceBIdentityRows_card (hd : Odd d) : (sourceBIdentityRows d hd).card = d - 1 := by
  classical
  let last : Fin d := ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) (by decide)⟩
  have hlast : last.val + 1 = d := by
    dsimp [last]
    have := Nat.pos_of_ne_zero (NeZero.ne d)
    omega
  have he : sourceBIdentityRows d hd = Finset.univ.erase last := by
    ext k
    simp only [sourceBIdentityRows, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · intro hk hke
      have hbefore := (sourceB_schreier_eq_one_iff d hd k).mp hk
      have hv : k.val = last.val := congrArg Fin.val hke
      omega
    · intro hk
      apply (sourceB_schreier_eq_one_iff d hd k).mpr
      have hv : k.val ≠ last.val := fun h => hk (Fin.ext h)
      have := k.isLt
      omega
  rw [he, Finset.card_erase_of_mem (Finset.mem_univ last)]
  simp

noncomputable def sourceIdentityEntries (hd : Odd d) : Finset (Fin d × Fin 7) := by
  classical
  exact Finset.univ.filter (fun p => sourceFullTable d hd p.1 p.2 = 1)

/-- Exactly d-1 entries of the full seven-column table are identity. -/
theorem sourceIdentityEntries_card (hd : Odd d) :
    (sourceIdentityEntries d hd).card = d - 1 := by
  classical
  have he : sourceIdentityEntries d hd = (sourceBIdentityRows d hd) ×ˢ {(6 : Fin 7)} := by
    ext ⟨k, s⟩
    simp only [sourceIdentityEntries, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Finset.mem_singleton, sourceBIdentityRows,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hh := (sourceFullTable_eq_one_iff d hd k s).mp h
      exact ⟨(sourceB_schreier_eq_one_iff d hd k).mpr hh.2, Fin.ext hh.1⟩
    · rintro ⟨hk, hs⟩
      apply (sourceFullTable_eq_one_iff d hd k s).mpr
      exact ⟨congrArg Fin.val hs, (sourceB_schreier_eq_one_iff d hd k).mp hk⟩
  rw [he, Finset.card_product, sourceBIdentityRows_card]
  simp

/-- The family used in source generation is exactly the nonidentity part
of the complete table; its definition did not discard or identify labels. -/
theorem sourceFamily_eq_nonidentity_table (hd : Odd d) :
    sourceFamily d hd = {h | h ≠ 1 ∧ ∃ k : Fin d, ∃ s : Fin 7,
      sourceFullTable d hd k s = h} := by
  apply Set.Subset.antisymm
  · rintro h (⟨⟨k, s⟩, rfl⟩ | rfl)
    · refine ⟨sourceEntry_ne_one d hd k s, k, s.castSucc, ?_⟩
      simp [sourceFullTable, s.isLt]
    · let last : Fin d := ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) (by decide)⟩
      have hlast : last.val + 1 = d := by
        dsimp [last]
        have := Nat.pos_of_ne_zero (NeZero.ne d)
        omega
      refine ⟨sourceWrap_ne_one d, last, 6, ?_⟩
      simp [sourceFullTable, B_schreier_wrap d hd last hlast]
  · rintro h ⟨hne, k, s, he⟩
    unfold sourceFullTable at he
    split_ifs at he with hs
    · rw [← he]
      exact sourceEntry_mem_family d hd k ⟨s.val, hs⟩
    · by_cases hk : k.val + 1 < d
      · rw [B_schreier_before d hd k hk] at he
        exact (hne he.symm).elim
      · rw [B_schreier_wrap d hd k (by have := k.isLt; omega)] at he
        rw [← he]
        exact sourceWrap_mem_family d hd

end F2nZPositiveCone
