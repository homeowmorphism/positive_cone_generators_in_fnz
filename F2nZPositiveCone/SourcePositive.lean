module

public import F2nZPositiveCone.Source
public import Mathlib.Data.List.Basic

@[expose] public section

/-! Structural preservation of nonempty words in the second Schreier lift.
No identity-exclusion or positive-cone trichotomy is assumed. -/
namespace F2nZPositiveCone

open F2ZPositiveCone (H B PosGen subset_posGen posGen_mul)
open F2ZPositiveCone.Source

private theorem weak_mul {M : Type*} [Monoid M] {A : Set M} {x y : M}
    (hx : x = 1 ∨ x ∈ PosGen A) (hy : y = 1 ∨ y ∈ PosGen A) :
    x * y = 1 ∨ x * y ∈ PosGen A := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · simpa using (Or.inr hx : x = 1 ∨ x ∈ PosGen A)
  exact Or.inr (posGen_mul hx hy)

private theorem weak_mul_strong {M : Type*} [Monoid M] {A : Set M} {x y : M}
    (hx : x = 1 ∨ x ∈ PosGen A) (hy : y ∈ PosGen A) : x * y ∈ PosGen A := by
  rcases hx with rfl | hx
  · simpa using hy
  exact posGen_mul hx hy

private theorem strong_mul_weak {M : Type*} [Monoid M] {A : Set M} {x y : M}
    (hx : x ∈ PosGen A) (hy : y = 1 ∨ y ∈ PosGen A) : x * y ∈ PosGen A := by
  rcases hy with rfl | hy
  · simpa using hx
  exact posGen_mul hx hy

variable (d : ℕ) [NeZero d] (hd : Odd d)

theorem sourceFamily_positive : sourceFamily d hd ⊆ sourcePositive d := by
  rintro h (⟨⟨k, s⟩, rfl⟩ | rfl)
  · exact sourceEntry_positive d hd k s
  · exact sourceWrap_positive d

theorem schreier_generator_weak (t : H) (ht : t ∈ powerTransversal d)
    (a : H) (ha : a ∈ F2ZPositiveCone.Y) :
    schreierDelta (powerTransversal_complement d hd) t a = 1 ∨
      schreierDelta (powerTransversal_complement d hd) t a ∈ PosGen (sourceFamily d hd) := by
  obtain ⟨k, rfl⟩ := ht
  rcases ha with ⟨s, rfl⟩ | rfl
  · exact Or.inr (subset_posGen (sourceEntry_mem_family d hd k s))
  · change schreierDelta (powerTransversal_complement d hd) (B ^ k.val) B = 1 ∨
      schreierDelta (powerTransversal_complement d hd) (B ^ k.val) B ∈ PosGen (sourceFamily d hd)
    by_cases hk : k.val + 1 < d
    · exact Or.inl (B_schreier_before d hd k hk)
    · rw [B_schreier_wrap d hd k (by omega)]
      exact Or.inr (subset_posGen (sourceWrap_mem_family d hd))

/-- Rewriting any word gives either a nonempty output or the identity. -/
theorem schreier_list_weak (L : List H) (hL : ∀ a ∈ L, a ∈ F2ZPositiveCone.Y)
    (t : H) (ht : t ∈ powerTransversal d) :
    schreierDelta (powerTransversal_complement d hd) t L.prod = 1 ∨
      schreierDelta (powerTransversal_complement d hd) t L.prod ∈ PosGen (sourceFamily d hd) := by
  induction L generalizing t with
  | nil =>
    left
    apply Subtype.ext
    simp [schreierDelta, rightRep_of_mem _ ht]
  | cons a L ih =>
    rw [List.prod_cons, schreierDelta_mul]
    exact weak_mul (schreier_generator_weak d hd t ht a (hL a (by simp)))
      (ih (fun b hb => hL b (by simp [hb])) _ (rightRep_mem _ _))

/-- A sandwich letter is retained; surrounding identity factors cannot erase it. -/
theorem schreier_list_sandwich (L : List H) (hL : ∀ a ∈ L, a ∈ F2ZPositiveCone.Y)
    (hs : ∃ s : Fin 6, gammaA s ∈ L) (t : H) (ht : t ∈ powerTransversal d) :
    schreierDelta (powerTransversal_complement d hd) t L.prod ∈ PosGen (sourceFamily d hd) := by
  induction L generalizing t with
  | nil => obtain ⟨s, hs⟩ := hs; simp at hs
  | cons a L ih =>
    rw [List.prod_cons, schreierDelta_mul]
    obtain ⟨s, hs⟩ := hs
    rcases List.mem_cons.mp hs with hs | hs
    · subst a
      obtain ⟨k, rfl⟩ := ht
      exact strong_mul_weak (subset_posGen (sourceEntry_mem_family d hd k s))
        (schreier_list_weak d hd L (fun b hb => hL b (by simp [hb])) _ (rightRep_mem _ _))
    · exact weak_mul_strong (schreier_generator_weak d hd t ht a (hL a (by simp)))
        (ih (fun b hb => hL b (by simp [hb])) ⟨s, hs⟩ _ (rightRep_mem _ _))

include hd in
/-- An all-B loop has length divisible by the degree; oddness cancels two. -/
theorem degree_dvd_of_B_pow_mem (r : ℕ) (hr : B ^ r ∈ sourceSubgroup d) : d ∣ r := by
  have hstate : (2 : ZMod d) * (r : ZMod d) = 0 := by
    simpa [mem_sourceSubgroup, B_power_state] using hr
  apply (ZMod.natCast_eq_zero_iff r d).mp
  exact (two_isUnit_of_odd d hd).mul_left_cancel (by simpa using hstate)

/-- A nonempty all-B loop contains at least one full wrap. -/
theorem pure_B_nonempty (r : ℕ) (hr : 0 < r) (hg : B ^ r ∈ sourceSubgroup d) :
    (⟨B ^ r, hg⟩ : sourceSubgroup d) ∈ PosGen (sourceFamily d hd) := by
  obtain ⟨q, hq⟩ := degree_dvd_of_B_pow_mem d hd r hg
  have hqpos : 0 < q := by
    by_contra h
    have : q = 0 := by omega
    simp_all
  refine ⟨List.replicate q (sourceWrap d), ?_, ?_, ?_⟩
  · simpa using (Nat.ne_of_gt hqpos)
  · intro a ha
    have : a = sourceWrap d := (List.mem_replicate.mp ha).2
    simpa [this] using sourceWrap_mem_family d hd
  · apply Subtype.ext
    simp [List.prod_replicate, sourceWrap, ← pow_mul, hq]

theorem posGen_sourceFamily_eq : PosGen (sourceFamily d hd) = sourcePositive d := by
  apply Set.Subset.antisymm
  · intro h hh
    rw [F2ZPositiveCone.posGen_eq_closure] at hh
    induction hh using Subsemigroup.closure_induction with
    | mem a ha => exact sourceFamily_positive d hd ha
    | mul a b ha hb ia ib => exact posGen_mul ia ib
  · intro h hh
    have hh' : (h : H) ∈ PosGen F2ZPositiveCone.Y := by
      rw [F2ZPositiveCone.PosGen_Y_eq_P_H]
      exact hh
    obtain ⟨L, hne, hL, hprod⟩ := hh'
    by_cases hs : ∃ s : Fin 6, gammaA s ∈ L
    · have hrew := schreier_list_sandwich d hd L hL hs 1 (powerTransversal_one d)
      rw [hprod, schreierDelta_one_subgroup _ (powerTransversal_one d)] at hrew
      exact hrew
    · have hall : ∀ a ∈ L, a = B := by
        intro a ha
        rcases hL a ha with ⟨s, rfl⟩ | hb
        · exact (hs ⟨s, ha⟩).elim
        · exact hb
      have hpow : L.prod = B ^ L.length := by
        conv_lhs => rw [List.eq_replicate_length.mpr hall]
        simp
      have hhpow : B ^ L.length = (h : H) := hpow.symm.trans hprod
      have hmem : B ^ L.length ∈ sourceSubgroup d := hhpow.symm ▸ h.property
      have hret := pure_B_nonempty d hd L.length (List.length_pos_iff.mpr hne) hmem
      have heq : (⟨B ^ L.length, hmem⟩ : sourceSubgroup d) = h := Subtype.ext hhpow
      simpa [heq] using hret

end F2nZPositiveCone
