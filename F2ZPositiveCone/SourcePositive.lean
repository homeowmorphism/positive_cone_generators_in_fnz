module

public import F2ZPositiveCone.SourceSchreier

@[expose] public section

/-!
Nonempty positive Schreier rewriting for this specific source subgroup.
The first transition starts at representative 1 and contributes gammaA 0 or
 gammaC. Retaining that first factor proves nonemptiness without any left-order
or positive-cone axiom. This replaces the identity-exclusion step of SOLUTION.md §3.
-/
namespace F2ZPositiveCone.Source

/-- Source positivity is inherited from the actual presented group. -/
def gammaPositive : Subsemigroup gammaH :=
  Subsemigroup.comap gammaH.subtype.toMulHom basePositiveClosure

theorem gammaA_mem_positive (s : Fin 6) : gammaA s ∈ gammaPositive := by
  change (gammaA s : Gamma2) ∈ basePositiveClosure
  simpa only [gammaA_coe, zpow_natCast] using
    gamma_sandwich_mem (-(s.val : ℤ)) (((s.val + 2) % 6 : ℕ) : ℤ)

theorem gammaC_mem_positive : gammaC ∈ gammaPositive :=
  gamma_positive_power_mem 6 (by decide)

theorem gammaGenerators_positive : gammaGenerators ⊆ gammaPositive := by
  rintro k (⟨s, rfl⟩ | hk)
  · exact gammaA_mem_positive s
  · have hk' : k = gammaC := hk
    subst k
    exact gammaC_mem_positive

/-- Arbitrary starting representatives may contribute an identity. -/
theorem gammaSchreier_eq_one_or_mem {p : Gamma2} (hp : p ∈ basePositiveClosure) :
    ∀ t ∈ gammaTransversal,
      schreierDelta gammaTransversal_isComplement t p = 1 ∨
      schreierDelta gammaTransversal_isComplement t p ∈
        Subsemigroup.closure gammaGenerators := by
  induction hp using Subsemigroup.closure_induction with
  | mem v hv =>
      rintro t ⟨s, rfl⟩
      rcases hv with rfl | hv
      · right
        rw [gammaSchreier_a]
        exact Subsemigroup.subset_closure (Or.inl ⟨s, rfl⟩)
      · have hv' : v = bGamma := hv
        subst v
        rw [gammaSchreier_b]
        split_ifs
        · exact Or.inr (Subsemigroup.subset_closure (Or.inr rfl))
        · exact Or.inl rfl
  | mul p q hp hq ihp ihq =>
      intro t ht
      rw [schreierDelta_mul]
      rcases ihp t ht with he | he <;>
        rcases ihq (rightRep gammaTransversal_isComplement (t * p))
          (rightRep_mem gammaTransversal_isComplement _) with hf | hf
      · exact Or.inl (by rw [he, hf, one_mul])
      · exact Or.inr (by simpa [he] using hf)
      · exact Or.inr (by simpa [hf] using he)
      · exact Or.inr (Subsemigroup.mul_mem _ he hf)

/-- Starting at representative 1 retains a generator from the first letter.
The lemma therefore asserts semigroup membership, even before imposing that
p belongs to the kernel. -/
theorem gammaSchreier_start_mem {p : Gamma2} (hp : p ∈ basePositiveClosure) :
    schreierDelta gammaTransversal_isComplement 1 p ∈
      Subsemigroup.closure gammaGenerators := by
  induction hp using Subsemigroup.closure_induction with
  | mem v hv =>
      have hrep : (1 : Gamma2) = gammaTransversalRep 0 := by
        simp [gammaTransversalRep]
      rw [hrep]
      rcases hv with rfl | hv
      · rw [gammaSchreier_a]
        exact Subsemigroup.subset_closure (Or.inl ⟨0, rfl⟩)
      · have hv' : v = bGamma := hv
        subst v
        rw [gammaSchreier_b, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
        exact Subsemigroup.subset_closure (Or.inr rfl)
  | mul p q hp hq ihp ihq =>
      rw [schreierDelta_mul]
      rcases gammaSchreier_eq_one_or_mem hq
        (rightRep gammaTransversal_isComplement (1 * p))
        (rightRep_mem gammaTransversal_isComplement _) with he | he
      · rw [he, mul_one]
        exact ihp
      · exact Subsemigroup.mul_mem _ ihp he

/-- The exact six Schreier generators and b^6 generate source positivity.
No order, trichotomy, or exclusion of the identity is assumed. -/
theorem gammaH_positive_generators :
    Subsemigroup.closure gammaGenerators = gammaPositive := by
  apply le_antisymm
  · exact Subsemigroup.closure_le.mpr gammaGenerators_positive
  · intro p hp
    have hp' : (p : Gamma2) ∈ basePositiveClosure := hp
    have h := gammaSchreier_start_mem hp'
    rw [schreierDelta_one_subgroup gammaTransversal_isComplement
      gammaTransversal_one_mem p] at h
    exact h

end F2ZPositiveCone.Source
