module

public import F2nZPositiveCone.Abelianization
public import F2nZPositiveCone.SourceTransfer
public import F2nZPositiveCone.Minimality

@[expose] public section

namespace F2nZPositiveCone

open F2ZPositiveCone (PosGen)

/-- The full integer lattice is the image of the actual source-defined subset. -/
theorem q_image_Q (n : ℕ) (hn : 1 ≤ n) : q n '' Q n hn = Set.univ := by
  let := degreeNeZero n hn
  have h := sourcePositive_full_abelian_image (degree n) (degree_odd n hn)
    ((q n).comp (Psi n hn).toMonoidHom)
    ((q_surjective n).comp (Psi n hn).surjective)
  change (q n ∘ Psi n hn) '' PSource n hn = Set.univ at h
  simpa only [Q, Set.image_image, Function.comp_def] using h

theorem q_Q_surjective (n : ℕ) (hn : 1 ≤ n) :
    ∀ v : Fin (2 * n + 1) → ℤ, ∃ g ∈ Q n hn, Multiplicative.toAdd (q n g) = v := by
  intro v
  have hv : Multiplicative.ofAdd v ∈ q n '' Q n hn := by rw [q_image_Q n hn]; trivial
  obtain ⟨g, hg, hq⟩ := hv
  exact ⟨g, hg, congrArg Multiplicative.toAdd hq⟩

/-- Every finite generating set is covered, with no restriction to displayed entries. -/
theorem source_min_card (n : ℕ) (hn : 1 ≤ n) (A : Finset (G n))
    (hA : PosGen (A : Set (G n)) = Q n hn) : 2 * n + 2 ≤ A.card := by
  have h := min_card_of_image_univ (2 * n + 1) A (q n)
    (by simpa only [hA] using q_Q_surjective n hn)
  simpa only [Nat.add_assoc] using h

/-- The infinity-safe lower bound for arbitrary generating sets. -/
theorem source_min_encard (n : ℕ) (hn : 1 ≤ n) (A : Set (G n))
    (hA : PosGen A = Q n hn) : (2 * n + 2 : ℕ) ≤ A.encard := by
  have h := min_encard_of_image_univ (2 * n + 1) A (q n)
    (by simpa only [hA] using q_Q_surjective n hn)
  simpa only [Nat.add_assoc] using h

/-- Every generating set contains 2n+2 distinct elements as a finite subset. -/
theorem source_finite_subset (n : ℕ) (hn : 1 ≤ n) (A : Set (G n))
    (hA : PosGen A = Q n hn) :
    ∃ F : Finset (G n), (F : Set (G n)) ⊆ A ∧ F.card = 2 * n + 2 := by
  have h := finite_subset_of_image_univ (2 * n + 1) A (q n)
    (by simpa only [hA] using q_Q_surjective n hn)
  simpa only [Nat.add_assoc] using h

end F2nZPositiveCone
