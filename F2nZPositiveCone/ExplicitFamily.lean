module

public import F2nZPositiveCone.Main
public import F2nZPositiveCone.Markings

@[expose] public section

/-! The candidate S is exactly the displayed family in physical E/W coordinates.
The integer j in the two interior rows is one-based, as in the statement. -/
namespace F2nZPositiveCone

private theorem model_vertexEntry_transport (n : ℕ) (hn : 1 ≤ n)
    (d : ℕ) [NeZero d] (hd : Odd d) (he : d = degree n) (hr : d + 1 = 2 * n)
    (v : Fin d) (s : Fin 6) :
    (MulEquiv.prodCongr (FreeGroup.freeGroupCongr (finCongr hr))
      (MulEquiv.refl (Multiplicative ℤ))) (vertexEntry d hd v s) =
      E n hn (Fin.cast he v) s := by
  subst d
  rfl

private theorem model_wrap_transport (n : ℕ) (hn : 1 ≤ n)
    (d : ℕ) [NeZero d] (hd : Odd d) (he : d = degree n) (hr : d + 1 = 2 * n) :
    (MulEquiv.prodCongr (FreeGroup.freeGroupCongr (finCongr hr))
      (MulEquiv.refl (Multiplicative ℤ))) (vertexWrap d hd) = W n hn := by
  subst d
  rfl

theorem successor_vertexEntry (N : ℕ) (hn : 1 ≤ N + 1)
    (v : Fin (2 * N + 1)) (s : Fin 6) :
    successorModelEquiv N (vertexEntry (2 * N + 1) (upperOdd N) v s) =
      E (N + 1) hn (Fin.cast (degree_succ N).symm v) s :=
  model_vertexEntry_transport (N + 1) hn (2 * N + 1) (upperOdd N)
    (degree_succ N).symm (by omega) v s

theorem successor_wrap (N : ℕ) (hn : 1 ≤ N + 1) :
    successorModelEquiv N (vertexWrap (2 * N + 1) (upperOdd N)) = W (N + 1) hn :=
  model_wrap_transport (N + 1) hn (2 * N + 1) (upperOdd N)
    (degree_succ N).symm (by omega)

/-- Every computed sandwich label evaluates to the stated physical E. -/
theorem tableValue_sandwich (N : ℕ) (hn : 1 ≤ N + 2)
    (v : Fin (2 * (N + 1) + 1)) (s : Fin 6) :
    tableValue (N + 2) (Sum.inl (v, s)) =
      E (N + 2) hn (Fin.cast (degree_succ (N + 1)).symm v) s :=
  successor_vertexEntry (N + 1) hn v s

theorem tableValue_wrap (N : ℕ) (hn : 1 ≤ N + 2) :
    tableValue (N + 2) (Sum.inr ()) = W (N + 2) hn :=
  successor_wrap (N + 1) hn

private theorem S_successor_image (N : ℕ) (hN : 1 ≤ N) :
    S (N + 1) = (upperSeed N).image (successorModelEquiv N) := by
  cases N with
  | zero => omega
  | succ N => rfl

private theorem successorValue_mem_S_iff (N : ℕ) (hN : 1 ≤ N) (i : Upper.Node N) :
    successorModelEquiv N (upperValue N i) ∈ S (N + 1) ↔ i ∈ Upper.seedLabels N := by
  classical
  rw [S_successor_image N hN]
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨g, hg, he⟩
    have hgi := (successorModelEquiv N).injective he
    rcases Finset.mem_image.mp hg with ⟨j, hj, hjg⟩
    have hji := upperValue_injective N (hjg.trans hgi)
    simpa only [hji] using hj
  · intro hi
    exact Finset.mem_image.mpr ⟨upperValue N i,
      Finset.mem_image.mpr ⟨i, hi, rfl⟩, rfl⟩

/-- The five sandwich seed rows in physical-vertex notation. -/
theorem E_mem_S_iff (n : ℕ) (hn : 1 ≤ n) (hn2 : 2 ≤ n)
    (v : Fin (degree n)) (s : Fin 6) :
    E n hn v s ∈ S n ↔
      (v.val = 0 ∧ s.val = 2) ∨ (v.val = degree n - 2 ∧ s.val = 4) ∨
      (v.val = degree n - 1 ∧ s.val = 0) ∨
      (v.val % 2 = 1 ∧ s.val = 1) ∨
      (0 < v.val ∧ v.val % 2 = 0 ∧ s.val = 4) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ N =>
      let w : Fin (2 * (N + 1) + 1) :=
        ⟨v.val, by have h := v.isLt; have hd := degree_succ (N + 1); omega⟩
      have hc : Fin.cast (degree_succ (N + 1)).symm w = v := Fin.ext rfl
      have he : successorModelEquiv (N + 1) (upperValue (N + 1) (Sum.inl (w, s))) =
          E (N + 2) hn v s := by
        exact (successor_vertexEntry (N + 1) hn w s).trans
          (congrArg (fun u => E (N + 2) hn u s) hc)
      rw [← he, successorValue_mem_S_iff (N + 1) (by omega)]
      have h := Upper.node_mem_seedLabels_iff (N + 1) (by omega)
        (v := w.val) (s := s.val) (by have := w.isLt; omega) s.isLt
      rw [Upper.node_val] at h
      have hm : degree (N + 2) - 2 = 2 * (N + 1) - 1 := by
        rw [degree_succ (N + 1)]; omega
      have hl : degree (N + 2) - 1 = 2 * (N + 1) := by
        rw [degree_succ (N + 1)]; omega
      simpa only [hm, hl] using h

theorem W_mem_S (n : ℕ) (hn : 1 ≤ n) (hn2 : 2 ≤ n) : W n hn ∈ S n := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ N =>
      rw [← successor_wrap (N + 1) hn]
      change successorModelEquiv (N + 1) (upperValue (N + 1) (Upper.wrapNode (N + 1))) ∈ _
      exact (successorValue_mem_S_iff (N + 1) (by omega) _).mpr (Upper.seed_wrap (N + 1))

/-- The two interior rows are exactly the prompt's one-based j ranges. -/
theorem E_mem_S_display (n : ℕ) (hn : 1 ≤ n) (hn2 : 2 ≤ n)
    (v : Fin (degree n)) (s : Fin 6) :
    E n hn v s ∈ S n ↔
      (v.val = 0 ∧ s.val = 2) ∨ (v.val = degree n - 2 ∧ s.val = 4) ∨
      (v.val = degree n - 1 ∧ s.val = 0) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j < n ∧ v.val = 2 * j - 1 ∧ s.val = 1) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j < n ∧ v.val = 2 * j ∧ s.val = 4) := by
  rw [E_mem_S_iff n hn hn2]
  have hv := v.isLt
  unfold degree at hv
  constructor
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(v.val + 1) / 2, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v.val / 2, by omega⟩)))
  · rintro (h | h | h | ⟨j, hj⟩ | ⟨j, hj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

theorem Tentry_as_E (n : ℕ) (hn : 1 ≤ n) (k : Fin (degree n)) (s : Fin 6) :
    Tentry n hn k s = E n hn (@powerVertex (degree n) (degreeNeZero n hn) k) s := by
  unfold E physicalIndex
  exact congrArg (fun u => Tentry n hn u s)
    ((@powerVertexEquiv (degree n) (degreeNeZero n hn) (degree_odd n hn)).left_inv k).symm

/-- Exact membership in the displayed S_n, for an arbitrary group element. -/
theorem S_display (n : ℕ) (hn : 1 ≤ n) (hn2 : 2 ≤ n) (g : G n) :
    g ∈ S n ↔ g = W n hn ∨
      ∃ v : Fin (degree n), ∃ s : Fin 6, g = E n hn v s ∧
        ((v.val = 0 ∧ s.val = 2) ∨ (v.val = degree n - 2 ∧ s.val = 4) ∨
        (v.val = degree n - 1 ∧ s.val = 0) ∨
        (∃ j : ℕ, 1 ≤ j ∧ j < n ∧ v.val = 2 * j - 1 ∧ s.val = 1) ∨
        (∃ j : ℕ, 1 ≤ j ∧ j < n ∧ v.val = 2 * j ∧ s.val = 4)) := by
  constructor
  · intro hg
    have ht := S_subset_T n hn hg
    rw [T_explicit] at ht
    rcases ht with ⟨⟨k, s⟩, rfl⟩ | rfl
    · right
      refine ⟨@powerVertex (degree n) (degreeNeZero n hn) k, s, Tentry_as_E n hn k s, ?_⟩
      apply (E_mem_S_display n hn hn2 _ _).mp
      rw [← Tentry_as_E]
      exact hg
    · exact Or.inl rfl
  · rintro (rfl | ⟨v, s, rfl, h⟩)
    · exact W_mem_S n hn hn2
    · exact (E_mem_S_display n hn hn2 v s).mpr h

/-- At n=1 the four displayed words are literally the completed base set. -/
theorem S_one_display : S 1 =
    {x 1 0, (x 1 0)⁻¹ * x 1 1 * x 1 0 * (z 1)⁻¹,
      (x 1 0)⁻¹ * (x 1 1)⁻¹ * z 1 ^ 2,
      (x 1 1)⁻¹ * (x 1 0)⁻¹ * x 1 1 * x 1 0 * (z 1)⁻¹} := rfl

end F2nZPositiveCone
