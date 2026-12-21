module

public import F2nZPositiveCone.SourceCoordinates
public import F2nZPositiveCone.UpperScan
public import F2ZPositiveCone.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Uniform five-phase closure and an executable finite positive-word certificate scan. -/
namespace F2nZPositiveCone
namespace Upper

/-- Physical actions on natural labels; only labels `v ≤ 2*N` are used. -/
def X (v : ℕ) : ℕ := if v % 2 = 0 then (if v = 0 then 0 else v - 1) else v + 1

def Y (N v : ℕ) : ℕ := if v = 2 * N then v else if v % 2 = 0 then v + 1 else v - 1

def theta (N v : ℕ) : ℕ := X (Y N v)
def thetaInv (N v : ℕ) : ℕ := Y N (X v)
def A (N v : ℕ) : ℕ := X (Y N (X v))
def C (N v : ℕ) : ℕ := X (Y N (X (Y N (X v))))
def prevOdd (j : ℕ) : ℕ := if j = 0 then 0 else 2 * j - 1

variable (N : ℕ)

 theorem X_even (j : ℕ) : X (2 * j) = if j = 0 then 0 else 2 * j - 1 := by
  simp [X]

theorem Y_even (j : ℕ) (hj : j < N) : Y N (2 * j) = 2 * j + 1 := by
  simp [Y, show 2 * j ≠ 2 * N by omega]

theorem Y_odd (j : ℕ) (_hj : j < N) : Y N (2 * j + 1) = 2 * j := by
  simp [Y, show 2 * j + 1 ≠ 2 * N by omega]

theorem theta_odd (j : ℕ) (hj : j < N) : theta N (2 * j + 1) = prevOdd j := by
  rw [theta, Y_odd N j hj, X_even]
  rfl

theorem theta_even (j : ℕ) (hj : j ≤ N) :
    theta N (2 * j) = if j = N then 2 * N - 1 else 2 * j + 2 := by
  unfold theta X Y
  split_ifs <;> omega

theorem thetaInv_even (j : ℕ) (hj : 1 ≤ j) (hN : j ≤ N) :
    thetaInv N (2 * j) = 2 * j - 2 := by
  unfold thetaInv X Y
  split_ifs <;> omega

theorem thetaInv_last (hN : 1 ≤ N) : thetaInv N (2 * N - 1) = 2 * N := by
  unfold thetaInv X Y
  split_ifs <;> omega

theorem thetaInv_prevOdd (j : ℕ) (hj : j < N) :
    thetaInv N (prevOdd j) = 2 * j + 1 := by
  unfold thetaInv prevOdd X Y
  split_ifs <;> omega

theorem theta2_even (j : ℕ) (hj : j < N) :
    theta N (theta N (2 * j)) = if j + 1 = N then 2 * N - 1 else 2 * j + 4 := by
  rw [theta_even N j (by omega), ite_eq_right (by omega),
    show 2 * j + 2 = 2 * (j + 1) by omega, theta_even N (j + 1) (by omega)]
  split_ifs <;> omega

theorem theta2_odd (j : ℕ) (hj : j < N) :
    theta N (theta N (2 * j + 1)) = if j = 0 then 2 else prevOdd (j - 1) := by
  rw [theta_odd N j hj]
  by_cases hz : j = 0
  · subst j
    simp [prevOdd, theta_even N 0 (by omega), show (0 : ℕ) ≠ N by omega]
  · have he : prevOdd j = 2 * (j - 1) + 1 := by simp [prevOdd, hz]; omega
    rw [he, theta_odd N (j - 1) (by omega), ite_eq_right hz]

theorem A_zero (hN : 1 ≤ N) : A N 0 = 2 := by
  unfold A X Y
  split_ifs <;> omega

theorem A_odd (j : ℕ) (hj : j < N) :
    A N (2 * j + 1) = if j + 1 = N then 2 * j + 1 else 2 * j + 4 := by
  unfold A X Y
  split_ifs <;> omega

theorem C_zero : C N 0 = theta N (theta N 0) := by
  change X (Y N (X (Y N (X 0)))) = X (Y N (X (Y N 0)))
  rw [show X 0 = 0 by decide]

theorem C_odd (j : ℕ) (hj : j + 1 < N) :
    C N (2 * j + 1) = if j + 2 = N then 2 * N - 1 else 2 * j + 6 := by
  change theta N (A N (2 * j + 1)) = _
  rw [A_odd N j (by omega), ite_eq_right (by omega),
    show 2 * j + 4 = 2 * (j + 2) by omega, theta_even N (j + 2) (by omega)]
  split_ifs <;> omega

theorem X_le (v : ℕ) (hv : v ≤ 2 * N) : X v ≤ 2 * N := by
  unfold X
  split_ifs <;> omega

theorem Y_le (v : ℕ) (hv : v ≤ 2 * N) : Y N v ≤ 2 * N := by
  unfold Y
  split_ifs <;> omega

theorem A_le (v : ℕ) (hv : v ≤ 2 * N) : A N v ≤ 2 * N :=
  X_le N _ (Y_le N _ (X_le N _ hv))

/-- The five prescribed finite phases exhaust all six labels at all physical vertices.
This combinatorial lemma makes no claim about products until instantiated with a sound scan. -/
theorem five_phases (hN : 1 ≤ N) (P : ℕ → ℕ → Prop)
    (seed02 : P 0 2) (seedLast4 : P (2 * N - 1) 4) (seedLast0 : P (2 * N) 0)
    (seedOdd : ∀ j, 1 ≤ j → j ≤ N → P (2 * j - 1) 1)
    (seedEven : ∀ j, 1 ≤ j → j ≤ N → P (2 * j) 4)
    (r0 : ∀ v, v ≤ 2 * N → P (theta N (theta N v)) 5 → P (Y N v) 1 → P v 0)
    (r1 : ∀ v, v ≤ 2 * N → P v 0 → P (X v) 2 → P v 1)
    (r2 : ∀ v, v ≤ 2 * N → P v 1 → P (theta N v) 3 → P v 2)
    (r3 : ∀ v, v ≤ 2 * N → P v 2 → P (A N v) 4 → P v 3)
    (r4 : ∀ v, v ≤ 2 * N → P v 3 → P (C N v) 5 → P v 4)
    (r5 : ∀ v, v ≤ 2 * N → P v 4 → P (thetaInv N v) 0 → P v 5) :
    ∀ v, v ≤ 2 * N → ∀ s, s < 6 → P v s := by
  have oddSeed (j : ℕ) (hj : j < N) : P (2 * j + 1) 1 := by
    convert seedOdd (j + 1) (by omega) (by omega) using 1; omega
  -- Phase 1: zero type 3, followed by the increasing odd chain.
  have zero3 : P 0 3 := r3 0 (by omega) seed02 (by simpa [A_zero N hN] using seedEven 1 (by omega) hN)
  have odd23 : ∀ j, j < N → P (2 * j + 1) 2 ∧ P (2 * j + 1) 3 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have p2 := r2 1 (by omega) (oddSeed 0 hj) (by simpa [theta_odd N 0 hj, prevOdd] using zero3)
      refine ⟨p2, r3 1 (by omega) p2 ?_⟩
      rw [show 1 = 2 * 0 + 1 by omega, A_odd N 0 hj]
      split_ifs with h
      · convert seedLast4 using 1; omega
      · simpa using seedEven 2 (by omega) (by omega)
    | succ j ih =>
      intro hj
      have p2 := r2 (2 * (j + 1) + 1) (by omega) (oddSeed (j + 1) hj) (by
        rw [theta_odd N (j + 1) hj]
        simp only [prevOdd, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
        convert (ih (by omega)).2 using 1; omega)
      refine ⟨p2, r3 _ (by omega) p2 ?_⟩
      rw [A_odd N (j + 1) hj]
      split_ifs with h
      · convert seedLast4 using 1; omega
      · convert seedEven (j + 3) (by omega) (by omega) using 1
  -- Phase 2: terminal odd type 5 and the decreasing even chain.
  have last5 : P (2 * N - 1) 5 :=
    r5 _ (by omega) seedLast4 (by simpa [thetaInv_last N hN] using seedLast0)
  have even05aux : ∀ t j, N - j = t → j < N → P (2 * j) 0 ∧ P (2 * j + 2) 5 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro j ht hj
      have next5 : P (theta N (theta N (2 * j))) 5 := by
        rw [theta2_even N j hj]
        split_ifs with hjlast
        · exact last5
        · have hh := (ih (N - (j + 1)) (by omega) (j + 1) rfl (by omega)).2
          convert hh using 1
      have p0 := r0 (2 * j) (by omega) next5 (by simpa [Y_even N j hj] using oddSeed j hj)
      refine ⟨p0, r5 (2 * j + 2) (by omega) ?_ ?_⟩
      · convert seedEven (j + 1) (by omega) (by omega) using 1
      · rw [show 2 * j + 2 = 2 * (j + 1) by omega, thetaInv_even N (j + 1) (by omega) (by omega)]
        convert p0 using 1; omega
  have even0 (j : ℕ) (hj : j ≤ N) : P (2 * j) 0 := by
    by_cases he : j = N
    · simpa [he] using seedLast0
    · exact (even05aux (N - j) j rfl (by omega)).1
  have even5 (j : ℕ) (hj : 1 ≤ j) (hjt : j ≤ N) : P (2 * j) 5 := by
    have hh := (even05aux (N - (j - 1)) (j - 1) rfl (by omega)).2
    convert hh using 1; omega
  -- Phase 3: all type 1 and type 4 labels.
  have even1 (j : ℕ) (hj : j ≤ N) : P (2 * j) 1 := by
    apply r1 _ (by omega) (even0 j hj)
    rw [X_even]
    split_ifs with hz
    · exact seed02
    · convert (odd23 (j - 1) (by omega)).1 using 1; omega
  have odd4 (j : ℕ) (hj : j < N) : P (2 * j + 1) 4 := by
    by_cases he : j + 1 = N
    · convert seedLast4 using 1; omega
    · apply r4 _ (by omega) (odd23 j hj).2
      rw [C_odd N j (by omega)]
      split_ifs with hlast
      · exact last5
      · convert even5 (j + 3) (by omega) (by omega) using 1
  have zero4 : P 0 4 := by
    apply r4 0 (by omega) zero3
    rw [C_zero, show 0 = 2 * 0 by omega, theta2_even N 0 (by omega)]
    split_ifs with hlast
    · exact last5
    · simpa using even5 2 (by omega) (by omega)
  have all1 (v : ℕ) (hv : v ≤ 2 * N) : P v 1 := by
    by_cases he : v % 2 = 0
    · convert even1 (v / 2) (by omega) using 1; omega
    · convert oddSeed (v / 2) (by omega) using 1; omega
  have all4 (v : ℕ) (hv : v ≤ 2 * N) : P v 4 := by
    by_cases hz : v = 0
    · simpa [hz] using zero4
    · by_cases he : v % 2 = 0
      · convert seedEven (v / 2) (by omega) (by omega) using 1; omega
      · convert odd4 (v / 2) (by omega) using 1; omega
  -- Phase 4: increasing odd type 0, producing the next type 5 each time.
  have odd05 : ∀ j, j < N → P (2 * j + 1) 0 ∧ P (prevOdd j) 5 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have p0 := r0 1 (by omega) (by simpa [theta2_odd N 0 hj] using even5 1 (by omega) hN)
        (all1 (Y N 1) (Y_le N 1 (by omega)))
      refine ⟨p0, r5 _ (by dsimp [prevOdd]; omega) (all4 _ (by dsimp [prevOdd]; omega)) ?_⟩
      simpa [thetaInv_prevOdd N 0 hj] using p0
    | succ j ih =>
      intro hj
      have p0 := r0 (2 * (j + 1) + 1) (by omega) (by
        simpa [theta2_odd N (j + 1) hj] using (ih (by omega)).2)
        (all1 _ (Y_le N _ (by omega)))
      refine ⟨p0, r5 _ (by dsimp [prevOdd]; omega) (all4 _ (by dsimp [prevOdd]; omega)) ?_⟩
      simpa [thetaInv_prevOdd N (j + 1) hj] using p0
  have all0 (v : ℕ) (hv : v ≤ 2 * N) : P v 0 := by
    by_cases he : v % 2 = 0
    · convert even0 (v / 2) (by omega) using 1; omega
    · convert (odd05 (v / 2) (by omega)).1 using 1; omega
  have all5 (v : ℕ) (hv : v ≤ 2 * N) : P v 5 := by
    by_cases hz : v = 0
    · simpa [hz, prevOdd] using (odd05 0 (by omega)).2
    · by_cases he : v % 2 = 0
      · convert even5 (v / 2) (by omega) (by omega) using 1; omega
      · by_cases hl : v = 2 * N - 1
        · simpa [hl] using last5
        · have hh := (odd05 (v / 2 + 1) (by omega)).2
          simp only [prevOdd, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at hh
          convert hh using 1; omega
  -- Phase 5: decreasing positive even type 2 and type 3.
  have even23aux : ∀ t j, N - j = t → 1 ≤ j → j ≤ N → P (2 * j) 2 ∧ P (2 * j) 3 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro j ht hj hjN
      have next3 : P (theta N (2 * j)) 3 := by
        rw [theta_even N j hjN]
        split_ifs with he
        · convert (odd23 (N - 1) (by omega)).2 using 1; omega
        · convert (ih (N - (j + 1)) (by omega) (j + 1) rfl (by omega) (by omega)).2 using 1
      have p2 := r2 _ (by omega) (all1 _ (by omega)) next3
      exact ⟨p2, r3 _ (by omega) p2 (all4 _ (A_le N _ (by omega)))⟩
  intro v hv s hs
  have p23 : P v 2 ∧ P v 3 := by
    by_cases hz : v = 0
    · simpa [hz] using And.intro seed02 zero3
    · by_cases he : v % 2 = 0
      · have hh := even23aux (N - v / 2) (v / 2) rfl (by omega) (by omega)
        have heq : 2 * (v / 2) = v := by omega
        simpa only [heq] using hh
      · have hh := odd23 (v / 2) (by omega)
        have heq : 2 * (v / 2) + 1 = v := by omega
        simpa only [heq] using hh
  interval_cases s
  · exact all0 v hv
  · exact all1 v hv
  · exact p23.1
  · exact p23.2
  · exact all4 v hv
  · exact all5 v hv


theorem X_source (v : Fin (2 * N + 1)) : X v.val = (staggeredX (2 * N + 1) v).val := by
  rw [staggeredX_val]
  unfold X
  have hv := v.isLt
  split_ifs <;> omega

theorem Y_source (v : Fin (2 * N + 1)) : Y N v.val = (staggeredY (2 * N + 1) v).val := by
  rw [staggeredY_val]
  unfold Y
  have hv := v.isLt
  split_ifs <;> omega

/-- Six sandwich columns and one wrap label, retaining the distinction from vertices. -/
abbrev Node (N : ℕ) := (Fin (2 * N + 1) × Fin 6) ⊕ Unit

def vertex (N v : ℕ) : Fin (2 * N + 1) := ⟨v % (2 * N + 1), Nat.mod_lt _ (by omega)⟩

def node (N v s : ℕ) : Node N := Sum.inl (vertex N v, ⟨s % 6, by omega⟩)

def wrapNode (N : ℕ) : Node N := Sum.inr ()

@[simp] theorem vertex_val (v : Fin (2 * N + 1)) : vertex N v.val = v := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt v.isLt

theorem vertex_X (v : Fin (2 * N + 1)) :
    vertex N (X v.val) = staggeredX (2 * N + 1) v := by
  rw [X_source, vertex_val]

theorem vertex_Y (v : Fin (2 * N + 1)) :
    vertex N (Y N v.val) = staggeredY (2 * N + 1) v := by
  rw [Y_source, vertex_val]

theorem vertex_theta (v : Fin (2 * N + 1)) :
    vertex N (theta N v.val) = staggeredX (2 * N + 1) (staggeredY (2 * N + 1) v) := by
  unfold theta
  rw [Y_source, vertex_X]

theorem vertex_thetaInv (v : Fin (2 * N + 1)) :
    vertex N (thetaInv N v.val) = staggeredY (2 * N + 1) (staggeredX (2 * N + 1) v) := by
  unfold thetaInv
  rw [X_source, vertex_Y]

theorem vertex_A (v : Fin (2 * N + 1)) :
    vertex N (A N v.val) = staggeredX (2 * N + 1)
      (staggeredY (2 * N + 1) (staggeredX (2 * N + 1) v)) := by
  unfold A
  rw [X_source, Y_source, vertex_X]

theorem vertex_C (v : Fin (2 * N + 1)) :
    vertex N (C N v.val) = staggeredX (2 * N + 1)
      (staggeredY (2 * N + 1) (staggeredX (2 * N + 1)
        (staggeredY (2 * N + 1) (staggeredX (2 * N + 1) v)))) := by
  unfold C
  rw [X_source, Y_source, X_source, Y_source, vertex_X]

@[simp] theorem node_val (v : Fin (2 * N + 1)) (s : Fin 6) :
    node N v.val s.val = Sum.inl (v, s) := by
  simp only [node, vertex_val]
  congr 2
  apply Fin.ext
  exact Nat.mod_eq_of_lt s.isLt

/-- Exactly the candidate's four boundary seeds and its two length-N interior families. -/
def seedLabels : Finset (Node N) :=
  {node N 0 2, node N (2 * N - 1) 4, node N (2 * N) 0, wrapNode N} ∪
    (Finset.range N).image (fun j => node N (2 * j + 1) 1) ∪
    (Finset.range N).image (fun j => node N (2 * j + 2) 4)

theorem seed_zero2 : node N 0 2 ∈ seedLabels N := by simp [seedLabels]
theorem seed_last4 : node N (2 * N - 1) 4 ∈ seedLabels N := by simp [seedLabels]
theorem seed_last0 : node N (2 * N) 0 ∈ seedLabels N := by simp [seedLabels]
theorem seed_wrap : wrapNode N ∈ seedLabels N := by simp [seedLabels]
theorem seed_odd (j : ℕ) (hj : j < N) : node N (2 * j + 1) 1 ∈ seedLabels N := by
  simp only [seedLabels, Finset.mem_union]
  exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
theorem seed_even (j : ℕ) (hj : j < N) : node N (2 * j + 2) 4 ∈ seedLabels N := by
  simp only [seedLabels, Finset.mem_union]
  exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)

theorem node_eq_iff {v w s t : ℕ} (hv : v ≤ 2 * N) (hw : w ≤ 2 * N)
    (hs : s < 6) (ht : t < 6) : node N v s = node N w t ↔ v = w ∧ s = t := by
  simp [node, vertex, Fin.ext_iff, Nat.mod_eq_of_lt (by omega : v < 2 * N + 1),
    Nat.mod_eq_of_lt (by omega : w < 2 * N + 1), Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht]

@[simp] theorem node_ne_wrap (v s : ℕ) : node N v s ≠ wrapNode N := by
  simp [node, wrapNode]

@[simp] theorem wrap_ne_node (v s : ℕ) : wrapNode N ≠ node N v s := by
  simp [node, wrapNode]

/-- Membership agrees with the physical-vertex seed table, including its two parity rows. -/
theorem node_mem_seedLabels_iff (hN : 1 ≤ N) {v s : ℕ} (hv : v ≤ 2 * N) (hs : s < 6) :
    node N v s ∈ seedLabels N ↔
      (v = 0 ∧ s = 2) ∨ (v = 2 * N - 1 ∧ s = 4) ∨ (v = 2 * N ∧ s = 0) ∨
      (v % 2 = 1 ∧ s = 1) ∨ (0 < v ∧ v % 2 = 0 ∧ s = 4) := by
  constructor
  · intro h
    simp only [seedLabels, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with ((h | h | h | h) | h) | h
    · exact Or.inl ((node_eq_iff N hv (by omega) hs (by omega)).mp h)
    · exact Or.inr (Or.inl ((node_eq_iff N hv (by omega) hs (by omega)).mp h))
    · exact Or.inr (Or.inr (Or.inl ((node_eq_iff N hv (by omega) hs (by omega)).mp h)))
    · exact False.elim (node_ne_wrap N _ _ h)
    · rcases Finset.mem_image.mp h with ⟨j, hj, h⟩
      have hj' := Finset.mem_range.mp hj
      have he := (node_eq_iff N (by omega) hv (by omega) hs).mp h
      right; right; right; left
      omega
    · rcases Finset.mem_image.mp h with ⟨j, hj, h⟩
      have hj' := Finset.mem_range.mp hj
      have he := (node_eq_iff N (by omega) hv (by omega) hs).mp h
      right; right; right; right
      omega
  · intro h
    rcases h with h | h | h | h | h
    · rcases h with ⟨rfl, rfl⟩; exact seed_zero2 N
    · rcases h with ⟨rfl, rfl⟩; exact seed_last4 N
    · rcases h with ⟨rfl, rfl⟩; exact seed_last0 N
    · rcases h with ⟨hvodd, rfl⟩
      have he : 2 * (v / 2) + 1 = v := by omega
      simpa only [he] using seed_odd N (v / 2) (by omega)
    · rcases h with ⟨hvpos, hveven, rfl⟩
      have he : 2 * (v / 2 - 1) + 2 = v := by omega
      simpa only [he] using seed_even N (v / 2 - 1) (by omega)

/-- The exact seed cardinality is a statement about labels, before any evaluation. -/
theorem seedLabels_card (hN : 1 ≤ N) : (seedLabels N).card = 2 * N + 4 := by
  let b : Finset (Node N) := {node N 0 2, node N (2 * N - 1) 4, node N (2 * N) 0, wrapNode N}
  let o := (Finset.range N).image (fun j => node N (2 * j + 1) 1)
  let e := (Finset.range N).image (fun j => node N (2 * j + 2) 4)
  have hne1 : node N 0 2 ≠ node N (2 * N - 1) 4 := by
    rw [ne_eq, node_eq_iff N (by omega) (by omega) (by omega) (by omega)]
    omega
  have hne2 : node N 0 2 ≠ node N (2 * N) 0 := by
    rw [ne_eq, node_eq_iff N (by omega) (by omega) (by omega) (by omega)]
    omega
  have hne3 : node N (2 * N - 1) 4 ≠ node N (2 * N) 0 := by
    rw [ne_eq, node_eq_iff N (by omega) (by omega) (by omega) (by omega)]
    omega
  have hb : b.card = 4 := by simp [b, hne1, hne2, hne3]
  have ho : o.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj k hk he
    simp only [Finset.mem_coe, Finset.mem_range] at hj hk
    have he' := (node_eq_iff N (by omega) (by omega) (by omega) (by omega)).mp he
    omega
  have he : e.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj k hk he
    simp only [Finset.mem_coe, Finset.mem_range] at hj hk
    have he' := (node_eq_iff N (by omega) (by omega) (by omega) (by omega)).mp he
    omega
  have hbo : Disjoint b o := by
    rw [Finset.disjoint_left]
    intro a ha ho
    rcases Finset.mem_image.mp ho with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_range.mp hj
    simp only [b, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha | ha
    · have := (node_eq_iff N (by omega) (by omega) (by omega) (by omega)).mp ha; omega
    · have := (node_eq_iff N (by omega) (by omega) (by omega) (by omega)).mp ha; omega
    · have := (node_eq_iff N (by omega) (by omega) (by omega) (by omega)).mp ha; omega
    · exact node_ne_wrap N _ _ ha
  have hbe : Disjoint b e := by
    rw [Finset.disjoint_left]
    intro a ha he
    rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_range.mp hj
    simp only [b, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha | ha
    · have := (node_eq_iff N (by omega) (by omega) (by omega) (by omega)).mp ha; omega
    · have := (node_eq_iff N (by omega) (by omega) (by omega) (by omega)).mp ha; omega
    · have := (node_eq_iff N (by omega) (by omega) (by omega) (by omega)).mp ha; omega
    · exact node_ne_wrap N _ _ ha
  have hoe : Disjoint o e := by
    rw [Finset.disjoint_left]
    intro a ho he
    rcases Finset.mem_image.mp ho with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp he with ⟨k, hk, he⟩
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have := (node_eq_iff N (by omega) (by omega) (by omega) (by omega)).mp he
    omega
  change (b ∪ o ∪ e).card = _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hbe, hoe⟩),
    Finset.card_union_of_disjoint hbo, hb, ho, he]
  omega

/-- A boundary wrap is retained as one factor; an identity boundary contributes no factor. -/
def deltaLabels (wrap : Fin (2 * N + 1) → Bool) (v : ℕ) : List (Node N) :=
  if wrap (vertex N v) then [wrapNode N] else []

/-- Each row stores its right-hand factors in their exact multiplication order. -/
def rules (wrap : Fin (2 * N + 1) → Bool) : Node N → List (Node N)
  | Sum.inr _ => [wrapNode N]
  | Sum.inl (v, s) =>
    match s.val with
    | 0 => deltaLabels N wrap v.val ++ [node N (theta N (theta N v.val)) 5, node N (Y N v.val) 1]
    | 1 => [node N v.val 0, node N (X v.val) 2]
    | 2 => [node N v.val 1, node N (theta N v.val) 3]
    | 3 => [node N v.val 2, node N (A N v.val) 4] ++ deltaLabels N wrap (X v.val)
    | 4 => [node N v.val 3, node N (C N v.val) 5]
    | _ => [node N v.val 4, node N (thetaInv N v.val) 0]

theorem rules_nonempty (wrap : Fin (2 * N + 1) → Bool) (i : Node N) : rules N wrap i ≠ [] := by
  cases i with
  | inr u => cases u; simp [rules]
  | inl p =>
    rcases p with ⟨v, s⟩
    fin_cases s <;> simp [rules, deltaLabels]

@[simp] theorem rules_node0 (wrap : Fin (2 * N + 1) → Bool) (v : ℕ) (hv : v ≤ 2 * N) :
    rules N wrap (node N v 0) =
      deltaLabels N wrap v ++ [node N (theta N (theta N v)) 5, node N (Y N v) 1] := by
  simp [rules, node, vertex, Nat.mod_eq_of_lt (by omega : v < 2 * N + 1)]
@[simp] theorem rules_node1 (wrap : Fin (2 * N + 1) → Bool) (v : ℕ) (hv : v ≤ 2 * N) :
    rules N wrap (node N v 1) = [node N v 0, node N (X v) 2] := by
  simp [rules, node, vertex, Nat.mod_eq_of_lt (by omega : v < 2 * N + 1)]
@[simp] theorem rules_node2 (wrap : Fin (2 * N + 1) → Bool) (v : ℕ) (hv : v ≤ 2 * N) :
    rules N wrap (node N v 2) = [node N v 1, node N (theta N v) 3] := by
  simp [rules, node, vertex, Nat.mod_eq_of_lt (by omega : v < 2 * N + 1)]
@[simp] theorem rules_node3 (wrap : Fin (2 * N + 1) → Bool) (v : ℕ) (hv : v ≤ 2 * N) :
    rules N wrap (node N v 3) = [node N v 2, node N (A N v) 4] ++ deltaLabels N wrap (X v) := by
  simp [rules, node, vertex, Nat.mod_eq_of_lt (by omega : v < 2 * N + 1)]
@[simp] theorem rules_node4 (wrap : Fin (2 * N + 1) → Bool) (v : ℕ) (hv : v ≤ 2 * N) :
    rules N wrap (node N v 4) = [node N v 3, node N (C N v) 5] := by
  simp [rules, node, vertex, Nat.mod_eq_of_lt (by omega : v < 2 * N + 1)]
@[simp] theorem rules_node5 (wrap : Fin (2 * N + 1) → Bool) (v : ℕ) (hv : v ≤ 2 * N) :
    rules N wrap (node N v 5) = [node N v 4, node N (thetaInv N v) 0] := by
  simp [rules, node, vertex, Nat.mod_eq_of_lt (by omega : v < 2 * N + 1)]

/-- No proper collection containing the seeds can be closed under all six ordered rules. -/
theorem rules_complete (hN : 1 ≤ N) (wrap : Fin (2 * N + 1) → Bool)
    (P : Node N → Prop) (hseed : ∀ i ∈ seedLabels N, P i)
    (hclosed : ∀ i, (∀ j ∈ rules N wrap i, P j) → P i) : ∀ i, P i := by
  have hw : P (wrapNode N) := hseed _ (seed_wrap N)
  have hd (v : ℕ) : ∀ i ∈ deltaLabels N wrap v, P i := by
    intro i hi
    unfold deltaLabels at hi
    split_ifs at hi
    · have he : i = wrapNode N := by simpa using hi
      simpa only [he] using hw
    · simp at hi
  have hall := five_phases N hN (fun v s => P (node N v s))
    (hseed _ (seed_zero2 N)) (hseed _ (seed_last4 N)) (hseed _ (seed_last0 N))
    (fun j hj hjN => by
      have he : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
      simpa only [he] using hseed _ (seed_odd N (j - 1) (by omega)))
    (fun j hj hjN => by
      have he : 2 * (j - 1) + 2 = 2 * j := by omega
      simpa only [he] using hseed _ (seed_even N (j - 1) (by omega)))
    (by
      intro v hv h5 h1
      apply hclosed
      rw [rules_node0 N wrap v hv]
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact hd v j hj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> assumption)
    (by
      intro v hv h0 h2
      apply hclosed
      rw [rules_node1 N wrap v hv]
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> assumption)
    (by
      intro v hv h1 h3
      apply hclosed
      rw [rules_node2 N wrap v hv]
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> assumption)
    (by
      intro v hv h2 h4
      apply hclosed
      rw [rules_node3 N wrap v hv]
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> assumption
      · exact hd (X v) j hj)
    (by
      intro v hv h3 h5
      apply hclosed
      rw [rules_node4 N wrap v hv]
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> assumption)
    (by
      intro v hv h4 h0
      apply hclosed
      rw [rules_node5 N wrap v hv]
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> assumption)
  intro i
  cases i with
  | inr u => cases u; exact hw
  | inl p =>
    rcases p with ⟨v, s⟩
    simpa only [node_val] using hall v.val (by have := v.isLt; omega) s.val s.isLt

/-- The product word is computed by synchronous scans; no witness is selected by choice. -/
def certificate (wrap : Fin (2 * N + 1) → Bool) (i : Node N) : List (Node N) :=
  UpperScan.certificate (seedLabels N) (rules N wrap) i

/-- The fixed number of rounds includes all six columns and the wrap label. -/
theorem certificate_fuel : Fintype.card (Node N) + 1 = 6 * (2 * N + 1) + 2 := by
  simp only [Node, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  omega

section Generation
variable {M : Type*} [Monoid M]

/-- The actual ordered word is nonempty, uses only the prescribed seeds, and evaluates correctly. -/
theorem certificate_spec (hN : 1 ≤ N) (wrap : Fin (2 * N + 1) → Bool)
    (f : Node N → M) (hrule : ∀ i, ((rules N wrap i).map f).prod = f i) (i : Node N) :
    certificate N wrap i ≠ [] ∧ (∀ a ∈ certificate N wrap i, a ∈ seedLabels N) ∧
      ((certificate N wrap i).map f).prod = f i :=
  UpperScan.certificate_spec (seedLabels N) (rules N wrap) f
    (rules_complete N hN wrap) (rules_nonempty N wrap) hrule i

/-- Nonempty positive generation follows from the computed product certificates. -/
theorem positive_generation (hN : 1 ≤ N) (wrap : Fin (2 * N + 1) → Bool)
    (f : Node N → M) (hrule : ∀ i, ((rules N wrap i).map f).prod = f i) :
    ∀ i, f i ∈ F2ZPositiveCone.PosGen (f '' (seedLabels N : Set (Node N))) := by
  intro i
  have h := certificate_spec N hN wrap f hrule i
  refine ⟨(certificate N wrap i).map f, ?_, ?_, h.2.2⟩
  · simpa using h.1
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact ⟨j, h.2.1 j hj, rfl⟩

end Generation

section Evaluation
variable {M : Type*} [Monoid M]

def value (E : Fin (2 * N + 1) → Fin 6 → M) (W : M) : Node N → M
  | Sum.inl (v, s) => E v s
  | Sum.inr _ => W

def extendedE (E : Fin (2 * N + 1) → Fin 6 → M) (v s : ℕ) : M :=
  E (vertex N v) ⟨s % 6, by omega⟩

def deltaValue (wrap : Fin (2 * N + 1) → Bool) (W : M) (v : ℕ) : M :=
  if wrap (vertex N v) then W else 1

omit [Monoid M] in
@[simp] theorem value_node (E : Fin (2 * N + 1) → Fin 6 → M) (W : M) (v s : ℕ) :
    value N E W (node N v s) = extendedE N E v s := rfl

@[simp] theorem deltaLabels_value (E : Fin (2 * N + 1) → Fin 6 → M)
    (wrap : Fin (2 * N + 1) → Bool) (W : M) (v : ℕ) :
    ((deltaLabels N wrap v).map (value N E W)).prod = deltaValue N wrap W v := by
  unfold deltaLabels deltaValue
  split_ifs <;> simp [value, wrapNode]

/-- Source-specific factor identities discharge these six hypotheses; the scanner preserves their order. -/
theorem rules_value (E : Fin (2 * N + 1) → Fin 6 → M)
    (wrap : Fin (2 * N + 1) → Bool) (W : M)
    (r0 : ∀ v, v ≤ 2 * N → extendedE N E v 0 =
      deltaValue N wrap W v * extendedE N E (theta N (theta N v)) 5 * extendedE N E (Y N v) 1)
    (r1 : ∀ v, v ≤ 2 * N → extendedE N E v 1 = extendedE N E v 0 * extendedE N E (X v) 2)
    (r2 : ∀ v, v ≤ 2 * N → extendedE N E v 2 = extendedE N E v 1 * extendedE N E (theta N v) 3)
    (r3 : ∀ v, v ≤ 2 * N → extendedE N E v 3 =
      extendedE N E v 2 * extendedE N E (A N v) 4 * deltaValue N wrap W (X v))
    (r4 : ∀ v, v ≤ 2 * N → extendedE N E v 4 = extendedE N E v 3 * extendedE N E (C N v) 5)
    (r5 : ∀ v, v ≤ 2 * N → extendedE N E v 5 = extendedE N E v 4 * extendedE N E (thetaInv N v) 0) :
    ∀ i, ((rules N wrap i).map (value N E W)).prod = value N E W i := by
  intro i
  cases i with
  | inr u => cases u; simp [rules, value, wrapNode]
  | inl p =>
    rcases p with ⟨v, s⟩
    have hv : v.val ≤ 2 * N := by have := v.isLt; omega
    have he (s : Fin 6) : value N E W (Sum.inl (v, s)) = extendedE N E v.val s.val := by
      rw [← node_val]; rfl
    rw [he]
    fin_cases s
    · simpa [rules, List.prod_append, mul_assoc] using (r0 v.val hv).symm
    · simpa [rules] using (r1 v.val hv).symm
    · simpa [rules] using (r2 v.val hv).symm
    · simpa [rules, List.prod_append, mul_assoc] using (r3 v.val hv).symm
    · simpa [rules] using (r4 v.val hv).symm
    · simpa [rules] using (r5 v.val hv).symm

end Evaluation
end Upper
end F2nZPositiveCone
