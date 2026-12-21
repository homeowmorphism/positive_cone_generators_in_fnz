module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Tactic
public import F2ZPositiveCone.Basic

@[expose] public section

/-!
# From seven generators to four

`T` is the seven-element set from the original construction. `S` keeps its entries
`t0`, `t2`, `t4`, and `tB`, renamed `s1`, `s2`, `s3`, and `s4`.

The mathematical step is just three identities: `t1_product`, `t3_product`, and
`t5_product`. They express the discarded entries as nonempty products of entries of `S`.
The two inclusions then give `PosGen_S_eq_T`. Normal-form and cardinality checks are
collected at the end, so they do not interrupt this generation argument.
-/

namespace F2ZPositiveCone

/-! ## The group and the two generating sets -/

/-- The actual free group of rank two times the infinite cyclic group. -/
abbrev G := FreeGroup (Fin 2) × Multiplicative ℤ

def x : G := (FreeGroup.of 0, 1)
def y : G := (FreeGroup.of 1, 1)
def z : G := (1, Multiplicative.ofAdd 1)

def t0 : G := x
def t1 : G := y * x * z⁻¹
def t2 : G := x⁻¹ * y * x * z⁻¹
def t3 : G := x⁻¹ * y⁻¹ * x⁻¹ * y * x
def t4 : G := x⁻¹ * y⁻¹ * z ^ 2
def t5 : G := x⁻¹ * y⁻¹ * x * z ^ 2
def tB : G := y⁻¹ * x⁻¹ * y * x * z⁻¹

def s1 : G := t0
def s2 : G := t2
def s3 : G := t4
def s4 : G := tB

def T : Finset G := {t0, t1, t2, t3, t4, t5, tB}
def S : Finset G := {s1, s2, s3, s4}

/-! ## Recovering the three discarded generators -/

theorem t0_product : t0 = s1 := rfl
theorem t1_product : t1 = s1 * s2 := by
  apply Prod.ext <;> simp [t1, s1, s2, t0, t2, x, y, z, mul_assoc]
theorem t2_product : t2 = s2 := rfl
theorem t3_product : t3 = s2 * s3 * s4 := by
  apply Prod.ext <;>
    norm_num [t3, s2, s3, s4, t2, t4, tB, x, y, z, mul_assoc]
  group
theorem t4_product : t4 = s3 := rfl
theorem t5_product : t5 = s3 * s1 := by
  apply Prod.ext <;> simp [t5, s3, s1, t4, t0, x, y, z, mul_assoc]
theorem tB_product : tB = s4 := rfl

/-! ## The two inclusions and equality of generated semigroups -/

theorem S_subset_T : (S : Set G) ⊆ (T : Set G) := by
  intro g hg
  simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [T, s1, s2, s3, s4]

theorem T_subset_posGen_S : (T : Set G) ⊆ PosGen (S : Set G) := by
  have s1_mem : s1 ∈ PosGen (S : Set G) := subset_posGen (by simp [S])
  have s2_mem : s2 ∈ PosGen (S : Set G) := subset_posGen (by simp [S])
  have s3_mem : s3 ∈ PosGen (S : Set G) := subset_posGen (by simp [S])
  have s4_mem : s4 ∈ PosGen (S : Set G) := subset_posGen (by simp [S])
  intro g hg
  simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s1_mem
  · rw [t1_product]; exact posGen_mul s1_mem s2_mem
  · exact s2_mem
  · rw [t3_product]; exact posGen_mul (posGen_mul s2_mem s3_mem) s4_mem
  · exact s3_mem
  · rw [t5_product]; exact posGen_mul s3_mem s1_mem
  · exact s4_mem

theorem PosGen_S_eq_T : PosGen (S : Set G) = PosGen (T : Set G) := by
  apply Set.Subset.antisymm
  -- Every retained generator was already in the original set.
  · exact posGen_mono S_subset_T
  -- Replace every discarded generator by its displayed positive product.
  · exact posGen_le T_subset_posGen_S

/-! ## Normal forms and distinctness certificates -/

/-- Reduced free word together with the full (unbounded) integer coordinate. -/
def normalCoordinates (g : G) : List (Fin 2 × Bool) × ℤ :=
  (g.1.toWord, Multiplicative.toAdd g.2)

theorem normalCoordinates_injective : Function.Injective normalCoordinates := by
  intro a b h
  apply Prod.ext
  · exact FreeGroup.toWord_injective (congrArg Prod.fst h)
  · apply Multiplicative.toAdd.injective
    exact congrArg (fun p : List (Fin 2 × Bool) × ℤ => p.2) h

theorem t0_normal : normalCoordinates t0 = ([(0, true)], 0) := rfl
theorem t1_normal : normalCoordinates t1 = ([(1, true), (0, true)], -1) := rfl
theorem t2_normal : normalCoordinates t2 =
    ([(0, false), (1, true), (0, true)], -1) := rfl
theorem t3_normal : normalCoordinates t3 =
    ([(0, false), (1, false), (0, false), (1, true), (0, true)], 0) := rfl
theorem t4_normal : normalCoordinates t4 = ([(0, false), (1, false)], 2) := rfl
theorem t5_normal : normalCoordinates t5 =
    ([(0, false), (1, false), (0, true)], 2) := rfl
theorem tB_normal : normalCoordinates tB =
    ([(1, false), (0, false), (1, true), (0, true)], -1) := rfl

theorem normalCoordinates_reduced (g : G) :
    FreeGroup.IsReduced (normalCoordinates g).1 := FreeGroup.isReduced_toWord

theorem T_card : T.card = 7 := by decide
theorem S_card : S.card = 4 := by decide

end F2ZPositiveCone
