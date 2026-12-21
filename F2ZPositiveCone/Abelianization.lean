module

public import F2ZPositiveCone.Coordinates

@[expose] public section

/-!
# The four generators fill the abelian quotient

The homomorphism `q` records the exponent sums of `x`, `y`, and `z`. Its target is
the integer lattice `ℤ³`, written in Lean as `Fin 3 → ℤ`: a function assigning an
integer to each of the three coordinate indices. `Multiplicative` changes only the
notation and algebraic interface, so addition of integer triples is written as
multiplication. This lets us use the same `PosGen` API in the group and its quotient.

For any target `(a, b, c)`, we first have `a*v1 + b*v2 - (b+c)*v4 = (a, b, c)`.
The images `v1`, …, `v4` sum to zero, so adding `m` copies of this relation gives
coefficients `(a + m, b + m, m, m - b - c)` for the same target.
Choosing `m = |a| + |b| + |c| + 1` makes all coefficients nonnegative and the third
one positive. The latter guarantees a **nonempty** word, even for the zero target.

The main result is `q_PosGen_S_surjective`, which supplies the surjectivity premise
in the lower-bound proof. `q_image_PosGen_S` states the same fact as an equality of sets.
-/

namespace F2ZPositiveCone

/-! ## Exponent sums and the four image vectors -/

/-- Integer exponent sum of one marked free generator. -/
def exponentSum (i : Fin 2) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun j => Multiplicative.ofAdd (if i = j then 1 else 0))

/-- The free exponent sums and the unbounded central integer coordinate. -/
def q : G →* Multiplicative (Fin 3 → ℤ) where
  toFun g := Multiplicative.ofAdd ![
    Multiplicative.toAdd (exponentSum 0 g.1),
    Multiplicative.toAdd (exponentSum 1 g.1),
    Multiplicative.toAdd g.2]
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    ext i
    fin_cases i <;> simp

def v1 : Fin 3 → ℤ := ![1, 0, 0]
def v2 : Fin 3 → ℤ := ![0, 1, -1]
def v3 : Fin 3 → ℤ := ![-1, -1, 2]
def v4 : Fin 3 → ℤ := ![0, 0, -1]

@[simp] theorem q_x : q x = Multiplicative.ofAdd ![1, 0, 0] := by
  apply Multiplicative.toAdd.injective
  ext i
  fin_cases i <;> simp [q, x, exponentSum]

@[simp] theorem q_y : q y = Multiplicative.ofAdd ![0, 1, 0] := by
  apply Multiplicative.toAdd.injective
  ext i
  fin_cases i <;> simp [q, y, exponentSum]

@[simp] theorem q_z : q z = Multiplicative.ofAdd ![0, 0, 1] := by
  apply Multiplicative.toAdd.injective
  ext i
  fin_cases i <;> simp [q, z, exponentSum]

@[simp] theorem q_s1 : q s1 = Multiplicative.ofAdd v1 := by simp [s1, t0, v1]
@[simp] theorem q_s2 : q s2 = Multiplicative.ofAdd v2 := by
  apply Multiplicative.toAdd.injective
  ext i
  fin_cases i <;> norm_num [s2, t2, v2, map_mul]
@[simp] theorem q_s3 : q s3 = Multiplicative.ofAdd v3 := by
  apply Multiplicative.toAdd.injective
  ext i
  fin_cases i <;> norm_num [s3, t4, v3, map_mul]
@[simp] theorem q_s4 : q s4 = Multiplicative.ofAdd v4 := by
  apply Multiplicative.toAdd.injective
  ext i
  fin_cases i <;> norm_num [s4, tB, v4, map_mul]

theorem vector_sum_zero : v1 + v2 + v3 + v4 = 0 := by decide

theorem integer_basis_x : Pi.single 0 (1 : ℤ) = v1 := by decide
theorem integer_basis_y : Pi.single 1 (1 : ℤ) = v2 - v4 := by decide
theorem integer_basis_z : Pi.single 2 (1 : ℤ) = -v4 := by decide

theorem neg_v1 : -v1 = v2 + v3 + v4 := by decide
theorem neg_v2 : -v2 = v1 + v3 + v4 := by decide
theorem neg_v3 : -v3 = v1 + v2 + v4 := by decide
theorem neg_v4 : -v4 = v1 + v2 + v3 := by decide

/-! ## Nonempty positive preimages -/

/-- Zero has the explicit nonempty four-letter preimage. -/
theorem q_zero_nonempty :
    s1 * s2 * s3 * s4 ∈ PosGen (S : Set G) ∧ q (s1 * s2 * s3 * s4) = 1 := by
  constructor
  · exact ⟨[s1, s2, s3, s4], by simp, by simp [S], by simp [mul_assoc]⟩
  · apply Multiplicative.toAdd.injective
    simpa only [map_mul, q_s1, q_s2, q_s3, q_s4, toAdd_mul,
      toAdd_ofAdd, toAdd_one] using vector_sum_zero

-- Padding by the zero-sum relation gives natural-number coefficients, with the
-- third coefficient strictly positive. Here `n • v` means the sum of `n` copies of `v`.
private theorem exists_nonnegative_coefficients (v : Fin 3 → ℤ) :
    ∃ n1 n2 n3 n4 : ℕ, 0 < n3 ∧
      n1 • v1 + n2 • v2 + n3 • v3 + n4 • v4 = v := by
  let a := v 0
  let b := v 1
  let c := v 2
  let m := |a| + |b| + |c| + 1
  have ha : -|a| ≤ a := neg_abs_le a
  have hb : -|b| ≤ b := neg_abs_le b
  have hb' : b ≤ |b| := le_abs_self b
  have hc' : c ≤ |c| := le_abs_self c
  have ha0 := abs_nonneg a
  have hb0 := abs_nonneg b
  have hc0 := abs_nonneg c
  have hm : 0 < m := by dsimp [m]; omega
  have h1 : 0 ≤ a + m := by dsimp [m]; omega
  have h2 : 0 ≤ b + m := by dsimp [m]; omega
  have h4 : 0 ≤ m - b - c := by dsimp [m]; omega
  let n1 := (a + m).toNat
  let n2 := (b + m).toNat
  let n3 := m.toNat
  let n4 := (m - b - c).toNat
  have hn1 : (n1 : ℤ) = a + m := Int.toNat_of_nonneg h1
  have hn2 : (n2 : ℤ) = b + m := Int.toNat_of_nonneg h2
  have hn3 : (n3 : ℤ) = m := Int.toNat_of_nonneg hm.le
  have hn4 : (n4 : ℤ) = m - b - c := Int.toNat_of_nonneg h4
  have hn3pos : 0 < n3 := by omega
  refine ⟨n1, n2, n3, n4, hn3pos, ?_⟩
  ext i
  fin_cases i <;> simp [v1, v2, v3, v4, hn1, hn2, hn3, hn4, a, b, c]
  ring

-- A product of four generator blocks is a nonempty positive word if its third
-- block is nonempty. The list below supplies the witness required by `PosGen`.
private theorem generator_blocks_mem (n1 n2 n3 n4 : ℕ) (h_nonempty : 0 < n3) :
    s1 ^ n1 * s2 ^ n2 * s3 ^ n3 * s4 ^ n4 ∈ PosGen (S : Set G) := by
  let L := List.replicate n1 s1 ++ List.replicate n2 s2 ++
    List.replicate n3 s3 ++ List.replicate n4 s4
  refine ⟨L, ?_, ?_, ?_⟩
  · intro he
    have hl := congrArg List.length he
    simp [L] at hl
    omega
  · intro g hg
    simp only [L, List.mem_append, List.mem_replicate] at hg
    rcases hg with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp [S]
  · simp [L, List.prod_append, List.prod_replicate, mul_assoc]

-- The exponent-sum map turns each generator block into the corresponding
-- nonnegative multiple of its image vector.
private theorem q_generator_blocks (n1 n2 n3 n4 : ℕ) :
    Multiplicative.toAdd (q (s1 ^ n1 * s2 ^ n2 * s3 ^ n3 * s4 ^ n4)) =
      n1 • v1 + n2 • v2 + n3 • v3 + n4 • v4 := by
  simp only [map_mul, map_pow, q_s1, q_s2, q_s3, q_s4,
    toAdd_mul, toAdd_pow, toAdd_ofAdd]

/-- Every integer triple is the image of a nonempty positive word in the four
generators: choose coefficients, form the word, and compute its image. -/
theorem q_PosGen_S_surjective : ∀ v : Fin 3 → ℤ,
    ∃ g ∈ PosGen (S : Set G), Multiplicative.toAdd (q g) = v := by
  intro v
  obtain ⟨n1, n2, n3, n4, h_nonempty, h_sum⟩ := exists_nonnegative_coefficients v
  refine ⟨s1 ^ n1 * s2 ^ n2 * s3 ^ n3 * s4 ^ n4,
    generator_blocks_mem n1 n2 n3 n4 h_nonempty, ?_⟩
  exact (q_generator_blocks n1 n2 n3 n4).trans h_sum

/-! ## Image equalities used by the minimality proof -/

theorem q_PosGen_T_surjective : ∀ v : Fin 3 → ℤ,
    ∃ g ∈ PosGen (T : Set G), Multiplicative.toAdd (q g) = v := by
  simpa only [← PosGen_S_eq_T] using q_PosGen_S_surjective

/-- The image statement includes zero, with no empty-product convention. -/
theorem q_image_PosGen_S : q '' PosGen (S : Set G) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨g, hg, hq⟩ := q_PosGen_S_surjective (Multiplicative.toAdd v)
  exact ⟨g, hg, Multiplicative.toAdd.injective hq⟩

theorem q_image_PosGen_T : q '' PosGen (T : Set G) = Set.univ := by
  rw [← PosGen_S_eq_T, q_image_PosGen_S]

/-- The four displayed vectors generate the entire integer lattice by nonempty sums,
written multiplicatively solely to reuse `PosGen`. -/
theorem vector_nonempty_sums_eq_univ :
    PosGen ({Multiplicative.ofAdd v1, Multiplicative.ofAdd v2,
      Multiplicative.ofAdd v3, Multiplicative.ofAdd v4} :
        Set (Multiplicative (Fin 3 → ℤ))) = Set.univ := by
  have himage : q '' (S : Set G) =
      {Multiplicative.ofAdd v1, Multiplicative.ofAdd v2,
        Multiplicative.ofAdd v3, Multiplicative.ofAdd v4} := by
    ext v
    simp [S]
  rw [← himage, posGen_image, q_image_PosGen_S]

end F2ZPositiveCone
