module

public import F2nZPositiveCone.Coordinates
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace F2nZPositiveCone

open scoped BigOperators

/-- Exponent sum of a specified free generator, at any rank. -/
def rankExponent (r : ℕ) (i : Fin r) : FreeGroup (Fin r) →* Multiplicative ℤ :=
  FreeGroup.lift (fun j => Multiplicative.ofAdd (if i = j then 1 else 0))

/-- Free exponent sums first, unchanged integer central coordinate last. -/
def rankQ (r : ℕ) : FreeGroup (Fin r) × Multiplicative ℤ →*
    Multiplicative (Fin (r + 1) → ℤ) where
  toFun g := Multiplicative.ofAdd
    (Fin.snoc (fun i => Multiplicative.toAdd (rankExponent r i g.1))
      (Multiplicative.toAdd g.2))
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem rankQ_surjective (r : ℕ) : Function.Surjective (rankQ r) := by
  intro v
  let w : FreeGroup (Fin r) :=
    (List.ofFn (fun i : Fin r => FreeGroup.of i ^ (Multiplicative.toAdd v i.castSucc))).prod
  refine ⟨(w, Multiplicative.ofAdd (Multiplicative.toAdd v (Fin.last r))), ?_⟩
  apply Multiplicative.toAdd.injective
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [rankQ]
  · simp [rankQ, w, map_list_prod, List.map_ofFn, List.prod_ofFn,
      rankExponent]

def x (n : ℕ) (i : Fin (2 * n)) : G n := (FreeGroup.of i, 1)
def z (n : ℕ) : G n := (1, Multiplicative.ofAdd 1)

def q (n : ℕ) : G n →* Multiplicative (Fin (2 * n + 1) → ℤ) := rankQ (2 * n)

theorem q_surjective (n : ℕ) : Function.Surjective (q n) := rankQ_surjective (2 * n)

theorem q_x (n : ℕ) (i : Fin (2 * n)) :
    q n (x n i) = Multiplicative.ofAdd (Fin.snoc (Pi.single i 1) 0) := by
  apply Multiplicative.toAdd.injective
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [q, rankQ, x]
  · simp [q, rankQ, x, rankExponent, Pi.single_apply, eq_comm]

theorem q_z (n : ℕ) :
    q n (z n) = Multiplicative.ofAdd (Fin.snoc (fun _ => 0) 1) := by
  apply Multiplicative.toAdd.injective
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [q, rankQ, z]

end F2nZPositiveCone
