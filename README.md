# The number of generators of a positive cone of Fₙ × ℤ

This Lean 4/Mathlib project proves the last assertion of Theorem 1.1 of
Hang Lu Su's
[*The minimum number of generators of a positive cone in Fₙ × ℤ*](https://hexagonmath.org/2612.06051v1),
an addendum to
[*Finitely generated positive cones in Fₙ × ℤ*](https://arxiv.org/abs/2608.31103):
the minimum number of semigroup generators of a positive cone of `Fₙ × ℤ` is
`n + 2`, for every even `n ≥ 2`.

## Submitted statements

[Challenge.lean](FnZMinGenerators/Challenge.lean) states two claims using Mathlib and one
explicit definition. A strict positive cone is a subsemigroup excluding the
identity such that every nonidentity element or its inverse belongs to it.
Generation uses `Subsemigroup.closure`, so products are nonempty.

```lean
-- Palomar.card_ge_of_isPositiveCone
∀ n : ℕ, 1 ≤ n → ∀ S : Finset (FreeGroup (Fin n) × Multiplicative ℤ),
  IsPositiveCone (Subsemigroup.closure (S : Set _)) → n + 2 ≤ S.card

-- Palomar.exists_isPositiveCone_card_eq
∀ n : ℕ, 2 ≤ n → Even n →
  ∃ S : Finset (FreeGroup (Fin n) × Multiplicative ℤ), S.card = n + 2 ∧
    IsPositiveCone (Subsemigroup.closure (S : Set _))
```

[Solution.lean](FnZMinGenerators/Solution.lean) repeats the definition and proves both claims
from the library. It does not import the Challenge. The Challenge's two
deliberate `sorry` declarations are statement placeholders for Comparator;
[comparator.json](comparator.json) selects their proved counterparts. Both
modules sit under `FnZMinGenerators/` because the dependency also has root
modules named `Challenge` and `Solution`.

The second statement is weaker than Theorem 1.1(1) of the addendum. It says
that some positive cone has `n + 2` generators. It does not say that this cone
is the cone `K ∩ P_H` of arXiv:2608.31103, because that would need the whole
subgroup tower in the Challenge. The library does prove it for that cone: see
`FnZMinGenerators.isPositiveCone_closure_S` and `F2nZPositiveCone.posGen_S`.

## Where the proofs are

| Result | Module |
|---|---|
| Lemma 4.1 of the addendum, for any group mapping to `ℚ^r` with spanning image | [FnZMinGenerators/LowerBound.lean](FnZMinGenerators/LowerBound.lean), `card_ge_of_isPositiveCone_of_span` |
| The lower bound `n + 2` for `Fₙ × ℤ` | same file, `card_ge_of_isPositiveCone` |
| The `2k + 2` elements `S k` generate the restricted cone `Q k` of `F₂ₖ × ℤ` | [F2nZPositiveCone/Main.lean](F2nZPositiveCone/Main.lean), `posGen_S` |
| `Q k` is a positive cone | [FnZMinGenerators/Existence.lean](FnZMinGenerators/Existence.lean), `isPositiveCone_closure_S` |
| `⟨a, b⟩⁺` is a positive cone of `Γ₂` | dependency `FnZPositiveCones`, `baseCone` |

`F2ZPositiveCone` treats `F₂ × ℤ` and `F2nZPositiveCone` treats every even
rank. Both write the rank as `2n`; `FnZMinGenerators` and the addendum write
it as `n`. They were developed in a private repository and are copied here.
The only change is the file header: 29 files that were not Lean modules now
begin with `module`, use `public import`, and open an
`@[expose] public section`.

`posGen_S` treats rank two separately, as the addendum does. For `F₂ × ℤ` it
uses `F2ZPositiveCone.T_subset_posGen_S`, which recovers three of the seven
generators from the other four by explicit product identities. For even ranks
at least four it uses the five-phase scan of
[F2nZPositiveCone/Upper.lean](F2nZPositiveCone/Upper.lean).

`Existence.lean` joins them to the
[formalization of arXiv:2608.31103](https://github.com/homeowmorphism/finitely-generated-positive-cones-in-fnz),
registered in the Palomar Registry as
[PALOMAR-2026-10-12-000004](https://palomar-registry.org/entry?id=PALOMAR-2026-10-12-000004&version=1).
The two projects define `Γ₂ = ⟨a, b | ba²b = a⟩` separately, so it moves the
base-cone theorem across the evident pair of homomorphisms, then restricts it
to `K` and transports it to `F₂ₖ × ℤ`.

## Verification

The Lean version is pinned in [lean-toolchain](lean-toolchain). Mathlib and the
formalization of arXiv:2608.31103 are pinned by commit in
[lakefile.lean](lakefile.lean) and [lake-manifest.json](lake-manifest.json).
With Lean installed, run:

```bash
bash scripts/verify_palomar.sh --build-only
lake env lean audit/Axioms.lean
```

The first command checks the submission structure, builds the libraries,
Challenge and Solution, then checks that the submitted proofs use only
`propext`, `Classical.choice` and `Quot.sound`. Warnings for the two Challenge
placeholders are expected. The second prints the axioms of the submitted
theorems and of the library results behind them.

On Linux with `bubblewrap`, `bash scripts/verify_palomar.sh` also runs
sandboxed Comparator with the toolchain's independent kernels. The
[Lean and Comparator workflow](.github/workflows/lean.yml) runs this on pushes
to `palomar/**` branches, and works while the repository is private.

The [Palomar preflight workflow](.github/workflows/palomar.yml) runs the
official full verifier for an exact publicly fetchable commit. It does not
submit or register the result.

`audit/StatementsSolution.lean` and `audit/StatementsChallenge.lean` print the
definition and both theorem types with `pp.all`; the two outputs are
identical. This is a printed-term check with one kernel, not Comparator's
check.

## Provenance

[formalization.yaml](formalization.yaml) records sources, scope, proof
differences, authorship and AI involvement. AI agents developed the formal
proofs. Codex (`gpt-6-astra`, by the author's recollection) developed
`F2ZPositiveCone` and `F2nZPositiveCone` in October 2026. Claude Code
(Claude Fable 5.2) wrote `LowerBound.lean`, `Existence.lean`, the Challenge
and the Solution, added the module headers, and prepared this repository in
December 2026.
