# Semi-analytic functions and Borel selection (area D)

Decisions taken in the round of 2026-12-11 that proved chapter `semianalytic.tex` (items R8–R10
of `PAPER_ROADMAP.md`), in `ForLMLExplore/MeasureTheory/Constructions/Polish/`.

## Spaces

Mathlib's `MeasureTheory.AnalyticSet` is defined on a topological space, so the semi-analytic
functions are too: `UpperSemiAnalytic f` for `f : α → β`, `α` any topological space and `β` any
order, asks that every `{x | c < f x}` be analytic. [Cle26c] works on standard Borel spaces; the
Lean statements take a Polish space with its Borel σ-algebra
(`[TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]`), which a standard
Borel space becomes with `upgradeStandardBorel`. Each lemma takes only what its proof uses: the
sandwich and Novikov's theorem hold in any Hausdorff space with measurable open sets.

No measurable-space notion of analytic set was introduced. The users of area D (the
semi-analyticity of the envelope, `prop:envelope-usa`, and the selection in `thm:eprocess-maj`)
work on finite products of a standard Borel space, which a Polish topology on the factor makes
Polish.

## Values

The levels `c` range over the whole codomain. For `EReal` this is the same as real levels
(`upperSemiAnalytic_iff_forall_coe`), and a real function is upper semi-analytic exactly when its
coercion to `EReal` is (`upperSemiAnalytic_coe_ereal_iff`).

The selection theorems take `EReal`-valued functions, which may be `⊥`. A real function on
`X × Y` with `Y ⊆ ℝⁿ` analytic is the case of its extension by `⊥`, so one statement covers
[Cle26c, Theorem 1] and [Cle26c, Corollary 1], and no subtype `X × Y` appears.

## Proofs that differ from [Cle26c]

- **Sandwich** ([Cle26c, Lemma 1]). At each rational `q`, Lusin's separation theorem gives a Borel
  `B q ⊇ {u > q}` disjoint from `{l < q}`, and `f x = sup {q | x ∈ B q}`
  (`exists_measurable_ereal_rat_le_le_of_analyticSet`). This replaces the reductions of [Cle26c]
  to indicators, simple and bounded functions. The same lemma, with other sets `P q` and `N q`,
  chooses the last coefficient in the induction step of the hyperplane selection, where [Cle26c]
  forms the semi-analytic functions `U` and `L` and applies the sandwich.
- **Novikov's separation** ([Kec95, Theorem 28.5]), which [Cle26c, Lemma 2] quotes. Proved as
  Mathlib proves Lusin's separation theorem, with one sequence `z : ℕ → ℕ` coding a point
  `k ↦ z (Nat.pair n k)` of the Baire space for each `n`; see the module docstring of
  `Novikov.lean`.
- **Hyperplane selection** ([Cle26c, Theorem 1]). On `Fin n → ℝ` with the dot product, by
  induction on `n`. The function is first made real by `max f (-y ⬝ᵥ y)` (the paper uses
  `-‖y‖²` off `Y`). The function `F` on the hyperplane is the supremum of the weighted averages
  over the pairs `y`, `y'` with `t' ≤ 0 ≤ t`, not both zero: the pairs with `t = 0` give `f`
  itself, so the maximum with `f` of [Cle26c] is not needed.
- **Linear selection** ([Cle26c, Corollary 2]). With `h (x, z) = ⨆ t > 0, t * f (x, t⁻¹ • z)`
  instead of the cone `Γ` of [Cle26c]; the constant is removed by letting `t → ∞` in
  `t * f (x, y) ≤ h (x, t • y)`.
- **Feature selection** ([Cle26c, Corollary 3]). Through the coordinates of an orthonormal basis
  of `V`, so that the dot product is the inner product; the image of a superlevel set under the
  Borel map `(x, y) ↦ (x, κ (φ y))` is analytic (`AnalyticSet.image_of_measurable`).

No error of [Cle26c] was found.
