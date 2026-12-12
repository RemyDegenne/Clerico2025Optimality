# The i.i.d. remark and Appendix A.2 (area C, item R21)

Decisions of the round of 2026-12-11 (slot 3) that proved `remark_iid_maximal`,
`remark_iid_not_optimal`, `appendix_b_isEVar_iff` and `appendix_b_example`.

The declarations and files named after "Appendix B" formalize Appendix A.2 of v4; see the note on
section numbers in `notes/blueprint-outline.md`.

- **Shared facts on coin bets.** `Cle2025/CoinBettingWealth.lean` holds what the four proofs use
  and what Theorems 1–3 and Proposition 3 of [Cle25] can reuse: coin bets are exact e-variables
  for `H_μ` (`isExactEVar_coinBet`); coin-betting wealths are test martingales for LMLExplore's
  `sequentialNull` of `meanNull (↑) {μ}` (`isTestMartingale_coinBettingWealth`, from
  `isTestMartingale_prod_sequentialNull`), so they have mean `1` under every law of independent
  observations of mean `μ`; two-point laws of mean `μ`, their averages, and a single law of mean
  `μ` charging finitely many points (the footnote of [Cle25, §6.2], with iterated halves instead
  of the uniform average, which needs no finite sums of measures). Lemma 3 of [Cle25] can take its
  two-point laws from `exists_mem_meanNull_le_measure_singleton`.
- **`smul_add_smul_mem_meanNull`** is the case `S = {μ}`, weights `1/2`, of the convexity of
  `meanNull Φ S` for convex `S`. That general lemma belongs to R12
  (`ForLMLExplore/EValues/MeanNull/Basic.lean`); once it exists, this one can be derived from it.
- **`remark_iid_not_optimal`** is not proved through closed convex hulls, as in the paper, but by
  an explicit e-variable for the i.i.d. null that no coin-betting wealth dominates, for every
  `μ ∈ (0, 1)` and every third point `c ∈ X ∩ (0, 1)`: `4 c / μ² · 𝟙{ω 0 = 1, ω 1 = c}` when
  `c ≥ μ`, and `4 (1 - c) / (1 - μ)² · 𝟙{ω 0 = 0, ω 1 = c}` when `c < μ`. Under independent
  observations with laws `Q₀` (mean `μ` on `{0, 1}`) then `Q₁` (mean `μ` on `{0, c}` or `{c, 1}`),
  it has mean `4`, while every coin-betting wealth has mean `1`. This shows that the class is not
  even majorising. The example of Appendix A.2 is the case `μ = c = 1/2`, up to the constant.
- **`remark_iid_maximal`** does not use its hypothesis `hX : MeasurableSet X`: the subtype carries
  the induced σ-algebra, whether `X` is Borel or not. The statement is frozen, so `hX` stays, and
  the proof names it once (`have _ : MeasurableSet X := hX`) so that neither the unused-variable
  linter nor `unusedArguments` fires. The docstring and the blueprint say that it is not used.
- **`appendix_b_isEVar_iff`**, values in `ℝ≥0∞`: an infinite `ξ₀`, `ξ₁` or `ξ₂` makes both sides
  false (the mean is infinite at `q = 1`, `1/2` or `0`); otherwise the real computation applies,
  with the maximizer `q* = (ξ₁ - ξ₂) / (2 ξ₁ - ξ₀ - ξ₂)` when `ξ₁ > 1`, where the mean is
  `ξ₂ + q* (ξ₁ - ξ₂)`, and the inequality of arithmetic and geometric means for the converse.
