# Errata of *On the optimality of coin-betting for mean estimation*

Errors found in the paper while formalizing it, with their corrections. Each entry gives where the
error is (the revision of the paper, the result, the page or equation), the error, the correction,
the declarations that state the corrected form, the kind of error and when it was found. Entries
are numbered `E1`, `E2`, … and never renumbered.

## E1. Proposition 2: the point `x = μ` need not belong to `X`

- **Where:** arXiv:2412.02640v4, proof of Proposition 2, Appendix A.1, second claim.
- **Error:** for `α ≠ 0` the proof takes `x_α = μ`, where `E^H_α(μ) = e^{-α²/8} < 1 = E_λ(μ)`. The
  standing assumption only asks that `X` be a Borel subset of `[0, 1]` containing `0` and `1`, so
  `μ` need not be a point of `X` (for instance `X = {0, 1}`).
- **Correction:** the claim holds for every such `X`, with a point of `{0, 1} ⊆ X`. If
  `E^H_α ≥ E_λ` on `{0, 1}`, then under the law `P` of mean `μ` supported on `{0, 1}`, which
  belongs to `H_μ`, `E_P[E^H_α] ≥ E_P[E_λ] = 1`. For `α ≠ 0` this contradicts the strict form of
  Hoeffding's lemma for a Bernoulli law: its centred log-moment generating function `ψ` has
  `ψ'' = p (1 - p) ≤ 1/4` with equality at a single point, so `ψ(α) < α²/8`. For `α = 0`,
  `E^H_0 = 1 < max(E_λ(0), E_λ(1))` since `λ ≠ 0`.
- **Lean:** `Clerico2025Optimality.proposition_2` states the proposition as in the paper; its proof
  follows the correction, with the strict Hoeffding lemma
  `Real.one_sub_mul_exp_add_mul_exp_lt_exp_sq_div_eight`.
- **Kind:** gap in the proof.
- **Found:** phase-1 statement check, 2026-12-11.

## E2. §6.2: the i.i.d. and conditional nulls agree for one round

- **Where:** arXiv:2412.02640v4, §6.2 ("A remark on the i.i.d. case"), first paragraph.
- **Error:** the paper states that `Ê_μ^T` and `E_μ^T` cannot coincide "unless `X` has only two
  elements", for a horizon `T` that is otherwise arbitrary. For `T = 1` the two nulls are the same
  set `H_μ`, so the coin-betting class is optimal for both, whatever `X`.
- **Correction:** the claim needs `T ≥ 2`.
- **Lean:** `Clerico2025Optimality.remark_iid_not_optimal` assumes `2 ≤ T`.
- **Kind:** missing hypothesis.
- **Found:** phase-1 statement check, 2026-12-11.

## E3. Appendix A.2: typos in the computation

- **Where:** arXiv:2412.02640v4, §6.2 and Appendix A.2 ("Characterising the e-variables for
  `Ĥ_{1/2}^2` with `X = {0, 1/2, 1}`").
- **Error:** three typos. In §6.2 the e-variables are functions on `{0, 1/2, 0}²`, which should be
  `{0, 1/2, 1}²`. In Appendix A.2 the expectation is written
  `(ξ₀ + ξ₂ - 2ξ₁)q² - 2(ξ₀ - ξ₁)q + ξ₂`; expanding `q²ξ₀ + 2q(1 - q)ξ₁ + (1 - q)²ξ₂` gives the
  linear term `-2(ξ₂ - ξ₁)q`. Accordingly the maximizer is `q* = (ξ₂ - ξ₁) / (ξ₀ - ξ₁ + ξ₂ - ξ₁)`
  and the maximum is `ξ₂ + (ξ₁ - ξ₂)² / (2ξ₁ - ξ₀ - ξ₂)`, where the paper writes
  `ξ₂(ξ₁ - ξ₀)² / (2ξ₁ - ξ₀ - ξ₂)`.
- **Correction:** with the corrected maximum, the condition that it is at most `1` reads
  `(ξ₁ - 1)² ≤ (1 - ξ₀)(1 - ξ₂)`, which is the paper's final constraint
  `ξ₁ ≤ 1 + √((1 - ξ₀)(1 - ξ₂))` when `ξ₁ > 1`. The characterization stated by the paper is right.
- **Lean:** `Clerico2025Optimality.appendix_b_isEVar_iff` states the paper's characterization.
- **Kind:** typo.
- **Found:** phase-1 statement check, 2026-12-11.

## E4. §6.2: the example `4 · 𝟙{(1, 1/2)}` is not maximal

- **Where:** arXiv:2412.02640v4, §6.2, end of the second paragraph: "The function that equals `4`
  on `x² = (1, 1/2)`, and `0` everywhere else, is an example of a (maximal) e-variable for
  `Ĥ_{1/2}^2`, which is not an e-variable for `H_{1/2}^2`."
- **Error:** the function is an e-variable for `Ĥ_{1/2}^2` and not one for `H_{1/2}^2`, but it is
  not maximal: `4 · 𝟙{(1, 1/2)} + 4 · 𝟙{(1/2, 1)}` has mean `4q(1 - q) ≤ 1` under the i.i.d. law
  `P_q` of Appendix A.2, for every `q`, so it is a strictly larger e-variable. By the paper's own
  description of the optimal class (`ξ₁ = 1 + √((1 - ξ₀)(1 - ξ₂))` with `ξ₀, ξ₂ < 1`), the function
  has `ξ₀ = ξ₂ = 0` and `ξ₁ = 1 < 2`.
- **Correction:** `8 · 𝟙{(1, 1/2)}` (with `ξ₀ = ξ₂ = 0` and `ξ₁ = 2`) is a maximal e-variable for
  `Ĥ_{1/2}^2`, and not an e-variable for `H_{1/2}^2`: under the law with `X₁` uniform on `{0, 1}`
  and `X₂ = 1/2`, which has conditional mean `1/2` at both rounds, its mean is `4`.
- **Lean:** `Clerico2025Optimality.appendix_b_example` states both facts: the paper's function is
  an e-variable for `Ĥ_{1/2}^2`, not maximal and not an e-variable for `H_{1/2}^2`; the corrected
  function is maximal and not an e-variable for `H_{1/2}^2`.
- **Kind:** false statement.
- **Found:** phase-1 statement check, 2026-12-11.

## E5. Proposition 4: the Borel sets of the proof must be nested

- **Where:** arXiv:2412.02640v4, Appendix A.5, proof of Proposition 4, first paragraph (simple
  functions).
- **Error:** for `u ≤ l` with values in `{φ₁ < ⋯ < φ_N}`, the proof takes by Lusin's theorem, for
  each `i`, a Borel set `B_i` with `U_i = {u ≥ φ_i} ⊆ B_i ⊆ L_i = {l ≥ φ_i}`, sets `D_N = B_N` and
  `D_i = B_i \ B_{i+1}`, and states that `f = ∑ φ_i 𝟙_{D_i}` satisfies `u ≤ f ≤ l`. The sets `B_i`
  are chosen separately and need not be nested, so the sets `D_i` need not be disjoint. On the
  one-point space `{z}` with `u = 1`, `l = 3` and the values `{1, 2, 3}`, the choice
  `B₁ = B₃ = {z}`, `B₂ = ∅` is allowed, and gives `f(z) = 1 + 3 = 4 > l(z)`.
- **Correction:** replace `B_i` by `⋃_{j ≥ i} B_j`, which is Borel, contains `U_i`, and is contained
  in `L_i` since `L_j ⊆ L_i` for `j ≥ i`. These sets are nested, and `f(z) = φ_i` for the largest
  `i` with `z ∈ B_i`. Then `f(z) ≤ l(z)` since `z ∈ L_i`, and `u(z) = φ_j` gives `z ∈ U_j ⊆ B_j`,
  so `j ≤ i` and `u(z) ≤ f(z)`. The proposition holds as stated.
- **Lean:** `MeasureTheory.UpperSemiAnalytic.exists_measurable_between` proves a more general form
  by another route, with one Borel set for each rational level and no simple functions.
- **Kind:** gap in the proof.
- **Found:** round of 2026-12-12 (proofs of Theorems 2 and 3).

## E6. Theorem 3: wrong sign in the lower semi-analytic bound

- **Where:** arXiv:2412.02640v4, Appendix A.4.2, proof of Theorem 3, definition of the function `l`
  on the set `S`.
- **Error:** `l(x^{T-1})` is defined as the infimum, over `τ`, `Q` and `y < μ`, of
  `(1 / (μ - y)) (E_Q[E_τ^{(x^{T-1}, y)}] / E_{λ^{T-1}}(x^{T-1}) - 1)`. For `y < μ` the bound
  `E_Q[E_τ^{(x^{T-1}, y)}] ≤ E_{λ^{T-1}}(x^{T-1}) (1 + λ (y - μ))` reads
  `λ ≤ (1 / (μ - y)) (1 - E_Q[E_τ^{(x^{T-1}, y)}] / E_{λ^{T-1}}(x^{T-1}))`, with the opposite sign.
  With the printed sign, the inequality `u ≤ l` that the proof uses fails: if `E` is the wealth
  process of a constant bet `λ > 0` and `λ^{T-1}` is that bet, then `l = -λ < λ = u`.
- **Correction:** define `l` with `1 - E_Q[E_τ^{(x^{T-1}, y)}] / E_{λ^{T-1}}(x^{T-1})` inside the
  infimum, as the paper does for `T = 2` in the proof of Theorem 2 (Appendix A.3). The rest of the
  argument then holds.
- **Lean:** `Clerico2025Optimality.theorem_3` states the theorem as in the paper; its proof goes
  through the general theorem `ProbabilityTheory.isEProcess_condMeanNull_iff`, which does not use
  `u` and `l`.
- **Kind:** typo.
- **Found:** round of 2026-12-12 (proofs of Theorems 2 and 3).

## E7. Typos in Section 6 and in the proofs of Theorems 1–3 and of Lemmas 4–5

- **Where:** arXiv:2412.02640v4, at the places given below.
- **Error** and **Correction**, in the order of the paper:
  - Section 4, proof of Theorem 1: "there are `u₀ < μ` and `u₁ < μ`" should be "`u₀ < μ` and
    `u₁ > μ`".
  - §6.1, second paragraph: `M_T(x^T) = ∏_{t=1}^n E_t(x_t)` should be a product up to `T`.
  - §6.2, second paragraph: "all the e-variables in `E_{1/2}^T` satisfy `ξ₀ = ξ₁ = ξ₂ = 1`" should be
    about the coin-betting class `E_{1/2}^{cb,T}`: the e-variable `0` is in `E_{1/2}^T`, with
    `ξ₀ = ξ₁ = ξ₂ = 0`.
  - Appendix A.3, proof of Theorem 2, second paragraph: "`Ẽ_t = 0` for `t ≠ 0`" should be "for
    `t ≠ T`".
  - Appendix A.4.2, Lemma 5: the functions `E_t^x` have values in `[0, +∞)`, not in `I_μ`. The same
    holds for the functions `E_s^{x^t}` in the proof of Theorem 3, whose domain is `X^s`, not
    `X^{s-1}`.
  - Appendix A.4.2, proof of Theorem 3, first paragraph: "for some `t ≥ t`" should be "for some
    `t ≥ 1`".
  - Appendix A.4.3, equation (A.2): after `a₂`, the branch of weight `W(b₃, b₄)` goes to `b₃`, so the
    last two terms are `W(c₅, c₆) f₃(a₂, b₃, c₅) + (1 - W(c₅, c₆)) f₃(a₂, b₃, c₆)`, where the paper
    writes `f₃(a₂, b₄, c₅)` twice.
- **Lean:** no statement is affected.
- **Kind:** typo.
- **Found:** round of 2026-12-12 (proofs of Theorems 2 and 3).
