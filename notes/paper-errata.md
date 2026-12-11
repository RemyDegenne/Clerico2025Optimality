# Errata of *On the optimality of coin-betting for mean estimation*

Errors found in the paper while formalizing it, with their corrections. Each entry gives where the
error is (the revision of the paper, the result, the page or equation), the error, the correction,
the declarations that state the corrected form, the kind of error and when it was found. Entries
are numbered `E1`, `E2`, … and never renumbered.

## E1. Proposition 2: the point `x = μ` need not belong to `X`

- **Where:** arXiv:2412.02640v4, proof of Proposition 2, Appendix A, second claim.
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

## E2. §5.2: the i.i.d. and conditional nulls agree for one round

- **Where:** arXiv:2412.02640v4, §5.2 ("A remark on the i.i.d. case"), first paragraph.
- **Error:** the paper states that `Ê_μ^T` and `E_μ^T` cannot coincide "unless `X` has only two
  elements", for a horizon `T` that is otherwise arbitrary. For `T = 1` the two nulls are the same
  set `H_μ`, so the coin-betting class is optimal for both, whatever `X`.
- **Correction:** the claim needs `T ≥ 2`.
- **Lean:** `Clerico2025Optimality.remark_iid_not_optimal` assumes `2 ≤ T`.
- **Kind:** missing hypothesis.
- **Found:** phase-1 statement check, 2026-12-11.

## E3. Appendix B: typos in the computation

- **Where:** arXiv:2412.02640v4, §5.2 and Appendix B ("Characterising the e-variables for
  `Ĥ_{1/2}^2` with `X = {0, 1/2, 1}`").
- **Error:** three typos. In §5.2 the e-variables are functions on `{0, 1/2, 0}²`, which should be
  `{0, 1/2, 1}²`. In Appendix B the expectation is written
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

## E4. §5.2: the example `4 · 𝟙{(1, 1/2)}` is not maximal

- **Where:** arXiv:2412.02640v4, §5.2, end of the second paragraph: "The function that equals `4`
  on `x² = (1, 1/2)`, and `0` everywhere else, is an example of a (maximal) e-variable for
  `Ĥ_{1/2}^2`, which is not an e-variable for `H_{1/2}^2`."
- **Error:** the function is an e-variable for `Ĥ_{1/2}^2` and not one for `H_{1/2}^2`, but it is
  not maximal: `4 · 𝟙{(1, 1/2)} + 4 · 𝟙{(1/2, 1)}` has mean `4q(1 - q) ≤ 1` under the i.i.d. law
  `P_q` of Appendix B, for every `q`, so it is a strictly larger e-variable. By the paper's own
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
