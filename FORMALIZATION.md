# Scope of the Lean proofs

This project formalizes selected arguments in *Discount-Optimal Parameter Control and Evaluation Complexity of the (1+(λ,λ)) GA on OneMax*. The proofs cover finite transition kernels, analytic estimates and exact comparisons at distance one. A complete derivation from the bit-string sampling procedure to all three theorems remains open.

## What the kernel computes directly

At distance one, `OneMax.ExactLast.proposition_one_last` identifies the unique optimal action on the grid of powers of two below each problem size.

| Problem size | Discount 0.99 | Discount 0.995 |
| ---: | ---: | ---: |
| 50 | 1 | 8 |
| 100 | 1 | 8 |
| 200 | 1 | 16 |
| 300 | 1 | 16 |

Lean evaluates integer expressions for equations (1), (5) and (8) without reading the numerical tables. `OneMax.ExactLast.better_sound` proves that the integer comparison implies the corresponding inequality between real discounted values. Deriving the encoded probabilities from the sampling algorithm remains a separate task.

## Theorem coverage

- **Theorem 1, uniform cost expansion.** `OneMax.Drift.expansion_from_occupations` derives the logarithmic expansion from progress moments, bounds on spending in each distance interval, a stopping-time identity and the remaining-cost estimate in (16). `OneMax.Bellman.Model.excess_from_gain` proves the long-horizon bound for deterministic stationary policies under one-step gain bounds. `OneMax.Horizon.linear_iff` derives the linear-cost criterion from the expansion and a linear lower bound. The project still needs to establish all these inputs jointly for the GA and cover randomization among tied optimal actions.
- **Theorem 2, strict optimality.** `OneMax.SmallAction.strict_optimality` proves strict preference for action 1 when $n(1-\gamma)^2\ge100$, given a fixed point for that policy and the hypotheses in `OneMax.SmallAction.Inputs`. These include coupling, progress and hitting-probability bounds that still require a full derivation from the genetic operators.
- **Theorem 3, last-state threshold.** `OneMax.Threshold.Grid.finite_threshold` proves the unique horizon at which action 1 ties a larger action, under the grid assumptions and the existence of a competitor with $s_m>c_m s_1$. `OneMax.Threshold.Grid.threshold_of_scalar_limits` derives (7) assuming coverage, tail bounds and limits for the one-generation probabilities and costs. The binomial derivation of those limits remains open in Lean.

## Numerical certificates

`OneMax.Certificate.certify` proves a sufficient residual criterion for strict optimality. `OneMax.Certificate.cost_enclosure` bounds the error in the initial mean cost. For the 2,600 state–discount pairs across four sizes and four discounts, external programs compute the transition bounds and residuals. `OneMax.FiniteData.archivedChecks` checks the supplied integer summaries, including the gap bounds, policy patterns and rounding in Table 2. Lean does not independently reconstruct the full transition matrices or the floating-point savings in Table 3.

## Inspect the assumptions

From the Lean project directory with dependencies available, run the following commands.

```sh
lake build
lake env lean Review.lean
lake env lean Audit.lean
```

`Review.lean` displays theorem statements and hypotheses. `Audit.lean` lists axiom dependencies. Mathematical hypotheses appear in the statements, so the axiom list alone cannot establish coverage of the manuscript.
