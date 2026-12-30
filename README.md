# Discount-optimal parameter control on OneMax

[Read the paper (PDF)](OneMax.pdf) · [Lean proof coverage](FORMALIZATION.md) · [Reproduce the tables](#reproduce-the-tables) · [View numerical results](replication/recompute.txt)

**How far ahead must a controller look to minimize the number of fitness evaluations?** On a 100-bit OneMax instance, raising the discount factor from 0.99 to 0.995 changes the optimal action at just one distance. The expected number of evaluations falls from 678.05 to 593.68. Both policies reach that distance with probability about 0.995.

This repository accompanies the research draft *Discount-Optimal Parameter Control and Evaluation Complexity of the (1+(λ,λ)) GA on OneMax*. The draft has not been peer reviewed. The [Lean 4 project](OneMax/) verifies selected results, with the remaining hypotheses documented separately.

## Two different horizons

The controller earns fitness gain minus evaluation cost, discounted once per generation. Performance counts every evaluation until the optimum is reached. The model conditions mutation lengths on being positive, shares one length among all mutants and completes each generation before testing for termination.

Let $H=(1-\gamma)^{-1}$ be the horizon in generations. For an integer action set containing every power of two through $\sqrt n$, the paper derives the following expansion from a uniform random start.

$$
J_\gamma=(e-1)n\ln(n/D)+O(n), \qquad D=\min\{n,\max\{1,H^2/n\}\}.
$$

- **One incorrect bit left.** The smallest action stops being uniquely optimal at a horizon of order $\sqrt n$.
- **The whole run.** Expected evaluation cost is linear if and only if $H=\Omega(n)$.

![Limiting evaluation cost divided by (e−1)n log n for polynomial horizons. The coefficient stays at one through exponent one half, then falls linearly to zero at exponent one.](figures/horizon.svg)

The graph assumes $H=n^\alpha$. A zero leading coefficient alone does not imply linear cost. For example, $H=n/\ln n$ gives a leading term of order $n\ln\ln n$.

## What changes at distance one?

For each size below, the grid consists of the powers of two strictly below $n$. The two policies agree at every distance above one. The last column reports the fraction of excess evaluation cost at 0.99 removed by switching to 0.995, relative to the undiscounted optimum on the same grid.

| Bits | Action at 0.99 | Action at 0.995 | Evaluations saved | Excess cost removed |
| ---: | ---: | ---: | ---: | ---: |
| 50 | 1 | 8 | 29.80 | 85.1% |
| 100 | 1 | 8 | 84.38 | 61.0% |
| 200 | 1 | 16 | 228.37 | 49.9% |
| 300 | 1 | 16 | 369.65 | 43.5% |

![Discounted values at distance one for 100 bits. The action 1 and action 8 curves cross near a discount factor of 0.993785.](figures/last-state.svg)

Lean compares the actions at distance one using exact integer arithmetic on the closed formulas. The [full-chain certificates](replication/certificates.json) come from an independent integer program. Lean checks their summaries. The [scope note](FORMALIZATION.md) distinguishes these checks from a formal derivation of the full stochastic model.

## Reproduce the tables

Run from the repository root with Node.js. The scripts use built-in modules only and were tested with v24.16.0.

```sh
node replication/verify.cjs
node replication/verify.cjs --recompute
```

The first command checks the archived data. The second reconstructs the transition probabilities and integer bounds, checks 2,600 state–discount pairs and verifies the savings decomposition. A successful run ends in `OK`. Neither command overwrites the data.

| File | What to inspect |
| --- | --- |
| [last.cjs](replication/last.cjs) and [last.json](replication/last.json) | Table 1 and last-state switching thresholds |
| [onemax.cjs](replication/onemax.cjs) and [results.json](replication/results.json) | Full-chain dynamic programming, policies and Tables 2–3 |
| [certify.cjs](replication/certify.cjs) and [certificates.json](replication/certificates.json) | Integer bounds on costs and action gaps |

## Check the proofs

The project pins Lean 4.33.1 and Mathlib v4.33.1. With elan and Git available, run the following from the root. The first command downloads dependencies and caches.

```sh
lake exe cache get
lake build
lake env lean Review.lean
lake env lean Audit.lean
```

[Review.lean](Review.lean) exposes the key statements and assumptions. [Audit.lean](Audit.lean) prints the axiom dependencies of 163 public proofs. The archived [statements](replication/statements.txt) and [audit](replication/axioms.txt) are available without installing Lean. To compare the Lean data module with the JSON export, run `python replication/check_export.py` with Python 3.

## Build the paper

The [LaTeX manuscript](main.tex), [bibliography](references.bib) and vector figures are included. Use `latexmk -pdf main.tex` with pdfLaTeX, BibTeX and the ACM `acmart` class. The supplied PDF uses the anonymous review layout. The source includes a disclosure of generative AI assistance.

To regenerate the figures, run `python figures/make_figures.py replication/last.json` with Python 3, ReportLab and Arial, Liberation Sans or DejaVu Sans. This replaces the SVG and PDF figures.
