# Search log

> This package omits the external scripts described here.

Claim: An m-step exercise barrier misses the American put premium by a relative error of exact order 1/m
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-23T10:12:01Z | arxiv |  |  | all:"American put" AND (all:"exercise boundary" OR all:"early exercise premium") | 21 | 10 | records/20261223T101201Z-arxiv-all-american-put-and-all-exercise-bounda.json |
| 2026-12-23T10:12:29Z | hexagon |  |  | American put piecewise constant exercise boundary binomial early exercise premium | 0 | 0 | records/20261223T101229Z-hexagon-american-put-piecewise-constant-exercise.json |
| 2026-12-23T10:12:47Z | datacite |  |  | Bjerksund AND (conjecture OR American OR barrier) | 9 | 9 | records/20261223T101247Z-datacite-bjerksund-and-conjecture-or-american-or.json |
| 2026-12-23T10:12:59Z | oeis |  |  | American put | 7 | 7 | records/20261223T101259Z-oeis-american-put.json |

## Candidates

| id | engine | source | title | relation | passage |
|---|---|---|---|---|---|
| C1 | web | https://derivativesacademy.com/storage/uploads/files/modules/resources/1703192811_bjerksund_stensland_2002_closed_form_valuation_of_american_options.pdf | Closed Form Valuation of American Options | relative | “dividing time to maturity into two periods, each with a flat early exercise boundary” Two-period lower bound and numerical accuracy. |
| C2 | web | https://www.gerad.ca/fr/papers/G-2013-30.pdf | An Efficient Numerical Method for Pricing Long-maturity American Put Options | relative | “the feedback strategy obtained by the solution of (11) will necessarily yield a higher value” §3.3 contrasts date-zero commitment with feedback. §3.3.1 orders feedback values. |
| C3 | web | https://www.dse.univr.it/documenti/ArticoloRivista/allegato/allegato855179.pdf | Analytic American Option Pricing: The Flat-Barrier Lower Bound | relative | “an exercise strategy corresponding to a flat exercise boundary” One Black–Scholes barrier. The two steps implement a formula. |
| C4 | web | https://homepage.ntu.edu.tw/~jryanwang/papers/2010%2C%20Tight%20Bounds%20on%20American%20Option%20Prices%20%28Chung%2C%20Hung%2C%20and%20Wang%29.pdf | Tight bounds on American option prices | relative | “we use an exponential function to approximate the early exercise boundary” Price bounds with an exponential boundary. |
| C5 | web | https://engineering.nyu.edu/sites/default/files/2019-01/CarrMathFinanceApr92-a.pdf | Alternative Characterizations of American Put Options | relative | “Our main result decomposes the value of an American put option into the corresponding European put price and the early exercise premium.” Identifies the benchmark in a diffusion. |
| C6 | web | https://www.mdpi.com/2227-7390/13/2/213 | Convergence Speed of Bermudan, Randomized Bermudan, and Canadian Options | relative | “where the O-terms are uniform in x,v ≥ 0 and t ∈ [0,T]” Theorem 2 (6), absolute error for exercise dates. |
| C7 | web | https://www.sciencedirect.com/science/article/pii/S1544612326003739 | A first-touch approach to American option valuation with piecewise linear boundaries | relative | “the exercise boundary is specified as piecewise linear on a monitoring grid” Values a given boundary. |
| C8 | web | https://access.archive-ouverte.unige.ch/access/metadata/3c76ad38-4b5c-48a3-b69f-8a599834eec7/download | Pricing American Options under Stochastic Volatility and Stochastic Interest Rates | relative | “we derive tractable pricing formulas using a short-maturity asymptotic expansion” Asymptotic variable is maturity. |
| C9 | web | https://www.researchgate.net/publication/323812337_On_the_Significance_of_Capturing_the_Early_Exercise_Boundary_for_the_American_Put_Price | On the Significance of Capturing the Early Exercise Boundary for the American Put Price | relative | “the three-piece exponential boundary by Ju (1998) accurately mirrors the early exercise boundary” Numerical comparison. |
| C10 | web | https://academic.oup.com/rfs/article-abstract/9/4/1211/1580371 | American Option Valuation: New Bounds, Approximations, and a Comparison of Existing Methods | relative | “We provide two option price approximations, one based on the lower bound” Price estimates from bounds. |
| C11 | web | https://academic.oup.com/rfs/article-abstract/11/3/627/1595457 | Pricing an American Option by Approximating Its Early Exercise Boundary as a Multipiece Exponential Function | relative | “approximating its early exercise boundary as a multipiece exponential function” Exponential approximation and extrapolation. |
| C12 | datacite | doi:10.5281/zenodo.1091878 | Numerical Methods Versus Bjerksund And Stensland Approximations For American Options Pricing | relative | “Which method will be most accurate at nearly the same computer calculation time?” Runtime comparison. Grouped with Zenodo 1091877, 2655440 and 2655441. |
| C13 | arxiv | arXiv:1002.0979 | Comparison of numerical and analytical approximations of the early exercise boundary of the American put option | relative | “First we analyze their asymptotic behavior close to expiration.” Boundary location near expiry and numerical scheme. |
| C14 | arxiv | arXiv:2610.30637 | Multiple Stopping and Exercise Boundaries for American Put Options | irrelevant | “a finite-horizon American put option with up to $m$ exercise rights” Counts rights instead of time blocks. |

## Unavailable

- scholar: the external script exit 4: no API key was available
- core: the external script exit 4: no API key was available

## Not searched
 
- Unindexed seminar notes, print-only monographs and inaccessible subscription full texts were outside coverage. Scholar and CORE credentials were unavailable. Free web replacements are recorded below.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

Write R>1 for gross interest, u>1 for the up factor, down factor 1/u, S0 for spot and K for strike. Use the usual risk-neutral law (up probability (R-1/u)/(u-1/u) in admissible models).

**A. Random walk optimal stopping.** X starts at zero and takes independent +1 or -1 steps with this bias. Reward at n is R^(-n) times the positive part of K-S0 u^X(n). Compare the horizon N Snell value V with forced terminal expectation E and best first down-crossing value V_m under a deterministic threshold schedule constant on at most m consecutive time blocks, with terminal fallback. For every m and model, V-V_m <= C(V-E)/m with universal C. The supremum of (V-V_m)/(V-E) over positive premiums is at least (π-o(1))/m as m grows.

**B. Finite horizon Markov decision processes.** States are time and lattice position above. Actions terminate with put reward or move one step with the given kernel, discount 1/R, mandatory termination at N. Compress a policy into m preassigned intervals with a fixed lower set of stopping states per interval. For every m the worst minimal regret relative to optimal gain over the always-continue baseline is bounded above by C/m over all N, biases linked to R,u as above, spots and strikes, and below asymptotically by (π-o(1))/m. Use the undivided inequality for zero gain. General policy approximation results are search leads only.

- A. Scholar lacked a key. Open web fallback using the same query `"optimal stopping" "random walk" piecewise constant boundaries approximation error threshold` returned correlated walks, maxima and one-sided stopping rules. No bound on compressing an optimal schedule relative to terminal gain surfaced.
- B. CORE lacked a key. Open web fallback using the same query `"Markov decision processes" "piecewise stationary" finite horizon policy approximation regret` returned piecewise stationary environments and online dynamic regret. Changes in the environment differ from limiting policy changes in a known model. No applicable specialization surfaced.

## Supplementary web screening

Opened the five supplied links first. The bare Verona URL served the department homepage. The recovery query `"Analytic American Option Pricing" "flat-barrier" pdf` retrieved the indexed PDF at the same URL with #page=1 (Sbuelz, June 2004). C3 retains the supplied URL.

- `"American put" "piecewise constant" exercise boundary approximation barriers convergence rate` — C2 and C9.
- `"American put" binomial "early exercise premium" relative error approximation worst case threshold barrier` — C8 and diffusion pricing methods.
- `"American put" Bermudan approximation convergence rate error bounds discrete time exercise dates optimal stopping` — C6 and numerical stopping methods.
- `"American options" "stepwise" exercise boundary piecewise constant lower bounds multiple barriers` — C7 and numerical boundary work.
- `"optimal stopping" "piecewise constant thresholds" prophet inequalities approximation ratio` — No premium-relative result for dependent walk rewards.
- `"American put" "piecewise constant" Boudhina barrier exercise strategy lower bound -site:gerad.ca` — No closer precommitted strategy result.
- `"Bermudan" American put O(1/n) error bound exercise grid convergence theorem optimal stopping` — C6 theorem review below.
- `Broadie Detemple American option valuation capped call bounds American options 1996 abstract` — C10.
- `Ju pricing American option exponential exercise boundary multipiece 1998 abstract` — C11.
- `"American put" binomial model "exercise premium" optimal stopping approximation error bounds barrier discrete random walk` — C5 and C14.

## Specialization review

C2, PDF page 12, contrasts barriers chosen at inception with reoptimization after observing spot. Equations (13)–(14) and the preceding ordering compare feedback values with Bermudan and American prices. The ordering gives no quantitative guarantee for the smaller committed class. C1 uses two prescribed periods. C3 and C4 study flat and exponential boundaries respectively. C5 decomposes the optimal value without controlling restricted strategies.

C6, §2 and Theorem 2, equation (6). The put fits the bounded convex Lipschitz payoff assumptions. The strong Markov setting uses fixed maturity T with deterministic dates kT/n or Poisson opportunities. The absolute American minus Bermudan price bound is uniform over state and time for that setup. The proof uses cT/n. Even granting a compatible embedding of the tree, this supplies neither control of the coefficient by the early exercise premium across parameters nor a lower bound against all preassigned step barriers, which can trigger inside blocks. No direct implication in either direction.

Note of December 25, 2026, on C6. The entry above is the one of the search and stands as it was written. The same argument does work in the tree: waiting for the next of n dates costs at most the interest, and two steps per date, the second at level zero, copy a best rule on those dates, so A - J_m <= 3KN log(R)/m. The paper now credits this absolute bound to C6. The statements relative to the premium do not follow from it.

The screen concerns the quantitative theorem. The idea of approximating the boundary by steps is already documented. No mathematical tests were performed.
