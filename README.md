# Step barriers for the American put: exact rate 1/m (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

An American put is the right to sell a stock at a fixed price `K` at any time up to expiry. A
European put allows this only at expiry. The difference of the two values is the *early exercise
premium*. The best exercise rule sells when the stock price is at or below a barrier that moves with
time. This package studies how much of the premium is lost if the barrier may have only `m` constant
steps, fixed before the price path is observed.

The model is the binomial model with initial price 1. In each of `N ≥ 1` steps the price is multiplied
by `u` or `1/u`, independently, with the up-probability `(R − 1/u)/(u − 1/u)`, and `R` is the interest
factor per step. The real parameters satisfy `1 < R < u` and `K > 0`. In this model the best `m`-step
barrier loses at most `e^2400/m` times the premium, for every `m ≥ 1`. The order `1/m` is optimal: for
every `ε > 0` and all large `m` some model with a positive premium has a loss of at least `(π − ε)/m`
times the premium.

## Scope and Verified Claims

The package proves **7 of 7** compared theorems. They are stated in `Challenge.lean`, exported by
`Solution.lean` and listed in `comparator.json`. None has an external hypothesis. There is no `sorry`
outside `Challenge.lean` and no `native_decide`. The only axioms are `propext`, `Classical.choice` and
`Quot.sound`. `Verify.lean` prints the axioms of 414 theorems and 77 definitions, and
`Sanity.lean` has 41 public theorems.

Notation: `Z_t = R^(−t) max(K − S_t, 0)` is the discounted payoff at date `t`. `E_N = E[Z_N]` is the
European value and `A` the American value. An `m`-step barrier has dates `0 ≤ a_1 ≤ … ≤ a_m ≤ N` and
thresholds `b_1, …, b_m ≥ 0`. It exercises at the first date `t < N` with `t ≥ a_1` at which `S_t` is at
most the threshold of the last date reached, and at `N` if there is no such date. `J_m` is the supremum
of `E[Z_τ]` over the `m`-step barriers, and `J_1^0` the supremum over one constant threshold that is
active from date 0. `ρ_m` is the infimum of `(J_m − E_N)/(A − E_N)` over all models with `N ≥ 1`,
`1 < R < u`, `K > 0` and `A > E_N`. `c_m` is the supremum of `∑ ½(v_i² − v_(i−1)²)e^(−v_i)`, summed over
`i = 1, …, m`, over all real `0 = v_0 ≤ v_1 ≤ … ≤ v_m`.

1. `m_step_barrier_loss`. (1) There is one constant C > 0 such that A − J_m ≤ (C/m)(A − E_N) for all
   integers m, N ≥ 1, all real 1 < R < u and all K > 0. (2) For every ε > 0 there is an integer M ≥
   1 such that for every m ≥ M some model with N ≥ 1, 1 < R < u, K > 0 and A > E_N satisfies A − J_m
   ≥ ((π − ε)/m)(A − E_N).
2. `value_order`. For all integers m, N ≥ 1, all real 1 < R < u and all K > 0, A is the maximum of
   E[Z_τ] over the stopping times τ with values in {0, …, N}, and E_N ≤ J_m ≤ A.
3. `uniform_loss_bound`. For all integers m, N ≥ 1, all real 1 < R < u and all K > 0, A − J_m ≤
   (e^2400/m)(A − E_N).
4. `worst_case_share`. For every m ≥ 1, ρ_m ≤ c_m ≤ 1 − e^(−3)/m and e^(−3)/m ≤ 1 − ρ_m ≤ e^2400/m.
   As m → ∞, liminf m(1 − ρ_m) ≥ liminf m(1 − c_m) ≥ π, with lower limits in the extended reals.
5. `stepConst_one`. c_1 = 2/e².
6. `explicit_family`. For even n ≥ 2 let N = n^6, u = exp(e^(−n)), R = cosh(e^(−n)) and K =
   u^(−n^4). Then 1 < R < u, and an up-move has probability 1/2. The theorem states these two facts
   for every natural number n. As n → ∞ through the even integers, A > E_N for all large n, (J_m −
   E_N)/(A − E_N) → c_m for every fixed m ≥ 1, and (J_1^0 − E_N)/(A − E_N) → 0. So for every c > 0
   some model with N ≥ 1, 1 < R < u, K > 0 and A > E_N has J_1^0 − E_N < c(A − E_N).
7. `single_delayed_barrier_share`. For all integers N ≥ 1, all real 1 < R < u and all K > 0, A − E_N
   ≤ 2⌈2e^2400⌉(J_1 − E_N).

The dates and thresholds may depend on `N`, `u`, `R` and `K`. No theorem says that `ρ_m = c_m` or that
`e^2400` is close to the best constant.

## How the proof goes

- *Reduction to a walk.* The logarithm of the price is a nearest-neighbour walk. A change of
  probability removes the discount factor and gives a walk with a drift towards exercise.
- *Upper bound.* The best rule stops at a level that depends monotonically on the number of remaining
  steps. The dates are grouped into about `m` blocks, and each block uses the level of its earliest date.
  The loss of this rule is at most twice the expected cost of the block in which the exercise region is
  first visited. In the main case there are a time scale `t` and a tail probability `Q` of the final
  position with two properties. Over the range used for the blocks, the probability of entering the
  exercise region with at least `h` steps left is at most a constant times `(t/h)³Q`. The premium, in
  units of the normalized walk, is at least a constant times `(1 − 1/R)tQ`. With suitable blocks the loss
  is at most a constant times `1/m` times the premium.
- *One delayed barrier.* The constructed rule has integer levels that are nondecreasing in the number `h`
  of remaining steps for `1 ≤ h ≤ N`. For every `h ≥ 1`, every integer position at or above the level for
  `h` lies in the exercise region with `h` steps left. So the gain of the rule is at most the sum of the
  gains from using each distinct level alone, from the first date at which the rule uses it.
- *Lower bound.* In the explicit family the up-probability is 1/2. Let `y` be the depth in the money,
  counted in steps of the walk, and `h` the number of steps left. Fix `0 < ε ≤ 1/2` and let `n` be
  large. For `εn³ ≤ h ≤ N` and `y ≤ (1 − ε)√(2hn)` exercise has no positive gain. For `1 ≤ h ≤ N` and
  `y ≥ (1 + ε)√(2hn)` the gain is between `1 − ε` and `1` times `(1 − 1/R)hK`. The final depth is
  `X_N − n⁴`, where `X_N` is the final position of the walk. Conditional on `X_N ≥ n⁴`, the law of
  `(X_N − n⁴)/n²` tends to the exponential law with mean 1. The problem becomes the approximation of
  `∫ v e^(−v) dv = 1` by `m` steps, with optimal value `c_m`.
- *The constant `π`.* The defect `1 − c_m` is bounded below with the integral of `√(v e^(−v))` over the
  positive half-line, which is `√(2π)`, and the Cauchy–Schwarz inequality.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: statements, proofs and configuration for the
  comparator.
- `StepBarriersAmericanPutExactRate1M/Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Basic.lean`: values, their order, and `c_1`.
- `Walk.lean`, `Bridge.lean`, `Estimates.lean`: the walk, the passage from paths to the walk, and
  estimates for the walk.
- `Region.lean`, `Gain.lean`, `Labels.lean`, `Entry.lean`, `Hit.lean`, `Scale.lean`, `UpperBound.lean`,
  `PartOne.lean`: the upper bound and the share of one delayed barrier.
- `StepConst.lean`: the constants `c_m`.
- `Fair.lean`, `FamilyTail.lean`, `FamilyGain.lean`, `FamilyUpper.lean`, `FamilyStep.lean`,
  `FamilyLower.lean`, `FamilyLimit.lean`: the explicit family.
- `Main.lean`: the theorems on the explicit family and on the worst case, and the main theorem.
- `Verify.lean`, `Sanity.lean`: printed axioms, and tests of the hypotheses and definitions.

## Encoding Conventions

- A path is a function `Fin N → Bool`, and `true` is an up-move. Expected values are finite sums over
  paths with product weights.
- A stopping time is a function on paths with values in `{0, …, N}`. Two paths that agree on the first
  `τ` steps of one of them are stopped at the same date.
- If several start dates have been reached, the last index is active, also when dates coincide.
- Lower limits are taken in `EReal`, where they always exist.
- `familyU n`, `familyR n` and `familyK n` are defined for every natural number `n`. The limits are
  stated along `n = 2k`.

## Prior Work and Antecedents

- **John C. Cox, Stephen A. Ross and Mark Rubinstein** (1979), *Option Pricing: A Simplified Approach* (https://doi.org/10.1016/0304-405X(79)90015-1). The binomial pricing model and its risk-neutral probabilities.
- **Petter Bjerksund and Gunnar Stensland** (1993), *Closed-form approximation of American options* (https://doi.org/10.1016/0956-5221(93)90009-H). A flat exercise barrier gives a lower bound on price. Not opened; known through the authors' paper of 2002.
- **Petter Bjerksund and Gunnar Stensland** (2002), *"Closed Form Valuation of American Options"* (`https://derivativesacademy.com/storage/uploads/files/modules/resources/1703192811_bjerksund_stensland_2002_closed_form_valuation_of_american_options.pdf`) — Discussion paper (2002). A lower bound for the price from two time periods, each with a flat exercise boundary. The accuracy is tested numerically.
- **Ali Boudhina and Michèle Breton** (2013), *"An Efficient Numerical Method for Pricing Long-Maturity American Put Options"* (`https://www.gerad.ca/en/papers/G-2013-30`) — Les Cahiers du GERAD G-2013-30, Section 3.3. Compares barriers that are chosen at the start with barriers that are chosen again after each observation of the price. It orders the values and gives no rate for barriers fixed in advance.
- **Alessandro Sbuelz** (2004), *"Analytical American Option Pricing: The Flat-Barrier Lower Bound"* (`https://doi.org/10.1111/j.0391-5026.2004.00138.x`) — Economic Notes 33 (2004), 399-413; read in the version of June 2004. One flat barrier in the Black–Scholes model.
- **San-Lin Chung, Mao-Wei Hung, and Jr-Yan Wang** (2010), *"Tight bounds on American option prices"* (`https://doi.org/10.1016/j.jbankfin.2009.07.004`) — Journal of Banking & Finance 34 (2010), 77-89. Price bounds from an exponential approximation of the exercise boundary.
- **Peter Carr, Robert Jarrow, and Ravi Myneni** (1992), *"Alternative Characterizations of American Put Options"* (`https://doi.org/10.1111/j.1467-9965.1992.tb00040.x`) — Mathematical Finance 2 (1992), 87-106. Decomposes the American put into the European put and the early exercise premium, in a diffusion model.
- **Guillaume Leduc** (2025), *"Convergence Speed of Bermudan, Randomized Bermudan, and Canadian Options"* (`https://doi.org/10.3390/math13020213`) — Mathematics 13 (2025), 213, Theorem 2 and Corollary 1. An absolute error of order 1/n for exercise restricted to n dates. The same argument gives an absolute error of at most 3KN log(R)/m for m-step schedules in the tree of this work, a remark that is not formalized. The loss is not measured against the early exercise premium.
- **Hangsuck Lee, Byungdoo Kong, Minha Lee, and Hongjun Ha** (2026), *"A first-touch approach to American option valuation with piecewise linear boundaries"* (`https://doi.org/10.1016/j.frl.2026.109843`) — Finance Research Letters 98 (2026), 109843. Values a given piecewise linear exercise boundary.
- **Alexey Medvedev and Olivier Scaillet** (2007), *"Pricing American Options under Stochastic Volatility and Stochastic Interest Rates"* (`https://doi.org/10.2139/ssrn.966055`) — SSRN preprint (2007). Pricing formulas from an expansion for short maturities.
- **Kushtrim Bajqinca** (2017), *"On the Significance of Capturing the Early Exercise Boundary for the American Put Price"* (`https://gupea.ub.gu.se/handle/2077/53108`) — Master's thesis, University of Gothenburg (2017). A numerical comparison of approximations of the exercise boundary.
- **Mark Broadie and Jerome Detemple** (1996), *"American Option Valuation: New Bounds, Approximations, and a Comparison of Existing Methods"* (`https://doi.org/10.1093/rfs/9.4.1211`) — Review of Financial Studies 9 (1996), 1211-1250. Price approximations from a lower bound and an upper bound.
- **Nengjiu Ju** (1998), *"Pricing an American Option by Approximating Its Early Exercise Boundary as a Multipiece Exponential Function"* (`https://doi.org/10.1093/rfs/11.3.627`) — Review of Financial Studies 11 (1998), 627-646; abstract. A boundary with several exponential pieces, and extrapolation. Only the abstract was read.
- **Branka Marasovic, Zdravka Aljinovic, and Tea Poklepovic** (2014), *"Numerical Methods versus Bjerksund and Stensland Approximations for American Options Pricing"* (`https://doi.org/10.5281/zenodo.1091878`) — International Journal of Economics and Management Engineering 8(4) (2014), 1023-1031. Compares numerical methods with the approximations of Bjerksund and Stensland at approximately matched times: the numerical methods are limited to less than one second (Section V, p. 1027). Zenodo record 1091878 is the article, and 1091877 is the identifier for all its versions. Record 2655441, with 2655440 for all its versions, holds only the abstract for the conference ICEM 2014.
- **Martin Lauko and Daniel Sevcovic** (2010), *"Comparison of numerical and analytical approximations of the early exercise boundary of American put options"* (`https://doi.org/10.1017/S1446181110000854`) — ANZIAM Journal 51 (2010), 430-448. Equation (5.4) divides the loss from an approximate boundary by the American minus European price. Figure 6 evaluates this ratio numerically at the optimal exercise boundary in a diffusion.

- **Hangsuck Lee, Hongjun Ha, Gaeun Lee and Minha Lee** (2024), *Valuing American options using multi-step rebate options* (https://doi.org/10.1016/j.najef.2024.102227). The exercise rebate varies across steps.
- **Raphael Coelho** (2026), *A Formally Verified Library of Mathematical Finance in Lean 4* (https://arxiv.org/abs/2606.01356). See the comparison with related Lean work below.
- **Anne Auger, Johannes Bader, Dimo Brockhoff and Eckart Zitzler** (2009), *Theory of the Hypervolume Indicator: Optimal μ-Distributions and the Choice of the Reference Point* (https://doi.org/10.1145/1527125.1527138). Proceedings of FOGA, 87-102; read in the authors' manuscript, HAL inria-00430540v1. For a bounded decreasing front, Theorem 7 proposes a point density proportional to the square root of the absolute slope. Footnote 2 identifies a heuristic step in the limiting argument. The barrier deficit bound here uses a direct partition estimate.
- Damien Lamberton, "On the binomial approximation of the American put" ([arXiv:1802.05614](https://arxiv.org/abs/1802.05614)).

## Relation to the prior work

The approximation of the exercise boundary by steps and other simple curves is an established idea, and
several of the works above use it to compute prices. The theorems here bound the loss relative to the early
exercise premium, uniformly over all models described above. The search for
earlier results did not include Google Scholar and CORE, so it is incomplete.

## Related formalizations

- *A Formally Verified Library of Mathematical Finance in Lean 4* (`https://arxiv.org/abs/2606.01356`). By Raphael Coelho. The paper lists the Snell envelope of the binomial tree and American options as its value. Restricted exercise rules are not mentioned there. No code is shared.
- *AmericanPutConvexity* (`https://github.com/robertmartin8/AmericanPutConvexity`). By Robert Martin. Lean proofs on the exercise boundary of the American put in the Black–Scholes model, among them the convexity of its logarithm. No code is shared.

## Verification

```sh
lake build StepBarriersAmericanPutExactRate1M Challenge Solution
lake env lean StepBarriersAmericanPutExactRate1M/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/step-barriers-american-put-exact-rate-1-m

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
