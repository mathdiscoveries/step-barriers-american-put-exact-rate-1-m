# Where the Lean proof differs from `proof.md`

The statements are those of `target.md`. The differences concern proofs only. This file describes the
route that the Lean proof takes, with the names of the main lemmas. The tables at the end go through
`proof.md` step by step.

## The walk (`Walk`, `Bridge`, `Estimates`)

- Probability is not used as a theory. `ev p h f x` is the expected value of `f` after `h` steps from
  `x`, and `run p D g h x` is the expected reward of the rule that stops at the first visit to `D`. Both are
  defined by recursion on the number `h` of remaining steps. `snell` is the best reward. `Bridge` proves
  that the values of the target, which are sums over paths, are values of these functions.
- Statements on stopping times become inductions on `h`. The main tool is `run_le_ev`: if the reward at
  every stop is at most the expected value of a function `f` of the final position, then so is the value of
  the rule.
- The change of probability is that of Section 1 (`reduction`).

## Part I (`Region`, `Gain`, `Labels`, `Entry`, `Hit`, `Scale`, `UpperBound`, `PartOne`)

- **Exercise region.** Lemma 1 is proved for walk positions. The lowest exercise level lies between `k`
  and `k + 2 + 1/ℓ` (`exists_level`), a slightly weaker upper bound than in Lemma 1(d).
- **Loss.** In place of the counting of cells in Lemma 2, `loss_le_two_mul` and `loss_le_sum` show by
  induction that the loss is at most twice the expected cost at the first visit to the exercise region.
  The cost `c(h)` is nonnegative and nondecreasing in the number `h` of remaining steps. Where a missed
  exercise is possible, it is at least a time term or a level term, with `1 − 1/R` in place of `log R`. The
  entry probabilities are not part of the cost. They are separate factors in the sum of `loss_le_sum`.
- **Gain.** `gain_of_deep` corresponds to (8), with `(1 − 1/R)h/8` in place of `(log R)h/4`.
  `deep_of_gain` corresponds to (9), with `e^(−70)` in place of `e^(−60)`.
- **Entry.** The entry estimate uses tails `P(X_N ≥ j)` of the final position in place of the hitting
  probabilities `F(j)`. These tails are log-concave along the levels `j` of one parity. This is proved by
  induction on the number of steps, not from binomial masses (`tail_logconcave`). For the
  integer `D` the tail at distance `2D` from `c` is at most 1/8 of the tail at `c`. The bound (16) is replaced by the decay `C (t/b)³` with an explicit constant
  (`tail_decay`), which is all that the sum over the blocks needs.
- **Lower bounds for the premium.** For large `D` the rule stops at the first visit to a level while
  enough steps are left. The comparison of this visit with the final position is an induction
  (`tail_le_hit`) and takes the place of (13), (14) and Kolmogorov's inequality. For moderate `D` the rule
  stops at a fixed date in a window, as in Section 7. The threshold between the cases is `100/ℓ`.
- **Blocks.** The time blocks are those of Section 7. They are written as the values of `⌈nh/(h + t)⌉`.
  The last block is not treated separately. After `H` the dates are grouped by the interval of
  fixed width that contains `B(h) − B(H)`, as in the proof.
- **Small `m`.** For `m ≤ e^2400` the rule uses a constant level that is so high that, for every number
  `h ≥ 1` of remaining steps, all positions at or above it lie in the exercise region. Its loss is at most
  the premium.

## The constants `c_m` (`StepConst`)

The bound `c_m ≤ 1 − e^(−3)/m` for `m ≥ 1` is that of Section 9. For `liminf m(1 − c_m) ≥ π` the Lean proof
does not cut an interval into `l` parts. It fixes `0 < η < V`, clips the steps to `[η, V]`, and adds the last
piece up to `V`. If one piece is longer than a fixed length, its defect alone is enough for large `m`.
Otherwise the defect of each piece is at least half the square of the integral of `√(v e^(−v))` over the
piece, up to a factor that tends to 1 as the fixed length tends to 0, and the Cauchy–Schwarz inequality
combines the pieces. The integral over the positive half-line is `√(2π)`. For each `ε > 0` the lemma
`exists_stepSum_near_one` gives some `m ≥ 1` with `c_m ≥ 1 − ε`. This is enough for the lower bound for the
premium in Section 11.

## Part II (`Fair`, `FamilyTail`, `FamilyGain`, `FamilyUpper`, `FamilyStep`, `FamilyLower`, `FamilyLimit`)

- **Parity.** The estimates hold for all large `n`. The Lean proof adds the masses at two neighbouring
  points, so it does not need `n` to be even. The theorem is still stated along the even integers.
- **Terminal law.** Point masses satisfy the exact identity
  `(h + j + 2) P(X_h = j + 2) = (h − j) P(X_h = j)`, which is proved by induction (`fm_ratio`). It gives the
  upper bound of Lemma 6(a) with an additional factor `e^(1/n²)`, the lower bound for the limit, and a bound
  for the mass of short intervals with a constant that is not sharp.
- **Upper bound for the premium.** Lemma 8 and the function `φ` are not used. Apart from late stops,
  the gain at a stop with depth `y` is at most a constant times `y²`. The square of the positive depth is a
  submartingale. So it can be replaced by its value at the final date, whose expectation is at most
  `2n⁴ e^(1/n²) P(X_N ≥ n⁴)` (`sq_tail`, `amer_upper`).
- **Upper bound for a step barrier.** The gain at every stop is bounded by the expected value of one
  function of the final position. It is a sum of four parts: a term for late stops, squares for stops with
  many steps left, windows around at most `m` fixed positions, and a staircase for the start dates
  (`step_upper`). As in the proof, an early stop after
  the start date of the active step happens at one fixed position. The Lean proof
  carries this as an invariant of the induction.
- **Lower bound for a step barrier.** The barrier has about `v_i² n³/2` steps left at its start dates.
  The probability of being at or above a threshold at a start date is compared with the final position by an
  inequality that is proved by induction (`tail_early_ge`), not by sampling without replacement.
- **No delay.** The best constant barrier active from date 0 is the case `m = 1` of the upper bound for
  step barriers. Its rescaled start date `v` tends to infinity, and `½v² e^(−v)` tends to 0.

## The lemmas and estimates of `proof.md` and the theorems that prove or replace them

The tables follow `proof.md` from start to end. "Proved" means that Lean proves the step in the form of the
text, up to notation. "Replaced" means that the Lean proof takes another route at this place. Then the right
column states the theorem that takes over the role of the step, with all its conditions. A replaced step is
not checked by Lean in the form of the text, and neither are the arguments that `proof.md` gives for it. No
compared theorem depends on such a step. Where a proof is replaced as a whole, its smaller calculations are
not listed one by one.

### Notation of the tables

- `s, ℓ, k` are real numbers. `a = rate s ℓ = (e^s − 1)(e^ℓ − 1)/(1 + e^(s+ℓ))`. For the `s` and `ℓ` of
  Section 1 this is `1 − 1/R`. So `a` is smaller than the `r = log R` of Part I of the text, and a lower
  bound in terms of `a` is not the same bound in terms of `r`.
- `p_* = pst s ℓ = e^(s+ℓ)/(1 + e^(s+ℓ))` and `δ = dl s ℓ = 2p_* − 1`. The walk `X` moves by `+1` with the
  probability `p_*` in Part I and `1/2` in Part II, and by `−1` otherwise. The probability of a move `+1` is
  called the up-probability of the walk. A statement for every up-probability in an interval holds for each
  walk of this kind. `P_x` and `E_x` belong to the walk that starts at the integer `x`, and `P` and `E` to the
  walk that starts at `0`.
- `w(x) = e^(−ℓ(x−k)) (1 − e^(−s(x−k)))^+` is `wf s ℓ k x`, as a function of the position `x`. The depth is
  `y = x − k`. `v_h(x)` is `vf s ℓ k h x`, the best value with `h` steps left.
- `W_h(x) = w(x) − E_x w(X_h)` is `gain s ℓ k h x`, and `V = v_N(0) − E w(X_N)` is `prem s ℓ k N`.
- `call(h, y) = E (e^(−sy) − e^(−sX_h))^+`. `L`, `f` and `μ` are `Lf`, `ff` and `mu`, with the formulas of
  Section 4 for `δ` as above.
- `ep = e^(−70)`, `C4 = 8 · 12! · (160000/ep)^12` and `C5 = 128 · C4`.
- `Γ` is the exercise region: `InRegion s ℓ k h x` says that `x > k` and `w(x) ≥ E_x v_h(X_1)`, for `h + 1`
  steps left. "`B` is the level of `Γ`" means that, for all `h ≥ 0` and `x`, this holds exactly if
  `x ≥ B(h+1)`.
- `loss(h, x)` is `v_h(x)` minus the value of the rule that stops, with `h ≥ 1` steps left, at the positions
  `x ≥ β(h)`. "`β` lies above `B`" means `β(h) ≥ B(h)` for all `h ≥ 1`.
- `entry(b, h, x)` is the probability that the walk from `x` with `h` steps left visits `Γ` at a date with at
  least `max(b, 1)` steps left.
- `hit(j, d, h, x)` is, for `d ≥ 1`, the probability that the walk from `x` with `h` steps left is at or above
  `j` at some date with at least `d` steps left.
- `T(j) = P(X_N ≥ j)`, and `Q = T(c)` for an integer `c`.
- In Part II, `N = n^6`, `θ = e^(−n)`, `r̄ = rb n = 1 − 1/R`, `P̄ = P0 n = P(X_N ≥ n⁴)` and
  `S_n = Sc n = K r̄ n³ P̄`. `gain(h, x) = fg n h x` is the gain with `h` steps left at the position `x`, with
  the strike `K` and the discount factor up to the stop included.

### Section 1. Notation and change of probability

| Step | Status | Lean |
|---|---|---|
| The price is a walk | Proved | `stock_eq_zpow`: for `u > 0`, `S_t = u^(−X_t)`. |
| `0 ≤ w` | Proved | `wf_nonneg`, for all real `s, ℓ, k`. |
| `w ≤ M` | Replaced | `wf_le_level`: let `s > 0`, `0 < ℓ ≤ 1/10`, and let `j` be an integer with `k + 1/ℓ ≤ j < k + 1/ℓ + 1`. Then `w(z) ≤ 4w(j)` for every integer `z`, and `w(z) ≤ w(j)/4` if `z ≥ j + 8/ℓ`. |
| The changes of probability | Replaced | `reduction`: for `1 < R < u` and `K > 0` there are `s, ℓ, c > 0` and a real `k` such that for every `N`: `A = c v_N(0)`, `E_N = c E w(X_N)`, `c` times the value of a rule with levels `β` that are nondecreasing on `1, …, N` and take at most `m` values there is at most `J_m`, and `c` times the value of the rule that stops at `x ≥ j` when at most `g` steps are left is at most `J_1`. The proof changes the probability step by step (`run_change`, `snell_change`). The formulas with `cosh` and the martingales are not stated as theorems. |
| (0) | Proved | `half_lt_pst` gives `p_* > 1/2` for `s, ℓ > 0`, and `half_le_ev` gives `P_x(X_h ≥ x) ≥ 1/2` for every up-probability in `[1/2, 1]`, all `h ≥ 0` and all `x`. |
| (1), and the sign for `y ≤ 0` | Proved | `gain_formula`: for `s > 0` and `x > k`, `e^(ℓ(x−k)) W_h(x) = 1 − (1−a)^h − call(h, x−k)`. `call_nonneg`: `call ≥ 0`. For `s > 0` and `x ≤ k`, `wf_of_le` gives `w(x) = 0`, so `W_h(x) ≤ 0`. |
| (2) | Replaced | `one_sub_pow_le`: `1 − (1−a)^h ≤ a h`. With (1) this gives `e^(ℓ(x−k)) W_h(x) ≤ a h` for `s > 0` and `x > k`. The bound by `M` is not proved. `wf_le_level` is used in its place. |
| (3), the premium | Proved | `amer_eq_snell` and `euro_eq_ev`, with `reduction`. `run_eq_snell`: the rule that stops as soon as stopping is optimal attains the best value. |
| (3), the gain identity for each stopping time | Replaced | `run_sub_ev`: for a rule that stops at the first visit to a set of pairs (steps left, position), the value minus the value of never stopping is the expected gain at the stop. For a stopping time that may depend on the whole path Lean proves only the upper bound that is needed (`sum_stopping_le`): if the up-probability of the price is in `[0, 1]`, its expected reward is at most the best value `snell`. |

### Section 2. The exercise region

| Step | Status | Lean |
|---|---|---|
| (4) | Proved | `vf_succ`: `v_(h+1)(x) = max(w(x), E_x v_h(X_1))`, with `wf_of_le` for `x ≤ k`. |
| Lemma 1(a) | Proved | `inRegion_succ`: for `s > 0`, if `x` is in `Γ` then so is `x + 1`, with the same number of steps left. `inRegion_mono`: a position in `Γ` with `h + 2` steps left is in `Γ` with `h + 1` steps left. |
| Lemma 1(b) | Proved | `ev_le_of_inRegion`: `E_x w(X_(h+1)) ≤ w(x)` if `x` is in `Γ` with `h + 1` steps left. |
| Lemma 1(c) | Proved with `a` | `wf_sub_avg_le`: for `s, ℓ > 0`, `x > k` and `h ≥ 0`, `w(x) − E_x v_h(X_1) ≤ a`. The lower bound `0` in `Γ` is part of the definition of `Γ`. The further step `1 − e^(−r) ≤ r` is not needed. |
| Lemma 1(d) | Replaced | `wf_succ_le`: for `s, ℓ > 0` and an integer `x ≥ k + 1/ℓ`, `w(x+1) ≤ w(x)`. `exists_always_inRegion`: for `s, ℓ > 0` some integer `z < k + 2 + 1/ℓ` is in `Γ` for every number of steps left. `exists_level`: for `s, ℓ > 0` there is a level `B` of `Γ`, it is nondecreasing on `h ≥ 1`, and `k < B(h) < k + 2 + 1/ℓ` for `h ≥ 1`. The bound `z ≤ 1 + 1/ℓ` for the depth of a maximum of `w` is not proved. |

### Section 3. The loss lemma

| Step | Status | Lean |
|---|---|---|
| The policy on cells | Proved | `exists_block_rule`: let `B` be nondecreasing on `h ≥ 1`, and let the dates `1, …, N` have labels in `{1, …, M}` that are nondecreasing in `h`. Then there are levels `β` above `B`, nondecreasing on `1, …, N`, with at most `M` values there. If `1 ≤ h ≤ N` and `B(h) < β(h)`, then `h + 1 ≤ N` has the same label as `h`, and `β(h) = B(g)` for some `g` with `h < g ≤ N` and the same label. Moreover there is some `h0 < h` with `h0 = 0` or `β(h0) ≤ B(h)`, the label of `h0 + 1` is that of `h`, and `β = β(h)` on `h0 + 1, …, h`. |
| The policy is a step barrier, also with fewer steps | Replaced | `run_level_le_bestStep`: for `u > 1`, a rule with levels that are nondecreasing on `1, …, N` and take at most `m` values there has a value of at most `J_m`. `run_delayed_le_bestStep`: for `u > 1`, the same bound holds for a rule that stops only when at most `g` steps are left, if its levels are nondecreasing on `1, …, g` and take at most `m` values there. The remark that any barrier may repeat its last step is not stated for arbitrary thresholds. |
| (5) | Replaced | A recursion takes the place of the sum. Let `B` be the level of `Γ`. `loss_zero`: `loss(0, x) = 0`. `loss_stop`: `loss(h+1, x) = 0` if `x ≥ β(h+1)` and `β` lies above `B`. `loss_wait`: `loss(h+1, x) = E_x loss(h, X_1)` if `s > 0`, `x < β(h+1)` and `x < B(h+1)`. `loss_lossy`: `loss(h+1, x) ≤ a + E_x loss(h, X_1)` if `s, ℓ > 0` and `B(h+1) ≤ x < β(h+1)`. |
| Lemma 2(b) | Replaced | `loss_time`: for `s, ℓ > 0`, `B` the level of `Γ` and `β` above `B`, `loss(h0 + n, x) ≤ a n + E_x loss(h0, X_n)` for all `h0`, `n` and `x`. |
| Lemma 2(c) | Replaced | `loss_level`: under the same conditions, if `β = b` on `h0 + 1, …, h0 + n` and `x ≤ b`, then `loss(h0 + n, x) ≤ (a/δ)(b − x) + E_x loss(h0, X_n)`. |
| Lemma 2(a) and (d) | Replaced | `loss_le_two_mul`: let `s, ℓ > 0`, let `B` be the level of `Γ` and `β` above `B`, and let `c(h) ≥ 0` be nondecreasing. For each `h` with `1 ≤ h ≤ N` and `B(h) < β(h)` let there be some `h0 < h` with `h0 = 0` or `β(h0) ≤ B(h)`, such that either `a(h − h0) ≤ c(h)`, or `β = β(h)` on `h0 + 1, …, h` and `(a/δ)(β(h) − B(h)) ≤ c(h)`. Then `loss(h, x) ≤ 2c(h)` for all `h ≤ N` and all `x`. `loss_le_sum`: if moreover `c(h)` is, for `1 ≤ h ≤ N`, at most the sum of finitely many real `C_i` over the `i` with `b_i ≤ h`, then `loss(N, x) ≤ 2 Σ C_i entry(b_i, N, x)`. These theorems bound the loss. They do not give the bound of Lemma 2(a) for the sum of the probabilities of lossy cells, nor the bounds of (b), (c) and (d) for one cell. |
| The case `ℓ ≥ e^(−200)` | Replaced | A case in the proof of `exists_rule`: for `m > e^2400` and `ℓ > e^(−200)` the level `B` takes at most `m` values on `1, …, N`, and the rule with `β = B` has loss `0`. The threshold `m ≥ 2 + e^200` of the text is not proved. |
| The case `−k ≥ z` | Replaced | A case in the proof of `exists_rule`: for `m > e^2400`, `ℓ ≤ e^(−200)` and `B(N) ≤ 0` the constant level `B(N)` has loss `0`. The statement `A = J_1` for `−k ≥ z` is not a separate theorem. |

### Section 4. Estimates for the gain

| Step | Status | Lean |
|---|---|---|
| (6) | Replaced | Let `s, ℓ > 0`. `dl_pos`, `dl_le_one`: `0 < δ ≤ 1`. `third_le_dl`: `ℓ/3 ≤ δ` if `ℓ ≤ 1`. `rate_le`: `a ≤ sℓ`. `rate_ge`: `a ≥ sℓ/9` if `s, ℓ ≤ 1`. `rate_div_le`: `a/(ℓδ) ≤ 3(1 − e^(−s/ℓ))` if `ℓ ≤ 1`. `pow_le_of_rate`: `1 − (1−a)^h ≥ ah/4` if `ah ≤ 3`. The inequalities with `α` and `M` are not proved. |
| `L > 3` and `μ(h) ≥ √h` | Proved with `L ≥ 3` | `three_le_Lf`: `L(h) ≥ 3` for `s > 0`, `0 < ℓ ≤ 1`, real `h ≥ 1` and `ℓδh ≤ 1`. `sqrt_le_mu`: `√h ≤ μ(h)` for `s, ℓ > 0`, real `h ≥ 1` and `L(h) ≥ 1`. |
| (7), lower half | Proved | `mu_lower`: `(b/g)^(1/4) μ(g) ≤ μ(b)` for `s, ℓ > 0`, real `1 ≤ g ≤ b` and `L(b) ≥ 1`. |
| (7), upper half | Replaced | `mu_succ_le`: `μ(g+1) ≤ 2μ(g)` for `s, ℓ > 0`, real `g ≥ 1` and `L(g) ≥ 1`. |
| Lemma 3, (8) | Replaced | `gain_of_deep`: let `s > 0`, `0 < ℓ ≤ 1`, let `h ≥ 1` be an integer with `ℓδh ≤ 1`, and let `y ≥ 100 μ(h)` be real. Then `1 − (1−a)^h − call(h, y) ≥ ah/8`. By (1) the left side is `G_h(y)`. The text has `rh/4`. |
| The tail estimate in the proof of (8) | Replaced | `ev_excess_le`: for `θ > 0` and an up-probability `p` in `[1/2, 1]`, `E_x (X_h − y)^+ ≤ θ^(−1) exp(θ(x + (2p−1)h − y) + θ²h/2)`. |
| Lemma 3, (9) | Replaced | `deep_of_gain`: let `s > 0`, `0 < ℓ ≤ 1`, let `h` be an integer with `ep² h ≥ 1` (that is, `h ≥ e^140`) and `ℓδh ≤ 1`, and let `y > 0`. If `1 − (1−a)^h − call(h, y) ≥ 0`, then `y + δh ≥ ep μ(h)`. The text has `e^(−60)` in place of `ep = e^(−70)`. |
| The comparison with a fair walk in the proof of (9) | Replaced | `fair_tail_ge`: for `τ ≥ 0` and the fair walk, `P(X_h ≥ h tanh τ − 2√h) ≥ (3/4) cosh(τ)^h exp(−τ(h tanh τ + 2√h))`. `ev_mono_prob` passes from the fair walk to the walk with drift. |

### Section 5. Entry times

| Step | Status | Lean |
|---|---|---|
| Lemma 4, the depth at entry | Replaced | `ff_le_inv`: `f(b) ≤ 4/ℓ` for `s > 0`, `0 < ℓ ≤ 1`, real `b ≥ 1` and `ℓδb ≤ 1`. `region_deep`: let `s > 0`, `0 < ℓ ≤ 1`, let `x` be in `Γ` with `h + 1` steps left, and let `b ≤ h + 1` be an integer with `ep² b ≥ 1` and `ℓδb ≤ 1`. Then `(x − k) + δ(h+1) ≥ (ep/5) μ(b)`. |
| Lemma 4, the probability `1/16` | Proved | `sixteenth_le_ev`: `P_x(X_h ≥ x + (2p−1)h/4) ≥ 1/16` for every up-probability `p` in `[1/2, 1]`, all `h ≥ 0` and `x`. `fair_half_sd`: `P(X_h ≥ √h/2) ≥ 3/32` for the fair walk and `h ≥ 1`. |
| Lemma 4, (10) | Replaced | `entry_le`: let `s > 0`, `0 < ℓ ≤ 1`, let `B` be the level of `Γ`, and let `b` be an integer with `ep² b ≥ 1` and `ℓδb ≤ 1`. Then `entry(b, h, x) ≤ 16 P_x(X_h ≥ k + (ep/20) μ(b))` for all `h` and `x`. The right side is a tail of the final position, not a hitting probability `F`. |
| The case `P_0 = 0` | Replaced | A case in the proof of `bound_small_l`: if `Q = 0`, then `entry_decay` bounds the entry probabilities by `0`, and the loss is at most `0`. This is proved for `ℓ ≤ e^(−200)` and `m ≥ e^2400`. The count of `h_1 + 1` steps is not proved. |
| The choice of `D` | Replaced | In the proof of `exists_time`, `D` is the least natural number with `T(c + 2D) ≤ Q/8`, where `Q > 0`. It satisfies `D ≥ 1` and `T(c + 2(D−1)) ≥ Q/8`. The text uses `F` and the distance `D`. |
| `Q ≤ F ≤ 2Q` | Replaced | `hit_le_two_mul`: for `p_* ≥ 1/2`, `d ≥ 1`, and all `n`, `j` and `x`, `hit(j, d, n + d, x) ≤ 2 P_x(X_n ≥ j)`. |
| Log-concave tails | Proved | `tail_logconcave`, `tail_logconcave_iter`: for every up-probability in `[0, 1]`, all integers `g` and all natural `i, n`, `T(g − 2n) T(g + 2i + 2n) ≤ T(g) T(g + 2i)`. |
| Lemma 5(a), (11) | Replaced | `tail_geometric`: for every up-probability in `[0, 1]`, an integer `c` and a natural `D` with `T(c) > 0` and `T(c + 2D) ≤ T(c)/8`, `T(c + 2Di) ≤ 8^(−i) T(c)` for all natural `i`. The bounds for `F` are not proved. |
| Lemma 5(a), (12) | Replaced | `tail_decay`: let `s > 0`, `0 < ℓ ≤ 1`, let `1 ≤ t ≤ b` and `D ≥ 1` be integers with `D ≤ 2000 μ(t)`, `ep √b ≥ 360` and `ℓδb ≤ 1`, and let `c ≤ k + 9` be an integer with `Q > 0` and `T(c + 2D) ≤ Q/8`. Then `P(X_N ≥ k + (ep/20) μ(b)) ≤ C4 (t/b)³ Q`. |
| Lemma 5(b), (13) and (14) | Replaced | `tail_le_hit`: let `p_* ≥ 1/2`, let `j` be an integer, `J > j` real and `d ≥ 1`, and let `P_j(X_h ≥ J) ≤ 1/64` for all `h < d`. Then `P_x(X_h ≥ J) ≤ hit(j, d, h, x) + P_x(X_h ≥ j)/32` for all `h` and all `x ≤ j`. The condition is checked with Chebyshev's inequality (`cheb_upper`). |

### Sections 6 and 7. The premium, the cells and the loss

| Step | Status | Lean |
|---|---|---|
| Section 6, the gain at depth about `1/ℓ` | Replaced | `gain_far`: let `s > 0`, `0 < ℓ ≤ 1/10`, let `j` be an integer with `k + 1/ℓ ≤ j < k + 1/ℓ + 1`, and let `ℓδh ≥ 64`. Then `W_h(j) ≥ a/(24ℓδ)`. The text has `W_h ≥ M/10`. |
| Section 6, `V ≥ 7P_0M/640` | Replaced | `prem_ge_of_large`: let `s > 0`, `0 < ℓ ≤ 1/10`, `k + 1/ℓ > −1`, let `c` be an integer with `k + 8 ≤ c ≤ k + 9`, and let `D ≥ 100/ℓ` be a natural number with `T(c + 2(D−1)) ≥ Q/8`. Then `V ≥ aQ/(256ℓδ)`. It uses `hit_le_prem`: if `g0 ≥ 0`, `d ≥ 1`, `j ≥ 0` and `W_h(j) ≥ g0` for all `h ≥ d`, then `V ≥ g0 hit(j, d, N, 0)`. |
| Section 6, the loss for large `D` | Replaced | There is no separate partition for large `D`. `exists_rule_loss` below is used with `t = ⌊1/(ℓδ)⌋`. |
| Section 7, the choice of `t`, and (15) | Replaced | `prem_ge_of_moderate`: let `s > 0`, `0 < ℓ ≤ 1/10`, let `c` be an integer with `k + 8 ≤ c ≤ k + 9`, `Q > 0`, and let `D ≤ 100/ℓ` be a natural number with `T(c + 2D) ≤ Q/8 ≤ T(c + 2(D−1))`. Let `1 ≤ t ≤ N`, `ℓδt ≤ 1`, and `1000 μ(t) ≤ D` or `t = 1`. Then `V ≥ e^(−401) (at/8)(Q/64)`. `exists_time`: let `s > 0`, `0 < ℓ ≤ 1/10`, `k + 1/ℓ > −1`, `N ≥ 1`, `k + 8 ≤ c ≤ k + 9`, `Q > 0` and `H = ⌊1/(ℓδ)⌋ ≥ 1`. Then there is an integer `t` with `1 ≤ t ≤ H` and `V ≥ e^(−420) a t Q`, such that `t = H`, or `t ≥ N`, or some integer `D ≥ 1` has `D ≤ 2000 μ(t)` and `T(c + 2D) ≤ Q/8`. |
| (16) | Replaced | `entry_decay`: let `s > 0`, `0 < ℓ ≤ 1`, let `B` be the level of `Γ`, `c ≤ k + 9` an integer, `e^160 ≤ h0 ≤ H`, `ℓδb ≤ 1` for all natural `b ≤ H`, and `t ≥ 1`. Let `Q = 0`, or `t = H`, or `t ≥ N`, or let `Q > 0` and some integer `D ≥ 1` have `D ≤ 2000 μ(t)` and `T(c + 2D) ≤ Q/8`. Then `entry(max(h0, it), N, 0) ≤ C5 Q/(i+1)³` for all natural `i ≤ ⌊H/t⌋`. This is a cubic decay. The bound with `exp(−ηx^(1/4))` is not proved. |
| The cells and their number | Replaced | `lab`: the label of `h` is `h` for `h < h0`, `h0 + ⌈nh/(h+t)⌉` for `h0 ≤ h ≤ H`, and `h0 + n + 1 + ⌊(B(h) − B(H))/w⌋` for `h > H`, with `w = 3/(ℓn)` in `exists_rule_loss`. `lab_mono`: the labels are nondecreasing if `B` is nondecreasing on `h ≥ 1`, `w > 0`, `H ≥ 1` and `t ≥ 1`. |
| The width of a time cell | Replaced | `block_length`: for `n, t ≥ 1` and `h' ≤ h`, if `⌈n(h+1)/(h+1+t)⌉ = ⌈nh'/(h'+t)⌉`, then `h + 1 − h' ≤ 2(t/n)(1 + h/t)²`. |
| The loss of the time cells and the level cells | Replaced | `exists_rule_loss`: let `s > 0`, `0 < ℓ ≤ 1`, let `B` be the level of `Γ`, nondecreasing on `h ≥ 1`, with `k < B(h) < k + 2 + 1/ℓ` for `h ≥ 1`. Let `1 ≤ h0 ≤ H`, `1 ≤ t ≤ H`, `n ≥ 1` and `1/(ℓδ) ≤ 2H`. Then for every `N` there are levels `β` above `B`, nondecreasing on `1, …, N`, with at most `h0 + 2n` values there and `loss(N, 0) ≤ 12 (at/n) Σ (2i+4) entry(max(h0, it), N, 0)`, summed over `0 ≤ i ≤ ⌊H/t⌋`. The dyadic groups, the separate estimate for the last time cell and the constants `e^701`, `e^617`, `e^310`, `e^702` and `e^2312` are not proved. |
| The sum over the cells | Replaced | `sum_weights_le`: the sum of `(2i+4)/(i+1)³` over `0 ≤ i < n` is at most `8`, for every `n`. `C4_le`: `C4 ≤ e^1020`. `bound_small_l`: let `s > 0`, `0 < ℓ ≤ e^(−200)`, let `B` be the level of `Γ` as in `exists_rule_loss`, `N ≥ 1`, `k + 1/ℓ > −1` and `m ≥ e^2400`. Then there are levels `β` above `B`, nondecreasing on `1, …, N`, with at most `m` values there and `loss(N, 0) ≤ (e^2400/m) V`. |

### Section 8. Conclusion of Part 1

| Step | Status | Lean |
|---|---|---|
| Small `m` | Replaced | A case in the proof of `exists_rule`: for `m ≤ e^2400` the constant level `⌈k + 2 + 1/ℓ⌉` is used. `loss_le_prem`: if, for every `h ≥ 1`, all positions `x ≥ β(h)` are in `Γ` with `h` steps left, then `loss(N, 0) ≤ V`. The text splits at `4⌈e^140⌉`. |
| Conclusion | Proved | `exists_rule`: for `s, ℓ > 0`, real `k` and `N, m ≥ 1` there are levels `β`, nondecreasing on `1, …, N`, with at most `m` values there, such that `loss(N, 0) ≤ (e^2400/m) V` and, for every `h ≥ 1`, all positions `x ≥ β(h)` are in `Γ` with `h` steps left. With `reduction` this gives `uniform_loss_bound`. |
| Remark on one barrier, the gain of an `n`-cell policy | Replaced | `run_gain_le_sum`: let `β` be nondecreasing on `1, …, N`, and for every `h ≥ 1` let all positions `x ≥ β(h)` be in `Γ` with `h` steps left. Then the gain of the rule with the levels `β` is at most the sum, over the distinct values `j` of `β` on `1, …, N`, of the gains of the rules that stop at `x ≥ j` from the first date at which `β = j`. The bound `n(J_1 − E_N)` for every `n`-cell policy is not a separate theorem. The proof of `single_delayed_barrier_share` shows that the policy of `exists_rule` for `m = ⌈2e^2400⌉` gains at most `m(J_1 − E_N)` and at least half of the premium. |
| Remark on one barrier, the share | Proved | `single_delayed_barrier_share`: for all integers `N ≥ 1`, all real `1 < R < u` and all `K > 0`, `A − E_N ≤ 2⌈2e^2400⌉(J_1 − E_N)`. |

### Section 9. The constants

| Step | Status | Lean |
|---|---|---|
| (17) | Proved in closed form | `one_sub_stepSum`: for `v_0 = 0`, `1 − Σ ½(v_i² − v_(i−1)²)e^(−v_i)` is the sum of `defect(v_(i−1), v_i)` over `i = 1, …, m` plus `(1 + v_m)e^(−v_m)`, where `defect(g, b) = (1+g)e^(−g) − (1+b)e^(−b) − ½(b² − g²)e^(−b)`. The double integrals are not stated. |
| The bound for all `m` | Proved | `stepConst_le_one_sub`: `c_m ≤ 1 − e^(−3)/m` for `m ≥ 1`. It uses `le_defect`: `defect(g, b) ≥ g e^(−b)(b−g)²/2` for `0 ≤ g ≤ b`. |
| The asymptotic bound | Proved by another argument | `pi_le_stepConst`: for every `ε > 0` there is some `M ≥ 1` with `m(1 − c_m) ≥ π − ε` for all `m ≥ M`. This lemma bounds the lower limit from below only. A coarse upper bound follows from `worst_case_share`: there `ρ_m ≤ c_m` and `1 − ρ_m ≤ e^2400/m`, so `m(1 − c_m) ≤ e^2400` for all `m ≥ 1`. The partition into `l` equal intervals is replaced by `clip_le_one_sub`, `integral_psi_le` and `sq_add_le`. The integral is `integral_psi`. |
| `c_1 = 2/e²` | Proved | `stepConst_one`. |

### Section 10. The family

| Step | Status | Lean |
|---|---|---|
| `1 < R < u` and `q = 1/2` | Proved | `familyR_gt`, `familyR_lt_familyU`, `family_upProb`, for every natural `n`. |
| `r̄ ~ θ²/2`, `Nθ → 0` and the discount factor | Replaced | `rb_ge`, `rb_le`: `θ²/3 ≤ r̄ ≤ θ²/2` for every `n`. `pow_mul_exp_small`: for natural `j` and `b, c > 0`, `n^j e^(−bn) < c` for all large `n`. The discount factor is estimated inside `fg_ge_of_deep`. |
| (18), the formula and the signs | Proved | `fg_eq`: for `h ≤ N` and an integer `x > n⁴`, `gain(h, x) = K R^(−(N−h)) (1 − R^(−h)(1 + E(e^(θ(X_h − y)) − 1)^+))` with `y = x − n⁴`. `fg_nonpos`: `gain(h, x) ≤ 0` for `x ≤ n⁴`. `fg_zero`: `gain(0, x) = 0`. `fg_le`: `gain(h, x) ≤ K r̄ h` for `h ≤ N`. |
| (18), the identity for each stopping time | Replaced | `family_amer`: `A − E_N` is the expected gain of some rule that stops at the first visit to a set of pairs (steps left, position). `family_step`: the value of every step barrier minus `E_N` is the expected gain at its stop. |
| Lemma 6(a) | Replaced | `tail_exp`: `P(X_N ≥ n⁴ + x) ≤ e^((1−x)/n²) P̄` for `n ≥ 1` and natural `x`. The text has no `1` in the exponent and allows real `x`. The ratio of the point masses is proved: `fm_ratio` gives `(h + j + 2) P(X_h = j + 2) = (h − j) P(X_h = j)` for all `h` and all integers `j`. |
| Lemma 6(b) | Replaced | `tail_lower`: for fixed `v ≥ 0` and `η > 0`, `P(X_N ≥ n⁴ + 2⌈vn²/2⌉) ≥ (e^(−v) − η) P̄` for all large `n`. The upper bound for `x ≥ 0` is `tail_exp`. `tail_shift`: for `n ≥ 3`, `v ≥ 0` and `0 < κ ≤ 1`, `P(X_N ≥ n⁴ + (v−κ)n²) ≤ e^κ (e^(1/n²) + 600(κ + 1/n²)) e^(−v) P̄`. The uniform convergence on compact sets of real `v` is not proved, and it does not follow from these bounds for negative `v`. |
| `P(Y_N = 0) = (2 + o(1))P̄/n²` | Replaced | `fp_le`: `P(X_N = n⁴) + P(X_N = n⁴ + 1) ≤ 6P̄/n²` for `n ≥ 3`. |
| Lemma 6(c) | Replaced | `fm_le`: `P(X_N = j) ≤ 600P̄/n²` for `n ≥ 3` and integers `j ≥ n⁴ − 2n²`. `win_mass`: for `n ≥ 3`, a natural `g ≤ 2n²` and an integer `j > n⁴`, `P(j − g ≤ X_N < j + g) ≤ 2g · 600P̄/n²`. The constant `2κe^κ + o(1)` is not proved. |
| Lemma 7(a) | Proved | `fg_nonpos_of_shallow`: for `0 < ε ≤ 1/2` and all large `n`, `gain(h, x) ≤ 0` whenever `εn³ ≤ h ≤ N` and `x − n⁴ ≤ (1−ε)√(2hn)`. The strict inequality in the proof of the text is not proved. |
| The likelihood estimate in the proof of Lemma 7(a) | Replaced | `moderate_tail`: for `0 < ε ≤ 1/2` and all large `n`, `P(X_h ≥ (1−ε)√(2hn) + 1) ≥ n^6 e^(−n)` for the fair walk and every `h ≥ 1` with `h ≥ εn³`. |
| Lemma 7(b) | Proved | `fg_ge_of_deep`: for `0 < ε ≤ 1/2` and all large `n`, `gain(h, x) ≥ (1−ε) K r̄ h` whenever `1 ≤ h ≤ N` and `x − n⁴ ≥ (1+ε)√(2hn)`. For a fixed margin `ε` and any `η > 0`, apply it to `min(ε, η)`. |
| Lemma 8(a) | Replaced | `half_le_ev` for the fair walk. It gives the term `2ε` in `amer_upper` and `step_upper` below. |
| Lemma 8(b) | Replaced | `sq_excess_le_ev`: `((x − g)^+)² ≤ E_x ((X_h − g)^+)²` for every up-probability in `[1/2, 1]`, real `g` and all `h` and `x`. `sq_tail`: `E ((X_N − n⁴ − g)^+)² ≤ 2n⁴ e^((1−g)/n²) P̄` for `n ≥ 1` and natural `g`. They give the term `32e^(−√W/4)` in `step_upper`. The series `ω(W)` is not used. |
| Lemma 8(c) | Replaced | `win_center`: for the fair walk, integers `g ≥ 1` and `j > n⁴`, and `4h ≤ g²`, `P_j(j − g ≤ X_h < j + g) ≥ 1/2`. With `win_mass` this gives the term with `κ` in `step_upper`. No deviation bound for arbitrary stopping times is proved, and none of the three parts of Lemma 8 is proved for them. |

### Sections 11 and 12. The limits

| Step | Status | Lean |
|---|---|---|
| Section 11, upper bound, with `φ` | Replaced | `amer_upper`: let `n ≥ 1`, `0 < ε ≤ 1/2`, and let the conclusion of Lemma 7(a) hold for `n` and `ε`. Then `A − E_N ≤ S_n (2ε + e^(1/n²)/(1−ε)²)`. `amer_upper_limit`: for every `η > 0` and all large `n`, `A − E_N ≤ S_n (1 + η)`. |
| Section 11, the staircase barrier | Proved | Let `ε > 0` and `0 = v_0 ≤ v_1 ≤ … ≤ v_m`. Let `h_i = ⌊½v_i²n³⌋`, and let `n` be so large that `h_i ≤ N` for all `i`. The barrier has `h_i` steps left at its start dates and the levels `⌈n⁴ + (1+ε)v_i n²⌉`. `Dv_start`: at a start date with `h_i ≥ 1` the exercise condition holds if the walk is at or above the level `i`. So the barrier stops there if it has not stopped earlier. `Dv_gain`: if the bound of `fg_ge_of_deep` holds for `n` and `ε`, each stop of the barrier with `h ≥ 1` steps left gains at least `(1−ε) K r̄ h`. |
| Section 11, sampling without replacement | Replaced | `tail_early_ge`: let the up-probability be in `[1/2, 1]`, `j` an integer, `J > j` real, `η ≥ 0`, and `P_j(X_i ≥ J) ≤ η` for all `i ≤ h`. Then `P_x(X_n ≥ j) ≥ P_x(X_(n+h) ≥ J) − 2η P_x(X_(n+h) ≥ j)` for all `n` and `x`. `early_tail_lower`: for `g ≥ 0`, `κ, η > 0`, real `V` and all large `n`, `P(X_(N−h) ≥ z) ≥ (e^(−(g+2κ)) − η) P̄` for all natural `h ≤ N` with `h ≤ Vn³` and all integers `z` with `n⁴ ≤ z ≤ n⁴ + gn² + 1`. |
| (19) | Replaced | `step_lower_limit`: for `0 = v_0 ≤ v_1 ≤ … ≤ v_m`, `η > 0` and all large `n`, `J_m − E_N ≥ S_n (Σ ½(v_i² − v_(i−1)²)e^(−v_i) − η)`. The lower limit (19) for fixed `ε`, `κ` and `V̄` is not proved. |
| Finer staircases, and the premium | Proved | `exists_stepSum_near_one`: for every `ε > 0` some `m ≥ 1` has `c_m ≥ 1 − ε`. `premF_limit`: `(A − E_N)/S_n → 1`. `premF_pos`: `A > E_N` for all large `n`. |
| Section 12, lower bound for `J_m` | Proved | `stepF_lower`: for every `m`, every `η > 0` and all large `n`, `J_m − E_N ≥ S_n (c_m − η)`. |
| A later stop happens at one position | Proved | `jj_eq`: for `u > 1` and a threshold `b`, at most one integer `x` has `u^(−x) ≤ b` and not `u^(−(x−1)) ≤ b`. The proof of `step_upper` shows that an early stop after the start date of the active step is at this position. |
| The two kinds of stops, and the upper limit | Replaced | `step_upper`: let `n ≥ 3`, `0 < ε ≤ 1/2`, let the conclusion of Lemma 7(a) hold for `n` and `ε`, and let `W ≥ 1`, `0 < κ ≤ 1` and `4W ≤ εκ²n`. Then every barrier with nondecreasing dates `a_1 ≤ … ≤ a_m` and real thresholds has a value minus `E_N` of at most `S_n (2ε + 32e^(−√W/4) + 2400Wm(κ + 1/n²) + (1−ε)^(−3) F Σ ½(v_i² − v_(i−1)²)e^(−v_i))`. Here `F = e^κ (e^(1/n²) + 600(κ + 1/n²))`, `v_0 = 0`, `v_i = (1−ε)√(2h_i/n³)`, and `h_1 ≤ … ≤ h_m` are the numbers of steps left at the start dates, with `0` for a date after `N`. `stepF_upper`: for every `m`, every `η > 0` and all large `n`, `J_m − E_N ≤ S_n (c_m + η)`. The displayed upper limit with `ω(W)` is not proved. |
| No delay | Proved by another argument | `zeroF_upper`: for every `η > 0` and all large `n`, `J_1^0 − E_N ≤ S_n η`. `zeroF_nonneg`: `J_1^0 ≥ E_N`. |
| Division, and the end of the proof | Proved | `stepF_share`, `zeroF_share`, and the compared theorems `explicit_family`, `worst_case_share` and `m_step_barrier_loss`. |
