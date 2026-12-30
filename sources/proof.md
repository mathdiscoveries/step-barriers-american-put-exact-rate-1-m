# Proof

**Plan.** Part 1: stop only inside the optimal exercise region, with a threshold that is constant on m blocks of time ("cells"). The value lost is exactly the expected sum, discounted to time 0, of the one-step exercise advantages at the nodes visited before stopping where one should have stopped but did not. Section 1 passes from the original law to a tilted law P_*, and the probabilities in the rest of this outline of Part 1 are taken under P_*. Given that a path makes such a mistake in one cell, it is stopped by the start of the next cell with conditional P_*-probability at least 1/2, so mistakes are rarely repeated, and the loss is about (length of a cell) × (probability of ever entering the exercise region that early). A tail estimate for entry times then lets m cells be chosen with total loss O(1/m) of the premium. Parts 2 and 3: in the explicit family the problem becomes the approximation of the area under a fixed decreasing curve by m steps.

# Part I. The upper bound on the loss

## 1. Notation and a change of probability

Put s = log u, r = log R, p = 1 − q, ℓ = log(uq/p). Since uq/p = (uR−1)/(u−R) > 1, ℓ > 0. Let X_t = −log_u S_t (a stock down-move raises X by one), k = −log_u K, and Y_t = X_t − k, the **depth**. The put is in the money iff Y_t > 0. Put

    g(y) = (1 − e^(−sy))^+,  w(y) = e^(−ℓy) g(y),  M = min(1, s/ℓ),  δ = tanh((s+ℓ)/2),  α = tanh(s/2).

Then Z_t = K R^(−t) g(Y_t), and 0 ≤ w ≤ M, because g(y) ≤ min(1, sy) and ye^(−ℓy) ≤ 1/ℓ for y > 0. Direct substitution gives p = 1/(1+e^(ℓ−s)) and R = pe^ℓ + qe^(−ℓ) = cosh((s+ℓ)/2)/cosh((s−ℓ)/2). So e^(ℓX_t − rt) is a mean-one martingale. Let P_*, E_* be the law with this density. Under P_* the increments of X are independent, +1 with probability pe^ℓ/R = (1+δ)/2 and −1 otherwise. Similarly the density e^(−sX_t − rt) makes −X a walk with the P_*-law of X. We extend the walk beyond N by independent increments when needed. In expressions such as E_* f(y + X_h) the walk starts at 0. Since δ > 0, comparison with a fair walk gives

    P_*(X_h ≥ 0) ≥ 1/2 for every h ≥ 0.                                                        (0)

With h steps left let G_h(y) = g(y) − e^(−rh) E g(y+X_h) be the gain from stopping at depth y over waiting to maturity (in units of strike), and W_h(y) = e^(−ℓy)G_h(y). Changing measure, W_h(y) = w(y) − E_* w(y+X_h). For y > 0, g(y') = 1 − e^(−sy') + (e^(−sy')−1)^+ and E e^(−sX_h−rh) = 1, so

    G_h(y) = 1 − e^(−rh) − C_h(y),  C_h(y) = e^(−sy) E_*[(1 − e^(−s(X_h − y)))^+] ≥ 0;            (1)

for the call term take e^(−s(y+X_h)) out of (e^(−s(y+X_h))−1)^+, use the second density, and replace −X by X. For y ≤ 0, G_h(y) ≤ 0. Hence

    W_h(y) ≤ min(rh, M).                                                                        (2)

For a stopping time τ ≤ N, E Z_τ = K e^(−ℓk) E_* w(Y_τ). We normalize all values by Ke^(−ℓk). The normalized premium is

    V = (A − E_N)/(Ke^(−ℓk)) = max_τ E_* w(Y_τ) − E_* w(Y_N),  and  E_*w(Y_τ) − E_*w(Y_N) = E_* W_{N−τ}(Y_τ).   (3)

## 2. The exercise region

Depths attainable by the walk lie in the coset 𝓛 = −k + ℤ; below, depths are in 𝓛. Let v_0 = w and v_h(y) = max(w(y), E_* v_{h−1}(y+X_1)), the value with h steps left; it equals max_{ρ≤h} E_* w(y+X_ρ). Let κ_h(y) = w(y) − E_* v_{h−1}(y+X_1) and Γ_h = {y ∈ 𝓛 : y > 0, κ_h(y) ≥ 0}, for h ≥ 1. As w(y) = 0 for y ≤ 0,

    v_h(y) = E_* v_{h−1}(y+X_1) + κ_h(y) 1{y ∈ Γ_h}.                                             (4)

**Lemma 1.** (a) Γ_h is an up-set of 𝓛 ∩ (0,∞) and Γ_{h+1} ⊂ Γ_h. (b) W_h ≥ 0 on Γ_h. (c) On Γ_h, 0 ≤ κ_h ≤ 1 − e^(−r) ≤ r. (d) Let z ∈ 𝓛 maximize w. Then 0 < z ≤ 1 + 1/ℓ and z ∈ Γ_h for all h ≥ 1. So B(h) := min Γ_h exists, is nondecreasing in h, and lies in [y_0, z], where y_0 ∈ (0,1] is the least positive element of 𝓛.

*Proof.* (a) Return to the original law: e^(ℓy)v_h(y) = ṽ_h, the undiscounted-units American value, which as a function of the price ratio π = e^(−sy) is sup_ρ E R^(−ρ)(1 − πS_ρ)^+. It is nonincreasing in π and 1-Lipschitz, as E R^(−ρ)S_ρ = 1. The sign of κ_h(y) is that of c_h(π) = 1 − π − R^(−1)E ṽ_{h−1}(πS_1) for π < 1. For π' < π < 1, c_h(π') − c_h(π) ≥ (π−π') − R^(−1)E[S_1](π−π') = 0. So κ_h ≥ 0 persists when the depth increases. Since v_{h−1} is nondecreasing in h, κ_h is nonincreasing in h.
(b) w(y) ≥ E_*v_{h−1}(y+X_1) ≥ E_*w(y+X_h) on Γ_h.
(c) For y > 0, κ_h(y) ≤ w(y) − E_*w(y+X_1) = e^(−ℓy)[g(y) − R^(−1)E g(y+X_1)] ≤ e^(−ℓy)[1 − e^(−sy) − R^(−1)E(1 − e^(−s(y+X_1)))] = e^(−ℓy)(1 − R^(−1)).
(d) On (0,∞) w increases up to s^(−1)log(1+s/ℓ) ≤ 1/ℓ and strictly decreases afterwards, to 0. So a maximizer z exists, and z > 1 + 1/ℓ is impossible since then w(z−1) > w(z). As v_{h−1} ≤ max_𝓛 w = w(z), κ_h(z) ≥ 0. The rest follows from (a). ∎

Let σ = inf{t < N : Y_t ∈ Γ_{N−t}} (∞ if there is none), the first entry into the exercise region, and for real b ≥ 0

    𝒯(b) = P_*(σ < ∞, N − σ ≥ b).

## 3. Staircases on cells: the loss lemma

Partition {1,…,N} (remaining times) into consecutive integer intervals, **cells**. From the largest remaining times to the smallest let them be Q_1,…,Q_n, with g_j = max Q_j and e_j = min Q_j; so g_1 = N, e_n = 1, g_{j+1} = e_j − 1. Consider the policy which, at a time with h ∈ Q_j steps left, stops iff Y ≥ B(g_j), and stops at N at the latest. Since Y_t ≥ β iff S_t ≤ u^(−(β+k)), this is an n-step barrier with a_j = N − g_j (its thresholds are nondecreasing in time). By Lemma 1(a) it stops before N only at nodes of the exercise region. Let τ be its stopping time. By (4) and optional stopping, as v_{N−τ}(Y_τ) = w(Y_τ),

    Loss := (A − E Z_τ)/(Ke^(−ℓk)) = E_* Σ_{t<τ} κ_{N−t}(Y_t) 1{Y_t ∈ Γ_{N−t}}.                   (5)

Call a time t < min(τ,N) *lossy* if Y_t ∈ Γ_{N−t}. Let 𝓔_j be the event that there is a lossy time with N−t ∈ Q_j, and let Loss_j be the part of (5) from cell j. No time with N − t = g_j is lossy.

**Lemma 2.** (a) Let e be the minimum of Q_j. Then Σ_{i≤j} P_*(𝓔_i) ≤ 2𝒯(e).
(b) Loss_j ≤ r (g_j − e_j) P_*(𝓔_j).
(c) Loss_j ≤ (r/δ)(B(g_j) − B(e_j)) P_*(𝓔_j).
(d) Loss_j ≤ r Σ_{h∈Q_j} 𝒯(h).

*Proof.* (a) Let t be the first lossy time in cell i, i < j, with h steps left, y = Y_t ∈ Γ_h. By (0), with conditional probability ≥ 1/2 the depth at remaining time g_{i+1} < h is at least y, hence in Γ_h ⊂ Γ_{g_{i+1}}, and the policy has stopped by then. So, if q_l is the probability that at least l of 𝓔_1,…,𝓔_j occur, q_{l+1} ≤ q_l/2, and Σ_{i≤j}P_*(𝓔_i) = Σ_l q_l ≤ 2q_1. A lossy time in Q_1 ∪…∪ Q_j forces N − σ ≥ e.
(b) By Lemma 1(c) each lossy time costs at most r, and there are at most g_j − e_j of them in the cell.
(c) Let t be the first lossy time in the cell, h = N−t. Then Y_t ≥ B(h) ≥ B(e_j). All later lossy times in the cell precede the first visit to depth B(g_j) (at which the policy stops). The walk has unit steps and drift δ, so the expected time to climb the integer distance B(g_j) − Y_t is (B(g_j) − Y_t)/δ.
(d) If t with N−t = h is lossy then N − σ ≥ h. ∎

So an n-cell partition proves A − J_n ≤ Ke^(−ℓk)·Loss, and it remains to bound Loss by O(1/n)·V. If a construction uses at most m steps, it is an m-step barrier (repeat the last date and threshold).

**The case ℓ ≥ e^(−200).** B takes at most z − y_0 + 1 ≤ 2 + e^200 values. Take as cells the level sets of h ↦ B(h). By Lemma 2(c) the loss is 0. So A = J_m if m ≥ 2 + e^200, and for smaller m Part 1 is trivial because J_m ≥ E_N and e^2400/m > 1. **From now on ℓ < e^(−200).**

**The case −k ≥ z.** Then Y_0 ∈ Γ_N, stopping at time 0 is optimal and A = J_1. **From now on −k < z.**

## 4. Estimates for the gain

Put H = 1/(ℓδ), ε = e^(−60), h_0 = e^140. Then

    ℓα/2 ≤ r ≤ ℓα,  M/4 ≤ rH ≤ 1,  rH ≤ 3M/2,  δ ≥ ℓ/3,  H ≥ 1/ℓ > h_0.                          (6)

Indeed d/dx [log cosh((s+x)/2) − log cosh((s−x)/2)] = sinh s/(cosh s + cosh x), which lies between α/2 and α for 0 ≤ x ≤ ℓ (it equals α at x = 0, and cosh x ≤ 2 + cosh s). Next, rH ∈ [α/(2δ), α/δ]; α ≤ δ; concavity of tanh gives α/δ ≥ s/(s+ℓ) ≥ M/2; and δ ≥ tanh(ℓ/2) ≥ ℓ/3, α ≤ min(1,s/2) give α/δ ≤ 3M/2 (use α/δ ≤ 1 if s ≥ ℓ, and α/δ ≤ 3s/(2ℓ) otherwise). By (6), 1 − e^(−rh) ≥ rh/2 for h ≤ H.

For real 1 ≤ h ≤ H let

    L(h) = 4 − log(ℓ√h),  f(h) = min(h, √(hL(h))),  μ(h) = δh + f(h).

As ℓ√H = √(ℓ/δ) ≤ √3, L > 3. So μ(h) ≥ √h, and for 1 ≤ a ≤ b ≤ H

    (b/a)^(1/4) ≤ μ(b)/μ(a) ≤ b/a,                                                               (7)

because the derivative of log √(hL) in log h is 1/2 − 1/(4L) ∈ [1/4, 1], and such ratio bounds pass to minima and sums.

**Lemma 3.** Let h be an integer, 1 ≤ h ≤ H.

    y ≥ 100 μ(h)  ⟹  G_h(y) ≥ rh/4.                                                             (8)
    h ≥ h_0, y > 0, G_h(y) ≥ 0  ⟹  y + δh ≥ ε μ(h).                                             (9)

*Proof of (8).* If y ≥ h then C_h(y) = 0 and G_h ≥ rh/2. Let y < h. Then f(h) = √(hL) and δ < 1/100, so s < 1. A ±1 step minus its mean has log moment generating function at most θ²/2 (its second derivative is the variance of a sign), so P_*(X_h − δh ≥ v) ≤ e^(−v²/(2h)) for v ≥ 0. With a = y − δh ≥ 99√(hL),

    C_h(y) ≤ s E_*(X_h − y)^+ ≤ s ∫_a^∞ e^(−v²/(2h))dv ≤ s(h/a)e^(−a²/(2h)) ≤ s√h e^(−2L).

By (6) and α ≥ s/3, r ≥ ℓs/6. Since ℓ√h = e^(4−L), rh/4 ≥ s√h e^(4−L)/24 ≥ s√h e^(−2L), as L > 3. So G_h ≥ rh/2 − rh/4.

*Proof of (9).* Suppose y > 0 and y + δh < εμ(h) = ε(δh + f(h)). Then y + δh ≤ 2εf(h), so δ ≤ 2ε, s + ℓ = 2 artanh δ ≤ 3δ ≤ 6εf(h)/h, and e^(4−L) = ℓ√h ≤ 6ε√L. The last inequality fails at L = 55, and for smaller L its left side is larger and its right side smaller. So L > 55.

Compare P_*(X_h ≥ y + √h) from below with the fair walk. Let v = (y + 3√h)/h < 1 and consider the auxiliary walk with drift v. By Chebyshev its endpoint x lies in [y+√h, y+5√h] with probability ≥ 3/4. Its likelihood relative to the fair walk is (1+v)^((h+x)/2)(1−v)^((h−x)/2) ≤ e^(vx), and there vx ≤ (y+3√h)(y+5√h)/h ≤ 2y²/h + 31. So the fair probability, and hence the P_*-probability, of X_h ≥ y+√h is at least (3/4)exp(−2y²/h − 31). On this event 1 − e^(−s(X_h−y)) ≥ ½min(1, s√h). Also sy + 2y²/h ≤ 20ε²f(h)²/h ≤ 20ε²L ≤ L/100, and s√h ≤ 6ε√L gives min(1,s√h) ≥ s√h/(1+√L). By (1),

    C_h(y) ≥ (3/8) min(1,s√h) exp(−sy − 2y²/h − 31) ≥ s√h e^(−33−L/100)/(1+√L) > s√h e^(4−L) = sℓh ≥ rh.

The strict inequality is 0.99L > 37 + log(1+√L), true at L = 55 and hence, by differentiation, for L ≥ 55. Since 1 − e^(−rh) ≤ rh, G_h(y) < 0. ∎

## 5. Entry times

For integers j let T_j = inf{t ≥ 0 : X_t ≥ j}, F(j) = P_*(T_j ≤ N), c = ⌈k⌉ + 8 and P_0 = F(c).

**Lemma 4.** For h_0 ≤ b ≤ H, 𝒯(b) ≤ 16 F(c + ⌈εμ(b)/8⌉).                                          (10)

*Proof.* Let N − σ = h ≥ b, y = Y_σ > 0. By Lemma 1(b), G_h(y) ≥ 0. We claim y + δh ≥ εμ(b). For h ≤ H this is (9) and (7). For h > H, y + δh > δH = 1/ℓ, while μ(H) ≤ 5/ℓ: with a = ℓ√H ≤ √3, √(H L(H)) = a√(4 − log a)/ℓ ≤ 4/ℓ, as a²(4−log a) is increasing on (0,√3].
Next, P_*(X_h ≥ δh/4) ≥ 1/16. If δ√h ≥ 2, Chebyshev bounds the complementary probability by 16/(9δ²h) ≤ 4/9. If δ√h < 2, then δh/4 ≤ √h/2, and it suffices that a fair endpoint U satisfies P(U ≥ √h/2) ≥ 3/32: from E U² = h, E U⁴ = 3h² − 2h and Cauchy–Schwarz, 3h/4 ≤ E[U²; U² ≥ h/4] ≤ (3h² P(U² ≥ h/4))^(1/2), and U is symmetric.
So with conditional probability ≥ 1/16, Y_N ≥ y + δh/4 ≥ εμ(b)/4, that is X_N ≥ k + εμ(b)/4 ≥ c + ⌈εμ(b)/8⌉; the last step holds since c < k + 9 and εμ(b)/8 ≥ e^(−60)e^(70)/8 > 10. ∎

**If P_0 = 0**, then 𝒯(h_0) = 0. Let h_1 = ⌈h_0⌉. Take the one-point cells {1},…,{h_1} and the single cell {h_1+1,…,N} (those that are nonempty after intersecting with {1,…,N}). By Lemma 2(b),(d) the loss is 0, with at most h_1 + 1 steps. **From now on P_0 > 0.**

Let D ≥ 1 be the least integer with F(c+D) ≤ P_0/8; it exists as F(j) = 0 for j > N.

**Lemma 5.** (a) F(c+D−1) > P_0/8, and F(c+2iD) ≤ 2·4^(−i)P_0 for integers i ≥ 0. Hence F(c+j) ≤ 8P_0 e^(−j/(2D)) for integers j ≥ 0, and                                                             (11)

    𝒯(b) ≤ 128 P_0 exp(−εμ(b)/(16D)),  h_0 ≤ b ≤ H.                                              (12)

(b) Let j ≥ c, d ≥ 1 be integers with either j > 0 and

    c + D − 1 − j ≥ δd + 8√d,                                                                    (13)

or j ≤ 0 and d ≤ N. Then P_*(T_j ≤ N−d) ≥ 7P_0/64.                                                (14)

*Proof.* (a) The first claim is minimality of D (for D = 1 it is trivial). Let Q(j) = P_*(X_N ≥ j). By (0) at time T_j, Q ≤ F ≤ 2Q. The sequence i ↦ Q(c+2i) is a (shifted) tail sequence of a binomial law. Such tails are log-concave: for binomial masses a_i the ratios a_{i+1}/a_i decrease, so Σ_{l≥0}a_{i+l}/a_i decreases, and the ratio of consecutive tails is 1 minus its reciprocal; below the support the tail is constantly 1 (ratio 1), and beyond it is 0, which preserves log-concavity. Taking every D-th term, i ↦ Q(c+2iD) is log-concave, and Q(c+2D) ≤ F(c+D) ≤ P_0/8 ≤ Q(c)/4. So Q(c+2iD) ≤ 4^(−i)Q(c) and F(c+2iD) ≤ 2·4^(−i)P_0. For general j round down to a multiple of 2D: F(c+j) ≤ 2·4^(1−j/(2D))P_0 ≤ 8P_0e^(−j/(2D)). Insert this in (10).
(b) If j ≤ 0, T_j = 0 ≤ N−d. Let j > 0. A path reaching c+D−1 by time N visits j first, at time T_j. If N−d < T_j ≤ N, it must afterwards climb at least δd + 8√d within d steps, so the centred walk X_t − δt exceeds 8√d at some time ≤ d; by Kolmogorov's inequality this has conditional probability ≤ d/(64d) = 1/64. Therefore P_0/8 < F(c+D−1) ≤ P_*(T_j ≤ N−d) + F(j)/64 ≤ P_*(T_j ≤ N−d) + P_0/64. ∎

## 6. Large D

Suppose D ≥ 200/ℓ. *Lower bound for V.* Let j = ⌈k + 1/ℓ⌉ and d = ⌈64H⌉ ≤ 65H. Then j ≥ c. If j ≤ 0 then −k ≥ 1/ℓ; since −k < z, also z − 1 ≥ −k ≥ 1/ℓ, contradicting w(z) ≥ w(z−1) and the strict decrease of w beyond 1/ℓ. So j > 0. As j < k + 1/ℓ + 1, the left side of (13) is at least 199/ℓ, and δd + 8√d ≤ 65/ℓ + 8√195/ℓ < 199/ℓ, using H ≤ 3/ℓ². By (14), P_*(T_j ≤ N−d) ≥ 7P_0/64.
Stop at T_j if T_j ≤ N − d, otherwise at N. At such a stop y = j − k ∈ [1/ℓ, 1/ℓ+1), so w(y) ≥ e^(−1−ℓ)(1−e^(−s/ℓ)) ≥ e^(−1−ℓ)(1−e^(−1))M ≥ M/5. With h ≥ 64H steps left, P_*(X_h < δh/4) ≤ 16/(9δ²h) ≤ ℓ/(36δ) ≤ 1/12, and otherwise a := ℓX_h ≥ 16 and, as g is concave on [0,∞) with g(0) = 0, w(y+X_h) ≤ e^(−a)(1 + X_h/y)w(y) ≤ (1+a)e^(−a)M ≤ M/100. So W_h(y) ≥ M/5 − M/12 − M/100 ≥ M/10, and by (3)

    V ≥ 7P_0M/640.

*Loss.* Let n ≥ 1. Take the one-point cells {1},…,{h_1}, and divide {h_1+1,…,N} into at most n cells as follows: split [y_0, z] into n intervals of length (z−y_0)/n ≤ 2/(ℓn) and group together the h for which B(h) is in the same interval; B is monotone, so these are intervals of h (**level cells**). One-point cells have no loss. By Lemma 2(c) and (a), and 𝒯(h_0) ≤ 16P_0 from (10),

    Loss ≤ (2rH/n)·2𝒯(h_0) ≤ (3M/n)·32P_0 = 96MP_0/n ≤ e^10 V/n,

with at most h_1 + n steps.

## 7. Moderate D

Suppose D < 200/ℓ. Let t be the largest positive integer ≤ min(N,H) with μ(t) ≤ D/1000; if there is none let t = 1 (*fallback*).

**Lower bound:** V ≥ e^(−1610) r t P_0.                                                              (15)

Outside the fallback, D ≥ 1000. Let j = c + ⌈D/4⌉. The left side of (13) with d = t is at least 3D/4 − 2 ≥ 8D/1000 ≥ 8μ(t) ≥ δt + 8√t. By (14) and (0), P_*(X_{N−t} ≥ j) ≥ 7P_0/128. On this event y = X_{N−t} − k ≥ D/4 ≥ 100μ(t), so G_t(y) ≥ rt/4 by (8). In the fallback let j = c − 1. Reaching c by time N implies reaching c−1 by time N−1 (also if c ≤ 0), so P_*(X_{N−1} ≥ j) ≥ P_0/2; there y ≥ 7, the call in (1) vanishes and G_1 = 1 − e^(−r) ≥ r/4. In both cases remove the event X_{N−t} ≥ c + 8D, which has probability ≤ F(c+8D) ≤ P_0/128 by (11). An event of probability ≥ 6P_0/128 remains, on which G_t ≥ rt/4 and ℓy ≤ ℓ(9+8D) < 1601. Stopping at time N−t on it, and at N otherwise, gives V ≥ (6/128)(rt/4)e^(−1601)P_0 by (3), which implies (15).

**Tail bound:** with η = e^(−75) and E(x) = exp(−ηx^(1/4)),

    𝒯(b) ≤ 350 P_0 E(b/t),  h_0 ≤ b ≤ H.                                                         (16)

If b ≤ 2t this follows from 𝒯(b) ≤ 128P_0 and E(b/t) ≥ e^(−1). If b > N, 𝒯(b) = 0. Otherwise 2t < b ≤ min(N,H), so t+1 ≤ min(N,H) and by the choice of t (also in the fallback, where μ(1) > D/1000) and (7), μ(t) ≥ μ(t+1)/2 > D/2000 or directly μ(t) > D/1000. By (7), μ(b) ≥ (b/t)^(1/4)D/2000, and (12) gives (16) because e^(−60)/32000 ≥ e^(−75) and 128 ≤ 350.

**Cells.** Let n ≥ 2, H' = ⌊H⌋ (so H' ≥ h_1), and ξ_i = i/(n−i) for 0 ≤ i ≤ n−1; thus 1 + ξ_i = n/(n−i) and ξ_{n−1} = n−1. Use, always intersected with {1,…,N} and omitting empty sets,

- the one-point cells {1},…,{h_1};
- *time cells* Q^i = {h ∈ (h_1, H'] : tξ_{i−1} < h ≤ tξ_i}, 1 ≤ i ≤ n−1, and Q^n = {h ∈ (h_1,H'] : h > t(n−1)};
- at most n level cells for {H'+1,…,N}, as in Section 6.

These are at most h_1 + 2n steps. One-point cells have no loss.

*Time cells i ≤ n−1.* The difference between the maximum and minimum of Q^i is at most t(ξ_i − ξ_{i−1}) = (t/n)(1+ξ_i)(1+ξ_{i−1}) ≤ (2t/n)(1+ξ_{i−1})², since (1+ξ_i)/(1+ξ_{i−1}) = (n−i+1)/(n−i) ≤ 2. Group the cells by the integer l ≥ 0 with 2^l ≤ 1+ξ_{i−1} < 2^(l+1). All h in the cells of group l satisfy h > t(2^l − 1) and h > h_1. So Lemma 2(a) (its left side includes all cells with larger remaining times) and (16) give Σ_{group l}P_*(𝓔_i) ≤ 700P_0E(2^l−1). By Lemma 2(b) the total loss of these cells is at most

    Σ_l r(2t/n)4^(l+1)·700P_0E(2^l−1) = 5600 (rtP_0/n) Σ_{l≥0} 4^l E(2^l−1).

For l ≥ 1, 2^l − 1 ≥ 2^(l−1), and e^(−x) ≤ 9!x^(−9) gives 4^lE(2^l−1) ≤ 9! η^(−9) 4^l 2^(−9(l−1)/4). The sum is at most 1 + 9! e^675 · 2^(9/4)/(2^(1/4)−1) ≤ e^692. So this part is ≤ e^701 rtP_0/n.

*Time cell Q^n.* By Lemma 2(d) and (16), since E is decreasing and t(n−1) is an integer, its loss is at most

    350rP_0 Σ_{h>t(n−1)} E(h/t) ≤ 350 rtP_0 ∫_{n−1}^∞ E(x)dx ≤ 350 (rtP_0/n) ∫_0^∞ (1+x)E(x)dx = 350(rtP_0/n)(4·3! η^(−4) + 4·7! η^(−8)) ≤ e^617 rtP_0/n.

*Level cells.* As in Section 6, with 𝒯(H) in place of 𝒯(h_0) (here all h ≥ H'+1 > H), the loss is at most (4rH/n)·350P_0E(H/t) = 1400(rtP_0/n)(H/t)E(H/t) ≤ e^310 rtP_0/n, since sup_x xE(x) = (4/(eη))^4.

Together with (15), Loss ≤ e^702 rtP_0/n ≤ e^2312 V/n, with at most h_1 + 2n steps.

## 8. Conclusion of Part 1

Let h_1 = ⌈e^140⌉. If m < 4h_1, the claim holds because e^2400/m > 1 and J_m ≥ E_N. If m ≥ 4h_1, let n = ⌊(m−h_1)/2⌋ ≥ 3m/8 − 1 ≥ m/8. In every case above we found a barrier with at most h_1 + 2n ≤ m steps (at most h_1 + 1 when P_0 = 0) and Loss ≤ e^2312V/n ≤ 8e^2312V/m ≤ e^2400V/m. Multiplying by Ke^(−ℓk), A − J_m ≤ (e^2400/m)(A − E_N). The cases ℓ ≥ e^(−200) and −k ≥ z were settled in Section 3. ∎

**Remark (one barrier).** The policy of Section 3 gains, in each cell, at most J_1 − E_N: the one-step barrier with start date N − g_j and depth level B(g_j) stops only in the exercise region, where gains are nonnegative, and it makes every stop the policy makes in cell j. Hence an n-cell policy gains at most n(J_1 − E_N). Taking m = ⌈2e^2400⌉, the policy constructed for Part 1 has at most m cells and recovers at least half of the premium, so it also gives a uniform positive share for a single delayed barrier.

# Part II. The explicit family and the lower bound on the loss

## 9. The constants c_m

Since ∫_0^∞ ve^(−v)dv = 1, for 0 = v_0 ≤ v_1 ≤ … ≤ v_m, v_{m+1} = ∞,

    1 − Σ_{i=1}^m ½(v_i² − v_{i−1}²)e^(−v_i) = Σ_{i=1}^{m+1} ∬_{v_{i−1}<v<x<v_i} v e^(−x) dv dx.        (17)

(For i ≤ m the double integral is ∫ v(e^(−v) − e^(−v_i))dv; for i = m+1 it is ∫_{v_m}^∞ ve^(−v)dv.)

*Bound for all m.* The points v_i cut [1,3] into at most m+1 pieces, of total length 2. By Cauchy–Schwarz the squares of the lengths sum to at least 4/(m+1). On [1,3]², ve^(−x) ≥ e^(−3). So (17) is at least 2e^(−3)/(m+1) ≥ e^(−3)/m, i.e. c_m ≤ 1 − e^(−3)/m.

*Asymptotic bound.* Fix 0 < η < V̄ and split [η,V̄] into l equal intervals I_1,…,I_l. Let n_i be the number of pieces into which the v's cut I_i; Σn_i ≤ m + l. As before, (17) is at least Σ_i A_i/n_i with A_i = ½|I_i|² min_{I_i}v · min_{I_i}e^(−x), and Σ_iA_i/n_i ≥ (Σ_i√A_i)²/(m+l). So liminf m(1−c_m) ≥ (Σ_i√A_i)². As l → ∞ this tends to ½(∫_η^V̄ √(ve^(−v))dv)², and as η → 0, V̄ → ∞ to ½(2^(3/2)Γ(3/2))² = ½·2π = π.

For m = 1, ½v²e^(−v) is maximal at v = 2, so c_1 = 2/e².

## 10. The family: set-up

Let n ≥ 2 be even, θ = e^(−n), N = n^6, u = e^θ, R = cosh θ, K = u^(−n^4). Then 1 < R < u and q = (cosh θ − e^(−θ))/(2 sinh θ) = 1/2. So under the original law P the depth is Y_t = X_t − n^4 with X a **fair** ±1 walk; depths are integers. Limits are for n → ∞; ε ∈ (0,1/2), κ ∈ (0,1), W ≥ 1 and m are fixed. Let

    P̄ = P(Y_N ≥ 0),  r̄ = 1 − 1/R ~ θ²/2,  ν = Y_N/n².

Nθ → 0, so R^(−t) = 1 − o(1) uniformly for t ≤ N. As in (1) and (3), for every stopping time τ ≤ N,

    (E Z_τ − E_N)/K = E[R^(−τ) G_{N−τ}(Y_τ)],  G_h(y) = 1 − R^(−h) − C_h(y),  C_h(y) = R^(−h)E(e^(θ(U_h−y)) − 1)^+  (y > 0),   (18)

with U_h = −X_h a fair walk, G_h(y) ≤ 0 for y ≤ 0, G_0 = 0, and always G_h(y) ≤ 1 − R^(−h) ≤ r̄h.

**Lemma 6 (terminal tail).** (a) P(Y_N ≥ x) ≤ e^(−x/n²)P̄ for x ≥ 0. (b) P(ν ≥ v)/P̄ → e^(−v), uniformly on compact sets of v ∈ ℝ. (c) P(|Y_N − j| ≤ κn²) ≤ (2κe^κ + o(1))P̄ uniformly in integers j ≥ 0.

*Proof.* N and n^4 are even, so Y_N is even. For even j with −N ≤ j ≤ N, P(X_N = j+2)/P(X_N = j) = (N−j)/(N+j+2), and beyond N the masses vanish. For n^4 ≤ j ≤ N this is ≤ (1−n^(−2))/(1+n^(−2)) ≤ e^(−2/n²), and (a) follows by comparing the tail sums termwise, shifted by 2⌈x/2⌉. For |j − n^4| ≤ V̄n² its logarithm is −(2/n²)(1+o(1)) uniformly. So P(Y_N = 2i)/P(Y_N = 0) = e^(−2i/n²)(1+o(1)) uniformly for |2i| ≤ V̄n²; summing, using (a) for the part beyond V̄n² and letting V̄ → ∞, gives (b) pointwise, in particular P(Y_N = 0) = (2+o(1))P̄/n². Monotone functions converging pointwise to a continuous limit converge uniformly on compacts. For (c), the masses at points ≥ −κn² are at most (e^κ+o(1))P(Y_N = 0), and the window contains at most κn²+1 even points. ∎

**Lemma 7 (sign and size of the gain).** For all large n:
(a) if εn³ ≤ h ≤ N and y ≤ (1−ε)√(2hn), then G_h(y) ≤ 0;
(b) if 1 ≤ h ≤ N and y ≥ (1+ε)√(2hn), then G_h(y) ≥ (1−o(1))r̄h, uniformly.

*Proof.* (a) Let y > 0, x = (1−ε)√(2hn) + 1. As C_h is nonincreasing in y and e^(θj) − 1 ≥ θ for j ≥ 1, C_h(y) ≥ ½θP(U_h ≥ x). Let v = (x+2√h)/h, which is O(1/n) uniformly for h ≥ εn³. Under the walk with drift v the endpoint U is in [x, x+4√h] with probability ≥ 3/4, and there its log-likelihood relative to the fair walk is

    (h/2)log(1−v²) + U artanh v ≤ −hv²/2 + (vh+2√h)v/(1−v²) = hv²/2 + 2v√h + O(hv⁴ + v³√h) ≤ (1−ε)²n + O(√n),

because v√h = (1−ε)√(2n) + O(1). So C_h(y) ≥ (3θ/8)exp(−(1−ε)²n − O(√n)), while 1 − R^(−h) ≤ r̄h ≤ Nθ²/2 = (θ/2)n^6e^(−n), as r̄ = 1 − 1/cosh θ ≤ θ²/2. Since (1−ε)² < 1, the first quantity is larger for all large n, uniformly in h and y, so G_h(y) < 0. For y ≤ 0 the claim is clear.
(b) Since θ(U_h−y) ≤ θN ≤ 1, C_h(y) ≤ 2θE(U_h−y)^+ ≤ 2θhP(U_h ≥ y) ≤ 2θh e^(−y²/(2h)) ≤ 2hθ^(1+(1+ε)²) = o(θ²h). And 1 − R^(−h) = 1−(1−r̄)^h ≥ r̄h − (r̄h)²/2 with r̄N → 0. ∎

**Lemma 8 (three ranges).** Let τ be any stopping time, h = N − τ.
(a) E[r̄h; Y_τ > 0, h < εn³] ≤ 2ε r̄n³P̄.
(b) E[r̄h; Y_τ ≥ (1−ε)√(2hn), h ≥ Wn³] ≤ ω(W) r̄n³P̄, where ω(W) = Σ_{j≥0}2^(j+2)We^(−½√(2^(j+1)W)) → 0 as W → ∞.
(c) P(Y_τ > 0, h ≤ Wn³, |Y_N − Y_τ| > κn²) = o(P̄), uniformly in τ.

*Proof.* After τ a fair walk is nonnegative at the end with probability ≥ 1/2. So P(Y_τ ≥ x, 𝓐) ≤ 2P(Y_N ≥ x) for any event 𝓐 known at time τ. This gives (a) (with x > 0, bounded by P̄), and with Lemma 6(a) it gives (b): on 2^jWn³ ≤ h < 2^(j+1)Wn³ the depth is at least (1−ε)√(2^(j+1)W)·n². For (c), the conditional probability of the deviation is at most 2exp(−κ²n⁴/(2Wn³)) → 0 by Hoeffding, and P(Y_τ > 0) ≤ 2P̄. ∎

## 11. The premium in the family

**Claim.** (A − E_N)/K = (1+o(1)) r̄n³P̄.

*Upper bound.* Let τ be any stopping time. Positive gain requires Y_τ > 0, and if h ≥ εn³ also Y_τ ≥ (1−ε)√(2hn), by Lemma 7(a). Write h = xn³; then √(2hn) = √(2x)n². By Lemma 8, up to a total error (2ε + ω(W) + o(1))r̄n³P̄, only stops with εn³ ≤ h ≤ Wn³ and |Y_N − Y_τ| ≤ κn² matter, and for them x ≤ φ(ν) := min(W, ((ν+κ)^+)²/(2(1−ε)²)). By Lemma 6(b), integrating over the compact range where φ' ≠ 0,

    E φ(ν)/P̄ = ∫φ'(v)P(ν ≥ v)/P̄ dv → ∫φ'(v)e^(−v)dv ≤ e^κ(1−ε)^(−2)∫_0^∞ v e^(−v)dv = e^κ(1−ε)^(−2).

So limsup (A−E_N)/(Kr̄n³P̄) ≤ 2ε + ω(W) + e^κ(1−ε)^(−2). Let κ → 0, W → ∞, ε → 0.

*Lower bound (staircases).* Fix x_1 > … > x_l > 0 = x_{l+1}, dates a_i = N − ⌊x_in³⌋ and depth thresholds (1+ε)√(2x_i)·n², an l-step barrier. At a stop with h steps left, while threshold i is active, h ≤ x_in³, so by Lemma 7(b) the gain is ≥ (1−o(1))r̄h ≥ 0. If Y_{a_i} is at least the i-th threshold, the barrier has stopped by time a_i, with gain ≥ (1−o(1))r̄x_in³. Given X_N = d, the last h steps are a sample without replacement from the N steps, so X_N − X_{N−h} has conditional mean hd/N and conditional variance at most h. For d ∈ [n⁴, n⁴+V̄n²] and h ≤ x_1n³ these are O(n) and O(n³), and by Chebyshev |Y_N − Y_{a_i}| ≤ κn² for all i with conditional probability 1 − o(1). Hence the barrier has stopped by a_i on {(1+ε)√(2x_i)+κ ≤ ν ≤ V̄} up to probability o(P̄), and summing by parts,

    liminf (E Z_τ − E_N)/(Kr̄n³P̄) ≥ Σ_{i=1}^l (x_i − x_{i+1})(e^(−(1+ε)√(2x_i) − κ) − e^(−V̄)).            (19)

Let V̄ → ∞, κ → 0, ε → 0: the right side tends to Σ_i(x_i − x_{i+1})e^(−√(2x_i)). With l → ∞ and finer partitions this approaches ∫_0^∞e^(−√(2x))dx = ∫_0^∞ve^(−v)dv = 1. In particular A > E_N for large n. ∎

## 12. m-step barriers in the family

**Claim.** (J_m − E_N)/(Kr̄n³P̄) → c_m for every m, and (J_1^0 − E_N)/(Kr̄n³P̄) → 0.

*Lower bound for J_m.* Use (19) with l = m and x_i = ½v_{m+1−i}² (coinciding or zero v's can be omitted, using fewer steps), and take the supremum over the v's.

*Upper bound.* Consider any m-step barrier (it may depend on n). In terms of depth it stops when Y_t ≥ β_i, where i = i(t) and β_i ∈ (−∞,∞]. By Lemma 7(a) and Lemma 8(a),(b), up to an error (2ε+ω(W))r̄n³P̄ the gain is at most the contribution of stops with εn³ ≤ h ≤ Wn³ and Y_τ ≥ (1−ε)√(2hn) > 0. Let i be the index active at such a stop.

*Later stops: τ > a_i.* Then i was also active at time τ−1 ≥ a_i and the barrier did not stop, so Y_{τ−1} < β_i ≤ Y_τ. Steps are ±1, so Y_τ = ⌈β_i⌉ =: j_i, a deterministic integer, and j_i > 0. By Lemma 8(c) and Lemma 6(c), the probability of a later stop of this kind with index i is at most (2κe^κ + o(1))P̄. Over all i these stops contribute at most r̄Wn³·m(2κe^κ+o(1))P̄.

*Stops at start dates: τ = a_i.* Let x = (N−a_i)/n³ ∈ [ε,W], one of at most m deterministic values w_1 < w_2 < … < w_{m'}, m' ≤ m. Outside an event of probability o(P̄) (Lemma 8(c)), ν ≥ (1−ε)√(2x) − κ. So the gain is at most r̄n³ max{w_i : (1−ε)√(2w_i) − κ ≤ ν} (0 if there is none). With w_0 = 0 the expected contribution is, by the uniform convergence in Lemma 6(b), at most

    r̄n³[Σ_{i=1}^{m'}(w_i − w_{i−1})P(ν ≥ (1−ε)√(2w_i) − κ) + o(P̄)] ≤ r̄n³P̄[e^κ Σ_i(w_i−w_{i−1})e^(−(1−ε)√(2w_i)) + o(1)] ≤ r̄n³P̄[e^κ(1−ε)^(−2)c_m + o(1)],

where the last step puts v_i = (1−ε)√(2w_i). All o(1) terms are uniform over the barriers. Altogether

    limsup (J_m − E_N)/(Kr̄n³P̄) ≤ 2ε + ω(W) + 2mWκe^κ + e^κ(1−ε)^(−2)c_m.

Let κ → 0, then W → ∞, then ε → 0. This proves the first claim.

*No delay.* If m = 1 and a_1 = 0, a stop at the start date has Y_0 = −n⁴ < 0 and no positive gain. So only the errors and the later stops remain, and limsup (J_1^0 − E_N)/(Kr̄n³P̄) ≤ 2ε + ω(W) + 2Wκe^κ, which tends to 0 in the same order of limits. And J_1^0 ≥ E_N (take b_1 = 0). ∎

Dividing by the result of Section 11 proves Part 3. Therefore ρ_m ≤ c_m, and Section 9 gives ρ_m ≤ c_m ≤ 1 − e^(−3)/m and liminf m(1−ρ_m) ≥ liminf m(1−c_m) ≥ π. With Part 1, e^(−3)/m ≤ 1 − ρ_m ≤ e^2400/m. ∎
