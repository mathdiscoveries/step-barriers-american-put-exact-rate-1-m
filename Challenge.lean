/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Step barriers for the American put

An American put in a reciprocal binomial model is exercised either optimally or by a barrier with
`m` constant steps that is fixed in advance. The barrier exercises at the first date before expiry
at which a step is active and the price is at or below its threshold, and at expiry if there is no
such date. This file defines both values and states the theorems on the part of the early exercise
premium that such a barrier loses.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-! ## The reciprocal binomial model

A path is `w : Fin N → Bool`. Step `i` (counted from `0`) multiplies the price by `u` when
`w i = true` and by `1 / u` when `w i = false`. The price starts at `1`. The steps are independent
and each is an up-step with probability `(R - 1/u) / (u - 1/u)`. The theorems assume `1 < R < u`,
and then this number lies strictly between `0` and `1`. -/

/-- The probability `q = (R - 1/u) / (u - 1/u)` of an up-step. -/
noncomputable def upProb (u R : ℝ) : ℝ := (R - u⁻¹) / (u - u⁻¹)

/-- The price `S_t` on the path `w`: the product of the first `t` multipliers, with `S_0 = 1`. -/
noncomputable def stock {N : ℕ} (u : ℝ) (w : Fin N → Bool) (t : ℕ) : ℝ :=
  ∏ i : Fin N, if i.val < t then (if w i then u else u⁻¹) else 1

/-- The probability of the path `w`: the product of the probabilities of its steps. -/
noncomputable def weight {N : ℕ} (u R : ℝ) (w : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if w i then upProb u R else 1 - upProb u R

/-- The discounted payoff `Z_t = R^(-t) * max (K - S_t) 0` of the put when it is exercised at
date `t` on the path `w`. -/
noncomputable def payoff {N : ℕ} (u R K : ℝ) (w : Fin N → Bool) (t : ℕ) : ℝ :=
  (R ^ t)⁻¹ * max (K - stock u w t) 0

/-- The expected discounted payoff `E[Z_τ]` of the exercise rule `tau`. -/
noncomputable def value {N : ℕ} (u R K : ℝ) (tau : (Fin N → Bool) → ℕ) : ℝ :=
  ∑ w : Fin N → Bool, weight u R w * payoff u R K w (tau w)

/-- `tau` is a stopping time with values in `{0, …, N}` for the filtration of the price: two paths
that agree on the first `tau w` steps are stopped at the same date. -/
def IsStopping {N : ℕ} (tau : (Fin N → Bool) → ℕ) : Prop :=
  (∀ w, tau w ≤ N) ∧
    ∀ w w', (∀ i : Fin N, i.val < tau w → w i = w' i) → tau w' = tau w

/-- The European put value `E_N = E[Z_N]`. -/
noncomputable def euro (N : ℕ) (u R K : ℝ) : ℝ :=
  value (N := N) u R K (fun _ => N)

/-- The American put value `A`: the supremum of `E[Z_τ]` over all stopping times with values in
`{0, …, N}`. It is a maximum, because there are only finitely many such stopping times. The theorem
`value_order` states this for `N ≥ 1`, `1 < R < u` and `0 < K`. -/
noncomputable def amer (N : ℕ) (u R K : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ tau : (Fin N → Bool) → ℕ, IsStopping tau ∧ x = value u R K tau}

/-! ## Step barriers -/

/-- The stopping time of the step barrier with start dates `a` and thresholds `b`. It is the first
date `t < N` at which some start date has been reached and `S_t ≤ b i`, where `i` is the last index
with `a i ≤ t`. It is `N` if there is no such date. -/
noncomputable def stepTime {N m : ℕ} (u : ℝ) (a : Fin m → ℕ) (b : Fin m → ℝ)
    (w : Fin N → Bool) : ℕ :=
  sInf {t : ℕ | t = N ∨ (t < N ∧ ∃ i : Fin m, a i ≤ t ∧
    (∀ j : Fin m, a j ≤ t → j ≤ i) ∧ stock u w t ≤ b i)}

/-- The best value `J_m` of an `m`-step barrier: the supremum of `E[Z_τ]` over all deterministic
dates `0 ≤ a_1 ≤ … ≤ a_m ≤ N` and all deterministic thresholds `b_i ≥ 0`. The thresholds need not
be monotone. Dates and thresholds may depend on `N`, `u`, `R` and `K`, but not on the path. -/
noncomputable def bestStep (m N : ℕ) (u R K : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ (a : Fin m → ℕ) (b : Fin m → ℝ),
    Monotone a ∧ (∀ i, a i ≤ N) ∧ (∀ i, 0 ≤ b i) ∧
    x = value (N := N) u R K (stepTime u a b)}

/-- The best value `J_1^0` of a one-step barrier whose start date is `0`, that is, of one constant
threshold `b ≥ 0` that is active from the beginning. -/
noncomputable def bestStepAtZero (N : ℕ) (u R K : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ b : ℝ, 0 ≤ b ∧
    x = value (N := N) u R K (stepTime u (fun _ : Fin 1 => 0) (fun _ => b))}

/-! ## The worst-case share of the early exercise premium -/

/-- The quotient `(J - E_N) / (A - E_N)`. When `E_N < A` it is the share of the early exercise
premium that the value `J` recovers. In the limits of `explicit_family` this holds for all large
indices. -/
noncomputable def premiumShare (J : ℝ) (N : ℕ) (u R K : ℝ) : ℝ :=
  (J - euro N u R K) / (amer N u R K - euro N u R K)

/-- The shares recovered by the best `m`-step barrier in all models with `N ≥ 1`, `1 < R < u`,
`K > 0` and a positive premium `A > E_N`. -/
def shares (m : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (N : ℕ) (u R K : ℝ), 1 ≤ N ∧ 1 < R ∧ R < u ∧ 0 < K ∧
    euro N u R K < amer N u R K ∧ x = premiumShare (bestStep m N u R K) N u R K}

/-- The worst-case share `ρ_m`: the infimum of `shares m`. -/
noncomputable def rho (m : ℕ) : ℝ := sInf (shares m)

/-- The constant `c_m`: the supremum of `∑_{i=1}^m (1/2) (v_i² - v_{i-1}²) e^(-v_i)` over all real
`0 = v_0 ≤ v_1 ≤ … ≤ v_m`. -/
noncomputable def stepConst (m : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ v : Fin (m + 1) → ℝ, v 0 = 0 ∧ Monotone v ∧
    x = ∑ i : Fin m, 1 / 2 * (v i.succ ^ 2 - v i.castSucc ^ 2) * Real.exp (-v i.succ)}

/-! ## The explicit family

Part 3 of the theorem uses the models with even index `n ≥ 2`, horizon `N = n^6` and the parameters
below. The parameters are defined for every natural number `n`. -/

/-- The up factor `u = exp (e^(-n))` of the explicit family. -/
noncomputable def familyU (n : ℕ) : ℝ := Real.exp (Real.exp (-(n : ℝ)))

/-- The interest factor `R = cosh (e^(-n))` of the explicit family. -/
noncomputable def familyR (n : ℕ) : ℝ := Real.cosh (Real.exp (-(n : ℝ)))

/-- The strike `K = u^(-n^4)` of the explicit family. -/
noncomputable def familyK (n : ℕ) : ℝ := familyU n ^ (-((n : ℤ) ^ 4))

/-! ## The theorems -/

/-- **Main theorem.** (1) There is one constant `C > 0` such that for all integers `m, N ≥ 1`, all
real `1 < R < u` and all `K > 0`, the best `m`-step barrier loses at most `C / m` times the early
exercise premium. (2) The order `1 / m` is optimal: for every `ε > 0` and every sufficiently large
`m` there is a model with `N ≥ 1`, `1 < R < u`, `K > 0` and a positive premium in which the best
`m`-step barrier loses at least `(π - ε) / m` times the premium. -/
theorem m_step_barrier_loss :
    (∃ C : ℝ, 0 < C ∧ ∀ (m N : ℕ) (u R K : ℝ), 1 ≤ m → 1 ≤ N → 1 < R → R < u → 0 < K →
      amer N u R K - bestStep m N u R K
        ≤ C / (m : ℝ) * (amer N u R K - euro N u R K)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      ∃ (N : ℕ) (u R K : ℝ), 1 ≤ N ∧ 1 < R ∧ R < u ∧ 0 < K ∧
        euro N u R K < amer N u R K ∧
        (Real.pi - ε) / (m : ℝ) * (amer N u R K - euro N u R K)
          ≤ amer N u R K - bestStep m N u R K) := by
  sorry

/-- For all integers `m, N ≥ 1`, all real `1 < R < u` and all `K > 0`: the American value is the
maximum of `E[Z_τ]` over the stopping times with values in `{0, …, N}`, and `E_N ≤ J_m ≤ A`. -/
theorem value_order (m N : ℕ) (u R K : ℝ) (hm : 1 ≤ m) (hN : 1 ≤ N) (hR : 1 < R) (hu : R < u)
    (hK : 0 < K) :
    IsGreatest {x : ℝ | ∃ tau : (Fin N → Bool) → ℕ, IsStopping tau ∧ x = value u R K tau}
      (amer N u R K) ∧
    euro N u R K ≤ bestStep m N u R K ∧ bestStep m N u R K ≤ amer N u R K := by
  sorry

/-- **Part 1, uniform approximation at rate `1 / m`.** For all integers `m, N ≥ 1`, all real
`1 < R < u` and all `K > 0`, `A - J_m ≤ (e^2400 / m) (A - E_N)`. -/
theorem uniform_loss_bound (m N : ℕ) (u R K : ℝ) (hm : 1 ≤ m) (hN : 1 ≤ N) (hR : 1 < R)
    (hu : R < u) (hK : 0 < K) :
    amer N u R K - bestStep m N u R K
      ≤ Real.exp 2400 / (m : ℝ) * (amer N u R K - euro N u R K) := by
  sorry

/-- **Part 2, the rate cannot be improved.** For every `m ≥ 1`, `ρ_m ≤ c_m ≤ 1 - e^(-3) / m` and
`e^(-3) / m ≤ 1 - ρ_m ≤ e^2400 / m`. Moreover
`liminf m (1 - ρ_m) ≥ liminf m (1 - c_m) ≥ π` as `m → ∞`. The lower limits are taken in the
extended reals, so they always exist. -/
theorem worst_case_share :
    (∀ m : ℕ, 1 ≤ m →
      rho m ≤ stepConst m ∧
      stepConst m ≤ 1 - Real.exp (-3) / (m : ℝ) ∧
      Real.exp (-3) / (m : ℝ) ≤ 1 - rho m ∧
      1 - rho m ≤ Real.exp 2400 / (m : ℝ)) ∧
    Filter.liminf (fun m : ℕ => (((m : ℝ) * (1 - stepConst m) : ℝ) : EReal)) Filter.atTop
      ≤ Filter.liminf (fun m : ℕ => (((m : ℝ) * (1 - rho m) : ℝ) : EReal)) Filter.atTop ∧
    ((Real.pi : ℝ) : EReal)
      ≤ Filter.liminf (fun m : ℕ => (((m : ℝ) * (1 - stepConst m) : ℝ) : EReal))
          Filter.atTop := by
  sorry

/-- The value `c_1 = 2 / e²`. -/
theorem stepConst_one : stepConst 1 = 2 / Real.exp 2 := by
  sorry

/-- **Part 3, an explicit family.** For even `n ≥ 2` the model with index `n` has `N = n^6`,
`u = exp (e^(-n))`, `R = cosh (e^(-n))` and `K = u^(-n^4)`. It satisfies `1 < R < u` and an up-step
has probability `1/2`. The theorem states these two facts for every natural number `n`. As `n → ∞`
through the even integers `n = 2k`, the premium is positive for all large `n`, the share of the
premium recovered by the best `m`-step barrier tends to `c_m` for every fixed `m ≥ 1`, and the share
recovered by the best constant barrier active from time `0` tends to `0`. Hence such a barrier
guarantees no positive share `c` of the premium over all models with `N ≥ 1`, `1 < R < u`, `K > 0`
and a positive premium. -/
theorem explicit_family :
    (∀ n : ℕ, 1 < familyR n ∧ familyR n < familyU n ∧
      upProb (familyU n) (familyR n) = 1 / 2) ∧
    (∀ᶠ k : ℕ in Filter.atTop,
      euro ((2 * k) ^ 6) (familyU (2 * k)) (familyR (2 * k)) (familyK (2 * k))
        < amer ((2 * k) ^ 6) (familyU (2 * k)) (familyR (2 * k)) (familyK (2 * k))) ∧
    (∀ m : ℕ, 1 ≤ m →
      Filter.Tendsto
        (fun k : ℕ => premiumShare
          (bestStep m ((2 * k) ^ 6) (familyU (2 * k)) (familyR (2 * k)) (familyK (2 * k)))
          ((2 * k) ^ 6) (familyU (2 * k)) (familyR (2 * k)) (familyK (2 * k)))
        Filter.atTop (nhds (stepConst m))) ∧
    Filter.Tendsto
      (fun k : ℕ => premiumShare
        (bestStepAtZero ((2 * k) ^ 6) (familyU (2 * k)) (familyR (2 * k)) (familyK (2 * k)))
        ((2 * k) ^ 6) (familyU (2 * k)) (familyR (2 * k)) (familyK (2 * k)))
      Filter.atTop (nhds 0) ∧
    (∀ c : ℝ, 0 < c → ∃ (N : ℕ) (u R K : ℝ), 1 ≤ N ∧ 1 < R ∧ R < u ∧ 0 < K ∧
      euro N u R K < amer N u R K ∧
      bestStepAtZero N u R K - euro N u R K < c * (amer N u R K - euro N u R K)) := by
  sorry

/-- **One delayed barrier.** For all integers `N ≥ 1`, all real `1 < R < u` and all `K > 0`, the
best one-step barrier, with one start date and one constant threshold, recovers at least the share
`1 / (2 ⌈2 e^2400⌉)` of the early exercise premium. -/
theorem single_delayed_barrier_share (N : ℕ) (u R K : ℝ) (hN : 1 ≤ N) (hR : 1 < R) (hu : R < u)
    (hK : 0 < K) :
    amer N u R K - euro N u R K
      ≤ 2 * (⌈2 * Real.exp 2400⌉₊ : ℝ) * (bestStep 1 N u R K - euro N u R K) := by
  sorry

end StepBarriersAmericanPutExactRate1M
