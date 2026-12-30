/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.PartOne
public import StepBarriersAmericanPutExactRate1M.FamilyLimit
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# The main theorems

The explicit family, the worst-case share and the main theorem.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

open Filter Topology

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
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < premF (2 * k) := tendsto_two_mul.eventually premF_pos
  have hzero : Tendsto (fun k : ℕ => zeroF (2 * k) / premF (2 * k)) atTop (𝓝 0) :=
    zeroF_share.comp tendsto_two_mul
  refine ⟨fun n => ⟨familyR_gt n, familyR_lt_familyU n, family_upProb n⟩, ?_, fun m _ => ?_, hzero,
    fun c hc => ?_⟩
  · filter_upwards [hpos] with k hk
    exact sub_pos.mp hk
  · exact (stepF_share m).comp tendsto_two_mul
  · obtain ⟨k, h1, h2, h3⟩ := ((hzero.eventually (gt_mem_nhds hc)).and
      (hpos.and (eventually_ge_atTop 1))).exists
    refine ⟨(2 * k) ^ 6, familyU (2 * k), familyR (2 * k), familyK (2 * k),
      Nat.one_le_pow _ _ (by omega), familyR_gt _, familyR_lt_familyU _, familyK_pos _,
      sub_pos.mp h2, ?_⟩
    exact (div_lt_iff₀ h2).mp h1

/-- For every `η > 0` there is a model with a positive premium in which the share recovered by the
best `m`-step barrier is less than `c_m + η`. The proof takes it from the explicit family. -/
theorem exists_family_share (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (u R K : ℝ), 1 ≤ N ∧ 1 < R ∧ R < u ∧ 0 < K ∧ euro N u R K < amer N u R K ∧
      premiumShare (bestStep m N u R K) N u R K < stepConst m + η := by
  obtain ⟨n, h1, h2, h3⟩ := (((stepF_share m).eventually
    (gt_mem_nhds (by linarith : stepConst m < stepConst m + η))).and
    (premF_pos.and (eventually_ge_atTop 1))).exists
  exact ⟨n ^ 6, familyU n, familyR n, familyK n, Nat.one_le_pow _ _ h3, familyR_gt _,
    familyR_lt_familyU _, familyK_pos _, sub_pos.mp h2, h1⟩

theorem rho_le_stepConst (m : ℕ) : rho m ≤ stepConst m := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨N, u, R, K, h1, h2, h3, h4, h5, h6⟩ := exists_family_share m hη
  exact (csInf_le (shares_bddBelow m) ⟨N, u, R, K, h1, h2, h3, h4, h5, rfl⟩).trans h6.le

theorem one_sub_rho_le {m : ℕ} (hm : 1 ≤ m) : 1 - rho m ≤ Real.exp 2400 / (m : ℝ) := by
  obtain ⟨N, u, R, K, h1, h2, h3, h4, h5, -⟩ := exists_family_share m one_pos
  have h6 : 1 - Real.exp 2400 / (m : ℝ) ≤ rho m := by
    refine le_csInf ⟨_, N, u, R, K, h1, h2, h3, h4, h5, rfl⟩ ?_
    rintro x ⟨N, u, R, K, h1, h2, h3, h4, h5, rfl⟩
    have h7 := uniform_loss_bound m N u R K hm h1 h2 h3 h4
    unfold premiumShare
    rw [le_div_iff₀ (sub_pos.mpr h5)]
    linarith
  linarith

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
  refine ⟨fun m hm => ⟨rho_le_stepConst m, stepConst_le_one_sub hm, ?_, one_sub_rho_le hm⟩, ?_, ?_⟩
  · linarith [rho_le_stepConst m, stepConst_le_one_sub hm]
  · refine liminf_le_liminf (Eventually.of_forall fun m => ?_)
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left
      (by linarith [rho_le_stepConst m]) (Nat.cast_nonneg m))
  · refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    induction a with
    | bot => exact bot_le
    | top => exact absurd ha (not_lt.mpr le_top)
    | coe r =>
      have hr : r < Real.pi := EReal.coe_lt_coe_iff.mp ha
      obtain ⟨M, -, hM⟩ := pi_le_stepConst (sub_pos.mpr hr)
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop M] with m hm
      exact EReal.coe_le_coe_iff.mpr (by linarith [hM m hm])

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
  refine ⟨⟨Real.exp 2400, Real.exp_pos _, fun m N u R K hm hN hR hu hK =>
    uniform_loss_bound m N u R K hm hN hR hu hK⟩, fun ε hε => ?_⟩
  obtain ⟨M, hM1, hM⟩ := pi_le_stepConst (by linarith : 0 < ε / 2)
  refine ⟨M, hM1, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hM1.trans hm
  obtain ⟨N, u, R, K, h1, h2, h3, h4, h5, h6⟩ := exists_family_share m
    (by positivity : 0 < ε / 2 / m)
  refine ⟨N, u, R, K, h1, h2, h3, h4, h5, ?_⟩
  have hA := sub_pos.mpr h5
  unfold premiumShare at h6
  rw [div_lt_iff₀ hA] at h6
  have h7 : (Real.pi - ε) / m ≤ 1 - (stepConst m + ε / 2 / m) := by
    rw [div_le_iff₀ hm0]
    have h8 : (1 - (stepConst m + ε / 2 / m)) * m = m * (1 - stepConst m) - ε / 2 := by
      field_simp; ring
    rw [h8]; linarith [hM m hm]
  have h9 := mul_le_mul_of_nonneg_right h7 hA.le
  linarith

end StepBarriersAmericanPutExactRate1M
