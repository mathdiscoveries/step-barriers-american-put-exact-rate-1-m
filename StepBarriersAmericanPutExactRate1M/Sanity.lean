/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Main

/-!
# Witnesses and tests

The first part gives a witness for the hypotheses of each compared theorem that has hypotheses. The
second part tests every definition with one statement that holds and one that fails. Most tests use
the model with one step, `u = 2`, `R = 5/4` and `K = 2`. There an up-step has probability `1/2`,
the European value is `3/5` and the American value is `1`, by exercise at date `0`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M.Sanity

open StepBarriersAmericanPutExactRate1M

/-! ## Witnesses -/

/-- The hypotheses of `value_order` can be met. -/
theorem value_order_witness :
    ∃ (m : ℕ) (N : ℕ) (u : ℝ) (R : ℝ) (K : ℝ) (_ : 1 ≤ m) (_ : 1 ≤ N) (_ : 1 < R) (_ : R < u)
      (_ : 0 < K), True :=
  ⟨1, 1, 2, 5 / 4, 2, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, trivial⟩

/-- The hypotheses of `uniform_loss_bound` can be met. -/
theorem uniform_loss_bound_witness :
    ∃ (m : ℕ) (N : ℕ) (u : ℝ) (R : ℝ) (K : ℝ) (_ : 1 ≤ m) (_ : 1 ≤ N) (_ : 1 < R) (_ : R < u)
      (_ : 0 < K), True :=
  ⟨1, 1, 2, 5 / 4, 2, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, trivial⟩

/-- The hypotheses of `single_delayed_barrier_share` can be met. -/
theorem single_delayed_barrier_share_witness :
    ∃ (N : ℕ) (u : ℝ) (R : ℝ) (K : ℝ) (_ : 1 ≤ N) (_ : 1 < R) (_ : R < u) (_ : 0 < K), True :=
  ⟨1, 2, 5 / 4, 2, le_rfl, by norm_num, by norm_num, by norm_num, trivial⟩

/-! ## The path law -/

theorem upProb_holds : upProb 2 (5 / 4) = 1 / 2 := by
  norm_num [upProb]

theorem upProb_fails : upProb 2 (5 / 4) ≠ 1 / 4 := by
  norm_num [upProb]

/-- An up-step followed by a down-step gives the prices `1, 2, 1`. -/
theorem stock_holds :
    stock 2 ![true, false] 0 = 1 ∧ stock 2 ![true, false] 1 = 2 ∧
      stock 2 ![true, false] 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [stock, Fin.prod_univ_two]

/-- The second step does not enter the price at date `1`. -/
theorem stock_fails : stock 2 ![true, true] 1 ≠ 4 := by
  norm_num [stock, Fin.prod_univ_two]

/-- The path weights form a probability law for all `1 < R < u`. -/
theorem weight_holds (N : ℕ) (u R : ℝ) (hR : 1 < R) (hu : R < u) :
    (∀ w : Fin N → Bool, 0 ≤ weight u R w) ∧ ∑ w : Fin N → Bool, weight u R w = 1 :=
  ⟨weight_nonneg hR hu, sum_weight N u R⟩

theorem weight_fails : weight 2 (5 / 4) ![true, false] ≠ 1 / 2 := by
  norm_num [weight, upProb, Fin.prod_univ_two]

theorem payoff_holds : payoff 2 (5 / 4) 2 ![false] 1 = 6 / 5 := by
  norm_num [payoff, stock]

/-- The payoff at date `1` is discounted. -/
theorem payoff_fails : payoff 2 (5 / 4) 2 ![false] 1 ≠ 3 / 2 := by
  norm_num [payoff, stock]

/-! ## Values in the model with one step -/

/-- The value of any rule in the test model is an average over its two paths. -/
theorem value_one_step (tau : (Fin 1 → Bool) → ℕ) :
    value 2 (5 / 4) 2 tau
      = 1 / 2 * payoff (N := 1) 2 (5 / 4) 2 (fun _ => true) (tau fun _ => true)
        + 1 / 2 * payoff (N := 1) 2 (5 / 4) 2 (fun _ => false) (tau fun _ => false) := by
  rw [value, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  have h : ∀ b : Bool, (Equiv.funUnique (Fin 1) Bool).symm b = fun _ => b := fun b => by
    ext i; simp [Equiv.funUnique]
  rw [h, h]
  norm_num [weight, upProb]

/-- Exercise at date `0` is worth `K - 1 = 1`. -/
theorem value_holds : value (N := 1) 2 (5 / 4) 2 (fun _ => 0) = 1 := by
  rw [value_one_step]
  norm_num [payoff, stock]

theorem value_fails : value (N := 1) 2 (5 / 4) 2 (fun _ => 1) ≠ 1 := by
  rw [value_one_step]
  norm_num [payoff, stock]

theorem euro_holds : euro 1 2 (5 / 4) 2 = 3 / 5 := by
  rw [euro, value_one_step]
  norm_num [payoff, stock]

theorem euro_fails : euro 1 2 (5 / 4) 2 ≠ 1 := by
  rw [euro_holds]
  norm_num

/-- A fixed date is a stopping time. -/
theorem isStopping_holds : IsStopping (fun _ : Fin 2 → Bool => 1) :=
  isStopping_const 2 (by norm_num)

/-- A rule that looks at the first step before it decides about date `0` is not a stopping time. -/
theorem isStopping_fails : ¬ IsStopping (fun w : Fin 1 → Bool => if w 0 then 0 else 1) := by
  intro h
  have h1 := h.2 (fun _ => true) (fun _ => false) (fun i hi => by simp at hi)
  simp at h1

theorem amer_holds : amer 1 2 (5 / 4) 2 = 1 := by
  refine le_antisymm ?_ (value_holds ▸ value_le_amer 2 (5 / 4) 2 (isStopping_const 1 zero_le_one))
  obtain ⟨tau, ⟨hN, hs⟩, h⟩ := (amer_isGreatest 1 2 (5 / 4) 2).1
  rw [h, value_one_step]
  by_cases h0 : tau (fun _ => true) = 0
  · have h1 : tau (fun _ => false) = 0 := by
      rw [hs (fun _ => true) (fun _ => false) (fun i hi => by simp [h0] at hi), h0]
    rw [h0, h1]
    norm_num [payoff, stock]
  · have h1 : tau (fun _ => true) = 1 := by
      have := hN fun _ => true
      omega
    have h2 : tau (fun _ => false) ≠ 0 := fun h3 =>
      h0 (by rw [hs (fun _ => false) (fun _ => true) (fun i hi => by simp [h3] at hi), h3])
    have h3 : tau (fun _ => false) = 1 := by
      have := hN fun _ => false
      omega
    rw [h1, h3]
    norm_num [payoff, stock]

theorem amer_fails : amer 1 2 (5 / 4) 2 ≠ euro 1 2 (5 / 4) 2 := by
  rw [amer_holds, euro_holds]
  norm_num

/-! ## Step barriers -/

theorem stepTime_at_zero {N : ℕ} (hN : 0 < N) (w : Fin N → Bool) :
    stepTime 2 (fun _ : Fin 1 => 0) (fun _ => 1) w = 0 :=
  Nat.le_zero.mp (Nat.sInf_le (Or.inr ⟨hN, 0, le_rfl, fun j _ => (Subsingleton.elim j 0).le, by
    simp [stock]⟩))

/-- A threshold `1` that is active from date `0` stops at once, because the price starts at `1`. -/
theorem stepTime_holds : ∀ w : Fin 1 → Bool, stepTime 2 (fun _ : Fin 1 => 0) (fun _ => 1) w = 0 :=
  stepTime_at_zero one_pos

/-- If two start dates coincide, the last threshold is the active one. Here it is `0`, so the
barrier does not stop at date `0`, although the first threshold is `1`. -/
theorem stepTime_fails (w : Fin 1 → Bool) : stepTime 2 ![0, 0] ![1, 0] w ≠ 0 := by
  intro h
  rcases stepTime_mem 2 ![0, 0] ![1, 0] w with h1 | ⟨-, i, -, h3, h4⟩
  · omega
  · have h5 : i = 1 := le_antisymm (Fin.le_last i) (h3 1 (by simp))
    subst h5
    rw [h] at h4
    norm_num [stock] at h4

theorem bestStepAtZero_holds : bestStepAtZero 1 2 (5 / 4) 2 = 1 := by
  refine le_antisymm ?_ ?_
  · exact amer_holds ▸ (bestStepAtZero_le_bestStep 1 2 (5 / 4) 2).trans (bestStep_le_amer 1 1 _ _ _)
  · have h := value_le_bestStepAtZero (N := 1) 2 (5 / 4) 2 (b := 1) zero_le_one
    rwa [funext stepTime_holds, value_holds] at h

theorem bestStepAtZero_fails : bestStepAtZero 1 2 (5 / 4) 2 ≠ euro 1 2 (5 / 4) 2 := by
  rw [bestStepAtZero_holds, euro_holds]
  norm_num

theorem bestStep_holds : bestStep 1 1 2 (5 / 4) 2 = 1 :=
  le_antisymm (amer_holds ▸ bestStep_le_amer 1 1 2 (5 / 4) 2)
    (bestStepAtZero_holds ▸ bestStepAtZero_le_bestStep 1 2 (5 / 4) 2)

theorem bestStep_fails : bestStep 1 1 2 (5 / 4) 2 ≠ euro 1 2 (5 / 4) 2 := by
  rw [bestStep_holds, euro_holds]
  norm_num

/-! ## Shares -/

theorem premiumShare_holds :
    premiumShare (amer 1 2 (5 / 4) 2) 1 2 (5 / 4) 2 = 1 ∧
      premiumShare (euro 1 2 (5 / 4) 2) 1 2 (5 / 4) 2 = 0 := by
  rw [premiumShare, premiumShare, amer_holds, euro_holds]
  norm_num

theorem premiumShare_fails : premiumShare 0 1 2 (5 / 4) 2 ≠ 0 := by
  rw [premiumShare, amer_holds, euro_holds]
  norm_num

/-- The set of shares is not empty for any `m ≥ 1`, so `rho m` is the infimum of a nonempty set of
numbers in `[0, 1]`. -/
theorem shares_holds (m : ℕ) (hm : 1 ≤ m) : (1 : ℝ) ∈ shares m := by
  have hlt : euro 1 2 (5 / 4) 2 < amer 1 2 (5 / 4) 2 := by
    rw [amer_holds, euro_holds]; norm_num
  have h1 : bestStep m 1 2 (5 / 4) 2 = 1 := by
    refine le_antisymm (amer_holds ▸ bestStep_le_amer m 1 2 (5 / 4) 2) ?_
    have h := value_stepTime_le_bestStep (m := m) (N := 1) 2 (5 / 4) 2 (a := fun _ => 0)
      (b := fun _ => 1) monotone_const (fun _ => zero_le_one) (fun _ => zero_le_one)
    have h2 : (stepTime 2 (fun _ : Fin m => 0) (fun _ => 1) : (Fin 1 → Bool) → ℕ)
        = fun _ => 0 := funext fun w => Nat.le_zero.mp (Nat.sInf_le (Or.inr
          ⟨one_pos, ⟨m - 1, by omega⟩, le_rfl, fun j _ => Fin.le_def.mpr (by simp; omega), by
            simp [stock]⟩))
    rwa [h2, value_holds] at h
  exact ⟨1, 2, 5 / 4, 2, le_rfl, by norm_num, by norm_num, by norm_num, hlt, by
    rw [h1, premiumShare, amer_holds, euro_holds]; norm_num⟩

theorem shares_fails (m : ℕ) : ¬ (2 : ℝ) ∈ shares m := by
  intro h
  have := (shares_subset m h).2
  norm_num at this

theorem rho_holds (m : ℕ) (hm : 1 ≤ m) : 0 ≤ rho m ∧ rho m ≤ 1 :=
  ⟨le_csInf ⟨1, shares_holds m hm⟩ fun _ hx => (shares_subset m hx).1,
    csInf_le (shares_bddBelow m) (shares_holds m hm)⟩

theorem rho_fails (m : ℕ) (hm : 1 ≤ m) : rho m ≠ 2 := by
  have := (rho_holds m hm).2
  intro h
  linarith

/-- `stepConst m` is the supremum of a set that contains `0` and is bounded above by `1`, and
`c_1 = 2 / e²`. -/
theorem stepConst_holds :
    stepConst 1 = 2 / Real.exp 2 ∧ ∀ m : ℕ, 0 ≤ stepConst m ∧ stepConst m ≤ 1 := by
  refine ⟨stepConst_one, fun m => ⟨le_csSup ⟨1, ?_⟩ ⟨fun _ => 0, rfl, monotone_const, by simp⟩,
    csSup_le ⟨0, fun _ => 0, rfl, monotone_const, by simp⟩ ?_⟩⟩ <;>
  · rintro x ⟨v, h0, hv, rfl⟩
    exact step_sum_le_one v h0 hv

theorem stepConst_fails : stepConst 1 ≠ 0 := by
  rw [stepConst_one]
  positivity

/-! ## The explicit family -/

theorem familyU_holds : familyU 0 = Real.exp 1 := by
  simp [familyU]

theorem familyU_fails (n : ℕ) : familyU n ≠ 1 :=
  (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).ne'

theorem familyR_holds : familyR 0 = Real.cosh 1 := by
  simp [familyR]

theorem familyR_fails (n : ℕ) : familyR n ≠ 1 :=
  (Real.one_lt_cosh.mpr (Real.exp_pos _).ne').ne'

theorem familyK_holds : familyK 0 = 1 ∧ familyK 1 = (familyU 1)⁻¹ := by
  simp [familyK]

/-- The strike at index `1` differs from the initial price `1`. -/
theorem familyK_fails : familyK 1 ≠ 1 := by
  rw [familyK_holds.2]
  exact (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (Real.exp_pos _))).ne

end StepBarriersAmericanPutExactRate1M.Sanity
