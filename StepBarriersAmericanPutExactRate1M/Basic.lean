/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# First facts about the model

The path weights form a probability law, the values are bounded, a step barrier gives a stopping
time, and the values are ordered as `E_N ≤ J_m ≤ A`. The file also computes `c_1`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-! ## The path law -/

theorem inv_lt_one_of_model {u R : ℝ} (hR : 1 < R) (hu : R < u) : u⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (hR.trans hu)

theorem upProb_pos {u R : ℝ} (hR : 1 < R) (hu : R < u) : 0 < upProb u R := by
  have h := inv_lt_one_of_model hR hu
  exact div_pos (by linarith) (by linarith)

theorem upProb_lt_one {u R : ℝ} (hR : 1 < R) (hu : R < u) : upProb u R < 1 := by
  have h := inv_lt_one_of_model hR hu
  rw [upProb, div_lt_one (by linarith)]
  linarith

theorem weight_nonneg {N : ℕ} {u R : ℝ} (hR : 1 < R) (hu : R < u) (w : Fin N → Bool) :
    0 ≤ weight u R w := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact (upProb_pos hR hu).le
  · exact sub_nonneg.mpr (upProb_lt_one hR hu).le

/-- The path weights sum to `1`, for every `u` and `R`. -/
theorem sum_weight (N : ℕ) (u R : ℝ) : ∑ w : Fin N → Bool, weight u R w = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset Bool))
    (fun _ b => if b then upProb u R else 1 - upProb u R)
  rw [Fintype.piFinset_univ] at h
  simp only [weight]
  rw [← h]
  simp

theorem stock_pos {N : ℕ} {u : ℝ} (hu : 0 < u) (w : Fin N → Bool) (t : ℕ) :
    0 < stock u w t := by
  refine Finset.prod_pos fun i _ => ?_
  split_ifs
  · exact hu
  · exact inv_pos.mpr hu
  · exact one_pos

/-- The price at date `t` depends on the first `t` steps only. -/
theorem stock_congr {N : ℕ} (u : ℝ) {w w' : Fin N → Bool} {t : ℕ}
    (h : ∀ i : Fin N, i.val < t → w i = w' i) : stock u w t = stock u w' t := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i.val < t
  · rw [h i hi]
  · simp [hi]

/-! ## Bounds for values -/

theorem payoff_nonneg {N : ℕ} {u R : ℝ} (K : ℝ) (hR : 1 < R) (w : Fin N → Bool) (t : ℕ) :
    0 ≤ payoff u R K w t :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) _)) (le_max_right _ _)

theorem payoff_le {N : ℕ} {u R K : ℝ} (hR : 1 < R) (hu : R < u) (hK : 0 < K)
    (w : Fin N → Bool) (t : ℕ) : payoff u R K w t ≤ K := by
  have h1 : (R ^ t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR.le)
  have h2 : max (K - stock u w t) 0 ≤ K :=
    max_le (by linarith [stock_pos (by linarith : 0 < u) w t]) hK.le
  calc payoff u R K w t ≤ 1 * max (K - stock u w t) 0 :=
        mul_le_mul_of_nonneg_right h1 (le_max_right _ _)
    _ ≤ K := by rwa [one_mul]

theorem value_le {N : ℕ} {u R K : ℝ} (hR : 1 < R) (hu : R < u) (hK : 0 < K)
    (tau : (Fin N → Bool) → ℕ) : value u R K tau ≤ K := by
  calc value u R K tau ≤ ∑ w : Fin N → Bool, weight u R w * K :=
        Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (payoff_le hR hu hK w _) (weight_nonneg hR hu w)
    _ = K := by rw [← Finset.sum_mul, sum_weight, one_mul]

/-! ## Stopping times -/

theorem isStopping_const (N : ℕ) {t : ℕ} (ht : t ≤ N) :
    IsStopping (fun _ : Fin N → Bool => t) :=
  ⟨fun _ => ht, fun _ _ _ => rfl⟩

theorem stepTime_mem {N m : ℕ} (u : ℝ) (a : Fin m → ℕ) (b : Fin m → ℝ) (w : Fin N → Bool) :
    stepTime u a b w ∈ {t : ℕ | t = N ∨ (t < N ∧ ∃ i : Fin m, a i ≤ t ∧
      (∀ j : Fin m, a j ≤ t → j ≤ i) ∧ stock u w t ≤ b i)} :=
  Nat.sInf_mem ⟨N, Or.inl rfl⟩

theorem stepTime_le {N m : ℕ} (u : ℝ) (a : Fin m → ℕ) (b : Fin m → ℝ) (w : Fin N → Bool) :
    stepTime u a b w ≤ N :=
  Nat.sInf_le (Or.inl rfl)

/-- The rule of a step barrier is a stopping time. -/
theorem stepTime_isStopping {N m : ℕ} (u : ℝ) (a : Fin m → ℕ) (b : Fin m → ℝ) :
    IsStopping (fun w : Fin N → Bool => stepTime u a b w) := by
  refine ⟨stepTime_le u a b, fun w w' h => ?_⟩
  have hs : ∀ t, t ≤ stepTime u a b w → stock u w t = stock u w' t := fun t ht =>
    stock_congr u fun i hi => h i (lt_of_lt_of_le hi ht)
  have hle : stepTime u a b w' ≤ stepTime u a b w := by
    refine Nat.sInf_le ?_
    rcases stepTime_mem u a b w with h1 | ⟨h1, i, h2, h3, h4⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, i, h2, h3, (hs _ le_rfl) ▸ h4⟩
  refine le_antisymm hle (Nat.sInf_le ?_)
  rcases stepTime_mem u a b w' with h1 | ⟨h1, i, h2, h3, h4⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, i, h2, h3, (hs _ hle).symm ▸ h4⟩

/-! ## The order of the values -/

theorem amer_isGreatest (N : ℕ) (u R K : ℝ) :
    IsGreatest {x : ℝ | ∃ tau : (Fin N → Bool) → ℕ, IsStopping tau ∧ x = value u R K tau}
      (amer N u R K) := by
  have hfin : {x : ℝ | ∃ tau : (Fin N → Bool) → ℕ,
      IsStopping tau ∧ x = value u R K tau}.Finite := by
    refine ((Set.finite_Iic (fun _ : Fin N → Bool => N)).image (value u R K)).subset ?_
    rintro x ⟨tau, htau, rfl⟩
    exact ⟨tau, htau.1, rfl⟩
  have hne : {x : ℝ | ∃ tau : (Fin N → Bool) → ℕ,
      IsStopping tau ∧ x = value u R K tau}.Nonempty :=
    ⟨_, _, isStopping_const N le_rfl, rfl⟩
  exact ⟨hne.csSup_mem hfin, fun x hx => le_csSup hfin.bddAbove hx⟩

theorem value_le_amer {N : ℕ} (u R K : ℝ) {tau : (Fin N → Bool) → ℕ} (h : IsStopping tau) :
    value u R K tau ≤ amer N u R K :=
  (amer_isGreatest N u R K).2 ⟨tau, h, rfl⟩

theorem euro_le_amer (N : ℕ) (u R K : ℝ) : euro N u R K ≤ amer N u R K :=
  value_le_amer u R K (isStopping_const N le_rfl)

/-- Every step barrier gives a value at most `J_m`. -/
theorem value_stepTime_le_bestStep {m N : ℕ} (u R K : ℝ) {a : Fin m → ℕ} {b : Fin m → ℝ}
    (ha : Monotone a) (haN : ∀ i, a i ≤ N) (hb : ∀ i, 0 ≤ b i) :
    value (N := N) u R K (stepTime u a b) ≤ bestStep m N u R K := by
  refine le_csSup ⟨amer N u R K, ?_⟩ ⟨a, b, ha, haN, hb, rfl⟩
  rintro x ⟨a', b', -, -, -, rfl⟩
  exact value_le_amer u R K (stepTime_isStopping u a' b')

/-- A barrier whose start dates are all `N` never stops early. -/
theorem stepTime_start_last {N m : ℕ} (u : ℝ) (b : Fin m → ℝ) (w : Fin N → Bool) :
    stepTime u (fun _ => N) b w = N := by
  rcases stepTime_mem u (fun _ => N) b w with h | ⟨h, i, h2, -⟩
  · exact h
  · exact absurd h (not_lt.mpr h2)

theorem euro_le_bestStep (m N : ℕ) (u R K : ℝ) : euro N u R K ≤ bestStep m N u R K := by
  have h := value_stepTime_le_bestStep (m := m) (N := N) u R K (a := fun _ => N)
    (b := fun _ => 0) monotone_const (fun _ => le_rfl) (fun _ => le_rfl)
  have h2 : (stepTime u (fun _ : Fin m => N) (fun _ => 0) : (Fin N → Bool) → ℕ) = fun _ => N :=
    funext fun w => stepTime_start_last u _ w
  rwa [h2] at h

theorem bestStep_le_amer (m N : ℕ) (u R K : ℝ) : bestStep m N u R K ≤ amer N u R K := by
  refine csSup_le ⟨_, fun _ => N, fun _ => 0, monotone_const, fun _ => le_rfl, fun _ => le_rfl,
    rfl⟩ ?_
  rintro x ⟨a, b, -, -, -, rfl⟩
  exact value_le_amer u R K (stepTime_isStopping u a b)

theorem value_le_bestStepAtZero {N : ℕ} (u R K : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    value (N := N) u R K (stepTime u (fun _ : Fin 1 => 0) (fun _ => b))
      ≤ bestStepAtZero N u R K := by
  refine le_csSup ⟨amer N u R K, ?_⟩ ⟨b, hb, rfl⟩
  rintro x ⟨b', -, rfl⟩
  exact value_le_amer u R K (stepTime_isStopping u _ _)

theorem bestStepAtZero_le_bestStep (N : ℕ) (u R K : ℝ) :
    bestStepAtZero N u R K ≤ bestStep 1 N u R K := by
  refine csSup_le ⟨_, 0, le_rfl, rfl⟩ ?_
  rintro x ⟨b, hb, rfl⟩
  exact value_stepTime_le_bestStep u R K monotone_const (fun _ => Nat.zero_le _) (fun _ => hb)

set_option linter.unusedVariables false in
/-- For all integers `m, N ≥ 1`, all real `1 < R < u` and all `K > 0`: the American value is the
maximum of `E[Z_τ]` over the stopping times with values in `{0, …, N}`, and `E_N ≤ J_m ≤ A`. -/
theorem value_order (m N : ℕ) (u R K : ℝ) (hm : 1 ≤ m) (hN : 1 ≤ N) (hR : 1 < R) (hu : R < u)
    (hK : 0 < K) :
    IsGreatest {x : ℝ | ∃ tau : (Fin N → Bool) → ℕ, IsStopping tau ∧ x = value u R K tau}
      (amer N u R K) ∧
    euro N u R K ≤ bestStep m N u R K ∧ bestStep m N u R K ≤ amer N u R K :=
  ⟨amer_isGreatest N u R K, euro_le_bestStep m N u R K, bestStep_le_amer m N u R K⟩

/-! ## Shares -/

theorem premiumShare_nonneg {m N : ℕ} {u R K : ℝ} (h : euro N u R K < amer N u R K) :
    0 ≤ premiumShare (bestStep m N u R K) N u R K :=
  div_nonneg (sub_nonneg.mpr (euro_le_bestStep m N u R K)) (sub_pos.mpr h).le

theorem premiumShare_le_one {m N : ℕ} {u R K : ℝ} (h : euro N u R K < amer N u R K) :
    premiumShare (bestStep m N u R K) N u R K ≤ 1 := by
  rw [premiumShare, div_le_one (sub_pos.mpr h)]
  linarith [bestStep_le_amer m N u R K]

theorem shares_subset (m : ℕ) : shares m ⊆ Set.Icc 0 1 := by
  rintro x ⟨N, u, R, K, -, -, -, -, h, rfl⟩
  exact ⟨premiumShare_nonneg h, premiumShare_le_one h⟩

theorem shares_bddBelow (m : ℕ) : BddBelow (shares m) :=
  ⟨0, fun _ hx => (shares_subset m hx).1⟩

/-! ## The constant for one step -/

theorem half_sq_mul_exp_le (x : ℝ) (hx : 0 ≤ x) :
    1 / 2 * x ^ 2 * Real.exp (-x) ≤ 2 / Real.exp 2 := by
  have h1 : x / 2 ≤ Real.exp (x / 2 - 1) := by linarith [Real.add_one_le_exp (x / 2 - 1)]
  have h2 : (x / 2) ^ 2 ≤ Real.exp (x - 2) := by
    calc (x / 2) ^ 2 ≤ Real.exp (x / 2 - 1) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (x - 2) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (x - 2) * Real.exp (-x) = 1 / Real.exp 2 := by
    rw [← Real.exp_add, one_div, ← Real.exp_neg]; congr 1; ring
  calc 1 / 2 * x ^ 2 * Real.exp (-x) = 2 * ((x / 2) ^ 2 * Real.exp (-x)) := by ring
    _ ≤ 2 * (Real.exp (x - 2) * Real.exp (-x)) := by
        have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-x)).le
        linarith
    _ = 2 / Real.exp 2 := by rw [h3]; ring

/-- The value `c_1 = 2 / e²`. -/
theorem stepConst_one : stepConst 1 = 2 / Real.exp 2 := by
  refine IsGreatest.csSup_eq ⟨⟨![0, 2], rfl, ?_, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · simp [Real.exp_neg]
    ring
  · rintro x ⟨v, h0, hv, rfl⟩
    have h1 : 0 ≤ v 1 := h0 ▸ hv (Fin.zero_le 1)
    simpa [h0] using half_sq_mul_exp_le (v 1) h1

/-- One term of the sum in `stepConst` is at most `∫ v e^(-v) dv` over the same step. -/
theorem step_term_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    1 / 2 * (b ^ 2 - a ^ 2) * Real.exp (-b)
      ≤ (1 + a) * Real.exp (-a) - (1 + b) * Real.exp (-b) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (sub_nonneg.mpr hab)
  have h2 : Real.exp (-a) = Real.exp (b - a) * Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : 1 / 2 * (b ^ 2 - a ^ 2) + (1 + b) ≤ (1 + a) * Real.exp (b - a) := by
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + a)
    nlinarith [mul_nonneg ha (sq_nonneg (b - a))]
  have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-b)).le
  rw [h2]
  linarith

/-- The sums in the definition of `stepConst` are at most `1`. -/
theorem step_sum_le_one {m : ℕ} (v : Fin (m + 1) → ℝ) (h0 : v 0 = 0) (hv : Monotone v) :
    ∑ i : Fin m, 1 / 2 * (v i.succ ^ 2 - v i.castSucc ^ 2) * Real.exp (-v i.succ) ≤ 1 := by
  have hnn : ∀ i, 0 ≤ v i := fun i => h0 ▸ hv (Fin.zero_le i)
  have h1 : ∑ i : Fin m, 1 / 2 * (v i.succ ^ 2 - v i.castSucc ^ 2) * Real.exp (-v i.succ)
      ≤ ∑ i : Fin m, ((1 + v i.castSucc) * Real.exp (-v i.castSucc)
          - (1 + v i.succ) * Real.exp (-v i.succ)) :=
    Finset.sum_le_sum fun i _ => step_term_le (hnn _) (hv (Fin.castSucc_le_succ i))
  have h2 := Fin.sum_univ_castSucc fun i => (1 + v i) * Real.exp (-v i)
  have h3 := Fin.sum_univ_succ fun i => (1 + v i) * Real.exp (-v i)
  have h4 : 0 ≤ (1 + v (Fin.last m)) * Real.exp (-v (Fin.last m)) :=
    mul_nonneg (by linarith [hnn (Fin.last m)]) (Real.exp_pos _).le
  have h5 : (1 + v 0) * Real.exp (-v 0) = 1 := by simp [h0]
  rw [Finset.sum_sub_distrib] at h1
  linarith

end StepBarriersAmericanPutExactRate1M
