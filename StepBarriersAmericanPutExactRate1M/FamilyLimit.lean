/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.FamilyStep
public import StepBarriersAmericanPutExactRate1M.FamilyLower

/-!
# The limits in the explicit family

The premium, the gain of the best step barrier and the gain of the best constant barrier are
divided by a common scale, and the quotients converge to `1`, to `c_m` and to `0`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

open Filter Topology

theorem ft_pos (h : ℕ) : ∀ j : ℤ, j ≤ h → 0 < ft h j := by
  induction h with
  | zero =>
    intro j hj
    unfold ft
    rw [ev_zero, tl_of_le (by exact_mod_cast hj)]
    exact one_pos
  | succ h ih =>
    intro j hj
    rw [ft_succ]
    have h1 := ih (j - 1) (by push_cast at hj; omega)
    have h2 := ft_nonneg h (j + 1)
    linarith

theorem Sc_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Sc n := by
  have h1 : 0 < P0 n := ft_pos _ _ (level_le hn)
  have h2 := familyK_pos n
  have h3 := rb_pos n
  have h4 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Sc; positivity

/-- The premium of the family. -/
noncomputable def premF (n : ℕ) : ℝ := amer (n ^ 6) (familyU n) (familyR n) (familyK n)
  - euro (n ^ 6) (familyU n) (familyR n) (familyK n)

/-- The gain of the best `m`-step barrier in the family. -/
noncomputable def stepF (m n : ℕ) : ℝ := bestStep m (n ^ 6) (familyU n) (familyR n) (familyK n)
  - euro (n ^ 6) (familyU n) (familyR n) (familyK n)

/-- The gain of the best constant barrier in the family. -/
noncomputable def zeroF (n : ℕ) : ℝ := bestStepAtZero (n ^ 6) (familyU n) (familyR n) (familyK n)
  - euro (n ^ 6) (familyU n) (familyR n) (familyK n)

theorem tendsto_div_Sc {f : ℕ → ℝ} {c : ℝ}
    (h1 : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, Sc n * (c - η) ≤ f n)
    (h2 : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, f n ≤ Sc n * (c + η)) :
    Tendsto (fun n => f n / Sc n) atTop (𝓝 c) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [h1 ((c - a) / 2) (by linarith), eventually_ge_atTop 1] with n e1 hn
    rw [lt_div_iff₀ (Sc_pos hn)]
    have := mul_lt_mul_of_pos_left (by linarith : a < c - (c - a) / 2) (Sc_pos hn)
    linarith
  · filter_upwards [h2 ((a - c) / 2) (by linarith), eventually_ge_atTop 1] with n e1 hn
    rw [div_lt_iff₀ (Sc_pos hn)]
    have := mul_lt_mul_of_pos_left (by linarith : c + (a - c) / 2 < a) (Sc_pos hn)
    linarith

theorem stepF_lower (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Sc n * (stepConst m - η) ≤ stepF m n := by
  have hne : {x : ℝ | ∃ v : Fin (m + 1) → ℝ, v 0 = 0 ∧ Monotone v ∧
      x = ∑ i : Fin m, 1 / 2 * (v i.succ ^ 2 - v i.castSucc ^ 2) * Real.exp (-v i.succ)}.Nonempty :=
    ⟨_, fun _ => 0, rfl, monotone_const, rfl⟩
  obtain ⟨x, ⟨v, h0, hv, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne
    (by linarith : stepConst m - η / 2 < stepConst m)
  filter_upwards [step_lower_limit h0 hv (by linarith : 0 < η / 2)] with n hn
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Sc_nonneg n)) hn
  change stepConst m - η / 2 < stepSum v at hx
  linarith

theorem stepF_upper (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, stepF m n ≤ Sc n * (stepConst m + η) := by
  obtain ⟨ε, -, hε1, h⟩ := step_upper_limit m hη
  filter_upwards [h] with n hn
  unfold stepF
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨_, fun _ => 0, fun _ => 0, monotone_const, fun _ => Nat.zero_le _,
    fun _ => le_rfl, rfl⟩ ?_
  rintro x ⟨a, b, ha, -, -, rfl⟩
  rw [← sub_le_iff_le_add]
  refine (hn a b ha).trans (mul_le_mul_of_nonneg_left ?_ (Sc_nonneg n))
  have := stepSum_le_stepConst (vv ε n a) (vv_zero a) (vv_mono hε1 ha)
  linarith

theorem premF_lower {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, Sc n * (1 - η) ≤ premF n := by
  obtain ⟨m, -, hm⟩ := exists_stepSum_near_one (by linarith : 0 < η / 2)
  filter_upwards [stepF_lower m (by linarith : 0 < η / 2)] with n hn
  have h1 : stepF m n ≤ premF n := sub_le_sub_right (bestStep_le_amer _ _ _ _ _) _
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Sc_nonneg n)) (hn.trans h1)
  linarith

theorem zeroF_upper {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, zeroF n ≤ Sc n * (0 + η) := by
  obtain ⟨ε, -, hε1, h⟩ := step_upper_limit 1 (by linarith : 0 < η / 2)
  filter_upwards [h, eventually_ge_real (12 / η), eventually_ge_atTop 1] with n hn h2 h3
  unfold zeroF
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨_, 0, le_rfl, rfl⟩ ?_
  rintro x ⟨b, -, rfl⟩
  rw [← sub_le_iff_le_add]
  refine (hn (fun _ => 0) (fun _ => b) monotone_const).trans
    (mul_le_mul_of_nonneg_left ?_ (Sc_nonneg n))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have hn0 : (0 : ℝ) < n := by linarith
  have e1 : stepSum (vv ε n (fun _ : Fin 1 => 0))
      = 1 / 2 * vv ε n (fun _ : Fin 1 => 0) 1 ^ 2 * Real.exp (-vv ε n (fun _ : Fin 1 => 0) 1) := by
    have e2 := vv_zero (ε := ε) (n := n) (fun _ : Fin 1 => 0)
    unfold stepSum
    rw [Fin.sum_univ_one]
    change 1 / 2 * (vv ε n (fun _ : Fin 1 => 0) 1 ^ 2 - vv ε n (fun _ : Fin 1 => 0) 0 ^ 2) * _ = _
    rw [e2]; simp
  set v := vv ε n (fun _ : Fin 1 => 0) 1 with hv
  have hv1 : (n : ℝ) / 2 ≤ v := by
    have e3 : hh n (fun _ : Fin 1 => 0) 1 = (n : ℝ) ^ 6 := by
      change hh n (fun _ : Fin 1 => 0) (Fin.succ 0) = _
      rw [hh_succ, Nat.sub_zero]; push_cast; rfl
    have e4 : (n : ℝ) ≤ √(2 * hh n (fun _ : Fin 1 => 0) 1 / (n : ℝ) ^ 3) := by
      rw [e3]
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right hn1 (by positivity : 0 ≤ (n : ℝ) ^ 5)
      have a2 : 0 ≤ (n : ℝ) ^ 6 := by positivity
      linarith
    have := mul_le_mul (by linarith : (1 : ℝ) / 2 ≤ 1 - ε) e4 hn0.le (by linarith)
    rw [hv]; unfold vv; linarith
  have hv0 : 0 < v := by linarith
  have e5 := Real.pow_div_factorial_le_exp v hv0.le 3
  have e6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [e6] at e5
  have e7 : 1 / 2 * v ^ 2 * Real.exp (-v) ≤ 3 / v := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hv0]
    linarith
  have e8 : 3 / v ≤ η / 2 := by
    rw [div_le_iff₀ hη] at h2
    rw [div_le_iff₀ hv0]
    have := mul_le_mul_of_nonneg_right hv1 hη.le
    linarith
  rw [e1]; linarith

theorem zeroF_nonneg (n : ℕ) : 0 ≤ zeroF n := by
  have h1 := family_step n (fun _ : Fin 1 => 0) (fun _ => 0)
  have h2 : run (1 / 2) (stepRule (n ^ 6) (familyU n) (fun _ : Fin 1 => 0) (fun _ => 0)) (fg n)
      (n ^ 6) 0 = 0 := by
    rw [run_congr (D' := fun _ _ => False) (fg n) (n ^ 6) (fun h x _ => ?_) (n ^ 6) le_rfl 0,
      run_false]
    · have : ∀ z, fg n 0 z = 0 := fg_zero n
      exact (ev_congr this _ _).trans (ev_const _ 0 _)
    · refine iff_false_intro ?_
      rintro ⟨i, -, -, h3⟩
      exact absurd (zpow_pos (familyU_pos n) (-x)) (not_lt.mpr h3)
  rw [h2] at h1
  have h3 := value_le_bestStepAtZero (N := n ^ 6) (familyU n) (familyR n) (familyK n)
    (le_refl (0 : ℝ))
  unfold zeroF
  linarith

theorem premF_limit : Tendsto (fun n => premF n / Sc n) atTop (𝓝 1) :=
  tendsto_div_Sc (fun _ h => premF_lower h) (fun _ h => amer_upper_limit h)

theorem share_limit {f : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun n => f n / Sc n) atTop (𝓝 c)) :
    Tendsto (fun n => f n / premF n) atTop (𝓝 c) := by
  have h1 := h.div premF_limit one_ne_zero
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_div_div_cancel_right₀ (Sc_pos hn).ne' _ _

theorem stepF_share (m : ℕ) : Tendsto (fun n => stepF m n / premF n) atTop (𝓝 (stepConst m)) :=
  share_limit (tendsto_div_Sc (fun _ h => stepF_lower m h) (fun _ h => stepF_upper m h))

theorem zeroF_share : Tendsto (fun n => zeroF n / premF n) atTop (𝓝 0) := by
  refine share_limit (tendsto_div_Sc (fun η h => ?_) (fun _ h => zeroF_upper h))
  refine Eventually.of_forall fun n => ?_
  have := mul_nonneg (Sc_nonneg n) h.le
  linarith [zeroF_nonneg n]

theorem premF_pos : ∀ᶠ n : ℕ in atTop, 0 < premF n := by
  filter_upwards [premF_lower (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 1] with n h hn
  have := Sc_pos hn
  linarith

theorem tendsto_two_mul : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
  tendsto_id.const_mul_atTop' (by norm_num)

end StepBarriersAmericanPutExactRate1M
