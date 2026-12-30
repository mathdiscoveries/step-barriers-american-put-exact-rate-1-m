/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.FamilyUpper

/-!
# The value of a step barrier in the family, lower bound

Fix points `0 = v_0 ≤ v_1 ≤ … ≤ v_m` and `η > 0`. For all large `n` some `m`-step barrier gains at
least `Sc n * (stepSum v - η)`. It has `⌊v_i² n³ / 2⌋` steps left at its start dates, and its depth
thresholds are `(1 + ε) v_i n²`, rounded up, for a small `ε > 0`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

open Filter Topology

section
variable {m : ℕ}

/-- The numbers of steps left at the start dates. -/
noncomputable def Hv (n : ℕ) (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℕ :=
  ⌊1 / 2 * v i ^ 2 * (n : ℝ) ^ 3⌋₊

/-- The levels of the barrier. -/
noncomputable def Zv (ε : ℝ) (n : ℕ) (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℤ :=
  ⌈(n : ℝ) ^ 4 + (1 + ε) * v i * (n : ℝ) ^ 2⌉

variable {n : ℕ} {ε : ℝ} {v : Fin (m + 1) → ℝ}

theorem v_nonneg (h0 : v 0 = 0) (hv : Monotone v) (i : Fin (m + 1)) : 0 ≤ v i :=
  h0 ▸ hv (Fin.zero_le i)

theorem Hv_zero (h0 : v 0 = 0) : Hv n v 0 = 0 := by unfold Hv; rw [h0]; simp

theorem Hv_mono (h0 : v 0 = 0) (hv : Monotone v) : Monotone (Hv n v) := fun i j h => by
  refine Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have := pow_le_pow_left₀ (v_nonneg h0 hv i) (hv h) 2
  linarith

theorem Zv_mono (hε : 0 < ε) (hv : Monotone v) : Monotone (Zv ε n v) := fun i j h => by
  refine Int.ceil_mono ?_
  have h1 := mul_le_mul_of_nonneg_left (hv h) (by linarith : 0 ≤ 1 + ε)
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ))
  linarith

/-- The rule of the barrier. -/
def Dv (ε : ℝ) (n : ℕ) (v : Fin (m + 1) → ℝ) : ℕ → ℤ → Prop :=
  stepRule (n ^ 6) (familyU n) (fun i : Fin m => n ^ 6 - Hv n v i.rev.succ)
    (fun i => familyU n ^ (-Zv ε n v i.rev.succ))

theorem familyU_gt (n : ℕ) : 1 < familyU n := (familyR_gt n).trans (familyR_lt_familyU n)

/-- Every stop of the barrier gains almost the full interest. -/
theorem Dv_gain (hε : 0 < ε) (h0 : v 0 = 0) (hv : Monotone v)
    (hD : ∀ h : ℕ, 1 ≤ h → h ≤ n ^ 6 → ∀ x : ℤ,
      (1 + ε) * √(2 * h * n) ≤ (x : ℝ) - (n : ℝ) ^ 4 →
      (1 - ε) * (familyK n * (rb n * h)) ≤ fg n h x) (hN : ∀ i, Hv n v i ≤ n ^ 6) {h : ℕ}
    (hh : h + 1 ≤ n ^ 6) {x : ℤ} (hx : Dv ε n v (h + 1) x) :
    (1 - ε) * (familyK n * (rb n * ((h + 1 : ℕ) : ℝ))) ≤ fg n (h + 1) x := by
  obtain ⟨i, h1, -, h2⟩ := hx
  change n ^ 6 - Hv n v i.rev.succ ≤ n ^ 6 - (h + 1) at h1
  have h3 := (zpow_le_zpow_iff_right₀ (familyU_gt n)).mp h2
  have h4 : Zv ε n v i.rev.succ ≤ x := by omega
  have h5 : h + 1 ≤ Hv n v i.rev.succ := by have := hN i.rev.succ; omega
  refine hD (h + 1) (by omega) hh x ?_
  have h6 : (n : ℝ) ^ 4 + (1 + ε) * v i.rev.succ * (n : ℝ) ^ 2 ≤ x :=
    Int.ceil_le.mp h4
  have h7 : ((h + 1 : ℕ) : ℝ) ≤ 1 / 2 * v i.rev.succ ^ 2 * (n : ℝ) ^ 3 :=
    (Nat.cast_le.mpr h5).trans (Nat.floor_le (by positivity))
  have h8 : √(2 * ((h + 1 : ℕ) : ℝ) * n) ≤ v i.rev.succ * (n : ℝ) ^ 2 := by
    rw [Real.sqrt_le_left (mul_nonneg (v_nonneg h0 hv _) (sq_nonneg _))]
    have := mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h9 := mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ 1 + ε)
  linarith

/-- At a start date before expiry, the barrier stops if it is still running and the walk is at or
above the level of that date. A path may have stopped earlier. -/
theorem Dv_start (hε : 0 < ε) (hv : Monotone v) {h : ℕ} {x : ℤ}
    {j : Fin m} (hj : Hv n v j.succ = h + 1) (hx : Zv ε n v j.succ ≤ x) : Dv ε n v (h + 1) x := by
  classical
  set s : Finset (Fin m) := Finset.univ.filter
    fun i => n ^ 6 - Hv n v i.rev.succ ≤ n ^ 6 - (h + 1) with hs
  have h1 : j.rev ∈ s := by rw [hs, Finset.mem_filter, Fin.rev_rev, hj]; exact ⟨Finset.mem_univ _, le_rfl⟩
  have hne : s.Nonempty := ⟨_, h1⟩
  refine ⟨s.max' hne, (Finset.mem_filter.mp (s.max'_mem hne)).2, fun i hi =>
    s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩), ?_⟩
  refine zpow_le_zpow_right₀ (familyU_gt n).le ?_
  have h2 : (s.max' hne).rev ≤ j := by
    have := Fin.rev_le_rev.mpr (s.le_max' _ h1)
    rwa [Fin.rev_rev] at this
  have h3 := Zv_mono (n := n) hε hv (Fin.succ_le_succ_iff.mpr h2)
  omega

open Classical in
/-- The probability to be at or above the level at the start date `j`, or `0` if this date has
passed. -/
noncomputable def Pv (ε : ℝ) (n : ℕ) (v : Fin (m + 1) → ℝ) (j : Fin m) (h : ℕ) (x : ℤ) : ℝ :=
  if Hv n v j.succ ≤ h then
    ev (1 / 2) (h - Hv n v j.succ) (tl ((Zv ε n v j.succ : ℤ) : ℝ)) x else 0

/-- **A lower bound for the gain of the barrier**, by a weighted sum of the probabilities `Pv` over
the start dates. -/
theorem Dv_value (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (h0 : v 0 = 0) (hv : Monotone v)
    (hD : ∀ h : ℕ, 1 ≤ h → h ≤ n ^ 6 → ∀ x : ℤ,
      (1 + ε) * √(2 * h * n) ≤ (x : ℝ) - (n : ℝ) ^ 4 →
      (1 - ε) * (familyK n * (rb n * h)) ≤ fg n h x) (hN : ∀ i, Hv n v i ≤ n ^ 6) (h : ℕ)
    (hh : h ≤ n ^ 6) (x : ℤ) :
    (1 - ε) * (familyK n * rb n) * ∑ j : Fin m,
        ((Hv n v j.succ : ℝ) - Hv n v j.castSucc) * Pv ε n v j h x
      ≤ run (1 / 2) (Dv ε n v) (fg n) h x := by
  have hK := familyK_pos n
  have hr := rb_pos n
  have hε2 : 0 < 1 - ε := by linarith
  have hd : ∀ j : Fin m, 0 ≤ (Hv n v j.succ : ℝ) - Hv n v j.castSucc := fun j =>
    sub_nonneg.mpr (by exact_mod_cast Hv_mono h0 hv (Fin.castSucc_lt_succ).le)
  have hc : 0 ≤ (1 - ε) * (familyK n * rb n) := by positivity
  induction h generalizing x with
  | zero =>
    rw [run_zero, fg_zero]
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)).le
    unfold Pv
    split_ifs with h1
    · have h2 := hd j
      have h3 : Hv n v j.succ = 0 := by omega
      rw [h3] at h2 ⊢
      have h4 : (0 : ℝ) ≤ Hv n v j.castSucc := Nat.cast_nonneg _
      rw [(by push_cast at h2 ⊢; linarith : ((0 : ℕ) : ℝ) - Hv n v j.castSucc = 0), zero_mul]
    · rw [mul_zero]
  | succ h ih =>
    by_cases hx : Dv ε n v (h + 1) x
    · rw [run_stop _ hx]
      refine le_trans ?_ (Dv_gain hε h0 hv hD hN hh hx)
      have key : ∑ j : Fin m, ((Hv n v j.succ : ℝ) - Hv n v j.castSucc) * Pv ε n v j (h + 1) x
          ≤ ((h + 1 : ℕ) : ℝ) := by
        have tel := sum_telescope fun j : Fin (m + 1) => -((min (Hv n v j) (h + 1) : ℕ) : ℝ)
        have h1 : ((min (Hv n v (Fin.last m)) (h + 1) : ℕ) : ℝ) ≤ ((h + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (min_le_right _ _)
        have h2 : (0 : ℝ) ≤ ((min (Hv n v 0) (h + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        refine le_trans (Finset.sum_le_sum fun j _ => ?_)
          ((le_of_eq tel).trans (by linarith))
        have h3 : Hv n v j.castSucc ≤ Hv n v j.succ := Hv_mono h0 hv (Fin.castSucc_lt_succ).le
        unfold Pv
        split_ifs with h4
        · rw [min_eq_left h4, min_eq_left (h3.trans h4)]
          have := mul_le_of_le_one_right (hd j) (ev_tl_le_one (p := 1 / 2) (by norm_num)
            (by norm_num) (h + 1 - Hv n v j.succ) ((Zv ε n v j.succ : ℤ) : ℝ) x)
          linarith
        · have h5 : ((min (Hv n v j.castSucc) (h + 1) : ℕ) : ℝ)
              ≤ ((min (Hv n v j.succ) (h + 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr (min_le_min_right _ h3)
          rw [mul_zero]; linarith
      refine (mul_le_mul_of_nonneg_left key hc).trans (le_of_eq (by ring))
    · rw [run_go _ hx]
      refine le_trans ?_ (avg_mono (by norm_num) (by norm_num) (f := fun z => (1 - ε)
        * (familyK n * rb n) * ∑ j : Fin m, ((Hv n v j.succ : ℝ) - Hv n v j.castSucc)
          * Pv ε n v j h z) (ih (by omega) (x + 1)) (ih (by omega) (x - 1)))
      rw [avg_smul]
      refine mul_le_mul_of_nonneg_left ?_ hc
      have e : avg (1 / 2) (fun z => ∑ j : Fin m, ((Hv n v j.succ : ℝ) - Hv n v j.castSucc)
          * Pv ε n v j h z) x = ∑ j : Fin m, ((Hv n v j.succ : ℝ) - Hv n v j.castSucc)
          * avg (1 / 2) (Pv ε n v j h) x := by
        simp only [avg, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hd j)
      rcases lt_trichotomy (Hv n v j.succ) (h + 1) with h1 | h1 | h1
      · have h2 : Hv n v j.succ ≤ h := by omega
        have h3 : Pv ε n v j h = ev (1 / 2) (h - Hv n v j.succ)
            (tl ((Zv ε n v j.succ : ℤ) : ℝ)) := by funext z; exact ite_eq_left h2
        rw [h3, ← ev_succ]
        unfold Pv
        rw [ite_eq_left h1.le, show h + 1 - Hv n v j.succ = h - Hv n v j.succ + 1 by omega]
      · have h2 : ¬ Zv ε n v j.succ ≤ x := fun hc => hx (Dv_start hε hv h1 hc)
        have h3 : Pv ε n v j h = fun _ => 0 := by funext z; exact ite_eq_right (by omega)
        rw [h3, avg_const]
        unfold Pv
        rw [ite_eq_left h1.le, h1, Nat.sub_self, ev_zero,
          tl_of_lt (by exact_mod_cast not_le.mp h2)]
      · have h3 : Pv ε n v j h = fun _ => 0 := by funext z; exact ite_eq_right (by omega)
        rw [h3, avg_const]
        unfold Pv
        rw [ite_eq_right (by omega)]

/-- The barrier as a competitor for `J_m`. -/
theorem Dv_le_bestStep (h0 : v 0 = 0) (hv : Monotone v) :
    run (1 / 2) (Dv ε n v) (fg n) (n ^ 6) 0
      ≤ bestStep m (n ^ 6) (familyU n) (familyR n) (familyK n)
        - euro (n ^ 6) (familyU n) (familyR n) (familyK n) := by
  unfold Dv
  rw [← family_step]
  refine sub_le_sub_right (value_stepTime_le_bestStep _ _ _ (fun i j hij => ?_)
    (fun i => Nat.sub_le _ _) (fun i => (zpow_pos (familyU_pos n) _).le)) _
  have := Hv_mono (n := n) h0 hv (Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr hij))
  change n ^ 6 - Hv n v i.rev.succ ≤ n ^ 6 - Hv n v j.rev.succ
  omega

end

/-- A lower bound for the probability to be at or above a level of depth at most `w n² + 1` at a
date with at most `V n³` steps left. -/
theorem early_tail_lower {w V κ η : ℝ} (hw : 0 ≤ w) (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, H ≤ n ^ 6 → (H : ℝ) ≤ V * (n : ℝ) ^ 3 → ∀ z : ℤ,
      (n : ℤ) ^ 4 ≤ z → (z : ℝ) ≤ (n : ℝ) ^ 4 + w * (n : ℝ) ^ 2 + 1 →
      (Real.exp (-(w + 2 * κ)) - η) * P0 n ≤ ev (1 / 2) (n ^ 6 - H) (tl (z : ℝ)) 0 := by
  filter_upwards [tail_lower (v := w + 2 * κ) (η := η / 2) (by linarith) (by linarith),
    eventually_ge_real (4 * V / (κ ^ 2 * η)), eventually_ge_real (1 / κ),
    eventually_ge_atTop 1] with n e1 e2 e3 hn H hH hHV z hz hz1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hP := P0_nonneg n
  rw [div_le_iff₀ (by positivity)] at e2
  rw [div_le_iff₀ hκ] at e3
  have hκn : 1 ≤ κ * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ (n : ℝ) * κ)
    linarith
  have h1 := tail_early_ge (p := 1 / 2) le_rfl (by norm_num) (j := z)
    (J := (z : ℝ) + κ * (n : ℝ) ^ 2) (δ := η / 4) (by linarith) (by linarith) (n ^ 6 - H) H
    (fun h' hh' => by
      refine (cheb_upper (by norm_num) (by norm_num) h' z (t := κ * (n : ℝ) ^ 2) (by positivity)
        (by linarith)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have a1 : (h' : ℝ) ≤ V * (n : ℝ) ^ 3 := (Nat.cast_le.mpr hh').trans hHV
      have a2 := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ (n : ℝ) ^ 3)
      have a3 : η / 4 * (κ * (n : ℝ) ^ 2) ^ 2 = n * (κ ^ 2 * η) * (n : ℝ) ^ 3 / 4 := by ring
      rw [a3]; linarith) 0
  rw [Nat.sub_add_cancel hH] at h1
  refine le_trans ?_ h1
  have h2 : ev (1 / 2) (n ^ 6) (tl (z : ℝ)) 0 ≤ P0 n := ft_anti _ hz
  have h3 : ft (n ^ 6) ((n : ℤ) ^ 4 + 2 * (⌈(w + 2 * κ) * (n : ℝ) ^ 2 / 2⌉₊ : ℤ))
      ≤ ev (1 / 2) (n ^ 6) (tl ((z : ℝ) + κ * (n : ℝ) ^ 2)) 0 := by
    refine ev_mono (by norm_num) (by norm_num) (tl_antitone ?_) _ _
    push_cast
    have := Nat.le_ceil ((w + 2 * κ) * (n : ℝ) ^ 2 / 2)
    linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * (η / 4))
  linarith

/-- **A step barrier in the family, lower bound.** -/
theorem step_lower_limit {m : ℕ} {v : Fin (m + 1) → ℝ} (h0 : v 0 = 0) (hv : Monotone v) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, Sc n * (stepSum v - η)
      ≤ bestStep m (n ^ 6) (familyU n) (familyR n) (familyK n)
        - euro (n ^ 6) (familyU n) (familyR n) (familyK n) := by
  set L := v (Fin.last m) with hL
  have hL0 : 0 ≤ L := v_nonneg h0 hv _
  have hvL : ∀ i, v i ≤ L := fun i => hv (Fin.le_last i)
  set ε := min (min (1 / 2) (1 / (L + 3))) (η / (L ^ 2 * (L + 4) + 2)) with hεd
  have hden : 0 < L ^ 2 * (L + 4) + 2 := by positivity
  have hε : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hε1 : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε3 : ε * (L + 3) ≤ 1 := by
    have : ε ≤ 1 / (L + 3) := (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hε2 : ε * (L ^ 2 * (L + 4) + 2) ≤ η := by
    have := min_le_right (min (1 / 2) (1 / (L + 3))) (η / (L ^ 2 * (L + 4) + 2))
    rwa [← hεd, le_div_iff₀ hden] at this
  have hall : ∀ᶠ n : ℕ in atTop, ∀ j : Fin m, ∀ H : ℕ, H ≤ n ^ 6 →
      (H : ℝ) ≤ L ^ 2 * (n : ℝ) ^ 3 → ∀ z : ℤ, (n : ℤ) ^ 4 ≤ z →
      (z : ℝ) ≤ (n : ℝ) ^ 4 + (1 + ε) * v j.succ * (n : ℝ) ^ 2 + 1 →
      (Real.exp (-((1 + ε) * v j.succ + 2 * ε)) - ε) * P0 n
        ≤ ev (1 / 2) (n ^ 6 - H) (tl (z : ℝ)) 0 :=
    eventually_all.mpr fun j => early_tail_lower
      (mul_nonneg (by linarith) (v_nonneg h0 hv _)) hε hε
  filter_upwards [hall, fg_ge_of_deep hε hε1, eventually_ge_real (L ^ 2),
    eventually_ge_real (3 * m / ε), eventually_ge_atTop 1] with n e1 e2 e3 e4 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hP := P0_nonneg n
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
  have hHr : ∀ i, (Hv n v i : ℝ) ≤ 1 / 2 * v i ^ 2 * (n : ℝ) ^ 3 := fun i =>
    Nat.floor_le (by positivity)
  have hHr' : ∀ i, 1 / 2 * v i ^ 2 * (n : ℝ) ^ 3 < Hv n v i + 1 := fun i => Nat.lt_floor_add_one _
  have hvi : ∀ i, v i ^ 2 ≤ L ^ 2 := fun i => pow_le_pow_left₀ (v_nonneg h0 hv i) (hvL i) 2
  have hHL : ∀ i, (Hv n v i : ℝ) ≤ L ^ 2 * (n : ℝ) ^ 3 := fun i => by
    refine (hHr i).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [hvi i, sq_nonneg (v i)]
  have hN : ∀ i, Hv n v i ≤ n ^ 6 := fun i => by
    have : (Hv n v i : ℝ) ≤ ((n ^ 6 : ℕ) : ℝ) := by
      refine (hHL i).trans ?_
      push_cast
      have := mul_le_mul_of_nonneg_right (e3.trans hn3) (by positivity : 0 ≤ (n : ℝ) ^ 3)
      linarith
    exact_mod_cast this
  refine le_trans ?_ (Dv_le_bestStep (ε := ε) h0 hv)
  refine le_trans ?_ (Dv_value hε hε1 h0 hv e2 hN (n ^ 6) le_rfl 0)
  have hKr : 0 < familyK n * rb n := mul_pos (familyK_pos n) (rb_pos n)
  -- each start date
  have t1 : ∀ j ∈ Finset.univ, ((n : ℝ) ^ 3 * (1 / 2 * (v j.succ ^ 2 - v j.castSucc ^ 2)
        * (Real.exp (-v j.succ) - ε * (L + 3))) - 3) * P0 n
      ≤ ((Hv n v j.succ : ℝ) - Hv n v j.castSucc) * Pv ε n v j (n ^ 6) 0 := fun j _ => by
    have hvj := v_nonneg h0 hv j.succ
    have a1 := e1 j (Hv n v j.succ) (hN _) (hHL _) (Zv ε n v j.succ)
      (by
        have : (((n : ℤ) ^ 4 : ℤ) : ℝ) ≤ (Zv ε n v j.succ : ℝ) := by
          rw [level_cast]
          refine le_trans ?_ (Int.le_ceil _)
          have : 0 ≤ (1 + ε) * v j.succ * (n : ℝ) ^ 2 := by positivity
          linarith
        exact_mod_cast this) (Int.ceil_lt_add_one _).le
    have a2 : Pv ε n v j (n ^ 6) 0
        = ev (1 / 2) (n ^ 6 - Hv n v j.succ) (tl ((Zv ε n v j.succ : ℤ) : ℝ)) 0 :=
      ite_eq_left (hN _)
    rw [a2]
    have a3 : Real.exp (-v j.succ) - ε * (L + 3)
        ≤ Real.exp (-((1 + ε) * v j.succ + 2 * ε)) - ε := by
      have b1 : Real.exp (-((1 + ε) * v j.succ + 2 * ε))
          = Real.exp (-v j.succ) * Real.exp (-(ε * v j.succ + 2 * ε)) := by
        rw [← Real.exp_add]; congr 1; ring
      have b2 := Real.add_one_le_exp (-(ε * v j.succ + 2 * ε))
      have b3 : Real.exp (-v j.succ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have b4 := mul_le_mul_of_nonneg_left b2 (Real.exp_pos (-v j.succ)).le
      have b5 := mul_le_mul_of_nonneg_right b3 (by positivity : 0 ≤ ε * v j.succ + 2 * ε)
      have b6 := mul_le_mul_of_nonneg_left (hvL j.succ) hε.le
      rw [b1]; linarith
    set E := Real.exp (-v j.succ) - ε * (L + 3) with hE
    have hE1 : E ≤ 1 := by
      have b3 : Real.exp (-v j.succ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have : 0 ≤ ε * (L + 3) := by positivity
      linarith
    have hd : 0 ≤ (Hv n v j.succ : ℝ) - Hv n v j.castSucc :=
      sub_nonneg.mpr (by exact_mod_cast Hv_mono h0 hv (Fin.castSucc_lt_succ).le)
    have a4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a3 hP) hd
    have a5 := mul_le_mul_of_nonneg_left a1 hd
    refine le_trans ?_ (a4.trans a5)
    rw [← mul_assoc (_ - _) E]
    refine mul_le_mul_of_nonneg_right ?_ hP
    set d := (Hv n v j.succ : ℝ) - Hv n v j.castSucc
    set d' := (n : ℝ) ^ 3 * (1 / 2 * (v j.succ ^ 2 - v j.castSucc ^ 2)) with hd'
    have c1 : d' - 1 ≤ d := by linarith [hHr' j.succ, hHr j.castSucc]
    have c2 : d ≤ d' + 1 := by linarith [hHr' j.castSucc, hHr j.succ]
    have hE2 : -1 ≤ E := by linarith [Real.exp_pos (-v j.succ)]
    have c3 : |(d - d') * E| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans
        (abs_le.mpr ⟨hE2, hE1⟩)
    have c4 := (abs_le.mp c3).1
    have c5 : (n : ℝ) ^ 3 * (1 / 2 * (v j.succ ^ 2 - v j.castSucc ^ 2) * E) = d' * E := by
      rw [hd']; ring
    rw [c5]; linarith
  have t2 := Finset.sum_le_sum t1
  have t3 : ∑ j : Fin m, ((n : ℝ) ^ 3 * (1 / 2 * (v j.succ ^ 2 - v j.castSucc ^ 2)
        * (Real.exp (-v j.succ) - ε * (L + 3))) - 3) * P0 n
      = ((n : ℝ) ^ 3 * (stepSum v - ε * (L + 3) * (L ^ 2 / 2)) - 3 * m) * P0 n := by
    have tel := sum_telescope fun j : Fin (m + 1) => -(v j ^ 2)
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    · congr 1
      have u1 : ∑ j : Fin m, 1 / 2 * (v j.succ ^ 2 - v j.castSucc ^ 2)
          * (Real.exp (-v j.succ) - ε * (L + 3))
          = ∑ j : Fin m, (1 / 2 * (v j.succ ^ 2 - v j.castSucc ^ 2) * Real.exp (-v j.succ)
            - ε * (L + 3) / 2 * (-(v j.castSucc ^ 2) - -(v j.succ ^ 2))) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [u1, Finset.sum_sub_distrib, ← Finset.mul_sum, tel, h0]
      unfold stepSum
      ring
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [t3] at t2
  have hS1 : stepSum v ≤ 1 := step_sum_le_one v h0 hv
  have t4 : 3 * (m : ℝ) ≤ ε * (n : ℝ) ^ 3 := by
    rw [div_le_iff₀ hε] at e4
    have := mul_le_mul_of_nonneg_right hn3 hε.le
    linarith
  set c := (L + 3) * (L ^ 2 / 2) + 1 with hc
  have hc0 : 0 < c := by positivity
  have t5 : (n : ℝ) ^ 3 * (stepSum v - ε * c) * P0 n
      ≤ ((n : ℝ) ^ 3 * (stepSum v - ε * (L + 3) * (L ^ 2 / 2)) - 3 * m) * P0 n := by
    refine mul_le_mul_of_nonneg_right ?_ hP
    rw [hc]; linarith
  have t6 := mul_le_mul_of_nonneg_left (t5.trans t2)
    (mul_nonneg (by linarith : 0 ≤ 1 - ε) hKr.le)
  refine le_trans ?_ t6
  have t7 : (1 - ε) * (familyK n * rb n) * ((n : ℝ) ^ 3 * (stepSum v - ε * c) * P0 n)
      = Sc n * ((1 - ε) * (stepSum v - ε * c)) := by unfold Sc; ring
  rw [t7]
  refine mul_le_mul_of_nonneg_left ?_ (Sc_nonneg n)
  have t8 : ε * (c + 1) ≤ η := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) hε2
    have : 0 ≤ L ^ 2 * L := by positivity
    rw [hc]; linarith [sq_nonneg L]
  have t9 : 0 ≤ ε * (ε * c) := by positivity
  have t10 := mul_le_mul_of_nonneg_left hS1 hε.le
  linarith

end StepBarriersAmericanPutExactRate1M
