/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Estimates
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# The fair walk at the last date

Point masses of the fair walk satisfy an exact ratio identity. It gives a geometric upper bound and
a matching lower bound for the tail `P(X_N ≥ j)`, and a bound for the mass of short intervals.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-! ## Rules with an invariant, and late crossings -/

section
variable {p : ℝ}

/-- The comparison `run_le_ev` for a rule whose states satisfy an invariant `I`. -/
theorem run_le_ev_inv (h0 : 0 ≤ p) (h1 : p ≤ 1) {D I : ℕ → ℤ → Prop} {g : ℕ → ℤ → ℝ} {f : ℤ → ℝ}
    (hz : ∀ x, g 0 x ≤ f x)
    (hI : ∀ h x, I (h + 1) x → ¬ D (h + 1) x → I h (x + 1) ∧ I h (x - 1))
    (H : ∀ h x, I (h + 1) x → D (h + 1) x → g (h + 1) x ≤ ev p (h + 1) f x)
    (h : ℕ) (x : ℤ) (hx : I h x) : run p D g h x ≤ ev p h f x := by
  induction h generalizing x with
  | zero => rw [run_zero, ev_zero]; exact hz x
  | succ h ih =>
    by_cases hD : D (h + 1) x
    · rw [run_stop _ hD]; exact H h x hx hD
    · rw [run_go _ hD, ev_succ]
      exact avg_mono h0 h1 (ih _ (hI h x hx hD).1) (ih _ (hI h x hx hD).2)

/-- A walk starting at or below the integer `j` and ending at or above the real level `J > j`
visits `j` and then reaches a position at least `J`. -/
theorem cross_le (hp : 1 / 2 ≤ p) (h1 : p ≤ 1) {j : ℤ} {J δ : ℝ} (hj : (j : ℝ) < J) (hδ : 0 ≤ δ)
    (h : ℕ) (H : ∀ h' ≤ h, ev p h' (tl J) j ≤ δ) {x : ℤ} (hx : x ≤ j) :
    ev p h (tl J) x ≤ 2 * δ * ev p h (tl (j : ℝ)) x := by
  have h0 : 0 ≤ p := by linarith
  induction h generalizing x with
  | zero =>
    have : (x : ℝ) ≤ j := by exact_mod_cast hx
    rw [ev_zero, tl_of_lt (by linarith)]
    exact mul_nonneg (by linarith) (tl_nonneg _ _)
  | succ h ih =>
    rcases hx.eq_or_lt with rfl | hx
    · have a1 := half_le_ev hp h1 (h + 1) x
      have a2 := H (h + 1) le_rfl
      have a3 := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 2 * δ)
      linarith
    · rw [ev_succ, ev_succ, ← avg_smul]
      exact avg_mono h0 h1 (ih (fun h' hh => H h' (by omega)) (by omega))
        (ih (fun h' hh => H h' (by omega)) (by omega))

/-- Comparison of the tail at an earlier date with the tail at the last date. -/
theorem tail_early_ge (hp : 1 / 2 ≤ p) (h1 : p ≤ 1) {j : ℤ} {J δ : ℝ} (hj : (j : ℝ) < J)
    (hδ : 0 ≤ δ) (n h : ℕ) (H : ∀ h' ≤ h, ev p h' (tl J) j ≤ δ) (x : ℤ) :
    ev p (n + h) (tl J) x - 2 * δ * ev p (n + h) (tl (j : ℝ)) x ≤ ev p n (tl (j : ℝ)) x := by
  have h0 : 0 ≤ p := by linarith
  rw [ev_comp, ev_comp, ← ev_smul, ← ev_sub]
  refine ev_mono h0 h1 (fun z => ?_) n x
  have a0 := ev_tl_nonneg h0 h1 h (j : ℝ) z
  have a1 := mul_nonneg (by linarith : 0 ≤ 2 * δ) a0
  rcases le_or_gt j z with hz | hz
  · rw [tl_of_le (by exact_mod_cast hz)]
    have := ev_tl_le_one h0 h1 h J z
    linarith
  · have := cross_le hp h1 hj hδ h H hz.le
    have := tl_nonneg (j : ℝ) z
    linarith

/-- The square of the excess over a level can only grow in expectation. -/
theorem sq_excess_le_ev (hp : 1 / 2 ≤ p) (h1 : p ≤ 1) (a : ℝ) (h : ℕ) (x : ℤ) :
    max ((x : ℝ) - a) 0 ^ 2 ≤ ev p h (fun z : ℤ => max ((z : ℝ) - a) 0 ^ 2) x := by
  have h0 : 0 ≤ p := by linarith
  induction h generalizing x with
  | zero => rw [ev_zero]
  | succ h ih =>
    rw [ev_succ]
    refine le_trans ?_ (avg_mono h0 h1 (f := fun z : ℤ => max ((z : ℝ) - a) 0 ^ 2)
      (ih (x + 1)) (ih (x - 1)))
    simp only [avg]
    push_cast
    set y := (x : ℝ) - a
    rw [show (x : ℝ) + 1 - a = y + 1 by ring, show (x : ℝ) - 1 - a = y - 1 by ring]
    have a1 : 2 * max y 0 ^ 2 ≤ max (y + 1) 0 ^ 2 + max (y - 1) 0 ^ 2 := by
      rcases le_or_gt y 0 with hy | hy
      · rw [max_eq_right hy, zero_pow two_ne_zero, mul_zero]; positivity
      · rw [max_eq_left hy.le, max_eq_left (by linarith : 0 ≤ y + 1)]
        rcases le_or_gt y 1 with hy1 | hy1
        · rw [max_eq_right (by linarith)]
          have := mul_nonneg hy.le (by linarith : 0 ≤ 1 - y)
          linarith
        · rw [max_eq_left (by linarith)]; linarith
    have a2 : max (y - 1) 0 ^ 2 ≤ max (y + 1) 0 ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by linarith)) 2
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ p - 1 / 2)
    linarith

end

/-! ## Point masses -/

/-- The tail `P(X_h ≥ j)` of the fair walk. -/
noncomputable def ft (h : ℕ) (j : ℤ) : ℝ := ev (1 / 2) h (tl (j : ℝ)) 0

/-- The mass `P(X_h = j)` of the fair walk. -/
noncomputable def fm (h : ℕ) (j : ℤ) : ℝ := ft h j - ft h (j + 1)

theorem ft_nonneg (h : ℕ) (j : ℤ) : 0 ≤ ft h j := ev_tl_nonneg (by norm_num) (by norm_num) _ _ _

theorem ft_anti (h : ℕ) {i j : ℤ} (hij : i ≤ j) : ft h j ≤ ft h i :=
  ev_mono (by norm_num) (by norm_num) (tl_antitone (by exact_mod_cast hij)) h 0

theorem fm_nonneg (h : ℕ) (j : ℤ) : 0 ≤ fm h j := sub_nonneg.mpr (ft_anti h (by omega))

theorem ft_eq_zero {h : ℕ} {j : ℤ} (hj : (h : ℤ) < j) : ft h j = 0 := by
  refine le_antisymm ?_ (ft_nonneg h j)
  refine (ev_mono_range (by norm_num) (by norm_num) (g := fun _ => 0) h 0
    (fun y _ hy => ?_)).trans (ev_const h 0 0).le
  rw [tl_of_lt (by exact_mod_cast (by omega : y < j))]

theorem ft_succ (h : ℕ) (j : ℤ) : ft (h + 1) j = 1 / 2 * ft h (j - 1) + 1 / 2 * ft h (j + 1) := by
  have := ev_tl_succ (p := 1 / 2) h j
  unfold ft; rw [this]; norm_num

theorem fm_succ (h : ℕ) (j : ℤ) : fm (h + 1) j = 1 / 2 * fm h (j - 1) + 1 / 2 * fm h (j + 1) := by
  unfold fm
  rw [ft_succ, ft_succ, show j + 1 - 1 = j - 1 + 1 by ring]; ring

theorem fm_zero (j : ℤ) : fm 0 j = if j = 0 then 1 else 0 := by
  unfold fm ft
  rw [ev_zero, ev_zero]
  split_ifs with hj
  · rw [tl_of_le (by exact_mod_cast hj.le), tl_of_lt (by exact_mod_cast (by omega : (0 : ℤ) < j + 1))]
    norm_num
  · rcases lt_or_gt_of_ne hj with h | h
    · rw [tl_of_le (by exact_mod_cast h.le), tl_of_le (by exact_mod_cast (by omega : j + 1 ≤ (0 : ℤ)))]
      norm_num
    · rw [tl_of_lt (by exact_mod_cast h), tl_of_lt (by exact_mod_cast (by omega : (0 : ℤ) < j + 1))]
      norm_num

/-- **The ratio identity.** -/
theorem fm_ratio (h : ℕ) : ∀ j : ℤ, ((h : ℝ) + j + 2) * fm h (j + 2) = ((h : ℝ) - j) * fm h j := by
  induction h with
  | zero =>
    intro j
    rw [fm_zero, fm_zero]
    split_ifs with h1 h2 h2
    · omega
    · have : j = -2 := by omega
      subst this; norm_num
    · subst h2; norm_num
    · norm_num
  | succ h ih =>
    intro j
    have a1 := ih (j + 1)
    have a2 := ih (j - 1)
    rw [fm_succ, fm_succ]
    rw [show j + 1 + 2 = j + 2 + 1 by ring] at a1
    rw [show j - 1 + 2 = j + 1 by ring] at a2
    rw [show j + 2 - 1 = j + 1 by ring]
    push_cast at a1 a2 ⊢
    linear_combination 1 / 2 * a1 + 1 / 2 * a2

/-- Two consecutive masses at the level `M`. -/
noncomputable def fp (N : ℕ) (M : ℤ) : ℝ := fm N M + fm N (M + 1)

theorem ft_two (N : ℕ) (j : ℤ) : ft N j = fm N j + fm N (j + 1) + ft N (j + 2) := by
  unfold fm; rw [show j + 1 + 1 = j + 2 by ring]; ring

section
variable {N : ℕ} {M : ℤ}

theorem fm_step_le {j : ℤ} (hj : M ≤ j) :
    ((N : ℝ) + M + 2) * fm N (j + 2) ≤ ((N : ℝ) - M) * fm N j := by
  have h1 := fm_ratio N j
  have h2 := fm_nonneg N (j + 2)
  have h3 := fm_nonneg N j
  have h4 : (M : ℝ) ≤ j := by exact_mod_cast hj
  have h5 := mul_le_mul_of_nonneg_right h4 h2
  have h6 := mul_le_mul_of_nonneg_right h4 h3
  linarith

/-- Comparison of the tails at `j` and `j + 2` for `j ≥ M`. For `0 ≤ M ≤ N` it gives geometric decay
(`ft_iter_le`). -/
theorem ft_step_le {j : ℤ} (hj : M ≤ j) :
    ((N : ℝ) + M + 2) * ft N (j + 2) ≤ ((N : ℝ) - M) * ft N j := by
  have key : ∀ i : ℕ, ∀ j : ℤ, M ≤ j → (N : ℤ) < j + i →
      ((N : ℝ) + M + 2) * ft N (j + 2) ≤ ((N : ℝ) - M) * ft N j := by
    intro i
    induction i with
    | zero =>
      intro j _ h
      rw [ft_eq_zero (by push_cast at h; omega : (N : ℤ) < j + 2),
        ft_eq_zero (by push_cast at h; omega : (N : ℤ) < j)]
      simp
    | succ i ih =>
      intro j hj h
      have a1 := ih (j + 2) (by omega) (by push_cast at h; omega)
      have a2 := fm_step_le (N := N) hj
      have a3 := fm_step_le (N := N) (by omega : M ≤ j + 1)
      rw [show j + 1 + 2 = j + 2 + 1 by ring] at a3
      rw [ft_two N (j + 2), ft_two N j]
      have a4 := ft_two N (j + 2)
      have a5 : ((N : ℝ) - M) * ft N (j + 2) = ((N : ℝ) - M) * (fm N (j + 2) + fm N (j + 2 + 1)
        + ft N (j + 2 + 2)) := by rw [← a4]
      linarith
  exact key ((N : ℤ) - j + 1).toNat j hj (by omega)

/-- The decay ratio at `M`. -/
noncomputable def rat (N : ℕ) (M : ℤ) : ℝ := ((N : ℝ) - M) / ((N : ℝ) + M + 2)

theorem den_pos (hM : 0 ≤ M) : 0 < (N : ℝ) + M + 2 := by
  have : (0 : ℝ) ≤ M := by exact_mod_cast hM
  positivity

theorem rat_nonneg (hM : 0 ≤ M) (hMN : M ≤ N) : 0 ≤ rat N M :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast hMN)) (den_pos hM).le

theorem one_sub_rat (hM : 0 ≤ M) : 1 - rat N M = (2 * M + 2) / ((N : ℝ) + M + 2) := by
  have := (den_pos (N := N) hM).ne'
  unfold rat; field_simp; ring

theorem rat_anti (hM : 0 ≤ M) {J : ℤ} (hJ : M ≤ J) (hJN : J ≤ N) : rat N J ≤ rat N M := by
  have h1 : (M : ℝ) ≤ J := by exact_mod_cast hJ
  have h2 : (J : ℝ) ≤ N := by exact_mod_cast hJN
  exact div_le_div₀ (by linarith) (by linarith) (den_pos hM) (by linarith)

theorem ft_iter_le (hM : 0 ≤ M) (hMN : M ≤ N) (i : ℕ) :
    ft N (M + 2 * i) ≤ rat N M ^ i * ft N M := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ft_step_le (N := N) (by omega : M ≤ M + 2 * (i : ℤ))
    have h2 : ft N (M + 2 * i + 2) ≤ rat N M * ft N (M + 2 * i) := by
      unfold rat
      rw [div_mul_eq_mul_div, le_div_iff₀ (den_pos hM)]; linarith
    have h3 := mul_le_mul_of_nonneg_left ih (rat_nonneg hM hMN)
    rw [show M + 2 * ((i + 1 : ℕ) : ℤ) = M + 2 * i + 2 by push_cast; ring, pow_succ]
    linarith

/-- The tail at `M` is at most a geometric series with the first two masses. -/
theorem ft_le_fp (hM : 0 ≤ M) : (1 - rat N M) * ft N M ≤ fp N M := by
  have h1 := ft_step_le (N := N) (le_refl M)
  have h2 : ft N (M + 2) ≤ rat N M * ft N M := by
    unfold rat
    rw [div_mul_eq_mul_div, le_div_iff₀ (den_pos hM)]; linarith
  have h3 := ft_two N M
  unfold fp; linarith

theorem fm_step_ge {j J : ℤ} (hj : 0 ≤ j) (hJ : j ≤ J) (hJN : J ≤ N) :
    rat N J * fm N j ≤ fm N (j + 2) := by
  have h1 := fm_ratio N j
  have h2 : rat N J ≤ rat N j := rat_anti hj hJ hJN
  have h3 := mul_le_mul_of_nonneg_right h2 (fm_nonneg N j)
  refine h3.trans (le_of_eq ?_)
  unfold rat
  have := den_pos (N := N) hj
  rw [div_mul_eq_mul_div, div_eq_iff this.ne']; linarith

theorem fm_iter_ge {j J : ℤ} (hj : 0 ≤ j) (hJN : J ≤ N) (i : ℕ) (hi : j + 2 * i ≤ J + 2) :
    rat N J ^ i * fm N j ≤ fm N (j + 2 * i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast at hi
    have h1 := ih (by omega)
    have h2 := fm_step_ge (N := N) (j := j + 2 * i) (J := J) (by omega) (by omega) hJN
    have h3 := mul_le_mul_of_nonneg_left h1 (rat_nonneg (by omega : 0 ≤ J) hJN)
    rw [show j + 2 * ((i + 1 : ℕ) : ℤ) = j + 2 * i + 2 by push_cast; ring, pow_succ]
    linarith

/-- A lower bound for the tail by a truncated geometric series. -/
theorem ft_ge (hM : 0 ≤ M) {J : ℤ} (hJ0 : 0 ≤ J) (hJN : J ≤ N) (i0 n : ℕ) (hJ : M + 2 * (i0 + n) ≤ J + 1) :
    (rat N J ^ i0 - rat N J ^ (i0 + n)) * fp N M ≤ (1 - rat N J) * ft N (M + 2 * i0) := by
  induction n generalizing i0 with
  | zero =>
    rw [add_zero, sub_self, zero_mul]
    have h1 : rat N J ≤ 1 := by
      have := one_sub_rat (N := N) hJ0
      have h2 : (0 : ℝ) ≤ J := by exact_mod_cast hJ0
      have h3 : 0 ≤ (2 * (J : ℝ) + 2) / ((N : ℝ) + J + 2) := by positivity
      linarith
    exact mul_nonneg (by linarith) (ft_nonneg _ _)
  | succ n ih =>
    have h1 := ih (i0 + 1) (by push_cast at hJ ⊢; omega)
    have h2 := fm_iter_ge (N := N) (j := M) (J := J) hM hJN i0 (by push_cast at hJ; omega)
    have h3 := fm_iter_ge (N := N) (j := M + 1) (J := J) (by omega) hJN i0
      (by push_cast at hJ; omega)
    have h4 := ft_two N (M + 2 * i0)
    rw [show M + 2 * ((i0 + 1 : ℕ) : ℤ) = M + 2 * i0 + 2 by push_cast; ring] at h1
    rw [show M + 1 + 2 * (i0 : ℤ) = M + 2 * i0 + 1 by ring] at h3
    have h5 : 0 ≤ 1 - rat N J := by
      have := one_sub_rat (N := N) hJ0
      have h2 : (0 : ℝ) ≤ J := by exact_mod_cast hJ0
      rw [this]; positivity
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) h5
    rw [h4]
    rw [show i0 + 1 + n = i0 + (n + 1) by ring, pow_succ (rat N J) i0] at h1
    unfold fp at h1 ⊢
    linarith

/-- Masses above `M` are at most the two masses at `M`. -/
theorem fm_le_fp_above (hM : 0 ≤ M) (i : ℕ) :
    fm N (M + 2 * i) ≤ fm N M ∧ fm N (M + 1 + 2 * i) ≤ fm N (M + 1) := by
  have h0 : ∀ j, M ≤ j → fm N (j + 2) ≤ fm N j := fun j hj => by
    have h1 := fm_step_le (N := N) hj
    have h2 := den_pos (N := N) hM
    have h3 : (0 : ℝ) ≤ M := by exact_mod_cast hM
    have h4 : ((N : ℝ) - M) * fm N j ≤ ((N : ℝ) + M + 2) * fm N j :=
      mul_le_mul_of_nonneg_right (by linarith) (fm_nonneg _ _)
    exact le_of_mul_le_mul_left (h1.trans h4) h2
  induction i with
  | zero => simp
  | succ i ih =>
    have a1 := h0 (M + 2 * i) (by omega)
    have a2 := h0 (M + 1 + 2 * i) (by omega)
    rw [show M + 2 * ((i + 1 : ℕ) : ℤ) = M + 2 * i + 2 by push_cast; ring,
      show M + 1 + 2 * ((i + 1 : ℕ) : ℤ) = M + 1 + 2 * i + 2 by push_cast; ring]
    exact ⟨a1.trans ih.1, a2.trans ih.2⟩

/-- Masses a little below `M`. -/
theorem fm_below (hM : 0 ≤ M) (hMN : M < N) (i : ℕ) (hi : 2 * (i : ℤ) ≤ M) (j : ℤ)
    (hj : j ≤ M + 1) (hj0 : M ≤ j) :
    rat N M ^ i * fm N (j - 2 * i) ≤ fp N M := by
  have hfp : fm N j ≤ fp N M := by
    have h1 := fm_nonneg N M
    have h2 := fm_nonneg N (M + 1)
    unfold fp
    rcases (by omega : j = M ∨ j = M + 1) with rfl | rfl <;> linarith
  induction i with
  | zero => simpa using hfp
  | succ i ih =>
    push_cast at hi
    refine le_trans ?_ (ih (by omega))
    have h1 := fm_ratio N (j - 2 * ((i + 1 : ℕ) : ℤ))
    rw [show j - 2 * ((i + 1 : ℕ) : ℤ) + 2 = j - 2 * i by push_cast; ring] at h1
    set y := j - 2 * ((i + 1 : ℕ) : ℤ) with hy
    have hyM : y ≤ M := by push_cast at hy; omega
    have hy0 : 0 ≤ y := by push_cast at hy; omega
    have h2 : rat N M ≤ rat N y := rat_anti hy0 hyM hMN.le
    have h3 : rat N y * fm N y = fm N (j - 2 * i) := by
      have := den_pos (N := N) hy0
      unfold rat
      rw [div_mul_eq_mul_div, div_eq_iff this.ne']; linarith
    have h4 := mul_le_mul_of_nonneg_right h2 (fm_nonneg N y)
    rw [h3] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (pow_nonneg (rat_nonneg hM hMN.le) i)
    rw [pow_succ]
    linarith

end

/-- The mass of an interval. -/
theorem ft_sub_le {N : ℕ} {a : ℤ} {C : ℝ} (H : ∀ j, a ≤ j → fm N j ≤ C) (g : ℕ) :
    ft N a - ft N (a + g) ≤ g * C := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h1 := H (a + g) (by omega)
    unfold fm at h1
    rw [show a + ((g + 1 : ℕ) : ℤ) = a + g + 1 by push_cast; ring]
    push_cast
    linarith

end StepBarriersAmericanPutExactRate1M
