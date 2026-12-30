/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Gain
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Lower bounds for the value of early exercise

The value of early exercise is at least the expected gain of any rule. Two rules are used: stop at
a fixed date if the position lies in a window, and stop at the first visit to a level while enough
steps are left.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-- The gain from stopping now over waiting to the last date. -/
noncomputable def gain (s l k : ℝ) (h : ℕ) (x : ℤ) : ℝ := wf s l k x - ev (pst s l) h (wf s l k) x

/-- The value of early exercise with `N` steps left at position `0`. -/
noncomputable def prem (s l k : ℝ) (N : ℕ) : ℝ := vf s l k N 0 - ev (pst s l) N (wf s l k) 0

section
variable {s l k : ℝ}

theorem run_gain_le (D : ℕ → ℤ → Prop) (N : ℕ) :
    run (pst s l) D (gain s l k) N 0 ≤ prem s l k N := by
  have h1 := run_sub_ev (p := pst s l) D (fun _ => wf s l k) N 0
  have h2 := run_le_snell (pst_pos s l).le (pst_lt_one s l).le D (fun _ => wf s l k) N 0
  unfold prem
  refine le_trans (le_of_eq h1.symm) ?_
  linarith

theorem prem_nonneg (N : ℕ) : 0 ≤ prem s l k N :=
  sub_nonneg.mpr (ev_le_snell (pst_pos s l).le (pst_lt_one s l).le (fun _ => wf s l k) N 0)

theorem gain_zero (x : ℤ) : gain s l k 0 x = 0 := sub_self _

/-- Stopping at a fixed date in a window. -/
theorem window_le_prem {g0 : ℝ} (hg : 0 ≤ g0) {t n : ℕ} (ht : 1 ≤ t) {z1 z2 : ℤ} (hz : z1 ≤ z2)
    (H : ∀ x : ℤ, z1 ≤ x → x < z2 → g0 ≤ gain s l k t x) :
    g0 * (ev (pst s l) n (tl (z1 : ℝ)) 0 - ev (pst s l) n (tl (z2 : ℝ)) 0)
      ≤ prem s l k (n + t) := by
  classical
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  set D : ℕ → ℤ → Prop := fun h x => h = t ∧ z1 ≤ x ∧ x < z2 with hD
  refine le_trans ?_ (run_gain_le D (n + t))
  rw [← ev_sub, ← ev_smul]
  have key : ∀ n x, ev (pst s l) n (fun z => g0 * (tl (z1 : ℝ) z - tl (z2 : ℝ) z)) x
      ≤ run (pst s l) D (gain s l k) (n + t) x := by
    intro n
    induction n with
    | zero =>
      intro x
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [ev_zero, Nat.zero_add]
      by_cases hx : z1 ≤ x ∧ x < z2
      · rw [run_stop _ (⟨rfl, hx⟩ : D (t' + 1) x), tl_of_le (by exact_mod_cast hx.1),
          tl_of_lt (by exact_mod_cast hx.2), sub_zero, mul_one]
        exact H x hx.1 hx.2
      · have e : tl (z1 : ℝ) x - tl (z2 : ℝ) x = 0 := by
          rcases lt_or_ge x z1 with h1 | h1
          · rw [tl_of_lt (by exact_mod_cast h1), tl_of_lt (by exact_mod_cast h1.trans_le hz),
              sub_self]
          · have h2 : z2 ≤ x := by by_contra h; exact hx ⟨h1, not_le.mp h⟩
            rw [tl_of_le (by exact_mod_cast h1), tl_of_le (by exact_mod_cast h2), sub_self]
        rw [e, mul_zero]
        exact run_nonneg hp0 hp1 (fun x => (gain_zero x).ge)
          (fun h x hh => by rw [hh.1]; exact hg.trans (H x hh.2.1 hh.2.2)) _ x
    | succ n ih =>
      intro x
      rw [show n + 1 + t = (n + t) + 1 by omega, ev_succ,
        run_go _ (fun h : D (n + t + 1) x => by have := h.1; omega)]
      exact avg_mono hp0 hp1 (ih _) (ih _)
  exact key n 0

/-- For `d ≥ 1`, the probability that the walk is at or above the level `j` at some date with at
least `d` steps left. For `d = 0` the value is `1`, because the reward at the last date is then also
`1`. -/
noncomputable def hit (s l : ℝ) (j : ℤ) (d h : ℕ) (x : ℤ) : ℝ :=
  run (pst s l) (fun _ x => j ≤ x) (fun h _ => if d ≤ h then 1 else 0) h x

/-- **The hitting lemma.** From `x ≤ j`, ending at or above `J` requires an early visit to `j`
or an unlikely late climb from `j` to a position at least `J`. -/
theorem tail_le_hit {j : ℤ} {J : ℝ} (hj : (j : ℝ) < J) {d : ℕ} (hd : 1 ≤ d)
    (H : ∀ h < d, ev (pst s l) h (tl J) j ≤ 1 / 64) (hp : 1 / 2 ≤ pst s l) (h : ℕ) {x : ℤ}
    (hx : x ≤ j) :
    ev (pst s l) h (tl J) x ≤ hit s l j d h x + 1 / 32 * ev (pst s l) h (tl (j : ℝ)) x := by
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  induction h generalizing x with
  | zero =>
    have : (x : ℝ) ≤ j := by exact_mod_cast hx
    rw [ev_zero, tl_of_lt (by linarith), hit, run_zero, ite_eq_right (by omega), zero_add]
    exact mul_nonneg (by norm_num) (tl_nonneg _ _)
  | succ h ih =>
    rcases hx.eq_or_lt with rfl | hx
    · rw [hit, run_stop _ le_rfl]
      have h1 := half_le_ev hp hp1 (h + 1) x
      split_ifs with hc
      · have := ev_tl_le_one hp0 hp1 (h + 1) J x
        linarith
      · have := H (h + 1) (by omega)
        linarith
    · rw [hit, run_go _ (by omega), ev_succ, ev_succ, ← avg_smul, ← avg_add]
      exact avg_mono hp0 hp1 (ih (by omega)) (ih (by omega))

/-- The probability that the level `j` is reached with at least `d` steps left is at most twice the
probability that the walk is at or above `j` with exactly `d` steps left. -/
theorem hit_le_two_mul (hp : 1 / 2 ≤ pst s l) (j : ℤ) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : ℤ) :
    hit s l j d (n + d) x ≤ 2 * ev (pst s l) n (tl (j : ℝ)) x := by
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  induction n generalizing x with
  | zero =>
    rw [ev_zero, Nat.zero_add]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    by_cases hx : j ≤ x
    · rw [hit, run_stop _ hx, tl_of_le (by exact_mod_cast hx)]; split_ifs <;> norm_num
    · rw [hit, run_go _ hx, tl_of_lt (by exact_mod_cast not_le.mp hx), mul_zero]
      have h0 : ∀ z, run (pst s l) (fun _ x => j ≤ x)
          (fun h _ => if d' + 1 ≤ h then (1 : ℝ) else 0) d' z ≤ 0 := fun z => by
        refine (run_mono hp0 hp1 (g' := fun _ _ => 0) (fun x => by rw [ite_eq_right (by omega)]) d'
          (fun h x hh _ => by rw [ite_eq_right (by omega)]) d' le_rfl z).trans ?_
        have := run_le_ev hp0 hp1 (D := fun _ x => j ≤ x) (g := fun _ _ => (0 : ℝ))
          (f := fun _ => 0) (fun _ => le_rfl) (fun h x _ => by rw [ev_const]) d' z
        rwa [ev_const] at this
      exact (avg_mono hp0 hp1 (g := fun _ => 0) (h0 _) (h0 _)).trans (avg_const 0 x).le
  | succ n ih =>
    rw [show n + 1 + d = (n + d) + 1 by omega]
    by_cases hx : j ≤ x
    · rw [hit, run_stop _ hx, ite_eq_left (by omega)]
      have h1 := half_le_ev hp hp1 (n + 1) x
      have h2 := ev_mono hp0 hp1 (tl_antitone (by exact_mod_cast hx : (j : ℝ) ≤ x)) (n + 1) x
      linarith
    · rw [hit, run_go _ hx, ev_succ, ← avg_smul]
      exact avg_mono hp0 hp1 (ih _) (ih _)

/-- Stopping at the first visit to a level while at least `d` steps are left. -/
theorem hit_le_prem {g0 : ℝ} (hg : 0 ≤ g0) {j : ℤ} {d : ℕ} (hd : 1 ≤ d)
    (H : ∀ h, d ≤ h → g0 ≤ gain s l k h j) (N : ℕ) (hj : 0 ≤ j) :
    g0 * hit s l j d N 0 ≤ prem s l k N := by
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  set D : ℕ → ℤ → Prop := fun h x => x = j ∧ d ≤ h with hD
  refine le_trans ?_ (run_gain_le D N)
  have hnn : ∀ h x, 0 ≤ run (pst s l) D (gain s l k) h x :=
    run_nonneg hp0 hp1 (fun x => (gain_zero x).ge)
      (fun h x hh => by rw [hh.1]; exact hg.trans (H _ hh.2))
  have key : ∀ h x, x ≤ j → g0 * hit s l j d h x ≤ run (pst s l) D (gain s l k) h x := by
    intro h
    induction h with
    | zero =>
      intro x _
      rw [hit, run_zero, ite_eq_right (by omega), mul_zero]; exact hnn 0 x
    | succ h ih =>
      intro x hx
      rcases hx.eq_or_lt with rfl | hx
      · rw [hit, run_stop _ le_rfl]
        split_ifs with hc
        · rw [run_stop _ (⟨rfl, hc⟩ : D (h + 1) x), mul_one]; exact H _ hc
        · rw [mul_zero]; exact hnn _ x
      · rw [hit, run_go _ (by omega), run_go _ (fun hh : D (h + 1) x => by have := hh.1; omega),
          ← avg_smul]
        exact avg_mono hp0 hp1 (ih _ (by omega)) (ih _ (by omega))
  exact key N 0 hj

/-! ## The gain far from the last date -/

theorem one_sub_exp_concave (hs : 0 < s) {y v : ℝ} (hy : 0 < y) (hv : y ≤ v) :
    (1 - Real.exp (-(s * v))) * y ≤ v * (1 - Real.exp (-(s * y))) := by
  have hv0 : 0 < v := by linarith
  have h1 := convexOn_exp.2 (Set.mem_univ (-(s * v))) (Set.mem_univ (0 : ℝ))
    (by positivity : 0 ≤ y / v) (sub_nonneg.mpr ((div_le_one hv0).mpr hv)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h1
  have e : y / v * -(s * v) = -(s * y) := by field_simp
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hv0.le
  have h3 : v * (y / v * Real.exp (-(s * v)) + (1 - y / v)) = y * Real.exp (-(s * v)) + (v - y) := by
    field_simp
  rw [h3] at h2
  linarith

/-- Comparison of the payoff with its value at a depth of about `1 / l`. -/
theorem wf_le_level (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1 / 10) {j : ℤ} (hj : k + 1 / l ≤ j)
    (hj1 : (j : ℝ) < k + 1 / l + 1) (z : ℤ) :
    wf s l k z ≤ 4 * wf s l k j ∧ ((j : ℝ) + 8 / l ≤ z → wf s l k z ≤ wf s l k j / 4) := by
  have hl0 : 0 < 1 / l := by positivity
  set y : ℝ := j - k with hy
  have hy0 : 1 / l ≤ y := by linarith
  have hyp : 0 < y := by linarith
  have hely : 1 ≤ l * y := by
    have := mul_le_mul_of_nonneg_left hy0 hl.le
    rwa [mul_one_div_cancel hl.ne'] at this
  have hely1 : l * y ≤ 11 / 10 := by
    have h1 : y ≤ 1 / l + 1 := by linarith
    have := mul_le_mul_of_nonneg_left h1 hl.le
    rw [mul_add, mul_one_div_cancel hl.ne'] at this
    linarith
  have hE : ∀ v : ℝ, 0 ≤ v → max (1 - Real.exp (-(s * v))) 0 = 1 - Real.exp (-(s * v)) := fun v hv =>
    max_eq_left (by
      have : Real.exp (-(s * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := mul_nonneg hs.le hv; linarith)
      linarith)
  have hw : wf s l k j = Real.exp (-(l * y)) * (1 - Real.exp (-(s * y))) := by
    rw [wf, ← hy, hE y hyp.le]
  have hw0 : 0 ≤ wf s l k j := wf_nonneg j
  have hq0 : 0 ≤ 1 - Real.exp (-(s * y)) := by
    have := hE y hyp.le
    rw [← this]; exact le_max_right _ _
  rcases le_or_gt (z : ℝ) j with hz | hz
  · refine ⟨?_, fun h => ?_⟩
    · rcases le_or_gt (z : ℝ) k with hzk | hzk
      · rw [wf_of_le hs hzk]; linarith
      · have h1 : wf s l k z ≤ 1 - Real.exp (-(s * y)) := by
          rw [wf, hE _ (by linarith)]
          have a1 : Real.exp (-(l * (z - k))) ≤ 1 := Real.exp_le_one_iff.mpr (by
            have := mul_nonneg hl.le (by linarith : 0 ≤ (z : ℝ) - k); linarith)
          have a2 : Real.exp (-(s * y)) ≤ Real.exp (-(s * (z - k))) :=
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hs.le))
          have a3 : 0 ≤ 1 - Real.exp (-(s * (z - k))) := by
            rw [← hE _ (by linarith)]; exact le_max_right _ _
          exact (mul_le_of_le_one_left a3 a1).trans (by linarith)
        have h2 : (1 : ℝ) / 4 ≤ Real.exp (-(l * y)) := by
          refine le_trans ?_ (Real.exp_le_exp.mpr (by linarith : -(11 / 10 : ℝ) ≤ -(l * y)))
          rw [Real.exp_neg, one_div]
          refine inv_anti₀ (Real.exp_pos _) ?_
          have h3 : Real.exp (11 / 10) = Real.exp 1 * Real.exp (1 / 10) := by
            rw [← Real.exp_add]; norm_num
          have h4 : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by rw [← Real.exp_add]; simp
          have h5 := Real.add_one_le_exp (-(1 / 10 : ℝ))
          have h6 := Real.exp_pos (1 / 10 : ℝ)
          have h7 := Real.exp_one_lt_d9
          have h8 : Real.exp (1 / 10) ≤ 10 / 9 := by
            have := mul_le_mul_of_nonneg_left h5 h6.le
            linarith
          rw [h3]
          calc Real.exp 1 * Real.exp (1 / 10) ≤ 2.7182818286 * (10 / 9) :=
                mul_le_mul h7.le h8 h6.le (by norm_num)
            _ ≤ 4 := by norm_num
        have h3 := mul_le_mul_of_nonneg_right h2 hq0
        rw [hw]; linarith
    · have : 0 < 8 / l := by positivity
      linarith
  · have hv : y ≤ z - k := by linarith
    set v : ℝ := z - k with hvdef
    set q := l * (v - y) with hq
    have hqq : 0 ≤ q := mul_nonneg hl.le (by linarith)
    have h1 : wf s l k z ≤ wf s l k j * ((1 + q) * Real.exp (-q)) := by
      have a1 := one_sub_exp_concave hs hyp hv
      have a2 : v ≤ y * (1 + q) := by
        have := mul_le_mul_of_nonneg_right hely (by linarith : 0 ≤ v - y)
        rw [hq]; linarith
      have a3 : 1 - Real.exp (-(s * v)) ≤ (1 + q) * (1 - Real.exp (-(s * y))) := by
        refine le_of_mul_le_mul_right ?_ hyp
        have := mul_le_mul_of_nonneg_right a2 hq0
        linarith
      have a4 : Real.exp (-(l * v)) = Real.exp (-(l * y)) * Real.exp (-q) := by
        rw [← Real.exp_add]; congr 1; rw [hq]; ring
      rw [hw, wf, ← hvdef, hE v (by linarith), a4]
      have := mul_le_mul_of_nonneg_left a3
        (mul_pos (Real.exp_pos (-(l * y))) (Real.exp_pos (-q))).le
      linarith
    have h2 : (1 + q) * Real.exp (-q) ≤ 1 := by
      have := Real.add_one_le_exp q
      have e : Real.exp q * Real.exp (-q) = 1 := by rw [← Real.exp_add]; simp
      have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-q)).le
      linarith
    refine ⟨?_, fun h => ?_⟩
    · have := mul_le_mul_of_nonneg_left h2 hw0
      linarith
    · have h8 : 8 ≤ q := by
        have := mul_le_mul_of_nonneg_left (by linarith : 8 / l ≤ v - y) hl.le
        rwa [mul_div_cancel₀ _ hl.ne'] at this
      have h3 : (1 + q) * Real.exp (-q) ≤ 1 / 4 := by
        have a1 := Real.quadratic_le_exp_of_nonneg hqq
        have e : Real.exp q * Real.exp (-q) = 1 := by rw [← Real.exp_add]; simp
        have a2 : 4 * (1 + q) ≤ Real.exp q := by
          have := mul_le_mul_of_nonneg_right h8 hqq
          rw [← sq] at this
          linarith
        have := mul_le_mul_of_nonneg_right a2 (Real.exp_pos (-q)).le
        linarith
      have := mul_le_mul_of_nonneg_left h3 hw0
      linarith

/-- This lower bound replaces the bound `W_h ≥ M / 10` in Section 6 of the written proof. It is a
different bound, in terms of `a / (l δ)`, and the bound with `M` is not proved. -/
theorem gain_far (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1 / 10) {j : ℤ} (hj : k + 1 / l ≤ j)
    (hj1 : (j : ℝ) < k + 1 / l + 1) {h : ℕ} (hh : 64 ≤ l * dl s l * h) :
    rate s l / (l * dl s l) / 24 ≤ gain s l k h j := by
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  have hd := dl_pos hs hl
  have hd3 := third_le_dl hs hl (by linarith)
  have hl0 : 0 < 1 / l := by positivity
  set w := wf s l k j with hw
  have hw0 : 0 ≤ w := wf_nonneg j
  have hh0 : (0 : ℝ) < h := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hl hd).le (not_lt.mp hc)
    linarith
  have hdh : 64 / l ≤ dl s l * h := by rw [div_le_iff₀ hl]; linarith
  -- the walk moves far to the right
  have h1 : 1 - 3 / 49 ≤ ev (pst s l) h (tl ((j : ℝ) + 8 / l)) j := by
    have e8 : 8 / l = 64 / l / 8 := by ring
    have hT : 0 < 7 / 8 * (dl s l * h) := by positivity
    have c := cheb_lower hp0 hp1 h j (j := (j : ℝ) + 8 / l) hT (by
      have : (2 * pst s l - 1) * (h : ℝ) = dl s l * h := rfl
      rw [this]; linarith)
    refine le_trans ?_ c
    have : (h : ℝ) / (7 / 8 * (dl s l * h)) ^ 2 ≤ 3 / 49 := by
      rw [div_le_iff₀ (by positivity)]
      have a1 : 64 / 3 ≤ dl s l * dl s l * h := by
        have b1 := mul_le_mul_of_nonneg_right hd3 (mul_pos hd hh0).le
        have : l / 3 * (dl s l * h) = l * dl s l * h / 3 := by ring
        linarith
      have a2 := mul_le_mul_of_nonneg_right a1 hh0.le
      have e : 3 / 49 * (7 / 8 * (dl s l * h)) ^ 2 = 3 / 64 * (dl s l * dl s l * h * h) := by ring
      rw [e]; linarith
    linarith
  have h2 : ev (pst s l) h (wf s l k) j ≤ w / 2 := by
    have a1 : ∀ z : ℤ, wf s l k z ≤ (w / 4 + 4 * w) - 4 * w * tl ((j : ℝ) + 8 / l) z := fun z => by
      obtain ⟨b1, b2⟩ := wf_le_level hs hl hl1 hj hj1 z
      rcases le_or_gt ((j : ℝ) + 8 / l) z with hz | hz
      · rw [tl_of_le hz]; have := b2 hz; linarith
      · rw [tl_of_lt hz]; linarith
    have a2 := ev_mono hp0 hp1 a1 h j
    rw [ev_sub, ev_const, ev_smul] at a2
    have a3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 4 * w)
    linarith
  have h3 : 1 / 4 * (1 - Real.exp (-(s / l))) ≤ w := by
    -- compare with the bound at the level itself
    have hy0 : 1 / l ≤ (j : ℝ) - k := by linarith
    have b1 : Real.exp (-(s * (j - k))) ≤ Real.exp (-(s / l)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have := mul_le_mul_of_nonneg_left hy0 hs.le
      rwa [mul_one_div] at this
    have b2 : (1 : ℝ) / 4 ≤ Real.exp (-(l * (j - k))) := by
      have c1 : l * ((j : ℝ) - k) ≤ 11 / 10 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) - k ≤ 1 / l + 1) hl.le
        rw [mul_add, mul_one_div_cancel hl.ne'] at this
        linarith
      have c2 : Real.exp (11 / 10) ≤ 4 := by
        have h3 : Real.exp (11 / 10) = Real.exp 1 * Real.exp (1 / 10) := by
          rw [← Real.exp_add]; norm_num
        have h4 : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by rw [← Real.exp_add]; simp
        have h5 := Real.add_one_le_exp (-(1 / 10 : ℝ))
        have h6 := Real.exp_pos (1 / 10 : ℝ)
        have h8 : Real.exp (1 / 10) ≤ 10 / 9 := by
          have := mul_le_mul_of_nonneg_left h5 h6.le
          linarith
        rw [h3]
        calc Real.exp 1 * Real.exp (1 / 10) ≤ 2.7182818286 * (10 / 9) :=
              mul_le_mul Real.exp_one_lt_d9.le h8 h6.le (by norm_num)
          _ ≤ 4 := by norm_num
      refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg c1))
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) c2
    have b3 : 0 ≤ 1 - Real.exp (-(s / l)) := by
      have : Real.exp (-(s / l)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := div_pos hs hl; linarith)
      linarith
    rw [hw, wf]
    exact mul_le_mul b2 ((by linarith : _ ≤ 1 - Real.exp (-(s * (j - k)))).trans (le_max_left _ _))
      b3 (Real.exp_pos _).le
  have h4 := rate_div_le hs hl (by linarith : l ≤ 1)
  unfold gain
  linarith

end

end StepBarriersAmericanPutExactRate1M
