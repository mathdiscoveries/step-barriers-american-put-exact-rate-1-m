/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Defs
public import StepBarriersAmericanPutExactRate1M.Bridge
public import StepBarriersAmericanPutExactRate1M.Gain
public import StepBarriersAmericanPutExactRate1M.FamilyTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The gain from stopping in the explicit family

Let `r = 1 - 1/R` and fix `0 < ε ≤ 1/2`. For all large `n` a stop with `h` steps left at depth `y`
in the explicit family gains between `(1 - ε) r h K` and `r h K` if `1 ≤ h ≤ n^6` and
`y ≥ (1 + ε) √(2 h n)`. It has no positive gain if `ε n³ ≤ h ≤ n^6` and `y ≤ (1 - ε) √(2 h n)`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

open Filter Topology

/-- The interest `1 - 1/R` per step in the explicit family. -/
noncomputable def rb (n : ℕ) : ℝ := 1 - (familyR n)⁻¹

/-- The payoff of the explicit family with `h` steps left at position `x`. -/
noncomputable def fd (n h : ℕ) (x : ℤ) : ℝ := gd (n ^ 6) (familyU n) (familyR n) (familyK n) h x

/-- The gain from stopping with `h` steps left at position `x` in the explicit family. -/
noncomputable def fg (n h : ℕ) (x : ℤ) : ℝ := fd n h x - ev (1 / 2) h (fd n 0) x

/-- The expected excess of the call in the family. -/
noncomputable def fc (n h : ℕ) (y : ℝ) : ℝ :=
  ev (1 / 2) h (fun z : ℤ => max (Real.exp (Real.exp (-(n : ℝ)) * (z - y)) - 1) 0) 0

theorem familyU_pos (n : ℕ) : 0 < familyU n := Real.exp_pos _

theorem familyR_ge (n : ℕ) : 1 + Real.exp (-(n : ℝ)) ^ 2 / 2 ≤ familyR n := by
  set t := Real.exp (-(n : ℝ)) with ht
  have h0 : 0 < t := Real.exp_pos _
  have h1 := Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ t / 2)
  have h2 : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
    have := Real.cosh_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring, Real.cosh_sq] at this
    rw [this]; ring
  have h3 := pow_le_pow_left₀ (by linarith) h1 2
  unfold familyR
  rw [← ht, h2]; linarith

theorem familyR_gt (n : ℕ) : 1 < familyR n := by
  have h1 := familyR_ge n
  have h2 : 0 < Real.exp (-(n : ℝ)) ^ 2 := by positivity
  linarith

theorem familyK_pos (n : ℕ) : 0 < familyK n := zpow_pos (familyU_pos n) _

theorem rb_le (n : ℕ) : rb n ≤ Real.exp (-(n : ℝ)) ^ 2 / 2 := by
  have h1 := Real.cosh_le_exp_half_sq (Real.exp (-(n : ℝ)))
  have h2 := inv_anti₀ (Real.cosh_pos _) h1
  rw [← Real.exp_neg] at h2
  have h3 := Real.add_one_le_exp (-(Real.exp (-(n : ℝ)) ^ 2 / 2))
  unfold rb familyR
  linarith

theorem rb_ge (n : ℕ) : Real.exp (-(n : ℝ)) ^ 2 / 3 ≤ rb n := by
  have h1 := familyR_ge n
  have h0 : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have h2 : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  set t := Real.exp (-(n : ℝ))
  have h3 : t ^ 2 ≤ 1 := pow_le_one₀ h0.le h2
  have h4 := inv_anti₀ (by positivity : 0 < 1 + t ^ 2 / 2) h1
  have h5 : (1 + t ^ 2 / 2)⁻¹ = 1 - t ^ 2 / (2 + t ^ 2) := by field_simp; ring
  have h6 : t ^ 2 / 3 ≤ t ^ 2 / (2 + t ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  unfold rb
  linarith

theorem rb_pos (n : ℕ) : 0 < rb n := lt_of_lt_of_le (by positivity) (rb_ge n)

theorem inv_familyR (n : ℕ) : (familyR n)⁻¹ = 1 - rb n := by unfold rb; ring

theorem rb_lt_one (n : ℕ) : rb n < 1 := by
  have : 0 < (familyR n)⁻¹ := inv_pos.mpr (by linarith [familyR_gt n])
  unfold rb; linarith

/-- The payoff in units of the strike. -/
theorem put_eq (n : ℕ) (x : ℤ) : max (familyK n - familyU n ^ (-x)) 0
    = familyK n * max (1 - Real.exp (-(Real.exp (-(n : ℝ)) * (x - (n : ℝ) ^ 4)))) 0 := by
  have h1 : familyU n ^ (-x)
      = familyK n * Real.exp (-(Real.exp (-(n : ℝ)) * (x - (n : ℝ) ^ 4))) := by
    have hz : ∀ m : ℤ, familyU n ^ m = Real.exp (Real.exp (-(n : ℝ)) * m) := fun m => by
      rw [familyU, ← Real.rpow_intCast, ← Real.exp_mul]
    rw [familyK, hz, hz, ← Real.exp_add]; congr 1; push_cast; ring
  rw [h1, mul_max_of_nonneg _ _ (familyK_pos n).le, mul_zero]
  congr 1; ring

theorem fd_nonneg (n h : ℕ) (x : ℤ) : 0 ≤ fd n h x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith [familyR_gt n]) _)) (le_max_right _ _)

/-- The gain identity of the family. -/
theorem fg_eq {n h : ℕ} (hh : h ≤ n ^ 6) {x : ℤ} (hx : (n : ℤ) ^ 4 < x) :
    fg n h x = familyK n * ((familyR n ^ (n ^ 6 - h))⁻¹
      * (1 - (familyR n ^ h)⁻¹ * (1 + fc n h (x - (n : ℝ) ^ 4)))) := by
  set t := Real.exp (-(n : ℝ)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  set y : ℝ := x - (n : ℝ) ^ 4 with hy
  have hy0 : 0 < y := by
    have : (((n : ℤ) ^ 4 : ℤ) : ℝ) < x := by exact_mod_cast hx
    push_cast at this; rw [hy]; linarith
  have hR0 : 0 < familyR n := by linarith [familyR_gt n]
  have e1 : ev (1 / 2) h (fd n 0) x = (familyR n ^ (n ^ 6))⁻¹ * (familyK n
      * (1 - Real.exp (-(t * y)) * familyR n ^ h + fc n h y)) := by
    have a1 : ∀ z : ℤ, fd n 0 (z + x) = (familyR n ^ (n ^ 6))⁻¹ * (familyK n
        * ((1 - Real.exp (-(t * y)) * Real.exp (-t * z))
          + max (Real.exp (t * ((-z : ℤ) - y)) - 1) 0)) := fun z => by
      rw [fd, gd, Nat.sub_zero, put_eq, ← ht]
      congr 2
      have b1 : Real.exp (-(t * (((z + x : ℤ) : ℝ) - (n : ℝ) ^ 4)))
          = Real.exp (-(t * y)) * Real.exp (-t * z) := by
        rw [← Real.exp_add]; congr 1; push_cast; rw [hy]; ring
      have b2 : Real.exp (t * ((-z : ℤ) - y)) = Real.exp (-(t * y)) * Real.exp (-t * z) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [b1, b2]
      set w := Real.exp (-(t * y)) * Real.exp (-t * z)
      rcases le_total w 1 with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have a2 := ev_shift (p := 1 / 2) (fd n 0) x h 0
    rw [zero_add] at a2
    rw [← a2, ev_congr a1, ev_smul, ev_smul, ev_add, ev_sub, ev_const, ev_smul, ev_exp]
    have a3 := ev_fair_neg (fun z : ℤ => max (Real.exp (t * ((z : ℝ) - y)) - 1) 0) h
    rw [a3]
    have a4 : (1 : ℝ) / 2 * Real.exp (-t) + (1 - 1 / 2) * Real.exp (- -t) = familyR n := by
      rw [familyR, ← ht, Real.cosh_eq, neg_neg]; ring
    rw [a4]
    simp only [Int.cast_zero, mul_zero, Real.exp_zero, one_mul]
    rfl
  have e2 : fd n h x = (familyR n ^ (n ^ 6 - h))⁻¹ * (familyK n * (1 - Real.exp (-(t * y)))) := by
    rw [fd, gd, put_eq, ← ht, ← hy, max_eq_left]
    have : Real.exp (-(t * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_pos ht0 hy0; linarith)
    linarith
  have e3 : familyR n ^ (n ^ 6) = familyR n ^ (n ^ 6 - h) * familyR n ^ h := by
    rw [← pow_add]; congr 1; omega
  rw [fg, e1, e2, e3]
  have h1 : familyR n ^ h ≠ 0 := (pow_pos hR0 h).ne'
  have h2 : familyR n ^ (n ^ 6 - h) ≠ 0 := (pow_pos hR0 _).ne'
  field_simp
  ring

theorem fc_nonneg (n h : ℕ) (y : ℝ) : 0 ≤ fc n h y :=
  ev_nonneg (by norm_num) (by norm_num) (fun _ => le_max_right _ _) _ _

/-- There is no positive gain out of the money. -/
theorem fg_nonpos {n h : ℕ} {x : ℤ} (hx : x ≤ (n : ℤ) ^ 4) : fg n h x ≤ 0 := by
  have h1 : fd n h x = 0 := by
    rw [fd, gd, put_eq, max_eq_right, mul_zero, mul_zero]
    have h2 : (x : ℝ) ≤ (((n : ℤ) ^ 4 : ℤ) : ℝ) := by exact_mod_cast hx
    push_cast at h2
    have h3 : 0 ≤ -(Real.exp (-(n : ℝ)) * (x - (n : ℝ) ^ 4)) := by
      have := mul_nonneg (Real.exp_pos (-(n : ℝ))).le (by linarith : 0 ≤ (n : ℝ) ^ 4 - x)
      linarith
    have h4 := Real.one_le_exp h3
    linarith
  have h2 := ev_nonneg (p := 1 / 2) (by norm_num) (by norm_num) (fd_nonneg n 0) h x
  rw [fg, h1]; linarith

theorem fg_zero (n : ℕ) (x : ℤ) : fg n 0 x = 0 := by rw [fg, ev_zero, sub_self]

/-- The gain is at most the interest on the strike. -/
theorem fg_le {n h : ℕ} (hh : h ≤ n ^ 6) (x : ℤ) : fg n h x ≤ familyK n * (rb n * h) := by
  have hK := familyK_pos n
  have hr := rb_pos n
  have h0 : 0 ≤ rb n * h := by positivity
  rcases le_or_gt x ((n : ℤ) ^ 4) with hx | hx
  · exact (fg_nonpos hx).trans (by positivity)
  · rw [fg_eq hh hx]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    have hR := familyR_gt n
    have h1 : (familyR n ^ (n ^ 6 - h))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR.le)
    have h2 : 0 ≤ (familyR n ^ (n ^ 6 - h))⁻¹ := by positivity
    have h3 : 1 - rb n * h ≤ (familyR n ^ h)⁻¹ := by
      rw [← inv_pow, inv_familyR]
      have := one_add_mul_le_pow (a := -rb n) (by linarith [rb_lt_one n]) h
      rw [← sub_eq_add_neg] at this
      linarith
    have h4 : (familyR n ^ h)⁻¹ ≤ (familyR n ^ h)⁻¹ * (1 + fc n h (x - (n : ℝ) ^ 4)) :=
      le_mul_of_one_le_right (by positivity) (by linarith [fc_nonneg n h (x - (n : ℝ) ^ 4)])
    exact (mul_le_mul_of_nonneg_left (by linarith : _ ≤ rb n * h) h2).trans
      (mul_le_of_le_one_left h0 h1)

/-! ## Asymptotic facts -/

theorem pow_mul_exp_small (j : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ j * Real.exp (-(b * n)) < c := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero j b hb).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h1.eventually (gt_mem_nhds hc)] with n hn
  simpa [Function.comp, Real.rpow_natCast, neg_mul] using hn

theorem eventually_ge_real (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)

/-- A lower bound for a moderate deviation of the fair walk. -/
theorem moderate_tail {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → ε * (n : ℝ) ^ 3 ≤ h →
      (n : ℝ) ^ 6 * Real.exp (-(n : ℝ)) ≤ ev (1 / 2) h (tl ((1 - ε) * √(2 * h * n) + 1)) 0 := by
  filter_upwards [pow_mul_exp_small 6 (by positivity : 0 < ε / 2) (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_ge_real (128 / ε ^ 2), eventually_ge_atTop 1] with n e1 e2 e3 h hh1 hh
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast e3
  have hn0 : (0 : ℝ) < n := by linarith
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  have hn128 : 128 ≤ ε ^ 2 * n := by rw [div_le_iff₀ (by positivity)] at e2; linarith
  have hεn : 128 ≤ ε * n := by
    have : ε ^ 2 * n ≤ ε * n := mul_le_mul_of_nonneg_right (by
      rw [sq]; exact mul_le_of_le_one_left hε.le (by linarith)) hn0.le
    linarith
  set b := 1 - ε / 2 with hb
  have hb0 : 0 < b := by linarith
  have hb1 : b ≤ 1 := by linarith
  set τ := b * √(2 * n / h) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have s1 : √(2 * (n : ℝ) / h) ^ 2 = 2 * n / h := Real.sq_sqrt (by positivity)
  have hτ2 : h * τ ^ 2 = 2 * b ^ 2 * n := by rw [hτ, mul_pow, s1]; field_simp
  have hδ : τ ^ 2 ≤ 2 / (ε * n ^ 2) := by
    have a1 : b ^ 2 ≤ 1 := pow_le_one₀ hb0.le hb1
    have a2 : h * τ ^ 2 ≤ 2 * n := by
      rw [hτ2]; have := mul_le_mul_of_nonneg_right a1 hn0.le; linarith
    rw [le_div_iff₀ (by positivity)]
    have a3 := mul_le_mul_of_nonneg_right hh (sq_nonneg τ)
    have a4 : τ ^ 2 * (ε * n ^ 2) * n ≤ 2 * n := by linarith
    exact le_of_mul_le_mul_right a4 hn0
  have hδ1 : τ ^ 2 ≤ ε / 2 ∧ n * τ ^ 2 ≤ 1 := by
    have a0 : 128 ≤ ε * n ^ 2 := by
      have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ ε * n)
      linarith
    have a1 : (2 : ℝ) / (ε * n ^ 2) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have b1 := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ ε ^ 2 * n)
      linarith
    refine ⟨hδ.trans a1, ?_⟩
    have a2 := mul_le_mul_of_nonneg_left hδ hn0.le
    refine a2.trans ?_
    rw [mul_div_assoc', div_le_one (by positivity)]
    have b1 := mul_le_mul_of_nonneg_right hεn hn0.le
    linarith
  set S := √(2 * h * (n : ℝ)) with hS
  have hhτ : h * τ = b * S := by
    have : (h : ℝ) * √(2 * n / h) = S := by
      rw [hS, ← Real.sqrt_sq hh0.le, ← Real.sqrt_mul (by positivity)]
      rw [Real.sqrt_sq hh0.le]; congr 1; field_simp
    rw [hτ, ← this]; ring
  set r := √(h : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr (by exact_mod_cast hh1)
  set c := √(2 * (n : ℝ)) with hc
  have hc2 : c ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hSrc : S = r * c := by
    rw [hS, hr, hc, ← Real.sqrt_mul hh0.le]; congr 1; ring
  have hcε : 16 ≤ ε * c := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hc2]; linarith
  have hτr : τ * r = b * c := by
    have : √(2 * (n : ℝ) / h) * r = c := by
      rw [hr, hc, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    rw [hτ, mul_assoc, this]
  have key := fair_tail_ge hτ0 h
  have t3 := tanh_le_self' hτ0
  have t4 : τ * (1 - τ ^ 2 / 2) ≤ Real.tanh τ := by
    have a1 := Real.self_le_sinh_iff.mpr hτ0
    have a2 := Real.cosh_le_exp_half_sq τ
    have a3 := Real.add_one_le_exp (-(τ ^ 2 / 2))
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos τ)]
    have a4 : (1 - τ ^ 2 / 2) * Real.cosh τ ≤ 1 := by
      have a5 : 0 ≤ 1 - τ ^ 2 / 2 := by linarith [hδ1.1]
      calc (1 - τ ^ 2 / 2) * Real.cosh τ
          ≤ Real.exp (-(τ ^ 2 / 2)) * Real.exp (τ ^ 2 / 2) :=
            mul_le_mul (by linarith) a2 (Real.cosh_pos τ).le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have a5 := mul_le_mul_of_nonneg_left a4 hτ0
    linarith
  -- the level
  have lev : (1 - ε) * S + 1 ≤ h * Real.tanh τ - 2 * r := by
    have a1 := mul_le_mul_of_nonneg_left t4 hh0.le
    have a2 : (h : ℝ) * (τ * (1 - τ ^ 2 / 2)) = b * S * (1 - τ ^ 2 / 2) := by
      rw [← hhτ]; ring
    have hS0 : 0 < S := by rw [hSrc]; positivity
    have a3 : b * S * (1 - τ ^ 2 / 2) ≥ b * S * (1 - ε / 4) :=
      mul_le_mul_of_nonneg_left (by linarith [hδ1.1]) (by positivity)
    have a4 : (1 - ε + ε / 4) * S ≤ b * S * (1 - ε / 4) := by
      have : 0 ≤ ε ^ 2 / 8 * S := by positivity
      rw [hb]; linarith
    have a5 : 3 * r ≤ ε / 4 * S := by
      have := mul_le_mul_of_nonneg_left hcε (by linarith : 0 ≤ r)
      rw [hSrc]; linarith
    linarith
  refine le_trans ?_ (key.trans (ev_mono (by norm_num) (by norm_num) (tl_antitone lev) h 0))
  -- the probability
  have c1 : Real.exp (τ ^ 2 / 2 - τ ^ 4 / 4) ≤ Real.cosh τ := by
    have a1 : 1 + τ ^ 2 / 2 ≤ Real.cosh τ := by
      have h1 := Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ τ / 2)
      have h2 : Real.cosh τ = 1 + 2 * Real.sinh (τ / 2) ^ 2 := by
        have := Real.cosh_two_mul (τ / 2)
        rw [show 2 * (τ / 2) = τ by ring, Real.cosh_sq] at this
        rw [this]; ring
      have h3 := pow_le_pow_left₀ (by linarith) h1 2
      rw [h2]; linarith
    refine le_trans ?_ a1
    have a2 : 0 < 1 + τ ^ 2 / 2 := by positivity
    rw [← Real.le_log_iff_exp_le a2]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos a2)
    have a3 : 1 - (1 + τ ^ 2 / 2)⁻¹ = τ ^ 2 / 2 / (1 + τ ^ 2 / 2) := by field_simp; ring
    rw [a3, le_div_iff₀ a2]
    have : 0 ≤ τ ^ 6 := by positivity
    linarith
  have c2 : Real.exp (-(n : ℝ) + ε * n / 2 - 1) ≤ Real.cosh τ ^ h
      * Real.exp (-(τ * (h * Real.tanh τ + 2 * r))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le c1 h) (Real.exp_pos _).le)
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have a1 : τ * (h * Real.tanh τ) ≤ h * τ ^ 2 := by
      have := mul_le_mul_of_nonneg_left t3 (mul_nonneg hh0.le hτ0)
      linarith
    have a2 : (h : ℝ) * (τ ^ 4 / 4) ≤ 1 / 2 := by
      have b1 : (h : ℝ) * (τ ^ 4 / 4) = b ^ 2 * (n * τ ^ 2) / 2 := by
        have : (h : ℝ) * (τ ^ 4 / 4) = h * τ ^ 2 * τ ^ 2 / 4 := by ring
        rw [this, hτ2]; ring
      have b2 : b ^ 2 * (n * τ ^ 2) ≤ 1 :=
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hb0.le hb1)).trans hδ1.2
      rw [b1]; linarith
    have a3 : τ * (2 * r) ≤ 2 * c := by
      have := mul_le_mul_of_nonneg_right hb1 hc0.le
      linarith
    have a4 : 2 * c ≤ ε * n / 4 := by
      have := mul_le_mul_of_nonneg_right hcε hc0.le
      have e : ε * c * c = ε * (2 * n) := by rw [← hc2]; ring
      linarith
    have a5 : b ^ 2 * n ≤ (1 - 3 * ε / 4) * n := by
      refine mul_le_mul_of_nonneg_right ?_ hn0.le
      have := mul_le_mul_of_nonneg_left hε1 hε.le
      rw [hb]; linarith
    have a6 : (h : ℝ) * (τ ^ 2 / 2 - τ ^ 4 / 4) = b ^ 2 * n - h * (τ ^ 4 / 4) := by
      rw [mul_sub, mul_div_assoc', hτ2]; ring
    have a7 : τ * (h * Real.tanh τ + 2 * r) = τ * (h * Real.tanh τ) + τ * (2 * r) := by ring
    rw [a6, a7]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c2 (by norm_num : (0 : ℝ) ≤ 3 / 4))
  have c3 : Real.exp (-(n : ℝ) + ε * n / 2 - 1)
      = Real.exp (-(n : ℝ)) * Real.exp (ε * n / 2) * Real.exp (-1) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
  have c4 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have c5 : (n : ℝ) ^ 6 ≤ 1 / 4 * Real.exp (ε * n / 2) := by
    have a1 := mul_le_mul_of_nonneg_right e1.le (Real.exp_pos (ε * n / 2)).le
    rw [mul_assoc, ← Real.exp_add, show -(ε / 2 * (n : ℝ)) + ε * n / 2 = 0 by ring,
      Real.exp_zero, mul_one] at a1
    exact a1
  rw [c3]
  have a1 := mul_le_mul_of_nonneg_left c4
    (mul_pos (Real.exp_pos (-(n : ℝ))) (Real.exp_pos (ε * n / 2))).le
  have a2 := mul_le_mul_of_nonneg_right c5 (Real.exp_pos (-(n : ℝ))).le
  linarith

/-- For large `n` and `ε n³ ≤ h ≤ n^6` there is no positive gain at depths of at most
`(1 - ε) √(2 h n)`. -/
theorem fg_nonpos_of_shallow {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h ≤ n ^ 6 → ε * (n : ℝ) ^ 3 ≤ h → ∀ x : ℤ,
      (x : ℝ) - (n : ℝ) ^ 4 ≤ (1 - ε) * √(2 * h * n) → fg n h x ≤ 0 := by
  filter_upwards [moderate_tail hε hε1, pow_mul_exp_small 6 one_pos one_pos,
    eventually_ge_atTop 1] with n e1 e2 e3 h hhN hh x hx
  rcases le_or_gt x ((n : ℤ) ^ 4) with hxM | hxM
  · exact fg_nonpos hxM
  have hn0 : (0 : ℝ) < n := by exact_mod_cast e3
  have hh1 : 1 ≤ h := by
    have : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast this
  rw [fg_eq hhN hxM]
  have hR := familyR_gt n
  set t := Real.exp (-(n : ℝ)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have hhr : (h : ℝ) ≤ (n : ℝ) ^ 6 := by exact_mod_cast hhN
  rw [one_mul, ← ht] at e2
  have hth : t * h ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hhr ht0.le
    linarith
  have a1 : t * h ≤ ev (1 / 2) h (tl ((x : ℝ) - (n : ℝ) ^ 4 + 1)) 0 := by
    have b1 := mul_le_mul_of_nonneg_left hhr ht0.le
    have b2 := e1 h hh1 hh
    have b3 := ev_mono (p := 1 / 2) (by norm_num) (by norm_num) (tl_antitone (by linarith :
      (x : ℝ) - (n : ℝ) ^ 4 + 1 ≤ (1 - ε) * √(2 * h * n) + 1)) h 0
    linarith
  have a2 : t * ev (1 / 2) h (tl ((x : ℝ) - (n : ℝ) ^ 4 + 1)) 0 ≤ fc n h (x - (n : ℝ) ^ 4) := by
    rw [← ev_smul]
    refine ev_mono (by norm_num) (by norm_num) (fun z => ?_) h 0
    rcases le_or_gt ((x : ℝ) - (n : ℝ) ^ 4 + 1) (z : ℝ) with hz | hz
    · rw [tl_of_le hz, mul_one]
      refine le_trans ?_ (le_max_left _ _)
      have b1 := Real.add_one_le_exp (t * (z - (x - (n : ℝ) ^ 4)))
      have b2 := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ (z : ℝ) - (x - (n : ℝ) ^ 4)) ht0.le
      linarith
    · rw [tl_of_lt hz, mul_zero]; exact le_max_right _ _
  have a3 : familyR n ^ h ≤ 1 + t * (t * h) := by
    have b1 : familyR n ^ h ≤ Real.exp (t ^ 2 * h / 2) := by
      refine (pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) h).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine b1.trans ?_
    set w := t ^ 2 * h / 2 with hw
    have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hw1 : w ≤ 1 / 2 := by
      have : t * (t * h) ≤ 1 * 1 := mul_le_mul ht1 hth (by positivity) one_pos.le
      rw [hw]; linarith
    have hw0 : 0 ≤ w := by positivity
    have b2 := Real.add_one_le_exp (-w)
    have b3 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
    have b4 := mul_le_mul_of_nonneg_left b2 (Real.exp_pos w).le
    have b5 : Real.exp w * (1 / 2) ≤ Real.exp w * (-w + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos w).le
    have b6 : Real.exp w ≤ 2 := by linarith
    have b7 := mul_le_mul_of_nonneg_right b6 hw0
    have b8 : 1 + t * (t * h) = 1 + 2 * w := by rw [hw]; ring
    rw [b8]; linarith
  have a4 := mul_le_mul_of_nonneg_left a1 ht0.le
  have a5 : 1 ≤ (familyR n ^ h)⁻¹ * (1 + fc n h (x - (n : ℝ) ^ 4)) := by
    have b1 : 0 < familyR n ^ h := by positivity
    rw [← div_eq_inv_mul, one_le_div b1]
    linarith
  refine mul_nonpos_of_nonneg_of_nonpos (familyK_pos n).le
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

/-- For large `n` and `1 ≤ h ≤ n^6` the gain at depths of at least `(1 + ε) √(2 h n)` is at least
`1 - ε` times the full interest `r h K`. -/
theorem fg_ge_of_deep {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h ≤ n ^ 6 → ∀ x : ℤ,
      (1 + ε) * √(2 * h * n) ≤ (x : ℝ) - (n : ℝ) ^ 4 →
      (1 - ε) * (familyK n * (rb n * h)) ≤ fg n h x := by
  filter_upwards [pow_mul_exp_small 6 one_pos (by positivity : 0 < ε / 4),
    pow_mul_exp_small 0 (by positivity : 0 < 2 * ε) (by positivity : 0 < ε / 24),
    eventually_ge_atTop 1] with n e1 e2 e3 h hh1 hhN x hx
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast e3
  have hh0 : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hhr : (h : ℝ) ≤ (n : ℝ) ^ 6 := by exact_mod_cast hhN
  set y : ℝ := x - (n : ℝ) ^ 4 with hy
  set S := √(2 * h * (n : ℝ)) with hS
  have hS2 : S ^ 2 = 2 * h * n := Real.sq_sqrt (by positivity)
  have hS1 : 1 ≤ S := by
    refine Real.one_le_sqrt.mpr ?_
    have := one_le_mul_of_one_le_of_one_le hh0 hn1
    linarith
  have hy1 : 1 ≤ y := by
    have := mul_nonneg hε.le (by linarith : 0 ≤ S)
    linarith
  have hxM : (n : ℤ) ^ 4 < x := by
    have : (((n : ℤ) ^ 4 : ℤ) : ℝ) < x := by push_cast; linarith
    exact_mod_cast this
  rw [fg_eq hhN hxM, ← hy]
  have hK := familyK_pos n
  have hr := rb_pos n
  have hrge := rb_ge n
  have hrle := rb_le n
  set t := Real.exp (-(n : ℝ)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [one_mul, ← ht] at e1
  have htN : t * h ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_left hhr ht0.le
    linarith
  -- the call
  have a1 : fc n h y ≤ 2 * t * ev (1 / 2) h (fun z : ℤ => max ((z : ℝ) - y) 0) 0 := by
    rw [← ev_smul]
    refine ev_mono_range (by norm_num) (by norm_num) h 0 fun z _ hz => ?_
    have hz' : (z : ℝ) ≤ h := by exact_mod_cast (by omega : z ≤ (h : ℤ))
    refine max_le ?_ (mul_nonneg (by positivity) (le_max_right _ _))
    rcases le_or_gt (z : ℝ) y with hzy | hzy
    · have : Real.exp (t * (z - y)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := mul_nonneg ht0.le (by linarith : 0 ≤ y - z); linarith)
      exact (by linarith : _ ≤ (0 : ℝ)).trans (mul_nonneg (by positivity) (le_max_right _ _))
    · rw [max_eq_left (by linarith)]
      set w := t * (z - y) with hw
      have hw0 : 0 ≤ w := mul_nonneg ht0.le (by linarith)
      have hw1 : w ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (z : ℝ) - y ≤ h) ht0.le
        linarith
      have b2 := Real.add_one_le_exp (-w)
      have b3 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
      have b4 := mul_le_mul_of_nonneg_left b2 (Real.exp_pos w).le
      have b5 : Real.exp w * (1 / 2) ≤ Real.exp w * (-w + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos w).le
      have b6 : Real.exp w ≤ 2 := by linarith
      have b7 := mul_le_mul_of_nonneg_right b6 hw0
      have b8 : 2 * t * (z - y) = 2 * w := by rw [hw]; ring
      rw [b8]; linarith
  have a2 := ev_excess_le (p := 1 / 2) (θ := y / h) (by positivity) le_rfl (by norm_num) h 0 y
  have a3 : (y / h)⁻¹ * Real.exp (y / h * (((0 : ℤ) : ℝ) + (2 * (1 / 2) - 1) * h - y)
      + (y / h) ^ 2 / 2 * h) ≤ h * (t * Real.exp (-(2 * ε * n))) := by
    have b1 : (y / h)⁻¹ ≤ h := by
      rw [inv_div, div_le_iff₀ (by linarith)]
      exact le_mul_of_one_le_right (by linarith) hy1
    refine mul_le_mul b1 ?_ (Real.exp_pos _).le (by linarith)
    rw [ht, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have b2 : y / h * (((0 : ℤ) : ℝ) + (2 * (1 / 2) - 1) * h - y) + (y / h) ^ 2 / 2 * h
        = -(y ^ 2 / (2 * h)) := by push_cast; field_simp; ring
    have b3 : (1 + 2 * ε) * n ≤ y ^ 2 / (2 * h) := by
      rw [le_div_iff₀ (by positivity)]
      have c1 := pow_le_pow_left₀ (by positivity) hx 2
      rw [mul_pow, hS2] at c1
      have c2 : 0 ≤ ε ^ 2 * (2 * h * n) := by positivity
      linarith
    rw [b2]; linarith
  have a4 : fc n h y ≤ ε / 4 * (rb n * h) := by
    rw [pow_zero, one_mul] at e2
    have b1 := mul_le_mul_of_nonneg_left (a2.trans a3) (by positivity : 0 ≤ 2 * t)
    have b2 := mul_le_mul_of_nonneg_left e2.le (by positivity : 0 ≤ 2 * t * (h * t))
    have b3 := mul_le_mul_of_nonneg_right hrge (by positivity : 0 ≤ ε / 4 * (h : ℝ))
    linarith
  -- the interest
  set w := rb n * h with hw
  have hw0 : 0 < w := by positivity
  have hrN : ∀ g : ℕ, g ≤ n ^ 6 → 1 - ε / 4 ≤ (familyR n ^ g)⁻¹ := fun g hg => by
    rw [← inv_pow, inv_familyR]
    have b1 := one_add_mul_le_pow (a := -rb n) (by linarith [rb_lt_one n]) g
    rw [← sub_eq_add_neg] at b1
    have b2 : (g : ℝ) ≤ (n : ℝ) ^ 6 := by exact_mod_cast hg
    have b3 : rb n ≤ t := by
      have := mul_le_mul_of_nonneg_left ht1 ht0.le
      rw [← sq] at this; linarith
    have b4 := mul_le_mul b3 b2 (Nat.cast_nonneg g) ht0.le
    linarith
  have hw1 : w ≤ ε / 4 := by
    have b3 : rb n ≤ t := by
      have := mul_le_mul_of_nonneg_left ht1 ht0.le
      rw [← sq] at this; linarith
    have := mul_le_mul_of_nonneg_right b3 (by linarith : (0 : ℝ) ≤ h)
    linarith
  have a5 : (familyR n ^ h)⁻¹ ≤ 1 - w + w * w := by
    have b1 : (familyR n ^ h)⁻¹ ≤ Real.exp (-w) := by
      rw [← inv_pow, inv_familyR]
      have := Real.add_one_le_exp (-rb n)
      refine (pow_le_pow_left₀ (by linarith [rb_lt_one n]) (by linarith) h).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; rw [hw]; ring
    have b2 : Real.exp (-w) ≤ (w + 1)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (Real.add_one_le_exp w)
    have b3 : (w + 1)⁻¹ ≤ 1 - w + w * w := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have : 0 ≤ w * w * w := by positivity
      linarith
    linarith
  have a6 : w * (1 - ε / 2) ≤ 1 - (familyR n ^ h)⁻¹ * (1 + fc n h y) := by
    have b1 : (familyR n ^ h)⁻¹ * fc n h y ≤ fc n h y :=
      mul_le_of_le_one_left (fc_nonneg _ _ _)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (familyR_gt n).le))
    have b2 := mul_le_mul_of_nonneg_left hw1 hw0.le
    linarith
  have a7 : (1 - ε / 4) * (w * (1 - ε / 2)) ≤ (familyR n ^ (n ^ 6 - h))⁻¹
      * (1 - (familyR n ^ h)⁻¹ * (1 + fc n h y)) :=
    mul_le_mul (hrN _ (by omega)) a6 (mul_nonneg hw0.le (by linarith))
      ((by linarith : (0 : ℝ) ≤ 1 - ε / 4).trans (hrN _ (by omega)))
  have a8 : (1 - ε) * w ≤ (1 - ε / 4) * (w * (1 - ε / 2)) := by
    have : 0 ≤ (ε / 4 + ε ^ 2 / 8) * w := by positivity
    linarith
  have a9 := mul_le_mul_of_nonneg_left (a8.trans a7) hK.le
  linarith

end StepBarriersAmericanPutExactRate1M
