/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Walk
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp

/-!
# Estimates for the walk

Second and fourth moments, Chebyshev bounds, exponential moments, a lower bound for tails by a
change of drift, and the log-concavity of tails.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

section
variable {p : ℝ}

theorem ev_congr {f g : ℤ → ℝ} (H : ∀ z, f z = g z) (h : ℕ) (x : ℤ) : ev p h f x = ev p h g x := by
  rw [funext H]

/-- The second moment about `a` after `h` steps from `x`. -/
theorem ev_sq (a : ℝ) (h : ℕ) (x : ℤ) :
    ev p h (fun z : ℤ => ((z : ℝ) - a) ^ 2) x
      = ((x : ℝ) + (2 * p - 1) * h - a) ^ 2 + h * (1 - (2 * p - 1) ^ 2) := by
  induction h generalizing x with
  | zero => simp [ev_zero]
  | succ h ih => rw [ev_succ, avg, ih, ih]; push_cast; ring

theorem ev_fair_four (h : ℕ) (x : ℤ) :
    ev (1 / 2) h (fun z : ℤ => (z : ℝ) ^ 4) x
      = (x : ℝ) ^ 4 + 6 * h * (x : ℝ) ^ 2 + 3 * (h : ℝ) ^ 2 - 2 * h := by
  induction h generalizing x with
  | zero => simp [ev_zero]
  | succ h ih => rw [ev_succ, avg, ih, ih]; push_cast; ring

theorem ev_sq_le (h : ℕ) (x : ℤ) :
    ev p h (fun z : ℤ => ((z : ℝ) - (x + (2 * p - 1) * h)) ^ 2) x ≤ h := by
  rw [ev_sq]
  have : (0 : ℝ) ≤ h * (2 * p - 1) ^ 2 := by positivity
  nlinarith

/-- Chebyshev's bound for the event of being high. -/
theorem cheb_lower (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ℕ) (x : ℤ) {j t : ℝ} (ht : 0 < t)
    (hj : j ≤ x + (2 * p - 1) * h - t) : 1 - h / t ^ 2 ≤ ev p h (tl j) x := by
  have e := ev_mono h0 h1 (f := fun z => 1 - (t ^ 2)⁻¹ * ((z : ℝ) - (x + (2 * p - 1) * h)) ^ 2)
    (g := tl j) (fun z => by
      rcases le_or_gt j z with hz | hz
      · rw [tl_of_le hz]
        have : 0 ≤ (t ^ 2)⁻¹ * ((z : ℝ) - (x + (2 * p - 1) * h)) ^ 2 := by positivity
        linarith
      · rw [tl_of_lt hz, sub_nonpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
        nlinarith) h x
  rw [ev_sub, ev_const, ev_smul] at e
  have := mul_le_mul_of_nonneg_left (ev_sq_le (p := p) h x) (inv_nonneg.mpr (sq_nonneg t))
  rw [div_eq_inv_mul]; linarith

/-- Chebyshev's bound for the tail. -/
theorem cheb_upper (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ℕ) (x : ℤ) {j t : ℝ} (ht : 0 < t)
    (hj : x + (2 * p - 1) * h + t ≤ j) : ev p h (tl j) x ≤ h / t ^ 2 := by
  have e := ev_mono h0 h1 (f := tl j)
    (g := fun z => (t ^ 2)⁻¹ * ((z : ℝ) - (x + (2 * p - 1) * h)) ^ 2) (fun z => by
      rcases le_or_gt j z with hz | hz
      · rw [tl_of_le hz, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
        nlinarith
      · rw [tl_of_lt hz]; positivity) h x
  rw [ev_smul] at e
  have := mul_le_mul_of_nonneg_left (ev_sq_le (p := p) h x) (inv_nonneg.mpr (sq_nonneg t))
  rw [div_eq_inv_mul]; linarith

theorem ev_fair_neg (f : ℤ → ℝ) (h : ℕ) :
    ev (1 / 2) h (fun z => f (-z)) 0 = ev (1 / 2) h f 0 := by
  have := ev_neg (p := 1 / 2) f h 0
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, neg_zero] at this

/-- A fair walk reaches half a standard deviation with probability at least `3/32`. -/
theorem fair_half_sd (h : ℕ) (hh : 1 ≤ h) : 3 / 32 ≤ ev (1 / 2) h (tl (√h / 2)) 0 := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hs : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (by linarith)
  have hs0 : 0 < √(h : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have e := ev_mono (p := 1 / 2) (by norm_num) (by norm_num) (f := fun z : ℤ => ((z : ℝ) - 0) ^ 2)
    (g := fun z : ℤ => h / 4 + ((8 * h : ℝ)⁻¹ * (z : ℝ) ^ 4
      + 2 * h * (tl (√h / 2) z + tl (√h / 2) (-z)))) (fun z => by
      have a1 : (0 : ℝ) ≤ (8 * h : ℝ)⁻¹ * (z : ℝ) ^ 4 := by positivity
      have a2 := tl_nonneg (√h / 2) z
      have a3 := tl_nonneg (√h / 2) (-z)
      have a4 : (z : ℝ) ^ 2 ≤ (8 * h : ℝ)⁻¹ * (z : ℝ) ^ 4 + 2 * h := by
        have : 0 ≤ (8 * h : ℝ)⁻¹ * ((z : ℝ) ^ 2 - 4 * h) ^ 2 := by positivity
        have e : (8 * h : ℝ)⁻¹ * ((z : ℝ) ^ 2 - 4 * h) ^ 2
            = (8 * h : ℝ)⁻¹ * (z : ℝ) ^ 4 + 2 * h - (z : ℝ) ^ 2 := by field_simp; ring
        linarith
      rw [sub_zero]
      rcases le_or_gt (√(h : ℝ) / 2) z with hz | hz
      · rw [tl_of_le hz]; nlinarith
      rcases le_or_gt (√(h : ℝ) / 2) (-z : ℤ) with hz' | hz'
      · rw [tl_of_le hz']; nlinarith
      · push_cast at hz'
        have : (z : ℝ) ^ 2 ≤ h / 4 := by nlinarith
        nlinarith) h 0
  rw [ev_sq, ev_add, ev_const, ev_add, ev_smul, ev_smul, ev_add, ev_fair_neg, ev_fair_four] at e
  have e2 : (8 * h : ℝ)⁻¹ * (((0 : ℤ) : ℝ) ^ 4 + 6 * h * ((0 : ℤ) : ℝ) ^ 2 + 3 * (h : ℝ) ^ 2 - 2 * h)
      ≤ 3 / 8 * h := by
    rw [← div_eq_inv_mul, div_le_iff₀ (by linarith)]; push_cast; nlinarith
  push_cast at e e2
  have e3 : (h : ℝ) * (3 / 8) ≤ h * (4 * ev (1 / 2) h (tl (√h / 2)) 0) := by linarith
  have := le_of_mul_le_mul_left e3 (by linarith)
  linarith

/-- The walk makes a quarter of its mean progress with probability at least `1/16`. -/
theorem sixteenth_le_ev (hp : 1 / 2 ≤ p) (h1 : p ≤ 1) (h : ℕ) (x : ℤ) :
    1 / 16 ≤ ev p h (tl (x + (2 * p - 1) * h / 4)) x := by
  have h0 : 0 ≤ p := by linarith
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [ev_zero, tl_of_le (by simp)]; norm_num
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set δ := 2 * p - 1 with hδ
  have hδ0 : 0 ≤ δ := by linarith
  rcases le_or_gt 4 (δ ^ 2 * h) with hc | hc
  · have hδ1 : 0 < δ := by
      rcases hδ0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hc; norm_num at hc
    have := cheb_lower h0 h1 h x (j := x + δ * h / 4) (t := 3 * δ * h / 4) (by positivity)
      (by rw [← hδ]; linarith)
    refine le_trans ?_ this
    have : (h : ℝ) / (3 * δ * h / 4) ^ 2 ≤ 4 / 9 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · have hs : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (by linarith)
    have a1 : δ * h ≤ 2 * √h := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith
    have a2 : ev p h (tl (x + δ * h / 4)) x = ev p h (tl (δ * h / 4)) 0 := by
      have := ev_tl_shift (p := p) h (x + δ * h / 4) 0 x
      rw [zero_add] at this
      rw [this]; congr 2; ring
    rw [a2]
    calc (1 : ℝ) / 16 ≤ 3 / 32 := by norm_num
      _ ≤ ev (1 / 2) h (tl (√h / 2)) 0 := fair_half_sd h hh
      _ ≤ ev (1 / 2) h (tl (δ * h / 4)) 0 :=
        ev_mono (by norm_num) (by norm_num) (tl_antitone (by linarith)) h 0
      _ ≤ _ := ev_mono_prob (by norm_num) hp h1 (tl_monotone _) h 0

/-! ## Exponential moments -/

theorem ev_exp (θ : ℝ) (h : ℕ) (x : ℤ) :
    ev p h (fun z : ℤ => Real.exp (θ * z)) x
      = Real.exp (θ * x) * (p * Real.exp θ + (1 - p) * Real.exp (-θ)) ^ h := by
  induction h generalizing x with
  | zero => simp [ev_zero]
  | succ h ih =>
    rw [ev_succ, avg, ih, ih, pow_succ]
    push_cast
    rw [show θ * ((x : ℝ) + 1) = θ * x + θ by ring, show θ * ((x : ℝ) - 1) = θ * x + -θ by ring,
      Real.exp_add, Real.exp_add]
    ring

theorem sinh_le_mul_cosh {θ : ℝ} (hθ : 0 ≤ θ) : Real.sinh θ ≤ θ * Real.cosh θ := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x :=
    fun x => by
      have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      refine this.congr_deriv ?_
      simp only [id]; ring
  have h := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.mpr (le_of_lt hx)))
    (Set.self_mem_Ici) hθ hθ
  simp only [Real.sinh_zero, zero_mul, sub_zero] at h
  linarith

theorem mgf_le {θ : ℝ} (hθ : 0 ≤ θ) (hp : 1 / 2 ≤ p) :
    p * Real.exp θ + (1 - p) * Real.exp (-θ) ≤ Real.exp (θ * (2 * p - 1) + θ ^ 2 / 2) := by
  have e1 : p * Real.exp θ + (1 - p) * Real.exp (-θ)
      = Real.cosh θ + (2 * p - 1) * Real.sinh θ := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hc := Real.cosh_pos θ
  have e2 := sinh_le_mul_cosh hθ
  rw [e1, Real.exp_add]
  have e3 := Real.add_one_le_exp (θ * (2 * p - 1))
  have e4 := Real.cosh_le_exp_half_sq θ
  calc Real.cosh θ + (2 * p - 1) * Real.sinh θ
      ≤ (θ * (2 * p - 1) + 1) * Real.cosh θ := by nlinarith
    _ ≤ _ := mul_le_mul e3 e4 hc.le (Real.exp_pos _).le

theorem ev_exp_le {θ : ℝ} (hθ : 0 ≤ θ) (hp : 1 / 2 ≤ p) (h1 : p ≤ 1) (h : ℕ) (x : ℤ) :
    ev p h (fun z : ℤ => Real.exp (θ * z)) x
      ≤ Real.exp (θ * x + (θ * (2 * p - 1) + θ ^ 2 / 2) * h) := by
  rw [ev_exp, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h0 : 0 ≤ p * Real.exp θ + (1 - p) * Real.exp (-θ) :=
    add_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)
      (mul_nonneg (by linarith) (Real.exp_pos _).le)
  refine (pow_le_pow_left₀ h0 (mgf_le hθ hp) h).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- The expected excess over a level. -/
theorem ev_excess_le {θ : ℝ} (hθ : 0 < θ) (hp : 1 / 2 ≤ p) (h1 : p ≤ 1) (h : ℕ) (x : ℤ) (y : ℝ) :
    ev p h (fun z : ℤ => max ((z : ℝ) - y) 0) x
      ≤ θ⁻¹ * Real.exp (θ * (x + (2 * p - 1) * h - y) + θ ^ 2 / 2 * h) := by
  have e := ev_mono (by linarith : 0 ≤ p) h1 (f := fun z : ℤ => max ((z : ℝ) - y) 0)
    (g := fun z : ℤ => θ⁻¹ * Real.exp (-(θ * y)) * Real.exp (θ * z)) (fun z => by
      have a1 := Real.add_one_le_exp (θ * (z - y))
      rw [mul_assoc, ← Real.exp_add, show -(θ * y) + θ * z = θ * (z - y) by ring,
        ← div_eq_inv_mul, le_div_iff₀ hθ]
      rcases le_total 0 ((z : ℝ) - y) with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h, zero_mul]; exact (Real.exp_pos _).le) h x
  rw [ev_smul] at e
  refine e.trans ((mul_le_mul_of_nonneg_left (ev_exp_le hθ.le hp h1 h x)
    (by positivity)).trans (le_of_eq ?_))
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ## A lower bound for tails -/

theorem ev_tilt {M p' τ : ℝ} (e1 : p * Real.exp τ = M * p')
    (e2 : (1 - p) * Real.exp (-τ) = M * (1 - p')) (f : ℤ → ℝ) (h : ℕ) (x : ℤ) :
    ev p h (fun z : ℤ => Real.exp (τ * z) * f z) x = Real.exp (τ * x) * M ^ h * ev p' h f x := by
  induction h generalizing x with
  | zero => simp [ev_zero]
  | succ h ih =>
    rw [ev_succ, ev_succ, avg, avg, ih, ih, pow_succ]
    push_cast
    rw [show τ * ((x : ℝ) + 1) = τ * x + τ by ring, show τ * ((x : ℝ) - 1) = τ * x + -τ by ring,
      Real.exp_add, Real.exp_add]
    linear_combination (Real.exp (τ * x) * M ^ h * ev p' h f (x + 1)) * e1
      + (Real.exp (τ * x) * M ^ h * ev p' h f (x - 1)) * e2

open Classical in
/-- The fair walk is at or above `h tanh τ - 2 √h` with at least the stated probability. -/
theorem fair_tail_ge {τ : ℝ} (hτ : 0 ≤ τ) (h : ℕ) :
    3 / 4 * (Real.cosh τ ^ h * Real.exp (-(τ * (h * Real.tanh τ + 2 * √h))))
      ≤ ev (1 / 2) h (tl (h * Real.tanh τ - 2 * √h)) 0 := by
  have hc := Real.cosh_pos τ
  set p' := Real.exp τ / (2 * Real.cosh τ) with hp'
  have hce : 2 * Real.cosh τ = Real.exp τ + Real.exp (-τ) := by rw [Real.cosh_eq]; ring
  have hp0 : 0 ≤ p' := by positivity
  have hp1 : p' ≤ 1 := by
    rw [hp', div_le_one (by positivity), hce]; linarith [Real.exp_pos (-τ)]
  have hd : 2 * p' - 1 = Real.tanh τ := by
    rw [hp', Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]; field_simp; linarith
  have e1 : 1 / 2 * Real.exp τ = Real.cosh τ * p' := by rw [hp']; field_simp
  have e2 : (1 - 1 / 2) * Real.exp (-τ) = Real.cosh τ * (1 - p') := by
    rw [mul_sub, ← e1]; linarith
  set b := h * Real.tanh τ + 2 * √h with hb
  let W : ℤ → ℝ := fun z => if |(z : ℝ) - h * Real.tanh τ| ≤ 2 * √h then 1 else 0
  have hW : ∀ z, 0 ≤ W z := fun z => by simp only [W]; split_ifs <;> norm_num
  -- the window has probability at least `3/4` for the walk with drift
  have w1 : 3 / 4 ≤ ev p' h W 0 := by
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp [ev_zero, W]; norm_num
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    have hs : √(h : ℝ) ^ 2 = h := Real.sq_sqrt hh'.le
    have hs0 : 0 < √(h : ℝ) := Real.sqrt_pos.mpr hh'
    have e := ev_mono hp0 hp1 (f := fun z => 1 - (4 * h : ℝ)⁻¹ *
        ((z : ℝ) - (((0 : ℤ) : ℝ) + (2 * p' - 1) * h)) ^ 2) (g := W) (fun z => by
      have a0 : 0 ≤ (4 * h : ℝ)⁻¹ * ((z : ℝ) - (((0 : ℤ) : ℝ) + (2 * p' - 1) * h)) ^ 2 := by
        positivity
      simp only [W]
      split_ifs with hz
      · linarith
      · rw [not_le] at hz
        rw [sub_nonpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul, hd]
        have := pow_le_pow_left₀ (by positivity) hz.le 2
        rw [sq_abs] at this
        push_cast
        rw [zero_add, mul_comm (Real.tanh τ)]
        nlinarith) h 0
    rw [ev_sub, ev_const, ev_smul] at e
    have := mul_le_mul_of_nonneg_left (ev_sq_le (p := p') h 0)
      (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * h))
    have e4 : (4 * h : ℝ)⁻¹ * h = 1 / 4 := by field_simp
    linarith
  have t := ev_tilt (p := 1 / 2) e1 e2 (fun z => Real.exp (-(τ * z)) * W z) h 0
  have t1 : ev (1 / 2) h (fun z => Real.exp (τ * z) * (Real.exp (-(τ * z)) * W z)) 0
      = ev (1 / 2) h W 0 := ev_congr (fun z => by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]) h 0
  rw [t1] at t
  have t2 : Real.exp (-(τ * b)) * ev p' h W 0 ≤ ev p' h (fun z => Real.exp (-(τ * z)) * W z) 0 := by
    rw [← ev_smul]
    refine ev_mono hp0 hp1 (fun z => ?_) h 0
    simp only [W]
    split_ifs with hz
    · have := (abs_le.mp hz).2
      rw [mul_one, mul_one]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hτ))
    · simp
  have t3 : ev (1 / 2) h W 0 ≤ ev (1 / 2) h (tl (h * Real.tanh τ - 2 * √h)) 0 :=
    ev_mono (by norm_num) (by norm_num) (fun z => by
      simp only [W]
      split_ifs with hz
      · rw [tl_of_le (by linarith [(abs_le.mp hz).1])]
      · exact tl_nonneg _ _) h 0
  refine le_trans ?_ t3
  rw [t]
  have c1 : 0 < Real.cosh τ ^ h := pow_pos hc h
  have t4 := mul_le_mul_of_nonneg_left w1 (Real.exp_pos (-(τ * b))).le
  have t5 := mul_le_mul_of_nonneg_left (t4.trans t2) c1.le
  push_cast
  rw [mul_zero, Real.exp_zero, one_mul]
  linarith

/-! ## Log-concavity of tails -/

theorem ev_tl_succ (h : ℕ) (j : ℤ) :
    ev p (h + 1) (tl j) 0 = p * ev p h (tl ((j - 1 : ℤ) : ℝ)) 0
      + (1 - p) * ev p h (tl ((j + 1 : ℤ) : ℝ)) 0 := by
  have a := ev_tl_shift (p := p) h j 0 1
  have b := ev_tl_shift (p := p) h j 0 (-1)
  rw [ev_succ, avg, a, show (0 : ℤ) - 1 = 0 + -1 by ring, b]
  push_cast; ring_nf

/-- Tails at levels of one parity form a log-concave sequence. -/
theorem tail_logconcave (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ℕ) (a : ℤ) (k : ℕ) :
    ev p h (tl ((a - 2 : ℤ) : ℝ)) 0 * ev p h (tl ((a + 2 * k + 2 : ℤ) : ℝ)) 0
      ≤ ev p h (tl (a : ℝ)) 0 * ev p h (tl ((a + 2 * k : ℤ) : ℝ)) 0 := by
  induction h generalizing a k with
  | zero =>
    simp only [ev_zero]
    rcases le_or_gt (a + 2 * k + 2) 0 with hz | hz
    · rw [tl_of_le (j := (a : ℝ)) (by exact_mod_cast (by omega : a ≤ 0)),
        tl_of_le (j := ((a + 2 * k : ℤ) : ℝ)) (by exact_mod_cast (by omega : a + 2 * k ≤ 0))]
      exact mul_le_mul (tl_le_one _ _) (tl_le_one _ _) (tl_nonneg _ _) zero_le_one
    · rw [tl_of_lt (j := ((a + 2 * k + 2 : ℤ) : ℝ)) (by exact_mod_cast hz), mul_zero]
      exact mul_nonneg (tl_nonneg _ _) (tl_nonneg _ _)
  | succ h ih =>
    have hq : 0 ≤ 1 - p := by linarith
    set s : ℤ → ℝ := fun j => ev p h (tl (j : ℝ)) 0 with hs
    have ih' : ∀ (a : ℤ) (k : ℕ), s (a - 2) * s (a + 2 * k + 2) ≤ s a * s (a + 2 * k) := ih
    simp only [ev_tl_succ]
    change (p * s (a - 2 - 1) + (1 - p) * s (a - 2 + 1))
        * (p * s (a + 2 * k + 2 - 1) + (1 - p) * s (a + 2 * k + 2 + 1))
      ≤ (p * s (a - 1) + (1 - p) * s (a + 1))
        * (p * s (a + 2 * k - 1) + (1 - p) * s (a + 2 * k + 1))
    have c1 := ih' (a - 1) k
    have c2 := ih' (a + 1) k
    have c3 : s (a - 3) * s (a + 2 * k + 3) ≤ s (a + 1) * s (a + 2 * k - 1) := by
      cases k with
      | zero =>
        have := ih' (a - 1) 1
        rw [show a - 1 - 2 = a - 3 by ring,
          show a - 1 + 2 * ((1 : ℕ) : ℤ) + 2 = a + 3 by push_cast; ring,
          show a - 1 + 2 * ((1 : ℕ) : ℤ) = a + 1 by push_cast; ring] at this
        rw [show a + 2 * ((0 : ℕ) : ℤ) + 3 = a + 3 by simp,
          show a + 2 * ((0 : ℕ) : ℤ) - 1 = a - 1 by simp]
        linarith
      | succ k =>
        have d1 := ih' (a - 1) (k + 2)
        have d2 := ih' (a + 1) k
        push_cast at d1 d2 ⊢
        rw [show a - 1 - 2 = a - 3 by ring, show a - 1 + 2 * (k + 2) + 2 = a + 2 * (k + 1) + 3 by ring,
          show a - 1 + 2 * ((k : ℤ) + 2) = a + 1 + 2 * k + 2 by ring] at d1
        rw [show a + 1 - 2 = a - 1 by ring] at d2
        rw [show a + 2 * ((k : ℤ) + 1) - 1 = a + 1 + 2 * k by ring]
        exact d1.trans d2
    rw [show a - 1 - 2 = a - 3 by ring, show a - 1 + 2 * k + 2 = a + 2 * k + 1 by ring,
      show a - 1 + 2 * k = a + 2 * k - 1 by ring] at c1
    rw [show a + 1 - 2 = a - 1 by ring, show a + 1 + 2 * k + 2 = a + 2 * k + 3 by ring,
      show a + 1 + 2 * k = a + 2 * k + 1 by ring] at c2
    rw [show a - 2 - 1 = a - 3 by ring, show a - 2 + 1 = a - 1 by ring,
      show a + 2 * k + 2 - 1 = a + 2 * k + 1 by ring, show a + 2 * k + 2 + 1 = a + 2 * k + 3 by ring]
    have f1 := mul_le_mul_of_nonneg_left c1 (mul_nonneg h0 h0)
    have f2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg hq hq)
    have f3 := mul_le_mul_of_nonneg_left c3 (mul_nonneg h0 hq)
    linarith

theorem tail_logconcave_iter (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ℕ) (n : ℕ) (a : ℤ) (k : ℕ) :
    ev p h (tl ((a - 2 * n : ℤ) : ℝ)) 0 * ev p h (tl ((a + 2 * k + 2 * n : ℤ) : ℝ)) 0
      ≤ ev p h (tl (a : ℝ)) 0 * ev p h (tl ((a + 2 * k : ℤ) : ℝ)) 0 := by
  induction n generalizing a k with
  | zero => simp
  | succ n ih =>
    have e1 := ih (a - 2) (k + 2)
    have e2 := tail_logconcave h0 h1 h a k
    push_cast at e1 e2 ⊢
    refine le_trans (le_of_eq ?_) (e1.trans (le_of_eq_of_le ?_ e2))
    · ring_nf
    · ring_nf

/-- If the tail falls by the factor `8` over the distance `2 D`, it falls geometrically. -/
theorem tail_geometric (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ℕ) (c : ℤ) (D : ℕ)
    (hc : 0 < ev p h (tl (c : ℝ)) 0)
    (hD : ev p h (tl ((c + 2 * D : ℤ) : ℝ)) 0 ≤ ev p h (tl (c : ℝ)) 0 / 8) (i : ℕ) :
    ev p h (tl ((c + 2 * D * i : ℤ) : ℝ)) 0 ≤ ev p h (tl (c : ℝ)) 0 * (1 / 8) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    cases i with
    | zero => simpa [div_eq_mul_inv] using hD
    | succ i =>
      have e := tail_logconcave_iter h0 h1 h D (c + 2 * D) (D * i)
      rw [show c + 2 * D - 2 * D = c by ring,
        show c + 2 * (D : ℤ) + 2 * ((D * i : ℕ) : ℤ) + 2 * D = c + 2 * D * ((i + 1 + 1 : ℕ) : ℤ) by
          push_cast; ring,
        show c + 2 * (D : ℤ) + 2 * ((D * i : ℕ) : ℤ) = c + 2 * D * ((i + 1 : ℕ) : ℤ) by
          push_cast; ring] at e
      have e2 := mul_le_mul hD ih (ev_tl_nonneg h0 h1 h _ 0) (by positivity)
      rw [pow_succ]
      refine le_of_mul_le_mul_left (e.trans (e2.trans (le_of_eq ?_))) hc
      ring

end

end StepBarriersAmericanPutExactRate1M
