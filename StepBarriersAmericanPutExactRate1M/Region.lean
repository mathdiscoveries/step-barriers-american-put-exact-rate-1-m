/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Bridge
public import StepBarriersAmericanPutExactRate1M.Estimates
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Int.LeastGreatest

/-!
# The exercise region and the loss of a rule with levels

After the change of probability the best rule stops when the depth walk is at or above a level
`B h` that is monotone in the number `h` of remaining steps. A rule with levels `β h ≥ B h` loses
only at positions between the two levels. Let `c h ≥ 0` be a cost that is nondecreasing in `h` and
meets the conditions of `loss_le_two_mul`. Then the loss is at most twice the expected cost at the
first visit to the exercise region.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-- The interest lost per step, `1 - 1/R`, in terms of `s = log u` and `l`. -/
noncomputable def rate (s l : ℝ) : ℝ :=
  (Real.exp s - 1) * (Real.exp l - 1) / (1 + Real.exp (s + l))

section
variable {s l : ℝ}

theorem pst_pos (s l : ℝ) : 0 < pst s l := by unfold pst; positivity

theorem pst_lt_one (s l : ℝ) : pst s l < 1 := by
  unfold pst; rw [div_lt_one (by positivity)]; linarith

theorem half_lt_pst (hs : 0 < s) (hl : 0 < l) : 1 / 2 < pst s l := by
  unfold pst
  have := Real.add_one_lt_exp (by linarith : s + l ≠ 0)
  rw [lt_div_iff₀ (by positivity)]; linarith

theorem one_sub_pst (s l : ℝ) : 1 - pst s l = 1 / (1 + Real.exp (s + l)) := by
  unfold pst; field_simp; ring

theorem pst_sum (s l : ℝ) :
    pst s l * Real.exp (-l) + (1 - pst s l) * Real.exp l = 1 - rate s l := by
  rw [one_sub_pst, pst, rate, Real.exp_add, Real.exp_neg]; field_simp; ring_nf

theorem pst_sum' (s l : ℝ) :
    pst s l * Real.exp (-l) * Real.exp (-s) + (1 - pst s l) * Real.exp l * Real.exp s = 1 := by
  rw [one_sub_pst, pst, Real.exp_add, Real.exp_neg, Real.exp_neg]; field_simp

theorem rate_pos (hs : 0 < s) (hl : 0 < l) : 0 < rate s l := by
  have h1 := Real.add_one_lt_exp hs.ne'
  have h2 := Real.add_one_lt_exp hl.ne'
  unfold rate
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

theorem rate_lt_one (s l : ℝ) : rate s l < 1 := by
  have := pst_sum s l
  have h1 : 0 < pst s l * Real.exp (-l) := mul_pos (pst_pos s l) (Real.exp_pos _)
  have h2 : 0 < (1 - pst s l) * Real.exp l :=
    mul_pos (by linarith [pst_lt_one s l]) (Real.exp_pos _)
  linarith

end

section
variable (s l k : ℝ)

/-- The best value when `h` steps remain, after the change of probability. -/
noncomputable abbrev vf (h : ℕ) (x : ℤ) : ℝ := snell (pst s l) (fun _ => wf s l k) h x

/-- The best value in units of the original probability. -/
noncomputable def vt (h : ℕ) (x : ℤ) : ℝ := Real.exp (l * (x - k)) * vf s l k h x

/-- The payoff in units of the original probability. -/
noncomputable def gf (x : ℤ) : ℝ := max (1 - Real.exp (-(s * (x - k)))) 0

variable {s l k}

theorem wf_nonneg (x : ℤ) : 0 ≤ wf s l k x := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

theorem exp_mul_wf (x : ℤ) : Real.exp (l * (x - k)) * wf s l k x = gf s k x := by
  rw [wf, gf, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem exp_mul_avg (f : ℤ → ℝ) (x : ℤ) :
    Real.exp (l * (x - k)) * avg (pst s l) f x
      = pst s l * Real.exp (-l) * (Real.exp (l * ((x + 1 : ℤ) - k)) * f (x + 1))
        + (1 - pst s l) * Real.exp l * (Real.exp (l * ((x - 1 : ℤ) - k)) * f (x - 1)) := by
  push_cast
  rw [show l * ((x : ℝ) + 1 - k) = l * (x - k) + l by ring,
    show l * ((x : ℝ) - 1 - k) = l * (x - k) + -l by ring, Real.exp_add, Real.exp_add, avg]
  have : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(Real.exp (l * (x - k)) * (pst s l * f (x + 1)
    + (1 - pst s l) * f (x - 1)))) * this

theorem vt_succ (h : ℕ) (x : ℤ) :
    vt s l k (h + 1) x = max (gf s k x) (pst s l * Real.exp (-l) * vt s l k h (x + 1)
      + (1 - pst s l) * Real.exp l * vt s l k h (x - 1)) := by
  rw [vt, vf, snell, mul_max_of_nonneg _ _ (Real.exp_pos _).le, exp_mul_wf, exp_mul_avg]
  rfl

theorem gf_lip (hs : 0 < s) (x : ℤ) :
    gf s k x ≤ gf s k (x + 1) ∧ gf s k (x + 1) - gf s k x
      ≤ Real.exp (-(s * (x - k))) - Real.exp (-(s * ((x + 1 : ℤ) - k))) := by
  have h : Real.exp (-(s * ((x + 1 : ℤ) - k))) ≤ Real.exp (-(s * (x - k))) := by
    refine Real.exp_le_exp.mpr ?_; push_cast; nlinarith
  unfold gf
  constructor
  · exact max_le_max (by linarith) le_rfl
  · rcases le_total (1 - Real.exp (-(s * ((x + 1 : ℤ) - k)))) 0 with h1 | h1
    · rw [max_eq_right h1]
      have := le_max_right (1 - Real.exp (-(s * (x - k)))) 0
      linarith
    · rw [max_eq_left h1]
      have := le_max_left (1 - Real.exp (-(s * (x - k)))) 0
      linarith

/-- The value is monotone in the depth and `1`-Lipschitz in the price. -/
theorem vt_lip (hs : 0 < s) (h : ℕ) (x : ℤ) :
    vt s l k h x ≤ vt s l k h (x + 1) ∧ vt s l k h (x + 1) - vt s l k h x
      ≤ Real.exp (-(s * (x - k))) - Real.exp (-(s * ((x + 1 : ℤ) - k))) := by
  induction h generalizing x with
  | zero =>
    have e : ∀ x, vt s l k 0 x = gf s k x := fun x => exp_mul_wf x
    rw [e, e]; exact gf_lip hs x
  | succ h ih =>
    have hA : 0 ≤ pst s l * Real.exp (-l) := (mul_pos (pst_pos s l) (Real.exp_pos _)).le
    have hB : 0 ≤ (1 - pst s l) * Real.exp l :=
      (mul_pos (by linarith [pst_lt_one s l]) (Real.exp_pos _)).le
    obtain ⟨g1, g2⟩ := gf_lip (k := k) hs x
    obtain ⟨a1, a2⟩ := ih (x + 1)
    obtain ⟨b1, b2⟩ := ih (x - 1)
    rw [show x - 1 + 1 = x + 1 - 1 by ring] at b1 b2
    rw [vt_succ, vt_succ]
    set A := pst s l * Real.exp (-l)
    set B := (1 - pst s l) * Real.exp l
    have m1 : A * vt s l k h (x + 1) + B * vt s l k h (x - 1)
        ≤ A * vt s l k h (x + 1 + 1) + B * vt s l k h (x + 1 - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left a1 hA) (mul_le_mul_of_nonneg_left b1 hB)
    refine ⟨max_le_max g1 m1, ?_⟩
    have hAB : A * Real.exp (-s) + B * Real.exp s = 1 := pst_sum' s l
    have q1 : ∀ y : ℝ, Real.exp (-(s * (y + 1 - k))) = Real.exp (-(s * (y - k))) * Real.exp (-s) :=
      fun y => by rw [← Real.exp_add]; congr 1; ring
    have q2 : ∀ y : ℝ, Real.exp (-(s * (y - 1 - k))) = Real.exp (-(s * (y - k))) * Real.exp s :=
      fun y => by rw [← Real.exp_add]; congr 1; ring
    have m2 : A * vt s l k h (x + 1 + 1) + B * vt s l k h (x + 1 - 1)
        - (A * vt s l k h (x + 1) + B * vt s l k h (x - 1))
        ≤ Real.exp (-(s * (x - k))) - Real.exp (-(s * ((x + 1 : ℤ) - k))) := by
      have c1 := mul_le_mul_of_nonneg_left a2 hA
      have c2 := mul_le_mul_of_nonneg_left b2 hB
      push_cast at c1 c2 ⊢
      rw [q1 (x + 1), q1 x] at c1
      rw [show (x : ℝ) + 1 - 1 - k = x - k by ring, q2 x] at c2
      rw [q1 x]
      have : A * (Real.exp (-(s * (x - k))) * Real.exp (-s)
            - Real.exp (-(s * (x - k))) * Real.exp (-s) * Real.exp (-s))
          + B * (Real.exp (-(s * (x - k))) * Real.exp s - Real.exp (-(s * (x - k))))
          = Real.exp (-(s * (x - k))) - Real.exp (-(s * (x - k))) * Real.exp (-s) := by
        have e0 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
        linear_combination (Real.exp (-(s * (x - k))) * (1 - Real.exp (-s))) * hAB
          + (Real.exp (-(s * (x - k))) * B) * e0
      linarith
    have := le_max_left (gf s k x) (A * vt s l k h (x + 1) + B * vt s l k h (x - 1))
    have := le_max_right (gf s k x) (A * vt s l k h (x + 1) + B * vt s l k h (x - 1))
    rcases max_cases (gf s k (x + 1))
      (A * vt s l k h (x + 1 + 1) + B * vt s l k h (x + 1 - 1)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    · rw [h1]; linarith

/-- The position `x` is in the money, and stopping there is optimal when `h + 1` steps remain. -/
def InRegion (s l k : ℝ) (h : ℕ) (x : ℤ) : Prop :=
  k < (x : ℝ) ∧ avg (pst s l) (vf s l k h) x ≤ wf s l k x

theorem inRegion_succ (hs : 0 < s) {h : ℕ} {x : ℤ} (H : InRegion s l k h x) :
    InRegion s l k h (x + 1) := by
  obtain ⟨h1, h2⟩ := H
  have h1' : k < ((x + 1 : ℤ) : ℝ) := by push_cast; linarith
  refine ⟨h1', ?_⟩
  have pe : ∀ x : ℤ, avg (pst s l) (vf s l k h) x ≤ wf s l k x ↔
      pst s l * Real.exp (-l) * vt s l k h (x + 1) + (1 - pst s l) * Real.exp l * vt s l k h (x - 1)
        ≤ gf s k x := fun x => by
    rw [← exp_mul_wf (l := l), ← mul_le_mul_iff_right₀ (Real.exp_pos (l * (x - k))), exp_mul_avg]
    rfl
  rw [pe] at h2 ⊢
  -- compare with the increments of the payoff
  have hgx : ∀ x : ℤ, k < (x : ℝ) → gf s k x = 1 - Real.exp (-(s * (x - k))) := fun x hx => by
    refine max_eq_left ?_
    have : Real.exp (-(s * (x - k))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  rw [hgx x h1] at h2
  rw [hgx _ h1']
  have hA : 0 ≤ pst s l * Real.exp (-l) := (mul_pos (pst_pos s l) (Real.exp_pos _)).le
  have hB : 0 ≤ (1 - pst s l) * Real.exp l :=
    (mul_pos (by linarith [pst_lt_one s l]) (Real.exp_pos _)).le
  have a2 := (vt_lip (l := l) (k := k) hs h (x + 1)).2
  have b2 := (vt_lip (l := l) (k := k) hs h (x - 1)).2
  rw [show x - 1 + 1 = x + 1 - 1 by ring] at b2
  set A := pst s l * Real.exp (-l)
  set B := (1 - pst s l) * Real.exp l
  have hAB : A * Real.exp (-s) + B * Real.exp s = 1 := pst_sum' s l
  have q1 : ∀ y : ℝ, Real.exp (-(s * (y + 1 - k))) = Real.exp (-(s * (y - k))) * Real.exp (-s) :=
    fun y => by rw [← Real.exp_add]; congr 1; ring
  have q2 : ∀ y : ℝ, Real.exp (-(s * (y - 1 - k))) = Real.exp (-(s * (y - k))) * Real.exp s :=
    fun y => by rw [← Real.exp_add]; congr 1; ring
  have c1 := mul_le_mul_of_nonneg_left a2 hA
  have c2 := mul_le_mul_of_nonneg_left b2 hB
  push_cast at c1 c2 ⊢
  rw [q1 (x + 1), q1 x] at c1
  rw [show (x : ℝ) + 1 - 1 - k = x - k by ring, q2 x] at c2
  rw [q1 x]
  have : A * (Real.exp (-(s * (x - k))) * Real.exp (-s)
        - Real.exp (-(s * (x - k))) * Real.exp (-s) * Real.exp (-s))
      + B * (Real.exp (-(s * (x - k))) * Real.exp s - Real.exp (-(s * (x - k))))
      = Real.exp (-(s * (x - k))) - Real.exp (-(s * (x - k))) * Real.exp (-s) := by
    have e0 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (Real.exp (-(s * (x - k))) * (1 - Real.exp (-s))) * hAB
      + (Real.exp (-(s * (x - k))) * B) * e0
  linarith

theorem vf_mono (h : ℕ) (x : ℤ) : vf s l k h x ≤ vf s l k (h + 1) x := by
  induction h generalizing x with
  | zero => exact le_max_left _ _
  | succ h ih =>
    exact max_le_max le_rfl (avg_mono (pst_pos s l).le (pst_lt_one s l).le (ih _) (ih _))

theorem inRegion_mono {h : ℕ} {x : ℤ} (H : InRegion s l k (h + 1) x) : InRegion s l k h x :=
  ⟨H.1, (avg_mono (pst_pos s l).le (pst_lt_one s l).le (vf_mono _ _) (vf_mono _ _)).trans H.2⟩

/-- In the exercise region the payoff is at least the value of waiting to the end. -/
theorem ev_le_of_inRegion {h : ℕ} {x : ℤ} (H : InRegion s l k h x) :
    ev (pst s l) (h + 1) (wf s l k) x ≤ wf s l k x :=
  (avg_mono (pst_pos s l).le (pst_lt_one s l).le
    (ev_le_snell (pst_pos s l).le (pst_lt_one s l).le (fun _ => wf s l k) h _)
    (ev_le_snell (pst_pos s l).le (pst_lt_one s l).le (fun _ => wf s l k) h _)).trans H.2

/-- In the money, stopping now is better by at most `rate s l` than waiting one step and then acting
optimally. -/
theorem wf_sub_avg_le (hs : 0 < s) (hl : 0 < l) (h : ℕ) {x : ℤ} (hx : k < (x : ℝ)) :
    wf s l k x - avg (pst s l) (vf s l k h) x ≤ rate s l := by
  have hp0 := (pst_pos s l).le
  have hp1 := (pst_lt_one s l).le
  have h1 : avg (pst s l) (wf s l k) x ≤ avg (pst s l) (vf s l k h) x :=
    avg_mono hp0 hp1 (le_snell (fun _ => wf s l k) h _) (le_snell (fun _ => wf s l k) h _)
  have h2 : Real.exp (l * (x - k)) * (wf s l k x - avg (pst s l) (wf s l k) x) ≤ rate s l := by
    rw [mul_sub, exp_mul_wf, exp_mul_avg, exp_mul_wf, exp_mul_wf]
    have hA : 0 ≤ pst s l * Real.exp (-l) := (mul_pos (pst_pos s l) (Real.exp_pos _)).le
    have hB : 0 ≤ (1 - pst s l) * Real.exp l :=
      (mul_pos (by linarith [pst_lt_one s l]) (Real.exp_pos _)).le
    have e1 := pst_sum s l
    have e2 := pst_sum' s l
    set A := pst s l * Real.exp (-l)
    set B := (1 - pst s l) * Real.exp l
    have g0 : gf s k x = 1 - Real.exp (-(s * (x - k))) := by
      refine max_eq_left ?_
      have : Real.exp (-(s * (x - k))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have g1 : 1 - Real.exp (-(s * (x - k))) * Real.exp (-s) ≤ gf s k (x + 1) := by
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [← Real.exp_add]; push_cast; congr 2; ring
    have g2 : 1 - Real.exp (-(s * (x - k))) * Real.exp s ≤ gf s k (x - 1) := by
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [← Real.exp_add]; push_cast; congr 2; ring
    have g3 := mul_le_mul_of_nonneg_left g1 hA
    have g4 := mul_le_mul_of_nonneg_left g2 hB
    rw [g0]
    have : A * (1 - Real.exp (-(s * (x - k))) * Real.exp (-s))
        + B * (1 - Real.exp (-(s * (x - k))) * Real.exp s)
        = (1 - rate s l) - Real.exp (-(s * (x - k))) := by
      linear_combination e1 - Real.exp (-(s * (x - k))) * e2
    linarith
  have h3 : 1 ≤ Real.exp (l * (x - k)) := Real.one_le_exp (mul_nonneg hl.le (by linarith))
  have h4 := (rate_pos hs hl).le
  rcases le_total (wf s l k x - avg (pst s l) (wf s l k) x) 0 with h5 | h5
  · linarith
  · nlinarith

/-- Beyond depth `1 / l` the payoff decreases. -/
theorem wf_succ_le (hs : 0 < s) (hl : 0 < l) {x : ℤ} (hx : k + 1 / l ≤ (x : ℝ)) :
    wf s l k (x + 1) ≤ wf s l k x := by
  have hy0 : 0 < 1 / l := by positivity
  have hy : 1 / l ≤ x - k := by linarith
  have e1 : max (1 - Real.exp (-(s * (x - k)))) 0 = 1 - Real.exp (-(s * (x - k))) := by
    refine max_eq_left ?_
    have : Real.exp (-(s * (x - k))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have e2 : max (1 - Real.exp (-(s * ((x + 1 : ℤ) - k)))) 0
      = 1 - Real.exp (-(s * (x - k))) * Real.exp (-s) := by
    rw [← Real.exp_add]
    push_cast
    rw [show -(s * (x + 1 - k)) = -(s * (x - k)) + -s by ring]
    refine max_eq_left ?_
    have : Real.exp (-(s * (x - k)) + -s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  rw [wf, wf, e1, e2]
  push_cast
  rw [show -(l * ((x : ℝ) + 1 - k)) = -(l * (x - k)) + -l by ring, Real.exp_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  -- `e^(-s y) (1 - e^(-(l+s))) ≤ 1 - e^(-l)`
  set E := Real.exp (-(s * (x - k)))
  have hE : E ≤ Real.exp (-(s / l)) := Real.exp_le_exp.mpr (by
    have : s / l ≤ s * (x - k) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hy hs.le
    linarith)
  have hsl : 0 < Real.exp (-l) := Real.exp_pos _
  have hl1 : Real.exp (-l) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  -- concavity in the form `1 - e^(-(l+s)) ≤ (1 + s/l) (1 - e^(-l))`
  have c1 : 1 - Real.exp (-l) * Real.exp (-s) ≤ (1 + s / l) * (1 - Real.exp (-l)) := by
    have d1 := Real.add_one_le_exp (-s)
    have d2 : l * Real.exp (-l) ≤ 1 - Real.exp (-l) := by
      have := Real.add_one_le_exp l
      have e : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have d3 : s * Real.exp (-l) ≤ s / l * (1 - Real.exp (-l)) := by
      have := mul_le_mul_of_nonneg_left d2 (div_pos hs hl).le
      have e : s / l * (l * Real.exp (-l)) = s * Real.exp (-l) := by field_simp
      linarith
    nlinarith
  have c2 : (1 + s / l) * Real.exp (-(s / l)) ≤ 1 := by
    have := Real.add_one_le_exp (s / l)
    have e : Real.exp (s / l) * Real.exp (-(s / l)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(s / l))]
  have hE0 : 0 < E := Real.exp_pos _
  have c3 : E * (1 - Real.exp (-l) * Real.exp (-s)) ≤ 1 - Real.exp (-l) := by
    have f1 := mul_le_mul_of_nonneg_left c1 hE0.le
    have f2 : 0 ≤ (1 + s / l) * (1 - Real.exp (-l)) :=
      mul_nonneg (by have := div_pos hs hl; linarith) (by linarith)
    have f3 := mul_le_mul_of_nonneg_right hE f2
    have f4 := mul_le_mul_of_nonneg_right c2 (by linarith : 0 ≤ 1 - Real.exp (-l))
    nlinarith
  linarith

/-- Some position not deeper than `2 + 1 / l` is in the exercise region at every date. -/
theorem exists_always_inRegion (hs : 0 < s) (hl : 0 < l) :
    ∃ z : ℤ, (z : ℝ) < k + 2 + 1 / l ∧ ∀ h, InRegion s l k h z := by
  have hy0 : 0 < 1 / l := by positivity
  set a : ℤ := ⌊k⌋ + 1 with ha
  set b : ℤ := ⌈k + 1 + 1 / l⌉ with hb
  have ha1 : k < a := by rw [ha]; push_cast; exact Int.lt_floor_add_one k
  have hb1 : k + 1 + 1 / l ≤ b := Int.le_ceil _
  have hb2 : (b : ℝ) < k + 2 + 1 / l := by have := Int.ceil_lt_add_one (k + 1 + 1 / l); linarith
  have hab : a ≤ b := by
    have h1 := Int.floor_le k
    have : (a : ℝ) ≤ b := by rw [ha]; push_cast; linarith
    exact_mod_cast this
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (Finset.Icc a b) (wf s l k)
    (Finset.nonempty_Icc.mpr hab)
  rw [Finset.mem_Icc] at hz
  have hall : ∀ x, wf s l k x ≤ wf s l k z := by
    intro x
    rcases lt_or_ge x a with h1 | h1
    · have : (x : ℝ) ≤ k := by
        have h2 : x ≤ ⌊k⌋ := by omega
        exact (by exact_mod_cast h2 : (x : ℝ) ≤ ⌊k⌋).trans (Int.floor_le k)
      have h3 : wf s l k x = 0 := by
        rw [wf, max_eq_right, mul_zero]
        have : 1 ≤ Real.exp (-(s * (x - k))) := Real.one_le_exp (by nlinarith)
        linarith
      rw [h3]; exact wf_nonneg z
    rcases le_or_gt x b with h2 | h2
    · exact hmax x (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    · have h3 : ∀ n : ℕ, wf s l k (b + n) ≤ wf s l k b := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          refine le_trans ?_ ih
          push_cast
          rw [← add_assoc]
          refine wf_succ_le hs hl ?_
          push_cast
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
      have h4 := h3 (x - b).toNat
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h4
      exact h4.trans (hmax b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
  have hv : ∀ h x, vf s l k h x ≤ wf s l k z := by
    intro h
    induction h with
    | zero => exact hall
    | succ h ih =>
      intro x
      refine max_le (hall x) ?_
      have := avg_mono (pst_pos s l).le (pst_lt_one s l).le (f := vf s l k h)
        (g := fun _ => wf s l k z) (x := x) (ih _) (ih _)
      rwa [avg_const] at this
  refine ⟨z, lt_of_le_of_lt (by exact_mod_cast hz.2) hb2, fun h => ⟨?_, ?_⟩⟩
  · exact ha1.trans_le (by exact_mod_cast hz.1)
  · have := avg_mono (pst_pos s l).le (pst_lt_one s l).le (f := vf s l k h)
      (g := fun _ => wf s l k z) (x := z) (hv h _) (hv h _)
    rwa [avg_const] at this

/-- The exercise region is given by a level `B h` for each number `h ≥ 1` of remaining steps. -/
theorem exists_level (hs : 0 < s) (hl : 0 < l) (k : ℝ) :
    ∃ B : ℕ → ℤ, (∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x) ∧
      (∀ h, k < B (h + 1) ∧ (B (h + 1) : ℝ) < k + 2 + 1 / l) ∧
      ∀ h h', 1 ≤ h → h ≤ h' → B h ≤ B h' := by
  obtain ⟨z, hz1, hz2⟩ := exists_always_inRegion (k := k) hs hl
  have hleast : ∀ h, ∃ b : ℤ, InRegion s l k h b ∧ ∀ x, InRegion s l k h x → b ≤ x := fun h =>
    Int.exists_least_of_bdd ⟨⌊k⌋, fun x hx => by
      have h1 : (⌊k⌋ : ℝ) < x := (Int.floor_le k).trans_lt hx.1
      exact_mod_cast h1.le⟩ ⟨z, hz2 h⟩
  choose b hb1 hb2 using hleast
  have hup : ∀ h x, InRegion s l k h x ↔ b h ≤ x := by
    intro h x
    refine ⟨hb2 h x, fun hx => ?_⟩
    have : ∀ n : ℕ, InRegion s l k h (b h + n) := by
      intro n
      induction n with
      | zero => simpa using hb1 h
      | succ n ih => push_cast; rw [← add_assoc]; exact inRegion_succ hs ih
    have h2 := this (x - b h).toNat
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h2
  have hmono : Monotone b := monotone_nat_of_le_succ fun h => hb2 h _ (inRegion_mono (hb1 (h + 1)))
  refine ⟨fun h => b (h - 1), fun h x => by simpa using hup h x, fun h => ⟨?_, ?_⟩, ?_⟩
  · simpa using (hb1 h).1
  · have : (b h : ℝ) ≤ z := by exact_mod_cast hb2 h z (hz2 h)
    simpa using this.trans_lt hz1
  · intro h h' _ hh
    exact hmono (by omega)

end

/-! ## The loss of a rule with levels -/

/-- What is lost against the best rule when the rule with levels `β` is used. -/
noncomputable def loss (s l k : ℝ) (β : ℕ → ℤ) (h : ℕ) (x : ℤ) : ℝ :=
  vf s l k h x - run (pst s l) (fun h x => β h ≤ x) (fun _ => wf s l k) h x

section
variable {s l k : ℝ} {B β : ℕ → ℤ}

theorem loss_nonneg (h : ℕ) (x : ℤ) : 0 ≤ loss s l k β h x :=
  sub_nonneg.mpr (run_le_snell (pst_pos s l).le (pst_lt_one s l).le _ _ h x)

theorem loss_zero (x : ℤ) : loss s l k β 0 x = 0 := sub_self _

theorem loss_stop (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x) (hβ : ∀ h, B (h + 1) ≤ β (h + 1))
    {h : ℕ} {x : ℤ} (hx : β (h + 1) ≤ x) : loss s l k β (h + 1) x = 0 := by
  rw [loss, run_stop _ hx, sub_eq_zero]
  exact max_eq_left ((hB h x).mpr ((hβ h).trans hx)).2

theorem wf_of_le (hs : 0 < s) {x : ℤ} (hx : (x : ℝ) ≤ k) : wf s l k x = 0 := by
  rw [wf, max_eq_right, mul_zero]
  have : 1 ≤ Real.exp (-(s * (x - k))) := Real.one_le_exp (by nlinarith)
  linarith

theorem vf_succ (h : ℕ) (x : ℤ) :
    vf s l k (h + 1) x = max (wf s l k x) (avg (pst s l) (vf s l k h) x) := rfl

theorem loss_wait (hs : 0 < s) (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x) {h : ℕ} {x : ℤ}
    (hx : ¬ β (h + 1) ≤ x) (hx' : ¬ B (h + 1) ≤ x) :
    loss s l k β (h + 1) x = avg (pst s l) (loss s l k β h) x := by
  have h1 : wf s l k x ≤ avg (pst s l) (vf s l k h) x := by
    rcases le_or_gt (x : ℝ) k with hk | hk
    · rw [wf_of_le hs hk]
      exact add_nonneg (mul_nonneg (pst_pos s l).le ((wf_nonneg _).trans
        (le_snell (fun _ => wf s l k) h _))) (mul_nonneg (by linarith [pst_lt_one s l])
        ((wf_nonneg _).trans (le_snell (fun _ => wf s l k) h _)))
    · by_contra h2
      exact hx' ((hB h x).mp ⟨hk, (not_le.mp h2).le⟩)
  rw [loss, run_go _ hx, vf_succ, max_eq_right h1, ← avg_sub]
  rfl

theorem loss_lossy (hs : 0 < s) (hl : 0 < l) (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x)
    {h : ℕ} {x : ℤ} (hx : ¬ β (h + 1) ≤ x) (hx' : B (h + 1) ≤ x) :
    loss s l k β (h + 1) x ≤ rate s l + avg (pst s l) (loss s l k β h) x := by
  have h1 := (hB h x).mpr hx'
  have h2 := wf_sub_avg_le hs hl h h1.1
  have e : avg (pst s l) (loss s l k β h) x = avg (pst s l) (vf s l k h) x
      - avg (pst s l) (run (pst s l) (fun h x => β h ≤ x) (fun _ => wf s l k) h) x := avg_sub _ _ x
  rw [loss, run_go _ hx, vf_succ, max_eq_left h1.2, e]
  linarith

theorem loss_step (hs : 0 < s) (hl : 0 < l) (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x)
    {h : ℕ} {x : ℤ} (hx : ¬ β (h + 1) ≤ x) :
    loss s l k β (h + 1) x ≤ rate s l + avg (pst s l) (loss s l k β h) x := by
  by_cases hx' : B (h + 1) ≤ x
  · exact loss_lossy hs hl hB hx hx'
  · rw [loss_wait hs hB hx hx']; linarith [rate_pos hs hl]

/-- Over `n` steps the loss is at most the interest for `n` steps. -/
theorem loss_time (hs : 0 < s) (hl : 0 < l) (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x)
    (hβ : ∀ h, B (h + 1) ≤ β (h + 1)) (h0 n : ℕ) (x : ℤ) :
    loss s l k β (h0 + n) x
      ≤ rate s l * n + ev (pst s l) n (loss s l k β h0) x := by
  have ha := (rate_pos hs hl).le
  have hp0 := (pst_pos s l).le
  have hp1 := (pst_lt_one s l).le
  induction n generalizing x with
  | zero => simp [ev_zero]
  | succ n ih =>
    rw [← add_assoc]
    by_cases hx : β (h0 + n + 1) ≤ x
    · rw [loss_stop hB hβ hx]
      exact add_nonneg (by positivity) (ev_nonneg hp0 hp1 (loss_nonneg h0) _ _)
    · refine (loss_step hs hl hB hx).trans ?_
      have h1 := avg_mono hp0 hp1 (x := x) (f := loss s l k β (h0 + n))
        (g := fun z => rate s l * n + ev (pst s l) n (loss s l k β h0) z) (ih (x + 1)) (ih (x - 1))
      rw [avg_add, avg_const] at h1
      rw [ev_succ]; push_cast; linarith

/-- While the level is constant the loss is at most the interest for the mean time needed to climb
to the level. -/
theorem loss_level (hs : 0 < s) (hl : 0 < l) (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x)
    (hβ : ∀ h, B (h + 1) ≤ β (h + 1)) (h0 n : ℕ) (b : ℤ)
    (hb : ∀ h, h0 < h → h ≤ h0 + n → β h = b) (x : ℤ) (hx : x ≤ b) :
    loss s l k β (h0 + n) x
      ≤ rate s l / (2 * pst s l - 1) * (b - x) + ev (pst s l) n (loss s l k β h0) x := by
  have ha := (rate_pos hs hl).le
  have hp0 := (pst_pos s l).le
  have hp1 := (pst_lt_one s l).le
  have hδ : 0 < 2 * pst s l - 1 := by linarith [half_lt_pst hs hl]
  have hc : 0 ≤ rate s l / (2 * pst s l - 1) := div_nonneg ha hδ.le
  induction n generalizing x with
  | zero =>
    have : (x : ℝ) ≤ b := by exact_mod_cast hx
    have := mul_nonneg hc (sub_nonneg.mpr this)
    simp only [add_zero, ev_zero]; linarith
  | succ n ih =>
    have hbx : β (h0 + n + 1) = b := hb _ (by omega) (by omega)
    rw [← add_assoc]
    rcases eq_or_lt_of_le hx with hxb | hxb
    · rw [loss_stop hB hβ (by rw [hbx, hxb]), hxb, sub_self, mul_zero, zero_add]
      exact ev_nonneg hp0 hp1 (loss_nonneg h0) _ _
    · refine (loss_step hs hl hB (by rw [hbx]; omega)).trans ?_
      have h1 := avg_mono hp0 hp1 (x := x) (f := loss s l k β (h0 + n))
        (g := fun z : ℤ => rate s l / (2 * pst s l - 1) * ((b : ℝ) - z)
          + ev (pst s l) n (loss s l k β h0) z)
        (ih (fun h h1 h2 => hb h h1 (by omega)) (x + 1) (by omega))
        (ih (fun h h1 h2 => hb h h1 (by omega)) (x - 1) (by omega))
      rw [avg_add] at h1
      have e : avg (pst s l) (fun z : ℤ => rate s l / (2 * pst s l - 1) * ((b : ℝ) - z)) x
          = rate s l / (2 * pst s l - 1) * (b - x) - rate s l := by
        have e1 : rate s l / (2 * pst s l - 1) * (2 * pst s l - 1) = rate s l :=
          div_mul_cancel₀ _ hδ.ne'
        simp only [avg]; push_cast; linear_combination -e1
      rw [e] at h1
      rw [ev_succ]; linarith

/-- **The loss lemma, local form.** For every `h` with `1 ≤ h ≤ N` and `B h < β h` let there be
some `h0 < h` with `h0 = 0` or `β h0 ≤ B h`, such that the cost `c h` is at least the interest for
`h - h0` steps, or the level is constant from `h` down to `h0 + 1` and `c h` is at least the
interest for the mean time needed to climb from `B h` to `β h`. If `c` is nonnegative and monotone,
the whole loss is at most `2 c h`. -/
theorem loss_le_two_mul (hs : 0 < s) (hl : 0 < l)
    (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x)
    (hβ : ∀ h, B (h + 1) ≤ β (h + 1)) (N : ℕ) (c : ℕ → ℝ) (hc0 : ∀ h, 0 ≤ c h) (hc : Monotone c)
    (H : ∀ h, 1 ≤ h → h ≤ N → B h < β h → ∃ h0 < h, (h0 = 0 ∨ β h0 ≤ B h) ∧
      (rate s l * ((h : ℝ) - h0) ≤ c h ∨
        ((∀ h', h0 < h' → h' ≤ h → β h' = β h) ∧
          rate s l / (2 * pst s l - 1) * ((β h : ℝ) - B h) ≤ c h)))
    (h : ℕ) (hN : h ≤ N) (x : ℤ) : loss s l k β h x ≤ 2 * c h := by
  have hp0 := (pst_pos s l).le
  have hp1 := (pst_lt_one s l).le
  have hp2 := (half_lt_pst hs hl).le
  induction h using Nat.strong_induction_on generalizing x with
  | _ h ih =>
    cases h with
    | zero => rw [loss_zero]; linarith [hc0 0]
    | succ h =>
      by_cases hx : β (h + 1) ≤ x
      · rw [loss_stop hB hβ hx]; linarith [hc0 (h + 1)]
      by_cases hx' : B (h + 1) ≤ x
      · obtain ⟨h0, hlt, hz, hcase⟩ := H (h + 1) (by omega) hN (by omega)
        obtain ⟨n, hn⟩ : ∃ n, h + 1 = h0 + n := ⟨h + 1 - h0, by omega⟩
        -- the loss after the next correct date
        have t : ev (pst s l) n (loss s l k β h0) x ≤ c (h + 1) := by
          have h1 : ∀ z : ℤ, loss s l k β h0 z ≤ 2 * c (h + 1) - 2 * c (h + 1) * tl x z := by
            intro z
            rcases le_or_gt x z with hz' | hz'
            · rw [tl_of_le (by exact_mod_cast hz'), mul_one, sub_self]
              cases h0 with
              | zero => rw [loss_zero]
              | succ h0 =>
                rw [loss_stop hB hβ]
                rcases hz with hz | hz
                · omega
                · omega
            · rw [tl_of_lt (by exact_mod_cast hz'), mul_zero, sub_zero]
              have := ih h0 hlt (by omega) z
              have := hc hlt.le
              linarith
          have h2 := ev_mono hp0 hp1 h1 n x
          rw [ev_sub, ev_const, ev_smul] at h2
          have h3 := mul_le_mul_of_nonneg_left (half_le_ev hp2 hp1 n x)
            (by linarith [hc0 (h + 1)] : 0 ≤ 2 * c (h + 1))
          linarith
        have e : ((h + 1 : ℕ) : ℝ) = h0 + n := by rw [hn]; push_cast; ring
        rcases hcase with hcase | ⟨hconst, hcase⟩
        · have h1 := loss_time hs hl hB hβ h0 n x
          rw [e] at hcase
          rw [← hn] at h1
          have : rate s l * ((h0 : ℝ) + n - h0) = rate s l * n := by ring
          linarith
        · have h1 := loss_level hs hl hB hβ h0 n (β (h + 1))
            (fun h' a b => hconst h' a (by omega)) x (by omega)
          rw [← hn] at h1
          have hδ : 0 < 2 * pst s l - 1 := by linarith [half_lt_pst hs hl]
          have h2 : (B (h + 1) : ℝ) ≤ x := by exact_mod_cast hx'
          have h3 := mul_le_mul_of_nonneg_left (by linarith :
            (β (h + 1) : ℝ) - x ≤ β (h + 1) - B (h + 1)) (div_nonneg (rate_pos hs hl).le hδ.le)
          linarith
      · rw [loss_wait hs hB hx hx']
        have h1 := avg_mono hp0 hp1 (x := x) (f := loss s l k β h) (g := fun _ => 2 * c (h + 1))
          ((ih h (by omega) (by omega) (x + 1)).trans (by linarith [hc (Nat.le_succ h)]))
          ((ih h (by omega) (by omega) (x - 1)).trans (by linarith [hc (Nat.le_succ h)]))
        rwa [avg_const] at h1

/-- The probability that the walk enters the exercise region while at least `b` steps remain, for
`b ≥ 1`. -/
noncomputable def entry (s l : ℝ) (B : ℕ → ℤ) (b : ℕ) (h : ℕ) (x : ℤ) : ℝ :=
  run (pst s l) (fun h x => B h ≤ x) (fun h _ => if 1 ≤ h ∧ b ≤ h then 1 else 0) h x

/-- **The loss lemma.** The loss is at most twice the expected cost at the first visit to the
exercise region. -/
theorem loss_le_sum (hs : 0 < s) (hl : 0 < l)
    (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x)
    (hβ : ∀ h, B (h + 1) ≤ β (h + 1)) (N : ℕ) (c : ℕ → ℝ) (hc0 : ∀ h, 0 ≤ c h) (hc : Monotone c)
    (H : ∀ h, 1 ≤ h → h ≤ N → B h < β h → ∃ h0 < h, (h0 = 0 ∨ β h0 ≤ B h) ∧
      (rate s l * ((h : ℝ) - h0) ≤ c h ∨
        ((∀ h', h0 < h' → h' ≤ h → β h' = β h) ∧
          rate s l / (2 * pst s l - 1) * ((β h : ℝ) - B h) ≤ c h)))
    {ι : Type} (I : Finset ι) (C : ι → ℝ) (b : ι → ℕ)
    (hC : ∀ h, 1 ≤ h → h ≤ N → c h ≤ ∑ i ∈ I, C i * (if 1 ≤ h ∧ b i ≤ h then 1 else 0)) (x : ℤ) :
    loss s l k β N x ≤ 2 * ∑ i ∈ I, C i * entry s l B (b i) N x := by
  have hp0 := (pst_pos s l).le
  have hp1 := (pst_lt_one s l).le
  have h1 : ∀ h, h ≤ N → ∀ x, loss s l k β h x ≤ run (pst s l) (fun h x => B h ≤ x)
      (fun h _ => if h = 0 then 0 else 2 * c h) h x := by
    intro h
    induction h with
    | zero => intro _ x; rw [loss_zero]; exact le_of_eq (by simp [run_zero])
    | succ h ih =>
      intro hN x
      by_cases hx : B (h + 1) ≤ x
      · rw [run_stop _ hx]
        simpa using loss_le_two_mul hs hl hB hβ N c hc0 hc H (h + 1) hN x
      · rw [run_go _ hx, loss_wait hs hB (fun h' => hx ((hβ h).trans h')) hx]
        exact avg_mono hp0 hp1 (ih (by omega) _) (ih (by omega) _)
  refine (h1 N le_rfl x).trans ?_
  have h2 := run_mono (p := pst s l) hp0 hp1 (D := fun h x => B h ≤ x)
    (g := fun h _ => if h = 0 then 0 else 2 * c h)
    (g' := fun h _ => ∑ i ∈ I, 2 * C i * (if 1 ≤ h ∧ b i ≤ h then 1 else 0))
    (fun x => by simp) N (fun h x hN _ => by
      have := hC (h + 1) (by omega) hN
      simp only [Nat.succ_ne_zero, ite_false, mul_assoc]
      rw [← Finset.mul_sum]; linarith) N le_rfl x
  refine h2.trans (le_of_eq ?_)
  rw [run_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [run_smul, mul_assoc]; rfl

end

end StepBarriersAmericanPutExactRate1M
