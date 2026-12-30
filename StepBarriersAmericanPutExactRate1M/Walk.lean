/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Expectations of a nearest-neighbour walk by recursion

The walk on the integers moves by `+1` with probability `p` and by `-1` with probability `1 - p`.
`ev p h f x` is the expected value of `f` after `h` steps from `x`. `run p D g h x` is the expected
reward when `h` steps remain, the walk is at `x`, and it stops at the first visit to `D`, or when no
step remains. `snell p g h x` is the best such reward.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-- The average of `f` over the next step from `x`. -/
noncomputable def avg (p : ℝ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  p * f (x + 1) + (1 - p) * f (x - 1)

/-- The expected value of `f` after `h` steps from `x`. -/
noncomputable def ev (p : ℝ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f => f
  | h + 1, f => avg p (ev p h f)

open Classical in
/-- The expected reward of the rule that stops at the first visit to `D`. The first argument of
`D` and `g` is the number of steps that remain. -/
noncomputable def run (p : ℝ) (D : ℕ → ℤ → Prop) (g : ℕ → ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => g 0
  | h + 1 => fun x => if D (h + 1) x then g (h + 1) x else avg p (run p D g h) x

/-- The largest expected reward over all rules, by backward recursion. -/
noncomputable def snell (p : ℝ) (g : ℕ → ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => g 0
  | h + 1 => fun x => max (g (h + 1) x) (avg p (snell p g h) x)

open Classical in
/-- The indicator of the integers that are at least the real number `j`. -/
noncomputable def tl (j : ℝ) (z : ℤ) : ℝ := if j ≤ (z : ℝ) then 1 else 0

section
variable {p : ℝ}

theorem avg_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : ℤ → ℝ} {x : ℤ} (hp : f (x + 1) ≤ g (x + 1))
    (hm : f (x - 1) ≤ g (x - 1)) : avg p f x ≤ avg p g x :=
  add_le_add (mul_le_mul_of_nonneg_left hp h0)
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h1))

theorem avg_const (c : ℝ) (x : ℤ) : avg p (fun _ => c) x = c := by
  simp only [avg]; ring

theorem avg_add (f g : ℤ → ℝ) (x : ℤ) :
    avg p (fun z => f z + g z) x = avg p f x + avg p g x := by
  simp only [avg]; ring

theorem avg_sub (f g : ℤ → ℝ) (x : ℤ) :
    avg p (fun z => f z - g z) x = avg p f x - avg p g x := by
  simp only [avg]; ring

theorem avg_smul (c : ℝ) (f : ℤ → ℝ) (x : ℤ) : avg p (fun z => c * f z) x = c * avg p f x := by
  simp only [avg]; ring

theorem ev_zero (f : ℤ → ℝ) (x : ℤ) : ev p 0 f x = f x := rfl

theorem ev_succ (h : ℕ) (f : ℤ → ℝ) (x : ℤ) : ev p (h + 1) f x = avg p (ev p h f) x := rfl

theorem ev_mono_range (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : ℤ → ℝ} (h : ℕ) : ∀ x : ℤ,
    (∀ z : ℤ, x - h ≤ z → z ≤ x + h → f z ≤ g z) → ev p h f x ≤ ev p h g x := by
  induction h with
  | zero => intro x H; exact H x (by simp) (by simp)
  | succ h ih =>
    intro x H
    refine avg_mono h0 h1 (ih _ fun z hz hz' => H z ?_ ?_) (ih _ fun z hz hz' => H z ?_ ?_) <;>
    · push_cast; omega

theorem ev_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : ℤ → ℝ} (H : ∀ z, f z ≤ g z) (h : ℕ) (x : ℤ) :
    ev p h f x ≤ ev p h g x :=
  ev_mono_range h0 h1 h x fun z _ _ => H z

theorem ev_const (h : ℕ) (c : ℝ) (x : ℤ) : ev p h (fun _ => c) x = c := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [ev_succ, avg, ih, ih]; ring

theorem ev_add (f g : ℤ → ℝ) (h : ℕ) (x : ℤ) :
    ev p h (fun z => f z + g z) x = ev p h f x + ev p h g x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => simp only [ev_succ, avg, ih]; ring

theorem ev_sub (f g : ℤ → ℝ) (h : ℕ) (x : ℤ) :
    ev p h (fun z => f z - g z) x = ev p h f x - ev p h g x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => simp only [ev_succ, avg, ih]; ring

theorem ev_smul (c : ℝ) (f : ℤ → ℝ) (h : ℕ) (x : ℤ) :
    ev p h (fun z => c * f z) x = c * ev p h f x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => simp only [ev_succ, avg, ih]; ring

theorem ev_sum {ι : Type} (s : Finset ι) (f : ι → ℤ → ℝ) (h : ℕ) (x : ℤ) :
    ev p h (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, ev p h (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ev_const (p := p) h 0 x
  | insert a s ha ih => simp only [Finset.sum_insert ha, ev_add, ih]

theorem ev_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} (H : ∀ z, 0 ≤ f z) (h : ℕ) (x : ℤ) :
    0 ≤ ev p h f x := by
  rw [← ev_const (p := p) h 0 x]; exact ev_mono h0 h1 H h x

/-- `a + b` steps are `a` steps followed by `b` steps. -/
theorem ev_comp (f : ℤ → ℝ) (a b : ℕ) (x : ℤ) : ev p (a + b) f x = ev p a (ev p b f) x := by
  induction a generalizing x with
  | zero => simp [ev_zero]
  | succ a ih => rw [Nat.succ_add, ev_succ, ev_succ, avg, avg, ih, ih]

theorem ev_shift (f : ℤ → ℝ) (a : ℤ) (h : ℕ) (x : ℤ) :
    ev p h (fun z => f (z + a)) x = ev p h f (x + a) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [ev_succ, ev_succ, avg, avg, ih, ih, show x + 1 + a = x + a + 1 by ring,
      show x - 1 + a = x + a - 1 by ring]

theorem ev_neg (f : ℤ → ℝ) (h : ℕ) (x : ℤ) :
    ev (1 - p) h (fun z => f (-z)) x = ev p h f (-x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [ev_succ, ev_succ, avg, avg, ih, ih, show -(x + 1) = -x - 1 by ring,
      show -(x - 1) = -x + 1 by ring]
    ring

theorem ev_monotone (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} (hf : Monotone f) (h : ℕ) :
    Monotone (ev p h f) := by
  intro x y hxy
  have := ev_mono h0 h1 (fun z : ℤ => hf (by omega : z ≤ z + (y - x))) h x
  rwa [ev_shift, add_sub_cancel] at this

theorem ev_mono_prob {p' : ℝ} (h0 : 0 ≤ p) (hpp : p ≤ p') (h1 : p' ≤ 1) {f : ℤ → ℝ}
    (hf : Monotone f) (h : ℕ) (x : ℤ) : ev p h f x ≤ ev p' h f x := by
  induction h generalizing x with
  | zero => exact le_rfl
  | succ h ih =>
    refine (avg_mono h0 (hpp.trans h1) (ih _) (ih _)).trans ?_
    have := ev_monotone (h0.trans hpp) h1 hf h (by omega : x - 1 ≤ x + 1)
    simp only [ev_succ, avg]
    nlinarith

/-! ## Tails -/

theorem tl_nonneg (j : ℝ) (z : ℤ) : 0 ≤ tl j z := by unfold tl; split_ifs <;> norm_num

theorem tl_le_one (j : ℝ) (z : ℤ) : tl j z ≤ 1 := by unfold tl; split_ifs <;> norm_num

theorem tl_of_le {j : ℝ} {z : ℤ} (h : j ≤ z) : tl j z = 1 := ite_eq_left h

theorem tl_of_lt {j : ℝ} {z : ℤ} (h : (z : ℝ) < j) : tl j z = 0 := ite_eq_right (not_le.mpr h)

theorem tl_monotone (j : ℝ) : Monotone (tl j) := by
  intro x y hxy
  unfold tl
  have : (x : ℝ) ≤ y := by exact_mod_cast hxy
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans this) h2
  · norm_num
  · exact le_rfl

theorem tl_antitone {i j : ℝ} (h : i ≤ j) (z : ℤ) : tl j z ≤ tl i z := by
  unfold tl
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h.trans h1) h2
  · norm_num
  · exact le_rfl

theorem ev_tl_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ℕ) (j : ℝ) (x : ℤ) : 0 ≤ ev p h (tl j) x :=
  ev_nonneg h0 h1 (tl_nonneg j) h x

theorem ev_tl_le_one (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ℕ) (j : ℝ) (x : ℤ) : ev p h (tl j) x ≤ 1 := by
  conv_rhs => rw [← ev_const (p := p) h 1 x]
  exact ev_mono h0 h1 (tl_le_one j) h x

theorem ev_tl_shift (h : ℕ) (j : ℝ) (x a : ℤ) :
    ev p h (tl j) (x + a) = ev p h (tl (j - a)) x := by
  rw [← ev_shift]
  congr 1
  funext z
  simp only [tl, Int.cast_add, sub_le_iff_le_add]

/-- A walk without downward drift ends at or above its start with probability at least `1/2`. -/
theorem half_le_ev (hp : 1 / 2 ≤ p) (h1 : p ≤ 1) (h : ℕ) (x : ℤ) :
    1 / 2 ≤ ev p h (tl x) x := by
  refine le_trans ?_ (ev_mono_prob (by norm_num) hp h1 (tl_monotone _) h x)
  have e1 : ev (1 / 2) h (tl x) x = ev (1 / 2) h (tl 0) 0 := by
    have := ev_tl_shift (p := 1 / 2) h x 0 x
    simpa using this
  have e2 : ev (1 / 2) h (fun z => tl 0 (-z)) 0 = ev (1 / 2) h (tl 0) 0 := by
    have := ev_neg (p := 1 / 2) (tl 0) h 0
    norm_num at this
    simpa using this
  have e3 := ev_mono (p := 1 / 2) (by norm_num) (by norm_num)
    (f := fun _ => 1) (g := fun z => tl 0 z + tl 0 (-z)) (fun z => by
      rcases le_total 0 z with hz | hz
      · rw [tl_of_le (by exact_mod_cast hz)]; linarith [tl_nonneg 0 (-z)]
      · rw [tl_of_le (z := -z) (by push_cast; have : (z : ℝ) ≤ 0 := by exact_mod_cast hz
                                   linarith)]
        linarith [tl_nonneg 0 z]) h 0
  rw [ev_const, ev_add, e2] at e3
  rw [e1]; linarith

/-- A monotone nonnegative function keeps half of its value. -/
theorem half_mul_le_ev (hp : 1 / 2 ≤ p) (h1 : p ≤ 1) {f : ℤ → ℝ} (hf : Monotone f)
    (hf0 : ∀ z, 0 ≤ f z) (h : ℕ) (x : ℤ) : 1 / 2 * f x ≤ ev p h f x := by
  have h0 : 0 ≤ p := by linarith
  have := ev_mono h0 h1 (f := fun z => f x * tl x z) (g := f) (fun z => by
    rcases le_or_gt x z with hz | hz
    · rw [tl_of_le (by exact_mod_cast hz), mul_one]; exact hf hz
    · rw [tl_of_lt (by exact_mod_cast hz), mul_zero]; exact hf0 z) h x
  rw [ev_smul] at this
  nlinarith [half_le_ev hp h1 h x, hf0 x]

/-! ## Stopping -/

theorem run_zero (D : ℕ → ℤ → Prop) (g : ℕ → ℤ → ℝ) (x : ℤ) : run p D g 0 x = g 0 x := rfl

theorem run_stop {D : ℕ → ℤ → Prop} (g : ℕ → ℤ → ℝ) {h : ℕ} {x : ℤ} (hD : D (h + 1) x) :
    run p D g (h + 1) x = g (h + 1) x := ite_eq_left hD

theorem run_go {D : ℕ → ℤ → Prop} (g : ℕ → ℤ → ℝ) {h : ℕ} {x : ℤ} (hD : ¬ D (h + 1) x) :
    run p D g (h + 1) x = avg p (run p D g h) x := ite_eq_right hD

theorem run_le_ev (h0 : 0 ≤ p) (h1 : p ≤ 1) {D : ℕ → ℤ → Prop} {g : ℕ → ℤ → ℝ} {f : ℤ → ℝ}
    (hz : ∀ x, g 0 x ≤ f x) (H : ∀ h x, D (h + 1) x → g (h + 1) x ≤ ev p (h + 1) f x)
    (h : ℕ) (x : ℤ) : run p D g h x ≤ ev p h f x := by
  induction h generalizing x with
  | zero => exact hz x
  | succ h ih =>
    by_cases hD : D (h + 1) x
    · rw [run_stop g hD]; exact H h x hD
    · rw [run_go g hD]; exact avg_mono h0 h1 (ih _) (ih _)

theorem run_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {D : ℕ → ℤ → Prop} {g g' : ℕ → ℤ → ℝ}
    (hz : ∀ x, g 0 x ≤ g' 0 x) (N : ℕ)
    (H : ∀ h x, h + 1 ≤ N → D (h + 1) x → g (h + 1) x ≤ g' (h + 1) x)
    (h : ℕ) (hN : h ≤ N) (x : ℤ) : run p D g h x ≤ run p D g' h x := by
  induction h generalizing x with
  | zero => exact hz x
  | succ h ih =>
    by_cases hD : D (h + 1) x
    · rw [run_stop g hD, run_stop g' hD]; exact H h x hN hD
    · rw [run_go g hD, run_go g' hD]
      exact avg_mono h0 h1 (ih (by omega) _) (ih (by omega) _)

theorem run_congr {D D' : ℕ → ℤ → Prop} (g : ℕ → ℤ → ℝ) (N : ℕ)
    (H : ∀ h x, h + 1 ≤ N → (D (h + 1) x ↔ D' (h + 1) x)) (h : ℕ) (hN : h ≤ N) (x : ℤ) :
    run p D g h x = run p D' g h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    by_cases hD : D (h + 1) x
    · rw [run_stop g hD, run_stop g ((H h x hN).mp hD)]
    · rw [run_go g hD, run_go g (fun h' => hD ((H h x hN).mpr h')), avg, avg,
        ih (by omega), ih (by omega)]

theorem run_smul (D : ℕ → ℤ → Prop) (g : ℕ → ℤ → ℝ) (c : ℝ) (h : ℕ) (x : ℤ) :
    run p D (fun h x => c * g h x) h x = c * run p D g h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    by_cases hD : D (h + 1) x
    · rw [run_stop _ hD, run_stop _ hD]
    · rw [run_go _ hD, run_go _ hD, avg, avg, ih, ih]; ring

theorem run_sum {ι : Type} (D : ℕ → ℤ → Prop) (s : Finset ι) (g : ι → ℕ → ℤ → ℝ) (h : ℕ)
    (x : ℤ) : run p D (fun h x => ∑ i ∈ s, g i h x) h x = ∑ i ∈ s, run p D (g i) h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    by_cases hD : D (h + 1) x
    · rw [run_stop _ hD]
      exact Finset.sum_congr rfl fun i _ => (run_stop _ hD).symm
    · rw [run_go _ hD, avg, ih, ih, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (run_go _ hD).symm

/-- The reward of a rule minus the reward for never stopping is the expected gain at the stop. -/
theorem run_sub_ev (D : ℕ → ℤ → Prop) (g : ℕ → ℤ → ℝ) (h : ℕ) (x : ℤ) :
    run p D g h x - ev p h (g 0) x
      = run p D (fun h x => g h x - ev p h (g 0) x) h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    by_cases hD : D (h + 1) x
    · rw [run_stop _ hD, run_stop _ hD]
    · rw [run_go _ hD, run_go _ hD, ev_succ]
      simp only [avg]
      rw [← ih, ← ih]; ring

theorem run_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) {D : ℕ → ℤ → Prop} {g : ℕ → ℤ → ℝ}
    (hz : ∀ x, 0 ≤ g 0 x) (H : ∀ h x, D (h + 1) x → 0 ≤ g (h + 1) x) (h : ℕ) (x : ℤ) :
    0 ≤ run p D g h x := by
  induction h generalizing x with
  | zero => exact hz x
  | succ h ih =>
    by_cases hD : D (h + 1) x
    · rw [run_stop g hD]; exact H h x hD
    · rw [run_go g hD]
      exact add_nonneg (mul_nonneg h0 (ih _)) (mul_nonneg (sub_nonneg.mpr h1) (ih _))

theorem le_snell (g : ℕ → ℤ → ℝ) (h : ℕ) (x : ℤ) : g h x ≤ snell p g h x := by
  cases h with
  | zero => exact le_rfl
  | succ h => exact le_max_left _ _

theorem avg_snell_le (g : ℕ → ℤ → ℝ) (h : ℕ) (x : ℤ) :
    avg p (snell p g h) x ≤ snell p g (h + 1) x := le_max_right _ _

theorem run_le_snell (h0 : 0 ≤ p) (h1 : p ≤ 1) (D : ℕ → ℤ → Prop) (g : ℕ → ℤ → ℝ) (h : ℕ)
    (x : ℤ) : run p D g h x ≤ snell p g h x := by
  induction h generalizing x with
  | zero => exact le_rfl
  | succ h ih =>
    by_cases hD : D (h + 1) x
    · rw [run_stop g hD]; exact le_snell g _ x
    · rw [run_go g hD]; exact (avg_mono h0 h1 (ih _) (ih _)).trans (avg_snell_le g h x)

theorem ev_le_snell (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : ℕ → ℤ → ℝ) (h : ℕ) (x : ℤ) :
    ev p h (g 0) x ≤ snell p g h x := by
  induction h generalizing x with
  | zero => exact le_rfl
  | succ h ih => exact (avg_mono h0 h1 (ih _) (ih _)).trans (avg_snell_le g h x)

/-- The rule that stops as soon as stopping is optimal attains `snell`. -/
theorem run_eq_snell (g : ℕ → ℤ → ℝ) (h : ℕ) (x : ℤ) :
    run p (fun h x => avg p (snell p g (h - 1)) x ≤ g h x) g h x = snell p g h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    by_cases hD : avg p (snell p g h) x ≤ g (h + 1) x
    · rw [run_stop g (by simpa using hD)]; exact (max_eq_left hD).symm
    · rw [run_go g (by simpa using hD), avg, ih, ih]
      exact (max_eq_right (not_le.mp hD).le).symm

theorem snell_smul {c : ℝ} (hc : 0 ≤ c) (g : ℕ → ℤ → ℝ) (h : ℕ) (x : ℤ) :
    snell p (fun h x => c * g h x) h x = c * snell p g h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    simp only [snell, avg]
    rw [ih, ih, mul_max_of_nonneg _ _ hc]
    congr 1; ring

end

end StepBarriersAmericanPutExactRate1M
