/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Basic
public import StepBarriersAmericanPutExactRate1M.FamilyGain
public import StepBarriersAmericanPutExactRate1M.StepConst

/-!
# Upper bounds in the explicit family

The gain of a rule is bounded by the expected value of a function of the last position. For the
best rule this gives an upper bound for the premium that is close to `Sc n` for large `n`. The
rescaled start dates and the estimates for windows are used in `FamilyStep.lean`, where the gain of
a step barrier is bounded in units of `Sc n` up to a small error.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

open Filter Topology

/-! ## The family is a model -/

theorem familyR_lt_familyU (n : ℕ) : familyR n < familyU n := by
  have h0 := Real.exp_pos (-(n : ℝ))
  have h1 := Real.sinh_pos_iff.mpr h0
  have h2 := Real.cosh_add_sinh (Real.exp (-(n : ℝ)))
  unfold familyR familyU; linarith

theorem family_upProb (n : ℕ) : upProb (familyU n) (familyR n) = 1 / 2 := by
  have h1 := Real.sinh_pos_iff.mpr (Real.exp_pos (-(n : ℝ)))
  unfold upProb familyU familyR
  rw [← Real.exp_neg, Real.cosh_eq]
  rw [Real.sinh_eq] at h1
  rw [div_eq_div_iff (by linarith) two_ne_zero]
  ring

/-- The scale of the premium in the family. -/
noncomputable def Sc (n : ℕ) : ℝ := familyK n * rb n * (n : ℝ) ^ 3 * P0 n

theorem Sc_nonneg (n : ℕ) : 0 ≤ Sc n := by
  have := familyK_pos n
  have := rb_pos n
  have := P0_nonneg n
  unfold Sc; positivity

theorem half_eq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num

theorem family_euro (n : ℕ) : euro (n ^ 6) (familyU n) (familyR n) (familyK n)
    = ev (1 / 2) (n ^ 6) (fd n 0) 0 := by
  rw [euro_eq_ev (familyU_pos n), family_upProb, half_eq]; rfl

theorem run_fd_sub (n : ℕ) (D : ℕ → ℤ → Prop) :
    run (1 / 2) D (fd n) (n ^ 6) 0 - ev (1 / 2) (n ^ 6) (fd n 0) 0
      = run (1 / 2) D (fg n) (n ^ 6) 0 := run_sub_ev D (fd n) (n ^ 6) 0

theorem family_amer (n : ℕ) : ∃ D : ℕ → ℤ → Prop,
    amer (n ^ 6) (familyU n) (familyR n) (familyK n)
      - euro (n ^ 6) (familyU n) (familyR n) (familyK n) = run (1 / 2) D (fg n) (n ^ 6) 0 := by
  refine ⟨fun h x => avg (1 / 2) (snell (1 / 2) (fd n) (h - 1)) x ≤ fd n h x, ?_⟩
  rw [← run_fd_sub, run_eq_snell, family_euro,
    amer_eq_snell (familyR_gt n) (familyR_lt_familyU n), family_upProb, half_eq]
  rfl

theorem family_step {m : ℕ} (n : ℕ) (a : Fin m → ℕ) (b : Fin m → ℝ) :
    value (N := n ^ 6) (familyU n) (familyR n) (familyK n) (stepTime (familyU n) a b)
      - euro (n ^ 6) (familyU n) (familyR n) (familyK n)
      = run (1 / 2) (stepRule (n ^ 6) (familyU n) a b) (fg n) (n ^ 6) 0 := by
  rw [family_euro, value_stepTime (familyU_pos n), family_upProb, half_eq]
  exact run_fd_sub n _

/-- The condition that shallow stops do not gain. -/
def Shallow (ε : ℝ) (n : ℕ) : Prop := ∀ h : ℕ, h ≤ n ^ 6 → ε * (n : ℝ) ^ 3 ≤ h → ∀ x : ℤ,
  (x : ℝ) - (n : ℝ) ^ 4 ≤ (1 - ε) * √(2 * h * n) → fg n h x ≤ 0

section
variable {n : ℕ} {ε : ℝ}

/-- A stop has no positive gain, or it is in the money and late or deep. -/
theorem stop_cases (hS : Shallow ε n) {h : ℕ} (hh : h ≤ n ^ 6) (x : ℤ) :
    fg n h x ≤ 0 ∨ ((n : ℤ) ^ 4 < x ∧ fg n h x ≤ familyK n * (rb n * h) ∧
      ((h : ℝ) < ε * (n : ℝ) ^ 3 ∨ (1 - ε) * √(2 * h * n) < (x : ℝ) - (n : ℝ) ^ 4)) := by
  rcases le_or_gt (fg n h x) 0 with h0 | h0
  · exact Or.inl h0
  · refine Or.inr ⟨?_, fg_le hh x, ?_⟩
    · by_contra hc; exact absurd (fg_nonpos (not_lt.mp hc)) (not_le.mpr h0)
    · by_contra hc
      simp only [not_or, not_lt] at hc
      exact absurd (hS h hh hc.1 x hc.2) (not_le.mpr h0)

theorem level_cast (n : ℕ) : (((n : ℤ) ^ 4 : ℤ) : ℝ) = (n : ℝ) ^ 4 := by push_cast; rfl

/-- The number of steps left at a deep stop. -/
theorem steps_le_sq (hn : 1 ≤ n) (hε1 : ε ≤ 1 / 2) {h : ℕ} {y : ℝ}
    (hy : (1 - ε) * √(2 * h * n) < y) : (h : ℝ) ≤ y ^ 2 / (2 * (1 - ε) ^ 2 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < 1 - ε := by linarith
  have h2 := pow_le_pow_left₀ (by positivity) hy.le 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem P0_eq (n : ℕ) : ev (1 / 2) (n ^ 6) (tl ((n : ℝ) ^ 4)) 0 = P0 n := by
  unfold P0 ft; rw [level_cast]

/-- **The premium of the family, upper bound.** -/
theorem amer_upper (hn : 1 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hS : Shallow ε n) :
    amer (n ^ 6) (familyU n) (familyR n) (familyK n)
      - euro (n ^ 6) (familyU n) (familyR n) (familyK n)
      ≤ Sc n * (2 * ε + Real.exp (1 / (n : ℝ) ^ 2) / (1 - ε) ^ 2) := by
  obtain ⟨D, hD⟩ := family_amer n
  rw [hD]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK := familyK_pos n
  have hr := rb_pos n
  have hP := P0_nonneg n
  have hε2 : 0 < 1 - ε := by linarith
  set f : ℤ → ℝ := fun z => familyK n * rb n * (2 * ε * (n : ℝ) ^ 3 * tl ((n : ℝ) ^ 4) z
    + 1 / (2 * (1 - ε) ^ 2 * n) * max ((z : ℝ) - ((n : ℝ) ^ 4 + (0 : ℕ))) 0 ^ 2) with hf
  have hKr : 0 < familyK n * rb n := mul_pos hK hr
  have hf0 : ∀ z, 0 ≤ f z := fun z => by
    have := tl_nonneg ((n : ℝ) ^ 4) z
    rw [hf]; positivity
  have hev : ∀ h x, ev (1 / 2) h f x = familyK n * rb n * (2 * ε * (n : ℝ) ^ 3
      * ev (1 / 2) h (tl ((n : ℝ) ^ 4)) x + 1 / (2 * (1 - ε) ^ 2 * n)
      * ev (1 / 2) h (fun z : ℤ => max ((z : ℝ) - ((n : ℝ) ^ 4 + (0 : ℕ))) 0 ^ 2) x) := fun h x => by
    rw [hf, ev_smul, ev_add, ev_smul, ev_smul]
  have key := run_le_ev_inv (p := 1 / 2) (by norm_num) (by norm_num) (D := D)
    (I := fun h _ => h ≤ n ^ 6) (g := fg n) (f := f) (fun x => by rw [fg_zero]; exact hf0 x)
    (fun h x hh _ => ⟨by omega, by omega⟩) (fun h x hh _ => ?_) (n ^ 6) 0 le_rfl
  · refine key.trans ?_
    rw [hev, P0_eq]
    have h1 := sq_tail hn 0
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * (1 - ε) ^ 2 * (n : ℝ)))
    have h3 := mul_le_mul_of_nonneg_left (add_le_add_right h2 (2 * ε * (n : ℝ) ^ 3 * P0 n)) hKr.le
    refine h3.trans (le_of_eq ?_)
    rw [Nat.cast_zero, sub_zero]
    unfold Sc; field_simp
  · have h0 : 0 ≤ ev (1 / 2) (h + 1) f x := ev_nonneg (by norm_num) (by norm_num) hf0 _ _
    rcases stop_cases hS hh x with hc | ⟨hx, hc, hd⟩
    · exact hc.trans h0
    · refine hc.trans ?_
      rw [hev, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hKr.le
      have hxr : (n : ℝ) ^ 4 < x := by rw [← level_cast]; exact_mod_cast hx
      have e1 : (1 : ℝ) / 2 ≤ ev (1 / 2) (h + 1) (tl ((n : ℝ) ^ 4)) x :=
        (half_le_ev le_rfl (by norm_num) (h + 1) x).trans
          (ev_mono (by norm_num) (by norm_num) (tl_antitone hxr.le) _ _)
      have e2 := sq_excess_le_ev (p := 1 / 2) le_rfl (by norm_num) ((n : ℝ) ^ 4 + (0 : ℕ)) (h + 1) x
      have e3 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 2 * ε * (n : ℝ) ^ 3)
      have e4 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 1 / (2 * (1 - ε) ^ 2 * (n : ℝ)))
      have e5 : 0 ≤ 1 / (2 * (1 - ε) ^ 2 * (n : ℝ))
          * max ((x : ℝ) - ((n : ℝ) ^ 4 + (0 : ℕ))) 0 ^ 2 := by positivity
      rcases hd with hd | hd
      · linarith
      · have e6 := steps_le_sq hn hε1 hd
        rw [Nat.cast_zero, add_zero, max_eq_left (by linarith)] at e4
        rw [Nat.cast_zero, add_zero]
        have e7 : ((x : ℝ) - (n : ℝ) ^ 4) ^ 2 / (2 * (1 - ε) ^ 2 * n)
            = 1 / (2 * (1 - ε) ^ 2 * n) * ((x : ℝ) - (n : ℝ) ^ 4) ^ 2 := by ring
        rw [e7] at e6
        have e8 : 0 ≤ 2 * ε * (n : ℝ) ^ 3 * (1 / 2) := by positivity
        linarith

/-! ## Step barriers -/

/-- The numbers of steps left at the start dates, in increasing order, with `0` in front. -/
noncomputable def hh (n : ℕ) {m : ℕ} (a : Fin m → ℕ) : Fin (m + 1) → ℝ :=
  Fin.cons 0 fun j => ((n ^ 6 - a j.rev : ℕ) : ℝ)

/-- The rescaled start dates. -/
noncomputable def vv (ε : ℝ) (n : ℕ) {m : ℕ} (a : Fin m → ℕ) (i : Fin (m + 1)) : ℝ :=
  (1 - ε) * √(2 * hh n a i / (n : ℝ) ^ 3)

theorem hh_zero {m : ℕ} (a : Fin m → ℕ) : hh n a 0 = 0 := rfl

theorem hh_succ {m : ℕ} (a : Fin m → ℕ) (j : Fin m) :
    hh n a j.succ = ((n ^ 6 - a j.rev : ℕ) : ℝ) := rfl

theorem hh_nonneg {m : ℕ} (a : Fin m → ℕ) (i : Fin (m + 1)) : 0 ≤ hh n a i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact le_rfl
  · rw [hh_succ]; exact Nat.cast_nonneg _

theorem hh_mono {m : ℕ} {a : Fin m → ℕ} (ha : Monotone a) : Monotone (hh n a) := by
  intro i j
  refine Fin.cases (fun _ => hh_nonneg a j) (fun i => ?_) i
  refine Fin.cases (fun h => ?_) (fun j h => ?_) j
  · exact absurd h (not_le.mpr (Fin.succ_pos i))
  · rw [hh_succ, hh_succ]
    have := ha (Fin.rev_le_rev.mpr (Fin.succ_le_succ_iff.mp h))
    exact_mod_cast (by omega : n ^ 6 - a i.rev ≤ n ^ 6 - a j.rev)

theorem vv_zero {m : ℕ} (a : Fin m → ℕ) : vv ε n a 0 = 0 := by
  unfold vv; rw [hh_zero]; simp

theorem vv_mono (hε1 : ε ≤ 1 / 2) {m : ℕ} {a : Fin m → ℕ} (ha : Monotone a) :
    Monotone (vv ε n a) := by
  intro i j h
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith)
  exact div_le_div_of_nonneg_right (by linarith [hh_mono (n := n) ha h]) (by positivity)

theorem vv_sq (hn : 1 ≤ n) (hε1 : ε ≤ 1 / 2) {m : ℕ} (a : Fin m → ℕ) (i : Fin (m + 1)) :
    hh n a i = (n : ℝ) ^ 3 / (1 - ε) ^ 2 * (1 / 2 * vv ε n a i ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 - ε) ≠ 0 := by linarith
  have h2 := hh_nonneg (n := n) a i
  unfold vv
  rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp

theorem vv_level (hn : 1 ≤ n) {m : ℕ} (a : Fin m → ℕ) (i : Fin (m + 1)) :
    (1 - ε) * √(2 * hh n a i * n) = vv ε n a i * (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := hh_nonneg (n := n) a i
  have h3 : √(2 * hh n a i * n) = √(2 * hh n a i / (n : ℝ) ^ 3) * (n : ℝ) ^ 2 := by
    have h4 : √(((n : ℝ) ^ 2) ^ 2) = (n : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
    rw [← h4, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  unfold vv; rw [h3]; ring

open Classical in
/-- The position at which a barrier with threshold `b` is hit after its start date. -/
noncomputable def jj (u b : ℝ) : ℤ :=
  if h : ∃ x : ℤ, u ^ (-x) ≤ b ∧ ¬ u ^ (-(x - 1)) ≤ b then h.choose else 0

theorem jj_eq {u b : ℝ} (hu : 1 < u) {x : ℤ} (h1 : u ^ (-x) ≤ b) (h2 : ¬ u ^ (-(x - 1)) ≤ b) :
    x = jj u b := by
  have h : ∃ x : ℤ, u ^ (-x) ≤ b ∧ ¬ u ^ (-(x - 1)) ≤ b := ⟨x, h1, h2⟩
  have e : jj u b = h.choose := dite_eq_left h
  rw [e]
  obtain ⟨h3, h4⟩ := h.choose_spec
  set y := h.choose
  have key : ∀ x y : ℤ, u ^ (-x) ≤ b → ¬ u ^ (-(y - 1)) ≤ b → y ≤ x := fun x y a1 a2 => by
    by_contra hc
    exact a2 ((zpow_le_zpow_right₀ hu.le (by omega)).trans a1)
  exact le_antisymm (key _ _ h3 h2) (key _ _ h1 h4)

/-- The window around the position `j`. -/
noncomputable def win (n g : ℕ) (j : ℤ) (z : ℤ) : ℝ :=
  if (n : ℤ) ^ 4 < j then tl ((j - g : ℤ) : ℝ) z - tl ((j + g : ℤ) : ℝ) z else 0

theorem win_nonneg (g : ℕ) (j z : ℤ) : 0 ≤ win n g j z := by
  unfold win
  split_ifs
  · exact sub_nonneg.mpr (tl_antitone (by exact_mod_cast (by omega : j - g ≤ j + g)) z)
  · exact le_rfl

theorem win_center {g h : ℕ} (hg : 1 ≤ g) (hgh : 4 * (h : ℝ) ≤ (g : ℝ) ^ 2) {j : ℤ}
    (hj : (n : ℤ) ^ 4 < j) : 1 / 2 ≤ ev (1 / 2) h (win n g j) j := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have e : ev (1 / 2) h (win n g j) j = ev (1 / 2) h (tl ((j - g : ℤ) : ℝ)) j
      - ev (1 / 2) h (tl ((j + g : ℤ) : ℝ)) j := by
    rw [← ev_sub]; exact ev_congr (fun z => ite_eq_left hj) h j
  have h1 := cheb_lower (p := 1 / 2) (by norm_num) (by norm_num) h j (j := ((j - g : ℤ) : ℝ)) hg0
    (by push_cast; linarith)
  have h2 := cheb_upper (p := 1 / 2) (by norm_num) (by norm_num) h j (j := ((j + g : ℤ) : ℝ)) hg0
    (by push_cast; linarith)
  have h3 : (h : ℝ) / (g : ℝ) ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [e]; linarith

theorem win_mass (hn : 3 ≤ n) {g : ℕ} (hg : (g : ℤ) ≤ 2 * (n : ℤ) ^ 2) (j : ℤ) :
    ev (1 / 2) (n ^ 6) (win n g j) 0 ≤ 2 * g * (600 / (n : ℝ) ^ 2 * P0 n) := by
  have hP := P0_nonneg n
  by_cases hj : (n : ℤ) ^ 4 < j
  · have e : ev (1 / 2) (n ^ 6) (win n g j) 0 = ft (n ^ 6) (j - g) - ft (n ^ 6) (j + g) := by
      unfold ft; rw [← ev_sub]; exact ev_congr (fun z => ite_eq_left hj) _ _
    rw [e]
    have h1 := interval_le hn (j := j - g) (by omega) (2 * g)
    rw [show j - g + ((2 * g : ℕ) : ℤ) = j + g by push_cast; ring] at h1
    push_cast at h1
    exact h1
  · have e : ev (1 / 2) (n ^ 6) (win n g j) 0 = 0 := by
      have e1 : ∀ z, win n g j z = 0 := fun z => ite_eq_right hj
      exact (ev_congr e1 _ _).trans (ev_const _ 0 _)
    rw [e]; positivity

/-- The tail at a level `(v - κ) n²` above `M`. -/
theorem tail_shift (hn : 3 ≤ n) {v κ : ℝ} (hv : 0 ≤ v) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ev (1 / 2) (n ^ 6) (tl ((n : ℝ) ^ 4 + (v - κ) * (n : ℝ) ^ 2)) 0
      ≤ Real.exp κ * (Real.exp (1 / (n : ℝ) ^ 2) + 600 * (κ + 1 / (n : ℝ) ^ 2))
        * (Real.exp (-v) * P0 n) := by
  have hP := P0_nonneg n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < (n : ℝ) ^ 2 := by positivity
  have hE := Real.exp_pos (1 / (n : ℝ) ^ 2)
  have hE1 : 1 ≤ Real.exp (1 / (n : ℝ) ^ 2) := Real.one_le_exp (by positivity)
  have e0 : Real.exp κ * (Real.exp (1 / (n : ℝ) ^ 2) + 600 * (κ + 1 / (n : ℝ) ^ 2))
      * (Real.exp (-v) * P0 n) = Real.exp (κ - v) * ((Real.exp (1 / (n : ℝ) ^ 2)
        + 600 * (κ + 1 / (n : ℝ) ^ 2)) * P0 n) := by
    rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [e0]
  rcases le_or_gt κ v with h | h
  · set x := ⌈(v - κ) * (n : ℝ) ^ 2⌉₊ with hx
    have h1 := tail_exp (by omega : 1 ≤ n) x
    have h2 : ev (1 / 2) (n ^ 6) (tl ((n : ℝ) ^ 4 + (v - κ) * (n : ℝ) ^ 2)) 0
        = ft (n ^ 6) ((n : ℤ) ^ 4 + x) := by
      rw [ev_tl_real]
      congr 1
      rw [← level_cast, Int.ceil_intCast_add, hx, Int.natCast_ceil_eq_ceil
        (mul_nonneg (by linarith) hq.le)]
    rw [h2]
    refine h1.trans ?_
    have h3 : Real.exp ((1 - x) / (n : ℝ) ^ 2) ≤ Real.exp (κ - v) * Real.exp (1 / (n : ℝ) ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ hq, add_mul, one_div_mul_cancel hq.ne']
      have := Nat.le_ceil ((v - κ) * (n : ℝ) ^ 2)
      linarith
    refine (mul_le_mul_of_nonneg_right h3 hP).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hP) (Real.exp_pos _).le
    have : 0 ≤ 600 * (κ + 1 / (n : ℝ) ^ 2) := by positivity
    linarith
  · set g := ⌈κ * (n : ℝ) ^ 2⌉₊ with hg
    have g1 := Nat.le_ceil (κ * (n : ℝ) ^ 2)
    have g2 := Nat.ceil_lt_add_one (a := κ * (n : ℝ) ^ 2) (by positivity)
    have g3 : g ≤ n ^ 2 := by
      refine Nat.ceil_le.mpr ?_
      push_cast
      exact mul_le_of_le_one_left hq.le hκ1
    have h1 := interval_le hn (j := (n : ℤ) ^ 4 - g) (by
      have : (g : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast g3
      have : 0 ≤ (n : ℤ) ^ 2 := by positivity
      omega) g
    rw [sub_add_cancel] at h1
    have h2 : ev (1 / 2) (n ^ 6) (tl ((n : ℝ) ^ 4 + (v - κ) * (n : ℝ) ^ 2)) 0
        ≤ ft (n ^ 6) ((n : ℤ) ^ 4 - g) := by
      refine ev_mono (by norm_num) (by norm_num) (tl_antitone ?_) _ _
      push_cast
      have := mul_nonneg hv hq.le
      linarith
    have h3 : (g : ℝ) * (600 / (n : ℝ) ^ 2 * P0 n) ≤ 600 * (κ + 1 / (n : ℝ) ^ 2) * P0 n := by
      have a1 := mul_le_mul_of_nonneg_right g2.le (by positivity : 0 ≤ 600 / (n : ℝ) ^ 2 * P0 n)
      refine a1.trans (le_of_eq ?_)
      field_simp
    have h4 : ft (n ^ 6) ((n : ℤ) ^ 4) = P0 n := rfl
    rw [h4] at h1
    have h5 : ft (n ^ 6) ((n : ℤ) ^ 4 - g)
        ≤ (Real.exp (1 / (n : ℝ) ^ 2) + 600 * (κ + 1 / (n : ℝ) ^ 2)) * P0 n := by
      have := mul_le_mul_of_nonneg_right hE1 hP
      linarith
    refine h2.trans (h5.trans ?_)
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by linarith))

end

end StepBarriersAmericanPutExactRate1M
