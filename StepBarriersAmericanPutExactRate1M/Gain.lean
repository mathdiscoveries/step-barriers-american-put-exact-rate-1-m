/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Region

/-!
# The gain from stopping

Let `s > 0`, and let `y > 0` be the depth. The gain of the walk from stopping over waiting for `h`
steps, multiplied by `e^(l y)`, is `1 - (1 - a)^h - call`, where `a = rate s l` is the interest per
step. Let also `0 < l ≤ 1` and `1 ≤ h ≤ 1 / (l δ)`, where `δ = dl s l`. The file shows that this
multiplied gain is at least `a h / 8` if `y ≥ 100 μ(h)`. If moreover `h ≥ 1 / ε²` for
`ε = e^(-70)`, and the gain is nonnegative, then `y + δ h ≥ ε μ(h)`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-- The drift of the walk after the change of probability. -/
noncomputable def dl (s l : ℝ) : ℝ := 2 * pst s l - 1

/-- The expected payoff of the call that is given up by stopping. -/
noncomputable def call (s l : ℝ) (h : ℕ) (y : ℝ) : ℝ :=
  ev (pst s l) h (fun j : ℤ => max (Real.exp (-(s * y)) - Real.exp (-(s * j))) 0) 0

/-- The logarithmic factor `4 - log (l √h)`. -/
noncomputable def Lf (l h : ℝ) : ℝ := 4 - Real.log (l * √h)

/-- The diffusive part of the scale `mu`. -/
noncomputable def ff (l h : ℝ) : ℝ := min h (√(h * Lf l h))

/-- The scale `μ(h)` of the exercise level with `h` steps left. -/
noncomputable def mu (s l h : ℝ) : ℝ := dl s l * h + ff l h

section
variable {s l k : ℝ}

/-- The gain identity. -/
theorem gain_formula (hs : 0 < s) (h : ℕ) {x : ℤ} (hx : k < (x : ℝ)) :
    Real.exp (l * (x - k)) * (wf s l k x - ev (pst s l) h (wf s l k) x)
      = 1 - (1 - rate s l) ^ h - call s l h (x - k) := by
  set y : ℝ := x - k with hy
  have e1 : ev (pst s l) h (wf s l k) x = ev (pst s l) h (fun z => wf s l k (z + x)) 0 := by
    rw [ev_shift, zero_add]
  have e2 : ∀ z : ℤ, Real.exp (l * y) * wf s l k (z + x)
      = (Real.exp (-l * z) - Real.exp (-(s * y)) * Real.exp (-(l + s) * z))
        + Real.exp (-(l + s) * z) * max (Real.exp (-(s * y)) - Real.exp (-(s * (-z : ℤ)))) 0 := by
    intro z
    have a1 : Real.exp (l * y) * Real.exp (-(l * (((z + x : ℤ) : ℝ) - k))) = Real.exp (-l * z) := by
      rw [← Real.exp_add]; congr 1; push_cast; rw [hy]; ring
    have a2 : Real.exp (-(s * (((z + x : ℤ) : ℝ) - k))) = Real.exp (-(s * y)) * Real.exp (-(s * z)) := by
      rw [← Real.exp_add]; congr 1; push_cast; rw [hy]; ring
    have a3 : Real.exp (-(l + s) * z) = Real.exp (-l * z) * Real.exp (-(s * z)) := by
      rw [← Real.exp_add]; congr 1; ring
    have a4 : Real.exp (-(s * z)) * Real.exp (-(s * (-z : ℤ))) = 1 := by
      rw [← Real.exp_add]; push_cast; simp
    rw [wf, ← mul_assoc, a1, a2, a3]
    set U := Real.exp (-(s * y))
    set P := Real.exp (-(s * z))
    set Q := Real.exp (-(s * (-z : ℤ)))
    have hP : 0 < P := Real.exp_pos _
    have a5 : P * max (U - Q) 0 = max (U * P - 1) 0 := by
      rw [mul_max_of_nonneg _ _ hP.le, mul_zero]; congr 1; linear_combination (-1 : ℝ) * a4
    have a6 : max (1 - U * P) 0 = 1 - U * P + max (U * P - 1) 0 := by
      rcases le_total (U * P) 1 with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [a6, mul_assoc _ P, a5]; ring
  have e3 := ev_exp (p := pst s l) (-l) h 0
  have e4 := ev_exp (p := pst s l) (-(l + s)) h 0
  rw [neg_neg, pst_sum] at e3
  have e5 : pst s l * Real.exp (-(l + s)) + (1 - pst s l) * Real.exp (- -(l + s)) = 1 := by
    have := pst_sum' s l
    rw [neg_neg, neg_add, Real.exp_add, Real.exp_add]; linarith
  rw [e5, one_pow] at e4
  have e6 := ev_tilt (p := pst s l) (p' := 1 - pst s l) (M := 1) (τ := -(l + s))
    (by rw [one_mul, one_sub_pst, pst, add_comm l s, Real.exp_neg]; field_simp)
    (by rw [one_mul, sub_sub_cancel, one_sub_pst, pst, neg_neg, add_comm l s]; field_simp)
    (fun z : ℤ => max (Real.exp (-(s * y)) - Real.exp (-(s * (-z : ℤ)))) 0) h 0
  have e7 := ev_neg (p := pst s l)
    (fun j : ℤ => max (Real.exp (-(s * y)) - Real.exp (-(s * j))) 0) h 0
  rw [neg_zero] at e7
  rw [e7] at e6
  rw [mul_sub, exp_mul_wf, e1, ← ev_smul, ev_congr e2, ev_add, ev_sub, ev_smul, e3, e4, e6, call]
  have e8 : gf s k x = 1 - Real.exp (-(s * y)) := by
    refine max_eq_left ?_
    have : Real.exp (-(s * (x - k))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  rw [e8]
  simp only [Int.cast_zero, mul_zero, Real.exp_zero, one_mul, one_pow]
  ring

/-! ## Rates -/

theorem dl_pos (hs : 0 < s) (hl : 0 < l) : 0 < dl s l := by
  have := half_lt_pst hs hl
  unfold dl; linarith

theorem dl_le_one (s l : ℝ) : dl s l ≤ 1 := by
  have := pst_lt_one s l
  unfold dl; linarith

theorem dl_eq (s l : ℝ) : dl s l * (1 + Real.exp (s + l)) = Real.exp (s + l) - 1 := by
  unfold dl pst; field_simp; ring

theorem dl_ge (hs : 0 < s) (hl : 0 < l) : (s + l) / (2 + (s + l)) ≤ dl s l := by
  have h1 := Real.add_one_le_exp (s + l)
  have h2 := dl_eq s l
  have h3 := dl_le_one s l
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem third_le_dl (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1) : l / 3 ≤ dl s l := by
  refine le_trans ?_ (dl_ge hs hl)
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

theorem sum_le_of_dl (hs : 0 < s) (hl : 0 < l) (hd : dl s l ≤ 1 / 10) : s + l ≤ 3 * dl s l := by
  have h1 := dl_ge hs hl
  rw [div_le_iff₀ (by linarith)] at h1
  nlinarith

theorem rate_le (hs : 0 < s) (hl : 0 < l) : rate s l ≤ s * l := by
  have h1 : Real.exp s - 1 ≤ s * Real.exp s := by
    have := Real.add_one_le_exp (-s)
    have e : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos s]
  have h2 : Real.exp l - 1 ≤ l * Real.exp l := by
    have := Real.add_one_le_exp (-l)
    have e : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos l]
  have h3 : 0 ≤ Real.exp l - 1 := by linarith [Real.add_one_le_exp l]
  have h4 := mul_le_mul h1 h2 h3 (by positivity)
  unfold rate
  rw [div_le_iff₀ (by positivity), Real.exp_add]
  nlinarith [mul_pos hs hl]

theorem rate_ge (hs : 0 < s) (hl : 0 < l) (hs1 : s ≤ 1) (hl1 : l ≤ 1) : s * l / 9 ≤ rate s l := by
  have h1 := Real.add_one_le_exp s
  have h2 := Real.add_one_le_exp l
  have h3 : Real.exp (s + l) ≤ 8 := by
    have e : Real.exp (s + l) ≤ Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
    have := Real.exp_one_lt_d9
    have := Real.exp_pos 1
    nlinarith
  unfold rate
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h4 : s * l ≤ (Real.exp s - 1) * (Real.exp l - 1) :=
    mul_le_mul (by linarith) (by linarith) hl.le (by linarith)
  have := mul_pos hs hl
  nlinarith

/-- `a / (l δ) ≤ 3 (1 - e^(-s/l))`. -/
theorem rate_div_le (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1) :
    rate s l / (l * dl s l) ≤ 3 * (1 - Real.exp (-(s / l))) := by
  have hd := dl_pos hs hl
  have hsl : 0 < s + l := by linarith
  have c1 : Real.exp l - 1 ≤ 3 * l := by
    have := Real.add_one_le_exp (-l)
    have e : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp l ≤ 3 := (Real.exp_le_exp.mpr hl1).trans (by linarith [Real.exp_one_lt_d9])
    nlinarith [Real.exp_pos l]
  have c2 : (s + l) * (Real.exp s - 1) ≤ s * (Real.exp (s + l) - 1) := by
    have h1 := Real.add_one_le_exp l
    have h2 := Real.add_one_le_exp (-s)
    have e : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp s * (1 - s) ≤ 1 := by nlinarith [Real.exp_pos s]
    have h4 : s * Real.exp s * (l + 1) ≤ s * Real.exp s * Real.exp l :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [Real.exp_add]
    nlinarith
  have c3 : s / (s + l) ≤ 1 - Real.exp (-(s / l)) := by
    have h1 := Real.add_one_le_exp (s / l)
    have h0 : 0 < s / l := div_pos hs hl
    rw [Real.exp_neg, div_le_iff₀ hsl]
    have h2 : (Real.exp (s / l))⁻¹ ≤ (s / l + 1)⁻¹ := inv_anti₀ (by linarith) h1
    have h3 : (s / l + 1)⁻¹ = l / (s + l) := by field_simp
    have h4 : l / (s + l) * (s + l) = l := by field_simp
    rw [h3] at h2
    nlinarith
  have e1 : rate s l * (1 + Real.exp (s + l)) = (Real.exp s - 1) * (Real.exp l - 1) := by
    unfold rate; field_simp
  have e2 := dl_eq s l
  have hE : 0 < Real.exp (s + l) - 1 := by linarith [Real.add_one_le_exp (s + l)]
  have c4 : rate s l / (l * dl s l) ≤ 3 * (s / (s + l)) := by
    rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hl hd) hsl]
    have h1 : 0 < 1 + Real.exp (s + l) := by positivity
    refine le_of_mul_le_mul_right ?_ h1
    calc rate s l * (s + l) * (1 + Real.exp (s + l))
        = (s + l) * (Real.exp s - 1) * (Real.exp l - 1) := by linear_combination (s + l) * e1
      _ ≤ s * (Real.exp (s + l) - 1) * (3 * l) :=
        mul_le_mul c2 c1 (by linarith [Real.add_one_le_exp l]) (mul_pos hs hE).le
      _ = 3 * s * (l * dl s l) * (1 + Real.exp (s + l)) := by linear_combination (-3 * s * l) * e2
  linarith

theorem pow_le_of_rate (hs : 0 < s) (hl : 0 < l) {h : ℕ} (hh : rate s l * h ≤ 3) :
    rate s l * h / 4 ≤ 1 - (1 - rate s l) ^ h := by
  have ha := rate_pos hs hl
  have h1 : (1 - rate s l) ^ h ≤ Real.exp (-(rate s l * h)) := by
    have := Real.add_one_le_exp (-rate s l)
    calc (1 - rate s l) ^ h ≤ Real.exp (-rate s l) ^ h :=
          pow_le_pow_left₀ (by linarith [rate_lt_one s l]) (by linarith) h
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  set t := rate s l * h with ht
  have ht0 : 0 ≤ t := by positivity
  have h2 : Real.exp (-t) ≤ 1 / (1 + t) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp t])
  have h3 : t / 4 ≤ 1 - 1 / (1 + t) := by
    have : 1 - 1 / (1 + t) = t / (1 + t) := by field_simp; ring
    rw [this]; exact div_le_div_of_nonneg_left ht0 (by linarith) (by linarith)
  linarith

theorem one_sub_pow_le (s l : ℝ) (h : ℕ) :
    1 - (1 - rate s l) ^ h ≤ rate s l * h := by
  have := one_add_mul_le_pow (a := -rate s l) (by linarith [rate_lt_one s l]) h
  rw [← sub_eq_add_neg] at this
  linarith

/-! ## The scale -/

theorem ff_le (l h : ℝ) : ff l h ≤ h := min_le_left _ _

/-- For `1 ≤ h ≤ 1 / (l δ)` the logarithmic factor is at least `3`. -/
theorem three_le_Lf (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1) {h : ℝ} (h1 : 1 ≤ h)
    (hH : l * dl s l * h ≤ 1) : 3 ≤ Lf l h := by
  have hd := third_le_dl hs hl hl1
  have h2 : (l * √h) ^ 2 ≤ 3 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [mul_pos hl hl]
  have h3 : l * √h ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    refine le_of_sq_le_sq ?_ (Real.exp_pos 1).le
    nlinarith
  have h4 : Real.log (l * √h) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (mul_pos hl (Real.sqrt_pos.mpr (by linarith)))]
    exact h3
  unfold Lf; linarith

theorem exp_Lf (hl : 0 < l) {h : ℝ} (hh : 0 < h) : Real.exp (4 - Lf l h) = l * √h := by
  rw [Lf, sub_sub_cancel, Real.exp_log (mul_pos hl (Real.sqrt_pos.mpr hh))]

theorem sqrt_le_ff {h : ℝ} (h1 : 1 ≤ h) (hL : 1 ≤ Lf l h) : √h ≤ ff l h := by
  refine le_min ?_ (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by linarith) hL))
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

theorem sqrt_le_mu (hs : 0 < s) (hl : 0 < l) {h : ℝ} (h1 : 1 ≤ h) (hL : 1 ≤ Lf l h) :
    √h ≤ mu s l h := by
  have := sqrt_le_ff h1 hL
  have := mul_nonneg (dl_pos hs hl).le (by linarith : 0 ≤ h)
  unfold mu; linarith

theorem Lf_sub (hl : 0 < l) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Lf l b = Lf l a - Real.log (√(b / a)) := by
  have h1 := Real.sqrt_pos.mpr ha
  have h2 := Real.sqrt_pos.mpr hb
  rw [Lf, Lf, Real.sqrt_div hb.le, Real.log_div h2.ne' h1.ne', Real.log_mul hl.ne' h1.ne',
    Real.log_mul hl.ne' h2.ne']
  ring

/-- `μ` grows at least like the fourth root. -/
theorem mu_lower (hs : 0 < s) (hl : 0 < l) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hL : 1 ≤ Lf l b) : √(√(b / a)) * mu s l a ≤ mu s l b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set ρ := √(b / a) with hρ
  have hq : 1 ≤ b / a := by rwa [one_le_div ha0]
  have hρ1 : 1 ≤ ρ := Real.one_le_sqrt.mpr hq
  have hρ2 : ρ ^ 2 = b / a := Real.sq_sqrt (by linarith)
  have hb : b = ρ ^ 2 * a := by rw [hρ2]; field_simp
  set σ := √ρ with hσ
  have hσ1 : 1 ≤ σ := Real.one_le_sqrt.mpr hρ1
  have hσ2 : σ ^ 2 = ρ := Real.sq_sqrt (by linarith)
  have hσρ : σ ≤ ρ := by nlinarith
  have hσb : σ ≤ ρ ^ 2 := by nlinarith
  have hLa : Lf l b = Lf l a - Real.log ρ := Lf_sub hl ha0 hb0
  have hlog : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog0 : 0 ≤ Real.log ρ := Real.log_nonneg hρ1
  have k1 : ρ * (a * Lf l a) ≤ b * Lf l b := by
    have e : b * Lf l b = ρ ^ 2 * a * Lf l b := by rw [← hb]
    rw [e]
    have : Lf l a ≤ ρ * Lf l b := by rw [hLa] at hL ⊢; nlinarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ρ * a)
    nlinarith
  have k2 : σ * √(a * Lf l a) ≤ √(b * Lf l b) := by
    rw [hσ, ← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt k1
  have k3 : σ * ff l a ≤ ff l b := by
    unfold ff
    rw [mul_min_of_nonneg _ _ (by linarith)]
    refine min_le_min ?_ k2
    rw [hb]; exact mul_le_mul_of_nonneg_right hσb ha0.le
  have k4 : σ * (dl s l * a) ≤ dl s l * b := by
    rw [hb]
    have := mul_le_mul_of_nonneg_right hσb (mul_pos (dl_pos hs hl) ha0).le
    linarith
  unfold mu; rw [mul_add]; linarith

theorem mu_mono (hs : 0 < s) (hl : 0 < l) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hL : 1 ≤ Lf l b) (hLa : 1 ≤ Lf l a) : mu s l a ≤ mu s l b := by
  refine le_trans ?_ (mu_lower hs hl ha hab hL)
  refine le_mul_of_one_le_left ((Real.sqrt_nonneg a).trans (sqrt_le_mu hs hl ha hLa)) ?_
  exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr ((one_le_div (by linarith)).mpr hab))

/-- One more step at most doubles `μ`. -/
theorem mu_succ_le (hs : 0 < s) (hl : 0 < l) {a : ℝ} (ha : 1 ≤ a) (hLa : 1 ≤ Lf l a) :
    mu s l (a + 1) ≤ 2 * mu s l a := by
  have ha0 : 0 < a := by linarith
  have hd := dl_pos hs hl
  have h1 : Lf l (a + 1) ≤ Lf l a := by
    rw [Lf_sub hl ha0 (by linarith : (0 : ℝ) < a + 1)]
    have : 0 ≤ Real.log (√((a + 1) / a)) :=
      Real.log_nonneg (Real.one_le_sqrt.mpr ((one_le_div ha0).mpr (by linarith)))
    linarith
  have h2 : √((a + 1) * Lf l (a + 1)) ≤ 2 * √(a * Lf l a) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp,
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have : (a + 1) * Lf l (a + 1) ≤ (a + 1) * Lf l a := mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith
  have h3 : ff l (a + 1) ≤ 2 * ff l a := by
    unfold ff
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact min_le_min (by linarith) h2
  unfold mu; nlinarith

/-! ## Deep positions gain -/

theorem call_nonneg (h : ℕ) (y : ℝ) : 0 ≤ call s l h y :=
  ev_nonneg (pst_pos s l).le (pst_lt_one s l).le (fun _ => le_max_right _ _) h 0

/-- No call is given up at depths that cannot be left. -/
theorem call_eq_zero (hs : 0 < s) {h : ℕ} {y : ℝ} (hy : (h : ℝ) ≤ y) : call s l h y = 0 := by
  refine le_antisymm ?_ (call_nonneg h y)
  have := ev_mono_range (pst_pos s l).le (pst_lt_one s l).le
    (f := fun j : ℤ => max (Real.exp (-(s * y)) - Real.exp (-(s * j))) 0) (g := fun _ => 0) h 0
    (fun z _ hz => by
      have hz' : (z : ℝ) ≤ h := by exact_mod_cast (by omega : z ≤ (h : ℤ))
      refine max_le ?_ le_rfl
      have : Real.exp (-(s * y)) ≤ Real.exp (-(s * z)) := Real.exp_le_exp.mpr (by nlinarith)
      linarith)
  rwa [ev_const] at this

/-- At depths `y ≥ 100 μ(h)` the gain multiplied by `e^(l y)` is at least `a h / 8`. -/
theorem gain_of_deep (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1) {h : ℕ} (hh : 1 ≤ h)
    (hH : l * dl s l * h ≤ 1) {y : ℝ} (hy : 100 * mu s l h ≤ y) :
    rate s l * h / 8 ≤ 1 - (1 - rate s l) ^ h - call s l h y := by
  have ha := rate_pos hs hl
  have hd := dl_pos hs hl
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hah : rate s l * h ≤ 3 := by
    have h1 := rate_div_le hs hl hl1
    have h2 : 0 < Real.exp (-(s / l)) := Real.exp_pos _
    rw [div_le_iff₀ (mul_pos hl hd)] at h1
    have h3 : rate s l ≤ 3 * (l * dl s l) := by nlinarith [mul_pos hl hd]
    nlinarith
  have h1 := pow_le_of_rate hs hl hah
  have h0 : 0 ≤ rate s l * h := by positivity
  rcases le_or_gt (h : ℝ) y with hyh | hyh
  · rw [call_eq_zero hs hyh]; linarith
  -- now the diffusive scale is the relevant one
  have hL := three_le_Lf hs hl hl1 hh1 hH
  set L := Lf l h with hLdef
  have hf0 : 0 ≤ ff l h := (Real.sqrt_nonneg _).trans (sqrt_le_ff hh1 (by linarith))
  have hmu : 100 * (dl s l * h) + 100 * ff l h ≤ y := by unfold mu at hy; linarith
  have hdh : 0 ≤ dl s l * h := by positivity
  have hd1 : dl s l ≤ 1 / 100 := by nlinarith
  have hff : ff l h = √(h * L) := by
    unfold ff
    refine min_eq_right ?_
    by_contra hc
    have : ff l h = h := min_eq_left (not_le.mp hc).le
    linarith
  set f := ff l h with hfdef
  have hf2 : f ^ 2 = h * L := by rw [hff]; exact Real.sq_sqrt (by nlinarith)
  have hsq : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (by linarith)
  have hsq0 : 0 < √(h : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hfs : √(h : ℝ) ≤ f := sqrt_le_ff hh1 (by linarith)
  have hfp : 0 < f := lt_of_lt_of_le hsq0 hfs
  have hsl := sum_le_of_dl hs hl (by linarith)
  have hs1 : s ≤ 1 := by linarith
  -- the call is dominated by the expected excess
  have c1 : call s l h y ≤ s * ev (pst s l) h (fun z : ℤ => max ((z : ℝ) - y) 0) 0 := by
    rw [← ev_smul]
    refine ev_mono (pst_pos s l).le (pst_lt_one s l).le (fun z => ?_) h 0
    refine max_le ?_ (mul_nonneg hs.le (le_max_right _ _))
    rcases le_total (z : ℝ) y with hz | hz
    · have : Real.exp (-(s * y)) ≤ Real.exp (-(s * z)) := Real.exp_le_exp.mpr (by nlinarith)
      exact (by linarith : _ ≤ (0 : ℝ)).trans (mul_nonneg hs.le (le_max_right _ _))
    · rw [max_eq_left (by linarith)]
      have e : Real.exp (-(s * z)) = Real.exp (-(s * y)) * Real.exp (-(s * (z - y))) := by
        rw [← Real.exp_add]; congr 1; ring
      have d1 := Real.add_one_le_exp (-(s * (z - y)))
      have d2 : Real.exp (-(s * y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have d3 := Real.exp_pos (-(s * y))
      rw [e]
      have d4 : 0 ≤ s * (z - y) := mul_nonneg hs.le (by linarith)
      nlinarith
  have hθ : 0 < 2 * f / h := by positivity
  have c2 := ev_excess_le hθ (half_lt_pst hs hl).le (pst_lt_one s l).le h 0 y
  have c3 : 2 * f / h * (((0 : ℤ) : ℝ) + (2 * pst s l - 1) * h - y) + (2 * f / h) ^ 2 / 2 * h
      ≤ -(198 * L) := by
    have e1 : (2 * f / h) ^ 2 / 2 * h = 2 * L := by
      rw [div_pow, mul_pow, hf2]; field_simp
    have e2 : ((0 : ℤ) : ℝ) + (2 * pst s l - 1) * h - y ≤ -(100 * f) := by
      have : (2 * pst s l - 1) * h = dl s l * h := rfl
      rw [this]; push_cast; linarith
    have e3 := mul_le_mul_of_nonneg_left e2 hθ.le
    have e4 : 2 * f / h * -(100 * f) = -(200 * L) := by
      rw [show 2 * f / h * -(100 * f) = -(200 * (f ^ 2 / h)) by ring, hf2]; field_simp
    linarith
  have c4 : (2 * f / h)⁻¹ ≤ √h := by
    rw [inv_div, div_le_iff₀ (by positivity)]; nlinarith
  have c5 : call s l h y ≤ s * (√h * Real.exp (-(198 * L))) :=
    c1.trans (mul_le_mul_of_nonneg_left (c2.trans (mul_le_mul c4 (Real.exp_le_exp.mpr c3)
      (Real.exp_pos _).le (Real.sqrt_nonneg _))) hs.le)
  have c6 : 72 * Real.exp (-(198 * L)) ≤ l * √h := by
    rw [← exp_Lf hl (by linarith : (0 : ℝ) < h), ← hLdef]
    have : Real.exp (4 - L) = Real.exp (4 + 197 * L) * Real.exp (-(198 * L)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4 + 197 * L)])
      (Real.exp_pos _).le
  have c7 := rate_ge hs hl hs1 hl1
  have c8 : s * (√h * Real.exp (-(198 * L))) ≤ rate s l * h / 8 := by
    have d1 := mul_le_mul_of_nonneg_left c6 (mul_pos hs hsq0).le
    have d2 := mul_le_mul_of_nonneg_right c7 (by linarith : (0 : ℝ) ≤ h)
    have d3 : s * √h * (l * √h) = s * l * h := by linear_combination (s * l) * hsq
    linarith
  linarith

/-! ## Shallow positions lose -/

theorem half_le_tanh {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : τ / 2 ≤ Real.tanh τ := by
  have hc := Real.cosh_pos τ
  have h2 : Real.cosh τ ≤ 2 := by
    refine (Real.cosh_le_exp_half_sq τ).trans ?_
    have h3 : Real.exp (τ ^ 2 / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by nlinarith)
    have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have := Real.exp_one_lt_d9
    have := Real.exp_pos (1 / 2)
    nlinarith
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ hc]
  have := Real.self_le_sinh_iff.mpr h0
  nlinarith

theorem tanh_le_self' {τ : ℝ} (h0 : 0 ≤ τ) : Real.tanh τ ≤ τ := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos τ)]; exact sinh_le_mul_cosh h0

/-- The small constant `e^(-70)`. -/
noncomputable def ep : ℝ := Real.exp (-70)

theorem ep_pos : 0 < ep := Real.exp_pos _

theorem ep_le : ep ≤ 1 / 100000 := by
  have h1 : Real.exp (-70) = (Real.exp 1 ^ 70)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num
  have h2 : (2 : ℝ) ^ 70 ≤ Real.exp 1 ^ 70 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 70
  rw [ep, h1, inv_le_comm₀ (by positivity) (by norm_num)]
  refine le_trans ?_ h2; norm_num

set_option maxHeartbeats 2000000 in
/-- If stopping at depth `y > 0` is no worse than waiting for `h ≥ 1 / ε²` steps, then
`y + δ h ≥ ε μ(h)`. -/
theorem deep_of_gain (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1) {h : ℕ}
    (hh : 1 ≤ ep ^ 2 * h) (hH : l * dl s l * h ≤ 1) {y : ℝ} (hy : 0 < y)
    (hG : 0 ≤ 1 - (1 - rate s l) ^ h - call s l h y) :
    ep * mu s l h ≤ y + dl s l * h := by
  by_contra hc
  rw [not_le] at hc
  have he := ep_pos
  have he1 := ep_le
  have hd := dl_pos hs hl
  have hh1 : (1 : ℝ) ≤ h := by
    have : ep ^ 2 ≤ 1 := by nlinarith
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    nlinarith
  have hL := three_le_Lf hs hl hl1 hh1 hH
  set L := Lf l h with hLdef
  set f := ff l h with hfdef
  have hsq : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (by linarith)
  set r := √(h : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr1 : 1 ≤ ep * r := by
    refine le_of_sq_le_sq ?_ (mul_pos he hr0).le
    rw [mul_pow, hsq, one_pow]; exact hh
  have hfh : f ≤ h := ff_le l h
  have hf0 : 0 < f := lt_of_lt_of_le hr0 (sqrt_le_ff hh1 (by linarith))
  set q := √L with hq
  have hq2 : q ^ 2 = L := Real.sq_sqrt (by linarith)
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hfq : f ≤ r * q := by
    rw [hr, hq, ← Real.sqrt_mul (by linarith)]; exact min_le_right _ _
  have hdh : 0 < dl s l * h := by positivity
  have hmu : y + dl s l * h < ep * (dl s l * h) + ep * f := by unfold mu at hc; linarith
  have hedh : ep * (dl s l * h) ≤ dl s l * h / 2 := by
    have := mul_le_mul_of_nonneg_right he1 hdh.le
    linarith
  have hyf : y < ep * f := by linarith
  have hdf : dl s l * h < 2 * ep * f := by linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have hd1 : dl s l ≤ 2 * ep := by
    refine le_of_mul_le_mul_right ?_ hh0
    have := mul_le_mul_of_nonneg_left hfh (by positivity : 0 ≤ 2 * ep)
    linarith
  have hsl := sum_le_of_dl hs hl (by linarith)
  have hslr : (s + l) * r ≤ 6 * ep * q := by
    have h1 := mul_le_mul_of_nonneg_right hsl hh0.le
    have h3 := mul_le_mul_of_nonneg_left hfq (by positivity : 0 ≤ 6 * ep)
    have h2 : (s + l) * r * r ≤ 6 * ep * q * r := by
      have : (s + l) * r * r = (s + l) * h := by rw [← hsq]; ring
      linarith
    exact le_of_mul_le_mul_right h2 hr0
  have hsr : s * r ≤ 6 * ep * q := by linarith [mul_pos hl hr0]
  have hlr : l * r ≤ 6 * ep * q := by linarith [mul_pos hs hr0]
  have hyr : y ≤ ep * q * r := by
    have := mul_le_mul_of_nonneg_left hfq he.le
    linarith
  -- the lower bound for the tail
  set τ := 2 * (y + 3 * r) / h with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτh : τ * h = 2 * (y + 3 * r) := by rw [hτ]; field_simp
  have hrh : r ≤ ep * h := by
    have := mul_le_mul_of_nonneg_right hr1 hr0.le
    have e : ep * r * r = ep * h := by rw [← hsq]; ring
    linarith
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one hh0]
    have h1 := mul_le_mul_of_nonneg_left hfh he.le
    have h2 := mul_le_mul_of_nonneg_right he1 hh0.le
    linarith
  have t1 := fair_tail_ge hτ0 h
  have t2 := half_le_tanh hτ0 hτ1
  have t3 := tanh_le_self' hτ0
  rw [← hr] at t1
  have t4 : y + r ≤ h * Real.tanh τ - 2 * r := by
    have := mul_le_mul_of_nonneg_left t2 hh0.le
    linarith
  have t5 : τ * (h * Real.tanh τ + 2 * r) ≤ 62 + 18 * ep ^ 2 * L := by
    have h1 : τ * (h * Real.tanh τ + 2 * r) ≤ τ * (h * τ + 2 * r) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left t3 hh0.le]) hτ0
    refine h1.trans ?_
    have h2 : τ * r = 2 * (y / r + 3) := by
      rw [hτ, ← hsq]; field_simp
    have h3 : τ * (h * τ + 2 * r) = (τ * r) ^ 2 + 2 * (τ * r) := by rw [← hsq]; ring
    rw [h3, h2]
    have h4 : y / r ≤ ep * q := by rw [div_le_iff₀ hr0]; exact hyr
    have h5 : 0 ≤ y / r := by positivity
    have h6 : (y / r) ^ 2 ≤ ep ^ 2 * L := by rw [← hq2, ← mul_pow]; exact pow_le_pow_left₀ h5 h4 2
    linarith [sq_nonneg (y / r - 1)]
  have t6 : 3 / 4 * Real.exp (-(62 + 18 * ep ^ 2 * L)) ≤ ev (pst s l) h (tl (y + r)) 0 := by
    refine le_trans ?_ ((ev_mono (by norm_num) (by norm_num) (tl_antitone t4) h 0).trans
      (ev_mono_prob (by norm_num) (half_lt_pst hs hl).le (pst_lt_one s l).le (tl_monotone _) h 0))
    refine le_trans ?_ t1
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc Real.exp (-(62 + 18 * ep ^ 2 * L))
        ≤ Real.exp (-(τ * (h * Real.tanh τ + 2 * r))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (Real.one_le_cosh τ))
  -- the lower bound for the call
  have t7 : (Real.exp (-(s * y)) - Real.exp (-(s * (y + r)))) * ev (pst s l) h (tl (y + r)) 0
      ≤ call s l h y := by
    rw [← ev_smul]
    refine ev_mono (pst_pos s l).le (pst_lt_one s l).le (fun z => ?_) h 0
    rcases le_or_gt (y + r) z with hz | hz
    · rw [tl_of_le hz, mul_one]
      refine le_trans ?_ (le_max_left _ _)
      have : Real.exp (-(s * z)) ≤ Real.exp (-(s * (y + r))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hz hs.le))
      linarith
    · rw [tl_of_lt hz, mul_zero]; exact le_max_right _ _
  have hsr0 : 0 < s * r := mul_pos hs hr0
  have t8 : s * r * Real.exp (-(6 * ep * L + 6 * ep ^ 2 * L))
      ≤ Real.exp (-(s * y)) - Real.exp (-(s * (y + r))) := by
    have h1 : Real.exp (-(s * (y + r))) = Real.exp (-(s * y)) * Real.exp (-(s * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : s * r * Real.exp (-(s * r)) ≤ 1 - Real.exp (-(s * r)) := by
      have h3 := Real.add_one_le_exp (s * r)
      have e : Real.exp (s * r) * Real.exp (-(s * r)) = 1 := by rw [← Real.exp_add]; simp
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(s * r))).le
      linarith
    have h4 : s * y ≤ 6 * ep ^ 2 * L := by
      calc s * y ≤ s * (ep * q * r) := mul_le_mul_of_nonneg_left hyr hs.le
        _ = ep * q * (s * r) := by ring
        _ ≤ ep * q * (6 * ep * q) := mul_le_mul_of_nonneg_left hsr (by positivity)
        _ = 6 * ep ^ 2 * L := by rw [← hq2]; ring
    have h5 : s * r ≤ 6 * ep * L := by
      refine hsr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h6 : 1 ≤ q := Real.one_le_sqrt.mpr (by linarith)
      have h7 := mul_le_mul_of_nonneg_left h6 hq0.le
      rw [← hq2]; linarith
    have h6 : Real.exp (-(6 * ep * L + 6 * ep ^ 2 * L))
        ≤ Real.exp (-(s * y)) * Real.exp (-(s * r)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h7 := mul_le_mul_of_nonneg_left h6 hsr0.le
    have h8 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(s * y))).le
    rw [h1]; linarith
  have t9 := one_sub_pow_le s l h
  have t10 := mul_le_mul_of_nonneg_right (rate_le hs hl) hh0.le
  have t11 : s * r * Real.exp (-(6 * ep * L + 6 * ep ^ 2 * L))
      * (3 / 4 * Real.exp (-(62 + 18 * ep ^ 2 * L))) ≤ s * r * (l * r) := by
    have h1 := mul_le_mul t8 t6 (by positivity)
      ((mul_nonneg hsr0.le (Real.exp_pos _).le).trans t8)
    have h2 : s * r * (l * r) = s * l * h := by rw [← hsq]; ring
    rw [h2]; linarith
  have t12 : 3 / 4 * Real.exp (-(62 + 6 * ep * L + 24 * ep ^ 2 * L)) ≤ l * r := by
    have h1 : s * r * Real.exp (-(6 * ep * L + 6 * ep ^ 2 * L))
        * (3 / 4 * Real.exp (-(62 + 18 * ep ^ 2 * L)))
        = s * r * (3 / 4 * Real.exp (-(62 + 6 * ep * L + 24 * ep ^ 2 * L))) := by
      rw [show -(62 + 6 * ep * L + 24 * ep ^ 2 * L)
        = -(6 * ep * L + 6 * ep ^ 2 * L) + -(62 + 18 * ep ^ 2 * L) by ring, Real.exp_add]
      ring
    rw [h1] at t11
    exact le_of_mul_le_mul_left t11 hsr0
  have hlrL : l * r = Real.exp (4 - L) := (exp_Lf hl hh0).symm
  have hexp1 : Real.exp (-1) ≤ 3 / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hL68 : L ≤ 68 := by
    have h1 : Real.exp (-(63 + 6 * ep * L + 24 * ep ^ 2 * L)) ≤ Real.exp (4 - L) := by
      rw [← hlrL]
      refine le_trans ?_ t12
      rw [show -(63 + 6 * ep * L + 24 * ep ^ 2 * L)
        = -1 + -(62 + 6 * ep * L + 24 * ep ^ 2 * L) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
    have h2 := Real.exp_le_exp.mp h1
    have h3 : ep ^ 2 * L ≤ ep * L := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have := mul_le_mul_of_nonneg_left he1 he.le
      rw [sq]; linarith
    have h4 : ep * L ≤ 1 / 100000 * L := mul_le_mul_of_nonneg_right he1 (by linarith)
    linarith
  have hq9 : q ≤ 9 := by
    rw [hq, Real.sqrt_le_left (by norm_num)]; linarith
  have h1 : Real.exp (-64) ≤ l * r := by rw [hlrL]; exact Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-64) = Real.exp 6 * ep := by rw [ep, ← Real.exp_add]; norm_num
  have h3 : (64 : ℝ) ≤ Real.exp 6 := by
    have : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
  have h4 := mul_le_mul_of_nonneg_right h3 he.le
  have h5 := mul_le_mul_of_nonneg_left hq9 he.le
  linarith

end

end StepBarriersAmericanPutExactRate1M
