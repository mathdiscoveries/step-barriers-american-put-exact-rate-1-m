/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp

/-!
# The constants `c_m`

The defect `1 - ∑ (1/2) (v_i² - v_{i-1}²) e^(-v_i)` is the sum of the defects of the single steps
and of the tail `(1 + v_m) e^(-v_m)`. This gives `c_m ≤ 1 - e^(-3) / m` for `m ≥ 1`, and
`m (1 - c_m) ≥ π - ε` for every `ε > 0` and all large `m`. For every `ε > 0` the file also finds
some `m ≥ 1` with `c_m ≥ 1 - ε`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

open MeasureTheory Filter Topology

/-- The sum in the definition of `stepConst`. -/
noncomputable def stepSum {m : ℕ} (v : Fin (m + 1) → ℝ) : ℝ :=
  ∑ i : Fin m, 1 / 2 * (v i.succ ^ 2 - v i.castSucc ^ 2) * Real.exp (-v i.succ)

/-- The defect of one step from `a` to `b`, which is `∫_a^b v (e^(-v) - e^(-b)) dv`. -/
noncomputable def defect (a b : ℝ) : ℝ :=
  (1 + a) * Real.exp (-a) - (1 + b) * Real.exp (-b)
    - 1 / 2 * (b ^ 2 - a ^ 2) * Real.exp (-b)

theorem le_defect {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.exp (-b) * (b - a) ^ 2 / 2 ≤ defect a b := by
  have h1 := Real.quadratic_le_exp_of_nonneg (sub_nonneg.mpr hab)
  have h2 : Real.exp (-a) = Real.exp (b - a) * Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + a)
  have h5 : a * (b - a) ^ 2 / 2 + (1 + b) + 1 / 2 * (b ^ 2 - a ^ 2)
      ≤ (1 + a) * Real.exp (b - a) := by
    refine le_trans (le_of_eq ?_) h4; ring
  have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-b)).le
  rw [defect, h2]
  linarith

theorem defect_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ defect a b :=
  le_trans (div_nonneg (mul_nonneg (mul_nonneg ha (Real.exp_pos _).le) (sq_nonneg _))
    zero_le_two) (le_defect ha hab)

theorem defect_self (a : ℝ) : defect a a = 0 := by simp [defect]

theorem defect_add {a c b : ℝ} (ha : 0 ≤ a) (h1 : a ≤ c) (h2 : c ≤ b) :
    defect a c + defect c b ≤ defect a b := by
  have h3 : Real.exp (-b) ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith)
  have h4 : 0 ≤ (c ^ 2 - a ^ 2) * (Real.exp (-c) - Real.exp (-b)) :=
    mul_nonneg (by nlinarith) (by linarith)
  simp only [defect]
  linarith

theorem defect_mono {a a' b' b : ℝ} (ha : 0 ≤ a) (h1 : a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ b) :
    defect a' b' ≤ defect a b := by
  have e1 := defect_add ha h1 (h2.trans h3)
  have e2 := defect_add (ha.trans h1) h2 h3
  have e3 := defect_nonneg ha h1
  have e4 := defect_nonneg ((ha.trans h1).trans h2) h3
  linarith

/-- For `η ≤ V`, the point of `[η, V]` nearest to `x`. -/
noncomputable def clip (η V x : ℝ) : ℝ := max η (min V x)

theorem clip_mono (η V : ℝ) : Monotone (clip η V) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem defect_clip {η V a b : ℝ} (hV : η ≤ V) (ha : 0 ≤ a) (hab : a ≤ b) :
    defect (clip η V a) (clip η V b) ≤ defect a b := by
  rcases le_total b η with h1 | h1
  · have e1 : clip η V a = η := max_eq_left ((min_le_right _ _).trans (hab.trans h1))
    have e2 : clip η V b = η := max_eq_left ((min_le_right _ _).trans h1)
    rw [e1, e2, defect_self]; exact defect_nonneg ha hab
  rcases le_total V a with h2 | h2
  · have e1 : clip η V a = V := by rw [clip, min_eq_left h2, max_eq_right hV]
    have e2 : clip η V b = V := by rw [clip, min_eq_left (h2.trans hab), max_eq_right hV]
    rw [e1, e2, defect_self]; exact defect_nonneg ha hab
  · refine defect_mono ha ?_ (clip_mono η V hab) ?_
    · rw [clip, min_eq_right h2]; exact le_max_right _ _
    · exact max_le h1 (min_le_right _ _)

theorem sum_telescope {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (f i.castSucc - f i.succ) = f 0 - f (Fin.last m) := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_castSucc f, Fin.sum_univ_succ f]

theorem one_sub_stepSum {m : ℕ} (v : Fin (m + 1) → ℝ) (h0 : v 0 = 0) :
    1 - stepSum v = ∑ i : Fin m, defect (v i.castSucc) (v i.succ)
      + (1 + v (Fin.last m)) * Real.exp (-v (Fin.last m)) := by
  have h := sum_telescope fun i => (1 + v i) * Real.exp (-v i)
  simp only [h0, neg_zero, Real.exp_zero, add_zero, mul_one] at h
  simp only [defect, stepSum]
  rw [Finset.sum_sub_distrib, h]
  ring

/-- The defect is at least that of the partition of `[η, V]` cut by the points `v i`. -/
theorem clip_le_one_sub {m : ℕ} {v : Fin (m + 1) → ℝ} (h0 : v 0 = 0) (hv : Monotone v)
    {η V : ℝ} (hη : 0 ≤ η) (hV : η ≤ V) :
    ∑ i : Fin m, defect (clip η V (v i.castSucc)) (clip η V (v i.succ))
      + defect (clip η V (v (Fin.last m))) V ≤ 1 - stepSum v := by
  have hnn : ∀ i, 0 ≤ v i := fun i => h0 ▸ hv (Fin.zero_le i)
  rw [one_sub_stepSum v h0]
  refine add_le_add (Finset.sum_le_sum fun i _ =>
    defect_clip hV (hnn _) (hv (Fin.castSucc_le_succ i))) ?_
  set x := v (Fin.last m) with hx
  have hx0 : 0 ≤ x := hnn _
  have hpos : 0 ≤ (1 + x) * Real.exp (-x) := mul_nonneg (by linarith) (Real.exp_pos _).le
  rcases le_total V x with h | h
  · rw [clip, min_eq_left h, max_eq_right hV, defect_self]; exact hpos
  · have h2 : defect (clip η V x) V ≤ defect x V := by
      refine defect_mono hx0 ?_ (max_le hV (min_le_left _ _)) le_rfl
      rw [clip, min_eq_right h]; exact le_max_right _ _
    refine h2.trans ?_
    have h3 : 0 ≤ (1 + V) * Real.exp (-V) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have h4 : 0 ≤ 1 / 2 * (V ^ 2 - x ^ 2) * Real.exp (-V) :=
      mul_nonneg (by nlinarith) (Real.exp_pos _).le
    rw [defect]; linarith

/-- The Cauchy–Schwarz inequality for a sum of `m` terms and one more term. -/
theorem sq_add_le {m : ℕ} (hm : 1 ≤ m) (y : Fin m → ℝ) (z : ℝ) :
    (∑ i, y i + z) ^ 2 ≤ ((m : ℝ) + 1) * (∑ i, y i ^ 2 + z ^ 2) := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := y)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set A := ∑ i, y i
  set B := ∑ i, y i ^ 2
  have h2 : 2 * A * z ≤ A ^ 2 / m + m * z ^ 2 := by
    have : 0 ≤ (A - m * z) ^ 2 / m := div_nonneg (sq_nonneg _) hm'.le
    have e : (A - m * z) ^ 2 / m = A ^ 2 / m - 2 * A * z + m * z ^ 2 := by field_simp; ring
    linarith
  have h3 : A ^ 2 / m ≤ B := by rw [div_le_iff₀ hm']; linarith
  nlinarith

theorem stepConst_le {m : ℕ} {c : ℝ}
    (h : ∀ v : Fin (m + 1) → ℝ, v 0 = 0 → Monotone v → stepSum v ≤ c) : stepConst m ≤ c := by
  refine csSup_le ⟨_, fun _ => 0, rfl, monotone_const, rfl⟩ ?_
  rintro x ⟨v, h0, hv, rfl⟩
  exact h v h0 hv

theorem stepSum_le_stepConst {m : ℕ} (v : Fin (m + 1) → ℝ) (h0 : v 0 = 0) (hv : Monotone v) :
    stepSum v ≤ stepConst m := by
  refine le_csSup ⟨1, ?_⟩ ⟨v, h0, hv, rfl⟩
  rintro x ⟨v, h0, hv, rfl⟩
  exact step_sum_le_one v h0 hv

/-- `c_m ≤ 1 - e^(-3) / m` for every `m ≥ 1`. -/
theorem stepConst_le_one_sub {m : ℕ} (hm : 1 ≤ m) :
    stepConst m ≤ 1 - Real.exp (-3) / (m : ℝ) := by
  refine stepConst_le fun v h0 hv => ?_
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := clip_le_one_sub h0 hv (η := 1) (V := 3) zero_le_one (by norm_num)
  have key : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 3 →
      Real.exp (-3) / 2 * (b - a) ^ 2 ≤ defect a b := by
    intro a b ha hab hb
    refine le_trans ?_ (le_defect (by linarith) hab)
    have e1 : Real.exp (-3) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (-3) ≤ a * Real.exp (-b) := by nlinarith [Real.exp_pos (-3)]
    have := mul_le_mul_of_nonneg_right e2 (sq_nonneg (b - a))
    linarith
  have hc1 : ∀ x, 1 ≤ clip 1 3 x := fun x => le_max_left _ _
  have hc3 : ∀ x, clip 1 3 x ≤ 3 := fun x => max_le (by norm_num) (min_le_left _ _)
  have h2 : Real.exp (-3) / 2 * (∑ i : Fin m, (clip 1 3 (v i.succ) - clip 1 3 (v i.castSucc)) ^ 2
      + (3 - clip 1 3 (v (Fin.last m))) ^ 2) ≤ 1 - stepSum v := by
    refine le_trans ?_ h1
    rw [mul_add, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun i _ =>
      key _ _ (hc1 _) (clip_mono 1 3 (hv (Fin.castSucc_le_succ i))) (hc3 _))
      (key _ _ (hc1 _) (hc3 _) le_rfl)
  have h3 := sq_add_le hm (fun i => clip 1 3 (v i.succ) - clip 1 3 (v i.castSucc))
    (3 - clip 1 3 (v (Fin.last m)))
  have h4 : ∑ i : Fin m, (clip 1 3 (v i.succ) - clip 1 3 (v i.castSucc))
      + (3 - clip 1 3 (v (Fin.last m))) = 2 := by
    have e := sum_telescope fun i => -clip 1 3 (v i)
    have e0 : clip 1 3 (v 0) = 1 := by rw [h0]; norm_num [clip]
    simp only [neg_sub_neg, e0] at e
    rw [e]; ring
  rw [h4] at h3
  have h5 : Real.exp (-3) / m ≤ Real.exp (-3) / 2 * (2 ^ 2 / ((m : ℝ) + 1)) := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 ≤ 2 / ((m : ℝ) + 1) * m := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
    have e : Real.exp (-3) / 2 * (2 ^ 2 / ((m : ℝ) + 1)) * m
        = Real.exp (-3) * (2 / ((m : ℝ) + 1) * m) := by ring
    rw [e]; exact le_mul_of_one_le_right (Real.exp_pos _).le this
  have h6 := mul_le_mul_of_nonneg_left ((div_le_iff₀' (by linarith : (0 : ℝ) < (m : ℝ) + 1)).mpr h3)
    (by positivity : 0 ≤ Real.exp (-3) / 2)
  linarith

/-! ## A lower bound for the lower limit -/

/-- The function `√v e^(-v/2)`. -/
noncomputable def psi (v : ℝ) : ℝ := v ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 * v))

theorem psi_continuous : Continuous psi :=
  (Real.continuous_rpow_const (by norm_num)).mul (by fun_prop)

theorem psi_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ psi v :=
  mul_nonneg (Real.rpow_nonneg hv _) (Real.exp_pos _).le

theorem integral_psi : ∫ v in Set.Ioi (0 : ℝ), psi v = √(2 * Real.pi) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (r := 1 / 2) (by norm_num)
    (by norm_num)
  have e : ∀ v : ℝ, psi v = v ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 / 2 * v)) := fun v => by
    rw [psi]; norm_num
  simp only [e]
  rw [h, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.rpow_add_one (by norm_num), ← Real.sqrt_eq_rpow,
    show (1 / (1 / 2) : ℝ) = 2 by norm_num, Real.sqrt_mul (by norm_num)]
  ring

theorem exists_interval_psi {ε : ℝ} (hε : 0 < ε) :
    ∃ η V : ℝ, 0 < η ∧ η < V ∧ √(2 * Real.pi) - ε ≤ ∫ v in η..V, psi v := by
  have hint : IntegrableOn psi (Set.Ioi 0) := by
    refine MeasureTheory.Integrable.of_integral_ne_zero ?_
    rw [integral_psi]; positivity
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  rw [integral_psi] at h1
  obtain ⟨V, hV1, hV⟩ := ((h1.eventually (lt_mem_nhds
    (show √(2 * Real.pi) - ε / 2 < √(2 * Real.pi) by linarith))).and
    (eventually_gt_atTop (1 : ℝ))).exists
  have hη : 0 < min 1 (ε / 2) := lt_min one_pos (by linarith)
  refine ⟨min 1 (ε / 2), V, hη, lt_of_le_of_lt (min_le_left _ _) hV, ?_⟩
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (psi_continuous.intervalIntegrable (μ := volume) 0 (min 1 (ε / 2)))
    (psi_continuous.intervalIntegrable (μ := volume) (min 1 (ε / 2)) V)
  have h3 : ∫ v in (0 : ℝ)..(min 1 (ε / 2)), psi v ≤ ∫ _ in (0 : ℝ)..(min 1 (ε / 2)), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hη.le (psi_continuous.intervalIntegrable _ _)
      (by simp) fun x hx => ?_
    have a1 : x ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one hx.1 (hx.2.trans (min_le_left _ _)) (by norm_num)
    have a2 : Real.exp (-(1 / 2 * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    exact (mul_le_mul a1 a2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h3
  have h4 := min_le_right (1 : ℝ) (ε / 2)
  simp only [id] at hV1
  linarith

theorem integral_psi_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ v in a..b, psi v ∧ (∫ v in a..b, psi v) ^ 2 ≤ b * Real.exp (-a) * (b - a) ^ 2 := by
  have h0 : 0 ≤ ∫ v in a..b, psi v :=
    intervalIntegral.integral_nonneg hab fun x hx => psi_nonneg (ha.trans hx.1)
  refine ⟨h0, ?_⟩
  have h1 : ∫ v in a..b, psi v ≤ ∫ _ in a..b, √b * Real.exp (-(1 / 2 * a)) := by
    refine intervalIntegral.integral_mono_on hab (psi_continuous.intervalIntegrable _ _)
      (by simp) fun x hx => ?_
    rw [psi, ← Real.sqrt_eq_rpow]
    exact mul_le_mul (Real.sqrt_le_sqrt hx.2) (Real.exp_le_exp.mpr (by linarith [hx.1]))
      (Real.exp_pos _).le (Real.sqrt_nonneg _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 := pow_le_pow_left₀ h0 h1 2
  have h3 : ((b - a) * (√b * Real.exp (-(1 / 2 * a)))) ^ 2 = b * Real.exp (-a) * (b - a) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (ha.trans hab), ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * -(1 / 2 * a) = -a by push_cast; ring]; ring
  rwa [h3] at h2

set_option maxHeartbeats 1000000 in
-- the proof handles the long and the short pieces of one partition together
/-- For every `ε > 0` and all large `m`, `m (1 - c_m) ≥ π - ε`. -/
theorem pi_le_stepConst {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m → Real.pi - ε ≤ (m : ℝ) * (1 - stepConst m) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  wlog hε1 : ε ≤ 1 generalizing ε
  · obtain ⟨M, h1, h2⟩ := this one_pos le_rfl
    exact ⟨M, h1, fun m hm => by linarith [h2 m hm]⟩
  -- the interval and the mesh
  have hs2 : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(2 * Real.pi) := Real.sqrt_nonneg _
  have hs3 : √(2 * Real.pi) ≤ 3 := by nlinarith
  obtain ⟨η, V, hη, hηV, hI⟩ := exists_interval_psi (ε := ε / 24) (by linarith)
  set I := ∫ v in η..V, psi v with hIdef
  have hs1 : 1 ≤ √(2 * Real.pi) := by nlinarith
  have hI2 : Real.pi - ε / 8 ≤ I ^ 2 / 2 := by nlinarith
  set Δ : ℝ := min (ε / 32) (η * (ε / 32)) with hΔ
  have hΔ0 : 0 < Δ := lt_min (by linarith) (by positivity)
  set c0 : ℝ := η * Real.exp (-V) * Δ ^ 2 / 2 with hc0
  have hc0pos : 0 < c0 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (max (4 / c0) (32 / ε))
  refine ⟨max M 1, le_max_right _ _, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmM : (M : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hmc : 4 / c0 ≤ m := (le_max_left _ _).trans (hM.trans hmM)
  have hmε : 32 / ε ≤ m := (le_max_right _ _).trans (hM.trans hmM)
  rw [div_le_iff₀ hc0pos] at hmc
  rw [div_le_iff₀ hε] at hmε
  have goal : ∀ v : Fin (m + 1) → ℝ, v 0 = 0 → Monotone v →
      (Real.pi - ε) / m ≤ 1 - stepSum v := by
    intro v h0 hv
    have h1 := clip_le_one_sub h0 hv hη.le hηV.le
    have hcl : ∀ x, η ≤ clip η V x := fun x => le_max_left _ _
    have hcu : ∀ x, clip η V x ≤ V := fun x => max_le hηV.le (min_le_left _ _)
    have hstep : ∀ i : Fin m, clip η V (v i.castSucc) ≤ clip η V (v i.succ) := fun i =>
      clip_mono η V (hv (Fin.castSucc_le_succ i))
    -- a long piece is enough by itself
    have long : ∀ a b : ℝ, η ≤ a → a ≤ b → b ≤ V → Δ < b - a → c0 ≤ defect a b := by
      intro a b ha hab hb hd
      refine le_trans ?_ (le_defect (hη.le.trans ha) hab)
      have e1 : Real.exp (-V) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
      have e2 : η * Real.exp (-V) ≤ a * Real.exp (-b) :=
        mul_le_mul ha e1 (Real.exp_pos _).le (hη.le.trans ha)
      have e3 : Δ ^ 2 ≤ (b - a) ^ 2 := pow_le_pow_left₀ hΔ0.le hd.le 2
      have := mul_le_mul e2 e3 (sq_nonneg _) (mul_nonneg (hη.le.trans ha) (Real.exp_pos _).le)
      rw [hc0]; linarith
    have short : ∀ a b : ℝ, η ≤ a → a ≤ b → b - a ≤ Δ →
        (1 - ε / 16) / 2 * (∫ x in a..b, psi x) ^ 2 ≤ defect a b := by
      intro a b ha hab hd
      have ha0 : 0 < a := lt_of_lt_of_le hη ha
      refine le_trans ?_ (le_defect ha0.le hab)
      have e0 := (integral_psi_le ha0.le hab).2
      have e1 : (1 - ε / 32) * b ≤ a := by
        have : Δ ≤ a * (ε / 32) := (min_le_right _ _).trans (by nlinarith)
        nlinarith
      have e2 : (1 - ε / 32) * Real.exp (-a) ≤ Real.exp (-b) := by
        have e3 : Real.exp (-b) = Real.exp (-(b - a)) * Real.exp (-a) := by
          rw [← Real.exp_add]; congr 1; ring
        have e4 := Real.add_one_le_exp (-(b - a))
        have e5 : Δ ≤ ε / 32 := min_le_left _ _
        rw [e3]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have e6 : (1 - ε / 16) * (b * Real.exp (-a)) ≤ a * Real.exp (-b) := by
        have e7 := mul_le_mul e1 e2 (by have := Real.exp_pos (-a); nlinarith) ha0.le
        refine le_trans ?_ e7
        have k0 : 0 ≤ (ε / 32) ^ 2 * (b * Real.exp (-a)) :=
          mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
        have k1 : (1 - ε / 32) * b * ((1 - ε / 32) * Real.exp (-a))
            = (1 - ε / 16) * (b * Real.exp (-a)) + (ε / 32) ^ 2 * (b * Real.exp (-a)) := by ring
        rw [k1]; linarith
      have e8 := mul_le_mul_of_nonneg_right e6 (sq_nonneg (b - a))
      have e9 := mul_le_mul_of_nonneg_left e0 (by linarith : (0 : ℝ) ≤ (1 - ε / 16) / 2)
      linarith
    have hnn : ∀ i : Fin m, 0 ≤ defect (clip η V (v i.castSucc)) (clip η V (v i.succ)) := fun i =>
      defect_nonneg (hη.le.trans (hcl _)) (hstep i)
    have hnl : 0 ≤ defect (clip η V (v (Fin.last m))) V :=
      defect_nonneg (hη.le.trans (hcl _)) (hcu _)
    have fin : c0 ≤ 1 - stepSum v → (Real.pi - ε) / m ≤ 1 - stepSum v := fun h => by
      refine le_trans ?_ h
      rw [div_le_iff₀ (by linarith)]; linarith
    by_cases hL : Δ < V - clip η V (v (Fin.last m))
    · refine fin (le_trans ?_ h1)
      have := long _ _ (hcl _) (hcu _) le_rfl hL
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hnn i]
    by_cases hL' : ∃ i : Fin m, Δ < clip η V (v i.succ) - clip η V (v i.castSucc)
    · obtain ⟨i, hi⟩ := hL'
      refine fin (le_trans ?_ h1)
      have := long _ _ (hcl _) (hstep i) (hcu _) hi
      linarith [Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i)]
    have hL'' : ∀ i : Fin m, clip η V (v i.succ) - clip η V (v i.castSucc) ≤ Δ := fun i =>
      not_lt.mp fun h => hL' ⟨i, h⟩
    set y : Fin m → ℝ := fun i => ∫ x in clip η V (v i.castSucc)..clip η V (v i.succ), psi x
      with hy
    set z : ℝ := ∫ x in clip η V (v (Fin.last m))..V, psi x with hz
    have h2 : (1 - ε / 16) / 2 * (∑ i, y i ^ 2 + z ^ 2) ≤ 1 - stepSum v := by
      refine le_trans ?_ h1
      rw [mul_add, Finset.mul_sum]
      exact add_le_add (Finset.sum_le_sum fun i _ => short _ _ (hcl _) (hstep i) (hL'' i))
        (short _ _ (hcl _) (hcu _) (not_lt.mp hL))
    have h3 := sq_add_le hm1 y z
    have h4 : ∑ i, y i + z = I := by
      have hii : ∀ a b : ℝ, IntervalIntegrable psi volume a b := fun a b =>
        psi_continuous.intervalIntegrable a b
      have e : ∀ i : Fin m, y i = -(∫ x in η..clip η V (v i.castSucc), psi x)
          - -(∫ x in η..clip η V (v i.succ), psi x) := fun i => by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hii η (clip η V (v i.castSucc))) (hii _ (clip η V (v i.succ)))]
        ring
      have e2 := sum_telescope fun i : Fin (m + 1) => -(∫ x in η..clip η V (v i), psi x)
      rw [← Finset.sum_congr rfl fun i _ => e i] at e2
      have e0 : clip η V (v 0) = η := by
        rw [h0, clip, min_eq_right (hη.le.trans hηV.le), max_eq_left hη.le]
      rw [e2, e0, intervalIntegral.integral_same, hIdef,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hii η (clip η V (v (Fin.last m)))) (hii _ V)]
      ring
    rw [h4] at h3
    have h5 : I ^ 2 / ((m : ℝ) + 1) ≤ ∑ i, y i ^ 2 + z ^ 2 :=
      (div_le_iff₀' (by linarith)).mpr h3
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ (1 - ε / 16) / 2)
    refine le_trans ?_ (h6.trans h2)
    have e : (1 - ε / 16) / 2 * (I ^ 2 / ((m : ℝ) + 1))
        = (1 - ε / 16) * (I ^ 2 / 2) / ((m : ℝ) + 1) := by ring
    rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
    have f1 : Real.pi - ε / 2 ≤ (1 - ε / 16) * (I ^ 2 / 2) := by
      have f0 := mul_le_mul_of_nonneg_left hI2 (by linarith : (0 : ℝ) ≤ 1 - ε / 16)
      have f3 : ε * Real.pi ≤ ε * 4 := mul_le_mul_of_nonneg_left hpi4 hε.le
      have f4 : 0 ≤ ε * ε := mul_self_nonneg ε
      linarith
    have f2 := mul_le_mul_of_nonneg_right f1 (by linarith : (0 : ℝ) ≤ m)
    linarith
  have h := stepConst_le (m := m) (c := 1 - (Real.pi - ε) / m) fun v h0 hv => by
    linarith [goal v h0 hv]
  have h2 : (Real.pi - ε) / m ≤ 1 - stepConst m := by linarith
  rw [div_le_iff₀ (by linarith)] at h2
  linarith

/-- The constants `c_m` come arbitrarily close to `1`. -/
theorem exists_stepSum_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 - ε ≤ stepConst m := by
  have ht : Tendsto (fun x : ℝ => (1 + x) * Real.exp (-x)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    simpa [add_mul] using h2.add h1
  obtain ⟨j, hj1, hj2⟩ := ((ht.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 4 by linarith))).and
    (eventually_ge_atTop (⌈4 / ε⌉₊ + 1)) |>.exists
  have hjε : 4 / ε ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 / ε⌉₊ ≤ j))
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  rw [div_le_iff₀ hε] at hjε
  set d : ℝ := 1 / (j : ℝ) ^ 2 with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 / j := by
    rw [hd]; exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hjj : 1 / (j : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  let v : Fin (j ^ 3 + 1) → ℝ := fun i => (i : ℕ) * d
  have hv0 : v 0 = 0 := by simp [v]
  have hvm : Monotone v := fun i i' h => by
    have : ((i : ℕ) : ℝ) ≤ (i' : ℕ) := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this hd0.le
  refine ⟨j ^ 3, Nat.one_le_pow _ _ (by omega), le_trans ?_ (stepSum_le_stepConst v hv0 hvm)⟩
  have hlast : v (Fin.last (j ^ 3)) = j := by
    simp only [v, Fin.val_last, hd]; push_cast; field_simp
  have hterm : ∀ i : Fin (j ^ 3), defect (v i.castSucc) (v i.succ)
      ≤ d ^ 2 / 2 + d * (1 / 2 * (v i.succ ^ 2 - v i.castSucc ^ 2) * Real.exp (-v i.succ)
        + defect (v i.castSucc) (v i.succ)) := by
    intro i
    have e1 : v i.succ = v i.castSucc + d := by
      simp only [v, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    have ha : 0 ≤ v i.castSucc := mul_nonneg (Nat.cast_nonneg _) hd0.le
    set a := v i.castSucc
    rw [e1]
    have e2 : Real.exp (-(a + d)) = Real.exp (-d) * Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 := Real.add_one_le_exp (-d)
    have e4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have e5 := Real.exp_pos (-a)
    have e6 : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [defect, e2]
    -- F(a) - F(b) ≤ (d (a + d)) e^(-a)
    have f1 : (1 + a) * Real.exp (-a) - (1 + (a + d)) * (Real.exp (-d) * Real.exp (-a))
        ≤ d * (a + d) * Real.exp (-a) := by
      have : (1 + (a + d)) * (1 - d) ≤ (1 + (a + d)) * Real.exp (-d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_right this e5.le
      nlinarith
    have f2 : 1 / 2 * ((a + d) ^ 2 - a ^ 2) * (Real.exp (-d) * Real.exp (-a))
        ≥ (1 - d) * (d * (a + d) * Real.exp (-a)) - d ^ 2 / 2 := by
      have g1 : 1 / 2 * ((a + d) ^ 2 - a ^ 2) = d * (a + d) - d ^ 2 / 2 := by ring
      have g2 : 0 ≤ d * (a + d) - d ^ 2 / 2 := by nlinarith
      have g3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith : 1 - d ≤ Real.exp (-d)) e5.le) g2
      have g4 : (1 - d) * Real.exp (-a) ≤ 1 := by nlinarith
      have g5 := mul_le_mul_of_nonneg_left g4 (by positivity : 0 ≤ d ^ 2 / 2)
      rw [g1]; nlinarith
    have hd1' : 0 ≤ 1 - d := by
      have : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hj0
      linarith
    have f3 := mul_le_mul_of_nonneg_left f1 hd1'
    nlinarith
  have h1 := one_sub_stepSum v hv0
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  change _ ≤ _ + d * (stepSum v + _) at h2
  have h3 : ((j ^ 3 : ℕ) : ℝ) * (d ^ 2 / 2) = 1 / j / 2 := by
    rw [hd]; push_cast; field_simp
  rw [h3] at h2
  have h4 : (0 : ℝ) ≤ (1 + v (Fin.last (j ^ 3))) * Real.exp (-v (Fin.last (j ^ 3))) := by
    rw [hlast]; positivity
  have h5 : stepSum v + ∑ i : Fin (j ^ 3), defect (v i.castSucc) (v i.succ) ≤ 1 := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hd0.le
  simp only [Function.comp] at hj1
  rw [hlast] at h1
  linarith

end StepBarriersAmericanPutExactRate1M
