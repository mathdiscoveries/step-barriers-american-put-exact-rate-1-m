/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Fair
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# The terminal law in the explicit family

The horizon is `N = n^6` and the level is `M = n^4`. On the scale `n²` the overshoot `X_N - M` of
the fair walk has an exponential law in the limit `n → ∞`, conditionally on `X_N ≥ M`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

open Filter Topology

/-- The probability `P(X_N ≥ n^4)` for `N = n^6`. -/
noncomputable def P0 (n : ℕ) : ℝ := ft (n ^ 6) ((n : ℤ) ^ 4)

theorem P0_nonneg (n : ℕ) : 0 ≤ P0 n := ft_nonneg _ _

theorem tl_ceil (r : ℝ) (z : ℤ) : tl r z = tl ((⌈r⌉ : ℤ) : ℝ) z := by
  rcases le_or_gt r z with h | h
  · rw [tl_of_le h, tl_of_le (by exact_mod_cast Int.ceil_le.mpr h)]
  · rw [tl_of_lt h, tl_of_lt (by exact_mod_cast Int.lt_ceil.mpr h)]

theorem ev_tl_real (N : ℕ) (r : ℝ) : ev (1 / 2) N (tl r) 0 = ft N ⌈r⌉ :=
  ev_congr (tl_ceil r) N 0

section
variable {n : ℕ}

theorem scale_facts (hn : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ) ^ 2 ∧ ((n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2) ∧
    ((n : ℝ) ^ 6 = ((n : ℝ) ^ 2) ^ 3) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨one_le_pow₀ h, by ring, by ring⟩

theorem level_le (hn : 1 ≤ n) : ((n : ℤ) ^ 4) ≤ ((n ^ 6 : ℕ) : ℤ) := by
  push_cast
  exact pow_le_pow_right₀ (by exact_mod_cast hn) (by norm_num)

theorem level_lt (hn : 2 ≤ n) : ((n : ℤ) ^ 4) < ((n ^ 6 : ℕ) : ℤ) := by
  push_cast
  exact pow_lt_pow_right₀ (by exact_mod_cast hn) (by norm_num)

theorem level_nonneg (n : ℕ) : 0 ≤ (n : ℤ) ^ 4 := by positivity

/-- `(1 - a) / (1 + a) ≤ e^(-2a)`. -/
theorem one_sub_le_mul_exp {a : ℝ} (ha : 0 ≤ a) : 1 - a ≤ (1 + a) * Real.exp (-(2 * a)) := by
  have h1 := sinh_le_mul_cosh ha
  rw [Real.sinh_eq, Real.cosh_eq] at h1
  have h2 : (1 - a) * Real.exp a ≤ (1 + a) * Real.exp (-a) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-a)).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, mul_assoc,
    ← Real.exp_add] at h3
  rw [show -(2 * a) = -a + -a by ring]; exact h3

theorem rat_le_exp (hn : 1 ≤ n) :
    rat (n ^ 6) ((n : ℤ) ^ 4) ≤ Real.exp (-(2 * (1 / (n : ℝ) ^ 2))) := by
  obtain ⟨h1, h4, h6⟩ := scale_facts hn
  have h := one_sub_le_mul_exp (a := 1 / (n : ℝ) ^ 2) (by positivity)
  set E := Real.exp (-(2 * (1 / (n : ℝ) ^ 2)))
  have hE : 0 < E := Real.exp_pos _
  unfold rat
  push_cast
  rw [div_le_iff₀ (by positivity), h4, h6]
  set q := (n : ℝ) ^ 2
  have hq : 0 < q := by linarith
  have e : 1 / q * q = 1 := by field_simp
  have h2 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ q ^ 3)
  have e1 : (1 - 1 / q) * q ^ 3 = q ^ 3 - q ^ 2 := by field_simp
  have e2 : (1 + 1 / q) * E * q ^ 3 = E * (q ^ 3 + q ^ 2) := by field_simp
  rw [e1, e2] at h2
  linarith

/-- The tail above the level decays exponentially on the scale `n²`. -/
theorem tail_exp (hn : 1 ≤ n) (x : ℕ) :
    ft (n ^ 6) ((n : ℤ) ^ 4 + x) ≤ Real.exp ((1 - x) / (n : ℝ) ^ 2) * P0 n := by
  have h1 := ft_iter_le (N := n ^ 6) (level_nonneg n) (level_le hn) (x / 2)
  have h2 := pow_le_pow_left₀ (rat_nonneg (level_nonneg n) (level_le hn)) (rat_le_exp hn) (x / 2)
  have h3 : ft (n ^ 6) ((n : ℤ) ^ 4 + x) ≤ ft (n ^ 6) ((n : ℤ) ^ 4 + 2 * ((x / 2 : ℕ) : ℤ)) :=
    ft_anti _ (by omega)
  refine h3.trans (h1.trans (mul_le_mul_of_nonneg_right (h2.trans ?_) (P0_nonneg n)))
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have h4 : (x : ℝ) ≤ 2 * ((x / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : x ≤ 2 * (x / 2) + 1)
  have h5 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  have h6 := mul_le_mul_of_nonneg_right h4 h5
  rw [div_eq_mul_one_div (1 - (x : ℝ))]
  linarith

/-- The finite sum in the second moment. -/
theorem sum_odd_pow (w : ℝ) (K : ℕ) :
    (∑ j ∈ Finset.range K, (2 * (j : ℝ) + 1) * w ^ (j + 1)) * (1 - w) ^ 2
      + w ^ (K + 1) * (2 * K + 1 - (2 * K - 1) * w) = w * (1 + w) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]; push_cast; ring

theorem sum_odd_exp_le {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ j ∈ Finset.range K, (2 * (j : ℝ) + 1) * Real.exp (-a) ^ (j + 1) ≤ 2 / a ^ 2 := by
  set w := Real.exp (-a) with hw
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 := sum_odd_pow w K
  have h2 : 0 ≤ w ^ (K + 1) * (2 * K + 1 - (2 * K - 1) * w) := by
    refine mul_nonneg (by positivity) ?_
    have h3 := mul_le_mul_of_nonneg_left hw1 (by positivity : (0 : ℝ) ≤ 2 * K)
    linarith
  have h4 : a ^ 2 * w ≤ (1 - w) ^ 2 := by
    have h5 := Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ a / 2)
    rw [Real.sinh_eq] at h5
    set b := Real.exp (-(a / 2)) with hb
    have hb0 : 0 < b := Real.exp_pos _
    have e1 : b ^ 2 = w := by rw [hb, hw, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (a / 2) * b = 1 := by rw [hb, ← Real.exp_add]; simp
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_pos two_pos hb0).le
    have h7 : a * b ≤ 1 - w := by rw [← e1]; linarith
    calc a ^ 2 * w = (a * b) ^ 2 := by rw [← e1]; ring
      _ ≤ (1 - w) ^ 2 := pow_le_pow_left₀ (by positivity) h7 2
  set Sg := ∑ j ∈ Finset.range K, (2 * (j : ℝ) + 1) * w ^ (j + 1)
  have hS : 0 ≤ Sg := Finset.sum_nonneg fun _ _ => by positivity
  rw [le_div_iff₀ (by positivity)]
  have h8 := mul_le_mul_of_nonneg_left h4 hS
  have h9 : Sg * a ^ 2 * w ≤ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw1 hw0.le
    linarith
  exact le_of_mul_le_mul_right h9 hw0

/-- A square as a sum of indicators. -/
theorem sq_excess_eq_sum (b z : ℤ) (K : ℕ) (hz : z - b ≤ K) :
    max ((z : ℝ) - b) 0 ^ 2
      = ∑ j ∈ Finset.range K, (2 * (j : ℝ) + 1) * tl ((b + j + 1 : ℤ) : ℝ) z := by
  induction K with
  | zero =>
    have : (z : ℝ) ≤ b := by exact_mod_cast (by push_cast at hz; omega : z ≤ b)
    rw [max_eq_right (by linarith)]; simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    rcases le_or_gt (z - b) K with h | h
    · rw [← ih h, tl_of_lt (by exact_mod_cast (by omega : z < b + K + 1))]; ring
    · have e : z = b + K + 1 := by push_cast at hz; omega
      have h1 : ∑ j ∈ Finset.range K, (2 * (j : ℝ) + 1) * tl ((b + j + 1 : ℤ) : ℝ) z
          = (K : ℝ) ^ 2 := by
        have h2 : ∀ j ∈ Finset.range K, (2 * (j : ℝ) + 1) * tl ((b + j + 1 : ℤ) : ℝ) z
            = 2 * (j : ℝ) + 1 := fun j hj => by
          have := Finset.mem_range.mp hj
          rw [tl_of_le (by exact_mod_cast (by omega : b + j + 1 ≤ z)), mul_one]
        rw [Finset.sum_congr rfl h2]
        clear h2 ih hz h e
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      rw [h1, tl_of_le (by exact_mod_cast (by omega : b + K + 1 ≤ z)), e]
      push_cast
      rw [max_eq_left (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith)]; ring

/-- The second moment of the overshoot over the level `M + a`. -/
theorem sq_tail (hn : 1 ≤ n) (a : ℕ) :
    ev (1 / 2) (n ^ 6) (fun z : ℤ => max ((z : ℝ) - ((n : ℝ) ^ 4 + a)) 0 ^ 2) 0
      ≤ 2 * (n : ℝ) ^ 4 * Real.exp ((1 - a) / (n : ℝ) ^ 2) * P0 n := by
  set b : ℤ := (n : ℤ) ^ 4 + a with hb
  have hb' : (b : ℝ) = (n : ℝ) ^ 4 + a := by rw [hb]; push_cast; ring
  have hb0 : 0 ≤ b := by positivity
  set K := n ^ 6 with hK
  have h1 : ev (1 / 2) K (fun z : ℤ => max ((z : ℝ) - ((n : ℝ) ^ 4 + a)) 0 ^ 2) 0
      ≤ ev (1 / 2) K (fun z : ℤ => ∑ j ∈ Finset.range K,
        (2 * (j : ℝ) + 1) * tl ((b + j + 1 : ℤ) : ℝ) z) 0 := by
    refine ev_mono_range (by norm_num) (by norm_num) K 0 fun z _ hz => ?_
    rw [← hb', sq_excess_eq_sum b z K (by omega)]
  refine h1.trans ?_
  rw [ev_sum]
  have hP := P0_nonneg n
  have h2 : ∀ j ∈ Finset.range K, ev (1 / 2) K (fun z => (2 * (j : ℝ) + 1)
      * tl ((b + j + 1 : ℤ) : ℝ) z) 0
      ≤ Real.exp ((1 - a) / (n : ℝ) ^ 2) * P0 n
        * ((2 * (j : ℝ) + 1) * Real.exp (-(1 / (n : ℝ) ^ 2)) ^ (j + 1)) := fun j _ => by
    rw [ev_smul]
    have h3 := tail_exp hn (a + (j + 1))
    have e1 : (n : ℤ) ^ 4 + ((a + (j + 1) : ℕ) : ℤ) = b + j + 1 := by rw [hb]; push_cast; ring
    rw [e1] at h3
    have e2 : Real.exp ((1 - ((a + (j + 1) : ℕ) : ℝ)) / (n : ℝ) ^ 2)
        = Real.exp ((1 - a) / (n : ℝ) ^ 2) * Real.exp (-(1 / (n : ℝ) ^ 2)) ^ (j + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [e2] at h3
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 := sum_odd_exp_le (a := 1 / (n : ℝ) ^ 2) (by positivity) K
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
  field_simp

/-! ## The mass of short intervals -/

theorem one_sub_rat_bounds (hn : 3 ≤ n) :
    1 / (n : ℝ) ^ 2 ≤ 1 - rat (n ^ 6) ((n : ℤ) ^ 4 + 2 * (n : ℤ) ^ 2) ∧
    1 - rat (n ^ 6) ((n : ℤ) ^ 4 + 2 * (n : ℤ) ^ 2) ≤ 3 / (n : ℝ) ^ 2 := by
  obtain ⟨-, h4, h6⟩ := scale_facts (by omega : 1 ≤ n)
  have h9 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 2
  rw [one_sub_rat (by positivity)]
  push_cast
  rw [h4, h6]
  set q := (n : ℝ) ^ 2
  have hq : 0 < q := by linarith
  have h2 : 9 * q ≤ q ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h9 hq.le
  have h3 : 9 * q ^ 2 ≤ q ^ 3 := by
    have := mul_le_mul_of_nonneg_right h9 (sq_nonneg q)
    linarith
  constructor
  · rw [div_le_div_iff₀ hq (by positivity)]
    linarith
  · rw [div_le_div_iff₀ (by positivity) hq]
    linarith

theorem fp_le (hn : 3 ≤ n) : fp (n ^ 6) ((n : ℤ) ^ 4) ≤ 6 / (n : ℝ) ^ 2 * P0 n := by
  obtain ⟨h1, h2⟩ := one_sub_rat_bounds hn
  set J := (n : ℤ) ^ 4 + 2 * (n : ℤ) ^ 2 with hJ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have hJN : J ≤ ((n ^ 6 : ℕ) : ℤ) := by
    push_cast
    have a1 : (9 : ℤ) ≤ (n : ℤ) ^ 2 := by
      calc (9 : ℤ) = 3 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hn3 2
    have a2 : (1 : ℤ) ≤ (n : ℤ) ^ 4 := one_le_pow₀ (by omega)
    have a3 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ (n : ℤ) ^ 4)
    have a4 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ (n : ℤ) ^ 2)
    have e1 : (n : ℤ) ^ 2 * (n : ℤ) ^ 4 = (n : ℤ) ^ 6 := by ring
    have e2 : (n : ℤ) ^ 2 * (n : ℤ) ^ 2 = (n : ℤ) ^ 4 := by ring
    rw [e1] at a3; rw [e2] at a4
    have a5 : 0 ≤ (n : ℤ) ^ 2 := by positivity
    omega
  have h3 := ft_ge (N := n ^ 6) (M := (n : ℤ) ^ 4) (level_nonneg n) (J := J) (by positivity) hJN
    0 (n ^ 2) (by rw [hJ]; push_cast; omega)
  have hr0 : 0 ≤ rat (n ^ 6) J := rat_nonneg (by positivity) hJN
  have h4 : rat (n ^ 6) J ^ (n ^ 2) ≤ 1 / 2 := by
    have a1 : rat (n ^ 6) J ≤ Real.exp (-(1 / (n : ℝ) ^ 2)) := by
      have := Real.add_one_le_exp (-(1 / (n : ℝ) ^ 2))
      linarith
    refine (pow_le_pow_left₀ hr0 a1 _).trans ?_
    rw [← Real.exp_nat_mul]
    have e : ((n ^ 2 : ℕ) : ℝ) * -(1 / (n : ℝ) ^ 2) = -1 := by push_cast; field_simp
    rw [e, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  simp only [pow_zero, zero_add, Nat.cast_zero, mul_zero, add_zero] at h3
  have hfp : 0 ≤ fp (n ^ 6) ((n : ℤ) ^ 4) := add_nonneg (fm_nonneg _ _) (fm_nonneg _ _)
  have h5 := mul_le_mul_of_nonneg_right h2 (P0_nonneg n)
  have h6 := mul_le_mul_of_nonneg_right h4 hfp
  have h7 : (6 : ℝ) / (n : ℝ) ^ 2 = 2 * (3 / (n : ℝ) ^ 2) := by ring
  unfold P0 at h5 ⊢
  rw [h7]
  linarith

/-- Every mass above `M - 2n²` is at most `600 P(X_N ≥ M) / n²`. -/
theorem fm_le (hn : 3 ≤ n) {j : ℤ} (hj : (n : ℤ) ^ 4 - 2 * (n : ℤ) ^ 2 ≤ j) :
    fm (n ^ 6) j ≤ 600 / (n : ℝ) ^ 2 * P0 n := by
  have hfp := fp_le hn
  have hP := P0_nonneg n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < (n : ℝ) ^ 2 := by positivity
  have hle : 6 / (n : ℝ) ^ 2 * P0 n ≤ 600 / (n : ℝ) ^ 2 * P0 n :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hq.le) hP
  have f0 := fm_nonneg (n ^ 6) ((n : ℤ) ^ 4)
  have f1 := fm_nonneg (n ^ 6) ((n : ℤ) ^ 4 + 1)
  rcases le_or_gt ((n : ℤ) ^ 4) j with h | h
  · refine le_trans ?_ (hfp.trans hle)
    obtain ⟨i, hi⟩ : ∃ i : ℕ, j = (n : ℤ) ^ 4 + 2 * i ∨ j = (n : ℤ) ^ 4 + 1 + 2 * i :=
      ⟨((j - (n : ℤ) ^ 4) / 2).toNat, by omega⟩
    have h1 := fm_le_fp_above (N := n ^ 6) (level_nonneg n) i
    unfold fp
    rcases hi with rfl | rfl
    · linarith [h1.1]
    · linarith [h1.2]
  · obtain ⟨i, j', hi, hj', hj''⟩ : ∃ (i : ℕ) (j' : ℤ), j = j' - 2 * i ∧ j' ≤ (n : ℤ) ^ 4 + 1 ∧
        (n : ℤ) ^ 4 ≤ j' := by
      refine ⟨(((n : ℤ) ^ 4 - j + 1) / 2).toNat, j + 2 * (((n : ℤ) ^ 4 - j + 1) / 2), ?_, ?_, ?_⟩ <;>
        omega
    have hin : (i : ℤ) ≤ (n : ℤ) ^ 2 := by omega
    have hi4 : 2 * (i : ℤ) ≤ (n : ℤ) ^ 4 := by
      have a1 : (2 : ℤ) ≤ (n : ℤ) ^ 2 := by
        have : (3 : ℤ) ≤ n := by exact_mod_cast hn
        calc (2 : ℤ) ≤ 3 ^ 2 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 2
      have a2 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ (n : ℤ) ^ 2)
      have e2 : (n : ℤ) ^ 2 * (n : ℤ) ^ 2 = (n : ℤ) ^ 4 := by ring
      rw [e2] at a2
      omega
    have h1 := fm_below (N := n ^ 6) (level_nonneg n) (level_lt (by omega)) i hi4 j' hj' hj''
    rw [← hi] at h1
    obtain ⟨-, b2⟩ := one_sub_rat_bounds hn
    set J := (n : ℤ) ^ 4 + 2 * (n : ℤ) ^ 2 with hJ
    have h9 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      calc (9 : ℝ) = 3 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 2
    set y := 3 / (n : ℝ) ^ 2 with hy
    have hy0 : 0 < y := by positivity
    have hy1 : y ≤ 1 / 3 := by rw [hy, div_le_iff₀ hq]; linarith
    have b3 : rat (n ^ 6) J ≤ rat (n ^ 6) ((n : ℤ) ^ 4) := by
      rw [← sub_le_sub_iff_left 1, one_sub_rat (level_nonneg n),
        one_sub_rat (by positivity : 0 ≤ J)]
      have c1 : (((n : ℤ) ^ 4 : ℤ) : ℝ) ≤ J := by
        exact_mod_cast (by rw [hJ]; have : 0 ≤ (n : ℤ) ^ 2 := by positivity
                           omega : (n : ℤ) ^ 4 ≤ J)
      have c0 : (0 : ℝ) ≤ (((n : ℤ) ^ 4 : ℤ) : ℝ) := by exact_mod_cast level_nonneg n
      have c2 : (0 : ℝ) ≤ ((n ^ 6 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have c3 := mul_le_mul_of_nonneg_left c1 c2
      linarith
    have b4 : Real.exp (-(9 / 2 / (n : ℝ) ^ 2)) ≤ rat (n ^ 6) ((n : ℤ) ^ 4) := by
      have c1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - y)
      have c2 : -(9 / 2 / (n : ℝ) ^ 2) ≤ Real.log (1 - y) := by
        refine le_trans ?_ c1
        have e1 : 9 / 2 / (n : ℝ) ^ 2 = 3 / 2 * y := by rw [hy]; ring
        have e2 : 1 - (1 - y)⁻¹ = -(y / (1 - y)) := by
          have : (1 - y) ≠ 0 := by linarith
          field_simp; ring
        rw [e1, e2, neg_le_neg_iff, div_le_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_left hy1 hy0.le
        linarith
      have c3 := Real.exp_le_exp.mpr c2
      rw [Real.exp_log (by linarith)] at c3
      linarith
    have b5 : 1 / 100 ≤ rat (n ^ 6) ((n : ℤ) ^ 4) ^ i := by
      refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le b4 i)
      rw [← Real.exp_nat_mul]
      have c1 : (i : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hin
      have c2 : -(9 / 2) ≤ (i : ℝ) * -(9 / 2 / (n : ℝ) ^ 2) := by
        have := mul_le_mul_of_nonneg_right c1 (by positivity : 0 ≤ 9 / 2 / (n : ℝ) ^ 2)
        have e : (n : ℝ) ^ 2 * (9 / 2 / (n : ℝ) ^ 2) = 9 / 2 := by field_simp
        rw [e] at this
        linarith
      refine le_trans ?_ (Real.exp_le_exp.mpr c2)
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (Real.exp_pos _) (le_of_sq_le_sq ?_ (by norm_num))
      have e1 : Real.exp (9 / 2) ^ 2 = Real.exp 1 ^ 9 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      rw [e1]
      refine (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9] :
        Real.exp 1 ≤ 2.72) 9).trans (by norm_num)
    have b6 := mul_le_mul_of_nonneg_right b5 (fm_nonneg (n ^ 6) j)
    have b7 : (600 : ℝ) / (n : ℝ) ^ 2 * P0 n = 100 * (6 / (n : ℝ) ^ 2 * P0 n) := by ring
    rw [b7]; linarith

theorem interval_le (hn : 3 ≤ n) {j : ℤ} (hj : (n : ℤ) ^ 4 - 2 * (n : ℤ) ^ 2 ≤ j) (g : ℕ) :
    ft (n ^ 6) j - ft (n ^ 6) (j + g) ≤ g * (600 / (n : ℝ) ^ 2 * P0 n) :=
  ft_sub_le (fun _ hi => fm_le hn (hj.trans hi)) g

end

/-! ## The limit law -/

theorem tendsto_inv_sq : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  simpa only [one_div] using h1

/-- The lower bound for the tail at `v n²` above the level. -/
theorem tail_lower {v η : ℝ} (hv : 0 ≤ v) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (Real.exp (-v) - η) * P0 n
      ≤ ft (n ^ 6) ((n : ℤ) ^ 4 + 2 * (⌈v * (n : ℝ) ^ 2 / 2⌉₊ : ℤ)) := by
  obtain ⟨V, hV0, hV⟩ : ∃ V : ℝ, 0 ≤ V ∧ Real.exp (-V) < η := by
    refine ⟨max 0 (-Real.log η + 1), le_max_left _ _, ?_⟩
    rw [← Real.lt_log_iff_exp_lt hη]
    linarith [le_max_right 0 (-Real.log η + 1)]
  set c : ℝ := 2 * v + 4 * V + 10 with hc
  have hc0 : 0 < c := by linarith
  let L : ℝ → ℝ := fun a => 2 * (1 - 3 * a) / (2 + c * a)
    * (Real.exp (-((v / 2 + a) * (2 + c * a) / (1 - (2 * a + c * a ^ 2)))) - Real.exp (-V))
  have hL : ContinuousAt L 0 := by
    have h1 : ContinuousAt (fun a : ℝ => 2 * (1 - 3 * a) / (2 + c * a)) 0 :=
      ContinuousAt.div (f := fun a : ℝ => 2 * (1 - 3 * a)) (g := fun a : ℝ => 2 + c * a)
        (by fun_prop) (by fun_prop) (by norm_num)
    have h2 : ContinuousAt (fun a : ℝ => (v / 2 + a) * (2 + c * a)
        / (1 - (2 * a + c * a ^ 2))) 0 :=
      ContinuousAt.div (f := fun a : ℝ => (v / 2 + a) * (2 + c * a))
        (g := fun a : ℝ => 1 - (2 * a + c * a ^ 2)) (by fun_prop) (by fun_prop) (by norm_num)
    exact h1.mul (h2.neg.rexp.sub continuousAt_const)
  have hL0 : L 0 = Real.exp (-v) - Real.exp (-V) := by
    simp only [L]
    norm_num
  have hlim : Tendsto (fun n : ℕ => L (1 / (n : ℝ) ^ 2)) atTop (𝓝 (L 0)) :=
    hL.tendsto.comp tendsto_inv_sq
  have e1 := hlim.eventually (lt_mem_nhds (by rw [hL0]; linarith : Real.exp (-v) - η < L 0))
  have hs : 0 < 1 / (4 * (c + 4)) := by positivity
  have e2 := tendsto_inv_sq.eventually (gt_mem_nhds hs)
  filter_upwards [e1, e2, eventually_ge_atTop 3] with n h1 h2 hn
  refine (mul_le_mul_of_nonneg_right h1.le (P0_nonneg n)).trans ?_
  obtain ⟨hq1, h4, h6⟩ := scale_facts (by omega : 1 ≤ n)
  set q := (n : ℝ) ^ 2 with hq
  have hq0 : 0 < q := by linarith
  set a := 1 / q with ha
  have ha0 : 0 < a := by positivity
  have haq : a * q = 1 := by rw [ha]; field_simp
  have ha1 : (c + 4) * a < 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  have ha2 : a ≤ 1 / 16 := by
    have := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ c + 4) ha0.le
    linarith
  have haa : a ^ 2 ≤ a := by rw [sq]; exact mul_le_of_le_one_left ha0.le (by linarith)
  have hca : c * a ≤ 1 / 4 := by linarith
  have hca2 : c * a ^ 2 ≤ a / 4 := by
    have := mul_le_mul_of_nonneg_right hca ha0.le
    linarith
  set i0 := ⌈v * q / 2⌉₊ with hi0
  set I := ⌈V * q⌉₊ with hI
  have i1 : (i0 : ℝ) < v * q / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have i2 : (I : ℝ) < V * q + 1 := Nat.ceil_lt_add_one (by positivity)
  have i3 : V * q ≤ I := Nat.le_ceil _
  set J : ℤ := (n : ℤ) ^ 4 + 2 * (i0 + I) with hJ
  have hJ0 : 0 ≤ J := by positivity
  have hJr : (J : ℝ) = q ^ 2 + 2 * (i0 + I) := by rw [hJ]; push_cast; rw [h4]
  have hNr : ((n ^ 6 : ℕ) : ℝ) = q ^ 3 := by push_cast; exact h6
  have hJu : (J : ℝ) ≤ q ^ 2 + (v + 2 * V) * q + 4 := by rw [hJr]; linarith
  have q3 : q ^ 3 * a ^ 3 = 1 := by rw [← mul_pow, mul_comm, haq, one_pow]
  have hq3 : 0 < q ^ 3 := by positivity
  -- a bound for `1 - rat`
  have x1 : (2 * (J : ℝ) + 2) ≤ (2 * a + c * a ^ 2) * q ^ 3 := by
    have e1 : (2 * a + c * a ^ 2) * q ^ 3 = 2 * q ^ 2 + c * q := by rw [ha]; field_simp
    rw [e1]
    have : 10 ≤ 10 * q := by linarith
    rw [hc]; linarith
  have x0 : 2 * a + c * a ^ 2 ≤ 1 / 4 := by linarith
  have hJN' : 2 * (J : ℝ) + 2 ≤ q ^ 3 := by
    have := mul_le_mul_of_nonneg_right x0 hq3.le
    linarith
  have hJ0r : (0 : ℝ) ≤ J := by exact_mod_cast hJ0
  have hJN : J ≤ ((n ^ 6 : ℕ) : ℤ) := by
    have : (J : ℝ) ≤ ((n ^ 6 : ℕ) : ℝ) := by rw [hNr]; linarith
    exact_mod_cast this
  set r := rat (n ^ 6) J with hr
  have hxr : 1 - r = (2 * J + 2) / (q ^ 3 + J + 2) := by rw [hr, one_sub_rat hJ0, hNr]
  have hx2 : 1 - r ≤ 2 * a + c * a ^ 2 := by
    rw [hxr, div_le_iff₀ (by positivity)]
    have := mul_nonneg (by positivity : 0 ≤ 2 * a + c * a ^ 2) (by linarith : 0 ≤ (J : ℝ) + 2)
    linarith
  have hx3 : a ≤ 1 - r := by
    rw [hxr, le_div_iff₀ (by positivity)]
    have b1 : a * (q ^ 3 + J + 2) ≤ a * (2 * q ^ 3) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
    have b2 : a * (2 * q ^ 3) = 2 * q ^ 2 := by rw [ha]; field_simp
    have b3 : q ^ 2 ≤ J := by
      rw [hJr]
      have : (0 : ℝ) ≤ 2 * ((i0 : ℝ) + I) := by positivity
      linarith
    linarith
  have hr0 : 0 ≤ r := rat_nonneg hJ0 hJN
  have hrpos : 0 < r := by linarith
  -- the two powers
  have p1 : r ^ (i0 + I) ≤ Real.exp (-V) := by
    have b1 : r ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
    refine (pow_le_pow_left₀ hr0 b1 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    have b2 := mul_le_mul_of_nonneg_right i3 ha0.le
    have b3 : V * q * a = V := by rw [mul_assoc, mul_comm q a, haq, mul_one]
    have b4 : 0 ≤ (i0 : ℝ) * a := by positivity
    linarith
  have p2 : Real.exp (-((v / 2 + a) * (2 + c * a) / (1 - (2 * a + c * a ^ 2)))) ≤ r ^ i0 := by
    have b1 := Real.one_sub_inv_le_log_of_pos hrpos
    have b2 : r ^ i0 = Real.exp (i0 * Real.log r) := by
      rw [Real.exp_nat_mul, Real.exp_log hrpos]
    rw [b2]
    refine Real.exp_le_exp.mpr ?_
    have b3 := mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α := ℝ) i0)
    refine le_trans ?_ b3
    have b4 : (i0 : ℝ) * (1 - r⁻¹) = -(i0 * ((1 - r) / r)) := by field_simp; ring
    rw [b4, neg_le_neg_iff]
    have b5 : (1 - r) / r ≤ (2 * a + c * a ^ 2) / (1 - (2 * a + c * a ^ 2)) :=
      div_le_div₀ (by positivity) hx2 (by linarith) (by linarith)
    have b6 : (i0 : ℝ) * ((1 - r) / r)
        ≤ (v * q / 2 + 1) * ((2 * a + c * a ^ 2) / (1 - (2 * a + c * a ^ 2))) :=
      mul_le_mul i1.le b5 (div_nonneg (by linarith) hr0) (by positivity)
    refine b6.trans (le_of_eq ?_)
    rw [mul_div_assoc']
    congr 1
    have b7 : (v * q / 2 + 1) * (2 * a + c * a ^ 2) = (v * (a * q) / 2 + a) * (2 + c * a) := by ring
    rw [b7, haq, mul_one]
  have g1 := ft_ge (N := n ^ 6) (M := (n : ℤ) ^ 4) (level_nonneg n) (J := J) hJ0 hJN i0 I
    (by rw [hJ]; omega)
  have g2 := ft_le_fp (N := n ^ 6) (M := (n : ℤ) ^ 4) (level_nonneg n)
  have g3 : 2 * a * (1 - 3 * a) ≤ 1 - rat (n ^ 6) ((n : ℤ) ^ 4) := by
    rw [one_sub_rat (level_nonneg n), hNr]
    push_cast
    rw [h4, le_div_iff₀ (by positivity)]
    have b1 : 2 * a * (1 - 3 * a) * (q ^ 3 + q ^ 2 + 2)
        = (1 - 3 * a) * (2 * q ^ 2 + 2 * q + 4 * a) := by rw [ha]; field_simp; ring
    have b2 : (1 - 3 * a) * (2 * q ^ 2 + 2 * q + 4 * a)
        = 2 * q ^ 2 - 4 * q * (a * q) - 6 * (a * q) + 2 * q * (1 - (a * q)) + 4 * a - 12 * a ^ 2 := by
      ring
    rw [b1, b2, haq]
    have := sq_nonneg a
    linarith
  set F := ft (n ^ 6) ((n : ℤ) ^ 4 + 2 * (i0 : ℤ)) with hF
  have hF0 : 0 ≤ F := ft_nonneg _ _
  set d := r ^ i0 - r ^ (i0 + I) with hd
  have hd0 : 0 ≤ d := sub_nonneg.mpr (pow_le_pow_of_le_one hr0 (by linarith) (by omega))
  have hP := P0_nonneg n
  have g4 : d * (2 * a * (1 - 3 * a) * P0 n) ≤ (2 * a + c * a ^ 2) * F := by
    have b1 : 2 * a * (1 - 3 * a) * P0 n ≤ fp (n ^ 6) ((n : ℤ) ^ 4) :=
      (mul_le_mul_of_nonneg_right g3 hP).trans g2
    exact (mul_le_mul_of_nonneg_left b1 hd0).trans
      (g1.trans (mul_le_mul_of_nonneg_right hx2 hF0))
  have g5 : 2 * (1 - 3 * a) / (2 + c * a) * d * P0 n ≤ F := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ ha0
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hP) g5
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by positivity))

end StepBarriersAmericanPutExactRate1M
