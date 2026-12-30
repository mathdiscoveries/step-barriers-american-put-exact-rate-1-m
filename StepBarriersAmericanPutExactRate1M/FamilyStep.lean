/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.FamilyUpper

/-!
# The value of a step barrier in the family, upper bound

Before expiry a step barrier stops either at a start date or, after it, at one fixed position for
the active threshold. For fixed `m` the stops of the second kind gain at most a small share of the
scale `Sc n`. For every `η > 0` there is a rescaling `vv ε n a` of the start dates such that, for
all large `n`, the whole gain is at most `Sc n * (stepSum (vv ε n a) + η)`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

open Filter Topology

section
variable {n : ℕ} {ε : ℝ}

/-- The factor in the bound for the stops at start dates. -/
noncomputable def Fq (n : ℕ) (κ : ℝ) : ℝ :=
  Real.exp κ * (Real.exp (1 / (n : ℝ) ^ 2) + 600 * (κ + 1 / (n : ℝ) ^ 2))

/-- **A step barrier in the family, upper bound.** -/
theorem step_upper (hn : 3 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hS : Shallow ε n) {W κ : ℝ}
    (hW : 1 ≤ W) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC : 4 * W ≤ ε * κ ^ 2 * n) {m : ℕ} {a : Fin m → ℕ}
    (b : Fin m → ℝ) (ha : Monotone a) :
    value (N := n ^ 6) (familyU n) (familyR n) (familyK n) (stepTime (familyU n) a b)
      - euro (n ^ 6) (familyU n) (familyR n) (familyK n)
      ≤ Sc n * (2 * ε + 32 * Real.exp (-(√W / 4)) + 2400 * W * m * (κ + 1 / (n : ℝ) ^ 2)
        + (1 - ε)⁻¹ ^ 3 * Fq n κ * stepSum (vv ε n a)) := by
  rw [family_step]
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq : 0 < (n : ℝ) ^ 2 := by positivity
  have hK := familyK_pos n
  have hr := rb_pos n
  have hP := P0_nonneg n
  have hε2 : 0 < 1 - ε := by linarith
  have hu : 1 < familyU n := (familyR_gt n).trans (familyR_lt_familyU n)
  have hKr : 0 < familyK n * rb n := mul_pos hK hr
  have hW0 : 0 < W := by linarith
  set A : ℕ := ⌊√W * (n : ℝ) ^ 2 / 4⌋₊ with hA
  have hA1 : (A : ℝ) ≤ √W * (n : ℝ) ^ 2 / 4 := Nat.floor_le (by positivity)
  have hA2 : √W * (n : ℝ) ^ 2 / 4 < A + 1 := Nat.lt_floor_add_one _
  set g : ℕ := ⌈κ * (n : ℝ) ^ 2⌉₊ with hg
  have g1 : κ * (n : ℝ) ^ 2 ≤ g := Nat.le_ceil _
  have g2 : (g : ℝ) < κ * (n : ℝ) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have g3 : (g : ℤ) ≤ (n : ℤ) ^ 2 := by
    have : g ≤ n ^ 2 := Nat.ceil_le.mpr (by push_cast; exact mul_le_of_le_one_left hq.le hκ1)
    exact_mod_cast this
  have g4 : 1 ≤ g := Nat.ceil_pos.mpr (by positivity)
  set f1 : ℤ → ℝ := fun z => 2 * ε * (n : ℝ) ^ 3 * tl ((n : ℝ) ^ 4) z with hf1
  set f2 : ℤ → ℝ := fun z => 8 / n * max ((z : ℝ) - ((n : ℝ) ^ 4 + A)) 0 ^ 2 with hf2
  set f3 : ℤ → ℝ := fun z => 2 * W * (n : ℝ) ^ 3
    * ∑ i : Fin m, win n g (jj (familyU n) (b i)) z with hf3
  set f4 : ℤ → ℝ := fun z => (1 - ε)⁻¹ * ∑ j : Fin m, (hh n a j.succ - hh n a j.castSucc)
    * tl ((n : ℝ) ^ 4 + (vv ε n a j.succ - κ) * (n : ℝ) ^ 2) z with hf4
  have hdiff : ∀ j : Fin m, 0 ≤ hh n a j.succ - hh n a j.castSucc := fun j =>
    sub_nonneg.mpr (hh_mono ha (Fin.castSucc_lt_succ).le)
  have p1 : ∀ z, 0 ≤ f1 z := fun z => mul_nonneg (by positivity) (tl_nonneg _ _)
  have p2 : ∀ z, 0 ≤ f2 z := fun z => by rw [hf2]; positivity
  have p3 : ∀ z, 0 ≤ f3 z := fun z =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => win_nonneg _ _ _)
  have p4 : ∀ z, 0 ≤ f4 z := fun z => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hdiff j) (tl_nonneg _ _))
  have e0 : ∀ (f : ℤ → ℝ), (∀ z, 0 ≤ f z) → ∀ h x, 0 ≤ ev (1 / 2) h f x := fun f hf h x =>
    ev_nonneg (by norm_num) (by norm_num) hf h x
  set f : ℤ → ℝ := fun z => familyK n * rb n * (f1 z + f2 z + f3 z + f4 z) with hf
  have hev : ∀ h x, ev (1 / 2) h f x = familyK n * rb n * (ev (1 / 2) h f1 x + ev (1 / 2) h f2 x
      + ev (1 / 2) h f3 x + ev (1 / 2) h f4 x) := fun h x => by
    rw [hf, ev_smul, ev_add, ev_add, ev_add]
  have key := run_le_ev_inv (p := 1 / 2) (by norm_num) (by norm_num)
    (D := stepRule (n ^ 6) (familyU n) a b)
    (I := fun h x => h ≤ n ^ 6 ∧ ∀ i : Fin m, a i < n ^ 6 - h →
      (∀ j : Fin m, a j ≤ n ^ 6 - h → j ≤ i) → ¬ familyU n ^ (-(x - 1)) ≤ b i)
    (g := fg n) (f := f) (fun x => by
      rw [fg_zero]
      exact mul_nonneg hKr.le (by linarith [p1 x, p2 x, p3 x, p4 x])) ?_ ?_ (n ^ 6) 0
    ⟨le_rfl, fun i hi => by omega⟩
  · -- the expectation at the last date
    refine key.trans ?_
    rw [hev]
    have b1 : ev (1 / 2) (n ^ 6) f1 0 = 2 * ε * (n : ℝ) ^ 3 * P0 n := by
      rw [hf1, ev_smul, P0_eq]
    have b2 : ev (1 / 2) (n ^ 6) f2 0 ≤ 32 * Real.exp (-(√W / 4)) * (n : ℝ) ^ 3 * P0 n := by
      rw [hf2, ev_smul]
      have c1 := sq_tail hn1 A
      have c2 : Real.exp ((1 - A) / (n : ℝ) ^ 2) ≤ 2 * Real.exp (-(√W / 4)) := by
        have c3 : (1 - (A : ℝ)) / (n : ℝ) ^ 2 ≤ 1 / 2 + -(√W / 4) := by
          rw [div_le_iff₀ hq]
          have : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
            have : (3 : ℝ) ≤ n := by exact_mod_cast hn
            calc (9 : ℝ) = 3 ^ 2 := by norm_num
              _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 2
          linarith
        refine (Real.exp_le_exp.mpr c3).trans ?_
        rw [Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        refine le_of_sq_le_sq ?_ two_pos.le
        rw [← Real.exp_nat_mul]
        have : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
        rw [this]; linarith [Real.exp_one_lt_d9]
      have c4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 2 * (n : ℝ) ^ 4)) hP
      refine (mul_le_mul_of_nonneg_left (c1.trans c4) (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    have b3 : ev (1 / 2) (n ^ 6) f3 0
        ≤ 2400 * W * m * (κ + 1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 3 * P0 n := by
      rw [hf3, ev_smul, ev_sum]
      have c1 : ∑ i : Fin m, ev (1 / 2) (n ^ 6) (win n g (jj (familyU n) (b i))) 0
          ≤ ∑ _i : Fin m, 1200 * (κ + 1 / (n : ℝ) ^ 2) * P0 n := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (win_mass hn (by have : 0 ≤ (n : ℤ) ^ 2 := by positivity
                                omega) _).trans ?_
        have c2 := mul_le_mul_of_nonneg_right g2.le
          (by positivity : 0 ≤ 2 * (600 / (n : ℝ) ^ 2 * P0 n))
        have c3 : (κ * (n : ℝ) ^ 2 + 1) * (2 * (600 / (n : ℝ) ^ 2 * P0 n))
            = 1200 * (κ + 1 / (n : ℝ) ^ 2) * P0 n := by field_simp; ring
        rw [c3] at c2
        linarith
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at c1
      refine (mul_le_mul_of_nonneg_left c1 (by positivity)).trans (le_of_eq (by ring))
    have b4 : ev (1 / 2) (n ^ 6) f4 0
        ≤ (1 - ε)⁻¹ ^ 3 * Fq n κ * stepSum (vv ε n a) * (n : ℝ) ^ 3 * P0 n := by
      rw [hf4, ev_smul, ev_sum]
      have c1 : ∑ j : Fin m, ev (1 / 2) (n ^ 6) (fun z => (hh n a j.succ - hh n a j.castSucc)
          * tl ((n : ℝ) ^ 4 + (vv ε n a j.succ - κ) * (n : ℝ) ^ 2) z) 0
          ≤ ∑ j : Fin m, (n : ℝ) ^ 3 / (1 - ε) ^ 2 * Fq n κ * P0 n
            * (1 / 2 * (vv ε n a j.succ ^ 2 - vv ε n a j.castSucc ^ 2)
              * Real.exp (-vv ε n a j.succ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [ev_smul]
        have c2 := tail_shift hn (v := vv ε n a j.succ)
          (by rw [← vv_zero (ε := ε) (n := n) a]; exact vv_mono hε1 ha (Fin.zero_le _)) hκ hκ1
        refine (mul_le_mul_of_nonneg_left c2 (hdiff j)).trans (le_of_eq ?_)
        rw [vv_sq hn1 hε1 a j.succ, vv_sq hn1 hε1 a j.castSucc]
        unfold Fq; ring
      rw [← Finset.mul_sum] at c1
      refine (mul_le_mul_of_nonneg_left c1 (by positivity)).trans (le_of_eq ?_)
      unfold stepSum
      field_simp
    have b5 := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add b1.le b2) b3) b4) hKr.le
    refine b5.trans (le_of_eq ?_)
    unfold Sc; ring
  · -- the invariant
    rintro h x ⟨hh1, -⟩ hD
    have key : ∀ x' : ℤ, x' - 1 ≤ x → ∀ i : Fin m, a i < n ^ 6 - h →
        (∀ j : Fin m, a j ≤ n ^ 6 - h → j ≤ i) → ¬ familyU n ^ (-(x' - 1)) ≤ b i := by
      intro x' hx' i hi hj hc
      exact hD ⟨i, by omega, fun j hj' => hj j (by omega),
        (zpow_le_zpow_right₀ hu.le (by omega)).trans hc⟩
    exact ⟨⟨by omega, key _ (by omega)⟩, ⟨by omega, key _ (by omega)⟩⟩
  · -- a stop
    rintro h x ⟨hhN, hI⟩ ⟨i, hi, hj, hxi⟩
    have q1 := e0 f1 p1 (h + 1) x
    have q2 := e0 f2 p2 (h + 1) x
    have q3 := e0 f3 p3 (h + 1) x
    have q4 := e0 f4 p4 (h + 1) x
    rw [hev]
    rcases stop_cases hS hhN x with hc | ⟨hx, hc, hd⟩
    · exact hc.trans (mul_nonneg hKr.le (by linarith))
    refine hc.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hKr.le
    have hxr : (n : ℝ) ^ 4 < x := by rw [← level_cast]; exact_mod_cast hx
    rcases hd with hd | hd
    · -- close to the last date
      have r1 : ((h + 1 : ℕ) : ℝ) ≤ ev (1 / 2) (h + 1) f1 x := by
        rw [hf1, ev_smul]
        have e1 : (1 : ℝ) / 2 ≤ ev (1 / 2) (h + 1) (tl ((n : ℝ) ^ 4)) x :=
          (half_le_ev le_rfl (by norm_num) (h + 1) x).trans
            (ev_mono (by norm_num) (by norm_num) (tl_antitone hxr.le) _ _)
        have e3 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 2 * ε * (n : ℝ) ^ 3)
        linarith
      linarith
    have hh0 : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by positivity
    rcases le_or_gt (W * (n : ℝ) ^ 3) ((h + 1 : ℕ) : ℝ) with hW1 | hW1
    · -- very early stops
      have r2 : ((h + 1 : ℕ) : ℝ) ≤ ev (1 / 2) (h + 1) f2 x := by
        rw [hf2, ev_smul]
        have e2 := sq_excess_le_ev (p := 1 / 2) le_rfl (by norm_num) ((n : ℝ) ^ 4 + A) (h + 1) x
        have e4 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 8 / (n : ℝ))
        refine le_trans ?_ e4
        set y : ℝ := (x : ℝ) - (n : ℝ) ^ 4 with hy
        have s1 : √W * (n : ℝ) ^ 2 ≤ √(2 * ((h + 1 : ℕ) : ℝ) * n) := by
          have h4 : √(((n : ℝ) ^ 2) ^ 2) = (n : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
          rw [← h4, ← Real.sqrt_mul hW0.le]
          refine Real.sqrt_le_sqrt ?_
          have s2 := mul_le_mul_of_nonneg_right hW1 hn0.le
          have s3 : 0 ≤ ((h + 1 : ℕ) : ℝ) * n := by positivity
          have s4 : W * ((n : ℝ) ^ 2) ^ 2 = W * (n : ℝ) ^ 3 * n := by ring
          rw [s4]; linarith
        have s5 : 2 * (A : ℝ) ≤ y := by
          have s6 := mul_le_mul (by linarith : (1 : ℝ) / 2 ≤ 1 - ε) s1 (by positivity) hε2.le
          linarith
        have s7 := steps_le_sq hn1 hε1 hd
        have s8 : (h + 1 : ℕ) ≤ 2 * y ^ 2 / n := by
          refine s7.trans ?_
          rw [div_le_div_iff₀ (by positivity) hn0]
          have t1 : (1 : ℝ) / 4 ≤ (1 - ε) ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num) (by linarith : (1 : ℝ) / 2 ≤ 1 - ε) 2
            linarith
          have t2 := mul_le_mul_of_nonneg_right t1 (by positivity : 0 ≤ 4 * y ^ 2 * n)
          linarith
        have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
        have s9 : (x : ℝ) - ((n : ℝ) ^ 4 + A) = y - A := by rw [hy]; ring
        rw [s9, max_eq_left (by linarith)]
        have s10 : y ^ 2 ≤ (2 * (y - A)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have s11 := mul_le_mul_of_nonneg_left s10 (by positivity : 0 ≤ 2 / (n : ℝ))
        have s12 : 2 * y ^ 2 / (n : ℝ) = 2 / n * y ^ 2 := by ring
        rw [s12] at s8
        have s13 : 2 / (n : ℝ) * (2 * (y - A)) ^ 2 = 8 / n * (y - A) ^ 2 := by ring
        rw [s13] at s11
        exact s8.trans s11
      linarith
    rcases hi.lt_or_eq with hlt | heq
    · -- a stop after the start date
      have hxj := jj_eq hu hxi (hI i hlt hj)
      have r3 : ((h + 1 : ℕ) : ℝ) ≤ ev (1 / 2) (h + 1) f3 x := by
        rw [hf3, ev_smul, ev_sum]
        have s1 : 1 / 2 ≤ ev (1 / 2) (h + 1) (win n g x) x := by
          refine win_center g4 ?_ hx
          have t1 := pow_le_pow_left₀ (by positivity) g1 2
          have t2 := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (n : ℝ) ^ 3)
          have t3 : ε * κ ^ 2 * n * (n : ℝ) ^ 3 ≤ 1 * (κ * (n : ℝ) ^ 2) ^ 2 := by
            have := mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1)
              (by positivity : 0 ≤ (κ * (n : ℝ) ^ 2) ^ 2)
            refine le_trans (le_of_eq ?_) this
            ring
          linarith
        have s2 := Finset.single_le_sum (f := fun i : Fin m =>
          ev (1 / 2) (h + 1) (win n g (jj (familyU n) (b i))) x)
          (fun i _ => e0 _ (fun z => win_nonneg _ _ _) _ _) (Finset.mem_univ i)
        rw [← hxj] at s2
        have s3 := mul_le_mul_of_nonneg_left (s1.trans s2) (by positivity : 0 ≤ 2 * W * (n : ℝ) ^ 3)
        linarith
      linarith
    · -- a stop at a start date
      have hH : hh n a (i.rev).succ = ((h + 1 : ℕ) : ℝ) := by
        rw [hh_succ, Fin.rev_rev, heq]
        exact_mod_cast (by omega : n ^ 6 - (n ^ 6 - (h + 1)) = h + 1)
      have hlev := vv_level (ε := ε) hn1 a (i.rev).succ
      rw [hH] at hlev
      rw [hlev] at hd
      have r4 : ((h + 1 : ℕ) : ℝ) ≤ ev (1 / 2) (h + 1) f4 x := by
        rw [hf4, ev_smul, ev_sum]
        rw [← div_le_iff₀' (inv_pos.mpr hε2), div_inv_eq_mul]
        set H : ℝ := ((h + 1 : ℕ) : ℝ) with hHdef
        have tel := sum_telescope fun j : Fin (m + 1) => -min (hh n a j) H
        simp only [hh_zero, min_eq_left hh0.le, neg_zero, zero_sub, neg_neg] at tel
        have hlast : min (hh n a (Fin.last m)) H = H :=
          min_eq_right (by rw [← hH]; exact hh_mono ha (Fin.le_last _))
        rw [hlast] at tel
        rw [← tel, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [ev_smul]
        rcases le_or_gt H (hh n a j.castSucc) with hc1 | hc1
        · rw [min_eq_right hc1, min_eq_right (hc1.trans (sub_nonneg.mp (hdiff j)))]
          have := mul_nonneg (hdiff j) (e0 _ (tl_nonneg
            ((n : ℝ) ^ 4 + (vv ε n a j.succ - κ) * (n : ℝ) ^ 2)) (h + 1) x)
          linarith
        · have hj1 : j.succ ≤ (i.rev).succ := by
            by_contra hcon
            have t1 : (i.rev).succ ≤ j.castSucc := Fin.le_castSucc_iff.mpr (not_le.mp hcon)
            have t2 := hh_mono (n := n) ha t1
            rw [hH] at t2
            linarith
          have t3 := hh_mono (n := n) ha hj1
          rw [hH] at t3
          rw [min_eq_left hc1.le, min_eq_left t3]
          have t4 : -hh n a j.castSucc - -hh n a j.succ = hh n a j.succ - hh n a j.castSucc := by
            ring
          rw [t4]
          refine mul_le_mul_of_nonneg_left ?_ (hdiff j)
          have t5 := vv_mono (n := n) hε1 ha hj1
          have t6 := mul_le_mul_of_nonneg_right t5 hq.le
          have t7 := cheb_lower (p := 1 / 2) (by norm_num) (by norm_num) (h + 1) x
            (j := (n : ℝ) ^ 4 + (vv ε n a j.succ - κ) * (n : ℝ) ^ 2)
            (t := κ * (n : ℝ) ^ 2) (by positivity) (by linarith)
          refine le_trans ?_ t7
          have t8 : ((h + 1 : ℕ) : ℝ) / (κ * (n : ℝ) ^ 2) ^ 2 ≤ ε := by
            rw [div_le_iff₀ (by positivity)]
            have t9 := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (n : ℝ) ^ 3)
            have t10 : ε * κ ^ 2 * n * (n : ℝ) ^ 3 = ε * (κ * (n : ℝ) ^ 2) ^ 2 := by ring
            rw [t10] at t9
            have t11 : 0 ≤ W * (n : ℝ) ^ 3 := by positivity
            linarith
          linarith
      linarith

end

/-! ## The limit -/

theorem stepSum_le_one {m : ℕ} (v : Fin (m + 1) → ℝ) (h0 : v 0 = 0) (hv : Monotone v) :
    stepSum v ≤ 1 := step_sum_le_one v h0 hv

/-- In units of the scale `Sc n` and up to an arbitrarily small error, a step barrier gains at most
the sum `stepSum` of its rescaled start dates, for all large `n`. -/
theorem step_upper_limit (m : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ (a : Fin m → ℕ) (b : Fin m → ℝ), Monotone a →
      value (N := n ^ 6) (familyU n) (familyR n) (familyK n) (stepTime (familyU n) a b)
        - euro (n ^ 6) (familyU n) (familyR n) (familyK n)
        ≤ Sc n * (stepSum (vv ε n a) + η) := by
  -- the error of the last term is continuous in the parameters
  have c1 : ContinuousAt (fun t : ℝ => 2 * t + (1 - t)⁻¹ ^ 3 * (Real.exp t
      * (Real.exp t + 1200 * t)) - 1) 0 := by
    have h1 : ContinuousAt (fun t : ℝ => (1 - t)⁻¹) 0 :=
      ContinuousAt.inv₀ (by fun_prop) (by norm_num)
    exact ((by fun_prop : ContinuousAt (fun t : ℝ => 2 * t) 0).add
      ((h1.pow 3).mul (by fun_prop))).sub continuousAt_const
  have c2 : (2 * (0 : ℝ) + (1 - 0)⁻¹ ^ 3 * (Real.exp 0 * (Real.exp 0 + 1200 * 0)) - 1) < η / 4 := by
    simp; linarith
  obtain ⟨ε, hε, hε1, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      2 * ε + (1 - ε)⁻¹ ^ 3 * (Real.exp ε * (Real.exp ε + 1200 * ε)) - 1 < η / 4 := by
    have h1 := (c1.eventually (gt_mem_nhds c2)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      Ioc_mem_nhdsGT (by norm_num)
    obtain ⟨t, h3, h4⟩ := (h1.and h2).exists
    exact ⟨t, h4.1, h4.2, h3⟩
  refine ⟨ε, hε, hε1, ?_⟩
  -- the cut-off `W`
  obtain ⟨W, hW, hW1⟩ : ∃ W : ℝ, 1 ≤ W ∧ 32 * Real.exp (-(√W / 4)) ≤ η / 4 := by
    refine ⟨(max 1 (4 * (128 / η))) ^ 2, one_le_pow₀ (le_max_left _ _), ?_⟩
    rw [Real.sqrt_sq (le_trans zero_le_one (le_max_left _ _))]
    have h1 : 128 / η ≤ max 1 (4 * (128 / η)) / 4 := by linarith [le_max_right 1 (4 * (128 / η))]
    have h2 : Real.exp (-(max 1 (4 * (128 / η)) / 4)) ≤ (128 / η)⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) (h1.trans ?_)
      linarith [Real.add_one_le_exp (max 1 (4 * (128 / η)) / 4)]
    rw [inv_div] at h2
    linarith
  set κ := min ε (η / 4 / (4800 * W * (m + 1))) with hκd
  have hW0 : 0 < W := by linarith
  have hκ : 0 < κ := lt_min hε (by positivity)
  have hκε : κ ≤ ε := min_le_left _ _
  have hκ2 : 4800 * W * (m + 1) * κ ≤ η / 4 := by
    have := min_le_right ε (η / 4 / (4800 * W * (m + 1)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  filter_upwards [fg_nonpos_of_shallow hε hε1, tendsto_inv_sq.eventually (gt_mem_nhds hκ),
    eventually_ge_real (4 * W / (ε * κ ^ 2)), eventually_ge_atTop 3] with n hS h1 h2 hn a b ha
  have hC : 4 * W ≤ ε * κ ^ 2 * n := by
    rw [div_le_iff₀ (by positivity)] at h2; linarith
  refine (step_upper hn hε hε1 hS hW hκ (by linarith) hC b ha).trans
    (mul_le_mul_of_nonneg_left ?_ (Sc_nonneg n))
  have hs0 : 0 ≤ stepSum (vv ε n a) := Finset.sum_nonneg fun i _ => by
    have h3 := vv_mono (n := n) hε1 ha (Fin.castSucc_lt_succ (i := i)).le
    have h4 : 0 ≤ vv ε n a i.castSucc := by
      rw [← vv_zero (ε := ε) (n := n) a]; exact vv_mono hε1 ha (Fin.zero_le _)
    have h5 := pow_le_pow_left₀ h4 h3 2
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hs1 := stepSum_le_one (vv ε n a) (vv_zero a) (vv_mono hε1 ha)
  have e1 : 2400 * W * m * (κ + 1 / (n : ℝ) ^ 2) ≤ η / 4 := by
    have h3 : κ + 1 / (n : ℝ) ^ 2 ≤ 2 * κ := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2400 * W * m)
    have h5 : 0 ≤ 4800 * W * κ := by positivity
    linarith
  have e2 : (1 - ε)⁻¹ ^ 3 * Fq n κ ≤ (1 - ε)⁻¹ ^ 3 * (Real.exp ε * (Real.exp ε + 1200 * ε)) := by
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (by linarith)) 3)
    unfold Fq
    refine mul_le_mul (Real.exp_le_exp.mpr hκε) ?_ (by positivity) (Real.exp_pos _).le
    have := Real.exp_le_exp.mpr (by linarith : 1 / (n : ℝ) ^ 2 ≤ ε)
    linarith
  have e3 : 1 ≤ (1 - ε)⁻¹ ^ 3 * (Real.exp ε * (Real.exp ε + 1200 * ε)) := by
    have h3 : 1 ≤ (1 - ε)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
    have h4 : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h3)
      (one_le_mul_of_one_le_of_one_le h4 (by linarith))
  set Z := (1 - ε)⁻¹ ^ 3 * (Real.exp ε * (Real.exp ε + 1200 * ε))
  have e4 : (1 - ε)⁻¹ ^ 3 * Fq n κ * stepSum (vv ε n a) ≤ Z * stepSum (vv ε n a) :=
    mul_le_mul_of_nonneg_right e2 hs0
  have e5 := mul_le_mul_of_nonneg_left hs1 (by linarith : 0 ≤ Z - 1)
  linarith

/-- The premium is at most the scale, up to an arbitrarily small share. -/
theorem amer_upper_limit {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    amer (n ^ 6) (familyU n) (familyR n) (familyK n)
      - euro (n ^ 6) (familyU n) (familyR n) (familyK n) ≤ Sc n * (1 + η) := by
  have c1 : ContinuousAt (fun t : ℝ => 2 * t + Real.exp t / (1 - t) ^ 2) 0 :=
    (by fun_prop : ContinuousAt (fun t : ℝ => 2 * t) 0).add
      (ContinuousAt.div (f := fun t : ℝ => Real.exp t) (g := fun t : ℝ => (1 - t) ^ 2)
        (by fun_prop) (by fun_prop) (by norm_num))
  have c2 : 2 * (0 : ℝ) + Real.exp 0 / (1 - 0) ^ 2 < 1 + η := by simp; linarith
  obtain ⟨ε, hε, hε1, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      2 * ε + Real.exp ε / (1 - ε) ^ 2 < 1 + η := by
    have h1 := (c1.eventually (gt_mem_nhds c2)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      Ioc_mem_nhdsGT (by norm_num)
    obtain ⟨t, h3, h4⟩ := (h1.and h2).exists
    exact ⟨t, h4.1, h4.2, h3⟩
  filter_upwards [fg_nonpos_of_shallow hε hε1, tendsto_inv_sq.eventually (gt_mem_nhds hε),
    eventually_ge_atTop 1] with n hS h1 hn
  refine (amer_upper hn hε hε1 hS).trans (mul_le_mul_of_nonneg_left ?_ (Sc_nonneg n))
  have h2 : 0 < (1 - ε) ^ 2 := by have : 0 < 1 - ε := by linarith
                                  positivity
  have h3 := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h1.le) h2.le
  linarith

end StepBarriersAmericanPutExactRate1M
