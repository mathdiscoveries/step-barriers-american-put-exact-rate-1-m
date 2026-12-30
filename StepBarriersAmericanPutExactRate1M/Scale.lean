/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Entry
public import StepBarriersAmericanPutExactRate1M.Hit

/-!
# The time scale of a contract

Let `0 < l ≤ 1/10`, `a = rate s l` and `Q = P(X_N ≥ c)`, where `X_N` is the final position. Under
the hypotheses of `exists_time` the file finds a time scale `t` such that the value of early
exercise is at least `e^(-420) a t Q`. The other conditions on `t` in `exists_time` are those of
`entry_decay` in `UpperBound.lean`. That theorem bounds the probability of entering the exercise
region with at least `max h0 (i t)` steps left by `C5 Q / (i + 1)³`, for `i ≤ H / t`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  rw [this]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n

section
variable {s l k : ℝ}

/-- The gain at a fixed date in a window of depths. -/
theorem gain_window (hs : 0 < s) (hl : 0 < l) {t : ℕ} {x : ℤ} {Y : ℝ} (hx : k < (x : ℝ))
    (hY : l * (x - k) ≤ Y)
    (H : rate s l * t / 8 ≤ 1 - (1 - rate s l) ^ t - call s l t (x - k)) :
    Real.exp (-Y) * (rate s l * t / 8) ≤ gain s l k t x := by
  rw [← gain_formula hs t hx] at H
  have h1 := mul_le_mul_of_nonneg_left H (Real.exp_pos (-(l * (x - k)))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hY)) ?_) h1
  have := rate_pos hs hl
  positivity

variable {N : ℕ} {c : ℤ} {D : ℕ}

/-- The value when the tail scale is large. -/
theorem prem_ge_of_large (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1 / 10) (hk : -1 < k + 1 / l)
    (hc : k + 8 ≤ c) (hc1 : (c : ℝ) ≤ k + 9)
    (hJ : ev (pst s l) N (tl (c : ℝ)) 0 / 8
      ≤ ev (pst s l) N (tl ((c + 2 * (D - 1) : ℤ) : ℝ)) 0)
    (hD : 100 / l ≤ D) :
    rate s l / (l * dl s l) / 256 * ev (pst s l) N (tl (c : ℝ)) 0 ≤ prem s l k N := by
  have hp := (half_lt_pst hs hl).le
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  have ha := rate_pos hs hl
  have hd := dl_pos hs hl
  have hd3 := third_le_dl hs hl (by linarith)
  have hl2 : 10 ≤ 1 / l := by rw [le_div_iff₀ hl]; linarith
  have e100 : 100 / l = 100 * (1 / l) := by ring
  set j : ℤ := ⌈k + 1 / l⌉ with hj
  have j1 : k + 1 / l ≤ j := Int.le_ceil _
  have j2 : (j : ℝ) < k + 1 / l + 1 := Int.ceil_lt_add_one _
  have j0 : 0 ≤ j := by
    have : (-1 : ℝ) < j := lt_of_lt_of_le hk j1
    have : (-1 : ℤ) < j := by exact_mod_cast this
    omega
  set d : ℕ := ⌈64 / (l * dl s l)⌉₊ with hdd
  have hld : 0 < l * dl s l := mul_pos hl hd
  have d1 : 1 ≤ d := Nat.ceil_pos.mpr (by positivity)
  have hJc : ((c + 2 * (D - 1) : ℤ) : ℝ) = c + 2 * D - 2 := by push_cast; ring
  have h1 := tail_le_hit (s := s) (l := l) (j := j) (J := ((c + 2 * (D - 1) : ℤ) : ℝ))
    (by rw [hJc]; linarith) d1 (fun h hh => by
      have hh1 : (h : ℝ) < 64 / (l * dl s l) := Nat.lt_ceil.mp hh
      rw [lt_div_iff₀ hld] at hh1
      have hh2 : dl s l * h ≤ 64 * (1 / l) := by
        rw [mul_one_div, le_div_iff₀ hl]; linarith
      have hT : 0 < 135 * (1 / l) := by positivity
      refine (cheb_upper hp0 hp1 h j hT ?_).trans ?_
      · have : (2 * pst s l - 1) * (h : ℝ) = dl s l * h := rfl
        rw [this, hJc]; linarith
      · rw [div_le_iff₀ (by positivity)]
        have a1 : l * (l / 3) * h ≤ l * dl s l * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd3 hl.le) (Nat.cast_nonneg h)
        have a2 : (h : ℝ) ≤ 192 * (1 / l) ^ 2 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          linarith
        have a3 : 0 ≤ (1 / l) ^ 2 := sq_nonneg _
        rw [mul_pow]; linarith) hp N j0
  have h2 := hit_le_prem (s := s) (l := l) (k := k) (g0 := rate s l / (l * dl s l) / 24)
    (by positivity) (j := j) d1 (fun h hh => gain_far hs hl hl1 j1 j2 (by
      have a1 : 64 / (l * dl s l) ≤ h := (Nat.le_ceil _).trans (by exact_mod_cast hh)
      rw [div_le_iff₀ hld] at a1
      linarith)) N j0
  have h3 := ev_mono hp0 hp1 (tl_antitone (by linarith : (c : ℝ) ≤ j)) N 0
  set Q := ev (pst s l) N (tl (c : ℝ)) 0
  have h4 : 3 / 32 * Q ≤ hit s l j d N 0 := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4
    (by positivity : 0 ≤ rate s l / (l * dl s l) / 24)
  linarith

/-- The value when the tail scale is moderate and large compared with the time scale. -/
theorem prem_ge_of_moderate (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1 / 10)
    (hc : k + 8 ≤ c) (hc1 : (c : ℝ) ≤ k + 9)
    (hQ : 0 < ev (pst s l) N (tl (c : ℝ)) 0)
    (hQD : ev (pst s l) N (tl ((c + 2 * D : ℤ) : ℝ)) 0 ≤ ev (pst s l) N (tl (c : ℝ)) 0 / 8)
    (hJ : ev (pst s l) N (tl (c : ℝ)) 0 / 8
      ≤ ev (pst s l) N (tl ((c + 2 * (D - 1) : ℤ) : ℝ)) 0)
    (hD : (D : ℝ) ≤ 100 / l) {t : ℕ} (ht : 1 ≤ t) (htN : t ≤ N) (htH : l * dl s l * t ≤ 1)
    (hDt : 1000 * mu s l t ≤ D ∨ t = 1) :
    Real.exp (-401) * (rate s l * t / 8) * (ev (pst s l) N (tl (c : ℝ)) 0 / 64)
      ≤ prem s l k N := by
  have hp := (half_lt_pst hs hl).le
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  have ha := rate_pos hs hl
  have hd := dl_pos hs hl
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  obtain ⟨n, rfl⟩ : ∃ n, N = n + t := ⟨N - t, by omega⟩
  have hlD : l * D ≤ 100 := by
    have := mul_le_mul_of_nonneg_left hD hl.le
    rwa [mul_div_cancel₀ _ hl.ne'] at this
  have hY : ∀ x : ℤ, x < c + 4 * D → l * ((x : ℝ) - k) ≤ 401 := fun x hx => by
    have h1 : (x : ℝ) < c + 4 * D := by exact_mod_cast hx
    have h2 : l * ((x : ℝ) - k) ≤ l * (4 * D + 9) :=
      mul_le_mul_of_nonneg_left (by linarith) hl.le
    linarith
  have hg0 : 0 ≤ Real.exp (-401) * (rate s l * t / 8) := by positivity
  set Q := ev (pst s l) (n + t) (tl (c : ℝ)) 0 with hQdef
  -- the far tail
  have hfar : ev (pst s l) n (tl ((c + 4 * D : ℤ) : ℝ)) 0 ≤ Q / 32 := by
    have h1 := tail_geometric hp0 hp1 (n + t) c D hQ hQD 2
    have e : (c + 2 * D * (2 : ℕ) : ℤ) = c + 4 * D := by push_cast; ring
    rw [e, ev_comp] at h1
    have h2 := ev_mono hp0 hp1 (f := fun z => 1 / 2 * tl ((c + 4 * D : ℤ) : ℝ) z)
      (fun z => half_mul_le_ev hp hp1 (tl_monotone ((c + 4 * D : ℤ) : ℝ))
        (tl_nonneg _) t z) n 0
    rw [ev_smul] at h2
    linarith
  rcases hDt with hDt | rfl
  · have hL := three_le_Lf hs hl (by linarith) ht1 htH
    have hmu := sqrt_le_mu hs hl ht1 (by linarith : 1 ≤ Lf l t)
    have hsq1 : 1 ≤ √(t : ℝ) := Real.one_le_sqrt.mpr ht1
    have hff : √(t : ℝ) ≤ ff l t := sqrt_le_ff ht1 (by linarith)
    have hmu' : dl s l * t + √(t : ℝ) ≤ mu s l t := by unfold mu; linarith
    have hdt : 0 ≤ dl s l * t := by positivity
    have hnear : 3 / 64 * Q ≤ ev (pst s l) n (tl ((c + D : ℤ) : ℝ)) 0 := by
      rcases le_or_gt (c + D : ℤ) 0 with h0 | h0
      · have h1 := (half_le_ev hp hp1 n 0).trans
          (ev_mono hp0 hp1 (tl_antitone (by exact_mod_cast h0 : ((c + D : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ))) n 0)
        have h2 : Q ≤ 1 := ev_tl_le_one hp0 hp1 _ _ _
        linarith
      · have hJc : ((c + 2 * (D - 1) : ℤ) : ℝ) = c + 2 * D - 2 := by push_cast; ring
        have hjc : ((c + D : ℤ) : ℝ) = c + D := by push_cast; ring
        have h1 := tail_le_hit (s := s) (l := l) (j := c + D)
          (J := ((c + 2 * (D - 1) : ℤ) : ℝ)) (by rw [hJc, hjc]; linarith) ht (fun h hh => by
            have hh1 : (h : ℝ) ≤ t := by exact_mod_cast hh.le
            have hT : 0 < 8 * √(t : ℝ) := by positivity
            refine (cheb_upper hp0 hp1 h _ hT ?_).trans ?_
            · have e : (2 * pst s l - 1) * (h : ℝ) = dl s l * h := rfl
              have := mul_le_mul_of_nonneg_left hh1 hd.le
              rw [e, hJc, hjc]; linarith
            · rw [mul_pow, Real.sq_sqrt (by linarith), div_le_iff₀ (by positivity)]
              linarith) hp (n + t) h0.le
        have h2 := hit_le_two_mul hp (c + D) ht n 0
        have h3 := ev_mono hp0 hp1 (tl_antitone (by rw [hjc]; linarith :
          (c : ℝ) ≤ ((c + D : ℤ) : ℝ))) (n + t) 0
        linarith
    refine le_trans ?_ (window_le_prem hg0 ht (n := n) (z1 := c + D) (z2 := c + 4 * D) (by omega)
      (fun x h1 h2 => gain_window hs hl ?_ (hY x h2) ?_))
    · exact mul_le_mul_of_nonneg_left (by linarith) hg0
    · have : ((c + D : ℤ) : ℝ) ≤ x := by exact_mod_cast h1
      push_cast at this; linarith
    · have : ((c + D : ℤ) : ℝ) ≤ x := by exact_mod_cast h1
      push_cast at this
      exact gain_of_deep hs hl (by linarith) ht htH (by linarith)
  · have hnear : Q ≤ ev (pst s l) n (tl ((c - 1 : ℤ) : ℝ)) 0 := by
      rw [hQdef, ev_comp]
      refine ev_mono hp0 hp1 (fun z => ?_) n 0
      rcases le_or_gt (c - 1) z with hz | hz
      · rw [tl_of_le (by exact_mod_cast hz)]; exact ev_tl_le_one hp0 hp1 _ _ _
      · rw [tl_of_lt (by exact_mod_cast hz)]
        refine (ev_mono_range hp0 hp1 (g := fun _ => 0) 1 z (fun y _ hy => ?_)).trans
          (ev_const 1 0 z).le
        rw [tl_of_lt (by exact_mod_cast (by push_cast at hy; omega : y < c))]
    refine le_trans ?_ (window_le_prem hg0 ht (n := n) (z1 := c - 1) (z2 := c + 4 * D) (by omega)
      (fun x h1 h2 => gain_window hs hl ?_ (hY x h2) ?_))
    · exact mul_le_mul_of_nonneg_left (by linarith) hg0
    · have : ((c - 1 : ℤ) : ℝ) ≤ x := by exact_mod_cast h1
      push_cast at this; linarith
    · have : ((c - 1 : ℤ) : ℝ) ≤ x := by exact_mod_cast h1
      push_cast at this
      rw [call_eq_zero hs (by push_cast; linarith)]
      simp only [Nat.cast_one, mul_one, pow_one]
      linarith

/-- **Choice of the time scale.** -/
theorem exists_time (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1 / 10) (hk : -1 < k + 1 / l)
    (hN : 1 ≤ N) (hc : k + 8 ≤ c) (hc1 : (c : ℝ) ≤ k + 9)
    (hQ : 0 < ev (pst s l) N (tl (c : ℝ)) 0) {H : ℕ} (hH : H = ⌊1 / (l * dl s l)⌋₊) (hH1 : 1 ≤ H) :
    ∃ t, 1 ≤ t ∧ t ≤ H ∧
      Real.exp (-420) * (rate s l * t) * ev (pst s l) N (tl (c : ℝ)) 0 ≤ prem s l k N ∧
      (t = H ∨ N ≤ t ∨ ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ 2000 * mu s l t ∧
        ev (pst s l) N (tl ((c + 2 * D : ℤ) : ℝ)) 0 ≤ ev (pst s l) N (tl (c : ℝ)) 0 / 8) := by
  classical
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  have ha := rate_pos hs hl
  have hd := dl_pos hs hl
  have hld : 0 < l * dl s l := mul_pos hl hd
  set Q := ev (pst s l) N (tl (c : ℝ)) 0 with hQdef
  have hHle : ∀ t : ℕ, t ≤ H → l * dl s l * t ≤ 1 := fun t ht => by
    have h1 : (t : ℝ) ≤ 1 / (l * dl s l) :=
      le_trans (by exact_mod_cast ht) (hH ▸ Nat.floor_le (by positivity))
    rw [le_div_iff₀ hld] at h1; linarith
  have hex : ∃ D : ℕ, ev (pst s l) N (tl ((c + 2 * D : ℤ) : ℝ)) 0 ≤ Q / 8 := by
    refine ⟨N + c.natAbs + 1, le_trans ?_ (by positivity : 0 ≤ Q / 8)⟩
    refine (ev_mono_range hp0 hp1 (g := fun _ => 0) N 0 (fun y _ hy => ?_)).trans
      (ev_const N 0 0).le
    have h1 := neg_abs_le c
    have h2 := abs_nonneg c
    rw [tl_of_lt (by exact_mod_cast (by push_cast; omega :
      y < c + 2 * ((N + c.natAbs + 1 : ℕ) : ℤ)))]
  set D := Nat.find hex with hDdef
  have hQD : ev (pst s l) N (tl ((c + 2 * D : ℤ) : ℝ)) 0 ≤ Q / 8 := Nat.find_spec hex
  have hD1 : 1 ≤ D := by
    by_contra hcon
    have : D = 0 := by omega
    rw [this] at hQD
    simp only [Nat.cast_zero, mul_zero, add_zero] at hQD
    linarith
  have hJ : Q / 8 ≤ ev (pst s l) N (tl ((c + 2 * (D - 1) : ℤ) : ℝ)) 0 := by
    have := Nat.find_min hex (m := D - 1) (by omega)
    rw [Nat.cast_sub hD1] at this
    exact (not_le.mp this).le
  have hexp : Real.exp (-420) ≤ Real.exp (-401) / 512 := by
    have h1 := two_pow_le_exp 19
    have h2 : Real.exp (-401) = Real.exp (-420) * Real.exp ((19 : ℕ) : ℝ) := by
      rw [← Real.exp_add]; norm_num
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-420)).le
    have h4 := Real.exp_pos (-420)
    have h5 : (2 : ℝ) ^ 19 = 524288 := by norm_num
    rw [h5] at h3
    rw [h2, le_div_iff₀ (by norm_num)]
    exact le_trans (by linarith) h3
  have hexp1 : Real.exp (-401) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  rcases le_or_gt (100 / l) D with hDl | hDl
  · refine ⟨H, hH1, le_rfl, ?_, Or.inl rfl⟩
    refine le_trans ?_ (prem_ge_of_large hs hl hl1 hk hc hc1 hJ hDl)
    refine mul_le_mul_of_nonneg_right ?_ hQ.le
    have h1 : (H : ℝ) ≤ 1 / (l * dl s l) := hH ▸ Nat.floor_le (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 ha.le
    have h3 : 0 ≤ rate s l * H := by positivity
    have h4 := mul_le_mul_of_nonneg_right (by linarith : Real.exp (-420) ≤ 1 / 256) h3
    have h5 : rate s l / (l * dl s l) / 256 = 1 / 256 * (rate s l * (1 / (l * dl s l))) := by ring
    rw [h5]; linarith
  · have hval : ∀ t : ℕ, 1 ≤ t → t ≤ N → t ≤ H → (1000 * mu s l t ≤ D ∨ t = 1) →
        Real.exp (-420) * (rate s l * t) * Q ≤ prem s l k N := fun t h1 h2 h3 h4 => by
      refine le_trans ?_ (prem_ge_of_moderate hs hl hl1 hc hc1 hQ hQD hJ hDl.le h1 h2
        (hHle t h3) h4)
      have h5 : 0 ≤ rate s l * t * Q := by positivity
      have h6 := mul_le_mul_of_nonneg_right hexp h5
      linarith
    have hmin : 1 ≤ min N H := by omega
    by_cases h1 : 1000 * mu s l ((1 : ℕ) : ℝ) ≤ D
    · set P : ℕ → Prop := fun t => 1 ≤ t ∧ 1000 * mu s l t ≤ D with hP
      set t := Nat.findGreatest P (min N H) with ht
      have t1 : P t := Nat.findGreatest_spec (P := P) hmin ⟨le_rfl, h1⟩
      have t2 : t ≤ min N H := Nat.findGreatest_le _
      refine ⟨t, t1.1, by omega, hval t t1.1 (by omega) (by omega) (Or.inl t1.2), ?_⟩
      rcases eq_or_lt_of_le t2 with t3 | t3
      · omega
      · refine Or.inr (Or.inr ⟨D, hD1, ?_, hQD⟩)
        have t4 : ¬ P (t + 1) := Nat.findGreatest_is_greatest (P := P) (n := min N H)
          (by omega) t3
        have t5 : (D : ℝ) < 1000 * mu s l ((t + 1 : ℕ) : ℝ) := by
          by_contra hcon; exact t4 ⟨by omega, not_lt.mp hcon⟩
        have t6 : (1 : ℝ) ≤ t := by exact_mod_cast t1.1
        have t7 := mu_succ_le hs hl t6
          (by linarith [three_le_Lf hs hl (by linarith) t6 (hHle t (by omega))])
        push_cast at t5
        linarith
    · refine ⟨1, le_rfl, hH1, hval 1 le_rfl hN hH1 (Or.inr rfl), Or.inr (Or.inr ⟨D, hD1, ?_, hQD⟩)⟩
      have h2 : 0 ≤ mu s l ((1 : ℕ) : ℝ) := by
        have a1 : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) := by norm_num
        exact (Real.sqrt_nonneg _).trans (sqrt_le_mu hs hl a1
          (by linarith [three_le_Lf hs hl (by linarith) a1 (hHle 1 hH1)]))
      linarith [not_le.mp h1]

end

end StepBarriersAmericanPutExactRate1M
