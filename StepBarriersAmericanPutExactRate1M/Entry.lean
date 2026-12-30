/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Gain

/-!
# How often the exercise region is entered

Let `s > 0`, `0 < l ≤ 1` and `1 / ep² ≤ b ≤ 1 / (l δ)`, where `δ = dl s l`. The probability of a
visit to the exercise region with at least `b` steps left is at most
`16 P(X_N ≥ k + (ep / 20) μ(b))`, where `X_N` is the final position. Under the hypotheses of
`tail_decay` on `t`, `b` and `c`, this tail is at most `C4 (t / b)³ P(X_N ≥ c)`.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

section
variable {s l k : ℝ} {B : ℕ → ℤ}

/-- Before the time `1 / (l δ)` the diffusive scale is at most `4 / l`. -/
theorem ff_le_inv (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1) {b : ℝ} (hb : 1 ≤ b)
    (hH : l * dl s l * b ≤ 1) : ff l b ≤ 4 / l := by
  have hd := third_le_dl hs hl hl1
  have hb0 : 0 < b := by linarith
  have hsq : √b ^ 2 = b := Real.sq_sqrt hb0.le
  have hr : 0 < √b := Real.sqrt_pos.mpr hb0
  set w := l * √b with hw
  have hw0 : 0 < w := mul_pos hl hr
  have hw2 : w ^ 2 ≤ 3 := by
    have h1 : w ^ 2 = 3 * (l * (l / 3) * b) := by rw [hw, mul_pow, hsq]; ring
    have h2 : l * (l / 3) * b ≤ l * dl s l * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hl.le) hb0.le
    linarith
  have hw3 : w ≤ 2 := le_of_sq_le_sq (by linarith) (by norm_num)
  have hlog := Real.one_sub_inv_le_log_of_pos hw0
  have hL : w ^ 2 * Lf l b ≤ 4 ^ 2 := by
    have h1 : Lf l b ≤ 3 + w⁻¹ := by unfold Lf; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg w)
    have h3 : w ^ 2 * w⁻¹ = w := by field_simp
    linarith
  refine (min_le_right _ _).trans ?_
  rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
  have : b * Lf l b * l ^ 2 = w ^ 2 * Lf l b := by rw [hw, mul_pow, hsq]; ring
  linarith

/-- At a position in the exercise region with at least `b` steps left, the depth plus the drift over
the remaining steps is at least `(ep / 5) μ(b)`. -/
theorem region_deep (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1) {b h : ℕ} {x : ℤ}
    (H : InRegion s l k h x) (hbh : b ≤ h + 1) (hb : 1 ≤ ep ^ 2 * b) (hH : l * dl s l * b ≤ 1) :
    ep / 5 * mu s l b ≤ (x - k) + dl s l * (h + 1) := by
  have he := ep_pos
  have he1 := ep_le
  have hd := dl_pos hs hl
  have hbh' : (b : ℝ) ≤ h + 1 := by exact_mod_cast hbh
  have hbr : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hy : 0 < (x : ℝ) - k := sub_pos.mpr H.1
  have hb1 : (1 : ℝ) ≤ b := by
    refine hb.trans (mul_le_of_le_one_left hbr ?_)
    exact pow_le_one₀ he.le (by linarith)
  have hLb := three_le_Lf hs hl hl1 hb1 hH
  have hmu0 : 0 ≤ mu s l b := (Real.sqrt_nonneg _).trans (sqrt_le_mu hs hl hb1 (by linarith))
  rcases le_or_gt (l * dl s l * ((h + 1 : ℕ) : ℝ)) 1 with hc | hc
  · have hh1 : (1 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hLh := three_le_Lf hs hl hl1 hh1 hc
    have hG : 0 ≤ 1 - (1 - rate s l) ^ (h + 1) - call s l (h + 1) (x - k) := by
      rw [← gain_formula hs (h + 1) H.1]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (ev_le_of_inRegion H))
    have h1 := deep_of_gain hs hl hl1 (h := h + 1)
      (hb.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hbh) (sq_nonneg _))) hc hy hG
    have h2 := mu_mono hs hl hb1 (by exact_mod_cast hbh : (b : ℝ) ≤ ((h + 1 : ℕ) : ℝ))
      (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 he.le
    have h4 := mul_nonneg he.le hmu0
    push_cast at h1 h3
    linarith
  · have h1 := ff_le_inv hs hl hl1 hb1 hH
    have h2 : 1 / l ≤ dl s l * (h + 1) := by
      rw [div_le_iff₀ hl]; push_cast at hc; linarith
    have h3 : mu s l b ≤ 5 * (dl s l * (h + 1)) := by
      have h4 := mul_le_mul_of_nonneg_left hbh' hd.le
      have h5 : 4 / l = 4 * (1 / l) := by ring
      unfold mu; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ ep / 5)
    have h5 : ep * (dl s l * (h + 1)) ≤ 1 * (dl s l * (h + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- The entry probability is bounded by a tail of the walk at the last date. -/
theorem entry_le (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1)
    (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x) {b : ℕ} (hb : 1 ≤ ep ^ 2 * b)
    (hH : l * dl s l * b ≤ 1) (h : ℕ) (x : ℤ) :
    entry s l B b h x ≤ 16 * ev (pst s l) h (tl (k + ep / 20 * mu s l b)) x := by
  have hp := (half_lt_pst hs hl).le
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  rw [← ev_smul]
  refine run_le_ev hp0 hp1 (fun x => ?_) (fun h x hx => ?_) h x
  · rw [ite_eq_right (by omega)]; exact mul_nonneg (by norm_num) (tl_nonneg _ _)
  · have h0 := ev_nonneg hp0 hp1
      (fun z => mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (tl_nonneg (k + ep / 20 * mu s l b) z))
      (h + 1) x
    split_ifs with hc
    · have h1 := region_deep hs hl hl1 ((hB h x).mpr hx) hc.2 hb hH
      have h2 := sixteenth_le_ev hp hp1 (h + 1) x
      have hy : 0 < (x : ℝ) - k := sub_pos.mpr ((hB h x).mpr hx).1
      have h3 : k + ep / 20 * mu s l b ≤ x + (2 * pst s l - 1) * ((h + 1 : ℕ) : ℝ) / 4 := by
        have : (2 * pst s l - 1) * ((h + 1 : ℕ) : ℝ) = dl s l * (h + 1) := by push_cast; rfl
        rw [this]; linarith
      have h4 := h2.trans (ev_mono hp0 hp1 (tl_antitone h3) (h + 1) x)
      rw [ev_smul]; linarith
    · exact h0

theorem entry_eq_zero {b N : ℕ} (hb : N < b) (x : ℤ) : entry s l B b N x ≤ 0 := by
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  have h1 := run_mono hp0 hp1 (D := fun h x => B h ≤ x)
    (g := fun h _ => if 1 ≤ h ∧ b ≤ h then (1 : ℝ) else 0) (g' := fun _ _ => 0)
    (fun x => by rw [ite_eq_right (by omega)]) N
    (fun h x hh _ => by rw [ite_eq_right (by omega)]) N le_rfl x
  refine h1.trans ?_
  have h2 := run_le_ev hp0 hp1 (D := fun h x => B h ≤ x) (g := fun _ _ => (0 : ℝ)) (f := fun _ => 0)
    (fun _ => le_rfl) (fun h x _ => by rw [ev_const]) N x
  rwa [ev_const] at h2

/-- The constant of the polynomial decay. -/
noncomputable def C4 : ℝ := 8 * (Nat.factorial 12 : ℝ) * (160000 / ep) ^ 12

theorem C4_ge : 1 ≤ C4 := by
  have he := ep_pos
  have he1 := ep_le
  have h1 : (1 : ℝ) ≤ Nat.factorial 12 := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos 12)
  have h2 : 1 ≤ 160000 / ep := by rw [one_le_div he]; linarith
  have h3 := one_le_pow₀ h2 (n := 12)
  have h4 := one_le_mul_of_one_le_of_one_le h1 h3
  unfold C4; linarith

/-- For `0 < z < i + 1` the power `(1 / 8)^i` is at most `8 · 12! / z^12`. -/
theorem geom_le_pow {z : ℝ} (hz : 0 < z) (i : ℕ) (hi : z < i + 1) :
    ((1 : ℝ) / 8) ^ i ≤ 8 * ((Nat.factorial 12 : ℝ) / z ^ 12) := by
  have h1 : ((1 : ℝ) / 8) ^ (i + 1) ≤ Real.exp (-z) := by
    have h2 : (1 : ℝ) / 8 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    refine (pow_le_pow_left₀ (by norm_num) h2 (i + 1)).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast; linarith
  have h3 : Real.exp (-z) ≤ (Nat.factorial 12 : ℝ) / z ^ 12 := by
    have h4 := Real.pow_div_factorial_le_exp z hz.le 12
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h4
  rw [pow_succ] at h1
  linarith

/-- **Decay of the tails that bound the entry probabilities.** -/
theorem tail_decay (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1) {N t b D : ℕ} (ht : 1 ≤ t) (htb : t ≤ b)
    (hD1 : 1 ≤ D) (hD : (D : ℝ) ≤ 2000 * mu s l t) (hb : 360 ≤ ep * √b)
    (hH : l * dl s l * b ≤ 1) {c : ℤ} (hc : (c : ℝ) ≤ k + 9)
    (hQ : 0 < ev (pst s l) N (tl (c : ℝ)) 0)
    (hQD : ev (pst s l) N (tl ((c + 2 * D : ℤ) : ℝ)) 0 ≤ ev (pst s l) N (tl (c : ℝ)) 0 / 8) :
    ev (pst s l) N (tl (k + ep / 20 * mu s l b)) 0
      ≤ C4 * (t / b) ^ 3 * ev (pst s l) N (tl (c : ℝ)) 0 := by
  have he := ep_pos
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  have hd := dl_pos hs hl
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast htb
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  have hHt : l * dl s l * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left htb' (mul_pos hl hd).le).trans hH
  have hLb := three_le_Lf hs hl hl1 hb1 hH
  have hLt := three_le_Lf hs hl hl1 ht1 hHt
  have hmt : 0 < mu s l t :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr ht0) (sqrt_le_mu hs hl ht1 (by linarith))
  have hmb := sqrt_le_mu hs hl hb1 (by linarith : 1 ≤ Lf l b)
  have hlow := mu_lower hs hl ht1 htb' (by linarith : 1 ≤ Lf l b)
  set σ := √(√((b : ℝ) / t)) with hσ
  have hσ4 : σ ^ 4 = b / t := by
    have e1 : σ ^ 2 = √((b : ℝ) / t) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have e2 : √((b : ℝ) / t) ^ 2 = b / t := Real.sq_sqrt (by positivity)
    rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, e1, e2]
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  set z := ep / 160000 * σ with hz
  have hz0 : 0 < z := by positivity
  set M := ep / 40 * mu s l b with hM
  have hM9 : 9 ≤ M := by
    have := mul_le_mul_of_nonneg_left hmb he.le
    rw [hM]; linarith
  have hzM : z * (2 * D) ≤ M := by
    have h1 : z * (2 * D) ≤ z * (2 * (2000 * mu s l t)) :=
      mul_le_mul_of_nonneg_left (by linarith) hz0.le
    have h2 := mul_le_mul_of_nonneg_left hlow he.le
    rw [hz] at h1 ⊢
    rw [hM]; linarith
  set i := ⌊M / (2 * D)⌋₊ with hi
  have hi1 : (i : ℝ) * (2 * D) ≤ M := by
    have := Nat.floor_le (by positivity : 0 ≤ M / (2 * D))
    rwa [le_div_iff₀ (by positivity)] at this
  have hi2 : z < i + 1 :=
    lt_of_le_of_lt ((le_div_iff₀ (by positivity)).mpr hzM) (Nat.lt_floor_add_one _)
  have h1 := tail_geometric hp0 hp1 N c D hQ hQD i
  have h2 : ((c + 2 * D * i : ℤ) : ℝ) ≤ k + ep / 20 * mu s l b := by
    push_cast
    have : ep / 20 * mu s l b = 2 * M := by rw [hM]; ring
    rw [this]; linarith
  refine (ev_mono hp0 hp1 (tl_antitone h2) N 0).trans (h1.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((geom_le_pow hz0 i hi2).trans (le_of_eq ?_)) hQ.le
  have e3 : z ^ 12 = (ep / 160000) ^ 12 * (b / t) ^ 3 := by rw [hz, mul_pow, ← hσ4]; ring
  rw [e3, C4]; field_simp

end

end StepBarriersAmericanPutExactRate1M
