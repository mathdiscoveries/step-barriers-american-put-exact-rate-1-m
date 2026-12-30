/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Labels
public import StepBarriersAmericanPutExactRate1M.Scale

/-!
# The upper bound for the loss of an `m`-step barrier

The file combines the block rule, the decay of the entry probabilities and the lower bound for the
value of early exercise.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-- The constant of the entry probabilities. -/
noncomputable def C5 : ℝ := 128 * C4

theorem C4_le : C4 ≤ Real.exp 1020 := by
  have h1 : (8 : ℝ) ≤ Real.exp 3 := by
    have := two_pow_le_exp 3; norm_num at this; exact this
  have h2 : (Nat.factorial 12 : ℝ) ≤ Real.exp 21 := by
    have e : Real.exp 21 = Real.exp 1 ^ 21 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] :
      (27 / 10 : ℝ) ≤ Real.exp 1) 21)
    norm_num [Nat.factorial]
  have h3 : 160000 / ep ≤ Real.exp 83 := by
    rw [div_le_iff₀ ep_pos, ep, ← Real.exp_add]
    have e : Real.exp (83 + -70) = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] :
      (27 / 10 : ℝ) ≤ Real.exp 1) 13)
    norm_num
  have h4 : (160000 / ep) ^ 12 ≤ Real.exp 996 := by
    have he := ep_pos
    refine (pow_le_pow_left₀ (by positivity) h3 12).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; norm_num
  have h5 : Real.exp 1020 = Real.exp 3 * Real.exp 21 * Real.exp 996 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have he := ep_pos
  rw [h5, C4]
  exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le) h4 (by positivity)
    (by positivity)

theorem sum_inv_sq_le (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.range_zero, Finset.sum_empty]; norm_num
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / n - 1 / (n + 1) := by
        rw [div_sub_div _ _ hn0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have := sq_nonneg (n : ℝ)
        linarith
      push_cast
      linarith

theorem sum_weights_le (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 4) * (1 / (i + 1) ^ 3) ≤ 8 := by
  have h1 : ∀ i ∈ Finset.range n, (2 * (i : ℝ) + 4) * (1 / (i + 1) ^ 3)
      ≤ 4 * (1 / ((i : ℝ) + 1) ^ 2) := fun i _ => by
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 0 ≤ ((i : ℝ) + 1) ^ 2 := sq_nonneg _
    have h3 := mul_le_mul_of_nonneg_right (by linarith : 2 * (i : ℝ) + 4 ≤ 4 * (i + 1)) h2
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 := sum_inv_sq_le n
  have h3 : (0 : ℝ) ≤ 1 / n := by positivity
  linarith

section
variable {s l k : ℝ} {B : ℕ → ℤ}

/-- **Entry probabilities on the time scale `t`.** -/
theorem entry_decay (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1)
    (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x) {N : ℕ} {c : ℤ} (hc1 : (c : ℝ) ≤ k + 9)
    {h0 H t : ℕ} (hh0 : Real.exp 160 ≤ h0) (hh1 : h0 ≤ H) (hH : ∀ b : ℕ, b ≤ H → l * dl s l * b ≤ 1)
    (ht : 1 ≤ t)
    (hcase : ev (pst s l) N (tl (c : ℝ)) 0 = 0 ∨ t = H ∨ N ≤ t ∨
      0 < ev (pst s l) N (tl (c : ℝ)) 0 ∧ ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ 2000 * mu s l t ∧
        ev (pst s l) N (tl ((c + 2 * D : ℤ) : ℝ)) 0 ≤ ev (pst s l) N (tl (c : ℝ)) 0 / 8)
    {i : ℕ} (hi : i ≤ H / t) :
    entry s l B (max h0 (i * t)) N 0
      ≤ C5 * (1 / ((i : ℝ) + 1) ^ 3) * ev (pst s l) N (tl (c : ℝ)) 0 := by
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  have he := ep_pos
  have hC4 := C4_ge
  set Q := ev (pst s l) N (tl (c : ℝ)) 0 with hQ
  have hQ0 : 0 ≤ Q := ev_tl_nonneg hp0 hp1 _ _ _
  set b := max h0 (i * t) with hb
  have hbH : b ≤ H := by
    have := (Nat.mul_le_mul_right t hi).trans (Nat.div_mul_le_self H t)
    omega
  have hbe : Real.exp 160 ≤ b := hh0.trans (by exact_mod_cast le_max_left _ _)
  have hb1 : (1 : ℝ) ≤ b := le_trans (Real.one_le_exp (by norm_num)) hbe
  have hbep : 1 ≤ ep ^ 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left hbe (sq_nonneg ep)
    refine le_trans ?_ h1
    rw [ep, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.one_le_exp (by norm_num)
  have hbs : 360 ≤ ep * √b := by
    have h1 : Real.exp 80 ≤ √b := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.exp_nat_mul]
      refine le_trans (le_of_eq ?_) hbe
      norm_num
    have h2 := mul_le_mul_of_nonneg_left h1 he.le
    refine le_trans ?_ h2
    rw [ep, ← Real.exp_add]
    have h3 := two_pow_le_exp 10
    norm_num at h3 ⊢
    linarith
  have hLb := three_le_Lf hs hl hl1 hb1 (hH b hbH)
  have hmu := sqrt_le_mu hs hl hb1 (by linarith : 1 ≤ Lf l b)
  have hent := entry_le hs hl hl1 hB hbep (hH b hbH) N 0
  have h16 : entry s l B b N 0 ≤ 16 * Q := by
    refine hent.trans (mul_le_mul_of_nonneg_left (ev_mono hp0 hp1 (tl_antitone ?_) N 0)
      (by norm_num))
    have := mul_le_mul_of_nonneg_left hmu he.le
    linarith
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hsmall : i ≤ 1 → entry s l B b N 0 ≤ C5 * (1 / ((i : ℝ) + 1) ^ 3) * Q := fun hi1 => by
    refine h16.trans (mul_le_mul_of_nonneg_right ?_ hQ0)
    have h1 : (i : ℝ) + 1 ≤ 2 := by
      have : (i : ℝ) ≤ 1 := by exact_mod_cast hi1
      linarith
    have h2 : (1 : ℝ) / 8 ≤ 1 / ((i : ℝ) + 1) ^ 3 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      refine (pow_le_pow_left₀ (by positivity) h1 3).trans (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (by unfold C5; positivity : 0 ≤ C5)
    unfold C5 at h3 ⊢
    linarith
  rcases Nat.lt_or_ge 1 i with hi2 | hi2
  swap
  · exact hsmall hi2
  have hR : 0 ≤ C5 * (1 / ((i : ℝ) + 1) ^ 3) * Q := by unfold C5; positivity
  rcases hcase with h | h | h | ⟨h, D, d1, d2, d3⟩
  · rw [h, mul_zero] at h16; exact h16.trans hR
  · exact hsmall (by rw [h, Nat.div_self (by omega)] at hi; exact hi)
  · refine (entry_eq_zero (lt_of_lt_of_le ?_ (le_max_right _ _)) 0).trans hR
    have : 2 * t ≤ i * t := Nat.mul_le_mul_right t hi2
    omega
  · have htb : t ≤ b := le_trans (Nat.le_mul_of_pos_left t (by omega)) (le_max_right _ _)
    have h1 := tail_decay hs hl hl1 ht htb d1 d2 hbs (hH b hbH) hc1 h d3
    refine hent.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_)
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi2.le
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
    have h2 : (t : ℝ) / b ≤ 2 / (i + 1) := by
      have h3 : (i : ℝ) * t ≤ b := by exact_mod_cast le_max_right h0 (i * t)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have := mul_le_mul_of_nonneg_right hi1 ht0.le
      linarith
    have h4 := pow_le_pow_left₀ (by positivity) h2 3
    have h5 : (2 / ((i : ℝ) + 1)) ^ 3 = 8 * (1 / ((i : ℝ) + 1) ^ 3) := by rw [div_pow]; ring
    rw [h5] at h4
    have h6 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ C4)) hQ0
    unfold C5
    linarith

/-- For every `h ≥ 1` let every position `x ≥ β h` be in the exercise region with `h` steps left.
Then the rule with the levels `β` is at least as good as never stopping. -/
theorem loss_le_prem {β : ℕ → ℤ} (hβ : ∀ h x, β (h + 1) ≤ x → InRegion s l k h x) (N : ℕ) :
    loss s l k β N 0 ≤ prem s l k N := by
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  have h1 := run_sub_ev (p := pst s l) (fun h x => β h ≤ x) (fun _ => wf s l k) N 0
  have h2 := run_nonneg hp0 hp1 (D := fun h x => β h ≤ x)
    (g := fun h x => wf s l k x - ev (pst s l) h (wf s l k) x) (fun x => (sub_self _).ge)
    (fun h x hx => sub_nonneg.mpr (ev_le_of_inRegion (hβ h x hx))) N 0
  unfold loss prem
  have h3 : run (pst s l) (fun h x => β h ≤ x) (fun _ => wf s l k) N 0
      - ev (pst s l) N (wf s l k) 0
      = run (pst s l) (fun h x => β h ≤ x)
        (fun h x => wf s l k x - ev (pst s l) h (wf s l k) x) N 0 := h1
  linarith

/-- The main case of the upper bound. -/
theorem bound_small_l (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ Real.exp (-200))
    (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x)
    (hr : ∀ h, k < B (h + 1) ∧ (B (h + 1) : ℝ) < k + 2 + 1 / l)
    (hm : ∀ h h', 1 ≤ h → h ≤ h' → B h ≤ B h') {N : ℕ} (hN : 1 ≤ N) (hk : -1 < k + 1 / l)
    {m : ℕ} (hmm : Real.exp 2400 ≤ m) :
    ∃ β : ℕ → ℤ, (∀ h h', 1 ≤ h → h ≤ h' → h' ≤ N → β h ≤ β h') ∧
      ((Finset.Icc 1 N).image β).card ≤ m ∧ (∀ h, B (h + 1) ≤ β (h + 1)) ∧
      loss s l k β N 0 ≤ Real.exp 2400 / m * prem s l k N := by
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  have ha := rate_pos hs hl
  have hd := dl_pos hs hl
  have hld : 0 < l * dl s l := mul_pos hl hd
  have hl10 : l ≤ 1 / 10 := by
    refine hl1.trans ?_
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    linarith [Real.add_one_le_exp (200 : ℝ)]
  set H : ℕ := ⌊1 / (l * dl s l)⌋₊ with hH
  set h0 : ℕ := ⌈Real.exp 160⌉₊ with hh0
  have h0e : Real.exp 160 ≤ h0 := Nat.le_ceil _
  have h0u : (h0 : ℝ) < Real.exp 160 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hinv : Real.exp 200 ≤ 1 / (l * dl s l) := by
    rw [le_div_iff₀ hld]
    have h1 : l * dl s l ≤ Real.exp (-200) := by
      have := mul_le_mul_of_nonneg_left (dl_le_one s l) hl.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 200).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have h160 : 2 * Real.exp 160 ≤ Real.exp 200 := by
    have h1 : Real.exp 200 = Real.exp 40 * Real.exp 160 := by rw [← Real.exp_add]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (40 : ℝ)])
      (Real.exp_pos _).le
  have h161 := Real.add_one_le_exp (160 : ℝ)
  have hh1 : h0 ≤ H := Nat.le_floor (by linarith)
  have hh2 : 1 ≤ h0 := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hHu : 1 / (l * (2 * pst s l - 1)) ≤ 2 * (H : ℝ) := by
    have h1 := Nat.lt_floor_add_one (1 / (l * dl s l))
    have h2 : (1 : ℝ) ≤ H := by exact_mod_cast hh2.trans hh1
    have h3 : 1 / (l * (2 * pst s l - 1)) = 1 / (l * dl s l) := rfl
    rw [h3]
    rw [← hH] at h1
    linarith
  have hHle : ∀ t : ℕ, t ≤ H → l * dl s l * t ≤ 1 := fun t ht => by
    have h1 : (t : ℝ) ≤ 1 / (l * dl s l) :=
      le_trans (by exact_mod_cast ht) (hH ▸ Nat.floor_le (by positivity))
    rw [le_div_iff₀ hld] at h1; linarith
  set c : ℤ := ⌈k⌉ + 8 with hc
  have hc8 : k + 8 ≤ c := by rw [hc]; push_cast; linarith [Int.le_ceil k]
  have hc9 : (c : ℝ) ≤ k + 9 := by rw [hc]; push_cast; linarith [Int.ceil_lt_add_one k]
  set Q := ev (pst s l) N (tl (c : ℝ)) 0 with hQ
  have hQ0 : 0 ≤ Q := ev_tl_nonneg hp0 hp1 _ _ _
  obtain ⟨t, t1, t2, t3, t4⟩ : ∃ t, 1 ≤ t ∧ t ≤ H ∧
      Real.exp (-420) * (rate s l * t) * Q ≤ prem s l k N ∧
      (Q = 0 ∨ t = H ∨ N ≤ t ∨ 0 < Q ∧ ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) ≤ 2000 * mu s l t ∧
        ev (pst s l) N (tl ((c + 2 * D : ℤ) : ℝ)) 0 ≤ Q / 8) := by
    rcases hQ0.eq_or_lt with h | h
    · refine ⟨1, le_rfl, hh2.trans hh1, ?_, Or.inl h.symm⟩
      rw [← h, mul_zero]; exact prem_nonneg N
    · obtain ⟨t, t1, t2, t3, t4⟩ := exists_time hs hl hl10 hk hN hc8 hc9 h hH (hh2.trans hh1)
      refine ⟨t, t1, t2, t3, ?_⟩
      rcases t4 with t4 | t4 | t4
      · exact Or.inr (Or.inl t4)
      · exact Or.inr (Or.inr (Or.inl t4))
      · exact Or.inr (Or.inr (Or.inr ⟨h, t4⟩))
  -- the number of blocks
  set n : ℕ := (m - h0) / 2 with hn
  have hbig : 4 * Real.exp 160 ≤ Real.exp 2400 := by
    have h1 : Real.exp 2400 = Real.exp 2240 * Real.exp 160 := by rw [← Real.exp_add]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2240 : ℝ)])
      (Real.exp_pos _).le
  have hmh : 2 * h0 + 4 ≤ m := by
    have : (2 * (h0 : ℝ) + 4) ≤ m := by linarith
    exact_mod_cast this
  have hn1 : 1 ≤ n := by omega
  have hn4 : m ≤ 4 * n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hmm
  obtain ⟨β, b1, b2, b3, b4⟩ := exists_rule_loss hs hl (by linarith) hB hr hm hh2 hh1 t1 t2 hn1
    hHu N
  refine ⟨β, b1, b2.trans (by omega), b3, b4.trans ?_⟩
  have hsum : ∑ i ∈ Finset.range (H / t + 1), (2 * (i : ℝ) + 4)
      * entry s l B (max h0 (i * t)) N 0 ≤ C5 * Q * 8 := by
    have h1 : ∀ i ∈ Finset.range (H / t + 1), (2 * (i : ℝ) + 4)
        * entry s l B (max h0 (i * t)) N 0
        ≤ C5 * Q * ((2 * (i : ℝ) + 4) * (1 / (i + 1) ^ 3)) := fun i hi => by
      have hi1 : i ≤ H / t := by have := Finset.mem_range.mp hi; omega
      have := mul_le_mul_of_nonneg_left
        (entry_decay hs hl (by linarith) hB hc9 h0e hh1 hHle t1 t4 hi1)
        (by positivity : (0 : ℝ) ≤ 2 * (i : ℝ) + 4)
      refine this.trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have := C4_ge
    exact mul_le_mul_of_nonneg_left (sum_weights_le _) (by unfold C5; positivity)
  have hC : 12 * 8 * C5 ≤ Real.exp 1970 := by
    have h1 := two_pow_le_exp 950
    have h2 : Real.exp 1970 = Real.exp ((950 : ℕ) : ℝ) * Real.exp 1020 := by
      rw [← Real.exp_add]; norm_num
    have h3 : (12 * 8 * 128 : ℝ) ≤ 2 ^ 950 := by
      calc (12 * 8 * 128 : ℝ) ≤ 2 ^ 14 := by norm_num
        _ ≤ 2 ^ 950 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [h2]
    have h4 := mul_le_mul (h3.trans h1) C4_le (by linarith [C4_ge]) (Real.exp_pos _).le
    unfold C5; linarith
  have hC' : Real.exp 1980 * Real.exp 420 = Real.exp 2400 := by rw [← Real.exp_add]; norm_num
  have h420 : Real.exp 420 * Real.exp (-420) = 1 := by rw [← Real.exp_add]; simp
  have h5 : 12 * (rate s l * (t / n)) * (C5 * Q * 8) ≤ Real.exp 1970 * (rate s l * t * Q) / n := by
    have h6 : 0 ≤ rate s l * t * Q := by positivity
    have h7 := mul_le_mul_of_nonneg_right hC h6
    rw [le_div_iff₀ hn0]
    refine le_trans (le_of_eq ?_) h7
    field_simp
  have h6 : Real.exp 1980 * (rate s l * t * Q) ≤ Real.exp 2400 * prem s l k N := by
    have h7 := mul_le_mul_of_nonneg_left t3
      (mul_pos (Real.exp_pos 1980) (Real.exp_pos 420)).le
    rw [hC'] at h7
    refine le_trans (le_of_eq ?_) h7
    rw [← hC']
    linear_combination (-(Real.exp 1980 * (rate s l * t * Q))) * h420
  have h8 : 4 * Real.exp 1970 ≤ Real.exp 1980 := by
    have h1 : Real.exp 1980 = Real.exp 10 * Real.exp 1970 := by rw [← Real.exp_add]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (10 : ℝ)])
      (Real.exp_pos _).le
  have h9 : 0 ≤ rate s l * t * Q := by positivity
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (h5.trans ?_)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hn0 hm0]
  have g1 : (m : ℝ) ≤ 4 * n := by exact_mod_cast hn4
  have g2 := mul_le_mul_of_nonneg_left g1
    (mul_nonneg (Real.exp_pos 1970).le h9)
  have g3 := mul_le_mul_of_nonneg_right h8 (mul_nonneg h9 hn0.le)
  have g4 := mul_le_mul_of_nonneg_right h6 hn0.le
  linarith

/-- **The upper bound for the normalized walk.** For every number `m ≥ 1` there is a rule
whose levels `β h` are nondecreasing on `1, …, N`, take at most `m` values there, and are such that
for every `h ≥ 1` every position `x ≥ β h` is in the exercise region with `h` steps left. The rule
loses at most `e^2400 / m` times the value of early exercise. -/
theorem exists_rule (hs : 0 < s) (hl : 0 < l) (k : ℝ) {N : ℕ} (hN : 1 ≤ N) {m : ℕ} (hm1 : 1 ≤ m) :
    ∃ β : ℕ → ℤ, (∀ h h', 1 ≤ h → h ≤ h' → h' ≤ N → β h ≤ β h') ∧
      ((Finset.Icc 1 N).image β).card ≤ m ∧ (∀ h x, β (h + 1) ≤ x → InRegion s l k h x) ∧
      loss s l k β N 0 ≤ Real.exp 2400 / m * prem s l k N := by
  obtain ⟨B, hB, hr, hm⟩ := exists_level hs hl k
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hprem := prem_nonneg (s := s) (l := l) (k := k) N
  have hreg : ∀ β : ℕ → ℤ, (∀ h, B (h + 1) ≤ β (h + 1)) → ∀ h x, β (h + 1) ≤ x →
      InRegion s l k h x := fun β hβ h x hx => (hB h x).mpr ((hβ h).trans hx)
  have hconst : ∀ β : ℕ → ℤ, (∀ h ∈ Finset.Icc 1 N, β h = β N) →
      ((Finset.Icc 1 N).image β).card ≤ m := fun β hβ =>
    (Finset.card_le_one.mpr fun a ha b hb => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      rw [hβ x hx, hβ y hy]).trans hm1
  rcases le_or_gt (m : ℝ) (Real.exp 2400) with hmm | hmm
  · -- few values: never stopping is good enough
    have hβ : ∀ h, B (h + 1) ≤ ⌈k + 2 + 1 / l⌉ := fun h => by
      have : (B (h + 1) : ℝ) ≤ ⌈k + 2 + 1 / l⌉ := (hr h).2.le.trans (Int.le_ceil _)
      exact_mod_cast this
    refine ⟨fun _ => ⌈k + 2 + 1 / l⌉, fun _ _ _ _ _ => le_rfl, hconst _ fun _ _ => rfl,
      hreg (fun _ => ⌈k + 2 + 1 / l⌉) hβ, ?_⟩
    refine (loss_le_prem (hreg (fun _ => ⌈k + 2 + 1 / l⌉) hβ) N).trans (le_mul_of_one_le_left hprem ?_)
    rwa [one_le_div hm0]
  rcases le_or_gt l (Real.exp (-200)) with hl1 | hl1
  · rcases le_or_gt (B N) 0 with hB0 | hB0
    · -- the start lies in the exercise region
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      set β : ℕ → ℤ := fun h => B (max h (N' + 1)) with hβ
      have hβB : ∀ h, B (h + 1) ≤ β (h + 1) := fun h => hm _ _ (by omega) (le_max_left _ _)
      have hβc : ∀ h, h ≤ N' + 1 → β h = B (N' + 1) := fun h hh => by
        rw [hβ]; dsimp only; rw [max_eq_right hh]
      refine ⟨β, fun h h' _ hh hh' => ?_, hconst _ fun h hh => ?_, hreg _ hβB, ?_⟩
      · rw [hβc h (hh.trans hh'), hβc h' hh']
      · rw [hβc h (Finset.mem_Icc.mp hh).2, hβc _ le_rfl]
      · rw [loss_stop hB hβB (by rw [hβc _ le_rfl]; exact hB0)]
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le hm0.le) hprem
    · have hk : -1 < k + 1 / l := by
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        have h1 : (1 : ℝ) ≤ B (N' + 1) := by exact_mod_cast hB0
        linarith [(hr N').2]
      obtain ⟨β, b1, b2, b3, b4⟩ := bound_small_l hs hl hl1 hB hr hm hN hk hmm.le
      exact ⟨β, b1, b2, hreg β b3, b4⟩
  · -- the level itself takes few values
    refine ⟨B, fun h h' h1 h2 _ => hm h h' h1 h2, ?_, hreg B fun _ => le_rfl, ?_⟩
    · have hsub : (Finset.Icc 1 N).image B ⊆ Finset.Icc ⌈k⌉ ⌈k + 2 + 1 / l⌉ := by
        intro y hy
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by have := (Finset.mem_Icc.mp hh).1; omega⟩
        rw [Finset.mem_Icc]
        refine ⟨Int.ceil_le.mpr (hr h').1.le, ?_⟩
        have : (B (h' + 1) : ℝ) ≤ ⌈k + 2 + 1 / l⌉ := (hr h').2.le.trans (Int.le_ceil _)
        exact_mod_cast this
      refine (Finset.card_le_card hsub).trans ?_
      rw [Int.card_Icc]
      have h1 : 1 / l ≤ Real.exp 200 := by
        rw [div_le_iff₀ hl]
        have := mul_le_mul_of_nonneg_left hl1.le (Real.exp_pos 200).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have h2 : (⌈k + 2 + 1 / l⌉ : ℝ) + 1 - ⌈k⌉ ≤ m := by
        have a1 := Int.ceil_lt_add_one (k + 2 + 1 / l)
        have a2 := Int.le_ceil k
        have a3 : 2 * Real.exp 200 ≤ Real.exp 2400 := by
          have e : Real.exp 2400 = Real.exp 2200 * Real.exp 200 := by
            rw [← Real.exp_add]; norm_num
          rw [e]
          exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2200 : ℝ)])
            (Real.exp_pos _).le
        have a4 := Real.add_one_le_exp (200 : ℝ)
        linarith
      have h3 : ⌈k + 2 + 1 / l⌉ + 1 - ⌈k⌉ ≤ (m : ℤ) := by exact_mod_cast h2
      omega
    · have h1 := loss_le_two_mul hs hl hB (β := B) (fun _ => le_rfl) N (fun _ => 0)
        (fun _ => le_rfl) monotone_const (fun h _ _ h3 => absurd h3 (lt_irrefl _)) N le_rfl 0
      refine h1.trans ?_
      rw [mul_zero]
      exact mul_nonneg (div_nonneg (Real.exp_pos _).le hm0.le) hprem

end

end StepBarriersAmericanPutExactRate1M
