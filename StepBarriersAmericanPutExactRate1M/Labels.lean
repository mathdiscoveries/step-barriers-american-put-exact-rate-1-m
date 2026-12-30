/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Region

/-!
# Grouping the dates into blocks

The dates are grouped into blocks, and a rule uses in each block the level of the earliest date of
the block. The file chooses about `n` blocks around a time scale `t` and about `n` blocks by the
value of the level, and bounds the loss of the resulting rule.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-- The rule that uses in each block the level of the block's earliest date. -/
theorem exists_block_rule {N : ℕ} {B : ℕ → ℤ} (hB : ∀ h h', 1 ≤ h → h ≤ h' → B h ≤ B h')
    (lam : ℕ → ℕ) (M : ℕ) (hlam : ∀ h h', 1 ≤ h → h ≤ h' → h' ≤ N → lam h ≤ lam h')
    (h1 : ∀ h, 1 ≤ h → h ≤ N → 1 ≤ lam h) (hM : ∀ h, 1 ≤ h → h ≤ N → lam h ≤ M) :
    ∃ β : ℕ → ℤ, (∀ h h', 1 ≤ h → h ≤ h' → h' ≤ N → β h ≤ β h') ∧
      ((Finset.Icc 1 N).image β).card ≤ M ∧ (∀ h, B (h + 1) ≤ β (h + 1)) ∧
      ∀ h, 1 ≤ h → h ≤ N → B h < β h → h + 1 ≤ N ∧ lam (h + 1) = lam h ∧
        (∃ g, h < g ∧ g ≤ N ∧ lam g = lam h ∧ β h = B g) ∧
        ∃ h0 < h, (h0 = 0 ∨ β h0 ≤ B h) ∧ lam (h0 + 1) = lam h ∧
          ∀ h', h0 < h' → h' ≤ h → β h' = β h := by
  classical
  let g : ℕ → ℕ := fun h => Nat.findGreatest (fun h' => lam h' = lam h) N
  have g1 : ∀ h, h ≤ N → h ≤ g h := fun h hh =>
    Nat.le_findGreatest (P := fun h' => lam h' = lam h) hh rfl
  have g2 : ∀ h, h ≤ N → lam (g h) = lam h := fun h hh =>
    Nat.findGreatest_spec (P := fun h' => lam h' = lam h) hh rfl
  have g3 : ∀ h, g h ≤ N := fun h => Nat.findGreatest_le _
  have g4 : ∀ h h', lam h = lam h' → g h = g h' := fun h h' e => by
    change Nat.findGreatest (fun j => lam j = lam h) N = Nat.findGreatest (fun j => lam j = lam h') N
    rw [e]
  have g5 : ∀ h h', 1 ≤ h → h ≤ N → h' ≤ N → 1 ≤ h' → lam h < lam h' → g h < h' := by
    intro h h' a1 a2 a3 a4 hl
    by_contra hc
    have := hlam h' (g h) a4 (not_lt.mp hc) (g3 h)
    rw [g2 h a2] at this
    omega
  let β : ℕ → ℤ := fun h => if h ≤ N then B (g h) else B h
  have b1 : ∀ h, h ≤ N → β h = B (g h) := fun h hh => ite_eq_left hh
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro h h' a1 a2 a3
    rw [b1 h (a2.trans a3), b1 h' a3]
    rcases (hlam h h' a1 a2 a3).eq_or_lt with e | e
    · rw [g4 h h' e]
    · exact hB _ _ (a1.trans (g1 h (a2.trans a3)))
        ((g5 h h' a1 (a2.trans a3) a3 (a1.trans a2) e).le.trans (g1 h' a3))
  · have hsub : (Finset.Icc 1 N).image β ⊆
        (Finset.Icc 1 M).image (fun c => B (Nat.findGreatest (fun j => lam j = c) N)) := by
      intro y hy
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_Icc] at hh
      exact Finset.mem_image.mpr ⟨lam h, Finset.mem_Icc.mpr ⟨h1 h hh.1 hh.2, hM h hh.1 hh.2⟩,
        (b1 h hh.2).symm⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp
  · intro h
    by_cases hh : h + 1 ≤ N
    · rw [b1 _ hh]; exact hB _ _ (by omega) (g1 _ hh)
    · exact (ite_eq_right hh).ge
  · intro h a1 a2 hl
    have e1 : β h = B (g h) := b1 h a2
    have e2 : h < g h := by
      refine lt_of_le_of_ne (g1 h a2) fun e => ?_
      rw [e1, ← e] at hl; exact lt_irrefl _ hl
    have e3 : h + 1 ≤ N := le_trans e2 (g3 h)
    refine ⟨e3, le_antisymm ?_ (hlam _ _ a1 (by omega) e3), ⟨g h, e2, g3 h, g2 h a2, e1⟩, ?_⟩
    · rw [← g2 h a2]; exact hlam _ _ (by omega) e2 (g3 h)
    · have hex : ∃ s, 1 ≤ s ∧ lam s = lam h := ⟨h, a1, rfl⟩
      obtain ⟨c1, c2⟩ := Nat.find_spec hex
      have c3 : Nat.find hex ≤ h := Nat.find_min' hex ⟨a1, rfl⟩
      set s := Nat.find hex with hs
      have c4 : ∀ h', s ≤ h' → h' ≤ h → lam h' = lam h := fun h' d1 d2 =>
        le_antisymm (hlam _ _ (c1.trans d1) d2 a2)
          (c2 ▸ hlam _ _ c1 d1 (d2.trans a2))
      refine ⟨s - 1, by omega, ?_, by rw [Nat.sub_add_cancel c1]; exact c2, fun h' d1 d2 => ?_⟩
      · rcases Nat.eq_zero_or_pos (s - 1) with d | d
        · exact Or.inl d
        · right
          have d1 : lam (s - 1) ≠ lam h := fun e =>
            Nat.find_min hex (m := s - 1) (by omega) ⟨d, e⟩
          have d2 : lam (s - 1) < lam h :=
            lt_of_le_of_ne (hlam _ _ d (by omega) a2) d1
          rw [b1 _ (by omega)]
          exact hB _ _ (le_trans d (g1 _ (by omega)))
            (g5 _ _ d (by omega) a2 a1 d2).le
      · rw [b1 h' (d2.trans a2), e1, g4 h' h (c4 h' (by omega) d2)]

/-- Two dates in one time block are close. -/
theorem block_length {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {h' h : ℕ} (hh : h' ≤ h)
    (e : ⌈(n : ℝ) * (h + 1) / (h + 1 + t)⌉₊ = ⌈(n : ℝ) * h' / (h' + t)⌉₊) :
    (h : ℝ) + 1 - h' ≤ 2 * (t / n) * (1 + h / t) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hh0 : (0 : ℝ) ≤ h' := Nat.cast_nonneg _
  have hhr : (h' : ℝ) ≤ h := by exact_mod_cast hh
  have c1 := Nat.le_ceil ((n : ℝ) * (h + 1) / (h + 1 + t))
  have c2 := Nat.ceil_lt_add_one (a := (n : ℝ) * h' / (h' + t)) (by positivity)
  rw [e] at c1
  have c3 : (n : ℝ) * (h + 1) / (h + 1 + t) - (n : ℝ) * h' / (h' + t) ≤ 1 := by linarith
  have p1 : (0 : ℝ) < h + 1 + t := by linarith
  have p2 : (0 : ℝ) < h' + t := by linarith
  rw [div_sub_div _ _ p1.ne' p2.ne', div_le_one (mul_pos p1 p2)] at c3
  have c4 : (n : ℝ) * t * (h + 1 - h') ≤ (h + 1 + t) * (h' + t) := by linarith
  have c5 : ((h : ℝ) + 1 + t) * (h' + t) ≤ 2 * (h + t) * (h + t) :=
    mul_le_mul (by linarith) (by linarith) p2.le (by linarith)
  have e2 : 2 * ((t : ℝ) / n) * (1 + h / t) ^ 2 = 2 * (h + t) * (h + t) / (n * t) := by
    field_simp; ring
  rw [e2, le_div_iff₀ (by positivity)]
  linarith

/-- The label of a date. -/
noncomputable def lab (B : ℕ → ℤ) (w : ℝ) (h0 H t n h : ℕ) : ℕ :=
  if h < h0 then h else if h ≤ H then h0 + ⌈(n : ℝ) * h / (h + t)⌉₊
    else h0 + n + 1 + ⌊((B h : ℝ) - B H) / w⌋₊

section
variable {B : ℕ → ℤ} {w : ℝ} {h0 H t n : ℕ}

theorem ceil_mono (ht : 1 ≤ t) {h h' : ℕ} (hh : h ≤ h') :
    ⌈(n : ℝ) * h / (h + t)⌉₊ ≤ ⌈(n : ℝ) * h' / (h' + t)⌉₊ := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have a1 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have a2 : (h : ℝ) ≤ h' := by exact_mod_cast hh
  refine Nat.ceil_mono ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ n * t)
  linarith

theorem ceil_le_n (ht : 1 ≤ t) (h : ℕ) : ⌈(n : ℝ) * h / (h + t)⌉₊ ≤ n := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have a1 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  rw [Nat.ceil_le, div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem lab_mono (hB : ∀ h h', 1 ≤ h → h ≤ h' → B h ≤ B h') (hw : 0 < w) (hH : 1 ≤ H) (ht : 1 ≤ t)
    {h h' : ℕ} (hh : h ≤ h') : lab B w h0 H t n h ≤ lab B w h0 H t n h' := by
  unfold lab
  have a1 := ceil_le_n (n := n) ht h
  split_ifs with c1 c2 c3 c4 c5 c6 c7 <;> try omega
  · have := ceil_mono (n := n) ht hh; omega
  · have : ⌊((B h : ℝ) - B H) / w⌋₊ ≤ ⌊((B h' : ℝ) - B H) / w⌋₊ := by
      refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hw.le)
      have : (B h : ℝ) ≤ B h' := by exact_mod_cast hB h h' (by omega) hh
      linarith
    omega

end

/-- The sum of `2 i + 4` over `0 ≤ i ≤ q` is at least `(q + 2)²`. -/
theorem sq_le_sum_range (q : ℕ) :
    ((q : ℝ) + 2) ^ 2 ≤ ∑ i ∈ Finset.range (q + 1), (2 * (i : ℝ) + 4) := by
  have : ∑ i ∈ Finset.range (q + 1), (2 * (i : ℝ) + 4) = ((q : ℝ) + 1) * (q + 4) := by
    induction q with
    | zero => simp
    | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [this]
  have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  linarith

/-- **The loss of the block rule.** -/
theorem exists_rule_loss {s l k : ℝ} {B : ℕ → ℤ} (hs : 0 < s) (hl : 0 < l) (hl1 : l ≤ 1)
    (hB : ∀ h x, InRegion s l k h x ↔ B (h + 1) ≤ x)
    (hr : ∀ h, k < B (h + 1) ∧ (B (h + 1) : ℝ) < k + 2 + 1 / l)
    (hm : ∀ h h', 1 ≤ h → h ≤ h' → B h ≤ B h') {h0 H t n : ℕ} (hh0 : 1 ≤ h0) (hhH : h0 ≤ H)
    (ht : 1 ≤ t) (htH : t ≤ H) (hn : 1 ≤ n) (hH : 1 / (l * (2 * pst s l - 1)) ≤ 2 * H) (N : ℕ) :
    ∃ β : ℕ → ℤ, (∀ h h', 1 ≤ h → h ≤ h' → h' ≤ N → β h ≤ β h') ∧
      ((Finset.Icc 1 N).image β).card ≤ h0 + 2 * n ∧ (∀ h, B (h + 1) ≤ β (h + 1)) ∧
      loss s l k β N 0 ≤ 12 * (rate s l * (t / n)) *
        ∑ i ∈ Finset.range (H / t + 1), (2 * (i : ℝ) + 4) * entry s l B (max h0 (i * t)) N 0 := by
  have ha := rate_pos hs hl
  have hδ : 0 < 2 * pst s l - 1 := by linarith [half_lt_pst hs hl]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  set w : ℝ := 3 / (l * n) with hw
  have hw0 : 0 < w := by positivity
  have hr' : ∀ h, 1 ≤ h → k < B h ∧ (B h : ℝ) < k + 2 + 1 / l := fun h hh => by
    obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    exact hr j
  have hl2 : 1 ≤ 1 / l := (one_le_div hl).mpr hl1
  have fl : ∀ h, 1 ≤ h → ⌊((B h : ℝ) - B H) / w⌋₊ < n := fun h hh => by
    rw [Nat.floor_lt' (by omega), div_lt_iff₀ hw0]
    have e : (n : ℝ) * w = 3 * (1 / l) := by rw [hw]; field_simp
    rw [e]
    linarith [(hr' h hh).2, (hr' H (by omega)).1]
  obtain ⟨β, b1, b2, b3, b4⟩ := exists_block_rule (N := N) hm (lab B w h0 H t n) (h0 + 2 * n)
    (fun h h' _ hh _ => lab_mono hm hw0 (by omega) ht hh)
    (fun h hh _ => by unfold lab; split_ifs <;> omega)
    (fun h hh _ => by
      have := ceil_le_n (n := n) ht h
      have := fl h hh
      unfold lab; split_ifs <;> omega)
  refine ⟨β, b1, b2, b3, ?_⟩
  set c : ℕ → ℝ := fun h => if h0 ≤ h then
    6 * (rate s l * (t / n)) * (1 + ((min h H : ℕ) : ℝ) / t) ^ 2 else 0 with hc
  have hA : 0 < 6 * (rate s l * (t / n)) := by positivity
  have c0 : ∀ h, 0 ≤ c h := fun h => by
    rw [hc]; dsimp only; split_ifs
    · positivity
    · exact le_rfl
  have c1 : Monotone c := by
    intro h h' hh
    rw [hc]; dsimp only
    split_ifs with d1 d2
    · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hA.le
      have : ((min h H : ℕ) : ℝ) ≤ ((min h' H : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith [div_le_div_of_nonneg_right this ht0.le]
    · omega
    · positivity
    · exact le_rfl
  have key := loss_le_sum hs hl hB b3 N c c0 c1 ?_ (Finset.range (H / t + 1))
    (fun i => 6 * (rate s l * (t / n)) * (2 * (i : ℝ) + 4)) (fun i => max h0 (i * t)) ?_ 0
  · refine key.trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro h a1 a2 hlt
    obtain ⟨-, f2, ⟨g, g1, -, g3, g4⟩, q, q1, q2, q3, q4⟩ := b4 h a1 a2 hlt
    refine ⟨q, q1, q2, ?_⟩
    have hh0h : h0 ≤ h := by
      by_contra hcon
      unfold lab at f2
      rw [ite_eq_left (by omega : h < h0)] at f2
      split_ifs at f2 with d1 d2
      · omega
      · have e : 0 < ⌈(n : ℝ) * ((h + 1 : ℕ) : ℝ) / (((h + 1 : ℕ) : ℝ) + t)⌉₊ := by
          rw [Nat.ceil_pos]; positivity
        omega
      · omega
    have hch : c h = 6 * (rate s l * (t / n)) * (1 + ((min h H : ℕ) : ℝ) / t) ^ 2 :=
      ite_eq_left hh0h
    rcases le_or_gt h H with hhH' | hhH'
    · left
      have hh1 : h + 1 ≤ H := by
        by_contra hcon
        unfold lab at f2
        have := ceil_le_n (n := n) ht h
        rw [ite_eq_right (by omega : ¬ h < h0), ite_eq_left hhH',
          ite_eq_right (by omega : ¬ h + 1 < h0), ite_eq_right hcon] at f2
        omega
      have hq0 : h0 ≤ q + 1 := by
        by_contra hcon
        unfold lab at q3
        rw [ite_eq_left (by omega : q + 1 < h0), ite_eq_right (by omega : ¬ h < h0),
          ite_eq_left hhH'] at q3
        omega
      have e : ⌈(n : ℝ) * (h + 1) / (h + 1 + t)⌉₊ = ⌈(n : ℝ) * ((q + 1 : ℕ) : ℝ) / (((q + 1 : ℕ) : ℝ) + t)⌉₊ := by
        have e1 := f2.trans q3.symm
        unfold lab at e1
        rw [ite_eq_right (by omega : ¬ h + 1 < h0), ite_eq_left hh1,
          ite_eq_right (by omega : ¬ q + 1 < h0), ite_eq_left (by omega : q + 1 ≤ H)] at e1
        push_cast at e1 ⊢
        omega
      have e2 := block_length hn ht (by omega : q + 1 ≤ h) e
      rw [hch, min_eq_left hhH']
      push_cast at e2
      have e3 : (h : ℝ) - q ≤ 2 * (t / n) * (1 + h / t) ^ 2 := by linarith
      have e4 := mul_le_mul_of_nonneg_left e3 ha.le
      have e5 : 0 ≤ rate s l * (t / n) * (1 + h / t) ^ 2 := by positivity
      linarith
    · right
      refine ⟨q4, ?_⟩
      have hf : (B g : ℝ) - B h ≤ w := by
        unfold lab at g3
        rw [ite_eq_right (by omega : ¬ g < h0), ite_eq_right (by omega : ¬ g ≤ H),
          ite_eq_right (by omega : ¬ h < h0), ite_eq_right (by omega : ¬ h ≤ H)] at g3
        have g5 : ⌊((B g : ℝ) - B H) / w⌋₊ = ⌊((B h : ℝ) - B H) / w⌋₊ := by omega
        have g6 := Nat.lt_floor_add_one (((B g : ℝ) - B H) / w)
        have g7 : (0 : ℝ) ≤ ((B h : ℝ) - B H) / w := by
          have : (B H : ℝ) ≤ B h := by exact_mod_cast hm H h (by omega) hhH'.le
          exact div_nonneg (by linarith) hw0.le
        have g8 := Nat.floor_le g7
        rw [g5] at g6
        have g9 : ((B g : ℝ) - B H) / w < ((B h : ℝ) - B H) / w + 1 := by linarith
        rw [div_lt_iff₀ hw0, add_mul, div_mul_cancel₀ _ hw0.ne'] at g9
        linarith
      rw [hch, min_eq_right hhH'.le, g4]
      have hc1 : 0 ≤ rate s l / (2 * pst s l - 1) := div_nonneg ha.le hδ.le
      refine (mul_le_mul_of_nonneg_left hf hc1).trans ?_
      have e1 : rate s l / (2 * pst s l - 1) * w
          = 3 * (rate s l / n) * (1 / (l * (2 * pst s l - 1))) := by rw [hw]; field_simp
      rw [e1]
      have e2 : 3 * (rate s l / n) * (1 / (l * (2 * pst s l - 1))) ≤ 3 * (rate s l / n) * (2 * H) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      refine e2.trans ?_
      have e3 : (H : ℝ) / t ≤ (1 + (H : ℝ) / t) ^ 2 := by
        have : (0 : ℝ) ≤ (H : ℝ) / t := by positivity
        have h5 := sq_nonneg ((H : ℝ) / t)
        linarith
      have e4 : 3 * (rate s l / n) * (2 * H) = 6 * (rate s l * (t / n)) * ((H : ℝ) / t) := by
        field_simp; ring
      rw [e4]
      exact mul_le_mul_of_nonneg_left e3 hA.le
  · intro h a1 a2
    simp only [hc]
    split_ifs with d1
    · set q := min h H / t with hq
      have q1 : ((min h H : ℕ) : ℝ) / t ≤ q + 1 := by
        rw [div_le_iff₀ ht0]
        exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega) :
          min h H < (min h H / t + 1) * t).le
      have q2 : (1 + ((min h H : ℕ) : ℝ) / t) ^ 2 ≤ ∑ i ∈ Finset.range (q + 1), (2 * (i : ℝ) + 4) :=
        (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans (sq_le_sum_range q)
      refine (mul_le_mul_of_nonneg_left q2 hA.le).trans ?_
      rw [Finset.mul_sum]
      have q3 : q ≤ H / t := Nat.div_le_div_right (min_le_right _ _)
      refine le_trans (Finset.sum_le_sum (g := fun i : ℕ => 6 * (rate s l * (t / n)) * (2 * (i : ℝ) + 4)
        * (if 1 ≤ h ∧ max h0 (i * t) ≤ h then 1 else 0)) fun i hi => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega)) fun i _ _ => ?_)
      · have : i * t ≤ min h H := (Nat.mul_le_mul_right t (by
          have := Finset.mem_range.mp hi; omega : i ≤ q)).trans (Nat.div_mul_le_self _ _)
        rw [ite_eq_left ⟨a1, by omega⟩, mul_one]
      · refine mul_nonneg (by positivity) ?_
        split_ifs <;> norm_num
    · refine Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) ?_
      split_ifs <;> norm_num

end StepBarriersAmericanPutExactRate1M
