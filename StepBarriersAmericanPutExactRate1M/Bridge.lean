/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Walk
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From exercise rules on paths to the walk

The depth walk moves by `+1` when the price moves down. The value of a step barrier is the reward
`run` of a rule for this walk, and the American value is `snell`. A change of probability then
removes the discount factor.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-- The move of the depth walk: `-1` for an up-step of the price and `+1` for a down-step. -/
def mv (b : Bool) : ℤ := if b then -1 else 1

/-- The position of the depth walk at date `t`. -/
def pos {N : ℕ} (w : Fin N → Bool) (t : ℕ) : ℤ := ∑ i : Fin N, if i.val < t then mv (w i) else 0

theorem stock_eq_zpow {N : ℕ} {u : ℝ} (hu : 0 < u) (w : Fin N → Bool) (t : ℕ) :
    stock u w t = u ^ (-pos w t) := by
  unfold stock pos
  rw [← Finset.sum_neg_distrib]
  have h : ∀ s : Finset (Fin N), u ^ (∑ i ∈ s, -(if i.val < t then mv (w i) else 0))
      = ∏ i ∈ s, u ^ (-(if i.val < t then mv (w i) else 0)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hu.ne', ih]
  rw [h]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i.val < t <;> cases hw : w i <;> simp [hi, mv]

theorem pos_congr {N : ℕ} {w w' : Fin N → Bool} {t : ℕ}
    (h : ∀ i : Fin N, i.val < t → w i = w' i) : pos w t = pos w' t := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < t
  · rw [h i hi]
  · simp [hi]

theorem pos_zero {N : ℕ} (w : Fin N → Bool) : pos w 0 = 0 := by simp [pos]

theorem pos_cons {N : ℕ} (b : Bool) (w : Fin N → Bool) (t : ℕ) :
    pos (Fin.cons b w : Fin (N + 1) → Bool) (t + 1) = mv b + pos w t := by
  simp [pos, Fin.sum_univ_succ]

theorem weight_cons {N : ℕ} (u R : ℝ) (b : Bool) (w : Fin N → Bool) :
    weight u R (Fin.cons b w : Fin (N + 1) → Bool)
      = (if b then upProb u R else 1 - upProb u R) * weight u R w := by
  simp [weight, Fin.prod_univ_succ]

theorem sum_cons {N : ℕ} (F : (Fin (N + 1) → Bool) → ℝ) :
    ∑ w, F w = ∑ w : Fin N → Bool, F (Fin.cons true w) + ∑ w : Fin N → Bool, F (Fin.cons false w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

open Classical in
/-- The reward on one path of the rule that stops at the first visit to `D`. -/
noncomputable def pathReward (D : ℕ → ℤ → Prop) (g : ℕ → ℤ → ℝ) :
    (N : ℕ) → (Fin N → Bool) → ℤ → ℝ
  | 0, _, x => g 0 x
  | N + 1, w, x =>
      if D (N + 1) x then g (N + 1) x else pathReward D g N (Fin.tail w) (x + mv (w 0))

theorem sum_pathReward (u R : ℝ) (D : ℕ → ℤ → Prop) (g : ℕ → ℤ → ℝ) (N : ℕ) (x : ℤ) :
    ∑ w : Fin N → Bool, weight u R w * pathReward D g N w x
      = run (1 - upProb u R) D g N x := by
  induction N generalizing x with
  | zero => simp [weight, pathReward, run_zero]
  | succ N ih =>
    by_cases hD : D (N + 1) x
    · rw [run_stop g hD]
      simp only [pathReward, hD, ite_true]
      rw [← Finset.sum_mul, sum_weight, one_mul]
    · rw [run_go g hD, sum_cons]
      simp only [pathReward, hD, ite_false, weight_cons, Fin.tail_cons, Fin.cons_zero, mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ih, ih]
      simp only [avg, mv]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [show x + -1 = x - 1 by ring]; ring

theorem pathReward_eq (D : ℕ → ℤ → Prop) (g : ℕ → ℤ → ℝ) (N : ℕ) (w : Fin N → Bool) (x : ℤ)
    (t : ℕ) (ht : t ≤ N) (h1 : ∀ s < t, ¬ D (N - s) (x + pos w s))
    (h2 : t = N ∨ D (N - t) (x + pos w t)) :
    pathReward D g N w x = g (N - t) (x + pos w t) := by
  induction N generalizing x t with
  | zero =>
    obtain rfl : t = 0 := by omega
    simp [pathReward, pos_zero]
  | succ N ih =>
    cases t with
    | zero =>
      have h : D (N + 1) x := by
        rcases h2 with h2 | h2
        · omega
        · simpa [pos_zero] using h2
      simp [pathReward, h, pos_zero]
    | succ t =>
      have h : ¬ D (N + 1) x := by simpa [pos_zero] using h1 0 (by omega)
      have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
      have hp : ∀ s, x + pos w (s + 1) = x + mv (w 0) + pos (Fin.tail w) s := fun s => by
        conv_lhs => rw [hw]
        rw [pos_cons, add_assoc]
      simp only [pathReward, h, ite_false]
      rw [ih (Fin.tail w) (x + mv (w 0)) t (by omega)
        (fun s hs => by have := h1 (s + 1) (by omega); rwa [hp, Nat.add_sub_add_right] at this)
        (h2.imp (by omega) (fun h => by rwa [hp, Nat.add_sub_add_right] at h)), hp,
        Nat.add_sub_add_right]

/-- The first date at which the depth walk is in `D`, or `N`. -/
noncomputable def ruleTime {N : ℕ} (D : ℕ → ℤ → Prop) (w : Fin N → Bool) : ℕ :=
  sInf {t : ℕ | t = N ∨ (t < N ∧ D (N - t) (pos w t))}

theorem ruleTime_mem {N : ℕ} (D : ℕ → ℤ → Prop) (w : Fin N → Bool) :
    ruleTime D w = N ∨ (ruleTime D w < N ∧ D (N - ruleTime D w) (pos w (ruleTime D w))) :=
  Nat.sInf_mem (s := {t : ℕ | t = N ∨ (t < N ∧ D (N - t) (pos w t))}) ⟨N, Or.inl rfl⟩

theorem ruleTime_le {N : ℕ} (D : ℕ → ℤ → Prop) (w : Fin N → Bool) : ruleTime D w ≤ N :=
  Nat.sInf_le (Or.inl rfl)

theorem ruleTime_isStopping {N : ℕ} (D : ℕ → ℤ → Prop) :
    IsStopping (fun w : Fin N → Bool => ruleTime D w) := by
  refine ⟨ruleTime_le D, fun w w' h => ?_⟩
  have hs : ∀ t, t ≤ ruleTime D w → pos w t = pos w' t := fun t ht =>
    pos_congr fun i hi => h i (lt_of_lt_of_le hi ht)
  have hle : ruleTime D w' ≤ ruleTime D w := by
    refine Nat.sInf_le ?_
    rcases ruleTime_mem D w with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, (hs _ le_rfl) ▸ h2⟩
  refine le_antisymm hle (Nat.sInf_le ?_)
  rcases ruleTime_mem D w' with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, (hs _ hle).symm ▸ h2⟩

/-- The discounted payoff at position `x` when `h` steps remain. -/
noncomputable def gd (N : ℕ) (u R K : ℝ) (h : ℕ) (x : ℤ) : ℝ :=
  (R ^ (N - h))⁻¹ * max (K - u ^ (-x)) 0

theorem value_ruleTime {N : ℕ} {u : ℝ} (hu : 0 < u) (R K : ℝ) (D : ℕ → ℤ → Prop) :
    value (N := N) u R K (ruleTime D) = run (1 - upProb u R) D (gd N u R K) N 0 := by
  rw [← sum_pathReward, value]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hle := ruleTime_le D w
  rw [pathReward_eq D _ N w 0 (ruleTime D w) hle
    (fun s hs hD => absurd (Nat.sInf_le (s := {t : ℕ | t = N ∨ (t < N ∧ D (N - t) (pos w t))})
      (Or.inr ⟨by omega, by simpa using hD⟩)) (not_le.mpr hs))
    ((ruleTime_mem D w).imp id fun h => by simpa using h.2)]
  rw [payoff, gd, stock_eq_zpow hu, zero_add, Nat.sub_sub_self hle]

theorem sum_stopping_le {u R : ℝ} (h0 : 0 ≤ upProb u R) (h1 : upProb u R ≤ 1)
    (g : ℕ → ℤ → ℝ) (N : ℕ) (x : ℤ)
    (tau : (Fin N → Bool) → ℕ) (ht : IsStopping tau) :
    ∑ w : Fin N → Bool, weight u R w * g (N - tau w) (x + pos w (tau w))
      ≤ snell (1 - upProb u R) g N x := by
  induction N generalizing x with
  | zero =>
    have h : ∀ w, tau w = 0 := fun w => Nat.le_zero.mp (ht.1 w)
    simp [weight, h, pos_zero, snell]
  | succ N ih =>
    by_cases h : ∃ w, tau w = 0
    · obtain ⟨w, hw0⟩ := h
      have h : ∀ w', tau w' = 0 := fun w' => by
        rw [ht.2 w w' (fun i hi => by omega), hw0]
      simp only [h, pos_zero, Nat.sub_zero, add_zero]
      rw [← Finset.sum_mul, sum_weight, one_mul]
      exact le_snell g _ x
    · have hpos : ∀ w, 1 ≤ tau w := fun w => Nat.one_le_iff_ne_zero.mpr fun h' => h ⟨w, h'⟩
      have key : ∀ b : Bool, IsStopping (fun w : Fin N → Bool => tau (Fin.cons b w) - 1) := by
        intro b
        refine ⟨fun w => Nat.sub_le_iff_le_add.mpr (ht.1 (Fin.cons b w)), fun w w' H => ?_⟩
        have := ht.2 (Fin.cons b w) (Fin.cons b w') (fun i => by
          refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i
          rw [Fin.cons_succ, Fin.cons_succ]
          exact H j (Nat.lt_sub_iff_add_lt.mpr hj))
        exact congrArg (· - 1) this
      have e : ∀ (b : Bool) (w : Fin N → Bool),
          g (N + 1 - tau (Fin.cons b w)) (x + pos (Fin.cons b w : Fin (N + 1) → Bool)
            (tau (Fin.cons b w)))
          = g (N - (tau (Fin.cons b w) - 1)) (x + mv b + pos w (tau (Fin.cons b w) - 1)) := by
        intro b w
        obtain ⟨t, ht'⟩ : ∃ t, tau (Fin.cons b w) = t + 1 :=
          ⟨tau (Fin.cons b w) - 1, by have := hpos (Fin.cons b w); omega⟩
        rw [ht', pos_cons, Nat.add_sub_add_right, Nat.add_sub_cancel, add_assoc]
      rw [sum_cons]
      simp only [weight_cons, e, mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine le_trans ?_ (avg_snell_le g N x)
      have a1 := ih (x + mv true) _ (key true)
      have a2 := ih (x + mv false) _ (key false)
      simp only [mv, ite_true, Bool.false_eq_true, ite_false] at a1 a2 ⊢
      rw [show x + -1 = x - 1 by ring] at a1 ⊢
      have b1 := mul_le_mul_of_nonneg_left a1 h0
      have b2 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.mpr h1)
      simp only [avg]
      linarith

theorem run_false (p : ℝ) (g : ℕ → ℤ → ℝ) (h : ℕ) (x : ℤ) :
    run p (fun _ _ => False) g h x = ev p h (g 0) x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [run_go g (by simp), avg, ih, ih]; rfl

theorem amer_eq_snell {u R : ℝ} (hR : 1 < R) (hu : R < u) (K : ℝ) (N : ℕ) :
    amer N u R K = snell (1 - upProb u R) (gd N u R K) N 0 := by
  have hu0 : 0 < u := by linarith
  apply le_antisymm
  · obtain ⟨tau, ht, h⟩ := (amer_isGreatest N u R K).1
    rw [h, value]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_)
      (sum_stopping_le (upProb_pos hR hu).le (upProb_lt_one hR hu).le
        (gd N u R K) N 0 tau ht)
    rw [payoff, gd, stock_eq_zpow hu0, zero_add, Nat.sub_sub_self (ht.1 w)]
  · rw [← run_eq_snell, ← value_ruleTime hu0]
    exact value_le_amer u R K (ruleTime_isStopping _)

theorem euro_eq_ev {u : ℝ} (hu : 0 < u) (R K : ℝ) (N : ℕ) :
    euro N u R K = ev (1 - upProb u R) N (gd N u R K 0) 0 := by
  rw [← run_false, ← value_ruleTime hu, euro]
  congr 1
  funext w
  rcases ruleTime_mem (fun _ _ => False) w with h | h
  · exact h.symm
  · exact h.2.elim

/-! ## Step barriers as rules -/

/-- The stopping rule of the step barrier in terms of the depth walk. -/
def stepRule {m : ℕ} (N : ℕ) (u : ℝ) (a : Fin m → ℕ) (b : Fin m → ℝ) (h : ℕ) (x : ℤ) : Prop :=
  ∃ i : Fin m, a i ≤ N - h ∧ (∀ j : Fin m, a j ≤ N - h → j ≤ i) ∧ u ^ (-x) ≤ b i

theorem value_stepTime {N m : ℕ} {u : ℝ} (hu : 0 < u) (R K : ℝ) (a : Fin m → ℕ) (b : Fin m → ℝ) :
    value (N := N) u R K (stepTime u a b)
      = run (1 - upProb u R) (stepRule N u a b) (gd N u R K) N 0 := by
  rw [← value_ruleTime hu]
  congr 1
  funext w
  unfold stepTime ruleTime stepRule
  congr 1
  ext t
  refine or_congr Iff.rfl (and_congr_right fun ht => ?_)
  rw [Nat.sub_sub_self ht.le, stock_eq_zpow hu]

/-- A rule that starts with `g` steps left and then uses a level `β h` that is monotone in the
number `h` of remaining steps and takes at most `m` values is an `m`-step barrier. -/
theorem run_delayed_le_bestStep {N m g : ℕ} {u : ℝ} (hu : 1 < u) (R K : ℝ)
    (β : ℕ → ℤ) (hβ : ∀ h h', 1 ≤ h → h ≤ h' → h' ≤ g → β h ≤ β h')
    (hm : ((Finset.Icc 1 g).image β).card ≤ m) :
    run (1 - upProb u R) (fun h x => h ≤ g ∧ β h ≤ x) (gd N u R K) N 0 ≤ bestStep m N u R K := by
  classical
  have hu0 : 0 < u := by linarith
  set rk : ℕ → ℕ := fun t => ((Finset.Icc (N - t) g).image β).card with hrk
  have hrkm : Monotone rk := fun t t' h => by
    refine Finset.card_le_card (Finset.image_subset_image ?_)
    exact Finset.Icc_subset_Icc (by omega) le_rfl
  have hex : ∀ i : ℕ, ∃ t, N ≤ t ∨ i + 1 ≤ rk t := fun i => ⟨N, Or.inl le_rfl⟩
  let a : Fin m → ℕ := fun i => Nat.find (hex i)
  let b : Fin m → ℝ := fun i => u ^ (-β (N - a i))
  have ha : Monotone a := fun i j hij => Nat.find_mono fun t ht =>
    ht.imp id fun h => by have : (i : ℕ) ≤ j := hij; omega
  have haN : ∀ i, a i ≤ N := fun i => Nat.find_min' _ (Or.inl le_rfl)
  have hat : ∀ (i : Fin m) (t : ℕ), t < N → (a i ≤ t ↔ (i : ℕ) + 1 ≤ rk t) := by
    intro i t ht
    constructor
    · intro h
      rcases Nat.find_spec (hex i) with h' | h'
      · exact absurd h (not_le.mpr (lt_of_lt_of_le ht h'))
      · exact h'.trans (hrkm h)
    · exact fun h => Nat.find_min' _ (Or.inr h)
  have h1 := value_stepTime_le_bestStep (N := N) u R K ha haN (fun i => (zpow_pos hu0 _).le :
    ∀ i, 0 ≤ b i)
  rw [value_stepTime hu0] at h1
  refine le_of_eq_of_le (run_congr _ N (fun h x hh => ?_) N le_rfl 0) h1
  have ht : N - (h + 1) < N := by omega
  have hrk1 : h + 1 ≤ g → 1 ≤ rk (N - (h + 1)) := fun hhg =>
    Finset.card_pos.mpr ((Finset.nonempty_Icc.mpr (by omega)).image β)
  have hrkm' : rk (N - (h + 1)) ≤ m := le_trans (Finset.card_le_card (Finset.image_subset_image
    (Finset.Icc_subset_Icc (by omega) le_rfl))) hm
  have hhg : ∀ i : Fin m, a i ≤ N - (h + 1) → h + 1 ≤ g := fun i hi => by
    have h2 : 0 < rk (N - (h + 1)) := lt_of_lt_of_le (Nat.succ_pos _) ((hat i _ ht).mp hi)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp h2
    obtain ⟨h', hh', -⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_Icc] at hh'
    omega
  have hact : ∀ i : Fin m, (a i ≤ N - (h + 1) ∧ ∀ j : Fin m, a j ≤ N - (h + 1) → j ≤ i) →
      β (N - a i) = β (h + 1) := by
    rintro i ⟨hi, hj⟩
    have hhg := hhg i hi
    have e1 : (i : ℕ) + 1 = rk (N - (h + 1)) := by
      refine le_antisymm ((hat i _ ht).mp hi) ?_
      have := hj ⟨rk (N - (h + 1)) - 1, by omega⟩ ((hat _ _ ht).mpr (by simp; omega))
      have : rk (N - (h + 1)) - 1 ≤ (i : ℕ) := this
      omega
    have e2 : (i : ℕ) + 1 ≤ rk (a i) := (hat i _ (lt_of_le_of_lt hi ht)).mp le_rfl
    have e3 : (Finset.Icc (N - a i) g).image β = (Finset.Icc (N - (N - (h + 1))) g).image β :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_image
        (Finset.Icc_subset_Icc (by omega) le_rfl)) (by rw [e1] at e2; exact e2)
    have e4 : β (h + 1) ∈ (Finset.Icc (N - a i) g).image β := by
      rw [e3]
      exact Finset.mem_image_of_mem β (Finset.mem_Icc.mpr ⟨by omega, hhg⟩)
    obtain ⟨h', hh', e5⟩ := Finset.mem_image.mp e4
    rw [Finset.mem_Icc] at hh'
    refine le_antisymm ?_ (hβ _ _ (by omega) (by omega) (by omega))
    rw [← e5]
    exact hβ _ _ (by omega) hh'.1 hh'.2
  constructor
  · rintro ⟨hg1, hx⟩
    have hrk1 := hrk1 hg1
    have hi1 : a ⟨rk (N - (h + 1)) - 1, by omega⟩ ≤ N - (h + 1) :=
      (hat _ _ ht).mpr (by simp; omega)
    have hi2 : ∀ j : Fin m, a j ≤ N - (h + 1) → j ≤ ⟨rk (N - (h + 1)) - 1, by omega⟩ :=
      fun j hj => by
        have := (hat j _ ht).mp hj
        exact Fin.le_def.mpr (by simp; omega)
    refine ⟨_, hi1, hi2, ?_⟩
    change u ^ (-x) ≤ u ^ (-β (N - a _))
    rw [hact _ ⟨hi1, hi2⟩]
    exact zpow_le_zpow_right₀ hu.le (by omega)
  · rintro ⟨i, hi, hj, hx⟩
    change u ^ (-x) ≤ u ^ (-β (N - a i)) at hx
    rw [hact i ⟨hi, hj⟩] at hx
    have := (zpow_le_zpow_iff_right₀ hu).mp hx
    exact ⟨hhg i hi, by omega⟩

/-- A rule with a level `β h` that is monotone in the number `h` of remaining steps and takes at
most `m` values is an `m`-step barrier. -/
theorem run_level_le_bestStep {N m : ℕ} {u : ℝ} (hu : 1 < u) (R K : ℝ)
    (β : ℕ → ℤ) (hβ : ∀ h h', 1 ≤ h → h ≤ h' → h' ≤ N → β h ≤ β h')
    (hm : ((Finset.Icc 1 N).image β).card ≤ m) :
    run (1 - upProb u R) (fun h x => β h ≤ x) (gd N u R K) N 0 ≤ bestStep m N u R K := by
  refine le_of_eq_of_le (run_congr _ N (fun h x hh => ?_) N le_rfl 0)
    (run_delayed_le_bestStep hu R K β hβ hm)
  exact ⟨fun hx => ⟨hh, hx⟩, fun hx => hx.2⟩

/-! ## The change of probability -/

section
variable {p p' R z : ℝ} (N : ℕ) (G : ℤ → ℝ)

theorem run_change (hR : 0 < R) (hz : 0 < z) (e1 : p * z = R * p') (e2 : (1 - p) = R * (1 - p') * z)
    (D : ℕ → ℤ → Prop) (h : ℕ) (hN : h ≤ N) (x : ℤ) :
    run p D (fun h x => (R ^ (N - h))⁻¹ * G x) h x
      = (R ^ (N - h))⁻¹ * (z ^ x * run p' D (fun _ x => z ^ (-x) * G x) h x) := by
  have hzz : ∀ x : ℤ, z ^ x * (z ^ (-x) * G x) = G x := fun x => by
    rw [← mul_assoc, ← zpow_add₀ hz.ne']; simp
  induction h generalizing x with
  | zero => rw [run_zero, run_zero, hzz]
  | succ h ih =>
    by_cases hD : D (h + 1) x
    · rw [run_stop _ hD, run_stop _ hD, hzz]
    · rw [run_go _ hD, run_go _ hD, avg, avg, ih (by omega), ih (by omega),
        show N - h = N - (h + 1) + 1 by omega, pow_succ, zpow_add₀ hz.ne', zpow_sub₀ hz.ne',
        zpow_one, e2]
      field_simp
      linear_combination (run p' D (fun _ x => z ^ (-x) * G x) h (x + 1)) * e1

theorem snell_change (hR : 0 < R) (hz : 0 < z) (e1 : p * z = R * p')
    (e2 : (1 - p) = R * (1 - p') * z) (h : ℕ) (hN : h ≤ N) (x : ℤ) :
    snell p (fun h x => (R ^ (N - h))⁻¹ * G x) h x
      = (R ^ (N - h))⁻¹ * (z ^ x * snell p' (fun _ x => z ^ (-x) * G x) h x) := by
  have hzz : ∀ x : ℤ, z ^ x * (z ^ (-x) * G x) = G x := fun x => by
    rw [← mul_assoc, ← zpow_add₀ hz.ne']; simp
  induction h generalizing x with
  | zero => simp only [snell]; rw [hzz]
  | succ h ih =>
    simp only [snell]
    rw [mul_max_of_nonneg _ _ (zpow_pos hz x).le, hzz,
      mul_max_of_nonneg _ _ (inv_nonneg.mpr (pow_pos hR _).le)]
    congr 1
    rw [avg, avg, ih (by omega), ih (by omega),
        show N - h = N - (h + 1) + 1 by omega, pow_succ, zpow_add₀ hz.ne', zpow_sub₀ hz.ne',
        zpow_one, e2]
    field_simp
    linear_combination (snell p' (fun _ x => z ^ (-x) * G x) h (x + 1)) * e1

end

/-- The probability of a move `+1` after the change of probability. -/
noncomputable def pst (s l : ℝ) : ℝ := Real.exp (s + l) / (1 + Real.exp (s + l))

/-- The normalized payoff after the change of probability, at position `x`, where `x - k` is the
depth. -/
noncomputable def wf (s l k : ℝ) (x : ℤ) : ℝ :=
  Real.exp (-(l * (x - k))) * max (1 - Real.exp (-(s * (x - k)))) 0

/-- The change of probability in Section 1 of the written proof. It removes the discount factor: up
to one common factor, `A` and `E_N` are values of an undiscounted walk with payoff `wf`. For `J_m`
and `J_1` the proof needs only the lower bounds stated here, by scaled rewards of level rules. -/
theorem reduction {u R K : ℝ} (hR : 1 < R) (hu : R < u) (hK : 0 < K) :
    ∃ s l k c : ℝ, 0 < s ∧ 0 < l ∧ 0 < c ∧ ∀ N : ℕ,
      amer N u R K = c * snell (pst s l) (fun _ => wf s l k) N 0 ∧
      euro N u R K = c * ev (pst s l) N (wf s l k) 0 ∧
      (∀ (m : ℕ) (β : ℕ → ℤ), (∀ h h', 1 ≤ h → h ≤ h' → h' ≤ N → β h ≤ β h') →
        ((Finset.Icc 1 N).image β).card ≤ m →
        c * run (pst s l) (fun h x => β h ≤ x) (fun _ => wf s l k) N 0 ≤ bestStep m N u R K) ∧
      ∀ (g : ℕ) (j : ℤ),
        c * run (pst s l) (fun h x => h ≤ g ∧ j ≤ x) (fun _ => wf s l k) N 0
          ≤ bestStep 1 N u R K := by
  have hu1 : 1 < u := hR.trans hu
  have hu0 : 0 < u := by linarith
  have hR0 : 0 < R := by linarith
  have hs : 0 < Real.log u := Real.log_pos hu1
  set z : ℝ := (u * R - 1) / (u - R) with hz
  have hz1 : 1 < z := by rw [hz, lt_div_iff₀ (by linarith)]; nlinarith
  have hz0 : 0 < z := by linarith
  have hl : 0 < Real.log z := Real.log_pos hz1
  set s := Real.log u with hsdef
  set l := Real.log z with hldef
  set k := -(Real.log K / s) with hk
  have es : Real.exp s = u := Real.exp_log hu0
  have el : Real.exp l = z := Real.exp_log hz0
  have eK : Real.exp (-(s * k)) = K := by
    rw [hk, show -(s * -(Real.log K / s)) = Real.log K by field_simp, Real.exp_log hK]
  have huu : u ^ 2 - 1 ≠ 0 := by nlinarith
  have hq : upProb u R = (u * R - 1) / (u ^ 2 - 1) := by
    rw [upProb]; field_simp
  have hur : u - R ≠ 0 := by linarith
  have hp : pst s l = u * (u * R - 1) / (R * (u ^ 2 - 1)) := by
    rw [pst, Real.exp_add, es, el, hz]
    have : 1 + u * ((u * R - 1) / (u - R)) = R * (u ^ 2 - 1) / (u - R) := by field_simp; ring
    rw [this]
    field_simp
  have e1 : (1 - upProb u R) * z = R * pst s l := by
    rw [hq, hp, hz]; field_simp; ring
  have e2 : 1 - (1 - upProb u R) = R * (1 - pst s l) * z := by
    rw [hq, hp, hz]; field_simp; ring
  set c := K * Real.exp (-(l * k)) with hc
  have hwf : ∀ x : ℤ, z ^ (-x) * max (K - u ^ (-x)) 0 = c * wf s l k x := by
    intro x
    have a1 : z ^ (-x) = Real.exp (-(l * x)) := by
      rw [← el, ← Real.rpow_intCast, ← Real.exp_mul]; congr 1; push_cast; ring
    have a2 : u ^ (-x) = K * Real.exp (-(s * (x - k))) := by
      rw [← es, ← Real.rpow_intCast, ← Real.exp_mul, ← eK, ← Real.exp_add]; congr 1
      push_cast; ring
    have a3 : max (K - K * Real.exp (-(s * (x - k)))) 0
        = K * max (1 - Real.exp (-(s * (x - k)))) 0 := by
      rw [mul_max_of_nonneg _ _ hK.le]; ring_nf
    rw [a1, a2, a3, wf, hc, show -(l * (x : ℝ)) = -(l * k) + -(l * (x - k)) by ring, Real.exp_add]
    ring
  have hc0 : 0 < c := mul_pos hK (Real.exp_pos _)
  have hrun : ∀ N D, run (1 - upProb u R) D (gd N u R K) N 0
      = c * run (pst s l) D (fun _ => wf s l k) N 0 := by
    intro N D
    have := run_change (p := 1 - upProb u R) (p' := pst s l) N (fun x => max (K - u ^ (-x)) 0)
      hR0 hz0 e1 e2 D N le_rfl 0
    simp only [hwf] at this
    rw [run_smul, Nat.sub_self, pow_zero, inv_one, one_mul, zpow_zero, one_mul] at this
    exact this
  refine ⟨s, l, k, c, hs, hl, hc0, fun N => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [amer_eq_snell hR hu]
    have := snell_change (p := 1 - upProb u R) (p' := pst s l) N (fun x => max (K - u ^ (-x)) 0)
      hR0 hz0 e1 e2 N le_rfl 0
    simp only [hwf] at this
    rw [snell_smul hc0.le, Nat.sub_self, pow_zero, inv_one, one_mul, zpow_zero, one_mul] at this
    exact this
  · rw [euro_eq_ev hu0, ← run_false, hrun, run_false]
  · intro m β hβ hm
    rw [← hrun]
    exact run_level_le_bestStep hu1 R K β hβ hm
  · intro g j
    rw [← hrun]
    exact run_delayed_le_bestStep hu1 R K (fun _ => j) (fun _ _ _ _ _ => le_rfl)
      (Finset.card_le_one.mpr fun a ha b hb => by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hb
        rfl)

end StepBarriersAmericanPutExactRate1M
