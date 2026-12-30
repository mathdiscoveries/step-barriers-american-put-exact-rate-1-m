/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import StepBarriersAmericanPutExactRate1M.Basic
public import StepBarriersAmericanPutExactRate1M.UpperBound

/-!
# The uniform bound and the share of one delayed barrier

The bound for the walk is carried back to the contract. The rule constructed for it has integer
levels `β h` that are nondecreasing on `1, …, N` in the number `h` of remaining steps. For every
`h ≥ 1`, every position `x ≥ β h` lies in the exercise region with `h` steps left. Under these two
conditions the gain of the rule is at most the sum of the gains from using each distinct level
alone, from the first date at which the rule uses it. This gives a uniform share for one delayed
barrier.
-/

@[expose] public section

namespace StepBarriersAmericanPutExactRate1M

/-- **Part 1, uniform approximation at rate `1 / m`.** For all integers `m, N ≥ 1`, all real
`1 < R < u` and all `K > 0`, `A - J_m ≤ (e^2400 / m) (A - E_N)`. -/
theorem uniform_loss_bound (m N : ℕ) (u R K : ℝ) (hm : 1 ≤ m) (hN : 1 ≤ N) (hR : 1 < R)
    (hu : R < u) (hK : 0 < K) :
    amer N u R K - bestStep m N u R K
      ≤ Real.exp 2400 / (m : ℝ) * (amer N u R K - euro N u R K) := by
  obtain ⟨s, l, k, c, hs, hl, hc, H⟩ := reduction hR hu hK
  obtain ⟨h1, h2, h3, -⟩ := H N
  obtain ⟨β, b1, b2, -, b4⟩ := exists_rule hs hl k hN hm
  have h4 := h3 m β b1 b2
  have h5 := mul_le_mul_of_nonneg_left b4 hc.le
  have e1 : amer N u R K - euro N u R K = c * prem s l k N := by rw [h1, h2, prem]; ring
  have e2 : c * loss s l k β N 0 = amer N u R K
      - c * run (pst s l) (fun h x => β h ≤ x) (fun _ => wf s l k) N 0 := by rw [h1, loss]; ring
  rw [e1]
  linarith

section
variable {s l k : ℝ}

/-- Let the levels `β h` be nondecreasing on `1, …, N` in the number `h` of remaining steps. For
every `h ≥ 1` let every position `x ≥ β h` be in the exercise region with `h` steps left. Then the
gain of the rule is at most the sum of the gains of its distinct levels, each used alone from the
first date at which the rule uses it. -/
theorem run_gain_le_sum {β : ℕ → ℤ} {N : ℕ}
    (hβ : ∀ h h', 1 ≤ h → h ≤ h' → h' ≤ N → β h ≤ β h')
    (hreg : ∀ h x, β (h + 1) ≤ x → InRegion s l k h x) :
    run (pst s l) (fun h x => β h ≤ x) (gain s l k) N 0
      ≤ ∑ j ∈ (Finset.Icc 1 N).image β,
        run (pst s l) (fun h x => h ≤ Nat.findGreatest (fun h' => β h' = j) N ∧ j ≤ x)
          (gain s l k) N 0 := by
  classical
  have hp1 := (pst_lt_one s l).le
  have hp0 := (pst_pos s l).le
  have h1 := run_mono hp0 hp1 (D := fun h x => β h ≤ x) (g := gain s l k)
    (g' := fun h x => ∑ j ∈ (Finset.Icc 1 N).image β, if β h = j then gain s l k h x else 0)
    (fun x => by simp [gain_zero]) N
    (fun h x hh _ => by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem β
        (Finset.mem_Icc.mpr ⟨by omega, hh⟩))]) N le_rfl 0
  rw [run_sum] at h1
  refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
  set g := Nat.findGreatest (fun h' => β h' = j) N with hg
  have hgN : g ≤ N := Nat.findGreatest_le _
  have hgj : g ≠ 0 → β g = j := fun h => Nat.findGreatest_of_ne_zero (P := fun h' => β h' = j)
    hg.symm h
  have hle : ∀ h x, h + 1 ≤ g → j ≤ x → β (h + 1) ≤ x := fun h x h1 h2 =>
    (hβ _ _ (by omega) h1 hgN).trans (by rw [hgj (by omega)]; exact h2)
  have hnn : ∀ h x, 0 ≤ run (pst s l) (fun h x => h ≤ g ∧ j ≤ x) (gain s l k) h x :=
    run_nonneg hp0 hp1 (fun x => (gain_zero x).ge)
      (fun h x hx => sub_nonneg.mpr (ev_le_of_inRegion (hreg h x (hle h x hx.1 hx.2))))
  have key : ∀ h ≤ N, ∀ x, run (pst s l) (fun h x => β h ≤ x)
      (fun h x => if β h = j then gain s l k h x else 0) h x
      ≤ run (pst s l) (fun h x => h ≤ g ∧ j ≤ x) (gain s l k) h x := by
    intro h
    induction h with
    | zero => intro _ x; rw [run_zero, run_zero]; simp [gain_zero]
    | succ h ih =>
      intro hh x
      by_cases hx : β (h + 1) ≤ x
      · rw [run_stop _ hx]
        split_ifs with hj
        · have : h + 1 ≤ g := Nat.le_findGreatest (P := fun h' => β h' = j) hh hj
          rw [run_stop _ (⟨this, by rw [← hj]; exact hx⟩ : h + 1 ≤ g ∧ j ≤ x)]
        · exact hnn _ x
      · rw [run_go _ hx, run_go _ (fun hc : h + 1 ≤ g ∧ j ≤ x => hx (hle h x hc.1 hc.2))]
        exact avg_mono hp0 hp1 (ih (by omega) _) (ih (by omega) _)
  exact key N le_rfl 0

end

/-- **One delayed barrier.** For all integers `N ≥ 1`, all real `1 < R < u` and all `K > 0`, the
best one-step barrier, with one start date and one constant threshold, recovers at least the share
`1 / (2 ⌈2 e^2400⌉)` of the early exercise premium. -/
theorem single_delayed_barrier_share (N : ℕ) (u R K : ℝ) (hN : 1 ≤ N) (hR : 1 < R) (hu : R < u)
    (hK : 0 < K) :
    amer N u R K - euro N u R K
      ≤ 2 * (⌈2 * Real.exp 2400⌉₊ : ℝ) * (bestStep 1 N u R K - euro N u R K) := by
  obtain ⟨s, l, k, c, hs, hl, hc, H⟩ := reduction hR hu hK
  obtain ⟨h1, h2, -, h3⟩ := H N
  set m := ⌈2 * Real.exp 2400⌉₊ with hm
  have hm2 : 2 * Real.exp 2400 ≤ m := Nat.le_ceil _
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨β, b1, b2, b3, b4⟩ := exists_rule hs hl k hN hm1
  have hprem := prem_nonneg (s := s) (l := l) (k := k) N
  have h4 : Real.exp 2400 / m * prem s l k N ≤ 1 / 2 * prem s l k N :=
    mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hm0]; linarith) hprem
  have h5 := run_sub_ev (p := pst s l) (fun h x => β h ≤ x) (fun _ => wf s l k) N 0
  have h6 : prem s l k N ≤ 2 * run (pst s l) (fun h x => β h ≤ x) (gain s l k) N 0 := by
    have e : run (pst s l) (fun h x => β h ≤ x) (gain s l k) N 0
        = run (pst s l) (fun h x => β h ≤ x) (fun _ => wf s l k) N 0
          - ev (pst s l) N (wf s l k) 0 := h5.symm
    rw [e]
    unfold loss at b4
    unfold prem at b4 h4 ⊢
    linarith
  set J := bestStep 1 N u R K - euro N u R K with hJ
  have h7 : ∀ (g : ℕ) (j : ℤ),
      c * run (pst s l) (fun h x => h ≤ g ∧ j ≤ x) (gain s l k) N 0 ≤ J := fun g j => by
    have e : run (pst s l) (fun h x => h ≤ g ∧ j ≤ x) (gain s l k) N 0
        = run (pst s l) (fun h x => h ≤ g ∧ j ≤ x) (fun _ => wf s l k) N 0
          - ev (pst s l) N (wf s l k) 0 :=
      (run_sub_ev (p := pst s l) (fun h x => h ≤ g ∧ j ≤ x) (fun _ => wf s l k) N 0).symm
    rw [e, mul_sub, ← h2]
    exact sub_le_sub_right (h3 g j) _
  have hJ0 : 0 ≤ J := sub_nonneg.mpr (euro_le_bestStep 1 N u R K)
  have h8 : c * run (pst s l) (fun h x => β h ≤ x) (gain s l k) N 0 ≤ m * J := by
    refine (mul_le_mul_of_nonneg_left (run_gain_le_sum b1 b3) hc.le).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ J fun j _ => h7 _ j).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b2) hJ0
  have e1 : amer N u R K - euro N u R K = c * prem s l k N := by rw [h1, h2, prem]; ring
  rw [e1]
  have h9 := mul_le_mul_of_nonneg_left h6 hc.le
  linarith

end StepBarriersAmericanPutExactRate1M
