# Formalization Status (`StepBarriersAmericanPutExactRate1M`)

**Remaining barriers: 0 of 7 compared theorems. External hypotheses: 0.**

All 7 compared theorems are proved in Lean 4 without `sorry` and without `native_decide`. They use only the
axioms `propext`, `Classical.choice` and `Quot.sound`. No published result is assumed.

| # | Compared theorem | Status | Module with the final proof |
|---|---|---|---|
| 1 | `m_step_barrier_loss` | proved | `Main` |
| 2 | `value_order` | proved | `Basic` |
| 3 | `uniform_loss_bound` | proved | `PartOne` |
| 4 | `worst_case_share` | proved | `Main` |
| 5 | `stepConst_one` | proved | `Basic` |
| 6 | `explicit_family` | proved | `Main` |
| 7 | `single_delayed_barrier_share` | proved | `PartOne` |

## Outside the compared statements

- The exact value of `ρ_m` is not determined, and no theorem says that `ρ_m = c_m`.
- The constant `e^2400` is not claimed to be close to the best one.
- The model has moves `u` and `1/u` with constant parameters and `1 < R < u`. Dividends, a step without
  a move, and general asymmetric moves are not covered.
