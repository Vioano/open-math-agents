import Mathlib

/-! Real-variable part of the third conjecture in OEIS A282793.
A numerical enclosure for a particular indexed zeta zero is a separate input. -/
namespace A282793

open Real Set

noncomputable def smoothCount (t : ℝ) : ℝ :=
  t / (2 * π) * (log (t / (2 * π)) - 1) + 7 / 8

noncomputable def discrepancy (k : ℕ) (t : ℝ) : ℤ := ⌊smoothCount t⌋ - k + 1

theorem discrepancy_eq_one_iff (k : ℕ) (t : ℝ) :
    discrepancy k t = 1 ↔ k ≤ smoothCount t ∧ smoothCount t < k + 1 := by
  unfold discrepancy
  rw [show ⌊smoothCount t⌋ - (k : ℤ) + 1 = 1 ↔ ⌊smoothCount t⌋ = (k : ℤ) by omega,
    Int.floor_eq_iff]
  norm_cast

theorem discrepancy_eq_two_iff (k : ℕ) (t : ℝ) :
    discrepancy k t = 2 ↔ 1 ≤ smoothCount t - k ∧ smoothCount t - k < 2 := by
  unfold discrepancy
  rw [show ⌊smoothCount t⌋ - (k : ℤ) + 1 = 2 ↔ ⌊smoothCount t⌋ = (k : ℤ) + 1 by omega,
    Int.floor_eq_iff]
  push_cast
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

private lemma strictMono_scaled :
    StrictMonoOn (fun x : ℝ => x * (log x - 1)) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · intro x hx
    have hpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    exact ((continuousAt_id.mul ((Real.continuousAt_log hpos.ne').sub continuousAt_const))).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hpos : 0 < x := lt_trans zero_lt_one hx
    have d := (hasDerivAt_id x).mul ((Real.hasDerivAt_log hpos.ne').sub_const 1)
    change 0 < deriv (id * (fun y : ℝ => log y - 1)) x
    rw [d.deriv]
    have hxlog := Real.log_pos hx
    simp only [one_mul, id_eq, mul_inv_cancel₀ hpos.ne']
    linarith

theorem strictMono_smoothCount : StrictMonoOn smoothCount (Ici (2 * π)) := by
  intro a ha b _ hab
  have hh : 0 < 2 * π := by positivity
  have h1 : 1 ≤ a / (2 * π) := (le_div_iff₀ hh).mpr (by simpa using ha)
  have h2 := div_lt_div_of_pos_right hab hh
  exact add_lt_add_left (strictMono_scaled h1 (h1.trans h2.le) h2) _

/-- The defining equation for the principal Lambert W has a nonnegative solution. -/
private theorem exists_lambert_solution (c : ℝ) (hc : 0 ≤ c) :
    ∃ u : ℝ, 0 ≤ u ∧ u * exp u = c := by
  have hexp : 1 ≤ exp c := by simpa using Real.exp_le_exp.mpr hc
  have hcont : Continuous (fun u : ℝ => u * exp u) := continuous_id.mul Real.continuous_exp
  have hends : c ∈ Icc (0 * exp 0) (c * exp c) := by
    constructor
    · simpa using hc
    · simpa using mul_le_mul_of_nonneg_left hexp hc
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hc hcont.continuousOn hends
  exact ⟨u, hu.1, heq⟩

/-- Formula for the threshold using the defining equation of the principal Lambert W. -/
theorem lambert_crossing (k : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (heq : u * exp u = ((k : ℝ) - 7 / 8) / exp 1) :
    2 * π * exp 1 ≤ 2 * π * exp 1 * exp u ∧
      smoothCount (2 * π * exp 1 * exp u) = k := by
  have he : 1 ≤ exp u := by simpa using Real.exp_le_exp.mpr hu
  have hp : 2 * π ≠ 0 := by positivity
  constructor
  · simpa using mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * π * exp 1 by positivity)
  · unfold smoothCount
    rw [show 2 * π * exp 1 * exp u / (2 * π) = exp 1 * exp u by field_simp]
    rw [← Real.exp_add, Real.log_exp, add_sub_cancel_left, Real.exp_add]
    have := (eq_div_iff (Real.exp_pos 1).ne').mp heq
    linarith only [show exp 1 * exp u * u = (k : ℝ) - 7/8 by nlinarith only [this]]

theorem unique_threshold (k : ℕ) (hk : 1 ≤ k) :
    ∃! t : ℝ, 2 * π * exp 1 ≤ t ∧ smoothCount t = k := by
  have hc : 0 ≤ ((k : ℝ) - 7 / 8) / exp 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    positivity [show 0 ≤ (k : ℝ) - 7 / 8 by linarith]
  obtain ⟨u, hu, heq⟩ := exists_lambert_solution _ hc
  obtain ⟨hbound, hval⟩ := lambert_crossing k u hu heq
  have h1 : 2 * π ≤ 2 * π * exp 1 := by
    have : 1 ≤ exp (1 : ℝ) := by norm_num
    simpa using mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * π by positivity)
  refine ⟨_, ⟨hbound, hval⟩, ?_⟩
  intro t ht
  exact strictMono_smoothCount.injOn (h1.trans ht.1) (h1.trans hbound) (ht.2.trans hval.symm)

theorem above_threshold_iff {k : ℕ} {t γ : ℝ} (ht : 2 * π ≤ t)
    (hγ : 2 * π ≤ γ) (hval : smoothCount t = k) :
    t < γ ↔ (k : ℝ) < smoothCount γ := by
  rw [← hval]
  exact (strictMono_smoothCount.lt_iff_lt ht hγ).symm

/-- If an indexed ordinate satisfies this band, it passes the positive-sign
test and the defining OEIS discrepancy is exactly two. -/
theorem counterexample_criterion {k : ℕ} {t γ : ℝ} (ht : 2 * π ≤ t)
    (hγ : 2 * π ≤ γ) (hval : smoothCount t = k)
    (hlo : 1 ≤ smoothCount γ - k) (hhi : smoothCount γ - k < 2) :
    t < γ ∧ discrepancy k γ = 2 := by
  exact ⟨(above_threshold_iff ht hγ hval).mpr (by linarith),
    (discrepancy_eq_two_iff k γ).mpr ⟨hlo, hhi⟩⟩

/-- The two rational bounds checked by Arb imply the discrepancy and the sign
at the witness index. The hypotheses specify precisely the external numerical input. -/
theorem witness_band (γ : ℝ) (hγ : 2 * π ≤ γ)
    (hlo : 1.00413 < smoothCount γ - 13999527)
    (hhi : smoothCount γ - 13999527 < 1.00414) :
    ∃ t : ℝ, 2 * π * exp 1 ≤ t ∧ smoothCount t = 13999527 ∧
      Real.sign (γ - t) = 1 ∧ discrepancy 13999527 γ = 2 := by
  obtain ⟨t, ⟨ht, hval⟩, _⟩ := unique_threshold 13999527 (by decide)
  have he : 1 ≤ exp (1 : ℝ) := by norm_num
  have hbase : 2 * π ≤ 2 * π * exp 1 := by
    simpa using mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * π by positivity)
  obtain ⟨hgt, hd⟩ := counterexample_criterion (hbase.trans ht) hγ hval
    (by norm_num at *; linarith) (by norm_num at *; linarith)
  exact ⟨t, ht, hval, Real.sign_of_pos (sub_pos.mpr hgt), hd⟩

end A282793
