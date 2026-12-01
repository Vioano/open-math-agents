import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-! A counterexample to Frank Jackson's strengthened question in the December 2018
    update to MathOverflow 316564, with the variable real exponent and a strict triangle. -/

namespace OpenMath.MO316564

noncomputable def exponent (a b c : ℕ) : ℝ :=
  1 + 1 / Real.log ((a : ℝ) * b * c)

-- The first summand alone loses more than the excess of the triangle sum.
private theorem strongerConstraint :
    let u := exponent 4096 15625 19683
    (4096 : ℝ) ^ u + (15625 : ℝ) ^ u ≤ (19683 : ℝ) ^ u := by
  dsimp only
  let u := exponent 4096 15625 19683
  let x := (4096 : ℝ) / 19683
  let y := (15625 : ℝ) / 19683
  have hlog : 0 < Real.log ((4096 : ℝ) * 15625 * 19683) := Real.log_pos (by norm_num)
  have hlogBound : Real.log ((4096 : ℝ) * 15625 * 19683) ≤ 64 := calc
    _ ≤ Real.log ((2 : ℝ) ^ 64) := Real.log_le_log (by norm_num) (by norm_num)
    _ = 64 * Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 64 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hu : 1 + (64 : ℝ)⁻¹ ≤ u := by
    dsimp [u, exponent]
    simpa only [one_div, add_comm] using
      add_le_add_left (inv_anti₀ hlog hlogBound) (1 : ℝ)
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by norm_num [y]
  have hroot : x ^ (64 : ℝ)⁻¹ ≤ 63 / 64 := by
    apply (Real.rpow_inv_le_iff_of_pos hx.le (by norm_num) (by norm_num)).2
    rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num [x]
  have h1 : x ^ u ≤ x * (63 / 64) := calc
    _ ≤ x ^ (1 + (64 : ℝ)⁻¹) :=
      Real.rpow_le_rpow_of_exponent_ge hx (by norm_num [x]) hu
    _ = x * x ^ (64 : ℝ)⁻¹ := by rw [Real.rpow_add hx, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot hx.le
  have h2 : y ^ u ≤ y := calc
    _ ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hy (by norm_num [y]) (by linarith [hu])
    _ = y := Real.rpow_one _
  have h : x ^ u + y ^ u ≤ 1 :=
    (add_le_add h1 h2).trans (by norm_num [x, y])
  dsimp only [x, y] at h
  rw [Real.div_rpow (by norm_num) (by norm_num),
      Real.div_rpow (by norm_num) (by norm_num), ← add_div] at h
  exact (div_le_one (Real.rpow_pos_of_pos (by norm_num) _)).1 h

/-- The strengthened question asks whether this quality can exceed two even with
the real-exponent side condition. All the conditions hold at this explicit triple. -/
theorem strengthenedCounterexample :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < a + b ∧
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      a ^ 2 + b ^ 2 ≤ c ^ 2 ∧
      (a : ℝ) ^ (exponent a b c) + (b : ℝ) ^ (exponent a b c) ≤
        (c : ℝ) ^ (exponent a b c) ∧
      2 < Real.log c / Real.log ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
  refine ⟨4096, 15625, 19683, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, strongerConstraint, ?_⟩
  have hrad : (∏ p ∈ (4096 * 15625 * 19683 : ℕ).primeFactors, p) = 30 := by
    rw [show (4096 : ℕ) = 2 ^ 12 by decide, show (15625 : ℕ) = 5 ^ 6 by decide,
      show (19683 : ℕ) = 3 ^ 9 by decide, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_five,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    decide
  rw [hrad, lt_div_iff₀ (Real.log_pos (by norm_num))]
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 30 ^ 2) (by norm_num : (30 : ℝ)^2 < 19683)
  rw [Real.log_pow] at hlog
  norm_num at hlog ⊢
  exact hlog

#print axioms strengthenedCounterexample
end OpenMath.MO316564
