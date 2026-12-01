import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
An algebraic bridge from Wu's seven-term recurrence to its rational series.
The hypotheses concern an arbitrary integer sequence. In particular, no claim
about the geometric origin of that sequence is built into its definition.
-/

namespace A356837

open PowerSeries

private theorem coeff_weighted_shift (a : ℕ → ℤ) (c : ℤ) (j n : ℕ) :
    coeff n (mk a * (C c * X ^ j)) =
      if j ≤ n then a (n - j) * c else 0 := by
  rw [← mul_assoc, coeff_mul_X_pow']
  simp only [coeff_mul_C, coeff_mk]

/-- The initial data and the seven-term recurrence imply the cross-multiplied
ordinary generating function conjectured by Chai Wah Wu for A356837. -/
theorem series_of_recurrence (a : ℕ → ℤ)
    (h0 : a 0 = 1) (h1 : a 1 = 20) (h2 : a 2 = 260)
    (h3 : a 3 = 3212) (h4 : a 4 = 39470) (h5 : a 5 = 484760)
    (h6 : a 6 = 5953532) (h7 : a 7 = 73117640)
    (hr : ∀ n : ℕ, a (n + 8) =
      13 * a (n + 7) - 11 * a (n + 6) + 29 * a (n + 5) -
      29 * a (n + 4) + 11 * a (n + 3) - 13 * a (n + 2) + a (n + 1)) :
    mk a * ((X - 1) *
      (-X ^ 6 + 12 * X ^ 5 + X ^ 4 + 30 * X ^ 3 + X ^ 2 + 12 * X - 1)) =
      ((X + 1) *
        (X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 + 18 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1) :
        PowerSeries ℤ) := by
  let D : PowerSeries ℤ :=
    C 1 * X ^ 0 + C (-13) * X ^ 1 + C 11 * X ^ 2 + C (-29) * X ^ 3 +
      C 29 * X ^ 4 + C (-11) * X ^ 5 + C 13 * X ^ 6 + C (-1) * X ^ 7
  let P : PowerSeries ℤ :=
    C 1 * X ^ 0 + C 7 * X ^ 1 + C 11 * X ^ 2 + C 23 * X ^ 3 +
      C 23 * X ^ 4 + C 11 * X ^ 5 + C 7 * X ^ 6 + C 1 * X ^ 7
  have h : mk a * D = P := by
    ext n
    dsimp only [D, P]
    simp only [mul_add, map_add, coeff_weighted_shift, coeff_C_mul_X_pow]
    by_cases hn : n < 8
    · interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 8 := ⟨n - 8, by omega⟩
      simp (disch := omega) [Nat.add_sub_assoc]
      linarith [hr k]
  calc
    _ = mk a * D := by
      dsimp only [D]
      simp only [map_ofNat, map_neg, map_one]
      ring
    _ = P := h
    _ = _ := by
      dsimp only [P]
      simp only [map_ofNat, map_one]
      ring

end A356837
