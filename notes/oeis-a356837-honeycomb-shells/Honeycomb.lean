import HoneycombCertificate
import Mathlib.Tactic.Linarith

namespace A356837

set_option maxRecDepth 8192

private theorem facts (s : State) :
    (∀ n < 9, transfer (witness n) s = witness (n+1) s) ∧
    window (witness 2) (witness 3) (witness 4) (witness 5)
      (witness 6) (witness 7) (witness 8) (witness 9) s = 0 := by
  have h := checkState_all s
  simpa [checkState, List.all_eq_true, Nat.mod_eq_of_lt s.isLt] using h

private theorem witness_root : ∀ s : State, witness 0 s = rootVector s := by decide +kernel

private theorem population_witness (n : ℕ) (hn : n ≤ 9) : population n = witness n := by
  induction n with
  | zero => exact funext fun s => (witness_root s).symm
  | succ n ih =>
    rw [population, ih (by omega)]
    exact funext fun st => (facts st).1 n (by omega)

theorem zero_residual (n : ℕ) : residual (n+2) = 0 := by
  induction n with
  | zero =>
    change window (population 2) (population 3) (population 4) (population 5) (population 6)
      (population 7) (population 8) (population 9) = 0
    simp only [population_witness 2 (by decide), population_witness 3 (by decide),
      population_witness 4 (by decide), population_witness 5 (by decide),
      population_witness 6 (by decide), population_witness 7 (by decide),
      population_witness 8 (by decide), population_witness 9 (by decide)]
    funext s
    exact (facts s).2
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega, residual_succ, ih, map_zero]

theorem shells0 : shells 0 = 1 := by
  rw [shells, population_witness 0 (by decide)]
  decide +kernel

theorem shells1 : shells 1 = 20 := by
  rw [shells, population_witness 1 (by decide)]
  decide +kernel

theorem shells2 : shells 2 = 260 := by
  rw [shells, population_witness 2 (by decide)]
  decide +kernel

theorem shells3 : shells 3 = 3212 := by
  rw [shells, population_witness 3 (by decide)]
  decide +kernel

theorem shells4 : shells 4 = 39470 := by
  rw [shells, population_witness 4 (by decide)]
  decide +kernel

theorem shells5 : shells 5 = 484760 := by
  rw [shells, population_witness 5 (by decide)]
  decide +kernel

theorem shells6 : shells 6 = 5953532 := by
  rw [shells, population_witness 6 (by decide)]
  decide +kernel

theorem shells7 : shells 7 = 73117640 := by
  rw [shells, population_witness 7 (by decide)]
  decide +kernel

theorem shells8 : shells 8 = 897985850 := by
  rw [shells, population_witness 8 (by decide)]
  decide +kernel

/-- Wu's seven-term recurrence holds for the actual published tree's shell totals. -/
theorem shells_recurrence (n : ℕ) : shells (n+8) =
    13 * shells (n+7) - 11 * shells (n+6) + 29 * shells (n+5) -
    29 * shells (n+4) + 11 * shells (n+3) - 13 * shells (n+2) + shells (n+1) := by
  cases n with
  | zero => norm_num [shells1, shells2, shells3, shells4, shells5,
      shells6, shells7, shells8]
  | succ k =>
    have h : window (shells (k+2)) (shells (k+3)) (shells (k+4)) (shells (k+5))
        (shells (k+6)) (shells (k+7)) (shells (k+8)) (shells (k+9)) = 0 := calc
      _ = total (residual (k+2)) :=
        (map_window total (population (k+2)) (population (k+3)) (population (k+4))
          (population (k+5)) (population (k+6)) (population (k+7))
          (population (k+8)) (population (k+9))).symm
      _ = total 0 := congrArg (fun v : Counts => total v) (zero_residual k)
      _ = 0 := map_zero total
    change shells (k+9) = 13*shells (k+8) - 11*shells (k+7) + 29*shells (k+6) -
      29*shells (k+5) + 11*shells (k+4) - 13*shells (k+3) + shells (k+2)
    norm_num [window, zsmul_eq_mul] at h
    linarith

end A356837
