import Honeycomb
import HoneycombPaths
import WuSeries

namespace A356837
open PowerSeries

/-- The exact generating function of all shell populations of the 569-state
published tree of the regular hyperbolic {3,5,3} honeycomb. -/
theorem shells_series :
    mk shells * ((X - 1) *
      (-X ^ 6 + 12 * X ^ 5 + X ^ 4 + 30 * X ^ 3 + X ^ 2 + 12 * X - 1)) =
    ((X + 1) *
      (X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 + 18 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1) :
      PowerSeries ℤ) :=
  series_of_recurrence shells shells0 shells1 shells2 shells3 shells4
    shells5 shells6 shells7 shells_recurrence

/-- A shell count defined directly by the finite type of port-labelled paths. -/
def pathCount (n : ℕ) : ℤ := Fintype.card (RootPortPaths n)

theorem pathCount_eq : pathCount = shells := funext card_rootPortPaths

theorem pathCount_recurrence (n : ℕ) : pathCount (n+8) =
    13 * pathCount (n+7) - 11 * pathCount (n+6) + 29 * pathCount (n+5) -
    29 * pathCount (n+4) + 11 * pathCount (n+3) - 13 * pathCount (n+2) + pathCount (n+1) := by
  rw [pathCount_eq]
  exact shells_recurrence n

theorem pathCount_series :
    mk pathCount * ((X - 1) *
      (-X ^ 6 + 12 * X ^ 5 + X ^ 4 + 30 * X ^ 3 + X ^ 2 + 12 * X - 1)) =
    ((X + 1) *
      (X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 + 18 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1) :
      PowerSeries ℤ) := by
  rw [pathCount_eq]
  exact shells_series

end A356837
