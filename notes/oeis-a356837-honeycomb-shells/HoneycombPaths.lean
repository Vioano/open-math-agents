import HoneycombModel
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card

/-!
Finite, port-labelled root paths in the published state multigraph.
`ports s` lists predecessors of `s`, with repetitions retained. The `Fin`
index records which incoming port was used, so equal predecessor labels
remain distinct paths. No geometric identification is assumed here.
-/

namespace A356837

/-- Root-to-state paths, indexed by length and final state. -/
def PortPaths : ℕ → State → Type
  | 0, s => Fin (if s = root then 1 else 0)
  | n + 1, s => (j : Fin (ports s).length) × PortPaths n ((ports s).get j)

instance portPathsFintype : (n : ℕ) → (s : State) → Fintype (PortPaths n s)
  | 0, s => inferInstanceAs (Fintype (Fin (if s = root then 1 else 0)))
  | n + 1, s => by
    letI : (j : Fin (ports s).length) → Fintype (PortPaths n ((ports s).get j)) :=
      fun j => portPathsFintype n ((ports s).get j)
    exact inferInstanceAs
      (Fintype ((j : Fin (ports s).length) × PortPaths n ((ports s).get j)))

/-- The population recurrence counts the actual finite labelled paths. -/
theorem card_portPaths (n : ℕ) (s : State) :
    (Fintype.card (PortPaths n s) : ℤ) = population n s := by
  induction n generalizing s with
  | zero =>
    change (Fintype.card (Fin (if s = root then 1 else 0)) : ℤ) = rootVector s
    by_cases h : s = root <;> simp [rootVector, h]
  | succ n ih =>
    change (Fintype.card
      ((j : Fin (ports s).length) × PortPaths n ((ports s).get j)) : ℤ) =
      transfer (population n) s
    rw [Fintype.card_sigma, Nat.cast_sum, transfer_apply]
    exact Finset.sum_congr rfl (fun j _ => ih ((ports s).get j))

/-- All root paths of a given length, with the final state retained. -/
def RootPortPaths (n : ℕ) := (s : State) × PortPaths n s

instance rootPortPathsFintype (n : ℕ) : Fintype (RootPortPaths n) :=
  inferInstanceAs (Fintype ((s : State) × PortPaths n s))

/-- The shell sequence is the cardinality of all finite root paths. -/
theorem card_rootPortPaths (n : ℕ) :
    (Fintype.card (RootPortPaths n) : ℤ) = shells n := by
  change (Fintype.card ((s : State) × PortPaths n s) : ℤ) = shells n
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp [card_portPaths, shells, total]

end A356837
