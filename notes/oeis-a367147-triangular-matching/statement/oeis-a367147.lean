import Mathlib

/-!
# Bounded matching of two triangular lattices

Klaus Nagel and Hugo Pfoertner, OEIS A367147 (2023), conjecture on the
maximum displacement achievable by a bijection. The sequence itself records a
different, explicitly constructed strip matching. We use the Cartesian
coordinates in the examples at https://oeis.org/A367147.
-/

namespace OMA.S_oeis_a367147

abbrev Index := ℤ × ℤ

/-- A unit triangular lattice with basis vectors at 0 and 60 degrees. -/
noncomputable def blue (p : Index) : ℝ × ℝ :=
  (p.1 + (p.2 : ℝ) / 2, Real.sqrt 3 * p.2 / 2)

/-- The same basis after rotating 30 degrees counterclockwise about the origin. -/
noncomputable def red (q : Index) : ℝ × ℝ :=
  (Real.sqrt 3 * q.1 / 2, (q.1 : ℝ) / 2 + q.2)

/-- Squared Euclidean distance between the two physical lattice points. -/
noncomputable def cost (p q : Index) : ℝ :=
  ((blue p).1 - (red q).1) ^ 2 + ((blue p).2 - (red q).2) ^ 2

/-- A matching of the two entire lattices with every displacement at most √2/2. -/
theorem main : ∃ f : Index ≃ Index, ∀ p, cost p (f p) ≤ (1 : ℝ) / 2 := by
  sorry

end OMA.S_oeis_a367147
