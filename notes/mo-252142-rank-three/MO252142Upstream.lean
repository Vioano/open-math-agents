import MO252142
import OMAStatements.S_mo_252142

namespace SpecialLattice

/-- The rank-three bound, stated using Left to Solve's definitions of the lattice
hyperplane, distinct partner, Hamming norm, and finite set of attained weights. -/
theorem upstream_lattice_bound {s : ℕ} (L : Submodule ℤ (Fin s → ℤ))
    (hL : L ≤ (OMA.S_mo_252142.coordinateSum s).ker)
    (hr : Module.finrank ℤ L ≤ 3) :
    (OMA.S_mo_252142.specialWeights L).card ≤ 128 := by
  classical
  have hsum (x : L) : ∑ i, (x : Fin s → ℤ) i = 0 := by
    have hx := LinearMap.mem_ker.mp (hL x.property)
    simpa [OMA.S_mo_252142.coordinateSum, LinearMap.sum_apply] using hx
  obtain ⟨hfin, hcard⟩ := lattice_bound L hr hsum
  have hsub : ↑(OMA.S_mo_252142.specialWeights L) ⊆ weights L := by
    intro k hk
    obtain ⟨x, ⟨hx, y, hy, _, hneg, hpos⟩, rfl⟩ :=
      (Finset.mem_filter.mp hk).2
    refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_, ?_⟩
    · intro i
      change AllowedInt (x i) (y i)
      rcases lt_trichotomy (x i) 0 with h | h | h
      · exact Or.inr (Or.inr ⟨h.le, (hneg i (Or.inl h)).symm⟩)
      · refine Or.inr (Or.inl ⟨h, ?_⟩)
        by_contra! hyneg
        have heq := hneg i (Or.inr hyneg)
        omega
      · exact Or.inl ⟨h.le, hpos i h⟩
    · change hammingNorm x = ({i | x i ≠ 0} : Set (Fin s)).ncard
      simpa [hammingNorm] using
        (Set.ncard_coe_finset (Finset.univ.filter (fun i => x i ≠ 0))).symm
  simpa using (Set.ncard_le_ncard hsub hfin).trans hcard

end SpecialLattice

#print axioms SpecialLattice.upstream_lattice_bound
