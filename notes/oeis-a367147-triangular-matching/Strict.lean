import OMAStatements.S_oeis_a367147

namespace OpenMath.A367147.Strict
open OMA.S_oeis_a367147

/-- The squared displacement is an algebraic integer of the form A − B√3. -/
theorem cost_formula (m n a b : ℤ) :
    cost (m,n) (a,b) =
      ((m^2 + m*n + n^2 + a^2 + a*b + b^2 : ℤ) : ℝ) -
      Real.sqrt 3 * ((m*a + n*a + n*b : ℤ) : ℝ) := by
  unfold cost blue red
  push_cast
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

private theorem linear_form_ne_half (A B : ℤ) :
    (A : ℝ) - Real.sqrt 3 * B ≠ 1/2 := by
  intro h
  by_cases zero : B=0
  · subst B
    have hr : 2 * (A : ℝ) = 1 := by linarith
    have hi : 2 * A = 1 := by exact_mod_cast hr
    omega
  · have irr : Irrational (Real.sqrt 3) := by simpa using Nat.prime_three.irrational_sqrt
    apply irr.ne_rational (2*A-1) (2*B)
    push_cast
    apply (eq_div_iff (by exact_mod_cast (show 2*B≠0 by omega) : (2:ℝ)*(B:ℝ)≠0)).2
    linarith

theorem cost_ne_half (p q : Index) : cost p q ≠ 1/2 := by
  obtain ⟨m,n⟩ := p
  obtain ⟨a,b⟩ := q
  rw [cost_formula]
  apply linear_form_ne_half

/-- Every single edge in a matching with the closed bound satisfies it strictly. -/
theorem strict_edges (f : Index ≃ Index) (bound : ∀ p, cost p (f p) ≤ (1:ℝ)/2) :
    ∀ p, cost p (f p) < (1:ℝ)/2 :=
  fun p => lt_of_le_of_ne (bound p) (cost_ne_half _ _)

#print axioms strict_edges
end OpenMath.A367147.Strict
