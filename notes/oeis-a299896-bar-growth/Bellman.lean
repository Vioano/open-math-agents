import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! A certificate for graph distances on an arbitrary simple graph, including an infinite
periodic cover. A natural-valued potential is 1-Lipschitz along edges and admits a
descending edge at every vertex other than the root. -/

namespace OpenMath.A299896

variable {V : Type*} {G : SimpleGraph V} {root : V} {D : V → ℕ}

private theorem le_walk_length_add (edge : ∀ {u v}, G.Adj u v → D u ≤ D v + 1)
    {x y : V} (p : G.Walk x y) : D x ≤ p.length + D y := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have h' := edge h
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- The predecessor witnesses yield a finite walk to the root of exactly the certified
length. Thus reachability need not be assumed for the graph. -/
theorem exists_walk_to_root_of_descent (zero : D root = 0)
    (predecessor : ∀ x, x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) :
    ∃ p : G.Walk x root, p.length = D x := by
  suffices descend : ∀ n x, D x = n → ∃ p : G.Walk x root, p.length = n by
    exact descend (D x) x rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    by_cases h : x = root
    · subst x
      exact ⟨.nil, rfl⟩
    · obtain ⟨y, _, hy⟩ := predecessor x h
      omega
  | succ n ih =>
    intro x hx
    have h : x ≠ root := fun he => by subst x; omega
    obtain ⟨y, hxy, hy⟩ := predecessor x h
    obtain ⟨p, hp⟩ := ih y (by omega)
    exact ⟨.cons hxy p, by simp [hp]⟩

/-- A finite-valued Bellman potential with zero at the root equals the extended graph
distance. Descent implies strict positivity away from the root. -/
theorem edist_eq_of_bellman (zero : D root = 0)
    (edge : ∀ {u v}, G.Adj u v → D u ≤ D v + 1)
    (predecessor : ∀ x, x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) :
    G.edist root x = D x := by
  obtain ⟨p, hp⟩ := exists_walk_to_root_of_descent zero predecessor x
  have reachable : G.Reachable x root := ⟨p⟩
  obtain ⟨q, hq⟩ := reachable.exists_walk_length_eq_dist
  have upper := SimpleGraph.dist_le p
  have lower := le_walk_length_add edge q
  have exactDistance : G.dist x root = D x := by omega
  rw [SimpleGraph.edist_comm, ← reachable.coe_dist_eq_edist, exactDistance]

/-- Natural-number version of the same certificate. -/
theorem dist_eq_of_bellman (zero : D root = 0)
    (edge : ∀ {u v}, G.Adj u v → D u ≤ D v + 1)
    (predecessor : ∀ x, x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) :
    G.dist root x = D x := by
  simp [SimpleGraph.dist, edist_eq_of_bellman zero edge predecessor x]

/-- The two local graph checks needed at a vertex. -/
def BellmanAt (G : SimpleGraph V) (root : V) (D : V → ℕ) (x : V) : Prop :=
  (∀ y, G.Adj x y → D x ≤ D y + 1) ∧
    (x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1)

/-- It is enough to check a core if every vertex outside can be shifted to lower
rank with the same additive cost on that vertex and every neighbor. The shift is
a permutation so the neighbor giving equality can be pulled back. This is the
general step used when subtracting a ray of the periodic fan. -/
theorem edist_eq_of_bellman_core (core : V → Prop) (rank : V → ℕ)
    (zero : D root = 0) (checked : ∀ x, core x → BellmanAt G root D x)
    (reduce : ∀ x, ¬ core x → ∃ (shift : V ≃ V) (k : ℕ),
      rank (shift x) < rank x ∧ shift x ≠ root ∧
      D x = D (shift x) + k ∧
      (∀ y, G.Adj x y ↔ G.Adj (shift x) (shift y)) ∧
      (∀ y, G.Adj x y → D y = D (shift y) + k)) (x : V) :
    G.edist root x = D x := by
  have every : ∀ v, BellmanAt G root D v := by
    intro v
    induction v using (measure rank).wf.induction with
    | h v ih =>
      by_cases hcore : core v
      · exact checked v hcore
      obtain ⟨shift, k, hlt, hnr, hv, hadj, hcost⟩ := reduce v hcore
      obtain ⟨hedge, hdown⟩ := ih (shift v) hlt
      constructor
      · intro w hw
        have h1 := hedge (shift w) ((hadj w).mp hw)
        have h2 := hcost w hw
        omega
      · intro _
        obtain ⟨w, hw, heq⟩ := hdown hnr
        have he : G.Adj v (shift.symm w) := (hadj _).mpr (by simpa using hw)
        refine ⟨shift.symm w, he, ?_⟩
        have hc := hcost _ he
        rw [shift.apply_symm_apply] at hc
        omega
  exact edist_eq_of_bellman zero (fun {u v} h => (every u).1 v h)
    (fun v => (every v).2) x

end OpenMath.A299896
