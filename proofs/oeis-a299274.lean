import OMAStatements.S_oeis_a299274
import Mathlib


/-! The integer tables describe the published Systre hal net.
The argument certifies distances on every vertex with local Bellman checks
and sums the layers with finite cone parametrizations. Source: OEIS A299274. -/

/-! Clipping rational cone coordinates on a periodic lattice. Each chart is
given by extended dual rows: rows of rays outside the cone are identically zero.
The data below require just coverage, consistency on overlaps, and the dual
basis identities on individual rays. -/

namespace OpenMath.A299896

variable {I C P S : Type*} [Fintype I] [DecidableEq I] [AddCommGroup P]

structure ConeRows (I C P : Type*) [Fintype I] [DecidableEq I] [AddCommGroup P] where
  ray : I → P
  active : C → Finset I
  row : C → I → P →+ ℚ
  inactive : ∀ c i, i ∉ active c → row c i = 0
  dual : ∀ c i, i ∈ active c → ∀ j, row c j (ray i) = if i = j then 1 else 0
  chart : P → C
  covers : ∀ p i, 0 ≤ row (chart p) i p

structure RationalFan (I C P : Type*) [Fintype I] [DecidableEq I] [AddCommGroup P]
    extends ConeRows I C P where
  agree : ∀ c d p, (∀ i, 0 ≤ row c i p) → (∀ i, 0 ≤ row d i p) →
    ∀ i, row c i p = row d i p

namespace ConeRows

variable (F : ConeRows I C P)

/- A matrix inverse identity. It suffices to prove this identity on a basis of
the lattice, since both sides are additive. -/
def RowExpansion : Prop := ∀ c d i p, F.row d i p =
  ∑ j ∈ F.active c, F.row c j p * F.row d i (F.ray j)

abbrev Lattice3 := ℤ × ℤ × ℤ

/- Test vectors for the integer displacement coordinates. -/
def axis : Fin 3 → Lattice3 := ![(1,0,0), (0,1,0), (0,0,1)]

private theorem lattice3_ext {f g : Lattice3 →+ ℚ}
    (h : ∀ j, f (axis j) = g (axis j)) (p : Lattice3) : f p = g p := by
  obtain ⟨x,y,z⟩ := p
  have he : (x,y,z) = x • axis 0 + y • axis 1 + z • axis 2 := by
    ext <;> simp [axis]
  rw [he]
  simp only [map_add, map_zsmul, h]

/- For a three-dimensional lattice, the inverse-matrix assumption is itself
a finite computation on three test vectors. -/
theorem rowExpansion_of_axes (F : ConeRows I C Lattice3)
    (check : ∀ c d i a, F.row d i (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * F.row d i (F.ray j)) :
    F.RowExpansion := by
  intro c d i p
  let r : Lattice3 →+ ℚ := ∑ j ∈ F.active c, F.row d i (F.ray j) • F.row c j
  have hr (q : Lattice3) : r q = ∑ j ∈ F.active c, F.row c j q * F.row d i (F.ray j) := by
    simp [r, mul_comm]
  exact (lattice3_ext (f := F.row d i) (g := r) (fun a => (check c d i a).trans (hr _).symm) p).trans
    (hr p)

/- The rationalized coordinate on the integer lattice. -/
def entry (k : Fin 3) (p : Lattice3) : ℚ := ![(p.1 : ℚ), (p.2.1 : ℚ), (p.2.2 : ℚ)] k

private theorem eval_on_axes (f : Lattice3 →+ ℚ) (p : Lattice3) :
    f p = ∑ k, entry k p * f (axis k) := by
  obtain ⟨x,y,z⟩ := p
  have he : (x,y,z) = x • axis 0 + y • axis 1 + z • axis 2 := by
    ext <;> simp [axis]
  conv_lhs => rw [he]
  simp only [map_add, map_zsmul]
  simp [Fin.sum_univ_three, entry, zsmul_eq_mul]

/- A single 3-by-3 inverse-matrix check per cone suffices for the expansion
of every other chart row. Thus no test over ordered pairs of cones is needed
for the expansion identity. -/
theorem rowExpansion_of_inverse (F : ConeRows I C Lattice3)
    (check : ∀ c a k, entry k (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) :
    F.RowExpansion := by
  apply F.rowExpansion_of_axes
  intro c d i a
  let f := F.row d i
  change f (axis a) = ∑ j ∈ F.active c, F.row c j (axis a) * f (F.ray j)
  calc
    f (axis a) = ∑ k, entry k (axis a) * f (axis k) := eval_on_axes f _
    _ = ∑ k, (∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) * f (axis k) := by
      simp_rw [← check c a]
    _ = ∑ j ∈ F.active c, F.row c j (axis a) * (∑ k, entry k (F.ray j) * f (axis k)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ j ∈ F.active c, F.row c j (axis a) * f (F.ray j) := by simp_rw [← eval_on_axes]

/- For each ordered pair of cones choose a single row which is above the first
coordinate form on its rays and below the second on its rays. All tests here
are on the finite list of generators. -/
def Sandwiches : Prop := ∀ c d i, ∃ k : C,
  (∀ j ∈ F.active c, F.row c i (F.ray j) ≤ F.row k i (F.ray j)) ∧
  (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ F.row d i (F.ray j))

/- A cone whose target row is identically zero supplies its own sandwiching
form. Only three active rays per source cone require certificate witnesses. -/
theorem sandwiches_of_active
    (check : ∀ c i, i ∈ F.active c → ∀ d, ∃ k : C,
      (∀ j ∈ F.active c, (if j = i then (1 : ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ (if j = i then (1 : ℚ) else 0))) :
    F.Sandwiches := by
  intro c d i
  by_cases hi : i ∈ F.active c
  · obtain ⟨k, hc, hd⟩ := check c i hi d
    exact ⟨k, fun j hj => (F.dual c j hj i) ▸ hc j hj,
      fun j hj => (F.dual d j hj i) ▸ hd j hj⟩
  · refine ⟨c, fun _ _ => le_rfl, ?_⟩
    intro j hj
    rw [F.inactive c i hi, F.dual d j hj i]
    split_ifs <;> norm_num

theorem compare_on_cone (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
    (hp : ∀ j, 0 ≤ F.row c j p)
    (hr : ∀ j ∈ F.active c, F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p := by
  rw [expand c d i p, expand c k i p]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hr j hj) (hp j)

/- The same intermediate linear form controls both endpoints, even across
nonadjacent charts. The variation proof requires no enumeration of the walls
crossed by the segment. -/
theorem sandwich_endpoints (expand : F.RowExpansion) (sand : F.Sandwiches)
    {c d : C} {p q : P} (hp : ∀ j, 0 ≤ F.row c j p) (hq : ∀ j, 0 ≤ F.row d j q)
    (i : I) : ∃ k : C, F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q := by
  obtain ⟨k, hc, hd⟩ := sand c d i
  exact ⟨k, F.compare_on_cone expand hp hc, F.compare_on_cone expand hq hd⟩

/- Applying the ordered-pair comparison in both directions at one endpoint
proves that the coefficient lives on the common face independently of chart. -/
def toFan (expand : F.RowExpansion) (sand : F.Sandwiches) : RationalFan I C P where
  toConeRows := F
  agree c d p hc hd i := by
    obtain ⟨_, a, b⟩ := F.sandwich_endpoints expand sand hc hd i
    obtain ⟨_, a', b'⟩ := F.sandwich_endpoints expand sand hd hc i
    exact le_antisymm (a.trans b) (a'.trans b')

/- A one-sided edge variation bound uses the corresponding one-sided bound on
each chart gradient. Swap the endpoints for the opposite inequality. -/
theorem edge_drop_le (expand : F.RowExpansion) (sand : F.Sandwiches)
    (p q : P) (i : I) (δ : ℚ) (grad : ∀ k, F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ := by
  obtain ⟨k, a, b⟩ := F.sandwich_endpoints expand sand (F.covers p) (F.covers q) i
  have hk := grad k
  rw [map_sub] at hk
  linarith

end ConeRows

namespace RationalFan

variable (F : RationalFan I C P)

def coord (p : P) (i : I) : ℚ := F.row (F.chart p) i p

theorem coord_eq_row {c : C} {p : P} (hin : ∀ j, 0 ≤ F.row c j p) (i : I) :
    F.coord p i = F.row c i p := F.agree _ _ p (F.covers p) hin i

@[simp] theorem coord_zero (i : I) : F.coord 0 i = 0 := by simp [coord]

/- Subtracting one copy of an active ray leaves the translated point in the
same cone. Only that ray's rational coordinate changes, even when the
implementation chooses a different chart on a common wall. -/
theorem coord_sub_ray {p : P} {i : I} (h : 1 ≤ F.coord p i) (j : I) :
    F.coord (p - F.ray i) j = F.coord p j - (if i = j then 1 else 0) := by
  let c := F.chart p
  have pos : 0 < F.row c i p := by change 0 < F.coord p i; linarith
  have mem : i ∈ F.active c := by
    by_contra hi
    rw [F.inactive c i hi] at pos
    simp at pos
  have ex (k : I) : F.row c k (p - F.ray i) =
      F.coord p k - (if i = k then 1 else 0) := by
    rw [map_sub, F.dual c i mem]; rfl
  apply (F.coord_eq_row (c := c) ?_ j).trans (ex j)
  intro k
  rw [ex]
  split_ifs with hk
  · subst k; linarith
  · simpa [coord] using F.covers p k

/- Number of copies removed from this coordinate to reach the anchor. -/
def excess (K : ℕ) (p : P) (i : I) : ℕ := ⌈F.coord p i⌉₊ - K

def anchor (K : ℕ) (p : P) : P := p - ∑ i, F.excess K p i • F.ray i

def value (K : ℕ) (cost : I → ℕ) (base : S → P → ℕ) (s : S) (p : P) : ℕ :=
  base s (F.anchor K p) + ∑ i, F.excess K p i * cost i

def rank (p : P) : ℕ := ∑ i, ⌈F.coord p i⌉₊

private theorem succ_ceil {p : P} {i : I} (h : 1 ≤ F.coord p i)
    (j : I) : ⌈F.coord p j⌉₊ = ⌈F.coord (p - F.ray i) j⌉₊ + (if i = j then 1 else 0) := by
  rw [F.coord_sub_ray h]
  split_ifs with hj
  · subst j
    have hc : 0 < ⌈F.coord p i⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
    rw [Nat.ceil_sub_one]; omega
  · simp

theorem excess_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i)
    (j : I) : F.excess K p j = F.excess K (p - F.ray i) j + (if i = j then 1 else 0) := by
  have h' := F.succ_ceil h₁ j
  unfold excess
  split_ifs at * with hj
  · subst j
    have hc : K < ⌈F.coord p i⌉₊ := Nat.lt_ceil.mpr (by linarith)
    omega
  · omega

theorem anchor_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i) :
    F.anchor K (p - F.ray i) = F.anchor K p := by
  unfold anchor
  conv_rhs => enter [2, 2, j]; rw [F.excess_sub_ray h₁ h j, add_nsmul]
  rw [Finset.sum_add_distrib]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  abel

theorem value_sub_ray {K : ℕ} (cost : I → ℕ) (base : S → P → ℕ) (s : S)
    {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i) :
    F.value K cost base s p = F.value K cost base s (p - F.ray i) + cost i := by
  unfold value
  rw [F.anchor_sub_ray h₁ h]
  conv_lhs => enter [2, 2, j]; rw [F.excess_sub_ray h₁ h j, add_mul]
  rw [Finset.sum_add_distrib]
  simp [ite_mul, add_assoc]

theorem rank_sub_ray {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) :
    F.rank (p - F.ray i) < F.rank p := by
  unfold rank
  conv_rhs => enter [2, j]; rw [F.succ_ceil h₁ j]
  rw [Finset.sum_add_distrib]
  simp

/- The finite region of a chartwise certificate. -/
def core (K : ℕ) (δ : I → ℚ) (p : P) : Prop :=
  ∀ i, F.coord p i ≤ K + (1 : ℚ) + δ i

/- With clipping threshold K ≥ 1, taking L = K already leaves a full copy
of the common ray, and the natural ceiling drops by exactly one. -/
def coreAt (L : ℕ) (δ : I → ℚ) (p : P) : Prop :=
  ∀ i, F.coord p i ≤ (L : ℚ) + δ i

/- Translation on cells carries every label along unchanged. -/
def shift (v : P) : S × P ≃ S × P where
  toFun x := (x.1, x.2 - v)
  invFun x := (x.1, x.2 + v)
  left_inv x := by simp
  right_inv x := by simp

/- Any graph defined by a periodic edge table is invariant under the cell
translation used in the induction, including the symmetric closure of its edge
relation and the condition excluding a self-loop. -/
theorem periodic_fromRel (R : S → S → P → Prop) (x y : S × P) (v : P) :
    (SimpleGraph.fromRel fun a b : S × P => R a.1 b.1 (b.2 - a.2)).Adj x y ↔
    (SimpleGraph.fromRel fun a b : S × P => R a.1 b.1 (b.2 - a.2)).Adj
      (shift v x) (shift v y) := by
  simp only [SimpleGraph.fromRel_adj]
  change _ ↔ _ ∧ (R x.1 y.1 (y.2 - v - (x.2 - v)) ∨ R y.1 x.1 (x.2 - v - (y.2 - v)))
  have cancel (a b : P) : a - v - (b - v) = a - b := by abel
  have neq : (shift v x ≠ shift v y) ↔ x ≠ y := not_congr (shift v).injective.eq_iff
  rw [cancel, cancel, neq]

/- Outside the core, choosing one large coordinate yields the complete
reduction hypothesis of the Bellman theorem. A single translation works for
every neighbor and every label, including when their containing cones differ.
Only finite chart-gradient inequalities are needed for the variation bound
via `ConeRows.edge_drop_le`. -/
theorem reduce_outside_coreAt (G : SimpleGraph (S × P)) (s₀ : S) (K L : ℕ) (hK : K ≤ L) (hL : 1 ≤ L)
    (δ : I → ℚ) (hδ : ∀ i, 0 ≤ δ i) (cost : I → ℕ) (base : S → P → ℕ)
    (periodic : ∀ x y : S × P, ∀ v : P, G.Adj x y ↔ G.Adj (shift v x) (shift v y))
    (variation : ∀ x y : S × P, G.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ δ i)
    (x : S × P) (outside : ¬ F.coreAt L δ x.2) :
    ∃ (T : S × P ≃ S × P) (k : ℕ),
      F.rank (T x).2 < F.rank x.2 ∧ T x ≠ (s₀, 0) ∧
      F.value K cost base x.1 x.2 = F.value K cost base (T x).1 (T x).2 + k ∧
      (∀ y, G.Adj x y ↔ G.Adj (T x) (T y)) ∧
      (∀ y, G.Adj x y →
        F.value K cost base y.1 y.2 = F.value K cost base (T y).1 (T y).2 + k) := by
  unfold coreAt at outside
  push Not at outside
  obtain ⟨i, hi⟩ := outside
  have hK' : (K : ℚ) ≤ L := by exact_mod_cast hK
  have hL' : (1 : ℚ) ≤ L := by exact_mod_cast hL
  have hlarge : (L : ℚ) < F.coord x.2 i := by have := hδ i; linarith
  have h₁ : 1 ≤ F.coord x.2 i := hL'.trans hlarge.le
  refine ⟨shift (F.ray i), cost i, F.rank_sub_ray h₁, ?_,
    F.value_sub_ray cost base x.1 h₁ (hK'.trans_lt hlarge), fun y => periodic x y (F.ray i), ?_⟩
  · intro hr
    have hz : x.2 - F.ray i = 0 := congrArg Prod.snd hr
    have hc := F.coord_sub_ray h₁ i
    rw [hz, F.coord_zero] at hc
    simp only [if_true] at hc
    linarith
  · intro y adj
    have hy : (L : ℚ) < F.coord y.2 i := by have := variation x y adj i; linarith
    exact F.value_sub_ray cost base y.1 (hL'.trans hy.le) (hK'.trans_lt hy)

theorem reduce_outside_core (G : SimpleGraph (S × P)) (s₀ : S) (K : ℕ)
    (δ : I → ℚ) (hδ : ∀ i, 0 ≤ δ i) (cost : I → ℕ) (base : S → P → ℕ)
    (periodic : ∀ x y : S × P, ∀ v : P, G.Adj x y ↔ G.Adj (shift v x) (shift v y))
    (variation : ∀ x y : S × P, G.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ δ i)
    (x : S × P) (outside : ¬ F.core K δ x.2) :
    ∃ (T : S × P ≃ S × P) (k : ℕ),
      F.rank (T x).2 < F.rank x.2 ∧ T x ≠ (s₀, 0) ∧
      F.value K cost base x.1 x.2 = F.value K cost base (T x).1 (T x).2 + k ∧
      (∀ y, G.Adj x y ↔ G.Adj (T x) (T y)) ∧
      (∀ y, G.Adj x y →
        F.value K cost base y.1 y.2 = F.value K cost base (T y).1 (T y).2 + k) := by
  apply F.reduce_outside_coreAt G s₀ K (K+1) (by omega) (by omega) δ hδ cost base periodic variation x
  simpa only [coreAt, core, Nat.cast_add, Nat.cast_one] using outside

end RationalFan

end OpenMath.A299896

/-! Counting vertices by distance in a finite collection of charts with free
nonnegative integer coordinates. A coordinate of cost `d` contributes `d*k`
to the graph distance when its value is `k`. -/
namespace OpenMath.A299896.ChartCount

/- Increment of the distance along the free directions of a chart. -/
def weight (ds : List ℕ) (k : Fin ds.length → ℕ) : ℕ :=
  ∑ i, ds.get i * k i

/- Number of lattice points contributed by one chart to the sphere of radius `n`. -/
noncomputable def shell (ds : List ℕ) (base n : ℕ) : ℕ :=
  Nat.card {k : Fin ds.length → ℕ // base + weight ds k = n}

/- Positive costs bound every coordinate in the sphere by its radius. -/
theorem finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    Finite {k : Fin ds.length → ℕ // base + weight ds k = n} := by
  let f : {k : Fin ds.length → ℕ // base + weight ds k = n} → (Fin ds.length → Fin (n+1)) :=
    fun k i => ⟨k.val i, by
      have hle := Nat.le_mul_of_pos_left (k.val i) (hpos _ (ds.get_mem i))
      have hweight : ds.get i * k.val i ≤ weight ds k.val :=
        Finset.single_le_sum (f := fun j => ds.get j * k.val j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hk := k.property
      omega⟩
  apply Finite.of_injective f
  intro x y eq
  apply Subtype.ext
  funext i
  exact congrArg (fun q : Fin (n+1) => q.val) (congrFun eq i)

variable {A V : Type*} (ds : A → List ℕ) (base : A → ℕ)

private def sigmaFiber {α : Type*} (B : α → Type*) (P : ∀ a, B a → Prop) :
    {y : Σ a, B a // P y.1 y.2} ≃ Σ a, {b : B a // P a b} where
  toFun y := ⟨y.val.1, ⟨y.val.2, y.property⟩⟩
  invFun y := ⟨⟨y.1, y.2.val⟩, y.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/- Restricting a chart bijection to a sphere gives the disjoint union of
the lattice-point fibers of its charts. -/
def sphereEquiv (e : V ≃ Σ a, (Fin (ds a).length → ℕ)) (distance : V → ℕ)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V // distance x = n} ≃
      Σ a, {k : Fin (ds a).length → ℕ // base a + weight (ds a) k = n} :=
  (e.subtypeEquiv (q := fun y => base y.1 + weight (ds y.1) y.2 = n)
    (fun x => by rw [h x])).trans
    (sigmaFiber (fun a => Fin (ds a).length → ℕ) (fun a k => base a + weight (ds a) k = n))

/- Sphere counts are the sum of the independent chart counts, including a
zero-dimensional chart when its unique point is at the specified distance. -/
theorem ncard_sphere [Fintype A] (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (distance : V → ℕ) (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V | distance x = n}.ncard = ∑ a, shell (ds a) (base a) n := by
  let _ : ∀ a, Finite {k : Fin (ds a).length → ℕ // base a + weight (ds a) k = n} :=
    fun a => finiteShell _ _ _ (hpos a)
  change Nat.card {x : V // distance x = n} = _
  exact (Nat.card_congr (sphereEquiv ds base e distance h n)).trans Nat.card_sigma

/- Version for the extended graph distance used in the upstream statement. -/
theorem ncard_edist [Fintype A] (G : SimpleGraph V) (root : V)
    (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, G.edist root x = ↑(base (e x).1 + weight (ds (e x).1) (e x).2)) (n : ℕ) :
    {x : V | G.edist root x = ↑n}.ncard = ∑ a, shell (ds a) (base a) n := by
  convert ncard_sphere ds base e (fun x => base (e x).1 + weight (ds (e x).1) (e x).2)
    hpos (fun _ => rfl) n using 1
  congr 1
  ext x
  change G.edist root x = ↑n ↔ _
  rw [h]
  exact ENat.natCast_inj

/- Collect a sum over anchors by a finite bin index. Its multiplicity is the
number of anchors having that index. -/
theorem sum_by_class {B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label : A → B) (f : B → ℕ) :
    ∑ a, f (label a) =
      ∑ b, (Finset.univ.filter (fun a => label a = b)).card * f b := by
  rw [← Finset.sum_fiberwise Finset.univ label (fun a => f (label a))]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ _a ∈ Finset.univ.filter (fun a => label a = b), f b := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := by simp

end OpenMath.A299896.ChartCount

/-! Clipping the rational coordinates at two gives a bijection with an anchor
and an independent nonnegative integer for each anchor coordinate above one. -/
namespace OpenMath.A299896.RationalFan

variable {I C P S : Type*} [Fintype I] [DecidableEq I] [AddCommGroup P]
variable (F : RationalFan I C P)

abbrev AnchorCell := {p : P // ∀ i, F.coord p i ≤ 2}

abbrev Free (a : F.AnchorCell) := {i : I // 1 < F.coord a.val i}

private theorem clip (x : ℚ) (hn : 0 ≤ x) :
    0 ≤ x - (↑(⌈x⌉₊ - 2) : ℚ) ∧ x - (↑(⌈x⌉₊ - 2) : ℚ) ≤ 2 ∧
      (0 < ⌈x⌉₊ - 2 → 1 < x - (↑(⌈x⌉₊ - 2) : ℚ)) := by
  have lo := Nat.le_ceil x
  have hi := Nat.ceil_lt_add_one hn
  by_cases h : ⌈x⌉₊ ≤ 2
  · have hx : x ≤ 2 := by exact_mod_cast Nat.ceil_le.mp h
    simp [Nat.sub_eq_zero_of_le h, hn, hx]
  · rw [Nat.cast_sub (by omega : 2 ≤ ⌈x⌉₊)]
    push_cast
    constructor
    · linarith
    constructor
    · linarith
    · intro _
      linarith

private theorem active_of_pos {p : P} {i : I} (hp : 0 < F.coord p i) : i ∈ F.active (F.chart p) := by
  by_contra hh
  rw [coord, F.inactive _ _ hh] at hp
  simp at hp

private theorem row_steps (c : C) (steps : I → ℕ) (valid : ∀ i, steps i ≠ 0 → i ∈ F.active c)
    (j : I) : F.row c j (∑ i, steps i • F.ray i) = (steps j : ℚ) := by
  rw [map_sum]
  have each (i : I) : F.row c j (steps i • F.ray i) = if i=j then (steps i : ℚ) else 0 := by
    by_cases hz : steps i=0
    · simp [hz]
    · simp only [map_nsmul, F.dual c i (valid i hz) j]
      split_ifs <;> simp
  simp_rw [each]
  simp

theorem coord_anchor_two (p : P) (i : I) :
    F.coord (F.anchor 2 p) i = F.coord p i - ↑(F.excess 2 p i) := by
  have ok (j : I) (hj : F.excess 2 p j ≠ 0) : j ∈ F.active (F.chart p) := by
    apply F.active_of_pos
    have hs : 0 < ⌈F.coord p j⌉₊ := by unfold excess at hj; omega
    exact Nat.ceil_pos.mp hs
  have hrow (j : I) : F.row (F.chart p) j (F.anchor 2 p) =
      F.coord p j - ↑(F.excess 2 p j) := by
    rw [anchor, map_sub, F.row_steps _ _ ok]; rfl
  refine (F.coord_eq_row (c := F.chart p) ?_ i).trans (hrow i)
  intro j
  rw [hrow]
  exact (clip _ (F.covers p j)).1

def cell (p : P) : F.AnchorCell :=
  ⟨F.anchor 2 p, fun i => by rw [F.coord_anchor_two]; exact (clip _ (F.covers p i)).2.1⟩

theorem excess_free {p : P} {i : I} (hi : F.excess 2 p i ≠ 0) : 1 < F.coord (F.cell p).val i := by
  change 1 < F.coord (F.anchor 2 p) i
  rw [F.coord_anchor_two]
  exact (clip _ (F.covers p i)).2.2 (Nat.pos_of_ne_zero hi)

noncomputable def spread (a : F.AnchorCell) (k : F.Free a → ℕ) (i : I) : ℕ :=
  if h : 1 < F.coord a.val i then k ⟨i,h⟩ else 0

noncomputable def lift (a : F.AnchorCell) (k : F.Free a → ℕ) : P :=
  a.val + ∑ i, F.spread a k i • F.ray i

theorem coord_lift (a : F.AnchorCell) (k : F.Free a → ℕ) (i : I) :
    F.coord (F.lift a k) i = F.coord a.val i + ↑(F.spread a k i) := by
  have ok (j : I) (hj : F.spread a k j ≠ 0) : j ∈ F.active (F.chart a.val) := by
    unfold spread at hj
    split at hj <;> rename_i hh
    · apply F.active_of_pos; linarith
    · contradiction
  have hrow (j : I) : F.row (F.chart a.val) j (F.lift a k) =
      F.coord a.val j + ↑(F.spread a k j) := by
    rw [lift, map_add, F.row_steps _ _ ok]; rfl
  refine (F.coord_eq_row (c := F.chart a.val) ?_ i).trans (hrow i)
  intro j
  rw [hrow]
  exact add_nonneg (F.covers a.val j) (Nat.cast_nonneg _)

theorem excess_lift (a : F.AnchorCell) (k : F.Free a → ℕ) (i : I) :
    F.excess 2 (F.lift a k) i = F.spread a k i := by
  have nonneg : 0 ≤ F.coord a.val i := F.covers a.val i
  rw [excess, F.coord_lift, Nat.ceil_add_natCast nonneg]
  have hi : ⌈F.coord a.val i⌉₊ ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast a.property i)
  by_cases hf : 1 < F.coord a.val i
  · have hb : 1 < ⌈F.coord a.val i⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hf)
    omega
  · simp [spread, hf, Nat.sub_eq_zero_of_le hi]

theorem cell_lift (a : F.AnchorCell) (k : F.Free a → ℕ) : F.cell (F.lift a k) = a := by
  apply Subtype.ext
  change F.lift a k - ∑ i, F.excess 2 (F.lift a k) i • F.ray i = _
  simp_rw [F.excess_lift]
  simp [lift]

private theorem congr_free_val {a b : F.AnchorCell} (e : a = b) {i : F.Free a} {j : F.Free b}
    (h : HEq i j) : i.val = j.val := by
  subst b
  exact congrArg Subtype.val (eq_of_heq h)

noncomputable def chartEquiv : P ≃ Σ a : F.AnchorCell, (F.Free a → ℕ) where
  toFun p := ⟨F.cell p, fun i => F.excess 2 p i.val⟩
  invFun y := F.lift y.1 y.2
  left_inv p := by
    change F.anchor 2 p + ∑ i, F.spread (F.cell p) _ i • F.ray i = p
    have hs (i : I) : F.spread (F.cell p) (fun j => F.excess 2 p j.val) i = F.excess 2 p i := by
      by_cases h : 1 < F.coord (F.cell p).val i
      · simp [spread,h]
      · have hz : F.excess 2 p i = 0 := by by_contra hh; exact h (F.excess_free hh)
        simp [spread,h,hz]
    simp_rw [hs]
    simp [anchor]
  right_inv := by
    rintro ⟨a,k⟩
    have he := F.cell_lift a k
    apply Sigma.ext he
    apply Function.hfunext
    · exact congrArg (fun b => F.Free b) he
    · intro i j hij
      have hv : i.val = j.val := F.congr_free_val he hij
      apply heq_of_eq
      change F.excess 2 (F.lift a k) i.val = k j
      rw [hv, F.excess_lift]
      rw [spread, dif_pos j.property]

private def packLabel {A B : Type*} (f : A → Type*) :
    B × (Σ a, f a) ≃ Σ ab : B × A, f ab.2 where
  toFun x := ⟨(x.1,x.2.1),x.2.2⟩
  invFun x := (x.1.1,⟨x.1.2,x.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def labeled (ds : S × F.AnchorCell → List ℕ)
    (axes : ∀ a, Fin (ds a).length ≃ F.Free a.2) :
    S × P ≃ Σ a, (Fin (ds a).length → ℕ) :=
  ((Equiv.refl S).prodCongr F.chartEquiv).trans <|
    (packLabel (fun a : F.AnchorCell => F.Free a → ℕ)).trans <|
      Equiv.sigmaCongrRight (fun a => (axes a).symm.arrowCongr (Equiv.refl ℕ))

theorem value_eq_weight (cost : I → ℕ) (base : S → P → ℕ)
    (ds : S × F.AnchorCell → List ℕ) (axes : ∀ a, Fin (ds a).length ≃ F.Free a.2)
    (hcost : ∀ a j, cost (axes a j).val = (ds a).get j) (x : S × P) :
    F.value 2 cost base x.1 x.2 =
      base (F.labeled ds axes x).1.1 (F.labeled ds axes x).1.2.val +
      ChartCount.weight (ds (F.labeled ds axes x).1) (F.labeled ds axes x).2 := by
  let a : S × F.AnchorCell := (x.1, F.cell x.2)
  let f : I → ℕ := fun i => F.excess 2 x.2 i * cost i
  let p : I → Prop := fun i => 1 < F.coord (F.cell x.2).val i
  classical
  have hs : ∑ i, f i = ∑ i ∈ Finset.univ.filter p, f i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hh : F.excess 2 x.2 i = 0 := by
      by_contra bad
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,F.excess_free bad⟩)
    simp [f,hh]
  have hf : ∑ i ∈ Finset.univ.filter p, f i = ∑ i : F.Free a.2, f i.val :=
    Finset.sum_subtype _ (by intro i; simp [p, a]) f
  change _ + ∑ i, f i = _ + ∑ j : Fin (ds a).length, (ds a).get j * F.excess 2 x.2 (axes a j).val
  congr 1
  rw [hs,hf,←(axes a).sum_comp (fun j => f j.val)]
  exact Finset.sum_congr rfl fun j _ => by simp [f,hcost,mul_comm]

end OpenMath.A299896.RationalFan

/-! Integer fan data for the hal net. Each dual row
is scaled by twelve. Each support vector certifies coverage of its cone together
with the three cones across its facets. -/

namespace OpenMath.A299274.HalData

abbrev Vec := ℤ × ℤ × ℤ
abbrev Three (α : Type) := α × α × α

def pick {α : Type} (data : Three α) (j : Fin 3) : α :=
  if j.val = 0 then data.1 else if j.val = 1 then data.2.1 else data.2.2

def dot (a b : Vec) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

structure RayEntry where
  vector : Vec
  cost : ℕ
  delta : ℕ
  deriving Inhabited

structure ConeEntry where
  rays : Three (Fin 54)
  rows : Three Vec
  support : Vec
  -- Adjacent cone and positive rational scale across each facet.
  facets : Three (Fin 104 × ℕ × ℕ)
  deriving Inhabited

def rayTable : Array RayEntry := #[
  ⟨(-3, -1, 1), 18, 1⟩,
  ⟨(-3, -1, 3), 18, 1⟩,
  ⟨(-3, 1, -1), 18, 1⟩,
  ⟨(-3, 1, 3), 18, 1⟩,
  ⟨(-3, 3, -1), 18, 1⟩,
  ⟨(-3, 3, 1), 18, 1⟩,
  ⟨(-2, 0, 1), 10, 2⟩,
  ⟨(-2, 1, 0), 10, 2⟩,
  ⟨(-2, 1, 1), 10, 2⟩,
  ⟨(-1, -3, 1), 18, 1⟩,
  ⟨(-1, -3, 3), 18, 1⟩,
  ⟨(-1, -1, 0), 10, 2⟩,
  ⟨(-1, -1, 1), 8, 2⟩,
  ⟨(-1, -1, 2), 10, 1⟩,
  ⟨(-1, 0, -1), 10, 2⟩,
  ⟨(-1, 0, 2), 10, 2⟩,
  ⟨(-1, 1, -3), 18, 1⟩,
  ⟨(-1, 1, -1), 8, 2⟩,
  ⟨(-1, 1, 1), 8, 2⟩,
  ⟨(-1, 1, 3), 18, 1⟩,
  ⟨(-1, 2, -1), 10, 2⟩,
  ⟨(-1, 2, 0), 10, 2⟩,
  ⟨(-1, 3, -3), 18, 1⟩,
  ⟨(-1, 3, 1), 18, 1⟩,
  ⟨(0, -2, 1), 10, 2⟩,
  ⟨(0, -1, -1), 10, 1⟩,
  ⟨(0, -1, 2), 10, 2⟩,
  ⟨(0, 1, -2), 10, 2⟩,
  ⟨(0, 1, 1), 10, 1⟩,
  ⟨(0, 2, -1), 10, 2⟩,
  ⟨(1, -3, -1), 18, 1⟩,
  ⟨(1, -3, 3), 18, 1⟩,
  ⟨(1, -2, 0), 10, 2⟩,
  ⟨(1, -2, 1), 10, 1⟩,
  ⟨(1, -1, -3), 18, 1⟩,
  ⟨(1, -1, -1), 8, 2⟩,
  ⟨(1, -1, 1), 8, 2⟩,
  ⟨(1, -1, 3), 18, 1⟩,
  ⟨(1, 0, -2), 10, 2⟩,
  ⟨(1, 0, 1), 10, 2⟩,
  ⟨(1, 1, -2), 10, 2⟩,
  ⟨(1, 1, -1), 8, 2⟩,
  ⟨(1, 1, 0), 10, 2⟩,
  ⟨(1, 3, -3), 18, 1⟩,
  ⟨(1, 3, -1), 18, 1⟩,
  ⟨(2, -1, -1), 10, 2⟩,
  ⟨(2, -1, 0), 10, 1⟩,
  ⟨(2, 0, -1), 10, 2⟩,
  ⟨(3, -3, -1), 18, 1⟩,
  ⟨(3, -3, 1), 18, 1⟩,
  ⟨(3, -1, -3), 18, 1⟩,
  ⟨(3, -1, 1), 18, 1⟩,
  ⟨(3, 1, -3), 18, 1⟩,
  ⟨(3, 1, -1), 18, 1⟩]

def coneTable : Array ConeEntry := #[
  ⟨(29, 20, 21), ((12, 6, 0), (-12, -6, -12), (0, 6, 12)), (0, 6004800, 0), ((12, 596000, 3), (103, 596000, 3), (6, 596000, 3))⟩,
  ⟨(40, 38, 27), ((12, 12, 6), (0, -12, -6), (-12, 0, -6)), (0, 0, -6004800), ((66, 596000, 3), (15, 596000, 3), (23, 596000, 3))⟩,
  ⟨(13, 26, 15), ((-12, -12, -6), (12, 0, 6), (0, 12, 6)), (19200, 19200, 6014400), ((59, 594394, 3), (76, 600800, 3), (80, 600800, 3))⟩,
  ⟨(28, 39, 42), ((-6, 6, 6), (6, -6, 6), (6, 6, -6)), (6014400, 5995200, 5995200), ((90, 198128, 1), (99, 199200, 1), (95, 600800, 3))⟩,
  ⟨(50, 45, 48), ((-6, -3, -9), (24, 18, 18), (-6, -9, -3)), (2419200, -3580800, -3590400), ((38, 396800, 1), (5, 1600, 1), (27, 396800, 1))⟩,
  ⟨(50, 48, 35), ((6, 6, 0), (6, 0, 6), (-24, -18, -18)), (2380800, -3609600, -3619200), ((47, 398400, 1), (45, 396800, 1), (4, 1600, 1))⟩,
  ⟨(22, 20, 29), ((0, -4, -8), (-12, 4, 8), (12, 8, 4)), (0, 4812800, -2384000), ((0, 298000, 1), (7, 800, 1), (8, 298000, 1))⟩,
  ⟨(22, 29, 43), ((-6, -2, -4), (0, 12, 12), (6, -2, -4)), (9600, 4809600, -2390400), ((100, 595200, 1), (14, 200800, 1), (6, 1600, 1))⟩,
  ⟨(4, 20, 22), ((-9, -6, -3), (18, 24, 18), (-3, -6, -9)), (-3576000, 2428800, -3576000), ((6, 1192000, 3), (9, 2400, 1), (12, 1192000, 3))⟩,
  ⟨(4, 22, 17), ((0, 6, 6), (6, 6, 0), (-18, -24, -18)), (-3619200, 2371200, -3619200), ((64, 395200, 1), (72, 395200, 1), (8, 2400, 1))⟩,
  ⟨(4, 8, 5), ((-4, -2, -6), (-12, -12, 0), (8, 10, 6)), (-4800040, 2399938, 9534), ((19, 597613, 1), (13, 200807, 1), (11, 1597, 1))⟩,
  ⟨(4, 7, 8), ((4, 8, 0), (-16, -20, -12), (4, 8, 12)), (-4812816, 2383968, -48), ((16, 595989, 2), (10, 1597, 2), (71, 297996, 1))⟩,
  ⟨(4, 21, 20), ((-8, -4, 0), (4, 8, 12), (8, 4, -12)), (-2384000, 4812800, 0), ((0, 298000, 1), (8, 298000, 1), (13, 1589, 2))⟩,
  ⟨(4, 5, 21), ((-4, -2, -6), (-4, -2, 6), (12, 12, 0)), (-2390356, 4809622, 9534), ((88, 1195211, 2), (12, 1589, 1), (10, 200807, 1))⟩,
  ⟨(40, 22, 43), ((0, -12, -12), (-6, -2, -4), (6, 10, 8)), (9600, 2400000, -4800000), ((7, 200800, 1), (25, 595200, 1), (15, 1600, 1))⟩,
  ⟨(40, 27, 22), ((12, 8, 4), (-12, -20, -16), (0, 8, 4)), (0, 2384000, -4812800), ((63, 298000, 1), (14, 800, 1), (1, 298000, 1))⟩,
  ⟨(6, 8, 7), ((-6, -12, 0), (6, 12, 12), (-6, 0, -12)), (-6004794, 12, -48), ((11, 198663, 1), (73, 595993, 3), (17, 599225, 3))⟩,
  ⟨(6, 3, 8), ((-8, -12, -4), (4, 0, 8), (-4, 12, -8)), (-4806344, 12, 2396852), ((20, 599189, 2), (16, 599225, 2), (18, 1, 1))⟩,
  ⟨(6, 1, 3), ((-12, 0, -12), (2, -6, 4), (2, 6, 4)), (-4806340, 0, 2396860), ((75, 199195, 1), (17, 2, 1), (53, 599215, 1))⟩,
  ⟨(18, 5, 8), ((12, 6, 18), (0, 6, -6), (-12, -12, 0)), (-2409588, 3595164, 3595212), ((10, 597613, 3), (20, 3, 1), (89, 401609, 2))⟩,
  ⟨(18, 8, 3), ((12, 18, 6), (-12, 0, -12), (0, -6, 6)), (-2409588, 3595146, 3595230), ((17, 599189, 3), (21, 200796, 1), (19, 3, 1))⟩,
  ⟨(18, 3, 15), ((12, 18, 6), (-12, -6, -6), (12, 0, 12)), (-36, 3595146, 6004782), ((76, 595991, 3), (22, 3, 1), (20, 200796, 1))⟩,
  ⟨(18, 15, 19), ((-12, 6, -6), (-12, -12, 0), (12, 6, 6)), (0, 3595164, 6004800), ((59, 599194, 3), (92, 199203, 1), (21, 3, 1))⟩,
  ⟨(52, 38, 40), ((8, 0, 4), (-4, -12, -8), (-8, 12, -4)), (2384000, 0, -4812800), ((1, 298000, 1), (25, 299200, 1), (24, 800, 1))⟩,
  ⟨(52, 50, 38), ((4, 6, 2), (4, -6, 2), (-12, 0, -12)), (2390400, -9600, -4809600), ((46, 597600, 1), (23, 1600, 1), (27, 200800, 1))⟩,
  ⟨(52, 40, 43), ((9, 3, 6), (-18, -18, -24), (3, 9, 6)), (3580800, 3590400, -2419200), ((14, 396800, 1), (26, 1600, 1), (23, 1196800, 3))⟩,
  ⟨(52, 43, 41), ((0, -6, -6), (-6, 0, -6), (18, 18, 24)), (3609600, 3619200, -2380800), ((101, 395200, 1), (30, 398400, 1), (25, 1600, 1))⟩,
  ⟨(52, 45, 50), ((4, 6, 2), (12, 0, 12), (-8, -6, -10)), (4800000, -9600, -2400000), ((4, 595200, 1), (24, 200800, 1), (28, 1600, 1))⟩,
  ⟨(52, 47, 45), ((-4, 0, -8), (16, 12, 20), (-4, -12, -8)), (4812800, 0, -2384000), ((42, 295600, 1), (27, 800, 1), (29, 299200, 1))⟩,
  ⟨(52, 53, 47), ((-3, 3, -6), (3, 9, 6), (6, -18, 0)), (6009600, 3590400, 9600), ((44, 1187200, 3), (28, 1196800, 3), (30, 1600, 1))⟩,
  ⟨(52, 41, 53), ((0, -6, -6), (-6, 18, 0), (6, 0, 6)), (6000000, 3619200, 9600), ((96, 395200, 1), (29, 1600, 1), (26, 398400, 1))⟩,
  ⟨(33, 36, 31), ((0, -12, -12), (18, 12, 6), (-6, 0, 6)), (3595164, -2390424, 3614388), ((62, 199200, 1), (36, 599194, 3), (32, 3204, 1))⟩,
  ⟨(33, 49, 36), ((-12, -12, 0), (6, 0, -6), (6, 12, 18)), (3614388, -2390424, 3595164), ((41, 197600, 1), (31, 3204, 1), (33, 199198, 1))⟩,
  ⟨(33, 48, 49), ((-12, -12, 0), (-2, -4, -6), (10, 8, 6)), (2419200, -4780800, 9600), ((39, 197600, 1), (32, 597594, 1), (34, 4800, 1))⟩,
  ⟨(33, 32, 48), ((8, 4, 12), (-20, -16, -12), (8, 4, 0)), (2371200, -4819200, -19200), ((48, 297600, 1), (33, 2400, 1), (37, 298800, 1))⟩,
  ⟨(33, 10, 24), ((12, 4, 8), (0, 4, 8), (-12, -16, -20)), (-19200, -4812800, 2384000), ((49, 296800, 1), (37, 300400, 1), (36, 1600, 1))⟩,
  ⟨(33, 31, 10), ((0, -12, -12), (6, 8, 10), (-6, -4, -2)), (0, -4787200, 2416000), ((79, 197600, 1), (35, 3200, 1), (31, 599194, 1))⟩,
  ⟨(33, 24, 32), ((12, 6, 12), (-12, -6, 0), (0, -6, -12)), (-19200, -6014400, -19200), ((51, 591200, 3), (34, 199200, 1), (35, 600800, 3))⟩,
  ⟨(46, 48, 45), ((8, 4, 12), (-4, -8, 0), (4, 8, -12)), (4800000, -2390400, -19200), ((4, 297600, 1), (42, 298800, 1), (39, 2400, 1))⟩,
  ⟨(46, 49, 48), ((12, 12, 0), (-2, -4, 6), (-2, -4, -6)), (4790400, -2409600, 9600), ((33, 197600, 1), (38, 4800, 1), (41, 597594, 1))⟩,
  ⟨(46, 51, 36), ((0, -12, -12), (6, 12, 6), (-6, -12, 6)), (6004764, 19128, 3614340), ((57, 199206, 1), (41, 3196, 1), (43, 599210, 3))⟩,
  ⟨(46, 36, 49), ((12, 12, 0), (6, 12, 18), (-6, -12, -6)), (5985588, -19224, 3595164), ((32, 197600, 1), (39, 199198, 1), (40, 3196, 1))⟩,
  ⟨(46, 45, 47), ((6, 0, 12), (-6, -12, -12), (6, 12, 0)), (5995200, 0, -19200), ((28, 591200, 3), (44, 600800, 3), (38, 199200, 1))⟩,
  ⟨(46, 53, 51), ((0, -12, -12), (2, 4, -2), (2, 4, 10)), (7203184, 2415968, 2415920), ((91, 199204, 1), (40, 599210, 1), (44, 3192, 1))⟩,
  ⟨(46, 47, 53), ((4, -4, 8), (-4, -8, -20), (4, 8, 8)), (7196800, 2403200, 2384000), ((29, 296800, 1), (43, 1596, 1), (42, 300400, 1))⟩,
  ⟨(34, 50, 35), ((-6, 0, -6), (6, 6, 0), (0, -18, 6)), (0, -3609600, -6000000), ((5, 396800, 1), (83, 396800, 1), (46, 800, 1))⟩,
  ⟨(34, 38, 50), ((-6, -9, -3), (0, 18, -6), (6, -3, 3)), (0, -3595200, -6004800), ((24, 398400, 1), (45, 800, 1), (65, 398400, 1))⟩,
  ⟨(30, 35, 48), ((-6, -6, 0), (0, 6, -18), (6, 0, 6)), (-9600, -6000000, -3619200), ((5, 398400, 1), (48, 1600, 1), (84, 395200, 1))⟩,
  ⟨(30, 48, 32), ((-6, -3, -9), (6, 3, -3), (0, -6, 18)), (-9600, -6009600, -3590400), ((34, 396800, 1), (52, 396800, 1), (47, 1600, 1))⟩,
  ⟨(9, 24, 10), ((-9, -3, -6), (18, -6, 0), (-3, 3, 6)), (-3580800, -6000000, 9600), ((35, 1187200, 3), (50, 1600, 1), (51, 1196800, 3))⟩,
  ⟨(9, 10, 12), ((0, -6, -6), (6, 0, 6), (-18, 6, 0)), (-3609600, -5990400, 9600), ((77, 395200, 1), (55, 398400, 1), (49, 1600, 1))⟩,
  ⟨(9, 32, 24), ((-8, -4, -8), (4, -4, -8), (8, 4, 20)), (-2384000, -7196800, -2384000), ((37, 295600, 1), (49, 299200, 1), (52, 800, 1))⟩,
  ⟨(9, 30, 32), ((-4, -2, 2), (-4, -2, -10), (12, 0, 12)), (-2390400, -7200000, -2400000), ((48, 595200, 1), (51, 1600, 1), (86, 199200, 1))⟩,
  ⟨(0, 1, 6), ((-3, -9, -6), (3, -3, 6), (-6, 18, 0)), (-6004770, -3595290, 0), ((18, 1198430, 3), (74, 398410, 1), (54, 795, 1))⟩,
  ⟨(0, 12, 1), ((-6, 0, -6), (6, -18, 0), (0, 6, 6)), (-6000000, -3609600, 0), ((78, 396800, 1), (53, 795, 1), (55, 396800, 1))⟩,
  ⟨(0, 9, 12), ((-6, 0, -6), (0, -6, -6), (6, 6, 24)), (-6000000, -5990400, -2380800), ((50, 398400, 1), (54, 396800, 1), (56, 1600, 1))⟩,
  ⟨(0, 11, 9), ((-3, 3, 6), (-6, -6, -24), (3, -3, 6)), (-6009600, -6000000, -2419200), ((87, 396800, 1), (55, 1600, 1), (69, 396800, 1))⟩,
  ⟨(37, 36, 51), ((0, 6, 6), (-6, -24, -6), (6, 6, 0)), (6004764, 2409600, 6004812), ((40, 398412, 1), (58, 2, 1), (61, 401596, 1))⟩,
  ⟨(37, 51, 39), ((-3, -6, 3), (3, -6, -3), (6, 24, 6)), (6004776, 2409648, 6004824), ((90, 399464, 1), (95, 1191976, 3), (57, 2, 1))⟩,
  ⟨(26, 19, 15), ((8, -4, 4), (8, 8, 4), (-20, -8, -4)), (2396776, 2396776, 7203188), ((22, 299597, 1), (2, 297197, 1), (60, 3, 2))⟩,
  ⟨(26, 37, 19), ((-12, -12, 0), (10, 4, 2), (-2, 4, 2)), (2396806, 2396788, 7203194), ((94, 398403, 2), (59, 3, 1), (61, 599191, 1))⟩,
  ⟨(26, 36, 37), ((-12, -12, 0), (6, -12, -6), (6, 12, 6)), (3595188, 24, 6004812), ((57, 200798, 1), (60, 599191, 3), (62, 4, 1))⟩,
  ⟨(26, 31, 36), ((0, 12, 12), (-6, -12, -6), (18, 12, 6)), (3595164, -24, 6004788), ((31, 199200, 1), (61, 4, 1), (80, 595994, 3))⟩,
  ⟨(16, 22, 27), ((-9, -6, -3), (-3, 6, 3), (18, 0, -6)), (-3576000, 0, -6004800), ((15, 1192000, 3), (66, 1192000, 3), (64, 2400, 1))⟩,
  ⟨(16, 17, 22), ((0, -6, -6), (-18, 0, 6), (6, 6, 0)), (-3619200, 0, -5990400), ((9, 395200, 1), (63, 2400, 1), (68, 395200, 1))⟩,
  ⟨(16, 38, 34), ((-4, 2, -2), (12, 12, 0), (-4, -10, -2)), (-2390400, -2400000, -7200000), ((46, 597600, 1), (81, 199200, 1), (66, 1600, 1))⟩,
  ⟨(16, 27, 38), ((-8, -8, -4), (8, 20, 4), (4, -8, -4)), (-2384000, -2384000, -7196800), ((1, 298000, 1), (65, 800, 1), (63, 298000, 1))⟩,
  ⟨(2, 16, 14), ((-3, 6, 3), (3, 6, -3), (-6, -24, -6)), (-6004800, -2428800, -6004800), ((82, 395200, 1), (70, 1192000, 3), (68, 2400, 1))⟩,
  ⟨(2, 17, 16), ((-6, -6, 0), (6, 24, 6), (0, -6, -6)), (-5990400, -2371200, -5990400), ((64, 395200, 1), (67, 2400, 1), (72, 395200, 1))⟩,
  ⟨(2, 11, 0), ((-2, 2, -4), (0, -12, -12), (-2, 2, 8)), (-7200000, -4809600, -4800000), ((56, 595200, 1), (74, 200795, 1), (70, 1600, 1))⟩,
  ⟨(2, 14, 11), ((-4, 4, 4), (4, -4, -16), (-4, -8, 4)), (-7196800, -4812800, -4812800), ((85, 295600, 1), (69, 800, 1), (67, 298000, 1))⟩,
  ⟨(2, 7, 4), ((-3, -6, -9), (-6, 0, 18), (3, 6, -3)), (-6004800, 0, -3576000), ((11, 397328, 1), (72, 2400, 1), (73, 1191980, 3))⟩,
  ⟨(2, 4, 17), ((-6, -6, 0), (0, 6, 6), (6, 0, -18)), (-5990400, 0, -3619200), ((9, 395200, 1), (68, 395200, 1), (71, 2400, 1))⟩,
  ⟨(2, 6, 7), ((-4, -8, -8), (-4, -8, 4), (4, 20, 8)), (-7196780, -2383960, -2384020), ((16, 595993, 2), (71, 297995, 1), (74, 805, 1))⟩,
  ⟨(2, 0, 6), ((-2, 2, -4), (-2, -10, -4), (0, 12, 12)), (-7200000, -2400060, -2390460), ((53, 597615, 1), (73, 1610, 1), (69, 200795, 1))⟩,
  ⟨(13, 3, 1), ((12, 0, 12), (2, 6, 4), (-10, -6, -8)), (-2416000, 0, 4787200), ((18, 199195, 1), (78, 601600, 1), (76, 3200, 1))⟩,
  ⟨(13, 15, 3), ((-8, -12, -4), (20, 12, 16), (-8, 0, -4)), (-2384000, 19200, 4812800), ((21, 595991, 2), (75, 1600, 1), (2, 300400, 1))⟩,
  ⟨(13, 12, 10), ((0, 12, 12), (-18, -6, -12), (6, -6, 0)), (-3609600, -3619200, 2380800), ((50, 197600, 1), (79, 601600, 3), (78, 1600, 1))⟩,
  ⟨(13, 1, 12), ((12, 0, 12), (-6, 6, 0), (-6, -18, -12)), (-3619200, -3609600, 2380800), ((54, 198400, 1), (77, 1600, 1), (75, 601600, 3))⟩,
  ⟨(13, 10, 31), ((0, 12, 12), (-6, -10, -8), (6, 2, 4)), (0, -2416000, 4787200), ((36, 197600, 1), (80, 3200, 1), (77, 601600, 1))⟩,
  ⟨(13, 31, 26), ((-12, -8, -4), (0, -8, -4), (12, 20, 16)), (19200, -2384000, 4812800), ((62, 297997, 1), (2, 300400, 1), (79, 1600, 1))⟩,
  ⟨(25, 16, 34), ((-12, -12, 0), (-4, 2, -2), (8, 2, -2)), (-4780800, -4790400, -7200000), ((65, 199200, 1), (83, 600000, 1), (82, 4800, 1))⟩,
  ⟨(25, 14, 16), ((4, -8, -4), (-16, -4, 4), (4, 4, -4)), (-4819200, -4800000, -7190400), ((67, 296400, 1), (81, 2400, 1), (85, 298800, 1))⟩,
  ⟨(25, 34, 35), ((-12, -12, 0), (0, 6, -6), (12, -6, 6)), (-2380800, -5990400, -6000000), ((45, 198400, 1), (84, 1600, 1), (81, 200000, 1))⟩,
  ⟨(25, 35, 30), ((-12, 0, -12), (12, 6, -6), (0, -6, 6)), (-2380800, -6000000, -5990400), ((47, 197600, 1), (86, 200000, 1), (83, 1600, 1))⟩,
  ⟨(25, 11, 14), ((6, -6, -6), (-6, -6, 6), (-6, 6, -6)), (-6014400, -5995200, -5995200), ((70, 591200, 3), (82, 199200, 1), (87, 199200, 1))⟩,
  ⟨(25, 30, 9), ((-12, 0, -12), (8, -2, 2), (-4, -2, 2)), (-4780800, -7200000, -4790400), ((52, 199200, 1), (87, 4800, 1), (84, 600000, 1))⟩,
  ⟨(25, 9, 11), ((4, -4, -8), (4, -4, 4), (-16, 4, -4)), (-4819200, -7190400, -4800000), ((56, 297600, 1), (85, 298800, 1), (86, 2400, 1))⟩,
  ⟨(23, 21, 5), ((6, 3, 9), (0, 6, -18), (-6, -3, 3)), (66, 6004833, 3595167), ((13, 1195211, 3), (89, 5, 2), (102, 398389, 1))⟩,
  ⟨(23, 5, 18), ((6, 6, 0), (-6, 0, -6), (0, -6, 18)), (66, 6004818, 3595212), ((19, 401609, 1), (93, 398395, 1), (88, 5, 2))⟩,
  ⟨(42, 39, 51), ((4, 8, -4), (-4, 4, 16), (4, -4, -4)), (7203168, 4806432, 4806432), ((58, 299598, 1), (91, 4, 1), (3, 297192, 1))⟩,
  ⟨(42, 51, 53), ((0, 12, 12), (2, -2, 4), (2, -2, -8)), (7203184, 4806416, 4806368), ((43, 199204, 1), (97, 596792, 1), (90, 8, 1))⟩,
  ⟨(28, 18, 19), ((12, 12, 0), (-12, 6, -6), (0, -6, 6)), (2390436, 5985600, 6004800), ((22, 199203, 1), (94, 599197, 3), (93, 3203, 1))⟩,
  ⟨(28, 23, 18), ((12, 0, 12), (0, 6, -6), (-12, -6, 6)), (2390436, 6004818, 5985582), ((89, 398395, 2), (92, 3203, 1), (98, 199197, 1))⟩,
  ⟨(28, 19, 37), ((12, 12, 0), (-8, -2, 2), (4, -2, 2)), (4787224, 4787206, 7203194), ((60, 398403, 2), (95, 3197, 1), (92, 599197, 1))⟩,
  ⟨(28, 37, 39), ((-4, 8, 4), (-4, -4, 4), (16, 4, -4)), (4812800, 4793600, 7196800), ((58, 297994, 1), (3, 300400, 1), (94, 3197, 2))⟩,
  ⟨(44, 53, 41), ((0, 6, 6), (6, 0, 6), (-6, -6, -24)), (6000000, 5990400, 2380800), ((30, 395200, 1), (101, 398400, 1), (97, 1600, 1))⟩,
  ⟨(44, 42, 53), ((-3, 3, -6), (6, 6, 24), (3, -3, -6)), (6009600, 6000000, 2419200), ((91, 1193584, 3), (96, 1600, 1), (99, 396800, 1))⟩,
  ⟨(44, 23, 28), ((4, 2, -2), (-8, 2, -2), (12, 0, 12)), (4780800, 7200000, 4790400), ((93, 597591, 1), (99, 4800, 1), (102, 199200, 1))⟩,
  ⟨(44, 28, 42), ((-4, 4, -4), (-4, 4, 8), (16, -4, 4)), (4819200, 7190400, 4800000), ((3, 298800, 1), (97, 297600, 1), (98, 2400, 1))⟩,
  ⟨(44, 43, 29), ((9, 3, 6), (3, -3, -6), (-18, 6, 0)), (3580800, 6000000, -9600), ((7, 396800, 1), (103, 1196800, 3), (101, 1600, 1))⟩,
  ⟨(44, 41, 43), ((0, 6, 6), (18, -6, 0), (-6, 0, -6)), (3609600, 5990400, -9600), ((26, 395200, 1), (100, 1600, 1), (96, 398400, 1))⟩,
  ⟨(44, 21, 23), ((4, 2, -2), (-12, 0, -12), (4, 2, 10)), (2390400, 7200000, 2400000), ((88, 1195167, 2), (98, 199200, 1), (103, 1600, 1))⟩,
  ⟨(44, 29, 21), ((8, 4, 8), (-8, -4, -20), (-4, 4, 8)), (2384000, 7196800, 2384000), ((0, 298000, 1), (102, 800, 1), (100, 299200, 1))⟩]

def ray (i : Fin 54) : Vec := (rayTable[i.val]!).vector
def length (i : Fin 54) : ℕ := (rayTable[i.val]!).cost
def variation (i : Fin 54) : ℕ := (rayTable[i.val]!).delta
def activeRay (c : Fin 104) (j : Fin 3) : Fin 54 := pick (coneTable[c.val]!).rays j
def row12 (c : Fin 104) (j : Fin 3) : Vec := pick (coneTable[c.val]!).rows j
def support (c : Fin 104) : Vec := (coneTable[c.val]!).support
def facet (c : Fin 104) (j : Fin 3) : Fin 104 × ℕ × ℕ := pick (coneTable[c.val]!).facets j

def hasPoint (c : Fin 104) (p : Vec) : Bool :=
  decide (0 ≤ dot (row12 c 0) p) && decide (0 ≤ dot (row12 c 1) p) &&
  decide (0 ≤ dot (row12 c 2) p)

def chart (p : Vec) : Fin 104 :=
  ((List.finRange 104).find? (fun c => hasPoint c p)).getD 0

def shiftCount (u : ℤ) : ℕ := ((u+11)/12 - 2).toNat

def shiftVector (v : Vec) (n : ℕ) : Vec :=
  ((n : ℤ)*v.1, (n : ℤ)*v.2.1, (n : ℤ)*v.2.2)

/- Integer anchor, extra cost, and membership in the finite check region. -/
def foldIn (c : Fin 104) (p : Vec) : Vec × ℕ × Bool :=
  let i := activeRay c
  let u := fun j => dot (row12 c j) p
  let n := fun j => shiftCount (u j)
  let step := fun j => shiftVector (ray (i j)) (n j)
  let cost := fun j => n j * length (i j)
  let inside := fun j => decide (u j ≤ 12*(3 + (variation (i j) : ℤ)))
  (p - step 0 - step 1 - step 2, cost 0 + cost 1 + cost 2, inside 0 && inside 1 && inside 2)

def fold (p : Vec) : Vec × ℕ × Bool := foldIn (chart p) p

end OpenMath.A299274.HalData

/-! The periodic graph used in the finite Bellman proof, directly from the
48 voltage edges of the RCSR Systre hal key (4d917e1972ecff4401573ca89e96857e).
Systre labels 1 through 24 are stored as Lean indices 0 through 23. -/

namespace OpenMath.A299274.Hal

abbrev Label := Fin 24
abbrev Cell := ℤ × ℤ × ℤ
abbrev Vertex := Label × Cell
abbrev Move := Label × Cell

def edgeOrbits : List (Label × Label × Cell) :=
  [(0, 1, 0, 0, 0), (0, 2, 0, 0, 0), (0, 3, 0, 0, 0),
   (0, 4, 0, 0, 0), (1, 2, 0, 0, 0), (1, 5, 0, 0, 0),
   (1, 6, 0, 0, 0), (2, 7, 0, 0, 0), (2, 8, 0, 0, 0),
   (3, 9, 0, 0, 0), (3, 10, 0, 0, 0), (3, 11, 0, 0, 0),
   (4, 11, 0, 0, 0), (4, 12, 0, 0, 0), (4, 13, 0, 0, 0),
   (5, 14, 0, 0, 0), (5, 15, 0, 0, 0), (5, 16, 0, 0, 0),
   (6, 14, 0, 0, 0), (6, 17, 0, 0, 0), (6, 18, 0, 0, 0),
   (7, 19, 0, 0, 0), (7, 20, 0, 0, 0), (7, 21, 0, 0, 0),
   (8, 21, 0, 0, 0), (8, 22, 0, 0, 0), (8, 23, 0, 0, 0),
   (9, 10, 0, 0, 0), (9, 16, 1, 0, 0), (9, 17, 0, 0, 0),
   (10, 20, 0, 0, 0), (10, 22, 1, 0, 0), (11, 14, 0, 0, 1),
   (11, 21, 0, 1, 0), (12, 13, 0, 0, 0), (12, 20, -1, 1, 0),
   (12, 22, 0, 1, 0), (13, 16, 0, 0, 1), (13, 17, -1, 0, 1),
   (14, 21, 0, 1, -1), (15, 16, 0, 0, 0), (15, 19, -1, 1, 0),
   (15, 23, 0, 1, -1), (17, 18, 0, 0, 0), (18, 19, 0, 0, 0),
   (18, 23, 1, 0, -1), (19, 20, 0, 0, 0), (22, 23, 0, 0, 0)]

/- Outgoing moves in both orientations of every Systre edge orbit. -/
def moves (i : Label) : List Move :=
  (edgeOrbits.filterMap fun e =>
    if e.1 = i then some (e.2.1, e.2.2) else none) ++
  (edgeOrbits.filterMap fun e =>
    if e.2.1 = i then some (e.1, -e.2.2) else none)

private theorem reverse_checked :
    ∀ i, (moves i).all (fun h => (moves h.1).contains (i, -h.2)) = true := by decide +kernel

private theorem loopless_checked : ∀ i, (i, (0 : Cell)) ∉ moves i := by decide +kernel

def graph : SimpleGraph Vertex where
  Adj v w := (w.1, w.2-v.2) ∈ moves v.1
  symm := ⟨by
    intro v w h
    have rev := List.all_eq_true.mp (reverse_checked v.1) (w.1, w.2-v.2) h
    simpa [neg_sub] using rev⟩
  loopless := ⟨by
    intro v
    simpa using loopless_checked v.1⟩

def origin : Vertex := (0, 0, 0, 0)

def addMove (v : Vertex) (h : Move) : Vertex := (h.1, v.2+h.2)

def neighbors (v : Vertex) : Finset Vertex :=
  (moves v.1).toFinset.image (addMove v)

theorem mem_neighbors {v w : Vertex} : w ∈ neighbors v ↔ graph.Adj v w := by
  change _ ↔ (w.1, w.2-v.2) ∈ moves v.1
  constructor
  · intro hw
    obtain ⟨⟨j,d⟩, hd, rfl⟩ := Finset.mem_image.mp hw
    simpa [addMove] using List.mem_toFinset.mp hd
  · intro hw
    refine Finset.mem_image.mpr ⟨(w.1, w.2-v.2), List.mem_toFinset.mpr hw, ?_⟩
    simp [addMove]

end OpenMath.A299274.Hal

/-! Relating the array-based hal integer certificate to the clipped rational fan.
Only the three chart rows survive in the 54-ray coordinate sums. -/

namespace OpenMath.A299274.HalData

open OpenMath.A299896

theorem shiftCount_eq_excess (u : ℤ) : shiftCount u = ⌈(u : ℚ) / 12⌉₊ - 2 := by
  rw [← Int.ceil_toNat]
  have h : ⌈(u : ℚ) / 12⌉ = -((-u)/12) := Rat.ceil_intCast_div_natCast u 12
  rw [h]
  unfold shiftCount
  omega

theorem shiftVector_eq_smul (p : Vec) (n : ℕ) : shiftVector p n = n • p := by
  ext <;> simp [shiftVector, nsmul_eq_mul]

private theorem sum_on_chart {A : Type*} [AddCommMonoid A]
    (c : Fin 104) (f : Fin 54 → A) (inj : Function.Injective (activeRay c))
    (off : ∀ i, (∀ j, activeRay c j ≠ i) → f i = 0) :
    ∑ i, f i = f (activeRay c 0) + f (activeRay c 1) + f (activeRay c 2) := by
  let e : Fin 3 ↪ Fin 54 := ⟨activeRay c, inj⟩
  calc
    ∑ i, f i = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply off i
      rintro j rfl
      exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    _ = ∑ j : Fin 3, f (activeRay c j) := Finset.sum_map _ _ _
    _ = _ := Fin.sum_univ_three _

/- The chosen chart, its three dual rows, and the lattice ray table are the
only representation facts needed about the concrete fan. -/
structure ChartModel (F : RationalFan (Fin 54) (Fin 104) Vec) : Prop where
  ray_eq : ∀ i, F.ray i = ray i
  inj : ∀ c, Function.Injective (activeRay c)
  chosen : ∀ p, hasPoint (chart p) p = true
  on_row : ∀ c p, hasPoint c p = true → ∀ j,
    F.coord p (activeRay c j) = (dot (row12 c j) p : ℚ) / 12
  off_row : ∀ c p, hasPoint c p = true → ∀ i,
    (∀ j, activeRay c j ≠ i) → F.coord p i = 0

/- The integer fold applied to an arbitrary table of anchor distances.
The concrete packed table is supplied by the numerical certificate. -/
def distance (base : Hal.Label → Vec → ℕ) (p : Vec) (s : Hal.Label) : ℕ :=
  let z := fold p
  z.2.1 + base s z.1

namespace ChartModel

variable {F : RationalFan (Fin 54) (Fin 104) Vec} (M : ChartModel F)
include M

theorem on_excess {c : Fin 104} {p : Vec} (hc : hasPoint c p = true) (j : Fin 3) :
    F.excess 2 p (activeRay c j) = shiftCount (dot (row12 c j) p) := by
  rw [RationalFan.excess, M.on_row _ _ hc, shiftCount_eq_excess]

theorem off_excess {c : Fin 104} {p : Vec} (hc : hasPoint c p = true) (i : Fin 54)
    (hi : ∀ j, activeRay c j ≠ i) : F.excess 2 p i = 0 := by
  simp [RationalFan.excess, M.off_row _ _ hc _ hi]

theorem anchor_eq_foldIn {c : Fin 104} {p : Vec} (hc : hasPoint c p = true) :
    F.anchor 2 p = (foldIn c p).1 := by
  unfold RationalFan.anchor
  rw [sum_on_chart c _ (M.inj _) (fun i hi => by rw [M.off_excess hc i hi, zero_smul])]
  simp only [foldIn, M.on_excess hc, M.ray_eq, shiftVector_eq_smul]
  abel

theorem cost_eq_foldIn {c : Fin 104} {p : Vec} (hc : hasPoint c p = true) :
    (∑ i, F.excess 2 p i * length i) = (foldIn c p).2.1 := by
  rw [sum_on_chart c _ (M.inj _) (fun i hi => by rw [M.off_excess hc i hi, zero_mul])]
  simp only [foldIn, M.on_excess hc]

set_option maxRecDepth 8192 in
theorem core_iff_foldIn {c : Fin 104} {p : Vec} (hc : hasPoint c p = true) :
    F.core 2 (fun i => variation i) p ↔ (foldIn c p).2.2 = true := by
  have eq (j : Fin 3) : F.coord p (activeRay c j) ≤ 2 + (1 : ℚ) + (variation (activeRay c j) : ℕ) ↔
      dot (row12 c j) p ≤ 12*(3 + (variation (activeRay c j) : ℤ)) := by
    rw [M.on_row c p hc j, show (2 : ℚ) + 1 = 3 by norm_num]
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 12), mul_comm (3 + _ : ℚ)]
    norm_cast
  simp only [foldIn, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨(eq 0).mp (h _), (eq 1).mp (h _)⟩, (eq 2).mp (h _)⟩
  · rintro ⟨⟨h0,h1⟩,h2⟩ i
    by_cases h : ∃ j, activeRay c j = i
    · obtain ⟨j,rfl⟩ := h
      apply (eq j).mpr
      fin_cases j <;> assumption
    · push Not at h
      rw [M.off_row c p hc i h]
      positivity

theorem anchor_eq_fold (p : Vec) : F.anchor 2 p = (fold p).1 :=
  M.anchor_eq_foldIn (M.chosen p)

theorem cost_eq_fold (p : Vec) : (∑ i, F.excess 2 p i * length i) = (fold p).2.1 :=
  M.cost_eq_foldIn (M.chosen p)

theorem core_iff_fold (p : Vec) : F.core 2 (fun i => variation i) p ↔ (fold p).2.2 = true :=
  M.core_iff_foldIn (M.chosen p)

/- Adjacent cones give the same integral anchor, cost and core-membership
flag on their shared face; executable certificates may choose either cone. -/
theorem fold_eq_foldIn {c : Fin 104} {p : Vec} (hc : hasPoint c p = true) :
    fold p = foldIn c p := by
  apply Prod.ext
  · exact (M.anchor_eq_fold p).symm.trans (M.anchor_eq_foldIn hc)
  · apply Prod.ext
    · exact (M.cost_eq_fold p).symm.trans (M.cost_eq_foldIn hc)
    · exact Bool.eq_iff_iff.mpr ((M.core_iff_fold p).symm.trans (M.core_iff_foldIn hc))

theorem value_eq_distance (base : Hal.Label → Vec → ℕ) (p : Vec) (s : Hal.Label) :
    F.value 2 length base s p = distance base p s := by
  simp only [RationalFan.value, M.anchor_eq_fold, M.cost_eq_fold, distance]
  exact add_comm _ _

end ChartModel

end OpenMath.A299274.HalData

/-! Parametrize the finite set of anchors by a containing cone and three
integer row values, each between zero and twenty-four. A deterministic cone lookup
selects one representative for points on a common face. -/
namespace OpenMath.A299274.HalHistogram

open HalData
open OpenMath.A299896
open OpenMath.A299896.RationalFan

set_option maxRecDepth 16384 in
abbrev Digits := Fin 25 × Fin 25 × Fin 25
set_option maxRecDepth 16384 in
abbrev Code := Fin 104 × Digits

set_option maxRecDepth 16384 in
def numerator (c : Fin 104) (d : Digits) : Vec :=
  (d.1.val : ℤ) • ray (activeRay c 0) + (d.2.1.val : ℤ) • ray (activeRay c 1) +
  (d.2.2.val : ℤ) • ray (activeRay c 2)

set_option maxRecDepth 16384 in
def decode (u : Code) : Vec :=
  let v := numerator u.1 u.2
  (v.1 / 12, v.2.1 / 12, v.2.2 / 12)

set_option maxRecDepth 16384 in
def correct (select : Vec → Fin 104) (u : Code) : Bool :=
  let p := decode u
  decide (dot (row12 u.1 0) p = u.2.1.val ∧
    dot (row12 u.1 1) p = u.2.2.1.val ∧ dot (row12 u.1 2) p = u.2.2.2.val ∧ select p = u.1)

set_option maxRecDepth 16384 in
abbrev Valid (select : Vec → Fin 104) := {u : Code // correct select u = true}

variable {F : RationalFan (Fin 54) (Fin 104) Vec} (M : ChartModel F)
variable (select : Vec → Fin 104) (covers : ∀ p, hasPoint (select p) p = true)
variable (recon : ∀ (c : Fin 104) (p : Vec),
  (12 : ℤ) • p = dot (row12 c 0) p • ray (activeRay c 0) +
    dot (row12 c 1) p • ray (activeRay c 1) + dot (row12 c 2) p • ray (activeRay c 2))

include M covers in
set_option maxRecDepth 16384 in
theorem row_bounds (a : F.AnchorCell) (j : Fin 3) :
    0 ≤ dot (row12 (select a.val) j) a.val ∧ dot (row12 (select a.val) j) a.val < 25 := by
  let v := dot (row12 (select a.val) j) a.val
  have lo : 0 ≤ F.coord a.val (activeRay (select a.val) j) := F.covers _ _
  have hi := a.property (activeRay (select a.val) j)
  rw [M.on_row _ _ (covers _) j] at lo hi
  change 0 ≤ (v : ℚ) / 12 at lo
  change (v : ℚ) / 12 ≤ 2 at hi
  have low : (0 : ℚ) ≤ v := by linarith
  have high : (v : ℚ) ≤ 24 := by linarith
  have high' : v ≤ 24 := by exact_mod_cast high
  exact ⟨by exact_mod_cast low, by change v < 25; omega⟩

set_option maxRecDepth 16384 in
def digit (a : F.AnchorCell) (j : Fin 3) : Fin 25 :=
  ⟨(dot (row12 (select a.val) j) a.val).toNat, by
    have h := row_bounds M select covers a j
    omega⟩

set_option maxRecDepth 16384 in
@[simp] theorem digit_int (a : F.AnchorCell) (j : Fin 3) :
    ((digit M select covers a j).val : ℤ) = dot (row12 (select a.val) j) a.val :=
  Int.toNat_of_nonneg (row_bounds M select covers a j).1

set_option maxRecDepth 16384 in
def encode (a : F.AnchorCell) : Code :=
  (select a.val, digit M select covers a 0, digit M select covers a 1, digit M select covers a 2)

include recon in
set_option maxRecDepth 16384 in
theorem decode_encode (a : F.AnchorCell) : decode (encode M select covers a) = a.val := by
  unfold decode
  have hn : numerator (encode M select covers a).1 (encode M select covers a).2 = (12 : ℤ) • a.val := by
    simp only [numerator, encode, digit_int]
    exact (recon (select a.val) a.val).symm
  rw [hn]
  rcases a with ⟨⟨x,y,z⟩,ha⟩
  simp

include recon in
set_option maxRecDepth 16384 in
theorem correct_encode (a : F.AnchorCell) : correct select (encode M select covers a) = true := by
  unfold correct
  rw [decode_encode M select covers recon]
  simp [encode, digit_int]

set_option maxRecDepth 16384 in
theorem correct_iff (u : Code) : correct select u = true ↔
    dot (row12 u.1 0) (decode u) = u.2.1.val ∧
    dot (row12 u.1 1) (decode u) = u.2.2.1.val ∧
    dot (row12 u.1 2) (decode u) = u.2.2.2.val ∧ select (decode u) = u.1 := by simp [correct]

include M covers in
set_option maxRecDepth 16384 in
theorem decode_bounds (u : Valid select) : ∀ i, F.coord (decode u.val) i ≤ 2 := by
  obtain ⟨h0,h1,h2,hs⟩ := (correct_iff select u.val).mp u.property
  have hc := covers (decode u.val)
  rw [hs] at hc
  intro i
  by_cases h : ∃ j, activeRay u.val.1 j = i
  · obtain ⟨j,rfl⟩ := h
    rw [M.on_row _ _ hc j, div_le_iff₀ (by norm_num : (0 : ℚ) < 12)]
    have hb : dot (row12 u.val.1 j) (decode u.val) ≤ 24 := by
      fin_cases j
      · change dot (row12 u.val.1 0) (decode u.val) ≤ 24
        rw [h0]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.1.isLt)
      · change dot (row12 u.val.1 1) (decode u.val) ≤ 24
        rw [h1]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.2.1.isLt)
      · change dot (row12 u.val.1 2) (decode u.val) ≤ 24
        rw [h2]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.2.2.isLt)
    norm_num
    exact_mod_cast hb
  · push Not at h
    rw [M.off_row _ _ hc i h]
    norm_num

/- A usable finite enumeration of all and only anchors, once each. -/
set_option maxRecDepth 16384 in
def anchorCodes : F.AnchorCell ≃ Valid select where
  toFun a := ⟨encode M select covers a, correct_encode M select covers recon a⟩
  invFun u := ⟨decode u.val, decode_bounds M select covers u⟩
  left_inv a := Subtype.ext (decode_encode M select covers recon a)
  right_inv u := by
    apply Subtype.ext
    obtain ⟨h0,h1,h2,hs⟩ := (correct_iff select u.val).mp u.property
    simp only [encode, digit]
    apply Prod.ext hs
    apply Prod.ext
    · apply Fin.ext; simp [hs,h0]
    apply Prod.ext
    · apply Fin.ext; simp [hs,h1]
    · apply Fin.ext; simp [hs,h2]

end OpenMath.A299274.HalHistogram

/-! A point location tree for the 104 cones of the hal fan. Each internal node tests
one integer linear form. A point on the splitting plane goes to its nonnegative side.
The proof checks the three inequalities of every resulting cone. -/

namespace OpenMath.A299274.FastChart

open HalData

set_option maxRecDepth 12000 in
def locate (p : Vec) : Fin 104 :=
  (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (-1, 1, 2) p then (if 0 ≤ dot (-1, 1, -2) p then (if 0 ≤ dot (-1, 1, 4) p then 69 else 70) else (if 0 ≤ dot (-1, -1, -4) p then 56 else 55)) else (if 0 ≤ dot (-1, 1, -1) p then (if 0 ≤ dot (-1, 1, 1) p then 70 else 85) else (if 0 ≤ dot (-2, -1, 1) p then (if 0 ≤ dot (-4, 1, -1) p then 87 else 86) else 84))) else (if 0 ≤ dot (-1, -1, 1) p then (if 0 ≤ dot (-1, -2, 1) p then (if 0 ≤ dot (-1, 1, 1) p then (if 0 ≤ dot (-1, 1, 4) p then 69 else 70) else 85) else (if 0 ≤ dot (-1, -4, -1) p then 67 else 68)) else (if 0 ≤ dot (-1, 2, 1) p then (if 0 ≤ dot (-1, -4, -1) p then 67 else 68) else (if 0 ≤ dot (-2, 1, -1) p then (if 0 ≤ dot (-4, -1, 1) p then 82 else 81) else 83)))) else (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (-1, -3, -2) p then (if 0 ≤ dot (-1, 1, -2) p then (if 0 ≤ dot (-1, -5, -2) p then 74 else 73) else (if 0 ≤ dot (-1, 3, 0) p then 53 else 54)) else (if 0 ≤ dot (-1, 0, -2) p then (if 0 ≤ dot (-1, -2, -2) p then 73 else 16) else (if 0 ≤ dot (-2, -3, -1) p then (if 0 ≤ dot (-1, 3, -2) p then 17 else 18) else 20))) else (if 0 ≤ dot (-1, -2, 0) p then (if 0 ≤ dot (-1, -2, 1) p then (if 0 ≤ dot (-1, -2, -2) p then (if 0 ≤ dot (-1, -5, -2) p then 74 else 73) else 16) else (if 0 ≤ dot (-1, 0, 3) p then 71 else 72)) else (if 0 ≤ dot (-1, -2, -3) p then (if 0 ≤ dot (-1, 0, 3) p then 71 else 72) else (if 0 ≤ dot (-2, -1, -3) p then (if 0 ≤ dot (-4, -5, -3) p then 11 else 10) else 19))))) else (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-1, 0, 1) p then (if 0 ≤ dot (0, -1, -2) p then (if 0 ≤ dot (-1, 1, 2) p then (if 0 ≤ dot (-3, 1, 0) p then 50 else 49) else (if 0 ≤ dot (-2, -1, -2) p then (if 0 ≤ dot (-2, -1, -5) p then 52 else 51) else 37)) else (if 0 ≤ dot (-3, -1, -2) p then (if 0 ≤ dot (-3, 1, 0) p then 50 else 49) else (if 0 ≤ dot (-3, -2, -1) p then (if 0 ≤ dot (-3, -4, -5) p then 35 else 36) else 31))) else (if 0 ≤ dot (-2, -1, -3) p then (if 0 ≤ dot (-2, -1, 1) p then (if 0 ≤ dot (-2, -1, -5) p then 52 else 51) else (if 0 ≤ dot (0, -1, 3) p then 48 else 47)) else (if 0 ≤ dot (-2, -1, 0) p then (if 0 ≤ dot (-2, -1, -2) p then 51 else 37) else (if 0 ≤ dot (-1, -2, -3) p then (if 0 ≤ dot (-5, -4, -3) p then 34 else 33) else 32)))) else (if 0 ≤ dot (-1, 1, 0) p then (if 0 ≤ dot (-2, 0, -1) p then (if 0 ≤ dot (-2, -3, -1) p then (if 0 ≤ dot (-1, -3, -2) p then 78 else (if 0 ≤ dot (-5, -3, -4) p then 75 else 76)) else (if 0 ≤ dot (-2, -1, -1) p then 21 else 22)) else (if 0 ≤ dot (-2, 1, -1) p then 22 else (if 0 ≤ dot (-2, -2, -1) p then 2 else (if 0 ≤ dot (-5, -2, -1) p then 59 else 60)))) else (if 0 ≤ dot (0, -2, -1) p then (if 0 ≤ dot (-3, -2, -1) p then (if 0 ≤ dot (-3, -1, -2) p then 77 else (if 0 ≤ dot (-3, -5, -4) p then 79 else 80)) else (if 0 ≤ dot (-1, -2, -1) p then 62 else 61)) else (if 0 ≤ dot (-5, -2, -1) p then (if 0 ≤ dot (-2, -2, -1) p then 2 else 59) else (if 0 ≤ dot (-1, 2, 1) p then 60 else 61)))))) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (0, -3, -1) p then (if 0 ≤ dot (-2, 1, -1) p then (if 0 ≤ dot (-2, -2, -1) p then (if 0 ≤ dot (-2, -5, -1) p then 65 else 66) else (if 0 ≤ dot (-2, 0, -1) p then 1 else 23)) else (if 0 ≤ dot (-2, -3, -1) p then (if 0 ≤ dot (0, -3, 1) p then 45 else 46) else (if 0 ≤ dot (-2, 3, -1) p then 23 else 24))) else (if 0 ≤ dot (-3, -5, -4) p then (if 0 ≤ dot (-1, 2, 1) p then (if 0 ≤ dot (-3, 0, 1) p then 64 else (if 0 ≤ dot (-3, -2, -1) p then 63 else 15)) else (if 0 ≤ dot (-2, 0, -1) p then (if 0 ≤ dot (0, -2, -1) p then (if 0 ≤ dot (-2, -2, -1) p then 66 else 1) else 15) else 23)) else (if 0 ≤ dot (-1, -3, -2) p then 23 else (if 0 ≤ dot (-3, -1, -2) p then 14 else (if 0 ≤ dot (-3, -3, -4) p then 25 else 26))))) else (if 0 ≤ dot (0, -1, -3) p then (if 0 ≤ dot (-3, 1, 2) p then (if 0 ≤ dot (-3, -2, -1) p then (if 0 ≤ dot (-1, -2, -3) p then (if 0 ≤ dot (-3, -4, -3) p then 9 else 8) else 12) else (if 0 ≤ dot (-2, -1, 0) p then 12 else (if 0 ≤ dot (0, -1, -2) p then 6 else (if 0 ≤ dot (-2, -1, -2) p then 0 else 103)))) else (if 0 ≤ dot (-3, 1, 0) p then (if 0 ≤ dot (-1, 1, 2) p then 103 else (if 0 ≤ dot (-3, -1, -2) p then 7 else 100)) else 101)) else (if 0 ≤ dot (-2, -1, 1) p then (if 0 ≤ dot (-2, -1, -3) p then (if 0 ≤ dot (-2, -1, 3) p then 13 else 12) else (if 0 ≤ dot (0, -1, 3) p then 89 else 88)) else (if 0 ≤ dot (-2, -1, -2) p then (if 0 ≤ dot (-2, -1, 0) p then 12 else 0) else (if 0 ≤ dot (-2, -1, -5) p then 103 else 102))))) else (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-1, -2, -1) p then (if 0 ≤ dot (-2, -1, -3) p then (if 0 ≤ dot (-2, -3, -1) p then (if 0 ≤ dot (-4, -3, -3) p then 5 else 4) else (if 0 ≤ dot (-4, -3, -5) p then 27 else 28)) else (if 0 ≤ dot (-1, -2, 0) p then (if 0 ≤ dot (-1, -2, -3) p then (if 0 ≤ dot (-1, -2, 3) p then 39 else 38) else 41) else (if 0 ≤ dot (-1, 0, -2) p then 28 else 42))) else (if 0 ≤ dot (-1, -2, -2) p then (if 0 ≤ dot (-1, -3, -2) p then (if 0 ≤ dot (-1, 0, -2) p then (if 0 ≤ dot (-4, -3, -5) p then 27 else 28) else 42) else (if 0 ≤ dot (-1, 3, 0) p then 30 else 29)) else (if 0 ≤ dot (-1, 1, -2) p then (if 0 ≤ dot (-1, 3, 0) p then 30 else 29) else (if 0 ≤ dot (-1, -2, 1) p then 40 else (if 0 ≤ dot (-1, -2, -5) p then 44 else 43))))) else (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (-1, -1, 1) p then (if 0 ≤ dot (-1, 2, 1) p then (if 0 ≤ dot (-2, 1, -1) p then 92 else (if 0 ≤ dot (-4, -1, 1) p then 94 else 95)) else (if 0 ≤ dot (-1, -4, -1) p then 57 else 58)) else (if 0 ≤ dot (-1, -2, 1) p then (if 0 ≤ dot (-1, -4, -1) p then 57 else 58) else (if 0 ≤ dot (-1, 1, 1) p then 3 else (if 0 ≤ dot (-1, 1, 4) p then 90 else 91)))) else (if 0 ≤ dot (-1, 1, 2) p then (if 0 ≤ dot (-1, 1, -1) p then (if 0 ≤ dot (-2, -1, 1) p then 93 else (if 0 ≤ dot (-4, 1, -1) p then 98 else 99)) else (if 0 ≤ dot (-1, 1, 1) p then 3 else 90)) else (if 0 ≤ dot (-1, 1, -2) p then (if 0 ≤ dot (-1, -1, -4) p then 96 else 97) else (if 0 ≤ dot (-1, 1, 4) p then 90 else 91)))))))

set_option maxRecDepth 12000 in
theorem locates (p : Vec) : hasPoint (locate p) p = true := by
  rcases p with ⟨x,y,z⟩
  unfold locate
  simp only [dot]
  by_cases h2 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
  · simp only [h2, if_true]
    by_cases h4 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
    · simp only [h4, if_true]
      by_cases h6 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (4 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-2 : ℤ)*x + (2 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-12 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (2 : ℤ)*y + (8 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-16 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (4 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-4 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (3 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (-24 : ℤ)*z) ∧ 0 ≤ (3 : ℤ)*x + (-3 : ℤ)*y + (6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (24 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-16 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (6 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-4 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-16 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-12 : ℤ)*x + (0 : ℤ)*y + (-12 : ℤ)*z ∧ 0 ≤ (8 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-12 : ℤ)*x + (0 : ℤ)*y + (-12 : ℤ)*z ∧ 0 ≤ (12 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (6 : ℤ)*z
                omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (4 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-2 : ℤ)*x + (2 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-12 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (2 : ℤ)*y + (8 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-16 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (4 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (6 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-4 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (6 : ℤ)*y + (3 : ℤ)*z ∧ 0 ≤ (3 : ℤ)*x + (6 : ℤ)*y + (-3 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-24 : ℤ)*y + (-6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (24 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-4 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (6 : ℤ)*y + (3 : ℤ)*z ∧ 0 ≤ (3 : ℤ)*x + (6 : ℤ)*y + (-3 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-24 : ℤ)*y + (-6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (24 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-4 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (-16 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (-6 : ℤ)*y + (6 : ℤ)*z
                omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-3 : ℤ)*y + (-2 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-5 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-2 : ℤ)*x + (2 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-10 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (12 : ℤ)*y + (12 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (20 : ℤ)*y + (8 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (3 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (-9 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (3 : ℤ)*x + (-3 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (18 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (-18 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (20 : ℤ)*y + (8 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (12 : ℤ)*y + (12 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (-12 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-3 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (3 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-8 : ℤ)*x + (-12 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (8 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (12 : ℤ)*y + (-8 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-12 : ℤ)*x + (0 : ℤ)*y + (-12 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (-6 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (6 : ℤ)*y + (4 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (18 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (0 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (6 : ℤ)*z
                omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (-5 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-2 : ℤ)*x + (2 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-10 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (12 : ℤ)*y + (12 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (20 : ℤ)*y + (8 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (12 : ℤ)*y + (12 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (-12 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (-6 : ℤ)*y + (-9 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (18 : ℤ)*z) ∧ 0 ≤ (3 : ℤ)*x + (6 : ℤ)*y + (-3 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (-18 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-3 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (-6 : ℤ)*y + (-9 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (18 : ℤ)*z) ∧ 0 ≤ (3 : ℤ)*x + (6 : ℤ)*y + (-3 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (-18 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-4 : ℤ)*x + (-5 : ℤ)*y + (-3 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-16 : ℤ)*x + (-20 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (12 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (10 : ℤ)*y + (6 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (6 : ℤ)*y + (18 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z
                omega
    · simp only [h4, if_false]
      by_cases h6 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-3 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-18 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-9 : ℤ)*x + (-3 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (18 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-3 : ℤ)*x + (3 : ℤ)*y + (6 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-5 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (-10 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (20 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (6 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-12 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-3 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-3 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-18 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-9 : ℤ)*x + (-3 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (18 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-3 : ℤ)*x + (3 : ℤ)*y + (6 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-3 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (-4 : ℤ)*y + (-5 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (12 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z) ∧ 0 ≤ (-12 : ℤ)*x + (-16 : ℤ)*y + (-20 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (-12 : ℤ)*y + (-12 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (8 : ℤ)*y + (10 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-4 : ℤ)*y + (-2 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-12 : ℤ)*y + (-12 : ℤ)*z ∧ 0 ≤ (18 : ℤ)*x + (12 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z
                omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-5 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (-10 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (20 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (-3 : ℤ)*y + (-9 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (3 : ℤ)*y + (-3 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (18 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (-18 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (20 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (6 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-12 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-5 : ℤ)*x + (-4 : ℤ)*y + (-3 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-20 : ℤ)*x + (-16 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-4 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (10 : ℤ)*x + (8 : ℤ)*y + (6 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (12 : ℤ)*y + (18 : ℤ)*z
                omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-3 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-3 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-18 : ℤ)*y + (-12 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-5 : ℤ)*x + (-3 : ℤ)*y + (-4 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (6 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-10 : ℤ)*x + (-6 : ℤ)*y + (-8 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-8 : ℤ)*x + (-12 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (20 : ℤ)*x + (12 : ℤ)*y + (16 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (18 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-12 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-12 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (12 : ℤ)*y + (6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-5 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (8 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (8 : ℤ)*x + (8 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-20 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (10 : ℤ)*x + (4 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (4 : ℤ)*y + (2 : ℤ)*z
                  omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-3 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-3 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (12 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-18 : ℤ)*x + (-6 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (-5 : ℤ)*y + (-4 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (12 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-10 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (2 : ℤ)*y + (4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-12 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (20 : ℤ)*y + (16 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (12 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-12 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (18 : ℤ)*x + (12 : ℤ)*y + (6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (-12 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (12 : ℤ)*y + (6 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-5 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (12 : ℤ)*y + (6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (8 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (8 : ℤ)*x + (8 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-20 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (10 : ℤ)*x + (4 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (4 : ℤ)*y + (2 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-12 : ℤ)*x + (-12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (-12 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (12 : ℤ)*y + (6 : ℤ)*z
                omega
  · simp only [h2, if_false]
    by_cases h4 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
    · simp only [h4, if_true]
      by_cases h6 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (0 : ℤ)*x + (-3 : ℤ)*y + (-1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-2 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-5 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (12 : ℤ)*x + (12 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-10 : ℤ)*y + (-2 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-8 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (8 : ℤ)*x + (20 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (12 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-12 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (-12 : ℤ)*x + (0 : ℤ)*y + (-6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (8 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-12 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (12 : ℤ)*y + (-4 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-3 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (0 : ℤ)*x + (-3 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-18 : ℤ)*y + (6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (-9 : ℤ)*y + (-3 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (18 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (-3 : ℤ)*y + (3 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (3 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (8 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-12 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (12 : ℤ)*y + (-4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (6 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (-6 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-12 : ℤ)*x + (0 : ℤ)*y + (-12 : ℤ)*z
                omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-3 : ℤ)*x + (-5 : ℤ)*y + (-4 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-3 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-18 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-9 : ℤ)*x + (-6 : ℤ)*y + (-3 : ℤ)*z ∧ 0 ≤ (-3 : ℤ)*x + (6 : ℤ)*y + (3 : ℤ)*z) ∧ 0 ≤ (18 : ℤ)*x + (0 : ℤ)*y + (-6 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (12 : ℤ)*x + (8 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-20 : ℤ)*y + (-16 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (8 : ℤ)*y + (4 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
                · simp only [h16, if_true]
                  by_cases h18 : 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
                  · simp only [h18, if_true]
                    simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                    change (0 ≤ (-8 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (8 : ℤ)*x + (20 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z
                    omega
                  · simp only [h18, if_false]
                    simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                    change (0 ≤ (12 : ℤ)*x + (12 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-12 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (-12 : ℤ)*x + (0 : ℤ)*y + (-6 : ℤ)*z
                    omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (12 : ℤ)*x + (8 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-20 : ℤ)*y + (-16 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (8 : ℤ)*y + (4 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (8 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-12 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (12 : ℤ)*y + (-4 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-3 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (8 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-12 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (12 : ℤ)*y + (-4 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-3 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-12 : ℤ)*y + (-12 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-2 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (10 : ℤ)*y + (8 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (-3 : ℤ)*y + (-4 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (9 : ℤ)*x + (3 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (-18 : ℤ)*x + (-18 : ℤ)*y + (-24 : ℤ)*z) ∧ 0 ≤ (3 : ℤ)*x + (9 : ℤ)*y + (6 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (18 : ℤ)*x + (18 : ℤ)*y + (24 : ℤ)*z
                  omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-3 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-3 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (-4 : ℤ)*y + (-3 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-18 : ℤ)*x + (-24 : ℤ)*y + (-18 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-9 : ℤ)*x + (-6 : ℤ)*y + (-3 : ℤ)*z ∧ 0 ≤ (18 : ℤ)*x + (24 : ℤ)*y + (18 : ℤ)*z) ∧ 0 ≤ (-3 : ℤ)*x + (-6 : ℤ)*y + (-9 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (12 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (-12 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (12 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (-12 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (8 : ℤ)*y + (4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  by_cases h18 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
                  · simp only [h18, if_true]
                    simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                    change (0 ≤ (12 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-6 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (12 : ℤ)*z
                    omega
                  · simp only [h18, if_false]
                    simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                    change (0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z ∧ 0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (-20 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z
                    omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-3 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z ∧ 0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (-20 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-6 : ℤ)*x + (-2 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (12 : ℤ)*y + (12 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (-2 : ℤ)*y + (-4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (9 : ℤ)*x + (3 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (3 : ℤ)*x + (-3 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (-18 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (18 : ℤ)*x + (-6 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (-6 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (12 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (12 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (-12 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (18 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (6 : ℤ)*x + (3 : ℤ)*y + (9 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (-18 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-3 : ℤ)*y + (3 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (12 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (-12 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-6 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (12 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-5 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z ∧ 0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (-20 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (0 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (10 : ℤ)*z
                omega
    · simp only [h4, if_false]
      by_cases h6 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-3 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-4 : ℤ)*x + (-3 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-24 : ℤ)*x + (-18 : ℤ)*y + (-18 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (-3 : ℤ)*y + (-9 : ℤ)*z ∧ 0 ≤ (24 : ℤ)*x + (18 : ℤ)*y + (18 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-9 : ℤ)*y + (-3 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-4 : ℤ)*x + (-3 : ℤ)*y + (-5 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (6 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (-6 : ℤ)*y + (-10 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (16 : ℤ)*x + (12 : ℤ)*y + (20 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-12 : ℤ)*y + (-8 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (3 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (12 : ℤ)*x + (12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-4 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (-4 : ℤ)*y + (-6 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (-12 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (12 : ℤ)*y + (18 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-12 : ℤ)*y + (-6 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (16 : ℤ)*x + (12 : ℤ)*y + (20 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-12 : ℤ)*y + (-8 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-12 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (12 : ℤ)*y + (0 : ℤ)*z
                omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-3 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-4 : ℤ)*x + (-3 : ℤ)*y + (-5 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (6 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (-6 : ℤ)*y + (-10 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (16 : ℤ)*x + (12 : ℤ)*y + (20 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-12 : ℤ)*y + (-8 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-12 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (12 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (3 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (18 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (3 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (3 : ℤ)*x + (9 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (-18 : ℤ)*y + (0 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (3 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (18 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (3 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (3 : ℤ)*x + (9 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (-18 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-12 : ℤ)*y + (-12 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (12 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-12 : ℤ)*y + (6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-5 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (8 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (-20 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (8 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (-12 : ℤ)*y + (-12 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (4 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (4 : ℤ)*y + (10 : ℤ)*z
                  omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (2 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-4 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (12 : ℤ)*x + (12 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-8 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (8 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (16 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-4 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-24 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (-6 : ℤ)*y + (3 : ℤ)*z ∧ 0 ≤ (3 : ℤ)*x + (-6 : ℤ)*y + (-3 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (24 : ℤ)*y + (6 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-4 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-24 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (-6 : ℤ)*y + (3 : ℤ)*z ∧ 0 ≤ (3 : ℤ)*x + (-6 : ℤ)*y + (-3 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (24 : ℤ)*y + (6 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (-6 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (4 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (16 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (12 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (-2 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (-2 : ℤ)*y + (-8 : ℤ)*z
                  omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (2 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (-12 : ℤ)*x + (-6 : ℤ)*y + (6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-4 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (-8 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (0 : ℤ)*y + (12 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z) ∧ 0 ≤ (16 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-6 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (-6 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (-6 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (16 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-4 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (-24 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-3 : ℤ)*x + (3 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (24 : ℤ)*z) ∧ 0 ≤ (3 : ℤ)*x + (-3 : ℤ)*y + (-6 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (4 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (16 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (12 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (-2 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (-2 : ℤ)*y + (-8 : ℤ)*z
                omega

end OpenMath.A299274.FastChart

/-! In each cone only two to six residue triples modulo twelve correspond to
lattice points. The finite table contains the three coordinate generators and
is closed under group operations. This certifies completeness for every
integer lattice point, including those with negative coordinates. -/
namespace OpenMath.A299274.HalHistogram

open HalData
open OpenMath.A299896

abbrev Residue := ZMod 12 × ZMod 12 × ZMod 12

def residueRows : Array (List Residue) := #[
  [(0,0,0), (6,6,6)],
  [(0,0,0), (6,6,6)],
  [(0,0,0), (6,6,6)],
  [(0,0,0), (6,6,6)],
  [(0,0,0), (3,6,9), (6,0,6), (9,6,3)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (2,0,2), (4,0,4), (6,0,6), (8,0,8), (10,0,10)],
  [(0,0,0), (3,6,9), (6,0,6), (9,6,3)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (2,0,2), (4,0,4), (6,0,6), (8,0,8), (10,0,10)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (2,2,0), (4,4,0), (6,6,0), (8,8,0), (10,10,0)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (6,6,6)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (6,6,0)],
  [(0,0,0), (6,0,6)],
  [(0,0,0), (6,6,0)],
  [(0,0,0), (6,0,6)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (2,2,0), (4,4,0), (6,6,0), (8,8,0), (10,10,0)],
  [(0,0,0), (3,6,9), (6,0,6), (9,6,3)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (2,0,2), (4,0,4), (6,0,6), (8,0,8), (10,0,10)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (3,9,6), (6,6,0), (9,3,6)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (6,6,6)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (6,6,6)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (3,6,9), (6,0,6), (9,6,3)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (3,9,6), (6,6,0), (9,3,6)],
  [(0,0,0), (3,6,9), (6,0,6), (9,6,3)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (2,2,0), (4,4,0), (6,6,0), (8,8,0), (10,10,0)],
  [(0,0,0), (3,9,6), (6,6,0), (9,3,6)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (3,6,9), (6,0,6), (9,6,3)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (3,9,6), (6,6,0), (9,3,6)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (3,9,6), (6,6,0), (9,3,6)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (2,0,2), (4,0,4), (6,0,6), (8,0,8), (10,0,10)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (3,9,6), (6,6,0), (9,3,6)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (2,0,2), (4,0,4), (6,0,6), (8,0,8), (10,0,10)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (3,6,9), (6,0,6), (9,6,3)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (2,2,0), (4,4,0), (6,6,0), (8,8,0), (10,10,0)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (6,6,6)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (3,6,9), (6,0,6), (9,6,3)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (4,8,4), (8,4,8)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (0,6,6)],
  [(0,0,0), (0,2,2), (0,4,4), (0,6,6), (0,8,8), (0,10,10)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (3,6,9), (6,0,6), (9,6,3)],
  [(0,0,0), (2,2,0), (4,4,0), (6,6,0), (8,8,0), (10,10,0)],
  [(0,0,0), (4,4,8), (8,8,4)],
  [(0,0,0), (3,9,6), (6,6,0), (9,3,6)],
  [(0,0,0), (0,6,6), (6,0,6), (6,6,0)],
  [(0,0,0), (2,0,2), (4,0,4), (6,0,6), (8,0,8), (10,0,10)],
  [(0,0,0), (4,8,4), (8,4,8)]
]

def residues (c : Fin 104) := residueRows[c.val]!

def residueDigits (d : Digits) : Residue := (d.1.val, d.2.1.val, d.2.2.val)

def imageAt (c : Fin 104) : Vec →+ Residue where
  toFun p := (dot (row12 c 0) p, dot (row12 c 1) p, dot (row12 c 2) p)
  map_zero' := by simp [dot]
  map_add' u v := by
    ext <;> push_cast <;> simp [dot, mul_add] <;> ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem table : ∀ c : Fin 104,
    let t := residues c
    (0 : Residue) ∈ t ∧ t.Nodup ∧
      (∀ j : Fin 3, imageAt c (ConeRows.axis j) ∈ t) ∧
      (t.all (fun a => t.contains (-a))) = true ∧
      (t.all (fun a => t.all (fun b => t.contains (a+b)))) = true := by decide +kernel

private def subgroup (c : Fin 104) : AddSubgroup Residue where
  carrier := {r | r ∈ residues c}
  zero_mem' := (table c).1
  add_mem' ha hb := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (table c).2.2.2.2 _ ha) _ hb)
  neg_mem' ha := List.contains_iff_mem.mp (List.all_eq_true.mp (table c).2.2.2.1 _ ha)

theorem image_mem (c : Fin 104) (p : Vec) : imageAt c p ∈ residues c := by
  let g := subgroup c
  have hb (j : Fin 3) : imageAt c (ConeRows.axis j) ∈ g := (table c).2.2.1 j
  have he : p = p.1 • ConeRows.axis 0 + p.2.1 • ConeRows.axis 1 + p.2.2 • ConeRows.axis 2 := by
    obtain ⟨x,y,z⟩ := p
    ext <;> simp [ConeRows.axis]
  change imageAt c p ∈ g
  rw [he]
  simp only [map_add, map_zsmul]
  exact g.add_mem (g.add_mem (g.zsmul_mem (hb 0) _) (g.zsmul_mem (hb 1) _)) (g.zsmul_mem (hb 2) _)

theorem correct_residue (u : Code) (h : correct FastChart.locate u = true) :
    residueDigits u.2 ∈ residues u.1 := by
  obtain ⟨h0,h1,h2,_⟩ := (correct_iff _ _).mp h
  have hi := image_mem u.1 (decode u)
  change ((dot (row12 u.1 0) (decode u) : ZMod 12), (dot (row12 u.1 1) (decode u) : ZMod 12),
    (dot (row12 u.1 2) (decode u) : ZMod 12)) ∈ residues u.1 at hi
  simpa only [h0,h1,h2, Int.cast_natCast, residueDigits] using hi

def integralCheck (u : Code) : Bool :=
  (residues u.1).contains (residueDigits u.2) && correct FastChart.locate u

theorem integralCheck_eq (u : Code) : integralCheck u = correct FastChart.locate u := by
  by_cases h : correct FastChart.locate u = true
  · simp [integralCheck, h, correct_residue u h]
  · simp [integralCheck, Bool.eq_false_of_not_eq_true h]

/- Lift one residue to the closed interval of scaled coordinates [0,24]. -/
def lifts (r : ZMod 12) : List (Fin 25) :=
  if r.val = 0 then [0,12,24] else
    [⟨r.val, (ZMod.val_lt r).trans (by decide)⟩, ⟨r.val+12, by have := ZMod.val_lt r; omega⟩]

theorem mem_lifts (r : ZMod 12) (v : Fin 25) : v ∈ lifts r ↔ (v.val : ZMod 12) = r := by
  rw [← (ZMod.val_injective 12).eq_iff, ZMod.val_natCast]
  have hv := v.isLt
  have hr := ZMod.val_lt r
  unfold lifts
  split <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] <;>
    change _ ↔ v.val%12 = r.val <;> omega

def triples (r : Residue) : List Digits := (lifts r.1).product ((lifts r.2.1).product (lifts r.2.2))

theorem mem_triples (r : Residue) (d : Digits) : d ∈ triples r ↔ residueDigits d = r := by
  rcases d with ⟨x,y,z⟩
  rcases r with ⟨a,b,c⟩
  simp [triples, mem_lifts, residueDigits]

def rank (d : Digits) : ℕ := 625*d.1.val + 25*d.2.1.val + d.2.2.val

/- The ledger is ordered lexicographically by the three coordinates. -/
def ledgerDigits (c : Fin 104) : List Digits :=
  (((residues c).flatMap triples).filter (fun d => correct FastChart.locate (c,d))).insertionSort
    (fun d e => rank d ≤ rank e)

theorem mem_ledgerDigits (c : Fin 104) (d : Digits) :
    d ∈ ledgerDigits c ↔ correct FastChart.locate (c,d) = true := by
  unfold ledgerDigits
  rw [(List.perm_insertionSort _ _).mem_iff]
  simp only [List.mem_filter, List.mem_flatMap, mem_triples]
  exact ⟨And.right, fun h => ⟨⟨residueDigits d, correct_residue (c,d) h,rfl⟩,h⟩⟩

private theorem lifts_nodup : ∀ r : ZMod 12, (lifts r).Nodup := by decide +kernel

theorem ledgerDigits_nodup (c : Fin 104) : (ledgerDigits c).Nodup := by
  apply (List.perm_insertionSort _ _).nodup_iff.mpr
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  constructor
  · intro r _
    exact (lifts_nodup _).product ((lifts_nodup _).product (lifts_nodup _))
  · apply (table c).2.1.imp
    intro r s hrs
    apply List.disjoint_left.mpr
    intro d hdr hds
    exact hrs (((mem_triples r d).mp hdr).symm.trans ((mem_triples s d).mp hds))

end OpenMath.A299274.HalHistogram

namespace OpenMath.A299896.GeneratingFunction

open scoped PowerSeries
abbrev Series := PowerSeries ℤ

/- Evaluate a finite integer coefficient list at the formal variable. -/
noncomputable def poly : List ℤ → Series
  | [] => 0
  | a :: t => PowerSeries.C a + PowerSeries.X * poly t

theorem coeff_poly (p : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (poly p) = p.getD n 0 := by
  induction p generalizing n with
  | nil => simp [poly, List.getD]
  | cons a t ih =>
    cases n with
    | zero => simp [poly, List.getD]
    | succ n =>
      rw [show poly (a :: t) = PowerSeries.C a + PowerSeries.X * poly t by rfl, map_add,
        PowerSeries.coeff_C, PowerSeries.coeff_succ_X_mul, ih]
      simp [List.getD]

def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: p, b :: q => (a+b) :: add p q

theorem poly_add (p q : List ℤ) : poly (add p q) = poly p + poly q := by
  induction p generalizing q with
  | nil => simp [add, poly]
  | cons a p ih =>
    cases q with
    | nil => simp [add, poly]
    | cons b q => simp only [add, poly, map_add, ih]; ring

theorem poly_scale (c : ℤ) (p : List ℤ) :
    poly (p.map (c * ·)) = PowerSeries.C c * poly p := by
  induction p with
  | nil => simp [poly]
  | cons a p ih => simp only [List.map_cons, poly, map_mul, ih]; ring

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

theorem poly_mul (p q : List ℤ) : poly (mul p q) = poly p * poly q := by
  induction p with
  | nil => simp [mul, poly]
  | cons a p ih => simp only [mul, poly_add, poly_scale, poly, map_zero, zero_add, ih]; ring

theorem poly_shift (d : ℕ) (p : List ℤ) :
    poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * poly p := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ, poly, ih, pow_succ']; ring

/- Multiplication by 1-X^d as an operation on coefficient lists. -/
def difference (d : ℕ) (p : List ℤ) :=
  add p (List.replicate d 0 ++ p.map ((-1 : ℤ) * ·))

theorem poly_difference (d : ℕ) (p : List ℤ) :
    poly (difference d p) = (1-PowerSeries.X^d) * poly p := by
  simp only [difference, poly_add, poly_shift, poly_scale, map_neg, map_one]; ring

def applyFactors (ds : List ℕ) (p : List ℤ) := ds.foldr difference p

noncomputable def factors (ds : List ℕ) : Series :=
  (ds.map fun d => 1 - PowerSeries.X^d).prod

theorem poly_factors (ds : List ℕ) (p : List ℤ) :
    poly (applyFactors ds p) = factors ds * poly p := by
  induction ds with
  | nil => simp [applyFactors, factors]
  | cons d ds ih =>
    change poly (difference d (applyFactors ds p)) = _ 
    rw [poly_difference, ih]; simp [factors, mul_assoc]

def trim : List ℤ → List ℤ
  | [] => []
  | a :: t => let u := trim t; if a=0 ∧ u=[] then [] else a :: u

theorem poly_trim (p : List ℤ) : poly (trim p) = poly p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    simp only [trim]
    split
    · rename_i h
      rw [h.2] at ih; simp [poly, ← ih, h.1]
    · simp [poly, ih]

/- Coefficients turn the formal series product into the finite convolution used in the statement. -/
theorem coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
    (h : poly q * PowerSeries.mk a = poly p) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q.getD j 0 * a (n-j)) = p.getD n 0 := by
  have h' := congrArg (PowerSeries.coeff (R := ℤ) n) h
  rw [PowerSeries.coeff_mul] at h'
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (poly q) * PowerSeries.coeff j (PowerSeries.mk a)) n] at h'
  simpa only [coeff_poly, PowerSeries.coeff_mk] using h'


/- 1 + X^d + X^(2d) + …, expressed using its coefficients. -/
noncomputable def geometric (d : ℕ) : Series :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

theorem geometric_identity (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X^d) * geometric d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geometric, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n; simp [Nat.not_le_of_lt hd]
  · rw [if_neg hn]
    by_cases hdn : d ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdn
      simp
    · simp [hdn, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (Nat.lt_of_not_ge hdn)]

noncomputable def geometricProduct (ds : List ℕ) : Series := (ds.map geometric).prod

theorem cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
    factors ds * geometricProduct ds = 1 := by
  induction ds with
  | nil => simp [factors, geometricProduct]
  | cons d t ih =>
    have h₁ := geometric_identity d (h d (by simp))
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    change ((1 - PowerSeries.X^d) * factors t) * (geometric d * geometricProduct t) = 1
    rw [mul_mul_mul_comm, h₁, h₂, one_mul]

abbrev Group := List ℕ × List ℤ

noncomputable def contribution (g : Group) := poly g.2 * geometricProduct g.1
noncomputable def series (gs : List Group) : Series := (gs.map contribution).sum


end OpenMath.A299896.GeneratingFunction

namespace OpenMath.A299896.GeneratingFunction

open ChartCount

open scoped PowerSeries

private noncomputable def admissible (ds : List ℕ) (n : ℕ) :
    Finset (Fin ds.length →₀ ℕ) := by
  classical
  exact (Finset.finsuppAntidiag Finset.univ n).filter (fun l => ∀ i, ds.get i ∣ l i)

private noncomputable def weightedEquiv (ds : List ℕ) (base n : ℕ) (hb : base ≤ n)
    (hds : ∀ d ∈ ds, 0 < d) :
    {k : Fin ds.length → ℕ // base + weight ds k = n} ≃ ↥(admissible ds (n-base)) := by
  classical
  refine
    { toFun := fun k => ⟨Finsupp.equivFunOnFinite.symm (fun i => ds.get i * k.val i), ?_⟩
      invFun := fun l => ⟨fun i => l.val i / ds.get i, ?_⟩
      left_inv := fun k => ?_
      right_inv := fun l => ?_ }
  · have hk := k.property
    unfold weight at hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, ?_⟩
    · change ∑ i, ds.get i * k.val i = n-base
      omega
    · intro i
      exact Nat.dvd_mul_right _ _
  · have hl := Finset.mem_filter.mp (show l.val ∈
      (Finset.finsuppAntidiag Finset.univ (n-base)).filter (fun t => ∀ j, ds.get j ∣ t j) from
      l.property)
    have hsum := (Finset.mem_finsuppAntidiag.mp hl.1).1
    change base + ∑ i, ds.get i * (l.val i / ds.get i) = n
    simp_rw [Nat.mul_div_cancel' (hl.2 _)]
    rw [hsum]
    omega
  · apply Subtype.ext
    funext i
    exact Nat.mul_div_cancel_left _ (hds _ (List.get_mem ds i))
  · apply Subtype.ext
    ext i
    have hl := (Finset.mem_filter.mp (show l.val ∈
      (Finset.finsuppAntidiag Finset.univ (n-base)).filter (fun t => ∀ j, ds.get j ∣ t j) from
      l.property)).2
    exact Nat.mul_div_cancel' (hl i)

theorem weighted_shell_coefficient (ds : List ℕ) (base n : ℕ)
    (hds : ∀ d ∈ ds, 0 < d) :
    (shell ds base n : ℤ) = PowerSeries.coeff n (PowerSeries.X^base * geometricProduct ds) := by
  classical
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hb : base ≤ n
  · rw [if_pos hb]
    have hprod : geometricProduct ds = ∏ i : Fin ds.length, geometric (ds.get i) := by
      rw [geometricProduct, ← Fin.prod_ofFn]
      congr 1
      exact (List.ofFn_getElem_eq_map ds geometric).symm
    rw [hprod, PowerSeries.coeff_prod]
    simp only [geometric, PowerSeries.coeff_mk, Fintype.prod_boole]
    calc
      _ = ((admissible ds (n-base)).card : ℤ) := by
        exact_mod_cast (Nat.card_congr (weightedEquiv ds base n hb hds)).trans
          (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
      _ = _ := by
        convert! (Finset.sum_boole (R := ℤ) (fun t : Fin ds.length →₀ ℕ => ∀ i, ds.get i ∣ t i)
          (Finset.finsuppAntidiag Finset.univ (n-base))).symm using 3
  · rw [if_neg hb]
    have : IsEmpty {k : Fin ds.length → ℕ // base + weight ds k = n} :=
      ⟨fun k => hb (k.property ▸ Nat.le_add_right _ _)⟩
    simp [shell]

end OpenMath.A299896.GeneratingFunction

/-! Collect the disjoint chart contributions by their lists of ray costs
and their base distances. -/
namespace OpenMath.A299896.ChartAssembly

open ChartCount GeneratingFunction

variable {A V : Type*} [Fintype A]

/- The polynomial attached to one group records its counts of base vertices. -/
theorem base_polynomial (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) (j : Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a => label a = j), (PowerSeries.X : Series) ^ base a := by
  ext d
  rw [coeff_poly, h, map_sum]
  simp only [PowerSeries.coeff_X_pow, eq_comm (a := d), Finset.sum_boole, Finset.filter_filter]

/- Grouping the individual monomials times their geometric series gives
exactly the histogram expression with aggregated polynomial numerators. -/
theorem sum_by_histogram (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    (∑ a, (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1) =
      series gs := by
  have hlist : series gs = ∑ j : Fin gs.length, contribution (gs.get j) := by
    change (gs.map contribution).sum = _
    conv_lhs => rw [← List.ofFn_get gs, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hlist, ← Finset.sum_fiberwise Finset.univ label
    (fun a => (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1)]
  apply Finset.sum_congr rfl
  intro j _
  rw [contribution, base_polynomial gs label base h j, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

/- A chart parametrization, its distance formula, and the histogram of bases
suffice to identify the sphere generating function at every coefficient. -/
theorem sphere_series_of_histogram (G : SimpleGraph V) (root : V)
    (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (e : V ≃ Σ a, (Fin (gs.get (label a)).1.length → ℕ))
    (hpos : ∀ a d, d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist : ∀ x, G.edist root x =
      ↑(base (e x).1 + weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    PowerSeries.mk (fun n => ({x : V | G.edist root x = ↑n}.ncard : ℤ)) = series gs := by
  rw [← sum_by_histogram gs label base hcount]
  ext n
  rw [PowerSeries.coeff_mk, ncard_edist _ base G root e hpos hdist, Nat.cast_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => weighted_shell_coefficient _ _ _ (hpos a)


end OpenMath.A299896.ChartAssembly

/-! Candidate distances for the 4,269 lattice anchors of the hal net. For an
anchor cell we store its least distance in the top seven bits of its entry.
The low eight bits select one of 217 profiles shared among cells. Each
profile stores one three-bit increment for each of the 24 graph labels.
The finite Bellman and global translation arguments validate these data. -/

namespace OpenMath.A299274.HalTable

open HalData

private def offsetsBlock0 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x6db6db6d2492491248
  | 2 => 0x9100048a440325b292
  | 3 => 0x9102448a440325b292
  | 4 => 0x9110048a444325b292
  | 5 => 0x91000c8a440b25b292
  | 6 => 0x149200805216c9692
  | _ => 0x549210805216c9692

private def offsetsBlock1 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb624422110446492d2
  | 1 => 0xb624446910446592d2
  | 2 => 0xb624448910446592d2
  | 3 => 0xb6244222344464b2d2
  | 4 => 0xb6244222444464b2d2
  | 5 => 0xb624446a344465b2d2
  | 6 => 0xb624448a344465b2d2
  | _ => 0xb624446a444465b2d2

private def offsetsBlock2 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x92b68904828c8894d2
  | 1 => 0x92c8d10482d48894d2
  | 2 => 0x92c8d90482dc8894d2
  | 3 => 0x25db210885228c96d2
  | 4 => 0x6edb210885248c96d2
  | 5 => 0x92db210885248c96d2
  | 6 => 0x280295b0a0092e129a
  | _ => 0x710295b0a00b2e129a

private def offsetsBlock3 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x910295b0a00b2e129a
  | 1 => 0x280295b1c4092e329a
  | 2 => 0x280295b244092e329a
  | 3 => 0x710295b1c40b2e329a
  | 4 => 0x910295b1c40b2e329a
  | 5 => 0x710295b2440b2e329a
  | 6 => 0x494dc94125152149a
  | _ => 0x4a72494129952149a

private def offsetsBlock4 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4b7249412d952149a
  | 1 => 0x549692c152171169a
  | 2 => 0x5496b74152172169a
  | 3 => 0x5496c94152172169a
  | 4 => 0xb6268a2510446912da
  | 5 => 0x96b8d228808c8d12da
  | 6 => 0xb6b8d229108c8d12da
  | _ => 0x96b91a2c80949112da

private def offsetsBlock5 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb5948dad20044a12da
  | 1 => 0xb6268c6d10446a12da
  | 2 => 0xb6268dad20446a12da
  | 3 => 0x2894d5b0a00a4e12da
  | 4 => 0x7194d5b0a00c4e12da
  | 5 => 0xb594d5b1200c4e12da
  | 6 => 0x9626d590904c6e12da
  | _ => 0xb626d5b1204c6e12da

private def offsetsBlock6 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x96b8d470808c8e12da
  | 1 => 0x96b8d590908c8e12da
  | 2 => 0xb6b8d471108c8e12da
  | 3 => 0xb6b8d5b1208c8e12da
  | 4 => 0x29271d9410527212da
  | 5 => 0x29271db4a0527212da
  | 6 => 0x72271d9410547212da
  | _ => 0x96271d9490547212da

private def offsetsBlock7 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x72271db4a0547212da
  | 1 => 0xb6271db520547212da
  | 2 => 0x29b91d9410929212da
  | 3 => 0x96b91c7480949212da
  | 4 => 0x72b91d9410949212da
  | 5 => 0xb5948dae44044a32da
  | 6 => 0xb6268dae44446a32da
  | _ => 0xb594d5b2440c4e32da

private def offsetsBlock8 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x96b8d228828c8d14da
  | 1 => 0x96c8d22882d48d14da
  | 2 => 0x29cb622c02da9114da
  | 3 => 0x29cb622c82da9114da
  | 4 => 0x29cb622c12da9114da
  | 5 => 0x72cb622c02dc9114da
  | 6 => 0x72cb622c82dc9114da
  | _ => 0x96cb622c82dc9114da

private def offsetsBlock9 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x29271d9412527214da
  | 1 => 0x29272594129a7214da
  | 2 => 0x29cb647402da9214da
  | 3 => 0x29cb647412da9214da
  | 4 => 0x29cb659412da9214da
  | 5 => 0x72b91c7402949214da
  | 6 => 0x96b91c7482949214da
  | _ => 0x72b91d9412949214da

private def offsetsBlock10 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x72cb647402dc9214da
  | 1 => 0x96cb647482dc9214da
  | 2 => 0x72cb659412dc9214da
  | 3 => 0x29db6a2c85229116da
  | 4 => 0x29db6a2c15229116da
  | 5 => 0x72db6a2c85249116da
  | 6 => 0x96db6a2c85249116da
  | _ => 0x29db6c7415229216da

private def offsetsBlock11 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x29db6d9415229216da
  | 1 => 0x44100942d89124c693
  | 2 => 0x8d100942d89324c693
  | 3 => 0x91100942d89324c693
  | 4 => 0x44100b8ad89125c693
  | 5 => 0x44100c8ad89125c693
  | 6 => 0x8d100b8ad89325c693
  | _ => 0x91100b8ad89325c693

private def offsetsBlock12 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x8d100c8ad89325c693
  | 1 => 0x91100c8ad89325c693
  | 2 => 0x2149202897696ca893
  | 3 => 0x20a250264ad948c893
  | 4 => 0x20b498264b2148c893
  | 5 => 0x20b6d8264b2148c893
  | 6 => 0x21492029bb696cc893
  | _ => 0x2149202a4b696cc893

private def offsetsBlock13 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb6344221128c64a4d3
  | 1 => 0xb5a20242d68c44c4d3
  | 2 => 0xb6344222368c64c4d3
  | 3 => 0xb6344242d68c64c4d3
  | 4 => 0xb5a2048ad68c45c4d3
  | 5 => 0xb634448ad68c65c4d3
  | 6 => 0xb2c6890114d484a6d3
  | _ => 0xb6c68a2114d484a6d3

private def offsetsBlock14 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb2c6890514d488a6d3
  | 1 => 0xb2c8d10514d488a6d3
  | 2 => 0x44a20942d8d244c6d3
  | 3 => 0x8da20942d8d444c6d3
  | 4 => 0xb5a20a42d8d444c6d3
  | 5 => 0xb2344922c8d464c6d3
  | 6 => 0xb6344a42d8d464c6d3
  | _ => 0xb2c6890238d484c6d3

private def offsetsBlock15 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb6c68a2238d484c6d3
  | 1 => 0xb2c68922c8d484c6d3
  | 2 => 0xb6c68a22c8d484c6d3
  | 3 => 0xb5a20c8ad89445c6d3
  | 4 => 0xb5a20c8ad8d445c6d3
  | 5 => 0x8ec69001171c84a8d3
  | 6 => 0xb2c69101171c84a8d3
  | _ => 0x45d8d805176288a8d3

private def offsetsBlock16 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x45d8d905176288a8d3
  | 1 => 0x45d8d825176288a8d3
  | 2 => 0xb2d8d105171c88a8d3
  | 3 => 0x8ed8d805176488a8d3
  | 4 => 0x8ed8d905176488a8d3
  | 5 => 0xb2d8d905176488a8d3
  | 6 => 0x45db2109176a8ca8d3
  | _ => 0x45db2029176a8ca8d3

private def offsetsBlock17 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb2db210917648ca8d3
  | 1 => 0x8edb2109176c8ca8d3
  | 2 => 0x92db2109176c8ca8d3
  | 3 => 0x45345022cb1a64c8d3
  | 4 => 0x45345142db1a64c8d3
  | 5 => 0x8e345022cb1c64c8d3
  | 6 => 0xb2345122cb1c64c8d3
  | _ => 0x8e345142db1c64c8d3

private def offsetsBlock18 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xb6345242db1c64c8d3
  | 1 => 0x45c69022cb1a84c8d3
  | 2 => 0x8ec690023b1c84c8d3
  | 3 => 0xb2c691023b1c84c8d3
  | 4 => 0x8ec69022cb1c84c8d3
  | 5 => 0x45345026cb1a68c8d3
  | 6 => 0x45349826cb2268c8d3
  | _ => 0x45d8d8063b6288c8d3

private def offsetsBlock19 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x45d8d8263b6288c8d3
  | 1 => 0x45d8d826cb6288c8d3
  | 2 => 0xb2d8d1063b1c88c8d3
  | 3 => 0x8ec69026cb1c88c8d3
  | 4 => 0x8ed8d8063b6488c8d3
  | 5 => 0xb2d8d9063b6488c8d3
  | 6 => 0x8ed8d826cb6488c8d3
  | _ => 0x45db202a3b6a8cc8d3

private def offsetsBlock20 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x45db202acb6a8cc8d3
  | 1 => 0x28029db0a2512e249b
  | 2 => 0x480055aed6512a449b
  | 3 => 0x910055aed6532a449b
  | 4 => 0x28029db1c6512e449b
  | 5 => 0x48029db2d6512e449b
  | 6 => 0x91029db2d6532e449b
  | _ => 0x414e4b4a49932269b

private def offsetsBlock21 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2814e5b4a49932269b
  | 1 => 0x494e4b4a49952269b
  | 2 => 0x4a724b4a49952269b
  | 3 => 0x44105146d89929469b
  | 4 => 0x4410538ed8992a469b
  | 5 => 0x481055aed8992a469b
  | 6 => 0x911055aed8932a469b
  | _ => 0x911055aed89b2a469b

private def offsetsBlock22 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x24129cb258992e469b
  | 1 => 0x48129db2d8992e469b
  | 2 => 0x414e4b5c89932469b
  | 3 => 0x2814e5b5c89932469b
  | 4 => 0x2414e4b6589932469b
  | 5 => 0x2814e5b6589932469b
  | 6 => 0xb7294ca72951289b
  | _ => 0x20b7294ca72951289b

private def offsetsBlock23 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4b7294ca72951289b
  | 1 => 0x2149694ca76971289b
  | 2 => 0x549694ca76971289b
  | 3 => 0x24e394a6e132289b
  | 4 => 0x424e4b4a6e132289b
  | 5 => 0x4a72cb4a6e152289b
  | 6 => 0xb72b94a72952289b
  | _ => 0x4b72b94a72952289b

private def offsetsBlock24 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4b72cb4a72952289b
  | 1 => 0x5496cb4a72972289b
  | 2 => 0x5496b94a76972289b
  | 3 => 0x5496c94a76972289b
  | 4 => 0x2022994a5ae12d489b
  | 5 => 0x4422994adae12d489b
  | 6 => 0x20a2994a5ae14d489b
  | _ => 0x20b4994a5b214d489b

private def offsetsBlock25 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2024e14e5ae131489b
  | 1 => 0xb7294dcb2951489b
  | 2 => 0x20b7294dcb2951489b
  | 3 => 0x20b7294e5b2951489b
  | 4 => 0x2149694dcb6971489b
  | 5 => 0x2149694e5b6971489b
  | 6 => 0x20229b925ae12e489b
  | _ => 0x24229cb25ae12e489b

private def offsetsBlock26 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x44229b92dae12e489b
  | 1 => 0x48229db2dae12e489b
  | 2 => 0x24e395cae132489b
  | 3 => 0x424e4b5cae132489b
  | 4 => 0x2024e3965ae132489b
  | 5 => 0x4a72cb5cae152489b
  | 6 => 0x20a4e3965ae152489b
  | _ => 0xb72b95cb2952489b

private def offsetsBlock27 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4b72cb5cb2952489b
  | 1 => 0x20b72b965b2952489b
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def offsetsTree8_0 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock0 n
  | 1 => offsetsBlock1 n
  | 2 => offsetsBlock2 n
  | 3 => offsetsBlock3 n
  | 4 => offsetsBlock4 n
  | 5 => offsetsBlock5 n
  | 6 => offsetsBlock6 n
  | _ => offsetsBlock7 n

def offsetsTree8_1 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock8 n
  | 1 => offsetsBlock9 n
  | 2 => offsetsBlock10 n
  | 3 => offsetsBlock11 n
  | 4 => offsetsBlock12 n
  | 5 => offsetsBlock13 n
  | 6 => offsetsBlock14 n
  | _ => offsetsBlock15 n

def offsetsTree8_2 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock16 n
  | 1 => offsetsBlock17 n
  | 2 => offsetsBlock18 n
  | 3 => offsetsBlock19 n
  | 4 => offsetsBlock20 n
  | 5 => offsetsBlock21 n
  | 6 => offsetsBlock22 n
  | _ => offsetsBlock23 n

def offsetsTree8_3 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock24 n
  | 1 => offsetsBlock25 n
  | 2 => offsetsBlock26 n
  | 3 => offsetsBlock27 n
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def offsets (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => offsetsTree8_0 n
  | 1 => offsetsTree8_1 n
  | 2 => offsetsTree8_2 n
  | 3 => offsetsTree8_3 n
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock1 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x169280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock2 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x168880000000000000000000000000000000000000000168d00000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock3 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x166f80000000000000000000000000000000000000000000000005a16000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x16a9c0000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock6 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x2a110000000000000000000000000000000000000150d00000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock7 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x1529c0000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock9 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x159280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0x28250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock10 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x5a21000000000000000000000000000000000000000000000000000000005a36000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x28114e22000000000000000000000000000000000138d281a0000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x128880000000000000000000000000000000004a34000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock11 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0x27df0000000000000000000000000000000000000000000005016000000000000000000000000000000000000000000000
  | 4 => 0x156f80000000000000000000000000000000004aa7000000000000000000158580000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0x13a9c0000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x28538000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock12 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x5ab2000000000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock13 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x27250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock14 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2425484a909400000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xa84200000000000000000000000000000000000000000000000000005436000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x140840000000904400000000000000000000000000906800000005036000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x4a22904400000000000000000000000000000120d251a0000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x9044000000000000000000000000000000000241a0000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock15 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x23df00000000000000000000000000000000000000000240b0000000000000000000000000000000000000000000000000
  | 3 => 0x47be0000000000000000000000000000000000000240b0000000000000000000000000000000000000000000000000
  | 4 => 0x26df00008f7c000000000000000000000000000000000240b00009c2c00000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0x914f229e4538000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x25538000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock16 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x50b2000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x54b2000000000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock17 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x24a5494a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock18 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x464a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x434a869400000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x138840000000000000000000000000000000000000000000000004e36000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x25108000000108880000000000000000000000846800000004a36000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x4622884508880000000000000000000000000108d221a4636000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x1088800000000000000000000000000000211a0000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0
  | _ => 0x20110000000000000000000000000000004034000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock19 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x20110000000000000003a1f000000000000000806800000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0x42be0000000000000000000000000000000000000218b0000000000000000000000000000000000000000000000000
  | 4 => 0x245f45be857c000000000000000000000000000000000218b4616922c00000000000000000000000000000000000000000
  | 5 => 0x48be0000000000000000000000000040a7814e00000000000922c00000000000000000000000000000000000000000
  | 6 => 0x854f0a9e1538000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x22538000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock20 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x46b2000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x4ab2000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x4eb2000000000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock22 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2225444a889400000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x414a829400000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x24108000000000000003e4a7c94f92800000000000000241b0000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x24108000000000000000000000000000000000000000000004836000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x2410c4210000f889e1100000000000000000007868f8d00004436906c00000000000000000000000000000000000000000000000000000000
  | 5 => 0x8044f889e1100000000000000000000000f0d1f1a4036000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xf889e11000000000000000000000000001e1a3e34000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock23 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3a2270440000000000000000001c1a3a34000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0x3dbe00000000000000000000000000000000000001f0b0000000000000000000000000000000000000000000000000
  | 4 => 0x21df40be7b7c0000000000000000001c53800000000001f0b4116882c00000000000000000000000000000000000000000
  | 5 => 0x43be817cf6f80000000000000000003aa700000001f0b4116882c00000000000000000000000000000000000000000
  | 6 => 0x877c00000000000794ef29de538000000000000000000882c00000000000000000000000000000000000000000
  | _ => 0xfa9df53bea7000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock24 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x40b2000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x44b2000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x245948b2916400000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock25 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x5a42000159080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock26 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4650000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x3c4a7894f1280000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x42210000000000000007294e52800000000000000211b0000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x42217c42000000036576c94d929b25364c00000001f1b4236000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x42217c420001c1136220000000000000006c68e0d00003e36846c00000000000000000000000000000000000000000000000000000000
  | 6 => 0x1288400000007c42e889c1136220000000000000000000d8d1c1a3a367c6c00000004a36000000000000000000000000000000000000000000000
  | _ => 0x1c11362200000000000000000000001b1a3834000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock27 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3622000000000000000000000000003634000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x362268440000000301f603e000000034346c6800000000000000000000000000000000000000000000000000000000
  | 2 => 0x59b6000000000000000000000000003622000000000000000603e000000000000000d8d400000000000000000000000001685c0000000000000000000000
  | 3 => 0x6b7e000000000000000000000000000000d8580000000000000000000000000000000000000000000000000000
  | 4 => 0x156d80000000000000000003bbe717cd6f800000000000000000000000000d859c8b3c160000000000000000001585c0000000000000000000000
  | 5 => 0x777ce2f9ae000000000000000034a70000d859c8b3c16000000000000000000000000000000000000000000000
  | 6 => 0xeef800036bd6d4eda9db53b6a76d4edaa00003c16000000000000000000000000000000000000000000000
  | _ => 0xe29dc53b8a7000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock28 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3ab2000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x1f593eb27d6400000000000000000000000000000000000000000000000000000000
  | 2 => 0x215942b2856400000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0x1575c0000000000000000000000000000000004ab2000000000000000000158640000000000000000000000
  | 5 => 0
  | 6 => 0x59d7000000000000000000000000000000000000000000000000168640000000000000000000000
  | _ => 0

private def anchorRowsBlock29 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x1410a7210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x4942000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock30 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x24210000888400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x3c507ca000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x374a6e94dd29ba50000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x7842000000000006894d129a25000000000001e1b0000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x7842e08400000006296c5298a5314a00000001c1b3c36000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x7842e085a1132226044000000000006068c8d1a1b3836786c00000000000000000000000000000000000000000000000000000000
  | _ => 0x40210000e085a1132226044000000000000000c0d191a3436706c000201b0000000000000000000000000000000000000000000000000

private def anchorRowsBlock31 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x402100000001a1132226044000000000000000000181a3234686c00000004036000000000000000000000000000000000000000000000
  | 1 => 0x6044b88800000000000000171a3034000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x23db00000000000000000006044b8880000000563e00000002e346068000000000000000000240b8000000000000000000000000000000000
  | 3 => 0x13ed800000000000000000000006184000000000000000000000000000000c4ac0000000000000000000000a02e00000000000000000000000000
  | 4 => 0x26db48b6876c000000036be677cc2f800000000000000000000000000c459a0b37160000000220bc9179c2e00000000000000000000000000
  | 5 => 0x6d7ccef985f000000000001753aea70000c459a0b3716000000000000000000000000000000000000000000000
  | 6 => 0xdaf99df31bb614ec29d853b0a7614ec685a0b3716000000000000000000000000000000000000000000000
  | _ => 0x1b5f00000000ca9d953b2a7000000000003716000000000000000000000000000000000000000000000

private def anchorRowsBlock32 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1a5934b2696400000000000000000000000000000000000000000000000000000000
  | 1 => 0x1c5938b2716400000000000000000000000000000000000000000000000000000000
  | 2 => 0x21eb800000000001e593cb27964000000000000000000220c8000000000000000000000000000000000
  | 3 => 0x246b80000000000000000000000000205940b2000000000004919000000000000000000000000000000
  | 4 => 0x26eb80008fae000000000000000000000000000000000240c80009c3200000000000000000000000000
  | 5 => 0x4fd7000000000000000000000000000000000000000000000a03200000000000000000000000000
  | 6 => 0
  | _ => 0

private def anchorRowsBlock33 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x4942000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock34 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x24214642888400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x4342828400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x7c84f1080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1ba1000000000000000000072a000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xd950000324a6494c929925325068a0d9480000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xd88400000005e94bd297a52f4a00000001b1b0000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xd885910800058aeb1296252c4a5898000191b3636000000000000000000000000000000000000000000000000000000000000
  | _ => 0xd885910ae225844a88800000005474b0d171b32366c6c00000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock35 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x7442d885910ae225844a88800000000000a8d161a2e36646cd8d9d1b0000000000000000000000000000000000000000000000000
  | 1 => 0xd8840002e225844a88800000000000000151a2c345c6c0001b1b0000000000000000000000000000000000000000000000000
  | 2 => 0xd88400000005844a88941126234c3e992541a2a34586800000003638000000000000000000000000000000000000000000000
  | 3 => 0x23db42b67b6c000000000005844a88800000004c3e987c00000005468b0d400000000000f85e18bc817000000000000000000000000000000
  | 4 => 0x45b6816ceed9b5b31be5d7caefc000000000009aa800000000000b05978b32176e2ef05e08bc617000000000000000000000000000000
  | 5 => 0x48b6876c00000000000637cbaf95df00000000000145380000000b05978b3216000000000004417922e00000000000000000000000000
  | 6 => 0xc6f975f2bc05578aa9d553aaa7554eb05978b3216000000000000000000000000000000000000000000000
  | _ => 0x18df2ebe597ab29d653aca7594eb2a178b3216000000000000000000000000000000000000000000000

private def anchorRowsBlock36 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x31d7000000017592eb25d6400000003219000000000000000000000000000000000000000000000
  | 1 => 0x36d70000000195932b26564000000000006e3200000000000000000000000000000000000000000
  | 2 => 0x3bd70000db55b5936b26d64dac9b5936b30000f0640000000000000000000000000000000000000
  | 3 => 0x21ebc0d77bae0000000000000000001d5900000000f86608cc419000000000000000000000000000000
  | 4 => 0x246bc5d785ae000000000000000000000000000000000218cc619923200000000000000000000000000
  | 5 => 0x8fae00000000000000000000000000000000000004819000000000000000000000000000000
  | 6 => 0
  | _ => 0

private def anchorRowsBlock38 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x24210000888400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x4342828400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x7c84f1080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0xe509ba10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xd909a21324200000000000000068a000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x18a22f420000000000000005ea0c5400000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x1810ac545494a9295252a4a54a0b14981b0000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1810ac2100009d2d3a5274a4e94000161b3036000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock39 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x70420001810ac215044988922ba44a489898d141b2c36606c0001c1b0000000000000000000000000000000000000000000000000
  | 1 => 0xd085810ac21504498892110000000090d131a2836586cc0d9a1b0000000000000000000000000000000000000000000000000
  | 2 => 0x1810ac215044988921100000000000121a2634506cb0d981b0000000000000000000000000000000000000000000000000
  | 3 => 0xd6e185d2c210000988921122224240847d11a24344c68000161c312c6c2e00000000000000000000000000000000000000000
  | 4 => 0x23db42b67b6ce2d99db2eb6537e9b0921100000000847c0000000486a9cad50baf17682ee45df0bc317902e00000000000000000000000000
  | 5 => 0x816ceed9b5b31b60000a6f935f23c0000000011538000482c9c5950b0000642edc5de0bc117000000000000000000000000000000
  | 6 => 0x876c00000000000000000014df26be497a929d253a4a749509c5950b0000000000000000000882e00000000000000000000000000
  | _ => 0x29be4f769a9d353a6a74d4e9e8550b0000000000000000000000000000000000000000000000000

private def anchorRowsBlock40 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x53b0000145928b25164000150c8000000000000000000000000000000000000000000000000
  | 1 => 0x31d75daeb3556592cb25964b2c9659af19643200000000000000000000000000000000000000000
  | 2 => 0x36d767aec74985930b26164c2c985931a46832dc640000000000000000000000000000000000000
  | 3 => 0x3bd771aed760000000000000001a5900006c32e465e0c8000000000000000000000000000000000
  | 4 => 0x21ebc0d77bae0000000000000000001c59000000000001f0cc119883200000000000000000000000000
  | 5 => 0x85ae00000000000000000000000000000000000004319000000000000000000000000000000
  | 6 => 0x8fae00000000000000000000000000000000000000000903200000000000000000000000000
  | _ => 0

private def anchorRowsBlock41 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x159140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock42 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4650000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x7c84f1080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0xe509ba10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xd909a213242000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x18a12f42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x2c4254840000000000054a0b1400000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x2a214e8895292a5254a4aa09d4151e0000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock43 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2a214c42895d125224a4494894931b2a36000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x1710aa214c4288890111f4b3e9480e911b2636546cb8d80000000000000000000000000000000000000000000000000000
  | 2 => 0x1710aa214c4288890111e22000078d101a22364c6ca8d971b0000000000000000000000000000000000000000000000000
  | 3 => 0x2a214c4288890111e2238467124f1a2034446c98d951b0000000000000000000000000000000000000000000000000
  | 4 => 0xd6d985b2bb84d7488890111e223846707ce249e34406888e13962c17622ed85c0000000000000000000000000000000000000
  | 5 => 0x7b6ce2d99db2eb6536c92f90df9ec3000072a8e5500003e56885928baa175e2ed05dc8bbe17000000000000000000000000000000
  | 6 => 0xeed9b5b31b60000000125f21be3f767a9cf539ea73f42885928b00000000c85db8bbc17000000000000000000000000000000
  | _ => 0x24be438082f1053a0a7414e885928b0000000000000000000000000000000000000000000000000

private def anchorRowsBlock44 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x49ae8b5515922b245648acd28c8000000000000000000000000000000000000000000000000
  | 1 => 0x53ae9f4935926b24d649ac93d22a19000000000000000000000000000000000000000000000
  | 2 => 0x31d75daeaf61569aab25564aac95592c195e32c8640000000000000000000000000000000000000
  | 3 => 0x36d767aec35c00000000000bac975900006232d065b8c8000000000000000000000000000000000
  | 4 => 0x157240000000000000000003bd771aed75c00000000000000000000000000d865c8cbc190000000000000000001586c0000000
  | 5 => 0x7bae00000000000000000000000000000000000003e19000000000000000000000000000000
  | 6 => 0
  | _ => 0

private def anchorRowsBlock45 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x27228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x24a2c945000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock46 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2222c445888a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x3c507ca000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1ba1000000000000000000072a000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xd909a21324200000000000000068a000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x18a12f42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x2c42548400000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x4e849508000000000009d400000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock47 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x48a88909025204a40a089412290000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x48428084ea59d4a3a94754101e2436000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x282148428084e111a5734946930e1b2036486ca0d80000000000000000000000000000000000000000000000000000
  | 3 => 0x48428084e111a22304460e8d1a1c36406c90d80000000000000000000000000000000000000000000000000000
  | 4 => 0x48428084e111a2230445c80c1a1a34386c80d921c0000000000000000000000000000000000000000000000000
  | 5 => 0xd6d985b2bb64d6c86e0e611a2230445c80b8f9848346a74b110ba717582ec45db0c0000000000000000000000000000000000
  | 6 => 0x19db2eb6536c92d8fdf1cbe338062f0c5398a9342c745900ba517542ebc5da0b8000000000000000000000000000000000
  | _ => 0x1b5b31b6000000000001fbe397c6af4d539aa73550745900b00000000000190bb717000000000000000000000000000000

private def anchorRowsBlock48 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3fae7748e591cb23964769100c8000000000000000000000000000000000000000000000000
  | 1 => 0x49ae8761069a0b2416482c910ca519000000000000000000000000000000000000000000000
  | 2 => 0x21e4800000000000000000053ae9b5d26aa4b2496492c9259a7195432000000000000000000220d8000000000000000000
  | 3 => 0x2464c3c90000000000031d75daeaf5c00000000000a2c800000005832bc6590c80000000000220dc91b000000000000000
  | 4 => 0x26e4c8c98792000000036d767aec35c00000000000000000000000000c465a0cb7190000000220dc91b9c3600000000000
  | 5 => 0xd75c000000000000000000000000000001b0c8000000000000000000000000000000000
  | 6 => 0
  | _ => 0

private def anchorRowsBlock49 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x169140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0x28228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock50 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4645000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x4145828a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x1284c0000000000000000003c45788af1140000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x40130000000000037456e8add15ba28000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xd94c0003245648ac915922b25068a0d9440000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x18a1af420000000000000005ea0c5400000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x2c4254840000000000054a0b1400000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x4e849508000000000009d400000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock51 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3a06000000000000000488489090210000000089400000000000000000003a2e000000000000000000000000000000000000000000000
  | 1 => 0xc018000000000007d10ea1000000007540fa80000000000018170000000000000000000000000000000000000000000000000
  | 2 => 0x262100007884d2a184a30946140d291e36000098dc0000000000000000000000000000000000000000000000000000
  | 3 => 0x44427884d1096222a965528b1e1a363c6c88d80000000000000000000000000000000000000000000000000000
  | 4 => 0x12588000000000000000000000000007884d10962228444960a1a1636346c78d80000000000000000000000000128a00000000000000000000000
  | 5 => 0x3f6200000000000000047707ae8d1096222844488c92494342c6c68e0f962418000000000000000805000000000000000000000000000
  | 6 => 0xd6e585babb64d6c86d8e5b17bf29864b04955131e2a56605ce8ba2174e2eb06188c362d000000000000000000000000000000
  | _ => 0x2eb6536c92d8fdb00002f7c56eca5394a72b42605800020174a2ea85d78b8000000000000000000000000000000000

private def anchorRowsBlock52 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x31c900000000000000000005f60b6996b22d646064000000000000000000321b000000000000000000000000000000
  | 1 => 0x36c96392000000000003fae735cd6a9ab235646acce8ca01900000000000321b6e3600000000000000000000000000
  | 2 => 0x3bc96d92c724000000049ae875cfe91eb23d647ac8fd222194a320000000321b6e36f06c0000000000000000000000
  | 3 => 0x40c97792db258e4800053ae9b5d1ec000000008ac800024194e32a864000321b6e36f06e08d8000000000000000000
  | 4 => 0x45c98192ef25b64b1d75daeaf5c000000000009ac800000000000b06578cb21b6e36f06e08dc61b000000000000000
  | 5 => 0x27e480000000000000000000000c35c00000000000000000000000000000188d00000000000000000000001406c0000000
  | 6 => 0x1672400000000000000000000000000d7640000000000000017d8000000000000000361a000000000000000000000000005a1b
  | _ => 0

private def anchorRowsBlock53 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1fe700000000000000039b00000000000000007f4400000000000000000000000000
  | 1 => 0
  | 2 => 0x49ce000000000000000000000000000000000126880000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock54 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2422c845908a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x4345868a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x3e457c8af9140000000000000024180000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x728ae5140000000000000021180000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x4013000000000000000688ad115a22800000000001e180000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x7426d84c00000005e8abd157a2af4500000001b180000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x7026d04d809ac53548aa915522aa4554a0b1458180000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1709aa134e8695152a2a5454aa09d4151d8000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock55 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x48a68909022a04540a089412288000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xc018000000000007d0cea1000000007540fa80000000000018170000000000000000000000000000000000000000000000000
  | 2 => 0xc019583260600000000d21184200006140d280000000098b9597302e000000000000000000000000000000000000000000000
  | 3 => 0x2606420c7084c10954426944d40aa8184f386e84b93170000000000000000000000000000000000000000000000000
  | 4 => 0x6ec40000000000000007084c10942120ae41288291436306c70dc000000000000001c140000000000000000000000000000000000
  | 5 => 0x3f6272c4cd896b1000000000000c1094212044388871d1036286c60d800000000000b8a1a143a28805000000000000000000000000000
  | 6 => 0xd5897b1296247727adccdc14ba204438886900e48207054b0d0c1f18485aa8a18143628000000000000000000000000000000
  | _ => 0x2bb94d6e86d8e5b17b6257c3f0075e0ea9202c4c5cc0b9d1744309c616168000000000000000000000000000000000

private def anchorRowsBlock56 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x53929324fe4800000004b5c86a90b221664c6400000004036946d50e0000000000000000000000000000000000
  | 1 => 0x5d92a7252649fc900005f5cae914b229645690c0c80004036946d50daf1b000000000000000000000000000000
  | 2 => 0x6792bb254e4a4c93fae735ccec18d3316462c8d0c9d194036946d50daf1b683600000000000000000000000000
  | 3 => 0x3dc97192cf25764a9c949ae875cf6b8000396472c80001f1a4432946d50daf1b6836e46df0d8000000000000000000
  | 4 => 0x23e4c2c97b92e3259e4aec953ae9b5d1ec8000000082d0000000048349c6950daf1b6836e46df0dc31b903600000000000
  | 5 => 0x47c98592f72400000000000af654ea0000000096c12d800000000a69560d000000000001f0dc31b903600000000000
  | 6 => 0x8f9200000000000000000017e72dce0000000155800000000b6897d10000000000000000000903600000000000
  | _ => 0x1ae733ce000000017d82fb0000000019d135a2000000000000000000000000000000

private def anchorRowsBlock57 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x39ce6f9c0000000000000000001bd139a2000000000000000000000000000000
  | 1 => 0x3fce0000000000000000000000000000007f4400000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock58 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x5a30000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x5430000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x4e30000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x4830000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x36556c8ad915b22b64700000001f184230000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x628cc5158a2b14500000001c183c30000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xd84c000000058aab115622ac45588e00019183630000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1809ac1300009d193a2a7454e8a00016183030000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock59 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1709aa134c268955122a245448a89453182a30000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x28134826804cea31d453a8a754101da430000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x26134426784cd299845308a6140d289e30000098c40000000000000000000000000000000000000000000000000000
  | 3 => 0x2606420c704cc099543268a4d40aa8184e386284b93170000000000000000000000000000000000000000000000000
  | 4 => 0x2606420c7018b83930720843940828134d2e5c70b9097262f000000000000000000000000000000000000000000000
  | 5 => 0x16b1276242c47018b8312211c422d2c5a80e4f246e5cb8e17a2285050b8a00000000000000000000000000000000000000
  | 6 => 0xd5897b1296246c47588bb112211c42288842c0a361c6c48e4c141e284850a8a18143628000000000000000000000000000000
  | _ => 0x2b624ac47d88cdc94b71f702b0c460891e16584060a8c1a2d405098a16140000000000000000000000000000000000

private def anchorRowsBlock60 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x8730e6517c92592375c5e90ab21748386c98d981c3a3888fc0000000000000000000000000000000000000
  | 1 => 0x57989b290e49cc92f924b5c7ec0ed31d64406498d981b3a36887138e2c3f000000000000000000000000000000
  | 2 => 0x35cc6194af25364a1c939925f5ca6b92d525644ad4a8d181b3a36886d38dac1c6238d8fc0000000000000000000000
  | 3 => 0x6b92c3255e4a6c94392735ccec97d62d685ad4bd89a1a3a3a886d38dac1b6236d8700000000000000000000000
  | 4 => 0xd725864abc94d928764fea1dce379e6ec0dd89da23f4a887538eac1b6236d86c0000000000000000000000
  | 5 => 0x1ae4b0c9579600012e723ce439c82c105821a2474496880002c1d623ad86c0000000000000000000000
  | 6 => 0x35cb000000015e729ce4f9c973d2d825b14f44a6895d100000000d8740000000000000000000000
  | _ => 0x2fce5b9c000000000000000b6897d10000000000000000000000000000000000

private def anchorRowsBlock61 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x35ce0000000000000000000000000035a2000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock62 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x904a00000005030000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x200a0000000000000000000844a00000004a30000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x24098000000000000000000000000000000000784af8940004430906000000000000000000000000000000000000000000000000000000000
  | 5 => 0x42137c26000000036140000000000000006c4ae0940003e30846000000000000000000000000000000000000000000000000000000000
  | 6 => 0x7826e04da0a0000602800000000000604ac895a183830786000000000000000000000000000000000000000000000000000000000
  | _ => 0xd84d909ae145828a8500000000544eb09571832306c6000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock63 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1809ac135028985122aa445488e98954182c3060600001c180000000000000000000000000000000000000000000000000
  | 1 => 0x2a134c26885100a1f463e8a809d11826305460b8c00000000000000000000000000000000000000000000000000000
  | 2 => 0x4826804ce0a1a55348a691ce1820304860a0c00000000000000000000000000000000000000000000000000000
  | 3 => 0x784cd0996142a8c5514b1d9a303c6088c00000000000000000000000000000000000000000000000000000
  | 4 => 0x704cc09941320aa41148289430306070c40000000000000000000000000000000000000000000000000000
  | 5 => 0x7018b8312131c262d185a80e4e24625cb8e178000000000000000000000000000000000000000000000000
  | 6 => 0x23b1416276c4d5897b1296246c47588bb112061a0e241c328094d1a5c48bcc141e284850a8a18143628785108a24140000000000000000000
  | _ => 0x7ac4dd898b12b624ac47d88cb113621ac42084211043c107238a0a141a28405098a161432287050f8a00000000000000000000000

private def anchorRowsBlock64 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x19b32d664ecc8598db315661f982b282ec04d30c382c7081f963d387a88f541eae3d687a00000000000000000000000000
  | 1 => 0xf599bb3316656cc9598fb319cc29943f2456b88d5116a2c7480e151c347e80f531eac3d000000000000000000000000000000
  | 2 => 0x8ecd0599db335665ecca5991e61eca339253247ec8dd6196a36c480e951d34387c7121faa3d607ad8f40000000000000000000000
  | 3 => 0x23c93d92672caea13ce239e46c49d115a6343a7c7520e000000000000000403d000000000000000
  | 4 => 0x47967f20de719ce2f9c5ac0bd119a237467e9920e8000000000000000000000000000000000
  | 5 => 0x539097110e71fce3b9c6f3cdd89da23f44868d2d1a9a6000000000000000000000000000000
  | 6 => 0x5f88af113e725ce479c00000000000474496893d1aba35f4600000000000000000000000000
  | _ => 0x6b8800016e72bce539c000000000000000a6895d12da30000d68c0000000000000000000000

private def anchorRowsBlock65 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3fc4000000019e731ce5f9c00000000000000000017d131a2674600000003fa3000000000000000
  | 1 => 0x37ce6b9c000000000000000000000035a26f4400000000000000000000000000
  | 2 => 0x3dce779c000000000000000000000000007744f6880000000000000000000000
  | 3 => 0x839c00000000000000000000000000000106880000000000000000000000
  | 4 => 0x8f9c00000000000000000000000000000000023d10000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock66 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x168940000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x150940000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x5a13000000000000000000128500000000000000000000000000138968128000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0xa827404c0000000000000000000000000000000000000000120965128000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x1384e509c6140000000200a000000000000000000000010896212c630000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x2409c4138028f8500003a140000000000000000000f095f12c030000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x42137c26e851c0a36146828000000000000000d895c12ba307c6000000004a30000000000000000000000000000000000000000000000
  | _ => 0x7826e04da0a32146028b85000000000000c095912b430706000020180000000000000000000000000000000000000000000000000

private def anchorRowsBlock67 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xd84d909ae145828a85000000000000a895612ae306460d8c1d180000000000000000000000000000000000000000000000000
  | 1 => 0x1809ac135028985120a000000009095312a8305860c0c1a180000000000000000000000000000000000000000000000000
  | 2 => 0x2a134c26885100a1e1400007895012a2304c60a8c17180000000000000000000000000000000000000000000000000
  | 3 => 0x4826804ce0a1a143028609cd129c30406090c00000000000000000000000000000000000000000000000000000
  | 4 => 0x784cd09961428284958a129630346078c00000000000000000000000000000000000000000000000000000
  | 5 => 0xc099413202838507139030286060c00000000000000000000000000000000000000000000000000000
  | 6 => 0x5962a6c5358a3b1416276c4d5897b1296246c47588bb112131c26285042b0a301c6048ccc141e284850a8a18143628785108a24144e28a85168a00000000
  | _ => 0x13d8a4b143627ac4dd898b12b624ac47d88cb113621ac4204c20a043b106638a0a141a28405098a161432287050f8a22144a28a05000000000000

private def anchorRowsBlock68 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x45667ecce5999b32d664ecc8598db315661ecc25981b30001087a28f481e963d387a88f541eae3d687ae8f601ec63d000000000000000
  | 1 => 0x27b3496686ccf599bb3316656cc9598fb3196626cc35983e683d4074c20fc71e943d347a80f531eac3d647ae0f5f1e8000000000000000000
  | 2 => 0x1659a9b34d668ecd0599db335665ecca5991b31d662ecc47346e409ce0fa2268c6d3123f307a78f521eaa3d607ad8f40000000000000000000000
  | 3 => 0x5f209e20fce1b9c36887d193a32f4c000000000005c7ad0f5d1ec03d000000000000000
  | 4 => 0x7710ce215ce279c47449d115a33346768c0000000000000000000000000128f40000000
  | 5 => 0x8f10fe21bce339c5f38bd119a237467e8d1d18000000000000000000000000000000000
  | 6 => 0x5b88a7112e221ce3f9c77380001da23f44868d2d1a9a35b4600000000000000000000000000
  | _ => 0x6788bf115e227ce4b9c8f380000000474496893d1aba35f46ce8c0000000000000000000000

private def anchorRowsBlock69 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x7388d7118e22dce579ca73800000000000a6895d12da36346d68dcd18000000000000000000
  | 1 => 0x7f880001be233ce639cbf380000000000000017d131a26746de8c0003fa3000000000000000
  | 2 => 0x49c400000001ee239ce6f9cd73800000000000000000035a26f44e68ded180000001268c0000000
  | 3 => 0x3fce7b9cef3800000000000000000000007744f689fd18000000000000000000
  | 4 => 0x45ce879d073800000000000000000000000001068a1d145a3000000000000000
  | 5 => 0x939d1f380000000000000000000000000000023d149a2000000000000000
  | 6 => 0x9f9d37380000000000000000000000000000000004da29f4400000000000
  | _ => 0x14f380000000000000000000000000000000000000a74400000000000

private def anchorRowsBlock70 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x167380000000000000000000000000000000000000000166880000000
  | 1 => 0
  | 2 => 0
  | 3 => 0x280a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x4a14902800000000000000000000000000000000024128000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x882908500000000000000000000000000000021128000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x240980000000f851e0a000070280000000000000000001e12be25000000000000000000000000000000000000000000000000000000000000
  | _ => 0x42137c260001c0a361400000000000000000000001b12b825000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock71 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x7826e04da0a32146028b850000000000000001812b225686000000004030000000000000000000000000000000000000000000000
  | 1 => 0xd84d909ae145828a85140a000000000001512ac255c600001b180000000000000000000000000000000000000000000000000
  | 2 => 0x1809ac135028985120a221400000001212a6255060b0c18180000000000000000000000000000000000000000000000000
  | 3 => 0x2a134c26885100a1e14382a7104f12a025446098c15180000000000000000000000000000000000000000000000000
  | 4 => 0x4826804ce0a1a1430285c48c129a25386080c12190000000000000000000000000000000000000000000000000
  | 5 => 0x7a18d0996142828485492094252c6068c8f94a40a000000000000000000000000000000000000000000000
  | 6 => 0x23b1416276c4d5897b12962470e7a04cc01486202838506890e40206454a4d051f0a4854a8a18143628785108a24140000000000000000000
  | _ => 0x7ac4dd898b12b624ac47d88cc394811f002a28444091016524028a851a2a405098a161432287050f8a00000000000000000000000

private def anchorRowsBlock72 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x19b32d664ecc8598db315661f3e2a602ce84930c1c2c3881f163d387a88f541eae3d687a00000000000000000000000000
  | 1 => 0xf599bb3316656cc9598fb3196626cc35983d0039406da20f871e943d347a80f531eac3d647ae0f5f1ec43d947b40f40000000
  | 2 => 0x8ecd0599db335665ecca5991b31d662ecc459c63288630ac22184681923d307a78f521eaa3d607ad8f5e1ec23d907a00000000000
  | 3 => 0x36ce59948e38dc6155829846d712052e0670f511ea83d5c7a00000000000000000000000000
  | 4 => 0x6f1cbe213c41fa03d747d793a32f467014000000000000001c1e8000000000000000000
  | 5 => 0x8710ee219c42b9c52b0a2e95a33346768d0d18000000000000000000000000000000000
  | 6 => 0x9f111e21fc4379c6740cae99ad37467e8d1d1a7a3000000000000000000000000000000
  | _ => 0xb7114e225c4439c7f38f561e5d3f44868d2d1a9a35b4600000000000000000000000000

private def anchorRowsBlock73 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x6f8800017e22bc44f9c97391e8235d475a96893d1aba35f460001bd18000000000000000000
  | 1 => 0x1ae231c45b9caf394e700000000a6895d12da36346d68c0000000000000000000000
  | 2 => 0x1de237c4679cc7397e70000000000017d131a26746de8ddd18000000000000000000
  | 3 => 0x20e23dc40000df39ae700000000000000035a26f440001ed1c1a3000000000000000
  | 4 => 0x23e243c40000f739de700000000000000000007744f68800043a38f4600000000000
  | 5 => 0x49c4000000020e70000000000000000000000106880000000934600000000000
  | 6 => 0x4fc4000000023e70000000000000000000000000023d1000000013e8c0000000
  | _ => 0

private def anchorRowsBlock74 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x168500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x2a0a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x4e14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x902800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x108500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0xf851e0a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock75 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1c0a3614000000000000000000000000003625000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x321460280000000000000000001712b025000000000000000000000000000000000000000000000000000000000000
  | 2 => 0xd84c00000005828a85000026154c229905412aa25584a00000003632000000000000000000000000000000000000000000000
  | 3 => 0x18432c130000985120a000042248445112a4254c4a000161931296c1200000000000000000000000000000000000000000
  | 4 => 0x2b804d0c885100a1e14382a7044e209e25404a88c9394ac096212d8240000000000000000000000000000000000000
  | 5 => 0x4cfe8600e449a1430285c48b889840344c74a5104a7095812c425b050000000000000000000000000000000000
  | 6 => 0xd61d840ab7f4cfe85fce3f978429144a2093893102a486024e84a2094e12b029885362a000000000000000000000000000000
  | _ => 0x2b874d0285fce3f977f25063e1473f0e7020104c24c049d0944149c296150000000000000000000000000000000000

private def anchorRowsBlock76 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x867ce4c1797252e36705c90a7716d43834986980e3a1c88f80000000000000000000000000000000000000
  | 1 => 0x56cc9598fb3199f29303e5c54e089a10f42c3c807150e347c80f531eac3d647ae0f5f1e8000000000000000000
  | 2 => 0x35665ecca5991b31d662ecc46806c8898d0f2025b06b6923e307a78f521eaa3d607ad8f5e1ec23d907b38f6a1eda3d
  | 3 => 0xb5993b3216636ce59948cb0d9514e629846bd92042e0670f40000000000000000000000000000000000000
  | 4 => 0x256740ca6d90b3212631eb235787b092612e047009081a63d000000000000000000000000000000
  | 5 => 0x4ac88190de397c62956497092f14612f5c70150812602000000000000000000000000000000
  | 6 => 0x971c0001dc4338a5d70bae1760335e768c0002605000000000000000000000000000000
  | _ => 0x23c43f8872b0e2e1c5c38c07e8d1d18000000000000000000000000000000000

private def anchorRowsBlock77 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x29c44b8887410ae215c42ba86bd2d1a9a3000000000000000000000000000000
  | 1 => 0x2fc457880001356265c4cb899740002ba35f4600000000000000000000000000
  | 2 => 0x35c4638800015e82b5c56b8ad755d680006346d68c0000000000000000000000
  | 3 => 0x3bc46f88000000030ac60b8c17182e80000000de8ddd18000000000000000000
  | 4 => 0x41c47b88000000035d06ab8d571aaeb5ad00000001ed1c1a3000000000000000
  | 5 => 0x47c40000000000000000000000000000000000000000000008f4600000000000
  | 6 => 0x4dc40000000000000000000000000000000000000000000000001368c0000000
  | _ => 0x53c4000000000000000000000000000000000000000000000000000029d18000

private def anchorRowsBlock78 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x59c40000000000000000000000000000000000000000000000000000000059a3
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x902800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x108500000000000000000000000000000000004025000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock79 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1e0a000000000000000000000000001c12ba25000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x36140000000000030116022000000034256c4a00000000000000000000000000000000000000000000000000000000
  | 2 => 0x7b0000000000000602800000000000562200000002e25604a00000000000000000024048000000000000000000000000000000000
  | 3 => 0xe1fd9c000005828a85000000004c2298440000000544ab09800000000000f826184c809000000000000000000000000000000
  | 4 => 0x19bfae7f53089a2520a0000000084440000000484c9c91504af096812e425f04c309901200000000000000000000000000
  | 5 => 0x52fe920d0c21e8a000071c4e3880003e488821284aa095e12d025c84be09000000000000000000000000000000
  | 6 => 0x7afee1fd9bf800000000000fc19c83330a61f8c37187034107421004a5095412bc25a048000000000000000000000000000000000
  | _ => 0x19bfae7f52fe000000000002f0655f4a37146e2ad0602000020094a12a8257848000000000000000000000000000000000

private def anchorRowsBlock80 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x532e925cfcb800000004a7084d107720f04c2c0000000401a94355070000000000000000000000000000000000
  | 1 => 0x573e9a610cb9c972f2e4a707ce8e931cee402c986980d3a1a88393872c3e000000000000000000000000000000
  | 2 => 0x35665ecca5991cf9e98332e525c7cf0d9b18f435d8807950f341c7c3921f2a3d607ad8f5e1ec23d907a00000000000
  | 3 => 0x1fb3396666ccb598000000000005e449c58f8d1b1a35a47b6136c2eda00000000000000000000000000000000000000000
  | 4 => 0x6ecc0000000000000006e58bc5938b1f1e3d6c7be136c2ed870100000000000000000000000000000000000000
  | 5 => 0x4ac88190dcb179528e4496892f14612ef670110812602000000000000000000000000000000
  | 6 => 0x2f6454c89590000000032b25d64000175e32c2000000026025604c0080000000000000000000000
  | _ => 0x5ec8000000000003d567164000000038bc798400000000000c0080000000000000000000000

private def anchorRowsBlock81 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x478a8564fae1f5c3ebc85811d78000000000000000000000000000000000
  | 1 => 0x53889aad22e245c48b8917933029a3000000000000000000000000000000
  | 2 => 0x5f88af154ae295c52b8a5714b02baf5f4600000000000000000000000000
  | 3 => 0x6b8800000002e5c5cb8b97172e00000000d68c0000000000000000000000
  | 4 => 0x77880000000000066b8cd719ae000000000001dd18000000000000000000
  | 5 => 0x8388000000000000000e171c2e00000000000000041a3000000000000000
  | 6 => 0x8f88000000000000000f571eae3d5c0000000000000008f4600000000000
  | _ => 0x212e425c000000000000000000000000000000

private def anchorRowsBlock82 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x23ae475c8eb800000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x4a25000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock83 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3a11000000000000000804a00000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x457f0000000000036140000000000000006022000000000000000d8980000000000000000000000000168240000000000000000000000
  | 3 => 0xedfc00033846112000000000000000000000000000000c4900000000000000000000000a01200000000000000000000000000
  | 4 => 0x31835d06ae100000000000099c400000000000b02178432096e12f026084c609000000000000000000000000000000
  | 5 => 0xa60d341800000000001137000048109c2150400006412dc25e04c109000000000000000000000000000000
  | 6 => 0x457f0000000000000000000000000021833efa79b8f371e6e3ed0882128400000000c825b84bc09000000000000000000000000000000
  | _ => 0xedfc000000000000000000000039066a08d371a6e34de7421004000000000001904b709000000000000000000000000000000

private def anchorRowsBlock84 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x319700000000000000000005e74b4996772cee602c000000000000000000320d000000000000000000000000000000
  | 1 => 0x5d2ea65d24b9f9700005e70ac9147728ee55a8c058000401a9435506af0d000000000000000000000000000000
  | 2 => 0x359f6130ae5d34ba197392e5e70a4e129a24ee49e8a86180d3a1a8835386ac0e621cd8f80000000000000000000000
  | 3 => 0x1fb300000000000000023973d2e6664aca138d231c45d89b4956d341e7c3d2070000000000000000000000000000000000
  | 4 => 0x1259800000000000000000000000000762ccc5958d271a46409b4956c32d875b00000000000000000000000000000000000000
  | 5 => 0x862cec5998b2b1a51cca2d956c32d875b00000000000000000000000000000000000000
  | 6 => 0x96580001d8b33185d68bad175f32f875b10b62604000000000000000000000000000000
  | _ => 0x5ec8000000000003ce47164000000038bc798400000000000c0080000000000000000000000

private def anchorRowsBlock85 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3964000000000000000000085640000000000085780000000000000000003a02000000000000000
  | 1 => 0x996400000000000000132f0000000000000000000000000000000000
  | 2 => 0xad654ac8000000000014af2b60000000000000000000000000000000
  | 3 => 0xc2ad72c8000000000000002e5e60c000000000000000000000000000
  | 4 => 0xd7159acb15c62b8c5718ae315e66c0d6bc0000000000000000000000
  | 5 => 0x6cb8d971b2e365c000000000000000000000000000000
  | 6 => 0xed71dae3b5c000000000000000000000000000000
  | _ => 0x202e405c000000000000000000000000000000

private def anchorRowsBlock86 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x455c000000000000000000000000000000
  | 1 => 0
  | 2 => 0x9eb800000000000000000000000000
  | 3 => 0
  | 4 => 0x165700000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock87 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x1ec20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1dc1b8830000000000000000000000000000000000d8200000000000000000000000000000000000000000000000000000
  | 4 => 0x6706000000000000000000000000000000c421a04370800000002204c9099c1200000000000000000000000000
  | 5 => 0x143700000000b0217843208000000000004409921200000000000000000000000000
  | 6 => 0x2683490491b9237246e48de9c215040000000000000000000881200000000000000000000000000
  | _ => 0x430a81f9037206e40dc88212840000000000000000000000000000000000000000000000000

private def anchorRowsBlock88 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3f387648e3b9c7738ee75a90058000000000000000000000000000000000000000000000000
  | 1 => 0x3697632e0000000000000007270d4d1a7734ee69e0e85800000000000000320d6e1a00000000000000000000000000
  | 2 => 0x672eba5d4cba4973f387270cce989330ee61dcd059d0b401a9435506af0d681a00000000000000000000000000
  | 3 => 0x6b2ec25d5cba697432e7270ccf179b2cf259e8bbb1a0c3a1e8835386ac0d621ad8380000000000000000000000
  | 4 => 0x47327e44dc6998d2f1a59d4bb4996936d87db52078000000000000000000000000000000000
  | 5 => 0x8e2cfc59b8d331a5e34bb4996936d87db11b60000000000000000000000000000000000
  | 6 => 0x9e2d1c59f8b371a663ccad997436d87db11b60000000000000000000000000000000000
  | _ => 0x238b3f1671cce2d1c5a38be7db11b6276c000000000000000000000000000000

private def anchorRowsBlock89 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x47188564fad00003ebc857d1be0000000000000000000000000000000000
  | 1 => 0x996400000000000000132f0000000000000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0x19ac800000000000000000066bc00000000000000000000000000
  | 5 => 0x1c2c80000000000000000000000e1780000000000000000000000
  | 6 => 0x1eacbb590000000000000000000ed79eb00000000000000000000
  | _ => 0

private def anchorRowsBlock90 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x21ae435c86b800000000000000000000000000
  | 1 => 0x485c90b800000000000000000000000000
  | 2 => 0x9ab800000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock91 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x1160c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1f040000000000000000000000000000000000000000000000000
  | 4 => 0xd821c843c08000000000000000000158240000000000000000000000
  | 5 => 0x17372e6e0000c421a043708000000000000000000000000000000000000000000000
  | 6 => 0x2b8554fca9b95372a6e54dcb0217843208000000000000000000000000000000000000000000000
  | _ => 0x29834efa99b9337266e4cdc9da15040000000000000000000000000000000000000000000000000

private def anchorRowsBlock92 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x49388a6913ba27744ee89e12858000000000000000000000000000000000000000000000000
  | 1 => 0x8675049a07740ee81dd1058000000000000000000000000000000000000000000000000
  | 2 => 0x3b976d2ec65c000000000008670fc91e773cee79dcfb5220b00000000000320d6e1af0340000000000000000000000
  | 3 => 0x3d97712ece5d74ba99749388670f4e000038ee71dc0001f0c44169435506af0d681ae435f068000000000000000000
  | 4 => 0xd65d84bab974d2e8678fca1d8d371c6dd4dbb1d693ed6883d387ac0d621ad8340000000000000000000000
  | 5 => 0x5322962d0c69f8d3b1a6e38dbb1d693ed285b12b6296d000000000000000000000000000000
  | 6 => 0x5b16a62d2c5a18d3f1a76340001d693ed285b12b6296c000000000000000000000000000000
  | _ => 0xb62d4c5a58b431a7e34f399e5b3ed285b12b6296c000000000000000000000000000000

private def anchorRowsBlock93 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x298b4b16863d0ad215a42b685f12b6296c5ad800000000000000000000000000
  | 1 => 0x531699c922d00000000917932fa96c5ad800000000000000000000000000
  | 2 => 0xad654ac8000000000014af2b5f000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock94 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x455900000000000000000000000000455e000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x155700000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock95 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x24040000000000000000000000000000000000000000000000000
  | 3 => 0x21840000000000000000000000000000000000000000000000000
  | 4 => 0x1c37000000000001f044108881000000000000000000000000000000000000000000
  | 5 => 0x346e0000d821c843c08000000000000000000000000000000000000000000000
  | 6 => 0x19c1b17d60dcc1b9837306e60dcc5a1a043708000000000000000000000000000000000000000000000
  | _ => 0x2e835904b1b96372c6e58dcb1bd7843208000000000000000000000000000000000000000000000

private def anchorRowsBlock96 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x533a000143ba87750ee00015058000000000000000000000000000000000000000000000000
  | 1 => 0x53389e4933ba6774cee99dd3b52a0b000000000000000000000000000000000000000000000
  | 2 => 0x21cb800000000000000000000009a7124d247748ee91dd23c270b000000000000000000000022068000000000000000000
  | 3 => 0x4097772eda5d8cb800053389a70000000044ee000000000004e16a82c000320d6e1af0360868000000000000000000
  | 4 => 0x23cbc2977b2ee25d9cbae9753389a711cf0000000081e4000000048189c31506af0d681ae435f06c30d901a00000000000
  | 5 => 0x1acbb097573200012c6a38d000081d503a800046d295a40002c0f621ed8340000000000000000000000
  | 6 => 0x5f16ae2d3c6a58d471a8634000216946d295a53b62b6c5ed800000000000000000000000000
  | _ => 0x6716be2d5c5a78d4b1a8e34000000046d295a53b62b6c5ed800000000000000000000000000

private def anchorRowsBlock97 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x6f1600017c5ab8b4f1a96351c7800046e895a53b62b6c5ed800000000000000000000000000
  | 1 => 0x2f8b57160001339a65a4cb4996c0002b6c5ed800000000000000000000000000
  | 2 => 0x5f16ae314ad295a0000a5694afab7c5ed8cdb1bb60000000000000000000
  | 3 => 0xc1c972c8000000000000002e5e60be00000000000000000000000000
  | 4 => 0x19ac800000000000000000066bc00000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock99 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0x24040000000000000000000000000000000000000000000000000
  | 4 => 0x21844608921000000000000000000000000000000000000000000
  | 5 => 0x3a6e00000001f044108881000000000000000000000000000000000000000000
  | 6 => 0x1c41b6826cdcd9b9b37366e6cdcd9bc0003c08000000000000000000000000000000000000000000000
  | _ => 0x33850000c9b9937326e000000000003708000000000000000000000000000000000000000000000

private def anchorRowsBlock100 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x319c0000000173bae775cee0000000320b000000000000000000000000000000000000000000000
  | 1 => 0x5d38b26963bac7758eeb1dd63c2f0b000000000000000000000000000000000000000000000
  | 2 => 0xae75549aa7754eea9dd53bac0b000000000000000000000000000000000000000000000
  | 3 => 0x244bc39700000000000000000000000000000050ee0000000000000000000000000000000002206c90d000000000000000
  | 4 => 0x4597812eee5db4bb19c5d38ae700000000000099dc00000000000b02d785b20d6e1af036086c60d000000000000000
  | 5 => 0x4797852ef65c00000000000ae794ca0000000095d52ba80000000a5ad606000000000001f06c30d901a00000000000
  | 6 => 0x3599000000015c6a98d000096392baa5760000a5a55b480000000d83c0000000000000000000000
  | _ => 0x6b1600016c6ab8d531a9e3400000004ed2a5a55b4ad6c62d8d5b00000000000000000000000

private def anchorRowsBlock101 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x7316d62d8c5ad8d571aa63400000000000a5a55b4ad6c62d8d5b00000000000000000000000
  | 1 => 0x1ac5b18b5b1aae354c680000000a5a55b4ad6c62d8d5b00000000000000000000000
  | 2 => 0x358b631600015c7ab5a0000ad6d5ba00000000d5b00000000000000000000000
  | 3 => 0x6b1600000002e5a0000000172d00000000d5b1cb60000000000000000000
  | 4 => 0xd6319acb15a00000000000315e66bed5f00000000000000000000000
  | 5 => 0x1c2c80000000000000000000000e1780000000000000000000000
  | 6 => 0
  | _ => 0

private def anchorRowsBlock103 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0x5008000000000000000000000000000000000000000000000
  | 4 => 0x240400009c1000000000000000000000000000000000000000000
  | 5 => 0x406e80dc00000000000921000000000000000000000000000000000000000000
  | 6 => 0x1ec2800078dcf1b9e370000000000000000000881000000000000000000000000000000000000000000
  | _ => 0x1dc180000000e1b9c37386e000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock104 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1a3bb47768ee00000000000000000000000000000000000000000000000000000000
  | 1 => 0x673a0000000327764eec9dc000340b000000000000000000000000000000000000000000000
  | 2 => 0x6738c64983bb07760eec1dd83bb16a681600000000000000000000000000000000000000000
  | 3 => 0x2e775cee00000000000000000000000000000000000000000000000000000000
  | 4 => 0x26cbc897872e0000000000067380000000000000000000000000000000001a05800000000002206c90d9c1a00000000000
  | 5 => 0x27cb80000000000000000006738c270000000000000000000000000000001886340b000000000000000000140340000000
  | 6 => 0x8f2e00000000000000000017c680000000000153a8000000000017b48000000000000000000901a00000000000
  | _ => 0x18c6af8d000000000000000000000017b4b169000000000000000000000000000000

private def anchorRowsBlock105 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3f8b000000019c6b18d5f1ab63400000000000b5a57b4b16966d8ddb1db60000000000000000000
  | 1 => 0x7f160001bc5b38d631abe356c680000000b5a57b4b16966d8ddb1db60000000000000000000
  | 2 => 0x1dc5b78b671a00017c68000000000017b4800066d8ddb1db60000000000000000000
  | 3 => 0x3b8b6f16000000030730000000182d8000000000000000000000000000000000
  | 4 => 0x77160000000335a66b400019ad335b000000000003f6c000000000000000
  | 5 => 0x3f6c000000000000000
  | 6 => 0x1eacbb590000000000000000000ed79eaf8000000000000000000
  | _ => 0

private def anchorRowsBlock107 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x5a08000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0x4a6e000000000000000000158200000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0x1160c000000084dd09ba1370000000000000000000000000000000000000000000000000000000000000000
  | _ => 0xf9b9f373e6e000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock108 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3a77000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x3b9c00000000000387770eee1dc0000000781600000000000000000000000000000000000000000
  | 2 => 0x7138da69b3bb6776ceed9ddb3bb678721600000000000000000000000000000000000000000
  | 3 => 0x3477000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x1565c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000158340000000
  | 5 => 0x3b9c71380000000000000000000000000000000000000390b781600000000000000000000000000
  | 6 => 0x1665c00000000000000000000000000d6780000000000000017ba800000000000000360c000000000000000000000000005a0d
  | _ => 0x1ac68000000000017baaf75000000000003569000000000000000000000000000000

private def anchorRowsBlock109 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1bc6b58d0000000000000000000000000035696ed200000000000000000000000000
  | 1 => 0x378d6b1a000000000000000000000035696ed20001eb6416c000000000000000
  | 2 => 0x498b00000001ec5b98d6f1ad6359c68000000000019b4b5696ed2e5b1eb6416c000000000000000
  | 3 => 0x20c5bd8b00000001ac6800000000000000356900000001eb6416c000000000000000
  | 4 => 0x418b7b160000000358f000000000003574000000000000000000000000000000
  | 5 => 0x83160000000000070b40000000385a000000000000000000000000000000
  | 6 => 0x76b40000000000076b400000000000000125b00000000
  | _ => 0

private def anchorRowsBlock110 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x455900000000000000000000000000455e000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock111 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x90dd21ba4370000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x22370000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock112 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4077000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x3e777ceef9dc0000000000000000000000000000000000000000000000000000
  | 2 => 0x7b3a0000000000078eef1dde3b80007c1600000000000000000000000000000000000000000
  | 3 => 0x3a77000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x70ee00000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0x7b38000000000000000000000000000000000000000007c1600000000000000000000000000
  | _ => 0

private def anchorRowsBlock113 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1dc6800000000000000000000000000000000076d200000000000000000000000000
  | 1 => 0x1ec6bb8d00000000000000000000000000000076d2f5a40000000000000000000000
  | 2 => 0x3d8d771a0001bc6800000000001bb4800076d2f5a400000008ed800000000000
  | 3 => 0x3f8d7b1a0001cc680000000000000039690000f5a5fb6436c8ed800000000000
  | 4 => 0x23c5c38b0000000000000000000000000000000000000000000008ed800000000000
  | 5 => 0x478b000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x8f16000000000007ab4000000000007ab600000000000000000000000000
  | _ => 0

private def anchorRowsBlock115 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x139b80000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x25370000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock116 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4677000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x88ee00000000000000000000000000000000000000000000000000000000
  | 2 => 0x459c00000000000000084ef09de13b80000001182c0000000000000000000000000000000000000
  | 3 => 0x203bc077000000000000000000000000000000000000000000000000000000000000
  | 4 => 0
  | 5 => 0
  | 6 => 0x459c0000000000000000000000000000000000000000000000001182c0000000000000000000000
  | _ => 0

private def anchorRowsBlock117 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3975000000000000000000000000000000000000000000000
  | 1 => 0x20c68000000000000000000000000000000000000105a40000000000000000000000
  | 2 => 0x418d000000000000000000000000000000000105a40000000000000000000000
  | 3 => 0x438d831a00000000000000000000000000000105a61b48000000000000000000
  | 4 => 0x458d00000001fc680000000000000000007ed20000000456c92d935b00000000
  | 5 => 0x498b000000000003f8d0000000000000007ed200000000000000000000000000
  | 6 => 0x4d8b000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock118 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x115680000000000115680000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock119 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x151b80000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x28370000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock120 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x94ee00000000000000000000000000000000000000000000000000000000
  | 2 => 0x90ef21de43b8000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock121 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x23c68000000000000000000000000000000000000000023b48000000000000000000
  | 3 => 0x478d000000000000000000000000000000000000023b48000000000000000000
  | 4 => 0x498d8f1a00000000000000000000000000000000023b4c969000000000000000
  | 5 => 0x13db29b60000
  | 6 => 0x4f8b000000000000000000000000000000000000000000000000000000000000
  | _ => 0x538b000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock123 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x169b80000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock124 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0xa0ee00000000000000000000000000000000000000000000000000000000
  | 2 => 0x139dc0000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0x4a77000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock125 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x4d8d000000000000000000000000000000000000000004d69000000000000000
  | 5 => 0x4f8d0000000000000000000000000000000000000000000009ed200000000000
  | 6 => 0x498d000000000000000000125a4000000000000000000596c
  | _ => 0

private def anchorRowsBlock126 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x598b000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock128 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x151dc0000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock129 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0x538d000000000000000000000000000000000000000000000a6d200000000000
  | 6 => 0
  | _ => 0

private def anchorRowsBlock132 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x169dc0000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock133 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x598d000000000000000000000000000000000000000000000000165a40000000
  | _ => 0

def anchorRowsTree8_0 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => anchorRowsBlock1 n
  | 2 => anchorRowsBlock2 n
  | 3 => anchorRowsBlock3 n
  | 4 => 0
  | 5 => 0
  | 6 => anchorRowsBlock6 n
  | _ => anchorRowsBlock7 n

def anchorRowsTree8_1 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => anchorRowsBlock9 n
  | 2 => anchorRowsBlock10 n
  | 3 => anchorRowsBlock11 n
  | 4 => anchorRowsBlock12 n
  | 5 => anchorRowsBlock13 n
  | 6 => anchorRowsBlock14 n
  | _ => anchorRowsBlock15 n

def anchorRowsTree8_2 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock16 n
  | 1 => anchorRowsBlock17 n
  | 2 => anchorRowsBlock18 n
  | 3 => anchorRowsBlock19 n
  | 4 => anchorRowsBlock20 n
  | 5 => 0
  | 6 => anchorRowsBlock22 n
  | _ => anchorRowsBlock23 n

def anchorRowsTree8_3 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock24 n
  | 1 => anchorRowsBlock25 n
  | 2 => anchorRowsBlock26 n
  | 3 => anchorRowsBlock27 n
  | 4 => anchorRowsBlock28 n
  | 5 => anchorRowsBlock29 n
  | 6 => anchorRowsBlock30 n
  | _ => anchorRowsBlock31 n

def anchorRowsTree8_4 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock32 n
  | 1 => anchorRowsBlock33 n
  | 2 => anchorRowsBlock34 n
  | 3 => anchorRowsBlock35 n
  | 4 => anchorRowsBlock36 n
  | 5 => 0
  | 6 => anchorRowsBlock38 n
  | _ => anchorRowsBlock39 n

def anchorRowsTree8_5 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock40 n
  | 1 => anchorRowsBlock41 n
  | 2 => anchorRowsBlock42 n
  | 3 => anchorRowsBlock43 n
  | 4 => anchorRowsBlock44 n
  | 5 => anchorRowsBlock45 n
  | 6 => anchorRowsBlock46 n
  | _ => anchorRowsBlock47 n

def anchorRowsTree8_6 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock48 n
  | 1 => anchorRowsBlock49 n
  | 2 => anchorRowsBlock50 n
  | 3 => anchorRowsBlock51 n
  | 4 => anchorRowsBlock52 n
  | 5 => anchorRowsBlock53 n
  | 6 => anchorRowsBlock54 n
  | _ => anchorRowsBlock55 n

def anchorRowsTree8_7 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock56 n
  | 1 => anchorRowsBlock57 n
  | 2 => anchorRowsBlock58 n
  | 3 => anchorRowsBlock59 n
  | 4 => anchorRowsBlock60 n
  | 5 => anchorRowsBlock61 n
  | 6 => anchorRowsBlock62 n
  | _ => anchorRowsBlock63 n

def anchorRowsTree8_8 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock64 n
  | 1 => anchorRowsBlock65 n
  | 2 => anchorRowsBlock66 n
  | 3 => anchorRowsBlock67 n
  | 4 => anchorRowsBlock68 n
  | 5 => anchorRowsBlock69 n
  | 6 => anchorRowsBlock70 n
  | _ => anchorRowsBlock71 n

def anchorRowsTree8_9 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock72 n
  | 1 => anchorRowsBlock73 n
  | 2 => anchorRowsBlock74 n
  | 3 => anchorRowsBlock75 n
  | 4 => anchorRowsBlock76 n
  | 5 => anchorRowsBlock77 n
  | 6 => anchorRowsBlock78 n
  | _ => anchorRowsBlock79 n

def anchorRowsTree8_10 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock80 n
  | 1 => anchorRowsBlock81 n
  | 2 => anchorRowsBlock82 n
  | 3 => anchorRowsBlock83 n
  | 4 => anchorRowsBlock84 n
  | 5 => anchorRowsBlock85 n
  | 6 => anchorRowsBlock86 n
  | _ => anchorRowsBlock87 n

def anchorRowsTree8_11 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock88 n
  | 1 => anchorRowsBlock89 n
  | 2 => anchorRowsBlock90 n
  | 3 => anchorRowsBlock91 n
  | 4 => anchorRowsBlock92 n
  | 5 => anchorRowsBlock93 n
  | 6 => anchorRowsBlock94 n
  | _ => anchorRowsBlock95 n

def anchorRowsTree8_12 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock96 n
  | 1 => anchorRowsBlock97 n
  | 2 => 0
  | 3 => anchorRowsBlock99 n
  | 4 => anchorRowsBlock100 n
  | 5 => anchorRowsBlock101 n
  | 6 => 0
  | _ => anchorRowsBlock103 n

def anchorRowsTree8_13 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock104 n
  | 1 => anchorRowsBlock105 n
  | 2 => 0
  | 3 => anchorRowsBlock107 n
  | 4 => anchorRowsBlock108 n
  | 5 => anchorRowsBlock109 n
  | 6 => anchorRowsBlock110 n
  | _ => anchorRowsBlock111 n

def anchorRowsTree8_14 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock112 n
  | 1 => anchorRowsBlock113 n
  | 2 => 0
  | 3 => anchorRowsBlock115 n
  | 4 => anchorRowsBlock116 n
  | 5 => anchorRowsBlock117 n
  | 6 => anchorRowsBlock118 n
  | _ => anchorRowsBlock119 n

def anchorRowsTree8_15 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock120 n
  | 1 => anchorRowsBlock121 n
  | 2 => 0
  | 3 => anchorRowsBlock123 n
  | 4 => anchorRowsBlock124 n
  | 5 => anchorRowsBlock125 n
  | 6 => anchorRowsBlock126 n
  | _ => 0

def anchorRowsTree8_16 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock128 n
  | 1 => anchorRowsBlock129 n
  | 2 => 0
  | 3 => 0
  | 4 => anchorRowsBlock132 n
  | 5 => anchorRowsBlock133 n
  | 6 => 0
  | _ => 0

def anchorRowsTree64_0 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => anchorRowsTree8_0 n
  | 1 => anchorRowsTree8_1 n
  | 2 => anchorRowsTree8_2 n
  | 3 => anchorRowsTree8_3 n
  | 4 => anchorRowsTree8_4 n
  | 5 => anchorRowsTree8_5 n
  | 6 => anchorRowsTree8_6 n
  | _ => anchorRowsTree8_7 n

def anchorRowsTree64_1 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => anchorRowsTree8_8 n
  | 1 => anchorRowsTree8_9 n
  | 2 => anchorRowsTree8_10 n
  | 3 => anchorRowsTree8_11 n
  | 4 => anchorRowsTree8_12 n
  | 5 => anchorRowsTree8_13 n
  | 6 => anchorRowsTree8_14 n
  | _ => anchorRowsTree8_15 n

def anchorRowsTree64_2 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => anchorRowsTree8_16 n
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def anchorRows (n : ℕ) : ℕ :=
  match (n / 512) % 8 with
  | 0 => anchorRowsTree64_0 n
  | 1 => anchorRowsTree64_1 n
  | 2 => anchorRowsTree64_2 n
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def anchorCode (p : Vec) : ℕ :=
  let r := (p.2.1+16).toNat + 33*(p.2.2+16).toNat
  ((anchorRows r) >>> (15*(p.1+16).toNat)) % 32768

def anchorDist (p : Vec) (s : Fin 24) : ℕ :=
  let code := anchorCode p
  (code >>> 8) + ((offsets (code % 256) >>> (3*s.val)) % 8)

def distance (p : Vec) (s : Fin 24) : ℕ :=
  let z := fold p
  z.2.1 + anchorDist z.1 s

end OpenMath.A299274.HalTable

/-! Identification with @ColeBallard's proposed statement for OEIS A299274,
lefttosolve2/open-math-agents#141418, source commit
61a19de7bf856954d36f1939bfde7a023f7acd32. The module `ColeBallard` is the
unaltered upstream file. The results below use only its definitions. -/

namespace OpenMath.A299274.Correspondence

open Hal
abbrev ColeVertex := OMA.S_oeis_a299274.Vertex

private def fwd : Label → Label := ![0, 4, 6, 2, 21, 11, 12, 16, 7, 8, 10, 23, 13, 15, 19, 3, 9, 14, 20, 22, 18, 17, 5, 1]
private def back : Label → Label := ![0, 23, 3, 15, 1, 22, 2, 8, 9, 16, 10, 5, 6, 12, 17, 13, 7, 21, 20, 14, 18, 4, 19, 11]

def labels : Label ≃ Label where
  toFun := fwd
  invFun := back
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def shifts : Label → Cell := ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, -1, 0), (-1, 0, 0), (0, 0, 0), (0, 0, 0), (-1, -1, 1), (0, 0, 0), (0, 0, 0), (0, -1, 0), (0, -1, 0), (0, -1, 0), (-1, 0, 0), (-1, 0, 0), (-1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (-1, -1, 1), (-1, -1, 1), (-1, -1, 1)]

/- The integer basis transformation is its own inverse. -/
def basis : Cell →+ Cell where
  toFun c := (c.1+c.2.1+c.2.2, -c.2.2, -c.2.1)
  map_zero' := rfl
  map_add' := by rintro ⟨x,y,z⟩ ⟨u,v,w⟩; ext <;> dsimp <;> omega

@[simp] theorem basis_basis (c : Cell) : basis (basis c) = c := by
  rcases c with ⟨x,y,z⟩
  ext <;> dsimp [basis] <;> omega

def pack (c : Cell) (i : Label) : ColeVertex := (c.1,c.2.1,c.2.2,i)
def point (u : ColeVertex) : Cell := (u.1,u.2.1,u.2.2.1)
def tag (u : ColeVertex) : Label := u.2.2.2

@[simp] theorem point_pack (c : Cell) (i : Label) : point (pack c i) = c := rfl
@[simp] theorem tag_pack (c : Cell) (i : Label) : tag (pack c i) = i := rfl
@[simp] theorem pack_point_tag (u : ColeVertex) : pack (point u) (tag u) = u := rfl

def encode (v : Vertex) : ColeVertex := pack (basis v.2 + shifts v.1) (labels v.1)

def decode (v : ColeVertex) : Vertex :=
  let i := labels.symm (tag v)
  (i, basis (point v - shifts i))

def vertexEquiv : Vertex ≃ ColeVertex where
  toFun := encode
  invFun := decode
  left_inv := by rintro ⟨i,c⟩; simp [decode,encode]
  right_inv := by intro u; simp [decode,encode]

/- The based isomorphism carries the source certificate root to the vertex of the statement. -/
@[simp] theorem encode_origin : encode origin = (0,0,0,0) := by decide +kernel

private def moveCode (i : Label) (m : Move) : ColeVertex :=
  pack (basis m.2+shifts m.1-shifts i) (labels m.1)

/- This finite equality verifies all 96 directed voltage edges against the exact upstream lists. -/
theorem voltage_table : ∀ i, (moves i).toFinset.image (moveCode i) =
    (OMA.S_oeis_a299274.adj (labels i)).toFinset := by decide +kernel

private def coleTranslate (c : Cell) (u : ColeVertex) := pack (c + point u) (tag u)

private theorem shift_move (v : Vertex) (m : Move) :
    encode (addMove v m) = coleTranslate (point (encode v)) (moveCode v.1 m) := by
  simp only [encode, addMove, coleTranslate, moveCode, point_pack, tag_pack, map_add]
  congr 1
  abel

private theorem cole_neighbors_image (v : ColeVertex) :
    OMA.S_oeis_a299274.neighbors v =
      (OMA.S_oeis_a299274.adj (tag v)).toFinset.image (coleTranslate (point v)) := by
  ext w
  simp [OMA.S_oeis_a299274.neighbors, coleTranslate, pack, point, tag]

/- Translating the finite equality gives the whole neighborhood at every lifted vertex. -/
theorem neighbors_image (v : Vertex) :
    (neighbors v).image encode = OMA.S_oeis_a299274.neighbors (encode v) := by
  rw [neighbors, Finset.image_image, cole_neighbors_image]
  change _ = (OMA.S_oeis_a299274.adj (labels v.1)).toFinset.image _
  rw [← voltage_table v.1, Finset.image_image]
  exact Finset.image_congr (fun m _ => shift_move v m)

/- The graph on the variables of ColeBallard's ball definition. -/
def coleGraph : SimpleGraph ColeVertex := graph.map vertexEquiv

def graphIso : graph ≃g coleGraph := SimpleGraph.Iso.map vertexEquiv graph

theorem cole_adj (v w : ColeVertex) :
    w ∈ OMA.S_oeis_a299274.neighbors v ↔ coleGraph.Adj v w := by
  obtain ⟨a, rfl⟩ := vertexEquiv.surjective v
  obtain ⟨b, rfl⟩ := vertexEquiv.surjective w
  change encode b ∈ OMA.S_oeis_a299274.neighbors (encode a) ↔
    coleGraph.Adj (graphIso a) (graphIso b)
  rw [← neighbors_image, graphIso.map_adj_iff, ← mem_neighbors]
  constructor
  · intro hb
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp hb
    simpa [vertexEquiv.injective hx'] using hx
  · intro hb
    exact Finset.mem_image.mpr ⟨b, hb, rfl⟩

/- A graph isomorphism preserves the extended distance, including disconnected pairs. -/
private theorem hom_edist_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (u v : V) : H.edist (f u) (f v) ≤ G.edist u v := by
  rw [G.edist_eq_sInf, le_sInf_iff]
  rintro _ ⟨p, rfl⟩
  simpa only [SimpleGraph.Walk.length_map] using H.edist_le (p.map f)

theorem edist_encode (v w : Vertex) :
    coleGraph.edist (encode v) (encode w) = graph.edist v w := by
  change coleGraph.edist (graphIso v) (graphIso w) = _
  exact le_antisymm (hom_edist_le graphIso.toHom v w)
    (by simpa using hom_edist_le graphIso.symm.toHom (graphIso v) (graphIso w))

/- The exact finite or infinite cardinal convention agrees in both rooted graphs. -/
theorem sphere_ncard (n : ℕ) :
    Set.ncard {w : ColeVertex | coleGraph.edist (0,0,0,0) w = (n : ℕ∞)} =
      Set.ncard {v : Vertex | graph.edist origin v = (n : ℕ∞)} := by
  have hset : {w : ColeVertex | coleGraph.edist (0,0,0,0) w = (n : ℕ∞)} =
      encode '' {v : Vertex | graph.edist origin v = (n : ℕ∞)} := by
    ext w
    obtain ⟨v, rfl⟩ := vertexEquiv.surjective w
    change coleGraph.edist (0,0,0,0) (encode v) = _ ↔
      ∃ x, graph.edist origin x = _ ∧ encode x = encode v
    rw [← encode_origin, edist_encode]
    constructor
    · exact fun h => ⟨v, h, rfl⟩
    · rintro ⟨x, hx, h⟩
      simpa [vertexEquiv.injective h] using hx
  rw [hset]
  exact Set.ncard_image_of_injective (f := encode) _ vertexEquiv.injective

end OpenMath.A299274.Correspondence

/-!+# Finite recursive graph balls and distance shells

The graph may be infinite or disconnected.  The only graph-specific input is
a finite neighbor list, with a proof that its membership is exactly adjacency.
The definitions below are computable whenever vertex equality and the neighbor
lists are computable.
-/

namespace OpenMath.A299274.BallShell

variable {V : Type*} [DecidableEq V]

/- Closed balls obtained by repeatedly adding all neighbors. -/
def ball (neighbors : V → Finset V) (root : V) : ℕ → Finset V
  | 0 => {root}
  | n + 1 => ball neighbors root n ∪ (ball neighbors root n).biUnion neighbors

@[simp] theorem ball_zero (neighbors : V → Finset V) (root : V) :
    ball neighbors root 0 = {root} := rfl

@[simp] theorem ball_succ (neighbors : V → Finset V) (root : V) (n : ℕ) :
    ball neighbors root (n + 1) =
      ball neighbors root n ∪ (ball neighbors root n).biUnion neighbors := rfl

theorem ball_subset_succ (neighbors : V → Finset V) (root : V) (n : ℕ) :
    ball neighbors root n ⊆ ball neighbors root (n + 1) := by
  exact Finset.subset_union_left

theorem ball_mono (neighbors : V → Finset V) (root : V) :
    Monotone (ball neighbors root) :=
  monotone_nat_of_le_succ (ball_subset_succ neighbors root)

/- Uniqueness lets an independently defined recursive ball use this API. -/
theorem ball_eq_of_recursion (neighbors : V → Finset V) (root : V)
    (B : ℕ → Finset V) (hzero : B 0 = {root})
    (hsucc : ∀ n, B (n + 1) = B n ∪ (B n).biUnion neighbors) :
    B = ball neighbors root := by
  funext n
  induction n with
  | zero => exact hzero
  | succ n ih => rw [hsucc, ball_succ, ih]

/- Coordination sequence defined from successive finite-ball cardinalities. -/
def coordination (neighbors : V → Finset V) (root : V) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (ball neighbors root (n + 1)).card - (ball neighbors root n).card

variable {G : SimpleGraph V} {neighbors : V → Finset V}
  (neighbor_iff : ∀ v w, w ∈ neighbors v ↔ G.Adj v w)

include neighbor_iff

private theorem endpoint_mem_ball {root v : V} (p : G.Walk v root) :
    v ∈ ball neighbors root p.length := by
  induction p with
  | nil => simp
  | @cons u w root h p ih =>
    simp only [SimpleGraph.Walk.length_cons, ball_succ, Finset.mem_union,
      Finset.mem_biUnion]
    exact Or.inr ⟨w, ih, (neighbor_iff w u).mpr h.symm⟩

/- The executable recursive ball is the closed extended-distance ball.
Using `edist` keeps vertices in other connected components out of every ball. -/
theorem mem_ball_iff_edist_le (root v : V) (n : ℕ) :
    v ∈ ball neighbors root n ↔ G.edist root v ≤ (n : ℕ∞) := by
  constructor
  · induction n generalizing v with
    | zero =>
      intro hv
      have h : v = root := by simpa using hv
      subst v
      simp
    | succ n ih =>
      intro hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact (ih v hv).trans (by exact_mod_cast Nat.le_succ n)
      · obtain ⟨w, hw, hv⟩ := Finset.mem_biUnion.mp hv
        have hw' := ih w hw
        have he : G.edist w v = 1 := G.edist_eq_one_iff_adj.mpr ((neighbor_iff w v).mp hv)
        calc
          G.edist root v ≤ G.edist root w + G.edist w v := G.edist_triangle
          _ ≤ (n : ℕ∞) + 1 := by rw [he]; exact add_le_add hw' le_rfl
          _ = ((n + 1 : ℕ) : ℕ∞) := by simp
  · intro hv
    obtain ⟨k, hk, hkn⟩ := ENat.le_natCast_iff.mp hv
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk
    have hm : v ∈ ball neighbors root k := by
      simpa only [SimpleGraph.Walk.length_reverse, hp] using
        endpoint_mem_ball neighbor_iff p.reverse
    exact ball_mono neighbors root hkn hm

/- Set-valued form of `mem_ball_iff_edist_le`. -/
theorem coe_ball (root : V) (n : ℕ) :
    (ball neighbors root n : Set V) = {v | G.edist root v ≤ (n : ℕ∞)} := by
  ext v
  exact mem_ball_iff_edist_le neighbor_iff root v n

/- Successive closed balls differ by exactly the next distance sphere. -/
theorem coe_ball_sdiff (root : V) (n : ℕ) :
    ((ball neighbors root (n + 1) \ ball neighbors root n : Finset V) : Set V) =
      {v | G.edist root v = ((n + 1 : ℕ) : ℕ∞)} := by
  ext v
  simp only [Finset.mem_coe, Finset.mem_sdiff, Set.mem_ofPred_eq,
    mem_ball_iff_edist_le neighbor_iff]
  constructor
  · rintro ⟨hupper, hlower⟩
    obtain ⟨k, hk, hkn⟩ := ENat.le_natCast_iff.mp hupper
    have hnk : n < k := by
      by_contra h
      have hkn' : k ≤ n := Nat.le_of_not_gt h
      apply hlower
      rw [hk]
      exact_mod_cast hkn'
    have he : k = n + 1 := by omega
    simpa only [he] using hk
  · intro h
    rw [h]
    refine ⟨le_rfl, ?_⟩
    intro hle
    have hbad : n + 1 ≤ n := by exact_mod_cast hle
    omega

omit neighbor_iff [DecidableEq V] in
/- The distance-zero sphere is precisely the root, even for a disconnected graph. -/
theorem sphere_zero (root : V) :
    {v | G.edist root v = (0 : ℕ∞)} = ({root} : Set V) := by
  ext v
  change (G.edist root v = 0) ↔ v = root
  rw [SimpleGraph.edist_eq_zero_iff]
  exact eq_comm

/- The cardinality difference counts a distance sphere, not a ball. -/
theorem card_sub_eq_ncard_sphere_succ (root : V) (n : ℕ) :
    (ball neighbors root (n + 1)).card - (ball neighbors root n).card =
      Set.ncard {v | G.edist root v = ((n + 1 : ℕ) : ℕ∞)} := by
  calc
    (ball neighbors root (n + 1)).card - (ball neighbors root n).card =
        (ball neighbors root (n + 1) \ ball neighbors root n).card :=
      (Finset.card_sdiff_of_subset (ball_subset_succ neighbors root n)).symm
    _ = (((ball neighbors root (n + 1) \ ball neighbors root n : Finset V) : Set V)).ncard :=
      (Set.ncard_coe_finset _).symm
    _ = _ := by rw [coe_ball_sdiff neighbor_iff]

/- All layers, including the root layer at index zero. -/
theorem coordination_eq_ncard_sphere (root : V) (n : ℕ) :
    coordination neighbors root n = Set.ncard {v | G.edist root v = (n : ℕ∞)} := by
  cases n with
  | zero => rw [coordination, Nat.cast_zero, sphere_zero]; simp
  | succ n => exact card_sub_eq_ncard_sphere_succ neighbor_iff root n

/- Local finiteness alone makes every finite-radius closed ball finite. -/
theorem finite_closed_ball (root : V) (n : ℕ) :
    {v | G.edist root v ≤ (n : ℕ∞)}.Finite := by
  rw [← coe_ball neighbor_iff root n]
  exact Finset.finite_toSet _

/- In particular, `Set.ncard` in the coordination theorem counts a finite set. -/
theorem finite_sphere (root : V) (n : ℕ) :
    {v | G.edist root v = (n : ℕ∞)}.Finite := by
  apply (finite_closed_ball neighbor_iff root n).subset
  intro v hv
  exact le_of_eq hv

/- A caller's independently defined recursive balls have the same metric meaning. -/
theorem mem_recursive_ball_iff_edist_le (root : V) (B : ℕ → Finset V)
    (hzero : B 0 = {root})
    (hsucc : ∀ n, B (n + 1) = B n ∪ (B n).biUnion neighbors)
    (v : V) (n : ℕ) :
    v ∈ B n ↔ G.edist root v ≤ (n : ℕ∞) := by
  rw [ball_eq_of_recursion neighbors root B hzero hsucc]
  exact mem_ball_iff_edist_le neighbor_iff root v n

/- Direct adapter for any ball/cardinality sequence with the stated recursion.
No graph- or sequence-specific source definitions are imported. -/
theorem sequence_eq_ncard_sphere_of_recursion (root : V)
    (B : ℕ → Finset V) (a : ℕ → ℕ)
    (hball_zero : B 0 = {root})
    (hball_succ : ∀ n, B (n + 1) = B n ∪ (B n).biUnion neighbors)
    (ha_zero : a 0 = 1)
    (ha_succ : ∀ n, a (n + 1) = (B (n + 1)).card - (B n).card)
    (n : ℕ) :
    a n = Set.ncard {v | G.edist root v = (n : ℕ∞)} := by
  have hB := ball_eq_of_recursion neighbors root B hball_zero hball_succ
  cases n with
  | zero => rw [ha_zero, Nat.cast_zero, sphere_zero]; simp
  | succ n =>
    rw [ha_succ, hB]
    exact card_sub_eq_ncard_sphere_succ neighbor_iff root n

/- Integer-valued version of the difference of successive ball cardinalities.
Ball monotonicity justifies casting the natural subtraction to integers. -/
theorem card_sub_int_eq_ncard_sphere_succ (root : V) (n : ℕ) :
    ((ball neighbors root (n + 1)).card : ℤ) - (ball neighbors root n).card =
      (Set.ncard {v | G.edist root v = ((n + 1 : ℕ) : ℕ∞)} : ℤ) := by
  calc
    ((ball neighbors root (n + 1)).card : ℤ) - (ball neighbors root n).card =
        (((ball neighbors root (n + 1)).card - (ball neighbors root n).card : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Finset.card_le_card (ball_subset_succ neighbors root n))]
    _ = _ := congrArg (fun k : ℕ => (k : ℤ))
      (card_sub_eq_ncard_sphere_succ neighbor_iff root n)

/- Direct adapter for an integer-valued coordination sequence, whose defining
recursion subtracts the two ball cardinalities after casting each to `ℤ`. -/
theorem sequence_int_eq_ncard_sphere_of_recursion (root : V)
    (B : ℕ → Finset V) (a : ℕ → ℤ)
    (hball_zero : B 0 = {root})
    (hball_succ : ∀ n, B (n + 1) = B n ∪ (B n).biUnion neighbors)
    (ha_zero : a 0 = 1)
    (ha_succ : ∀ n, a (n + 1) = ((B (n + 1)).card : ℤ) - (B n).card)
    (n : ℕ) :
    a n = (Set.ncard {v | G.edist root v = (n : ℕ∞)} : ℤ) := by
  have hB := ball_eq_of_recursion neighbors root B hball_zero hball_succ
  cases n with
  | zero => rw [ha_zero, Nat.cast_zero, sphere_zero]; simp
  | succ n =>
    rw [ha_succ, hB]
    exact card_sub_int_eq_ncard_sphere_succ neighbor_iff root n

end OpenMath.A299274.BallShell

/-! Transfer from the verified Systre graph to ColeBallard's original integer
coordination sequence and the factored denominator in the proposed statement. -/

namespace OpenMath.A299274.Correspondence

open Hal
open OMA.S_oeis_a299274 (a ball pCoeffs)
open PowerSeries

noncomputable def shell (n : ℕ) : ℕ :=
  Set.ncard {v : Vertex | graph.edist origin v = (n : ℕ∞)}

/- All layers, including zero, of the exact sequence from the proposed statement. -/
theorem a_eq_shell (n : ℕ) : a n = (shell n : ℤ) := by
  change a n = (Set.ncard {v : Vertex | graph.edist origin v = (n : ℕ∞)} : ℤ)
  rw [← sphere_ncard]
  exact BallShell.sequence_int_eq_ncard_sphere_of_recursion cole_adj (0,0,0,0)
    ball a rfl (fun _ => rfl) rfl (fun _ => rfl) n

/- Ascending coefficients of the denominator in the Systre proof certificate. -/
def denominator : List ℤ :=
  [1,1,3,2,4,1,3,-1,2,-3,-1,-7,-6,-10,-7,-7,-3,-2,0,2,3,7,7,10,6,7,1,3,-2,1,-3,-1,-4,-2,-3,-1,-1]

/- The exact factors of the upstream denominator. -/
noncomputable def sourceDenominator : PowerSeries ℤ :=
  (X + 1) * (X ^ 2 + 1) * (X ^ 6 + X ^ 3 + 1) * (X ^ 2 + X + 1) ^ 2 *
    (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) ^ 2 * (1 - X) ^ 3 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ^ 3

/- The original Sloane assertion on ColeBallard's integer ball-shell sequence. -/
abbrev HalGoal : Prop :=
  PowerSeries.mk a * ((X + 1) * (X ^ 2 + 1) * (X ^ 6 + X ^ 3 + 1) *
    (X ^ 2 + X + 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) ^ 2 *
    (1 - X) ^ 3 * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ^ 3 : PowerSeries ℤ) =
    PowerSeries.mk (fun n => pCoeffs.getD n 0)

private noncomputable def horner : List ℤ → PowerSeries ℤ
  | [] => 0
  | h::t => C h + X * horner t

private theorem coeff_horner (p : List ℤ) (n : ℕ) :
    coeff n (horner p) = p.getD n 0 := by
  induction p generalizing n with
  | nil => simp [horner, List.getD]
  | cons h t ih =>
    cases n with
    | zero => simp [horner, List.getD]
    | succ n =>
      rw [show horner (h :: t) = C h + X * horner t by rfl, map_add,
        coeff_C, coeff_succ_X_mul, ih]
      simp [List.getD]

theorem sourceDenominator_eq_mk : sourceDenominator = mk (fun n => denominator.getD n 0) := by
  have he : sourceDenominator = horner denominator := by
    simp [sourceDenominator, horner, denominator]
    ring
  rw [he]
  ext n
  rw [coeff_horner, coeff_mk]

/- A Systre-shell identity now implies the original conjecture verbatim after
unfolding `sourceDenominator`. The upstream unproved main is not used. -/
theorem of_systre_series
    (h : mk (fun n => denominator.getD n 0) * mk (fun n => (shell n : ℤ)) =
      mk (fun n => pCoeffs.getD n 0)) :
    HalGoal := by
  change mk a * sourceDenominator = mk (fun n => pCoeffs.getD n 0)
  rw [funext a_eq_shell, sourceDenominator_eq_mk, mul_comm]
  exact h

/- Equivalent entry point for the coefficient identity returned by the finite checker. -/
theorem of_systre_recurrence
    (h : ∀ n, (∑ i ∈ Finset.range (n+1), denominator.getD i 0 * (shell (n-i) : ℤ)) =
      pCoeffs.getD n 0) :
    HalGoal := by
  apply of_systre_series
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (mk (fun k => denominator.getD k 0)) * coeff j (mk (fun k => (shell k : ℤ)))) n]
  simpa only [coeff_mk] using h n

end OpenMath.A299274.Correspondence

/-! The finite hal certificate has 14 ray-cost groups, 451 nonzero
distance coefficients, and total anchor multiplicity 102456. Their geometric
series simplify to the exact numerator and denominator in ColeBallard's statement. -/
namespace OpenMath.A299274.HalGeneratingFunction

open OpenMath.A299896.GeneratingFunction (Group Series applyFactors add mul trim factors
  poly series contribution geometricProduct poly_add poly_factors cancel_geometric
  poly_trim poly_mul coeff_poly)
open Correspondence (denominator shell)

def histogramGroups : List Group :=
  [
   ([], List.replicate 0 0 ++ [1, 4, 9, 18, 30, 47, 69, 91, 125, 160, 191, 238, 282, 325, 377, 428, 476, 540, 566, 543, 579, 608, 611, 596, 621, 577, 632, 763, 802, 783, 745, 503, 323, 295, 308, 341, 386, 395, 354, 284, 217, 163, 149, 147, 209, 273, 260, 217, 155, 56]),
   ([8], List.replicate 13 0 ++ [6, 14, 20, 32, 38, 52, 76, 98, 128, 134, 107, 62, 38, 38, 37, 56, 70, 76, 115, 190, 228, 230, 213, 172, 148, 156, 180, 158, 138, 108, 76, 76, 74, 52, 12, 0, 13, 48, 78, 90, 79, 54, 22]),
   ([8, 10], List.replicate 33 0 ++ [15, 32, 38, 38, 37, 56, 70, 76, 76, 74, 52, 12, 0, 0, 0, 0, 0, 0, 30, 64, 76, 76, 74, 52, 12]),
   ([8, 10, 18], List.replicate 56 0 ++ [30, 64, 76, 76, 74, 52, 12, 0, 0, 0, 0, 0, 0, 30, 64, 76, 76, 74, 52, 12]),
   ([8, 18], List.replicate 36 0 ++ [26, 68, 98, 128, 134, 92, 30, 0, 0, 0, 30, 64, 76, 128, 238, 306, 320, 292, 252, 266, 312, 360, 316, 246, 152, 76, 76, 74, 52, 12, 0, 26, 96, 156, 180, 158, 108, 44]),
   ([8, 18, 18], List.replicate 67 0 ++ [13, 48, 78, 90, 79, 80, 118, 156, 180, 158, 108, 44, 0, 0, 0, 0, 0, 0, 13, 48, 78, 90, 79, 54, 22]),
   ([10], List.replicate 17 0 ++ [4, 32, 90, 113, 117, 143, 232, 319, 466, 507, 523, 492, 428, 519, 732, 816, 664, 549, 368, 359, 530, 664, 658, 620, 328, 176, 154, 184, 236, 314, 365, 357, 360, 318, 184, 101, 69, 119, 194, 206, 195, 155, 56]),
   ([10, 10], List.replicate 32 0 ++ [12, 123, 179, 238, 230, 231, 178, 164, 193, 232, 237, 152, 101, 34, 0, 12, 105, 108, 126, 108, 105, 12, 0, 22, 71, 116, 116, 116, 101, 34]),
   ([10, 10, 10], List.replicate 42 0 ++ [4, 35, 36, 42, 36, 35, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 35, 36, 42, 36, 35, 4]),
   ([10, 10, 18], List.replicate 51 0 ++ [22, 71, 116, 116, 116, 101, 56, 71, 116, 116, 116, 101, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 71, 116, 116, 116, 101, 34]),
   ([10, 18], List.replicate 41 0 ++ [84, 280, 450, 462, 470, 418, 228, 344, 706, 846, 892, 804, 544, 523, 712, 765, 745, 649, 298, 142, 258, 300, 352, 415, 421, 428, 476, 434, 300, 202, 138, 238, 388, 412, 390, 310, 112]),
   ([10, 18, 18], List.replicate 59 0 ++ [22, 71, 116, 116, 116, 101, 56, 97, 212, 272, 296, 259, 177, 163, 194, 206, 195, 155, 78, 71, 116, 116, 116, 101, 56, 71, 116, 116, 116, 101, 69, 119, 194, 206, 195, 155, 56]),
   ([18], List.replicate 21 0 ++ [18, 62, 92, 106, 134, 124, 60, 80, 162, 200, 314, 465, 532, 590, 694, 708, 597, 639, 748, 794, 922, 977, 898, 945, 1060, 1085, 1109, 1067, 792, 576, 556, 548, 584, 630, 597, 538, 440, 333, 292, 298, 294, 418, 546, 520, 434, 310, 112]),
   ([18, 18], List.replicate 39 0 ++ [10, 32, 49, 53, 67, 59, 28, 32, 49, 53, 89, 130, 157, 196, 243, 244, 202, 210, 262, 304, 358, 360, 322, 312, 301, 318, 362, 364, 325, 288, 265, 240, 243, 244, 202, 184, 156, 116, 129, 149, 147, 209, 273, 260, 217, 155, 56])]

def allLengths : List ℕ := [8, 10, 10, 10, 18, 18]

def multiplier : List ℤ := [1, -1, -2, 3, 1, -3, 0, 1, 0, 2, -2, -4, 6, 1, -6, 3, 1, -3, 3, 0, -3, 3, -1, -3, 6, -1, -6, 4, 2, -2, 0, -1, 0, 3, -1, -3, 2, 1, -1]

private def tailFactors (ds : List ℕ) := allLengths.diff ds
private def clearedGroup (g : Group) := applyFactors (tailFactors g.1) g.2
private def cleared : List Group → List ℤ
  | [] => []
  | g :: t => add (clearedGroup g) (cleared t)

/- Clear all ray denominators simultaneously, including repeated ray weights. -/
private theorem clear_groups (gs : List Group) (hs : ∀ g ∈ gs,
    (g.1 ++ tailFactors g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d) :
    factors allLengths * series gs = poly (cleared gs) := by
  induction gs with
  | nil => simp [series, cleared, poly]
  | cons g t ih =>
    have hg := hs g (by simp)
    have ht := ih (fun z hz => hs z (by simp [hz]))
    have hfac : factors g.1 * factors (tailFactors g.1) = factors allLengths := by
      simpa [factors] using (hg.1.map (fun d : ℕ => 1 - (PowerSeries.X : Series)^d)).prod_eq
    change factors allLengths * (contribution g + series t) = poly (add (clearedGroup g) (cleared t))
    rw [mul_add, ht, poly_add, clearedGroup, poly_factors]
    congr 1
    rw [← hfac, contribution]
    calc
      _ = (factors g.1 * geometricProduct g.1) * (factors (tailFactors g.1) * poly g.2) := by ring
      _ = _ := by rw [cancel_geometric _ hg.2, one_mul]

private theorem lengths_valid : ∀ g ∈ histogramGroups,
    (g.1 ++ tailFactors g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d := by decide +kernel

theorem weights_positive (j : Fin histogramGroups.length) (d : ℕ)
    (hd : d ∈ (histogramGroups.get j).1) : 0 < d :=
  (lengths_valid _ (List.get_mem _ _)).2 d hd

private theorem check_denominator :
    trim (mul multiplier denominator) = trim (applyFactors allLengths [1]) := by decide +kernel

private theorem check_numerator :
    trim (cleared histogramGroups) = trim (mul multiplier OMA.S_oeis_a299274.pCoeffs) := by
  decide +kernel

theorem histogram_identity : poly denominator * series histogramGroups =
    poly OMA.S_oeis_a299274.pCoeffs := by
  have hd := congrArg poly check_denominator
  have hp := congrArg poly check_numerator
  simp only [poly_trim, poly_mul, poly_factors] at hd hp
  have hone : poly [1] = 1 := by simp [poly]
  rw [hone, mul_one] at hd
  have hm : poly multiplier ≠ 0 := by
    intro hz
    have hc := congrArg (PowerSeries.coeff (R := ℤ) 0) hz
    rw [coeff_poly] at hc
    norm_num [multiplier, List.getD] at hc
  apply mul_left_cancel₀ hm
  rw [← mul_assoc, hd, clear_groups _ lengths_valid, hp]

/- The geometry need only identify its shell series with the finite certificate. -/
theorem source_of_histogram
    (hs : PowerSeries.mk (fun n => (shell n : ℤ)) = series histogramGroups) :
    OpenMath.A299274.Correspondence.HalGoal := by
  apply Correspondence.of_systre_series
  have eval (p : List ℤ) : PowerSeries.mk (fun n => p.getD n 0) = poly p := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_poly]
  rw [hs, eval, eval]
  exact histogram_identity

end OpenMath.A299274.HalGeneratingFunction

/-!+# From the hal anchor histogram to the infinite sphere series

The hal fan has 54 rays, 104 cones, 24 vertex labels, clipping level two,
and integral dual rows scaled by twelve.  Only the three active rows of a
chosen cone are needed to identify its free geometric-series directions.
-/

namespace OpenMath.A299274.HalHistogram

open OpenMath.A299896
open HalData RationalFan


/- Sorted free rays of a valid cone. On shared faces, the other ray
coordinates vanish, so either incident cone gives the same free directions. -/
set_option maxRecDepth 8192 in
def freeRays (c : Fin 104) (p : Vec) : List (Fin 54) :=
  (((List.finRange 3).filter (fun j => decide (12 < dot (row12 c j) p))).map
    (activeRay c)).insertionSort (fun i j => HalData.length i ≤ HalData.length j)

variable {F : RationalFan (Fin 54) (Fin 104) Vec} (M : ChartModel F)
include M

set_option maxRecDepth 8192 in
theorem freeRays_nodup (c : Fin 104) (p : Vec) : (freeRays c p).Nodup :=
  (List.perm_insertionSort _ _).nodup_iff.mpr
    (((List.nodup_finRange 3).filter _).map (M.inj c))

set_option maxRecDepth 8192 in
theorem mem_freeRays (c : Fin 104) (p : Vec) (hc : hasPoint c p = true) (i : Fin 54) :
    i ∈ freeRays c p ↔ 1 < F.coord p i := by
  unfold freeRays
  rw [(List.perm_insertionSort _ _).mem_iff]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [M.on_row c p hc j, lt_div_iff₀ (by norm_num : (0 : ℚ) < 12), one_mul]
    exact_mod_cast hj
  · intro hi
    by_contra! h
    have off : ∀ j, activeRay c j ≠ i := by
      intro j he
      subst i
      rw [M.on_row c p hc j, lt_div_iff₀ (by norm_num : (0 : ℚ) < 12), one_mul] at hi
      exact h j (by exact_mod_cast hi) rfl
    rw [M.off_row c p hc i off] at hi
    norm_num at hi

set_option maxRecDepth 8192 in
noncomputable def axes (a : F.AnchorCell) (c : Fin 104) (hc : hasPoint c a.val = true)
    (ds : List ℕ) (h : (freeRays c a.val).map HalData.length = ds) :
    Fin ds.length ≃ F.Free a :=
  (finCongr (by simp [← h])).trans <|
    (List.Nodup.getEquiv _ (freeRays_nodup M c a.val)).trans <|
      Equiv.subtypeEquivRight (mem_freeRays M c a.val hc)

set_option maxRecDepth 8192 in
theorem axes_cost (a : F.AnchorCell) (c : Fin 104) (hc : hasPoint c a.val = true)
    (ds : List ℕ) (h : (freeRays c a.val).map HalData.length = ds) (j : Fin ds.length) :
    HalData.length (axes M a c hc ds h j).val = ds.get j := by
  subst ds
  change HalData.length ((freeRays c a.val)[j.val]'_) = _
  simp

open HalGeneratingFunction (histogramGroups)

/- A finite histogram of anchor labels and base distances gives all
coefficients of the infinite hal sphere series. The supplied distance theorem
is the only graph-distance obligation of this geometric assembly step. -/
set_option maxRecDepth 8192 in
theorem sphere_series_of_counts [Fintype F.AnchorCell]
    (cone : F.AnchorCell → Fin 104)
    (valid : ∀ a, hasPoint (cone a) a.val = true)
    (label : F.AnchorCell → Fin histogramGroups.length)
    (hweights : ∀ a, (freeRays (cone a) a.val).map HalData.length =
      (histogramGroups.get (label a)).1)
    (counts : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter fun a : Hal.Label × F.AnchorCell =>
        label a.2 = j ∧ HalTable.anchorDist a.2.val a.1 = d).card)
    (dist : ∀ x : Hal.Vertex,
      Hal.graph.edist Hal.origin x = ↑(HalTable.distance x.2 x.1)) :
    PowerSeries.mk (fun n => (Correspondence.shell n : ℤ)) =
      GeneratingFunction.series histogramGroups := by
  let ds (a : Hal.Label × F.AnchorCell) := (histogramGroups.get (label a.2)).1
  let ax (a : Hal.Label × F.AnchorCell) :=
    axes M a.2 (cone a.2) (valid a.2) (ds a) (hweights a.2)
  apply ChartAssembly.sphere_series_of_histogram Hal.graph Hal.origin histogramGroups
    (fun a : Hal.Label × F.AnchorCell => label a.2)
    (fun a => HalTable.anchorDist a.2.val a.1) (F.labeled ds ax)
    (fun a => HalGeneratingFunction.weights_positive (label a.2)) _ counts
  intro x
  have hv : F.value 2 HalData.length (fun s p => HalTable.anchorDist p s) x.1 x.2 =
      HalTable.distance x.2 x.1 :=
    M.value_eq_distance (fun s p => HalTable.anchorDist p s) x.2 x.1
  calc
    Hal.graph.edist Hal.origin x = ↑(HalTable.distance x.2 x.1) := dist x
    _ = ↑(F.value 2 HalData.length (fun s p => HalTable.anchorDist p s) x.1 x.2) :=
      congrArg (fun n : ℕ => (n : ℕ∞)) hv.symm
    _ = _ := congrArg (fun n : ℕ => (n : ℕ∞))
      (F.value_eq_weight HalData.length (fun s p => HalTable.anchorDist p s) ds ax
        (fun a j => axes_cost M a.2 _ (valid a.2) _ (hweights a.2) j) x)

/- Closing the finite anchor histogram and the independently verified
distance formula proves ColeBallard's original statement verbatim. -/
set_option maxRecDepth 8192 in
theorem root_of_counts [Fintype F.AnchorCell]
    (cone : F.AnchorCell → Fin 104)
    (valid : ∀ a, hasPoint (cone a) a.val = true)
    (label : F.AnchorCell → Fin histogramGroups.length)
    (hweights : ∀ a, (freeRays (cone a) a.val).map HalData.length =
      (histogramGroups.get (label a)).1)
    (counts : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter fun a : Hal.Label × F.AnchorCell =>
        label a.2 = j ∧ HalTable.anchorDist a.2.val a.1 = d).card)
    (dist : ∀ x : Hal.Vertex,
      Hal.graph.edist Hal.origin x = ↑(HalTable.distance x.2 x.1)) :
    OpenMath.A299274.Correspondence.HalGoal :=
  HalGeneratingFunction.source_of_histogram
    (sphere_series_of_counts M cone valid label hweights counts dist)

end OpenMath.A299274.HalHistogram

namespace OpenMath.A299274.HalHistogram

open HalData HalGeneratingFunction


/- Indices into the published histogram table in GeneratingFunction.lean. -/
set_option maxRecDepth 16384 in
def groupOf : List ℕ → Fin 14
  | [] => 0
  | [8] => 1
  | [8, 10] => 2
  | [8, 10, 18] => 3
  | [8, 18] => 4
  | [8, 18, 18] => 5
  | [10] => 6
  | [10, 10] => 7
  | [10, 10, 10] => 8
  | [10, 10, 18] => 9
  | [10, 18] => 10
  | [10, 18, 18] => 11
  | [18] => 12
  | [18, 18] => 13
  | _ => 0

set_option maxRecDepth 16384 in
def raysFor (c : Fin 104) (b₀ b₁ b₂ : Bool) : List (Fin 54) :=
  (((List.finRange 3).filter (fun j => pick (b₀,b₁,b₂) j)).map
    (activeRay c)).insertionSort (fun i j => HalData.length i ≤ HalData.length j)

set_option maxRecDepth 16384 in
theorem freeRays_eq (c : Fin 104) (p : Vec) : freeRays c p =
    raysFor c (decide (12 < dot (row12 c 0) p)) (decide (12 < dot (row12 c 1) p))
      (decide (12 < dot (row12 c 2) p)) := by
  have h : (fun j => pick (decide (12 < dot (row12 c 0) p), decide (12 < dot (row12 c 1) p),
      decide (12 < dot (row12 c 2) p)) j) = fun j => decide (12 < dot (row12 c j) p) := by
    funext j
    fin_cases j <;> rfl
  simp only [freeRays, raysFor, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem groups_complete : ∀ (c : Fin 104) (b₀ b₁ b₂ : Bool),
    let ws := (raysFor c b₀ b₁ b₂).map HalData.length
    (histogramGroups.get (groupOf ws)).1 = ws := by decide +kernel

set_option maxRecDepth 16384 in
def labelAt (c : Fin 104) (p : Vec) : Fin 14 :=
  groupOf ((freeRays c p).map HalData.length)

set_option maxRecDepth 16384 in
theorem labelAt_weights (c : Fin 104) (p : Vec) :
    (freeRays c p).map HalData.length = (histogramGroups.get (labelAt c p)).1 := by
  unfold labelAt
  rw [freeRays_eq]
  exact (groups_complete _ _ _ _).symm

set_option maxRecDepth 16384 in
def kind (u : Code) : Fin 14 :=
  groupOf ((raysFor u.1 (decide (12 < u.2.1.val)) (decide (12 < u.2.2.1.val))
    (decide (12 < u.2.2.2.val))).map HalData.length)

set_option maxRecDepth 16384 in
theorem kind_valid (u : Valid FastChart.locate) :
    kind u.val = labelAt u.val.1 (decode u.val) := by
  obtain ⟨h0,h1,h2,_⟩ := (correct_iff _ _).mp u.property
  simp [kind, labelAt, freeRays_eq, h0, h1, h2]

/- One integer holds both the group index and its 15-bit anchor distance code. -/
set_option maxRecDepth 16384 in
def tag (u : Code) : ℕ := (kind u).val * 32768 + HalTable.anchorCode (decode u)


/- Each digit is admitted by its exact residue class and its unique cone owner. -/
set_option maxRecDepth 16384 in
def ledger (c : Fin 104) : List ℕ := (ledgerDigits c).map (fun d => tag (c,d))

set_option maxRecDepth 16384 in
private theorem sum_distinct {V : Type*} [DecidableEq V] (xs : List V) (hx : xs.Nodup) (f : V → ℕ) :
    (xs.map f).sum = ∑ v ∈ xs.toFinset, f v := by
  induction xs with
  | nil => simp
  | cons v t ih =>
    have h := List.nodup_cons.mp hx
    simp [ih h.2, h.1]

set_option maxRecDepth 16384 in
theorem ledger_sum (c : Fin 104) (f : ℕ → ℕ) :
    ((ledger c).map f).sum = ∑ d : Digits,
      if correct FastChart.locate (c,d) then f (tag (c,d)) else 0 := by
  rw [ledger, List.map_map, sum_distinct _ (ledgerDigits_nodup c)]
  rw [← Finset.sum_filter]
  have hs : (ledgerDigits c).toFinset = Finset.univ.filter (fun d : Digits =>
      correct FastChart.locate (c,d) = true) := by
    ext d
    simpa only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and] using
      (mem_ledgerDigits c d)
  rw [hs]
  rfl

set_option maxRecDepth 16384 in
theorem sum_ledger (f : ℕ → ℕ) :
    ∑ u : Valid FastChart.locate, f (tag u.val) = ∑ c : Fin 104, ((ledger c).map f).sum := by
  simp_rw [ledger_sum]
  let t (u : Code) := if correct FastChart.locate u then f (tag u) else 0
  change _ = ∑ c, ∑ d, t (c,d)
  rw [← Fintype.sum_prod_type t]
  change _ = ∑ u : Code, if correct FastChart.locate u then f (tag u) else 0
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype _ (by intro i; simp) (fun u => f (tag u))

end OpenMath.A299274.HalHistogram

/-! Recovery of a finite histogram from an exact evaluation at a base that
exceeds every bin count. -/
namespace OpenMath.A299896.PackedHistogram

private theorem ofDigits_ofFn {n : ℕ} (B : ℕ) (f : Fin n → ℕ) :
    Nat.ofDigits B (List.ofFn f) = ∑ i : Fin n, f i * B ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem counts_on_of_packed {A : Type*} {N : ℕ} (s : Finset A)
    (key : A → Fin N) (expected : Fin N → ℕ) (B : ℕ)
    (hb : 1 < B) (hsize : s.card < B) (hsmall : ∀ k, expected k < B)
    (heval : ∑ a ∈ s, B ^ (key a).val = ∑ k : Fin N, expected k * B ^ k.val) (k : Fin N) :
    (s.filter fun a => key a = k).card = expected k := by
  let count (j : Fin N) := (s.filter fun a => key a = j).card
  have count_lt (j : Fin N) : count j < B :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hsize
  have grouped : ∑ j, count j * B ^ j.val = ∑ a ∈ s, B ^ (key a).val := by
    rw [← Finset.sum_fiberwise s key (fun a => B ^ (key a).val)]
    apply Finset.sum_congr rfl
    intro j _
    calc
      count j * B ^ j.val = ∑ _a ∈ s.filter (fun a => key a = j), B ^ j.val := by
        simp [count]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
  have lists : List.ofFn count = List.ofFn expected := by
    apply Nat.ofDigits_inj_of_len_eq hb (by simp)
    · simpa only [List.forall_mem_ofFn_iff] using count_lt
    · simpa only [List.forall_mem_ofFn_iff] using hsmall
    · simpa only [ofDigits_ofFn] using grouped.trans heval
  exact congrFun (List.ofFn_inj.mp lists) k

/- Each coefficient of a packed histogram is the cardinality of its fiber.
The total size bound ensures that addition produces no carries. -/
theorem counts_of_packed {A : Type*} [Fintype A] {N : ℕ}
    (key : A → Fin N) (expected : Fin N → ℕ) (B : ℕ)
    (hb : 1 < B) (hsize : Fintype.card A < B) (hsmall : ∀ k, expected k < B)
    (heval : ∑ a, B ^ (key a).val = ∑ k : Fin N, expected k * B ^ k.val) (k : Fin N) :
    (Finset.univ.filter fun a => key a = k).card = expected k :=
  counts_on_of_packed Finset.univ key expected B hb hsize hsmall heval k

/- A separate packed identity in each group determines every joint fiber. -/
theorem binned_counts_of_packed {A : Type*} [Fintype A] {G N : ℕ}
    (g : A → Fin G) (d : A → Fin N) (expected : Fin G → Fin N → ℕ) (B : ℕ)
    (hb : 1 < B) (hsize : Fintype.card A < B) (hsmall : ∀ j k, expected j k < B)
    (heval : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => g a = j), B ^ (d a).val =
      ∑ k : Fin N, expected j k * B ^ k.val) (j : Fin G) (k : Fin N) :
    (Finset.univ.filter fun a => g a = j ∧ d a = k).card = expected j k := by
  have hcard := lt_of_le_of_lt (Finset.card_le_card
    (Finset.filter_subset (fun a => g a = j) Finset.univ)) hsize
  simpa only [Finset.filter_filter] using counts_on_of_packed _ d (expected j) B hb
    hcard (hsmall j) (heval j) k

end OpenMath.A299896.PackedHistogram

/-! Exact base-2³² encodings of the 24 distances in each hal anchor row. -/
namespace OpenMath.A299274.HalHistogramWeights

open HalTable

def distFromCode (code : ℕ) (s : Fin 24) : ℕ :=
  (code >>> 8) + ((offsets (code % 256) >>> (3 * s.val)) % 8)

theorem anchorDist_eq (p : HalData.Vec) (s : Fin 24) :
    anchorDist p s = distFromCode (anchorCode p) s := rfl

/- The mass of the 24 three-bit offsets, with one base-2³² digit per distance. -/
private def masses : Array ℕ :=
  #[0x18, 0xa000000090000000400000001, 0x600000003000000060000000300000006, 0x600000003000000060000000500000004,
    0x600000003000000060000000500000004, 0x600000003000000060000000500000004, 0x600000003000000060000000300000006, 0x600000003000000060000000500000004,
    0x20000000200000002000000060000000800000004, 0x20000000300000004000000060000000600000003, 0x20000000400000003000000060000000600000003, 0x20000000300000004000000060000000600000003,
    0x20000000400000003000000060000000600000003, 0x20000000400000006000000060000000400000002, 0x20000000500000005000000060000000400000002, 0x20000000500000005000000060000000400000002,
    0x10000000400000003000000060000000800000002, 0x10000000600000003000000060000000600000002, 0x10000000600000005000000040000000600000002, 0x20000000500000004000000050000000600000002,
    0x30000000600000005000000040000000400000002, 0x30000000800000003000000040000000400000002, 0x20000000200000002000000060000000800000004, 0x20000000300000004000000060000000600000003,
    0x20000000400000003000000060000000600000003, 0x20000000300000004000000060000000600000003, 0x20000000400000003000000060000000600000003, 0x20000000400000006000000060000000400000002,
    0x20000000500000005000000060000000400000002, 0x20000000500000005000000060000000400000002, 0x10000000400000003000000060000000800000002, 0x10000000600000003000000060000000600000002,
    0x10000000600000005000000040000000600000002, 0x20000000500000004000000050000000600000002, 0x30000000600000005000000040000000400000002, 0x30000000800000003000000040000000400000002,
    0x20000000200000004000000070000000700000002, 0x20000000400000005000000060000000500000002, 0x30000000300000005000000070000000500000001, 0x20000000600000005000000050000000400000002,
    0x40000000200000004000000070000000400000003, 0x20000000400000006000000050000000500000002, 0x40000000300000005000000060000000400000002, 0x20000000200000004000000070000000700000002,
    0x20000000400000006000000050000000500000002, 0x40000000300000005000000060000000400000002, 0x20000000600000006000000030000000600000001, 0x40000000400000006000000050000000400000001,
    0x20000000700000006000000030000000400000002, 0x30000000700000005000000030000000500000001, 0x30000000600000006000000040000000400000001, 0x50000000500000005000000050000000300000001,
    0x20000000400000005000000060000000500000002, 0x30000000300000005000000070000000500000001, 0x20000000700000006000000030000000400000002, 0x30000000700000005000000030000000500000001,
    0x30000000600000006000000040000000400000001, 0x50000000500000005000000050000000300000001, 0x20000000600000005000000050000000400000002, 0x30000000800000005000000030000000300000002,
    0x30000000800000005000000030000000300000002, 0x40000000400000005000000060000000300000002, 0x40000000500000006000000050000000300000001, 0x40000000500000006000000050000000300000001,
    0x20000000400000005000000070000000500000001, 0x20000000500000005000000070000000400000001, 0x20000000400000006000000060000000400000002, 0x20000000400000006000000060000000500000001,
    0x20000000400000006000000060000000500000001, 0x30000000600000006000000040000000300000002, 0x30000000600000006000000040000000400000001, 0x40000000600000005000000040000000400000001,
    0x20000000400000005000000070000000500000001, 0x20000000500000005000000070000000400000001, 0x30000000600000006000000040000000300000002, 0x30000000600000006000000040000000400000001,
    0x40000000600000005000000040000000400000001, 0x20000000800000006000000040000000200000002, 0x30000000800000005000000040000000300000001, 0x30000000800000005000000040000000300000001,
    0x40000000800000006000000020000000200000002, 0x50000000800000005000000020000000300000001, 0x50000000800000005000000020000000300000001, 0x40000000400000005000000060000000400000001,
    0x40000000400000005000000060000000400000001, 0x50000000600000005000000040000000300000001, 0x60000000600000004000000040000000300000001, 0x50000000600000005000000040000000300000001,
    0x60000000600000004000000040000000300000001, 0x20000000200000002000000060000000800000004, 0x20000000300000004000000060000000600000003, 0x20000000400000003000000060000000600000003,
    0x20000000300000004000000060000000600000003, 0x20000000400000003000000060000000600000003, 0x20000000400000006000000060000000400000002, 0x20000000500000005000000060000000400000002,
    0x20000000500000005000000060000000400000002, 0x20000000600000004000000060000000400000002, 0x20000000500000004000000050000000600000002, 0x10000000400000003000000060000000800000002,
    0x10000000600000003000000060000000600000002, 0x10000000600000005000000040000000600000002, 0x30000000600000005000000040000000400000002, 0x30000000800000003000000040000000400000002,
    0x20000000200000004000000070000000700000002, 0x40000000200000004000000070000000400000003, 0x20000000400000006000000050000000500000002, 0x40000000300000005000000060000000400000002,
    0x40000000400000005000000060000000300000002, 0x40000000500000006000000050000000300000001, 0x20000000400000005000000060000000500000002, 0x30000000300000005000000070000000500000001,
    0x20000000400000005000000070000000500000001, 0x20000000500000005000000070000000400000001, 0x20000000200000004000000070000000700000002, 0x20000000400000006000000050000000500000002,
    0x40000000300000005000000060000000400000002, 0x20000000600000006000000030000000600000001, 0x40000000400000006000000050000000400000001, 0x20000000700000006000000030000000400000002,
    0x30000000600000006000000040000000400000001, 0x30000000700000005000000030000000500000001, 0x40000000600000005000000040000000400000001, 0x40000000500000005000000060000000300000001,
    0x40000000500000006000000050000000300000001, 0x10000000600000006000000050000000300000003, 0x20000000600000005000000050000000400000002, 0x20000000400000006000000060000000400000002,
    0x20000000400000006000000060000000500000001, 0x20000000400000006000000060000000500000001, 0x30000000600000005000000050000000400000001, 0x30000000600000006000000040000000300000002,
    0x30000000600000006000000040000000400000001, 0x40000000600000005000000040000000400000001, 0x40000000400000005000000060000000400000001, 0x40000000400000005000000060000000400000001,
    0x50000000700000004000000040000000300000001, 0x50000000600000005000000040000000300000001, 0x50000000700000004000000040000000300000001, 0x20000000400000005000000060000000500000002,
    0x30000000300000005000000070000000500000001, 0x20000000700000006000000030000000400000002, 0x30000000700000005000000030000000500000001, 0x30000000600000006000000040000000400000001,
    0x50000000500000005000000050000000300000001, 0x20000000600000005000000050000000400000002, 0x20000000800000006000000030000000200000003, 0x30000000800000005000000030000000300000002,
    0x30000000800000005000000030000000300000002, 0x20000000400000005000000070000000500000001, 0x20000000500000005000000070000000400000001, 0x30000000600000006000000040000000300000002,
    0x30000000600000006000000040000000400000001, 0x40000000600000005000000040000000400000001, 0x40000000800000005000000030000000300000001, 0x30000000800000005000000040000000300000001,
    0x40000000800000006000000020000000200000002, 0x50000000800000005000000020000000300000001, 0x50000000800000005000000020000000300000001, 0x50000000600000005000000040000000300000001,
    0x60000000600000004000000040000000300000001, 0x20000000200000004000000070000000700000002, 0x40000000200000004000000070000000400000003, 0x40000000400000005000000060000000300000002,
    0x20000000400000006000000050000000500000002, 0x40000000300000005000000060000000400000002, 0x40000000500000006000000050000000300000001, 0x20000000400000005000000060000000500000002,
    0x30000000300000005000000070000000500000001, 0x20000000400000005000000070000000500000001, 0x20000000500000005000000070000000400000001, 0x20000000200000004000000070000000700000002,
    0x20000000400000006000000050000000500000002, 0x40000000300000005000000060000000400000002, 0x40000000500000005000000060000000300000001, 0x40000000500000006000000050000000300000001,
    0x20000000600000006000000030000000600000001, 0x40000000400000006000000050000000400000001, 0x20000000700000006000000030000000400000002, 0x30000000600000006000000040000000400000001,
    0x30000000700000005000000030000000500000001, 0x40000000600000005000000040000000400000001, 0x20000000400000006000000060000000400000002, 0x20000000400000006000000060000000500000001,
    0x20000000400000006000000060000000500000001, 0x40000000400000005000000060000000400000001, 0x40000000400000005000000060000000400000001, 0x10000000600000006000000050000000300000003,
    0x20000000600000005000000050000000400000002, 0x30000000600000005000000050000000400000001, 0x30000000600000006000000040000000300000002, 0x30000000600000006000000040000000400000001,
    0x40000000600000005000000040000000400000001, 0x50000000700000004000000040000000300000001, 0x50000000600000005000000040000000300000001, 0x50000000700000004000000040000000300000001,
    0x20000000400000005000000060000000500000002, 0x30000000300000005000000070000000500000001, 0x20000000400000005000000070000000500000001, 0x20000000500000005000000070000000400000001,
    0x20000000600000005000000050000000400000002, 0x30000000600000006000000040000000300000002, 0x30000000600000006000000040000000400000001, 0x40000000600000005000000040000000400000001,
    0x50000000600000005000000040000000300000001, 0x60000000600000004000000040000000300000001, 0x20000000700000006000000030000000400000002, 0x30000000700000005000000030000000500000001,
    0x30000000600000006000000040000000400000001, 0x50000000500000005000000050000000300000001, 0x20000000800000006000000030000000200000003, 0x30000000800000005000000030000000300000002,
    0x30000000800000005000000030000000300000002, 0x40000000800000005000000030000000300000001, 0x30000000800000005000000040000000300000001, 0x40000000800000006000000020000000200000002,
    0x50000000800000005000000020000000300000001, 0x50000000800000005000000020000000300000001, 0x18, 0x18,
    0x18, 0x18, 0x18, 0x18,
    0x18, 0x18, 0x18, 0x18,
    0x18, 0x18, 0x18, 0x18,
    0x18, 0x18, 0x18, 0x18,
    0x18, 0x18, 0x18, 0x18,
    0x18, 0x18, 0x18, 0x18,
    0x18, 0x18, 0x18, 0x18,
    0x18, 0x18, 0x18, 0x18,
    0x18, 0x18, 0x18, 0x18]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedMasses : ∀ i : Fin 256,
    masses[i.val]?.getD 24 = ∑ s : Fin 24,
      (2 ^ 32 : ℕ) ^ ((offsets i.val >>> (3 * s.val)) % 8) := by
  decide +kernel

def rowMass (code : ℕ) : ℕ :=
  (2 ^ 32 : ℕ) ^ (code >>> 8) * (masses[code % 256]?.getD 24)

theorem rowMass_eq (code : ℕ) :
    rowMass code = ∑ s : Fin 24, (2 ^ 32 : ℕ) ^ distFromCode code s := by
  let i : Fin 256 := ⟨code % 256, Nat.mod_lt _ (by decide)⟩
  have h := checkedMasses i
  change masses[code % 256]?.getD 24 = _ at h
  simp only [rowMass, h, Finset.mul_sum, distFromCode, pow_add]
  rfl

end OpenMath.A299274.HalHistogramWeights

namespace OpenMath.A299274.HalData

/- The difference between support gradients on opposite sides of a wall is a
positive multiple of the inward dual row. All identities are integer identities. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem facet_data : ∀ (c : Fin 104) (j : Fin 3),
    let w := facet c j
    0 < w.2.1 ∧ 0 < w.2.2 ∧
    shiftVector (support c - support w.1) w.2.2 =
      shiftVector (row12 c j) w.2.1 := by decide +kernel

theorem dot_shift (a p : Vec) (n : ℕ) :
    dot (shiftVector a n) p = (n : ℤ) * dot a p := by
  simp only [dot, shiftVector]
  ring

theorem dot_subtract (a b p : Vec) : dot (a-b) p = dot a p - dot b p := by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  simp [dot]
  ring

theorem exists_cone (p : Vec) : ∃ c : Fin 104, ∀ j : Fin 3, 0 ≤ dot (row12 c j) p := by
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 104))
    (fun i => dot (support i) p) Finset.univ_nonempty
  refine ⟨c, fun j => ?_⟩
  obtain ⟨hn, hd, hEq⟩ := facet_data c j
  have he := congrArg (fun v => dot v p) hEq
  simp only [dot_shift, dot_subtract] at he
  have hmax := hc (facet c j).1 (Finset.mem_univ _)
  have hnn : 0 ≤ ((facet c j).2.2 : ℤ) *
      (dot (support c) p - dot (support (facet c j).1) p) :=
    mul_nonneg (by positivity) (by omega)
  rw [he] at hnn
  exact nonneg_of_mul_nonneg_right hnn (by exact_mod_cast hn)

set_option maxRecDepth 65536 in
theorem hasPoint_iff (c : Fin 104) (p : Vec) :
    hasPoint c p = true ↔ ∀ j : Fin 3, 0 ≤ dot (row12 c j) p := by
  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

set_option maxRecDepth 65536 in
theorem chart_covers (p : Vec) (j : Fin 3) : 0 ≤ dot (row12 (chart p) j) p := by
  obtain ⟨c,hc⟩ := exists_cone p
  suffices hasPoint (chart p) p = true from (hasPoint_iff _ _).mp this j
  unfold chart
  generalize he : (List.finRange 104).find? (fun c => hasPoint c p) = candidate
  cases candidate with
  | none =>
    exact False.elim ((List.find?_eq_none.mp he c (by simp)) ((hasPoint_iff c p).mpr hc))
  | some c =>
    change hasPoint c p = true
    exact List.find?_some (p := fun i => hasPoint i p) he

end OpenMath.A299274.HalData

/-! Concrete three-dimensional chart rows for the hal net. The finite
identities use integral numerators; division by twelve occurs only in the
abstract fan. -/
namespace OpenMath.A299274.HalData

open OpenMath.A299896

def extRow12 (c : Fin 104) (i : Fin 54) : Vec :=
  if activeRay c 0 = i then row12 c 0 else
  if activeRay c 1 = i then row12 c 1 else
  if activeRay c 2 = i then row12 c 2 else 0

def linearRow (v : Vec) : Vec →+ ℚ where
  toFun p := (dot v p : ℚ) / 12
  map_zero' := by simp [dot]
  map_add' := by
    intro a b
    simp [dot]
    ring

set_option maxRecDepth 65536 in
private theorem incidence_data : ∀ (c : Fin 104) (a b : Fin 3),
    (activeRay c a = activeRay c b ↔ a = b) ∧
    extRow12 c (activeRay c a) = row12 c a ∧
    dot (row12 c a) (ray (activeRay c b)) = (if a=b then 12 else 0) := by decide +kernel

theorem ext_on (c : Fin 104) (j : Fin 3) : extRow12 c (activeRay c j) = row12 c j :=
  (incidence_data c j j).2.1

theorem activeRay_injective (c : Fin 104) : Function.Injective (activeRay c) :=
  fun _ _ h => (incidence_data c _ _).1.mp h

def rayEmbedding (c : Fin 104) : Fin 3 ↪ Fin 54 := ⟨activeRay c, activeRay_injective c⟩

def raySet (c : Fin 104) : Finset (Fin 54) := Finset.univ.map (rayEmbedding c)

theorem mem_raySet {c : Fin 104} {i : Fin 54} : i ∈ raySet c ↔ ∃ j, activeRay c j = i := by
  simp [raySet, rayEmbedding]

theorem ext_off (c : Fin 104) (i : Fin 54) (h : ∀ j, activeRay c j ≠ i) : extRow12 c i = 0 := by
  simp [extRow12, h]

theorem rows_nonneg {c : Fin 104} {p : Vec} (hh : hasPoint c p = true) (i : Fin 54) :
    0 ≤ linearRow (extRow12 c i) p := by
  change 0 ≤ (dot (extRow12 c i) p : ℚ) / 12
  by_cases hi : ∃ j, activeRay c j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [(incidence_data c j j).2.1]
    exact div_nonneg (by exact_mod_cast (hasPoint_iff c p).mp hh j) (by norm_num)
  · push Not at hi
    simp [ext_off c i hi, dot]

def rows : ConeRows (Fin 54) (Fin 104) Vec where
  ray := ray
  active := raySet
  row c i := linearRow (extRow12 c i)
  inactive c i hi := by
    have h := mt mem_raySet.mpr hi
    push Not at h
    ext p
    change (dot (extRow12 c i) p : ℚ) / 12 = 0
    simp [ext_off c i h, dot]
  dual c b hb i := by
    obtain ⟨j,rfl⟩ := mem_raySet.mp hb
    change (dot (extRow12 c i) (ray (activeRay c j)) : ℚ) / 12 = _
    by_cases hi : ∃ k, activeRay c k = i
    · obtain ⟨k,rfl⟩ := hi
      rw [(incidence_data c k k).2.1, (incidence_data c k j).2.2]
      simp only [(incidence_data c j k).1]
      by_cases hkj : k = j
      · subst k; norm_num
      · rw [if_neg hkj, if_neg (Ne.symm hkj)]; norm_num
    · push Not at hi
      simp [hi, ext_off c i hi, dot]
  chart := chart
  covers p i := rows_nonneg ((hasPoint_iff _ _).mpr (chart_covers p)) i

def entryZ (k : Fin 3) (p : Vec) : ℤ := pick p k

private theorem entry_cast (k : Fin 3) (p : Vec) : (entryZ k p : ℚ) = ConeRows.entry k p := by
  fin_cases k <;> rfl

set_option maxRecDepth 65536 in
private theorem inverse_integral : ∀ (c : Fin 104) (a k : Fin 3),
    let term := fun j => dot (row12 c j) (ConeRows.axis a) * entryZ k (ray (activeRay c j))
    12 * entryZ k (ConeRows.axis a) = term 0 + term 1 + term 2 := by decide +kernel

theorem expands : rows.RowExpansion := by
  apply rows.rowExpansion_of_inverse
  intro c a k
  change ConeRows.entry k (ConeRows.axis a) = ∑ j ∈ Finset.univ.map (rayEmbedding c),
    ((dot (extRow12 c j) (ConeRows.axis a) : ℚ) / 12) * ConeRows.entry k (ray j)
  rw [Finset.sum_map, Fin.sum_univ_three]
  simp only [rayEmbedding, Function.Embedding.coeFn_mk, ext_on, ← entry_cast]
  have h := inverse_integral c a k
  dsimp only at h
  have e := congrArg (fun t : ℤ => (t : ℚ)) h
  push_cast at e
  linarith

private theorem reconstruct_axis : ∀ (c : Fin 104) (j : Fin 3),
    let p := ConeRows.axis j
    (12:ℤ) • p = (dot (row12 c 0) p) • ray (activeRay c 0) +
      (dot (row12 c 1) p) • ray (activeRay c 1) +
      (dot (row12 c 2) p) • ray (activeRay c 2) := by decide +kernel

private theorem reconstruct_of_axes (u v w a b d : Vec)
    (basis : ∀ j, let p := ConeRows.axis j
      (12:ℤ) • p = dot u p • a + dot v p • b + dot w p • d) (p : Vec) :
    (12:ℤ) • p = dot u p • a + dot v p • b + dot w p • d := by
  let f : Vec →+ Vec := {
    toFun := fun q => dot u q • a + dot v q • b + dot w q • d
    map_zero' := by simp [dot]
    map_add' := by
      intro x y
      have hd (t : Vec) : dot t (x+y) = dot t x + dot t y := by simp [dot]; ring
      simp only [hd, add_smul]
      abel }
  change (12:ℤ) • p = f p
  have hb (j : Fin 3) : f (ConeRows.axis j) = (12:ℤ) • ConeRows.axis j := (basis j).symm
  have he : p = p.1 • ConeRows.axis 0 + p.2.1 • ConeRows.axis 1 + p.2.2 • ConeRows.axis 2 := by
    ext <;> simp [ConeRows.axis]
  calc
    (12:ℤ) • p = (12:ℤ) • (p.1 • ConeRows.axis 0 + p.2.1 • ConeRows.axis 1 + p.2.2 • ConeRows.axis 2) :=
      congrArg (fun v : Vec => (12:ℤ) • v) he
    _ = f (p.1 • ConeRows.axis 0 + p.2.1 • ConeRows.axis 1 + p.2.2 • ConeRows.axis 2) := by
      simp only [map_add, map_zsmul, hb, smul_add]
      rw [smul_comm (12:ℤ) p.1, smul_comm (12:ℤ) p.2.1, smul_comm (12:ℤ) p.2.2]
    _ = f p := congrArg f he.symm

theorem reconstruct (c : Fin 104) (p : Vec) :
    (12:ℤ) • p = (dot (row12 c 0) p) • ray (activeRay c 0) +
      (dot (row12 c 1) p) • ray (activeRay c 1) +
      (dot (row12 c 2) p) • ray (activeRay c 2) :=
  reconstruct_of_axes _ _ _ _ _ _ (reconstruct_axis c) p


end OpenMath.A299274.HalData

/-! One record per anchor in its unique cone. -/
namespace OpenMath.A299274.HalHistogram

set_option maxRecDepth 100000 in
/- Each entry packs the ray-cost group above its 15-bit anchor code. -/
def ledgerRows : Array (List ℕ) := #[
  [3253, 202416, 202421, 237744, 4559, 203727, 7088, 206256, 206256, 241584, 202420, 237744, 237748, 273072, 203727, 239055, 206256, 241584, 241584, 276912],
  [3360, 202527, 202528, 237855, 2241, 4778, 203946, 4643, 7199, 206367, 203811, 206367, 241695, 202528, 237855, 237856, 273183, 201409, 203946, 239274, 203811, 206367, 241695, 239139, 241695, 277023],
  [4494, 203662, 203662, 238990, 3194, 202357, 202361, 237685, 7029, 206197, 206197, 241525, 202362, 237685, 237689, 273013, 206197, 241525, 241525, 276853],
  [4455, 203623, 203623, 238951, 3173, 202341, 202341, 237669, 7012, 206180, 206180, 241508, 202340, 237668, 237668, 272996, 206180, 241508, 241508, 276836],
  [2311, 6739, 404563, 201479, 205907, 341587, 5443, 403267, 204611, 340291, 6722, 404546, 205890, 341570, 5444, 403266, 204612, 340290, 6740, 11330, 409154, 205908, 210498, 346178, 403266, 440642, 340290, 377666, 404546, 441922, 341570, 378946, 403268, 440642, 340292, 377666, 404564, 409154, 446530, 341588, 346178, 383554],
  [4162, 6210, 41026, 7490, 42306, 401986, 404034, 143938, 405314, 145218, 7490, 42306, 8770, 10818, 45634, 405314, 145218, 406594, 408642, 148546, 401986, 404034, 143938, 405314, 145218, 439362, 441410, 181314, 442690, 182594, 405314, 145218, 406594, 408642, 148546, 442690, 182594, 443970, 446018, 185922],
  [2261, 201429, 4786, 203954, 203954, 239282, 3762, 202930, 202930, 238258, 5298, 204466, 204466, 239794, 6834, 206002, 9394, 208562, 208562, 243890, 401586, 338610, 338610, 308402, 403122, 340146, 340146, 309938, 404658, 341682, 407218, 344242, 344242, 314034],
  [6869, 404693, 206037, 341717, 3795, 401619, 202963, 338643, 5298, 403122, 204466, 340146, 6834, 404658, 206002, 341682, 8370, 406194, 207538, 343218, 9906, 407730, 209074, 344754, 11442, 409266, 210610, 346290, 401586, 438962, 338610, 375986, 403122, 440498, 340146, 377522, 404658, 442034, 341682, 379058, 406194, 443570, 343218, 380594, 407730, 445106, 344754, 382130, 409266, 446642, 346290, 383666],
  [2229, 6835, 404659, 201397, 206003, 341683, 5540, 403364, 204708, 340388, 6681, 404505, 205849, 341529, 5402, 403225, 204570, 340249, 6682, 11289, 409113, 205850, 210457, 346137, 403225, 440601, 340249, 377625, 404505, 441881, 341529, 378905, 403226, 440601, 340250, 377625, 404506, 409113, 446489, 341530, 346137, 383513],
  [4121, 6169, 40985, 7449, 42265, 401945, 403993, 143897, 405273, 145177, 7449, 42265, 8729, 10777, 45593, 405273, 145177, 406553, 408601, 148505, 401945, 403993, 143897, 405273, 145177, 439321, 441369, 181273, 442649, 182553, 405273, 145177, 406553, 408601, 148505, 442649, 182553, 443929, 445977, 185881],
  [4015, 401839, 6575, 404399, 205743, 341423, 934, 398755, 3502, 401315, 202670, 338339, 2467, 400291, 5027, 402851, 204195, 339875, 4003, 401827, 6563, 404387, 205731, 341411, 5539, 403363, 8099, 405923, 207267, 342947, 7075, 404899, 9635, 407459, 208803, 344483, 8611, 406435, 11171, 408995, 210339, 346019, 398758, 436131, 401315, 438691, 338339, 375715, 400291, 437667, 402851, 440227, 339875, 377251, 401827, 439203, 404387, 441763, 341411, 378787, 403363, 440739, 405923, 443299, 342947, 380323, 404899, 442275, 407459, 444835, 344483, 381859, 406435, 443811, 408995, 446371, 346019, 383395],
  [3494, 202659, 202662, 237987, 5027, 204195, 204195, 239523, 6563, 205731, 9123, 208291, 208291, 243619, 401318, 338339, 338342, 308131, 402851, 339875, 339875, 309667, 404387, 341411, 406947, 343971, 343971, 313763],
  [4529, 203697, 203697, 239025, 3505, 202673, 202658, 237986, 5026, 204194, 204194, 239522, 9122, 208290, 208290, 243618, 401317, 338341, 338338, 308130, 402850, 339874, 339874, 309666, 406946, 343970, 343970, 313762],
  [2001, 201169, 6573, 205741, 404397, 341421, 3490, 202658, 401314, 338338, 5026, 204194, 402850, 339874, 6562, 205730, 404386, 341410, 8098, 207266, 405922, 342946, 9634, 208802, 407458, 344482, 6562, 205730, 11170, 210338, 408994, 346018, 401314, 338338, 438690, 375714, 402850, 339874, 440226, 377250, 404386, 341410, 441762, 378786, 405922, 342946, 443298, 380322, 407458, 344482, 444834, 381858, 404386, 341410, 408994, 346018, 446370, 383394],
  [4309, 402133, 1235, 399059, 2738, 400562, 4274, 402098, 5810, 403634, 7346, 405170, 8882, 406706, 399026, 436402, 400562, 437938, 402098, 439474, 403634, 441010, 405170, 442546, 406706, 444082, 6845, 404669, 3772, 401596, 5287, 403111, 6823, 404647, 8359, 406183, 9895, 407719, 11431, 409255, 401575, 438951, 403111, 440487, 404647, 442023, 406183, 443559, 407719, 445095, 409255, 446631, 206013, 341693, 202940, 338620, 204455, 340135, 205991, 341671, 207527, 343207, 209063, 344743, 210599, 346279, 338599, 375975, 340135, 377511, 341671, 379047, 343207, 380583, 344743, 382119, 346279, 383655],
  [3753, 401575, 202921, 338599, 5287, 403111, 204455, 340135, 6823, 404647, 9383, 407207, 208551, 344231, 202919, 338599, 238247, 308391, 204455, 340135, 239783, 309927, 205991, 341671, 208551, 344231, 243879, 314023],
  [2145, 4613, 203781, 201313, 203781, 239109, 3331, 202499, 202498, 237826, 4612, 7170, 206338, 203780, 206338, 241666, 202499, 237827, 237826, 273154, 203780, 206338, 241666, 239108, 241666, 276994],
  [3964, 6524, 205692, 401788, 404348, 341372, 3451, 202619, 401260, 338284, 4972, 204140, 402796, 339820, 6508, 9068, 208236, 404332, 406892, 343916, 202604, 237932, 338284, 308076, 204140, 239468, 339820, 309612, 205676, 208236, 243564, 341356, 343916, 313708],
  [877, 398700, 2412, 400236, 3948, 401772, 5484, 403308, 7020, 404844, 8556, 406380, 398701, 436076, 400236, 437612, 401772, 439148, 403308, 440684, 404844, 442220, 406380, 443756, 3437, 401260, 4972, 402796, 6508, 404332, 8044, 405868, 9580, 407404, 11116, 408940, 401261, 438636, 402796, 440172, 404332, 441708, 405868, 443244, 407404, 444780, 408940, 446316, 202605, 338284, 204140, 339820, 205676, 341356, 207212, 342892, 208748, 344428, 210284, 345964, 338285, 375660, 339820, 377196, 341356, 378732, 342892, 380268, 344428, 381804, 345964, 383340],
  [2657, 5217, 204385, 400480, 403040, 340064, 5984, 8544, 207712, 403808, 406368, 343392, 37470, 40030, 75358, 140382, 142942, 112734, 40798, 43358, 78686, 143710, 146270, 116062],
  [2657, 400479, 5217, 403039, 204385, 340063, 1377, 5983, 403807, 3937, 8543, 406367, 203105, 207711, 343391, 37470, 140382, 40030, 142942, 75358, 112734, 36190, 40798, 143710, 38750, 43358, 146270, 74078, 78686, 116062],
  [5211, 204379, 403035, 340059, 3931, 203099, 8539, 207707, 406363, 343387, 40026, 75354, 142938, 112730, 38746, 74074, 43354, 78682, 146266, 116058],
  [3983, 401807, 6543, 404367, 205711, 341391, 2675, 400499, 5235, 403059, 204403, 340083, 5978, 403802, 8538, 406362, 207706, 343386, 37466, 140378, 40026, 142938, 75354, 112730, 40794, 143706, 43354, 146266, 78682, 116058],
  [3618, 202786, 202786, 238114, 5154, 204322, 204322, 239650, 4130, 6690, 205858, 6690, 9250, 208418, 205858, 208418, 243746, 401442, 338466, 338466, 308258, 402978, 340002, 340002, 309794, 401954, 404514, 341538, 404514, 407074, 344098, 341538, 344098, 313890],
  [1058, 3618, 202786, 398882, 401442, 338466, 2594, 5154, 204322, 400418, 402978, 340002, 4130, 6690, 205858, 401954, 404514, 341538, 5666, 8226, 207394, 403490, 406050, 343074, 7202, 9762, 208930, 405026, 407586, 344610, 8738, 11298, 210466, 406562, 409122, 346146, 398882, 401442, 338466, 436258, 438818, 375842, 400418, 402978, 340002, 437794, 440354, 377378, 401954, 404514, 341538, 439330, 441890, 378914, 403490, 406050, 343074, 440866, 443426, 380450, 405026, 407586, 344610, 442402, 444962, 381986, 406562, 409122, 346146, 443938, 446498, 383522],
  [5563, 403387, 204731, 340411, 4032, 401856, 6592, 404416, 205760, 341440, 5315, 403134, 204483, 340158, 8638, 406462, 11198, 409022, 210366, 346046, 403134, 440510, 340158, 377534, 401855, 439230, 404415, 441790, 341439, 378814, 403138, 440510, 340162, 377534, 406462, 443838, 409022, 446398, 346046, 383422],
  [1496, 36311, 3026, 37591, 6104, 40919, 400850, 140503, 403928, 143831, 2755, 37566, 6078, 40894, 7358, 42174, 403902, 143806, 405182, 145086, 6079, 40894, 7358, 42174, 10686, 45502, 405182, 145086, 408510, 148414, 400578, 140478, 403902, 143806, 405182, 145086, 441278, 181182, 442558, 182462, 403903, 143806, 405182, 145086, 408510, 148414, 442558, 182462, 445886, 185790],
  [3617, 401441, 202785, 338465, 5153, 402977, 204321, 340001, 6689, 404513, 205857, 341537, 8225, 406049, 207393, 343073, 9761, 407585, 208929, 344609, 6689, 11297, 409121, 205857, 210465, 346145, 401441, 438817, 338465, 375841, 402977, 440353, 340001, 377377, 404513, 441889, 341537, 378913, 406049, 443425, 343073, 380449, 407585, 444961, 344609, 381985, 404513, 409121, 446497, 341537, 346145, 383521],
  [2081, 4641, 203809, 201249, 203809, 239137, 3617, 202785, 202785, 238113, 5153, 204321, 204321, 239649, 6689, 9249, 208417, 205857, 208417, 243745, 401441, 338465, 338465, 308257, 402977, 340001, 340001, 309793, 404513, 407073, 344097, 341537, 344097, 313889],
  [6585, 205753, 404409, 341433, 5303, 204471, 403127, 340151, 6584, 205752, 404406, 341430, 5306, 204474, 403126, 340150, 11190, 210358, 409014, 346038, 403126, 340150, 440502, 377526, 404408, 341432, 441782, 378806, 403130, 340154, 440502, 377526, 409014, 346038, 446390, 383414],
  [4044, 401868, 2762, 400586, 6089, 403913, 37577, 140489, 40905, 143817, 4024, 401846, 7350, 405174, 6070, 403894, 42166, 145078, 40886, 143798, 8630, 406454, 7350, 405174, 10678, 408502, 42166, 145078, 45494, 148406, 401848, 439222, 405174, 442550, 403894, 441270, 145078, 182454, 143798, 181174, 406454, 443830, 405174, 442550, 408502, 445878, 145078, 182454, 148406, 185782],
  [2962, 400786, 1437, 6045, 403869, 37532, 140444, 36252, 40860, 143772, 5501, 403325, 3973, 8581, 406405, 40067, 142979, 38787, 43395, 146307, 204669, 340349, 203141, 207749, 343429, 75395, 112771, 74115, 78723, 116099],
  [2698, 37507, 6020, 40835, 400521, 140419, 403844, 143747, 5258, 40067, 8580, 43395, 403081, 142979, 406404, 146307, 204426, 75395, 207748, 78723, 340105, 112771, 343428, 116099],
  [4116, 401940, 1044, 398868, 2580, 400404, 4116, 401940, 5652, 403476, 7188, 405012, 8724, 406548, 398868, 436244, 400404, 437780, 401940, 439316, 403476, 440852, 405012, 442388, 406548, 443924, 6676, 404500, 3604, 401428, 5140, 402964, 6676, 404500, 8212, 406036, 9748, 407572, 11284, 409108, 401428, 438804, 402964, 440340, 404500, 441876, 406036, 443412, 407572, 444948, 409108, 446484, 205844, 341524, 202772, 338452, 204308, 339988, 205844, 341524, 207380, 343060, 208916, 344596, 210452, 346132, 338452, 375828, 339988, 377364, 341524, 378900, 343060, 380436, 344596, 381972, 346132, 383508],
  [3604, 401428, 202772, 338452, 5140, 402964, 204308, 339988, 6676, 404500, 9236, 407060, 208404, 344084, 202772, 338452, 238100, 308244, 204308, 339988, 239636, 309780, 205844, 341524, 208404, 344084, 243732, 313876],
  [3696, 202864, 401518, 338542, 5230, 204398, 403054, 340078, 6766, 9326, 208494, 404590, 407150, 344174, 202862, 238190, 338542, 308334, 204398, 239726, 340078, 309870, 205934, 208494, 243822, 341614, 344174, 313966],
  [1171, 398967, 2679, 400503, 4215, 402039, 5751, 403575, 7287, 405111, 4250, 8823, 406647, 398995, 436343, 400503, 437879, 402039, 439415, 403575, 440951, 405111, 442487, 402074, 406647, 444023, 3710, 401518, 5230, 403054, 6766, 404590, 8302, 406126, 9838, 407662, 6786, 11374, 409198, 401534, 438894, 403054, 440430, 404590, 441966, 406126, 443502, 407662, 445038, 404610, 409198, 446574, 202878, 338542, 204398, 340078, 205934, 341614, 207470, 343150, 209006, 344686, 205954, 210542, 346222, 338558, 375918, 340078, 377454, 341614, 378990, 343150, 380526, 344686, 382062, 341634, 346222, 383598],
  [3346, 202514, 202513, 237841, 2184, 4629, 203797, 4721, 7185, 206353, 203889, 206353, 241681, 202514, 237842, 237841, 273169, 201352, 203797, 239125, 203889, 206353, 241681, 239217, 241681, 277009],
  [3603, 202771, 401427, 338451, 5139, 204307, 402963, 339987, 4627, 203795, 9235, 208403, 407059, 344083, 202771, 238099, 338451, 308243, 204307, 239635, 339987, 309779, 203795, 239123, 208403, 243731, 344083, 313875],
  [2067, 6675, 404499, 3603, 401427, 5139, 402963, 6675, 404499, 8211, 406035, 9747, 407571, 6675, 11283, 409107, 401427, 438803, 402963, 440339, 404499, 441875, 406035, 443411, 407571, 444947, 404499, 409107, 446483, 201235, 205843, 341523, 202771, 338451, 204307, 339987, 205843, 341523, 207379, 343059, 208915, 344595, 205843, 210451, 346131, 338451, 375827, 339987, 377363, 341523, 378899, 343059, 380435, 344595, 381971, 341523, 346131, 383507],
  [2712, 37527, 3999, 6039, 40855, 400536, 140439, 401823, 403863, 143767, 5249, 40063, 6535, 8575, 43391, 403073, 142975, 404359, 406399, 146303, 204417, 75391, 205703, 207743, 78719, 340097, 112767, 341383, 343423, 116095],
  [5254, 403078, 3968, 8576, 406400, 40063, 142975, 38783, 43391, 146303, 204422, 340102, 203136, 207744, 343424, 75391, 112767, 74111, 78719, 116095],
  [3335, 202502, 202503, 237830, 4614, 203782, 7174, 206342, 206342, 241670, 202502, 237830, 237830, 273158, 203782, 239110, 206342, 241670, 241670, 276998],
  [870, 398694, 2406, 400230, 3942, 401766, 5478, 403302, 7014, 404838, 8550, 406374, 398694, 436070, 400230, 437606, 401766, 439142, 403302, 440678, 404838, 442214, 406374, 443750, 3426, 401250, 4962, 402786, 6498, 404322, 8034, 405858, 9570, 407394, 11106, 408930, 401250, 438626, 402786, 440162, 404322, 441698, 405858, 443234, 407394, 444770, 408930, 446306, 202594, 338274, 204130, 339810, 205666, 341346, 207202, 342882, 208738, 344418, 210274, 345954, 338274, 375650, 339810, 377186, 341346, 378722, 342882, 380258, 344418, 381794, 345954, 383330],
  [3426, 401250, 202594, 338274, 4962, 402786, 204130, 339810, 6498, 404322, 9058, 406882, 208226, 343906, 202594, 338274, 237922, 308066, 204130, 339810, 239458, 309602, 205666, 341346, 208226, 343906, 243554, 313698],
  [2891, 37706, 4183, 6218, 41034, 400715, 140618, 402007, 404042, 143946, 4170, 6218, 41034, 7498, 42314, 401994, 404042, 143946, 405322, 145226, 7498, 42314, 8778, 10826, 45642, 405322, 145226, 406602, 408650, 148554, 401994, 404042, 143946, 405322, 145226, 439370, 441418, 181322, 442698, 182602, 405322, 145226, 406602, 408650, 148554, 442698, 182602, 443978, 446026, 185930],
  [6743, 404567, 205911, 341591, 5451, 403275, 204619, 340299, 6730, 404554, 205898, 341578, 5450, 403274, 204618, 340298, 11338, 409162, 210506, 346186, 403274, 440650, 340298, 377674, 404554, 441930, 341578, 378954, 403274, 440650, 340298, 377674, 409162, 446538, 346186, 383562],
  [2886, 400710, 6213, 404037, 37701, 140613, 41029, 143941, 7493, 405317, 6213, 404037, 42309, 145221, 41029, 143941, 7493, 405317, 10821, 408645, 42309, 145221, 45637, 148549, 405317, 442693, 404037, 441413, 145221, 182597, 143941, 181317, 405317, 442693, 408645, 446021, 145221, 182597, 148549, 185925],
  [4181, 6741, 205909, 402005, 404565, 341589, 5446, 204614, 403270, 340294, 4165, 6725, 205893, 401989, 404549, 341573, 5445, 204613, 403269, 340293, 8773, 11333, 210501, 406597, 409157, 346181, 403269, 340293, 440645, 377669, 401989, 404549, 341573, 439365, 441925, 378949, 403269, 340293, 440645, 377669, 406597, 409157, 346181, 443973, 446533, 383557],
  [2320, 6767, 404591, 201488, 205935, 341615, 5480, 403304, 204648, 340328, 6664, 404488, 205832, 341512, 5412, 403208, 204580, 340232, 6694, 11272, 409096, 205862, 210440, 346120, 403208, 440584, 340232, 377608, 404488, 441864, 341512, 378888, 403236, 440584, 340260, 377608, 404518, 409096, 446472, 341542, 346120, 383496],
  [2922, 37643, 4216, 6155, 40971, 400746, 140555, 402040, 403979, 143883, 4104, 6152, 40968, 7432, 42248, 401928, 403976, 143880, 405256, 145160, 7432, 42248, 8712, 10760, 45576, 405256, 145160, 406536, 408584, 148488, 401928, 403976, 143880, 405256, 145160, 439304, 441352, 181256, 442632, 182536, 405256, 145160, 406536, 408584, 148488, 442632, 182536, 443912, 445960, 185864],
  [4673, 203841, 203841, 239169, 3648, 202816, 202789, 238117, 5157, 204325, 204325, 239653, 9253, 208421, 208421, 243749, 401445, 338469, 338469, 308261, 402981, 340005, 340005, 309797, 407077, 344101, 344101, 313893],
  [2134, 201302, 6727, 205895, 404551, 341575, 3623, 202791, 401447, 338471, 5157, 204325, 402981, 340005, 6693, 205861, 404517, 341541, 8229, 207397, 406053, 343077, 9765, 208933, 407589, 344613, 6693, 205861, 11301, 210469, 409125, 346149, 401445, 338469, 438821, 375845, 402981, 340005, 440357, 377381, 404517, 341541, 441893, 378917, 406053, 343077, 443429, 380453, 407589, 344613, 444965, 381989, 404517, 341541, 409125, 346149, 446501, 383525],
  [4111, 6671, 205839, 401935, 404495, 341519, 5391, 204559, 403215, 340239, 4110, 6670, 205838, 401933, 404493, 341517, 5390, 204558, 403213, 340237, 8717, 11277, 210445, 406541, 409101, 346125, 403213, 340237, 440589, 377613, 401934, 404494, 341518, 439309, 441869, 378893, 403214, 340238, 440589, 377613, 406541, 409101, 346125, 443917, 446477, 383501],
  [2831, 400655, 6157, 403981, 37645, 140557, 40973, 143885, 7437, 405261, 6157, 403981, 42253, 145165, 40973, 143885, 7437, 405261, 10765, 408589, 42253, 145165, 45581, 148493, 405261, 442637, 403981, 441357, 145165, 182541, 143885, 181261, 405261, 442637, 408589, 445965, 145165, 182541, 148493, 185869],
  [1550, 36365, 2857, 37641, 6153, 40969, 400681, 140553, 403977, 143881, 2830, 37645, 6153, 40969, 7433, 42249, 403977, 143881, 405257, 145161, 6158, 40973, 7433, 42249, 10761, 45577, 405257, 145161, 408585, 148489, 400654, 140557, 403977, 143881, 405257, 145161, 441353, 181257, 442633, 182537, 403982, 143885, 405257, 145161, 408585, 148489, 442633, 182537, 445961, 185865],
  [4146, 401970, 6706, 404530, 205874, 341554, 5417, 403241, 204585, 340265, 4106, 401929, 6666, 404489, 205834, 341513, 5386, 403209, 204554, 340233, 8713, 406537, 11273, 409097, 210441, 346121, 403209, 440585, 340233, 377609, 401930, 439305, 404490, 441865, 341514, 378889, 403210, 440585, 340234, 377609, 406537, 443913, 409097, 446473, 346121, 383497],
  [3991, 401815, 7319, 405143, 6039, 403863, 42135, 145047, 40855, 143767, 8599, 406423, 7319, 405143, 10647, 408471, 42135, 145047, 45463, 148375, 401815, 439191, 405143, 442519, 403863, 441239, 145047, 182423, 143767, 181143, 406423, 443799, 405143, 442519, 408471, 445847, 145047, 182423, 148375, 185751],
  [6559, 205727, 404383, 341407, 5272, 204440, 403096, 340120, 6551, 205719, 404375, 341399, 5271, 204439, 403095, 340119, 11159, 210327, 408983, 346007, 403095, 340119, 440471, 377495, 404375, 341399, 441751, 378775, 403095, 340119, 440471, 377495, 408983, 346007, 446359, 383383],
  [3469, 202637, 401293, 338317, 5005, 204173, 402829, 339853, 6541, 9101, 208269, 404365, 406925, 343949, 202637, 237965, 338317, 308109, 204173, 239501, 339853, 309645, 205709, 208269, 243597, 341389, 343949, 313741],
  [916, 398733, 2445, 400269, 3981, 401805, 5517, 403341, 7053, 404877, 3998, 8589, 406413, 398740, 436109, 400269, 437645, 401805, 439181, 403341, 440717, 404877, 442253, 401822, 406413, 443789, 3483, 401293, 5005, 402829, 6541, 404365, 8077, 405901, 9613, 407437, 6558, 11149, 408973, 401300, 438669, 402829, 440205, 404365, 441741, 405901, 443277, 407437, 444813, 404382, 408973, 446349, 202651, 338317, 204173, 339853, 205709, 341389, 207245, 342925, 208781, 344461, 205726, 210317, 345997, 338324, 375693, 339853, 377229, 341389, 378765, 342925, 380301, 344461, 381837, 341406, 345997, 383373],
  [2716, 400540, 6044, 403868, 37532, 140444, 40860, 143772, 5276, 403100, 8604, 406428, 40092, 143004, 43420, 146332, 204444, 340124, 207772, 343452, 75420, 112796, 78748, 116124],
  [3997, 38812, 5522, 40092, 8605, 43420, 403346, 143004, 406429, 146332, 203165, 74140, 204690, 75420, 207773, 78748, 340370, 112796, 343453, 116124],
  [2334, 201502, 6824, 205992, 404648, 341672, 5537, 204705, 403361, 340385, 6678, 205846, 404502, 341526, 5419, 204587, 403222, 340246, 6709, 205877, 11286, 210454, 409110, 346134, 403222, 340246, 440598, 377622, 404502, 341526, 441878, 378902, 403243, 340267, 440598, 377622, 404533, 341557, 409110, 346134, 446486, 383510],
  [4275, 402099, 2980, 400804, 6169, 403993, 37657, 140569, 40985, 143897, 4118, 401942, 7446, 405270, 6166, 403990, 42262, 145174, 40982, 143894, 8726, 406550, 7446, 405270, 10774, 408598, 42262, 145174, 45590, 148502, 401942, 439318, 405270, 442646, 403990, 441366, 145174, 182550, 143894, 181270, 406550, 443926, 405270, 442646, 408598, 445974, 145174, 182550, 148502, 185878],
  [2136, 6732, 404556, 201304, 205900, 341580, 3642, 401466, 202810, 338490, 5172, 402996, 204340, 340020, 6708, 404532, 205876, 341556, 8244, 406068, 207412, 343092, 9780, 407604, 208948, 344628, 6708, 11316, 409140, 205876, 210484, 346164, 401460, 438836, 338484, 375860, 402996, 440372, 340020, 377396, 404532, 441908, 341556, 378932, 406068, 443444, 343092, 380468, 407604, 444980, 344628, 382004, 404532, 409140, 446516, 341556, 346164, 383540],
  [4681, 203849, 203849, 239177, 3656, 202804, 202824, 238132, 5172, 204340, 204340, 239668, 9268, 208436, 208436, 243764, 401460, 338484, 338484, 308276, 402996, 340020, 340020, 309812, 407092, 344116, 344116, 313908],
  [4152, 6712, 205880, 401976, 404536, 341560, 5420, 204588, 403244, 340268, 4120, 6680, 205848, 401943, 404503, 341527, 5400, 204568, 403223, 340247, 8727, 11287, 210455, 406551, 409111, 346135, 403223, 340247, 440599, 377623, 401944, 404504, 341528, 439319, 441879, 378903, 403224, 340248, 440599, 377623, 406551, 409111, 346135, 443927, 446487, 383511],
  [2860, 400684, 1564, 6167, 403991, 37655, 140567, 36379, 40983, 143895, 2844, 7447, 405271, 6167, 403991, 37659, 42263, 145175, 40983, 143895, 7447, 405271, 6172, 10775, 408599, 42263, 145175, 40987, 45591, 148503, 400668, 405271, 442647, 403991, 441367, 140571, 145175, 182551, 143895, 181271, 405271, 442647, 403996, 408599, 445975, 145175, 182551, 143899, 148503, 185879],
  [1, 4158, 401982, 2099, 6698, 404522, 201267, 205866, 341546, 1085, 398909, 3624, 401448, 202792, 338472, 2621, 400445, 5160, 402984, 204328, 340008, 4157, 401981, 6696, 404520, 205864, 341544, 5693, 403517, 8232, 406056, 207400, 343080, 7229, 405053, 9768, 407592, 208936, 344616, 4159, 8765, 406589, 6696, 11304, 409128, 205864, 210472, 346152, 398909, 436285, 401448, 438824, 338472, 375848, 400445, 437821, 402984, 440360, 340008, 377384, 401981, 439357, 404520, 441896, 341544, 378920, 403517, 440893, 406056, 443432, 343080, 380456, 405053, 442429, 407592, 444968, 344616, 381992, 401983, 406589, 443965, 404520, 409128, 446504, 341544, 346152, 383528],
  [2105, 4655, 203823, 201273, 203823, 239151, 3624, 202792, 202792, 238120, 5160, 204328, 204328, 239656, 6701, 9256, 208424, 205869, 208424, 243752, 401448, 338472, 338472, 308264, 402984, 340008, 340008, 309800, 404525, 407080, 344104, 341549, 344104, 313896],
  [4125, 401949, 6685, 404509, 205853, 341533, 5405, 403229, 204573, 340253, 4124, 401947, 6684, 404507, 205852, 341531, 5404, 403227, 204572, 340251, 8731, 406555, 11291, 409115, 210459, 346139, 403227, 440603, 340251, 377627, 401948, 439323, 404508, 441883, 341532, 378907, 403228, 440603, 340252, 377627, 406555, 443931, 409115, 446491, 346139, 383515],
  [2845, 37659, 6171, 40987, 400669, 140571, 403995, 143899, 6171, 40987, 7451, 42267, 403995, 143899, 405275, 145179, 7451, 42267, 10779, 45595, 405275, 145179, 408603, 148507, 403995, 143899, 405275, 145179, 441371, 181275, 442651, 182555, 405275, 145179, 408603, 148507, 442651, 182555, 445979, 185883],
  [2111, 201279, 4669, 203837, 203837, 239165, 3645, 202813, 202813, 238141, 5181, 204349, 204349, 239677, 6719, 205887, 9277, 208445, 208445, 243773, 401469, 338493, 338493, 308285, 403005, 340029, 340029, 309821, 404543, 341567, 407101, 344125, 344125, 313917],
  [2110, 201278, 6718, 205886, 404542, 341566, 3645, 202813, 401469, 338493, 5181, 204349, 403005, 340029, 6717, 205885, 404541, 341565, 8253, 207421, 406077, 343101, 9789, 208957, 407613, 344637, 6717, 205885, 11325, 210493, 409149, 346173, 401469, 338493, 438845, 375869, 403005, 340029, 440381, 377405, 404541, 341565, 441917, 378941, 406077, 343101, 443453, 380477, 407613, 344637, 444989, 382013, 404541, 341565, 409149, 346173, 446525, 383549],
  [3446, 401259, 4969, 402793, 6505, 404329, 8041, 405865, 9577, 407401, 6505, 11113, 408937, 401257, 438633, 402793, 440169, 404329, 441705, 405865, 443241, 407401, 444777, 404329, 408937, 446313, 202614, 338283, 204137, 339817, 205673, 341353, 207209, 342889, 208745, 344425, 205673, 210281, 345961, 338281, 375657, 339817, 377193, 341353, 378729, 342889, 380265, 344425, 381801, 341353, 345961, 383337],
  [1936, 6516, 404340, 201104, 205684, 341364, 3433, 401257, 202601, 338281, 4969, 402793, 204137, 339817, 4470, 9065, 406889, 203638, 208233, 343913, 202601, 338281, 237929, 308073, 204137, 339817, 239465, 309609, 203638, 208233, 343913, 238966, 243561, 313705],
  [6776, 404600, 5482, 403306, 8715, 406539, 40203, 143115, 43531, 146443, 205944, 341624, 204650, 340330, 207883, 343563, 75531, 112907, 78859, 116235],
  [2170, 4107, 38923, 5388, 40203, 6668, 8715, 43531, 403212, 143115, 404492, 406539, 146443, 201338, 203275, 74251, 204556, 75531, 205836, 207883, 78859, 340236, 112907, 341516, 343563, 116235],
  [6775, 404599, 3703, 401527, 5239, 403063, 6775, 404599, 8311, 406135, 9847, 407671, 11383, 409207, 401527, 438903, 403063, 440439, 404599, 441975, 406135, 443511, 407671, 445047, 409207, 446583, 205943, 341623, 202871, 338551, 204407, 340087, 205943, 341623, 207479, 343159, 209015, 344695, 210551, 346231, 338551, 375927, 340087, 377463, 341623, 378999, 343159, 380535, 344695, 382071, 346231, 383607],
  [2202, 201370, 6810, 205978, 404634, 341658, 3731, 202899, 401555, 338579, 5239, 204407, 403063, 340087, 4727, 203895, 9335, 208503, 407159, 344183, 202871, 238199, 338551, 308343, 204407, 239735, 340087, 309879, 203895, 239223, 208503, 243831, 344183, 313975],
  [4178, 402002, 1084, 398908, 2614, 400438, 4150, 401974, 5686, 403510, 7222, 405046, 8758, 406582, 398902, 436278, 400438, 437814, 401974, 439350, 403510, 440886, 405046, 442422, 406582, 443958, 6738, 404562, 3663, 401468, 5174, 402998, 6710, 404534, 8246, 406070, 9782, 407606, 11318, 409142, 401462, 438838, 402998, 440374, 404534, 441910, 406070, 443446, 407606, 444982, 409142, 446518, 205906, 341586, 202831, 338492, 204342, 340022, 205878, 341558, 207414, 343094, 208950, 344630, 210486, 346166, 338486, 375862, 340022, 377398, 341558, 378934, 343094, 380470, 344630, 382006, 346166, 383542],
  [3638, 401462, 202806, 338486, 5174, 402998, 204342, 340022, 6710, 404534, 9270, 407094, 208438, 344118, 202806, 338486, 238134, 308278, 204342, 340022, 239670, 309814, 205878, 341558, 208438, 344118, 243766, 313910],
  [2896, 37712, 6224, 41040, 400720, 140624, 404048, 143952, 5456, 40272, 8784, 43600, 403280, 143184, 406608, 146512, 204624, 75600, 207952, 78928, 340304, 112976, 343632, 116304],
  [2896, 400720, 1616, 6224, 404048, 37712, 140624, 36432, 41040, 143952, 5456, 403280, 4176, 8784, 406608, 40272, 143184, 38992, 43600, 146512, 204624, 340304, 203344, 207952, 343632, 75600, 112976, 74320, 78928, 116304],
  [3374, 202542, 202542, 237870, 2381, 4663, 203831, 4657, 7214, 206382, 203825, 206382, 241710, 202542, 237870, 237870, 273198, 201549, 203831, 239159, 203825, 206382, 241710, 239153, 241710, 277038],
  [1083, 398896, 2608, 400432, 4144, 401968, 5680, 403504, 7216, 405040, 4177, 8752, 406576, 398907, 436272, 400432, 437808, 401968, 439344, 403504, 440880, 405040, 442416, 402001, 406576, 443952, 3662, 401456, 5168, 402992, 6704, 404528, 8240, 406064, 9776, 407600, 6737, 11312, 409136, 401467, 438832, 402992, 440368, 404528, 441904, 406064, 443440, 407600, 444976, 404561, 409136, 446512, 202830, 338480, 204336, 340016, 205872, 341552, 207408, 343088, 208944, 344624, 205905, 210480, 346160, 338491, 375856, 340016, 377392, 341552, 378928, 343088, 380464, 344624, 382000, 341585, 346160, 383536],
  [3632, 202800, 401456, 338480, 5168, 204336, 402992, 340016, 6704, 9264, 208432, 404528, 407088, 344112, 202800, 238128, 338480, 308272, 204336, 239664, 340016, 309808, 205872, 208432, 243760, 341552, 344112, 313904],
  [5213, 403037, 204381, 340061, 6493, 404317, 205661, 341341, 5292, 403036, 204460, 340060, 6608, 11100, 408924, 205776, 210268, 345948, 403036, 440412, 340060, 377436, 404316, 441692, 341340, 378716, 403116, 440412, 340140, 377436, 404432, 408924, 446300, 341456, 345948, 383324],
  [2732, 37468, 3933, 5980, 40796, 7260, 42076, 401757, 403804, 143708, 405084, 144988, 4048, 5980, 40796, 7260, 42076, 8540, 10588, 45404, 405084, 144988, 406364, 408412, 148316, 400556, 140380, 401756, 403804, 143708, 405084, 144988, 439132, 441180, 181084, 442460, 182364, 401872, 403804, 143708, 405084, 144988, 406364, 408412, 148316, 442460, 182364, 443740, 445788, 185692],
  [3430, 401254, 202598, 338278, 4966, 402790, 204134, 339814, 6502, 404326, 9062, 406886, 208230, 343910, 202598, 338278, 237926, 308070, 204134, 339814, 239462, 309606, 205670, 341350, 208230, 343910, 243558, 313702],
  [3430, 401254, 4966, 402790, 6502, 404326, 8038, 405862, 9574, 407398, 11110, 408934, 401254, 438630, 402790, 440166, 404326, 441702, 405862, 443238, 407398, 444774, 408934, 446310, 202598, 338278, 204134, 339814, 205670, 341350, 207206, 342886, 208742, 344422, 210278, 345958, 338278, 375654, 339814, 377190, 341350, 378726, 342886, 380262, 344422, 381798, 345958, 383334],
  [2147, 6540, 404364, 5234, 403058, 3929, 8537, 406361, 40025, 142937, 38745, 43353, 146265, 201315, 205708, 341388, 204402, 340082, 203097, 207705, 343385, 75353, 112729, 74073, 78681, 116057],
  [5291, 40025, 6597, 8537, 43353, 403115, 142937, 404421, 406361, 146265, 204459, 75353, 205765, 207705, 78681, 340139, 112729, 341445, 343385, 116057],
  [6539, 404363, 3477, 401291, 5003, 402827, 6539, 404363, 8075, 405899, 9611, 407435, 11147, 408971, 401291, 438667, 402827, 440203, 404363, 441739, 405899, 443275, 407435, 444811, 408971, 446347, 205707, 341387, 202645, 338315, 204171, 339851, 205707, 341387, 207243, 342923, 208779, 344459, 210315, 345995, 338315, 375691, 339851, 377227, 341387, 378763, 342923, 380299, 344459, 381835, 345995, 383371],
  [1952, 201120, 6553, 205721, 404377, 341401, 3473, 202641, 401297, 338321, 5003, 204171, 402827, 339851, 4502, 203670, 9099, 208267, 406923, 343947, 202635, 237963, 338315, 308107, 204171, 239499, 339851, 309643, 203670, 238998, 208267, 243595, 343947, 313739],
  [4041, 6089, 40905, 7369, 42185, 401865, 403913, 143817, 405193, 145097, 7369, 42185, 8649, 10697, 45513, 405193, 145097, 406473, 408521, 148425, 401865, 403913, 143817, 405193, 145097, 439241, 441289, 181193, 442569, 182473, 405193, 145097, 406473, 408521, 148425, 442569, 182473, 443849, 445897, 185801],
  [6604, 404428, 205772, 341452, 5322, 403146, 204490, 340170, 6601, 404425, 205769, 341449, 5321, 403145, 204489, 340169, 11209, 409033, 210377, 346057, 403145, 440521, 340169, 377545, 404425, 441801, 341449, 378825, 403145, 440521, 340169, 377545, 409033, 446409, 346057, 383433],
  [3526, 202694, 401348, 338372, 5060, 204228, 402884, 339908, 6596, 205764, 404420, 341444, 8132, 207300, 405956, 342980, 9668, 208836, 407492, 344516, 6596, 205764, 11204, 210372, 409028, 346052, 401348, 338372, 438724, 375748, 402884, 339908, 440260, 377284, 404420, 341444, 441796, 378820, 405956, 342980, 443332, 380356, 407492, 344516, 444868, 381892, 404420, 341444, 409028, 346052, 446404, 383428],
  [1997, 201165, 4551, 203719, 203719, 239047, 3528, 202696, 202692, 238020, 5060, 204228, 204228, 239556, 6603, 205771, 9156, 208324, 208324, 243652, 401352, 338376, 338372, 308164, 402884, 339908, 339908, 309700, 404427, 341451, 406980, 344004, 344004, 313796],
  [5586, 204754, 403410, 340434, 4056, 6616, 205784, 401880, 404440, 341464, 5335, 204503, 403159, 340183, 8663, 11223, 210391, 406487, 409047, 346071, 403159, 340183, 440535, 377559, 401879, 404439, 341463, 439255, 441815, 378839, 403159, 340183, 440535, 377559, 406487, 409047, 346071, 443863, 446423, 383447],
  [2775, 7383, 405207, 6103, 403927, 37591, 42199, 145111, 40919, 143831, 7383, 405207, 6103, 10711, 408535, 42199, 145111, 40919, 45527, 148439, 400599, 405207, 442583, 403927, 441303, 140503, 145111, 182487, 143831, 181207, 405207, 442583, 403927, 408535, 445911, 145111, 182487, 143831, 148439, 185815],
  [980, 398798, 3534, 401358, 202702, 338382, 2510, 400334, 5070, 402894, 204238, 339918, 4046, 401870, 6606, 404430, 205774, 341454, 5582, 403406, 8142, 405966, 207310, 342990, 7118, 404942, 9678, 407502, 208846, 344526, 8654, 406478, 11214, 409038, 210382, 346062, 398804, 436174, 401358, 438734, 338382, 375758, 400334, 437710, 402894, 440270, 339918, 377294, 401870, 439246, 404430, 441806, 341454, 378830, 403406, 440782, 405966, 443342, 342990, 380366, 404942, 442318, 407502, 444878, 344526, 381902, 406478, 443854, 409038, 446414, 346062, 383438],
  [3542, 202702, 202710, 238030, 5070, 204238, 204238, 239566, 4057, 6606, 205774, 6617, 9166, 208334, 205785, 208334, 243662, 401364, 338382, 338388, 308174, 402894, 339918, 339918, 309710, 401881, 404430, 341454, 404441, 406990, 344014, 341465, 344014, 313806]
]

end OpenMath.A299274.HalHistogram

/-! The packed totals of the ledger agree with the coefficient tables used
in the generating function. -/
namespace OpenMath.A299274.HalHistogram

open HalHistogramWeights HalGeneratingFunction


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def CorrectMass (j : Fin 14) : Prop :=
  (∑ c : Fin 104, ((ledgerRows[c.val]!).map
      (fun x => if x / 32768 = j.val then rowMass (x % 32768) else 0)).sum) =
    ∑ k : Fin 136, ((histogramGroups.get j).2.getD k.val 0).toNat * (2 ^ 32 : ℕ) ^ k.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private instance (j : Fin 14) : Decidable (CorrectMass j) := by unfold CorrectMass; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev CheckedMass := {j : Fin 14 // CorrectMass j}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group00 : CheckedMass := ⟨0, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group01 : CheckedMass := ⟨1, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group02 : CheckedMass := ⟨2, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group03 : CheckedMass := ⟨3, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group04 : CheckedMass := ⟨4, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group05 : CheckedMass := ⟨5, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group06 : CheckedMass := ⟨6, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group07 : CheckedMass := ⟨7, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group08 : CheckedMass := ⟨8, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group09 : CheckedMass := ⟨9, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group10 : CheckedMass := ⟨10, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group11 : CheckedMass := ⟨11, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group12 : CheckedMass := ⟨12, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def group13 : CheckedMass := ⟨13, by decide +kernel⟩

/- Add the translated row masses separately for every histogram group. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ledger_mass_eq : ∀ j : Fin 14,
    (∑ c : Fin 104, ((ledgerRows[c.val]!).map
      (fun x => if x / 32768 = j.val then rowMass (x % 32768) else 0)).sum) =
    ∑ k : Fin 136, ((histogramGroups.get j).2.getD k.val 0).toNat * (2 ^ 32 : ℕ) ^ k.val := by
  intro j
  change CorrectMass j
  fin_cases j
  · exact group00.property
  · exact group01.property
  · exact group02.property
  · exact group03.property
  · exact group04.property
  · exact group05.property
  · exact group06.property
  · exact group07.property
  · exact group08.property
  · exact group09.property
  · exact group10.property
  · exact group11.property
  · exact group12.property
  · exact group13.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem degrees_bounded : ∀ j : Fin 14, (histogramGroups.get j).2.length ≤ 136 := by
  decide +kernel

/- All higher coefficients are the zero default of the finite tables. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_eq_zero (j : Fin 14) (d : ℕ) (hd : 136 ≤ d) :
    (histogramGroups.get j).2.getD d 0 = 0 :=
  List.getD_eq_default _ _ ((degrees_bounded j).trans hd)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coeff_bounds_finite : ∀ (j : Fin 14) (k : Fin 136),
    0 ≤ (histogramGroups.get j).2.getD k.val 0 ∧
    ((histogramGroups.get j).2.getD k.val 0).toNat < 2 ^ 32 := by
  decide +kernel

/- Each expected coefficient is a nonnegative number smaller than the packing base. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_bounds (j : Fin 14) (d : ℕ) :
    0 ≤ (histogramGroups.get j).2.getD d 0 ∧
    ((histogramGroups.get j).2.getD d 0).toNat < 2 ^ 32 := by
  by_cases hd : d < 136
  · exact coeff_bounds_finite j ⟨d, hd⟩
  · rw [coeff_eq_zero j d (by omega)]
    decide

end OpenMath.A299274.HalHistogram

namespace OpenMath.A299274.HalHistogram

open HalData HalHistogramWeights HalGeneratingFunction Hal
open OpenMath.A299896


set_option maxRecDepth 16384 in
private theorem code_lt (p : Vec) : HalTable.anchorCode p < 32768 :=
  Nat.mod_lt _ (by decide)

set_option maxRecDepth 16384 in
theorem dist_lt (p : Vec) (s : Fin 24) : HalTable.anchorDist p s < 136 := by
  rw [anchorDist_eq, distFromCode, Nat.shiftRight_eq_div_pow]
  have h := code_lt p
  have ht := Nat.mod_lt ((HalTable.offsets (HalTable.anchorCode p % 256)) >>> (3*s.val)) (by decide : 0<8)
  norm_num at *
  omega

set_option maxRecDepth 16384 in
private theorem tag_spec (u : Valid FastChart.locate) :
    tag u.val / 32768 = (labelAt (FastChart.locate (decode u.val)) (decode u.val)).val ∧
    tag u.val % 32768 = HalTable.anchorCode (decode u.val) := by
  have hs := ((correct_iff _ _).mp u.property).2.2.2
  rw [tag, kind_valid u, hs]
  have h := code_lt (decode u.val)
  omega

set_option maxRecDepth 16384 in
def packed (j : Fin 14) (x : ℕ) : ℕ :=
  if x / 32768 = j.val then rowMass (x % 32768) else 0

set_option maxRecDepth 16384 in
private theorem sum_at_tag (u : Valid FastChart.locate) (j : Fin 14) :
    (∑ s : Fin 24, if labelAt (FastChart.locate (decode u.val)) (decode u.val) = j then
      (2^32 : ℕ) ^ HalTable.anchorDist (decode u.val) s else 0) = packed j (tag u.val) := by
  simp only [packed, (tag_spec u).1, (tag_spec u).2, Fin.val_inj, rowMass_eq, anchorDist_eq]
  split <;> simp_all

variable {F : RationalFan (Fin 54) (Fin 104) Vec} (M : ChartModel F)

set_option maxRecDepth 16384 in
private abbrev Address := Fin 24 × F.AnchorCell

set_option maxRecDepth 16384 in
private def classOf (a : Address (F:=F)) : Fin 14 :=
  labelAt (FastChart.locate a.2.val) a.2.val

set_option maxRecDepth 16384 in
private def degree (a : Address (F:=F)) : Fin 136 :=
  ⟨HalTable.anchorDist a.2.val a.1, dist_lt _ _⟩

set_option maxRecDepth 16384 in
private abbrev addrEq := anchorCodes M FastChart.locate FastChart.locates reconstruct

set_option maxRecDepth 16384 in
private noncomputable abbrev anchorFintype : Fintype F.AnchorCell :=
  Fintype.ofEquiv (Valid FastChart.locate) (addrEq M).symm

include M in
set_option maxRecDepth 16384 in
private theorem size_bound [Fintype F.AnchorCell] : Fintype.card (Address (F:=F)) < 2^32 := by
  have h : Fintype.card (Valid FastChart.locate) ≤ Fintype.card Code :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change Fintype.card (Fin 24 × F.AnchorCell) < _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_congr (addrEq M)]
  norm_num [Code, Digits, Fintype.card_prod] at h ⊢
  omega

include M in
set_option maxRecDepth 16384 in
theorem masses_on_ledger [Fintype F.AnchorCell] (j : Fin 14) :
    (∑ a ∈ Finset.univ.filter (fun a : Address (F:=F) => classOf a = j),
      (2^32 : ℕ)^(degree a).val) =
      ∑ c : Fin 104, ((ledger c).map (packed j)).sum := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  rw [← sum_ledger]
  rw [← (addrEq M).sum_comp (fun u => packed j (tag u.val))]
  apply Finset.sum_congr rfl
  intro a _
  let u := addrEq M a
  have hd : decode u.val = a.val := decode_encode M FastChart.locate FastChart.locates reconstruct a
  change (∑ s : Fin 24, if labelAt (FastChart.locate a.val) a.val = j then
    (2^32 : ℕ)^HalTable.anchorDist a.val s else 0) = packed j (tag u.val)
  simpa only [hd] using sum_at_tag u j

include M in
set_option maxRecDepth 16384 in
theorem counts_from_ledger [Fintype F.AnchorCell] (checked : ∀ c : Fin 104, ledger c = ledgerRows[c.val]!)
    (j : Fin 14) (d : ℕ) : (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a : Address (F:=F) =>
        classOf a = j ∧ HalTable.anchorDist a.2.val a.1 = d)).card := by
  by_cases hd : d < 136
  · let k : Fin 136 := ⟨d,hd⟩
    let expected (j : Fin 14) (k : Fin 136) := ((histogramGroups.get j).2.getD k.val 0).toNat
    have he (j : Fin 14) :
        (∑ a ∈ Finset.univ.filter (fun a : Address (F:=F) => classOf a = j),
          (2^32 : ℕ)^(degree a).val) = ∑ k : Fin 136, expected j k * (2^32 : ℕ)^k.val := by
      rw [masses_on_ledger M]; simp_rw [checked]; exact ledger_mass_eq j
    have hc := PackedHistogram.binned_counts_of_packed (classOf (F:=F)) degree expected
      (2^32 : ℕ) (by decide) (size_bound M) (fun j k => (coeff_bounds j k.val).2) he j k
    have split (a : Address (F:=F)) : degree a = k ↔ HalTable.anchorDist a.2.val a.1 = d :=
      Fin.ext_iff
    have hs : (Finset.univ.filter fun a : Address (F:=F) => classOf a = j ∧ degree a = k) =
        (Finset.univ.filter fun a : Address (F:=F) => classOf a = j ∧
          HalTable.anchorDist a.2.val a.1 = d) :=
      Finset.filter_congr fun a _ => and_congr_right fun _ => split a
    rw [hs] at hc
    rw [← Int.toNat_of_nonneg (coeff_bounds j d).1]
    change ((expected j k : ℕ) : ℤ) = _
    exact congrArg (fun t : ℕ => (t : ℤ)) hc.symm
  · rw [coeff_eq_zero j d (by omega)]
    have hempty : (Finset.univ.filter (fun a : Address (F:=F) =>
        classOf a = j ∧ HalTable.anchorDist a.2.val a.1 = d)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have e := (Finset.mem_filter.mp ha).2.2
      have hb := dist_lt a.2.val a.1
      omega
    simp [hempty]

include M in
set_option maxHeartbeats 2000000 in
/- The verified enumeration, numeric ledger and graph distance formula jointly suffice
for the exact generating function of the infinite graph. -/
set_option maxRecDepth 16384 in
theorem root_of_ledger (checked : ∀ c : Fin 104, ledger c = ledgerRows[c.val]!)
    (dist : ∀ x : Vertex, graph.edist origin x = ↑(HalTable.distance x.2 x.1)) :
    OpenMath.A299274.Correspondence.HalGoal := by
  let _ := anchorFintype M
  exact root_of_counts M (fun a => FastChart.locate a.val) (fun a => FastChart.locates a.val)
    (fun a => labelAt (FastChart.locate a.val) a.val) (fun a => labelAt_weights _ _)
    (counts_from_ledger M checked) dist

end OpenMath.A299274.HalHistogram

namespace OpenMath.A299274.HalHistogram

/- Checking four cones at a time bounds the memory needed by kernel reduction. -/
private def four (b : Fin 26) (i : Fin 4) : Fin 104 := ⟨4 * b.val + i.val, by omega⟩

private abbrev block (b : Fin 26) : Prop :=
  ∀ i : Fin 4, ledger (four b i) = ledgerRows[(four b i).val]!

private abbrev CheckedBlock := {b : Fin 26 // block b}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked00 : CheckedBlock := ⟨0, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked01 : CheckedBlock := ⟨1, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked02 : CheckedBlock := ⟨2, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked03 : CheckedBlock := ⟨3, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked04 : CheckedBlock := ⟨4, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked05 : CheckedBlock := ⟨5, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked06 : CheckedBlock := ⟨6, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked07 : CheckedBlock := ⟨7, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked08 : CheckedBlock := ⟨8, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked09 : CheckedBlock := ⟨9, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked10 : CheckedBlock := ⟨10, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked11 : CheckedBlock := ⟨11, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked12 : CheckedBlock := ⟨12, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked13 : CheckedBlock := ⟨13, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked14 : CheckedBlock := ⟨14, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked15 : CheckedBlock := ⟨15, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked16 : CheckedBlock := ⟨16, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked17 : CheckedBlock := ⟨17, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked18 : CheckedBlock := ⟨18, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked19 : CheckedBlock := ⟨19, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked20 : CheckedBlock := ⟨20, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked21 : CheckedBlock := ⟨21, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked22 : CheckedBlock := ⟨22, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked23 : CheckedBlock := ⟨23, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked24 : CheckedBlock := ⟨24, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def checked25 : CheckedBlock := ⟨25, by decide +kernel⟩


private theorem blocks (b : Fin 26) : block b := by
  fin_cases b
  · exact checked00.property
  · exact checked01.property
  · exact checked02.property
  · exact checked03.property
  · exact checked04.property
  · exact checked05.property
  · exact checked06.property
  · exact checked07.property
  · exact checked08.property
  · exact checked09.property
  · exact checked10.property
  · exact checked11.property
  · exact checked12.property
  · exact checked13.property
  · exact checked14.property
  · exact checked15.property
  · exact checked16.property
  · exact checked17.property
  · exact checked18.property
  · exact checked19.property
  · exact checked20.property
  · exact checked21.property
  · exact checked22.property
  · exact checked23.property
  · exact checked24.property
  · exact checked25.property

/- Exact numeric identification of the disjoint cone enumeration with its ledger. -/
theorem ledger_checked (c : Fin 104) : ledger c = ledgerRows[c.val]! := by
  let b : Fin 26 := ⟨c.val / 4, by omega⟩
  let i : Fin 4 := ⟨c.val % 4, Nat.mod_lt _ (by decide)⟩
  have eqn : four b i = c := Fin.ext (by change 4*(c.val/4) + c.val%4 = c.val; omega)
  simpa only [eqn] using blocks b i

end OpenMath.A299274.HalHistogram

/-! A finite cover proof for comparing the coordinates of two cones.
Each bit labels one of the 104 concrete cones. Each selected form belongs
to an actual chart, including at shared faces. -/
namespace OpenMath.A299274.HalData

abbrev Form := Fin 275

def formTable : Array (Fin 54 × Fin 104 × Nat) := #[
  (29,7,0xfe007f819fffffff80c0b2), (29,103,0xceff01f8007e0e0b39807e000c),
  (29,0,0xe5fff809fe0038007f3c05), (29,6,0xfffff981fe0038003f0f44),
  (29,100,0x330c580000661bffffff800030), (20,12,0xf301fea079ee0039807f3c04),
  (20,6,0x330c1a00068001ffe7ff80c0f2), (20,8,0xfee7ff81ffe03e00000330),
  (20,0,0xcffc0190007e001ffff060000d), (21,13,0xfffff879ff803f807f2c04),
  (21,103,0xb308fe00078019ffe77f80c0b2), (21,102,0x4ffc01f8007e1f9ffff860003c),
  (21,12,0xfe01ff8199e4e61f80d332), (21,0,0xfe005f8019f4e67f80c0f3),
  (21,88,0xf301f8007fff03bf807e0004), (40,14,0xffff01ff807e600000007f7fcd),
  (40,23,0xd9e000661fffffb9800034), (40,1,0xfffffe01ff803c00070806),
  (40,15,0xfffff981fe0038003f8f04), (40,25,0xffff0198007e001b11e678000c),
  (38,24,0xffc01f8007e1f9ffff960003c), (38,66,0xfcf3005f9d98600000007f3fcd),
  (38,65,0xfffffa79ff803f807f0c04), (38,23,0xffff0018003e00000066ff7fcd),
  (38,1,0xfff3001b8018000000007fffcf), (38,46,0xd9f8007fffe3ff80040034),
  (27,15,0xffff0110007e0019006678f5cd), (27,66,0xffe46e61ffe2ff80000034),
  (27,63,0x7301fff999e60000007f3f04), (27,1,0xbcc0180007e019ffff980003e),
  (13,75,0xf003fe4fff81e06000079fffc3), (13,80,0xfffc01000076001fc3ff80c0fb),
  (13,77,0xfea07f819fffffff80c032), (13,2,0xffff0000003e001f007fc0c0cf),
  (13,76,0xffff00100006001d007ff8f7cb), (26,60,0xffff000007b6007fc07f80f3fb),
  (26,80,0xffe67f81ffe03e00008032), (26,2,0x3a65fff81e00000003fffc7),
  (26,62,0xfe007fc19fffffff80c032), (26,59,0xf4332607ff88600000007fffc3),
  (15,21,0xf003fe07ff81e0600007bfffc3), (15,59,0x3fcc0000007e007fc7ff80003a),
  (15,2,0xffa006419fe7ff99800036), (15,22,0xffff00000786007fc07fc0f3fb),
  (15,76,0xfe7fff81fe600000078f02), (28,92,0x50fffff879ff803f807f0c04),
  (28,99,0x3b08fe00078019ffe77f80c0b2), (28,93,0xf423fe07ff81e06000079fffc3),
  (28,95,0x80fe0006661ffffff9800032), (28,3,0xcfe00060019ffe7ff80003a),
  (39,58,0xffe46a67ffe3ff80000030), (39,3,0xfc232607ff80000000069bffcb),
  (39,90,0x330c3e005f8001fcc07f80c0f2), (39,95,0xf3a5fff819e60000007f3c04),
  (42,91,0x8fe007f819fffffff80c032), (42,99,0xdc33a45ff981e00000007f3fc1),
  (42,3,0xd0e1fe6079fe0039807f000c), (42,90,0x4f1fe607fff83bf80770004),
  (42,97,0x3300fe01ff8111e0007f80c3f2), (50,5,0xfffff879ffa03f807f0c24),
  (50,24,0xfc3300079d8020000007ffffc3), (50,27,0xcfff0198007e001f11f878000c),
  (50,4,0x4fff01f8007e001fff8078001c), (50,46,0xf4332607ff80604000007fffc3),
  (45,27,0xf003fe07ff81e060000f9fffc3), (45,38,0xd001f8007fff03ff807f0004),
  (45,28,0xffff0018003e000000767f7fcd), (45,4,0xfe6fff81ffe00000070f30),
  (45,42,0xffff0118007e001d00007f3c0d), (48,5,0xf003fe07ff81e0e000079fffe3),
  (48,33,0xcfff01f8007e000b93807f3c0d), (48,4,0xffff00000006001d407ff8f7db),
  (48,34,0xe5fff809ff003c007f3c04), (35,84,0x73f1ffe079fe0038807f2c04),
  (35,5,0xffff0000007e001fc3fe600038), (35,45,0xff3300019f800060006798ffc3),
  (35,47,0xf201f8007fff83bf807e0004), (35,83,0xf4332e07ff80600000007fffc3),
  (22,9,0xfffff979ff803f807f0e04), (22,7,0x3ffc0180007e001ffffe4040bc),
  (22,6,0xccf701f8007e600018807f3d4d), (22,15,0xffa006c19fe7ff99808032),
  (43,26,0x2ffc01f8007e1f9ffffc60003c), (43,7,0x7301ffe019e60000007f3fc5),
  (43,14,0xfee67f81ffe03e0000c032), (43,25,0xfee47e01ffe6ff9b800032),
  (43,100,0xdcf301ffa079e60000007f3c0d), (4,9,0xfe017f819fffffff80c232),
  (4,10,0x4fff01f8007e001fff8078240c), (4,11,0xf9fee061ff82ff80070804),
  (4,8,0xfffc00000076001fc3ff80d1fb), (22,8,0xcfff01f8007e000b11807f3d4d),
  (17,68,0xffe47a63ffe3ff80000030), (17,9,0xffff0000007e001b00667877c9),
  (17,64,0x330c1a00078601ffc7ff80c0b2), (17,72,0xf301ffa07fe60019807f2c04),
  (8,10,0xffff00000786007fc07f88f7fb), (8,17,0xd1f8007fff87ff80060034),
  (8,11,0xfe01ff8199e4e61f80cb32), (8,16,0xfe067f819fe4ee19818032),
  (8,20,0xffc01f8007e1f9ffff870003c), (5,89,0xffe01f8007e1f9ffff860003c),
  (5,13,0xb3081e00078001fcc07f80f3f3), (5,10,0xfee7fe01ffe03e00010c30),
  (5,19,0xd0d1f8007fff83ff807e0004), (5,88,0xff0d1a00078001ffc07f80c0fb),
  (7,11,0xffff0000003e001f0076787dc9), (7,73,0xffe66a41ffe7ff80000030),
  (7,71,0x33081e019f8001fcc07f80c3f2), (7,16,0xfc01f8007e0e1fff8077000c),
  (4,12,0xff8c00000006007fc77f80d1fb), (6,18,0xffc01f8007e1f9ffff864003c),
  (6,73,0xff2f00039f80007c007f80f3cb), (6,74,0xfe047f819fffffff80c032),
  (6,16,0xff3f00000580001c007f89ffcb), (6,17,0xffff00000006001d007ffaf7cb),
  (6,53,0xd9e00067ffffffb9000030), (3,18,0xfeec7e01ffe6ff99840032),
  (3,20,0xff230e019f800060007f98ffc3), (3,21,0xfffc0000007e001fc7ffe00038),
  (3,17,0xb0003e07ff800060001f83ffc3), (3,76,0xbcc0190007e019ffff980003c),
  (1,54,0xfe007f81dfffffff80c032), (1,18,0xff2300039f80004000679fffc3),
  (1,75,0xfffc0118007e001fc3fe60001c), (1,78,0xcd9e000661ffffff9800030),
  (1,53,0xf3032e07ff802060006789ffc3), (18,22,0xdc59a0007e1ffffff940003c),
  (18,19,0xfe07ff8191e0000f89fff3), (18,20,0xfffe7a41ffe03f80370034),
  (18,93,0xff2c1a00078001ffc07f80c0fb), (18,89,0xf3031e019f8000e0007f80f3f3),
  (19,92,0xff330e019f800060007f88ffc3), (19,59,0xfffffe09ff803c00070804),
  (19,94,0x3bcc1a00068601ffc77f80c0ba), (19,60,0xfe0006761ffffff9800032),
  (19,22,0xfe7fff81fe0000007f3f00), (52,26,0xffff01ff807e600000447f3fcd),
  (52,24,0xfffe7a41ffe03f89070034), (52,28,0xfc01f8007e0e1fffb076000c),
  (52,23,0x3a65fff81e0000002bfffc3), (52,25,0xfe6fff81e60000029fffc3),
  (41,96,0x4fff01f8007ee60b19807e000c), (41,26,0xfe07ff81ffe0000f80c332),
  (41,101,0xf433007ff981e40000007f3fc1), (41,30,0xd9e00067dffffff9000030),
  (47,28,0xfe07ff81f9e0001b81cb32), (47,44,0x4eff01f8007e601b19807f000c),
  (47,29,0xff3300079980200000667fffc1), (47,42,0xf9fe6061ff86ff80070004),
  (52,29,0xdc01f8007fff9fffb064000c), (53,30,0xf103fe07ff81e06000479fffc3),
  (53,43,0xf1fe607fff8bbf80770004), (53,29,0xfee47e01fff6ffb9800032),
  (53,97,0xcef301ffa079e60000007f3c0d), (53,91,0xff01fea07fe60018807f2c0c),
  (33,31,0xffff01ff807e600010807f3fcd), (33,34,0xfe07ff8191e0040f81fff3),
  (33,32,0xffff00000786007fc37f80f3fb), (33,35,0xfe6fff81e60008001fffc3),
  (33,37,0xfe07ff81f860200001ffc3), (36,31,0xfffff9c1fe0038803f0f04),
  (36,40,0xff2f00019f80007d007f80f3cb), (36,32,0xfe01ff8199e6e71f80c332),
  (36,61,0xfcf3005f99b8600000007f3fcd), (36,57,0xffff000191860000006678ffc9),
  (31,79,0xfeefff81e60000001fffc3), (31,62,0xffff0000007e0019006678ffc9),
  (31,31,0x330c1e00078001ffc7ff80c0f2), (31,36,0xfe07ff819fe03c0b80c332),
  (31,80,0xfff3011b8018000000007fffcd), (49,41,0xffff0000003e001b006678ffc9),
  (49,33,0xfe6fff81ff802e00070f00), (49,39,0xf3010e019f800074c07f80f3f3),
  (49,32,0xf301ffe079e60019807f3c04), (32,52,0xf003fe07ff81f06000079fffc3),
  (32,34,0xffff0000007e001fc7fe400019), (32,37,0xccf701f8007e600038807f3c0d),
  (32,48,0xf3011e019f8001e0007f80f3f3), (32,51,0xccf301ffa079ee0000007f3c0d),
  (10,50,0xf003fe07ff81e46000079fffc3), (10,36,0xfffc00000076001fd3ff80c0fb),
  (10,35,0xfe005f801bf4ee7f80c0f2), (10,79,0xffff0190007e001900667875cd),
  (10,77,0xfc33007ff980600000007fffc1), (24,49,0xd433007ff981e60000007f3fc1),
  (24,37,0xff8c00000006007fe77f80c0fb), (24,51,0xb000fe01ff8119e0001f80d3f3),
  (24,35,0xffff0198007e001b198078000d), (46,39,0xfffff879ff82bf807f0c04),
  (46,44,0xf3032e07ff800070006789ffc3), (46,40,0xffff01ff807e600900007f3fcd),
  (46,38,0xfe07ff8191e0400f81fff3), (46,42,0xb0003e07ff800064001f81ffc3),
  (48,38,0xff3f00000580001c407f88ffdb), (51,57,0xfffff87bff803f807f0c04),
  (51,91,0xf30b2e07ff800060006789ffc3), (51,58,0xfcf7005f999c600000007f3fcd),
  (51,43,0xfe01ff8111fc407f80c3f2), (51,40,0xffe67e41ffe3ff80000030),
  (53,44,0xfe067f819ff4ee39808032), (34,45,0xffc01f8007e1fbffff860003c),
  (34,65,0xffff0000078400000066f8ffcb), (34,81,0x73a7fff819e60000007f3c04),
  (34,83,0xd0d9f8007fff83ff80760004), (34,46,0xffff00000006005d007ff8f7cb),
  (30,47,0xffff0000078600ffc07f80f3fb), (30,86,0xd433e45ff981e00000007f3fc1),
  (30,52,0x4eff01f8007e1e0b39807e000c), (30,48,0x4fff01f8007e011fff8078000c),
  (30,84,0xff231e019f800060007f88ffc3), (48,48,0x73e1ffe079ff003c807f2c04),
  (9,50,0xffff01ff807ee40000007f3fcd), (9,52,0xff0c5a00078011ffc07f80c0fb),
  (9,49,0x3ffc0180007e0a1ffffe40003c), (9,56,0xf303ae07ff810060006789ffc3),
  (10,49,0x3308fe0007801bffef7f80c0b2), (12,78,0xffff0058003e000000667f7fcd),
  (12,50,0x230c580000661fffffff800030), (12,55,0x3100fe01ff8191e0007f80c3f2),
  (12,54,0xff3300079980600000467fffc1), (12,77,0x3ffc01a0007e001ffffe40003c),
  (9,51,0xcffc0190007e0a1ffff060000c), (0,54,0xffc01f8007edf9ffff860003c),
  (0,74,0xffff00078004000000667bffc9), (0,69,0x33083e007f8001fcc07f80c0f2),
  (0,56,0x3308fe00078119ffe77f80c0b2), (0,53,0xffff0018003e200000667f7fcd),
  (11,69,0xffff01ffa07e600000007f3fcd), (11,87,0xb8cd80000661bfffff9800038),
  (11,70,0xff2f0001df80007c007f80f3cb), (11,56,0x4eff01f8007fe60b19807e000c),
  (11,85,0xff0c2e000780007c407f80d3fb), (37,57,0xfe007f839fffffff80c032),
  (37,94,0xf4732607ff80600000007fffc3), (37,58,0xffaf00019f84007c007f80f3cb),
  (37,60,0xe67ff999e60000007f3f04), (37,61,0xffe67e61ffe2ff80000030),
  (16,64,0xffff01ff917e600000007f3fcd), (16,65,0xcc5ba0027e1ffffff900003c),
  (16,63,0xfffc000004f6001fc3ff80c0fb), (16,67,0xf5fe687fff83bf80770004),
  (22,63,0xfe0006e61ffffff9808032), (16,66,0xffff000004be001f007fc0c0cb),
  (2,68,0xffff00011786007fc07f80f3fb), (2,69,0xdc01fc207fff9fff8064000c),
  (2,67,0xfe004e661ffffff9800032), (2,71,0xcfff01fa807e000b11807f3c0d),
  (14,82,0x3b8c1e00068601ffc77f80c0ba), (14,70,0xf701fee07fe60018807f2c0c),
  (14,67,0xffff000199840000006678ffc9), (14,85,0xccf1e0007e1f9fff8000003c),
  (2,70,0xcfe004e0019ffe7ff800032), (4,71,0xf1fee07fff83bf80770804),
  (2,73,0xffff011a807e001900007f3c0d), (25,81,0xffff0a000786007fc07f80f3fb),
  (25,87,0xccf381ffa079e60000007f3c0d), (25,84,0xffc51f8007e1f9ffff860003c),
  (25,82,0xfcf3045f9998600000007f3fcd), (25,85,0xccf3207fe018600000007f3f4d),
  (16,82,0xd0e5fe6879fe0039807f0004), (9,87,0xfc23a607ff81000000069bffc3),
  (23,89,0x2fffff879ff803f807f0c04), (23,98,0xf8c580000661bfffff9800038),
  (23,102,0xf000fe01ff8111e0001f80d3f3), (23,93,0xf0d1f8007fff83ff80760004),
  (23,88,0x1fe07ff8191e0000f81fff3), (51,90,0xccf7007fe01c600000007f3f4d),
  (37,95,0xff8c0e000784007c407f80d3fb), (44,96,0x2100fe007f819fffffff80c032),
  (44,98,0x4473e1ffe079fe0038807f2c04), (44,97,0xadc01f8007fff9fff8064000c),
  (44,100,0x9000fe6fff81e60000001fffc3), (44,99,0xaccd1e0007e1f9fff8000003c),
  (44,103,0x9000fe07ff81f860000001ffc3)]
def incidenceTable : Array (Nat) := #[
  0x42001e0000000000000, 0x48000060000000040000, 0x7f80000000000000000, 0x18000000000000360000,
  0x1800000000000003f00, 0x30000000000000000082400, 0x6000020000000070000, 0x2800000000000010800,
  0x1b0c00, 0xc00000019e000000000000, 0xa0000006001800000000, 0xa000600100000000000000,
  0x600000c4000000000000, 0x1f8000000000000000004, 0x2400480000000000000000, 0x10000800000000600004,
  0x6001f8000000000000000, 0x1110000000000000200, 0x320000000000000000780000, 0x500000001800000000400000,
  0x1141, 0xc0010000000000000000003001, 0x1800000000000c3c0, 0x44230000000000000000000000,
  0xa002800000000, 0xfe00000000000000000000, 0x100007800000000000004, 0x48000000000008002,
  0xcf00000000000000000000008, 0x900000000000000000000000c1, 0x5000000011800000000000, 0x180004000001080000000,
  0x19002400000000, 0x3f80000000, 0xa00020000600000000000, 0x1800000000a00000000020,
  0x6200030180000000, 0xc00000003600000000000000, 0x60000400001800002, 0x840000000400000000000008,
  0x280c002, 0x21000000000000000044000000, 0xa0c0000000000000000000008, 0x30000000000000000006004080,
  0xff000000000000000000000000, 0x44018000010, 0x1fc000000000, 0x140030000000,
  0x180c600000030, 0x28300000000, 0x600009000030, 0xc0000000600090000000000,
  0x7f800000, 0x3080000000000180060000000]
def selectionTable : Array (List Form) := #[
  [0, 1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25], [26, 27, 28, 29], [30, 31, 32, 33, 34], [35, 36, 37, 38, 39],
  [40, 41, 42, 43, 44], [45, 46, 47, 48, 49], [50, 51, 52, 53], [54, 55, 56, 57, 58], [59, 60, 61, 62, 63], [64, 65, 66, 67, 68], [69, 70, 71, 72], [59, 60, 61, 62, 63],
  [69, 70, 71, 72], [73, 74, 75, 76, 77], [78, 79, 80, 81], [5, 6, 7, 8], [0, 1, 2, 3, 4], [78, 79, 80, 81], [0, 1, 2, 3, 4], [82, 83, 84, 85, 86],
  [87, 88, 89, 90], [5, 6, 7, 8], [78, 79, 91, 81], [87, 88, 89, 90], [78, 79, 91, 81], [92, 93, 94, 95], [87, 88, 89, 90], [96, 97, 98, 99, 100],
  [101, 102, 103, 104, 105], [87, 88, 89, 90], [106, 107, 108, 109], [96, 97, 98, 99, 100], [87, 88, 89, 110], [9, 10, 11, 12, 13, 14], [5, 6, 7, 8], [87, 88, 89, 110],
  [101, 102, 103, 104, 105], [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19], [78, 79, 80, 81], [82, 83, 84, 85, 86], [15, 16, 17, 18, 19], [26, 27, 28, 29], [78, 79, 80, 81],
  [111, 112, 113, 114, 115, 116], [96, 97, 98, 99, 100], [106, 107, 108, 109], [111, 112, 113, 114, 115, 116], [117, 118, 119, 120, 121], [96, 97, 98, 99, 100], [111, 112, 113, 114, 115, 116], [122, 123, 124, 125, 126],
  [117, 118, 119, 120, 121], [127, 128, 129, 130, 131], [101, 102, 103, 104, 105], [96, 97, 98, 99, 100], [127, 128, 129, 130, 131], [96, 97, 98, 99, 100], [117, 118, 119, 120, 121], [127, 128, 129, 130, 131],
  [117, 118, 119, 120, 121], [40, 41, 42, 43, 44], [127, 128, 129, 130, 131], [40, 41, 42, 43, 44], [132, 133, 134, 135, 136], [137, 138, 139, 140], [20, 21, 22, 23, 24, 25], [15, 16, 17, 18, 19],
  [137, 138, 139, 140], [59, 60, 61, 62, 63], [20, 21, 22, 23, 24, 25], [137, 138, 139, 141], [15, 16, 17, 18, 19], [82, 83, 84, 85, 86], [137, 138, 139, 141], [82, 83, 84, 85, 86],
  [142, 143, 144, 145], [137, 138, 139, 140], [64, 65, 66, 67, 68], [59, 60, 61, 62, 63], [137, 138, 139, 140], [146, 147, 148, 149], [64, 65, 66, 67, 68], [137, 138, 150, 140],
  [151, 152, 153, 154, 155], [146, 147, 148, 149], [137, 138, 150, 140], [142, 143, 144, 145], [151, 152, 153, 154, 155], [156, 157, 158, 159, 160], [161, 162, 163, 164, 165], [166, 167, 168, 169, 170],
  [156, 157, 158, 159, 160], [171, 172, 173, 174], [161, 162, 163, 164, 165], [156, 157, 158, 159, 160], [69, 70, 71, 72], [171, 172, 173, 174], [156, 157, 158, 159, 160], [175, 176, 177, 178, 179],
  [69, 70, 71, 72], [156, 157, 158, 159, 160], [180, 181, 182, 183, 184], [185, 186, 187, 188], [156, 157, 158, 159, 160], [166, 167, 168, 169, 170], [180, 181, 182, 183, 184], [156, 157, 158, 159, 160],
  [185, 186, 187, 188], [175, 176, 177, 178, 179], [189, 190, 191, 192, 193], [69, 70, 72, 194], [64, 65, 66, 67, 68], [189, 190, 191, 192, 193], [171, 172, 173, 174], [69, 70, 72, 194],
  [189, 190, 191, 192, 193], [195, 196, 197, 198, 199], [161, 162, 163, 164, 165], [189, 190, 191, 192, 193], [161, 162, 163, 164, 165], [171, 172, 173, 174], [189, 190, 191, 192, 193], [64, 65, 66, 67, 68],
  [146, 147, 148, 149], [189, 190, 191, 192, 193], [151, 152, 200, 154, 155], [195, 196, 197, 198, 199], [189, 190, 191, 192, 193], [146, 147, 148, 149], [151, 152, 200, 154, 155], [201, 202, 203, 204, 205],
  [59, 60, 61, 62, 63], [73, 74, 75, 76, 77], [201, 202, 203, 204, 205], [20, 21, 22, 23, 24, 25], [59, 60, 61, 62, 63], [206, 207, 208, 209, 210], [73, 74, 75, 76, 77], [69, 70, 71, 211],
  [206, 207, 208, 209, 210], [69, 70, 71, 211], [175, 176, 177, 178, 179], [212, 213, 214, 215], [185, 186, 187, 188], [180, 181, 216, 183, 184], [212, 213, 214, 215], [180, 181, 216, 183, 184],
  [217, 218, 219, 220, 221], [212, 213, 222, 215], [175, 176, 177, 178, 179], [185, 186, 187, 188], [212, 213, 222, 215], [206, 207, 208, 209, 210], [175, 176, 177, 178, 179], [223, 224, 225, 226, 227],
  [122, 123, 124, 125, 126], [111, 112, 113, 114, 115, 116], [223, 224, 225, 226, 227], [217, 218, 219, 220, 221], [122, 123, 124, 125, 126], [223, 224, 225, 226, 227], [212, 213, 214, 215], [217, 218, 219, 220, 221],
  [223, 224, 225, 226, 227], [228, 229, 230, 231, 232], [212, 213, 214, 215], [233, 234, 235, 236, 237], [161, 162, 163, 164, 165], [195, 196, 197, 198, 199], [233, 234, 235, 236, 237], [195, 196, 197, 198, 199],
  [50, 51, 52, 53], [35, 36, 37, 38, 39], [132, 133, 134, 135, 136], [40, 41, 42, 43, 44], [35, 36, 37, 38, 39], [233, 234, 235, 236, 237], [132, 133, 134, 135, 136], [35, 36, 37, 38, 39],
  [161, 162, 163, 164, 165], [233, 234, 235, 236, 237], [35, 36, 37, 38, 39], [166, 167, 168, 169, 170], [161, 162, 163, 164, 165], [238, 239, 240, 241], [78, 79, 80, 242], [26, 27, 28, 29],
  [238, 239, 240, 241], [92, 93, 94, 95], [78, 79, 80, 242], [238, 239, 243, 241], [20, 21, 22, 23, 24, 25], [201, 202, 203, 204, 205], [238, 239, 243, 241], [26, 27, 28, 29],
  [20, 21, 22, 23, 24, 25], [244, 245, 246, 247], [238, 239, 240, 241], [248, 249, 250, 251], [244, 245, 246, 247], [92, 93, 94, 95], [238, 239, 240, 241], [244, 245, 252, 247],
  [228, 229, 230, 231, 232], [223, 224, 225, 226, 227], [244, 245, 252, 247], [248, 249, 250, 251], [228, 229, 230, 231, 232], [244, 245, 246, 247], [106, 107, 108, 109], [87, 88, 253, 90],
  [244, 245, 246, 247], [87, 88, 253, 90], [92, 93, 94, 95], [244, 245, 246, 254], [111, 112, 113, 114, 115, 116], [106, 107, 108, 109], [244, 245, 246, 254], [223, 224, 225, 226, 227],
  [111, 112, 113, 114, 115, 116], [30, 31, 32, 33, 34], [117, 118, 119, 120, 121], [122, 123, 124, 125, 126], [30, 31, 32, 33, 34], [40, 41, 42, 43, 44], [117, 118, 119, 120, 121], [30, 31, 32, 33, 34],
  [217, 218, 219, 220, 221], [180, 181, 182, 183, 184], [30, 31, 32, 33, 34], [122, 123, 124, 125, 126], [217, 218, 219, 220, 221], [30, 31, 32, 33, 34], [180, 181, 182, 183, 184], [166, 167, 168, 169, 170],
  [30, 31, 32, 33, 34], [166, 167, 168, 169, 170], [35, 36, 37, 38, 39], [255, 256, 257, 258, 259], [238, 239, 240, 260], [201, 202, 203, 204, 205], [255, 256, 257, 258, 259], [248, 249, 250, 251],
  [238, 239, 240, 260], [255, 256, 257, 258, 259], [201, 202, 203, 204, 205], [73, 74, 75, 76, 77], [255, 256, 257, 258, 259], [73, 74, 75, 76, 77], [206, 207, 208, 209, 210], [255, 256, 257, 258, 259],
  [228, 229, 230, 231, 232], [248, 249, 250, 251], [255, 256, 257, 258, 259], [206, 207, 208, 209, 210], [212, 213, 214, 261], [255, 256, 257, 258, 259], [212, 213, 214, 261], [228, 229, 230, 231, 232],
  [262, 263, 264, 265, 266], [9, 10, 11, 12, 13, 14], [101, 102, 103, 104, 105], [262, 263, 264, 265, 266], [101, 102, 103, 104, 105], [127, 128, 129, 130, 131], [54, 55, 56, 57, 58], [50, 51, 52, 53],
  [195, 196, 267, 198, 199], [54, 55, 56, 57, 58], [195, 196, 267, 198, 199], [151, 152, 153, 154, 155], [45, 46, 47, 48, 49], [127, 128, 129, 130, 131], [132, 133, 134, 135, 136], [45, 46, 47, 48, 49],
  [262, 263, 264, 265, 266], [127, 128, 129, 130, 131], [45, 46, 47, 48, 49], [132, 133, 134, 135, 136], [233, 234, 268, 236, 237], [45, 46, 47, 48, 49], [233, 234, 268, 236, 237], [50, 51, 52, 53],
  [269, 270, 271, 272], [151, 152, 153, 154, 155], [142, 143, 144, 145], [269, 270, 271, 272], [54, 55, 56, 57, 58], [151, 152, 153, 154, 155], [269, 270, 273, 272], [262, 263, 264, 265, 266],
  [45, 46, 47, 48, 49], [269, 270, 273, 272], [45, 46, 47, 48, 49], [54, 55, 56, 57, 58], [269, 270, 271, 272], [82, 83, 84, 85, 86], [0, 1, 2, 3, 4], [269, 270, 271, 272],
  [142, 143, 144, 145], [82, 83, 84, 85, 86], [269, 270, 271, 274], [9, 10, 11, 12, 13, 14], [262, 263, 264, 265, 266], [269, 270, 271, 274], [0, 1, 2, 3, 4], [9, 10, 11, 12, 13, 14]]

def formRay (g : Form) : Fin 54 := (formTable[g.val]!).1
def owner (g : Form) : Fin 104 := (formTable[g.val]!).2.1
def cover (g : Form) : Nat := (formTable[g.val]!).2.2
def incident (i : Fin 54) : Nat := incidenceTable[i.val]!
def candidates (c : Fin 104) (j : Fin 3) : List Form := selectionTable[3*c.val+j.val]!
def coverUnion : List Form → Nat
  | [] => 0
  | g :: gs => cover g ||| coverUnion gs

end OpenMath.A299274.HalData

namespace OpenMath.A299274.HalData

open OpenMath.A299896

def low12 (t i : Fin 54) : ℤ := if t = i then 12 else 0

set_option maxRecDepth 65536 in
theorem incident_checked : ∀ (c : Fin 104) (t : Fin 3),
    (incident (activeRay c t)).testBit c.val = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem cover_checked : ∀ (c : Fin 104) (j : Fin 3),
    coverUnion (candidates c j) = 2^104-1 := by decide +kernel

def majorizes (c : Fin 104) (j : Fin 3) (g : Form) : Prop :=
  formRay g = activeRay c j ∧ ∀ t : Fin 3,
    low12 (activeRay c t) (formRay g) ≤ dot (extRow12 (owner g) (formRay g)) (ray (activeRay c t))

instance : Decidable (majorizes c j g) := by unfold majorizes; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sources_checked : ∀ (c : Fin 104) (j : Fin 3),
    (candidates c j).all (fun g => decide (majorizes c j g)) = true := by decide +kernel

private def lowerOK (g : Form) (b : Fin 54) : Prop :=
    (cover g &&& incident b) = 0 ∨
    dot (extRow12 (owner g) (formRay g)) (ray b) ≤ low12 b (formRay g)

private instance : Decidable (lowerOK g b) := by unfold lowerOK; infer_instance

private def indexedForm (n : Fin 18) (i : Fin 16) : Form :=
  ⟨(16*n.val+i.val) % 275, Nat.mod_lt _ (by decide)⟩

private abbrev LowerBlock := {n : Fin 18 // ∀ (i : Fin 16) (b : Fin 54), lowerOK (indexedForm n i) b}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock00 : LowerBlock := ⟨0, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock01 : LowerBlock := ⟨1, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock02 : LowerBlock := ⟨2, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock03 : LowerBlock := ⟨3, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock04 : LowerBlock := ⟨4, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock05 : LowerBlock := ⟨5, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock06 : LowerBlock := ⟨6, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock07 : LowerBlock := ⟨7, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock08 : LowerBlock := ⟨8, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock09 : LowerBlock := ⟨9, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock10 : LowerBlock := ⟨10, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock11 : LowerBlock := ⟨11, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock12 : LowerBlock := ⟨12, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock13 : LowerBlock := ⟨13, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock14 : LowerBlock := ⟨14, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock15 : LowerBlock := ⟨15, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock16 : LowerBlock := ⟨16, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def lowerBlock17 : LowerBlock := ⟨17, by decide +kernel⟩

private theorem lowerBlock_all (n : Fin 18) : ∀ (i : Fin 16) (b : Fin 54), lowerOK (indexedForm n i) b := by
  fin_cases n
  · exact lowerBlock00.property
  · exact lowerBlock01.property
  · exact lowerBlock02.property
  · exact lowerBlock03.property
  · exact lowerBlock04.property
  · exact lowerBlock05.property
  · exact lowerBlock06.property
  · exact lowerBlock07.property
  · exact lowerBlock08.property
  · exact lowerBlock09.property
  · exact lowerBlock10.property
  · exact lowerBlock11.property
  · exact lowerBlock12.property
  · exact lowerBlock13.property
  · exact lowerBlock14.property
  · exact lowerBlock15.property
  · exact lowerBlock16.property
  · exact lowerBlock17.property

theorem targets_checked (g : Form) (b : Fin 54) : (cover g &&& incident b) = 0 ∨
    dot (extRow12 (owner g) (formRay g)) (ray b) ≤ low12 b (formRay g) := by
  let n : Fin 18 := ⟨g.val/16, by have := g.isLt; omega⟩
  let i : Fin 16 := ⟨g.val%16, Nat.mod_lt _ (by decide)⟩
  have e : indexedForm n i = g := Fin.ext (by
    change (16*(g.val/16) + g.val%16)%275 = g.val
    have := g.isLt
    omega)
  exact e ▸ lowerBlock_all n i b

private theorem choose_cover (forms : List Form) (d : Fin 104)
    (h : (coverUnion forms).testBit d.val = true) :
    ∃ g ∈ forms, (cover g).testBit d.val = true := by
  induction forms with
  | nil => simp [coverUnion] at h
  | cons g gs ih =>
    simp only [coverUnion, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hg | hgs
    · exact ⟨g, List.mem_cons_self, hg⟩
    · obtain ⟨f,hmem,hf⟩ := ih hgs
      exact ⟨f, List.mem_cons_of_mem _ hmem, hf⟩

theorem integral_sandwich (c : Fin 104) (j : Fin 3) (d : Fin 104) :
    ∃ k : Fin 104, (∀ t, low12 (activeRay c t) (activeRay c j) ≤
       dot (extRow12 k (activeRay c j)) (ray (activeRay c t))) ∧
       ∀ t, dot (extRow12 k (activeRay c j)) (ray (activeRay d t)) ≤ low12 (activeRay d t) (activeRay c j) := by
  have hb : (coverUnion (candidates c j)).testBit d.val = true := by
    rw [cover_checked, Nat.testBit_two_pow_sub_one]; simp
  obtain ⟨g, hmem, hd⟩ := choose_cover _ _ hb
  have h := of_decide_eq_true ((List.all_eq_true.mp (sources_checked c j)) g hmem)
  obtain ⟨hid,hup⟩ := h
  refine ⟨owner g, ?_, ?_⟩
  · simpa only [hid] using hup
  · intro t
    rcases targets_checked g (activeRay d t) with hz | good
    · have hz' := congrArg (fun n : ℕ => n.testBit d.val) hz
      simp [Nat.testBit_and, hd, incident_checked] at hz'
    · simpa only [hid] using good

theorem sandwiches : rows.Sandwiches := by
  apply rows.sandwiches_of_active
  intro c i hi d
  obtain ⟨j,rfl⟩ := mem_raySet.mp hi
  obtain ⟨k, hlo, hhi⟩ := integral_sandwich c j d
  refine ⟨k, ?_, ?_⟩
  · intro b hb
    obtain ⟨t,rfl⟩ := mem_raySet.mp hb
    have h := hlo t
    change (if activeRay c t = activeRay c j then (1 : ℚ) else 0) ≤
      (dot (extRow12 k (activeRay c j)) (ray (activeRay c t)) : ℚ) / 12
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 12)).mpr
    unfold low12 at h
    split_ifs at h ⊢ <;> norm_num <;> exact_mod_cast h
  · intro b hb
    obtain ⟨t,rfl⟩ := mem_raySet.mp hb
    have h := hhi t
    change (dot (extRow12 k (activeRay c j)) (ray (activeRay d t)) : ℚ) / 12 ≤
      (if activeRay d t = activeRay c j then (1 : ℚ) else 0)
    apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 12)).mpr
    unfold low12 at h
    split_ifs at h ⊢ <;> norm_num <;> exact_mod_cast h

end OpenMath.A299274.HalData

namespace OpenMath.A299274.HalData

open OpenMath.A299896

def fan : RationalFan (Fin 54) (Fin 104) Vec := rows.toFan expands sandwiches

theorem model : ChartModel fan where
  ray_eq _ := rfl
  inj := activeRay_injective
  chosen p := (hasPoint_iff _ _).mpr (chart_covers p)
  on_row c p hp j := by
    rw [fan.coord_eq_row (c := c) (rows_nonneg hp)]
    change (dot (extRow12 c (activeRay c j)) p : ℚ) / 12 = _
    rw [ext_on]
  off_row c p hp i hi := by
    rw [fan.coord_eq_row (c := c) (rows_nonneg hp)]
    change (dot (extRow12 c i) p : ℚ) / 12 = 0
    simp [ext_off c i hi, dot]

theorem fold_eq_of_hasPoint {c : Fin 104} {p : Vec} (hc : hasPoint c p = true) :
    fold p = foldIn c p := model.fold_eq_foldIn hc

end OpenMath.A299274.HalData

/-! Finite Bellman scan over the 104 simplicial cones of hal. The three row
values are measured in twelfths. Each cone admits only a few residue triples;
the separate coverage proof verifies the small residue table. -/

namespace OpenMath.A299274.HalCore

open HalData

abbrev Residue := ℕ × ℕ × ℕ

private def residueTypes : Array (List Residue) := #[
  [(0,0,0),(0,2,2),(0,4,4),(0,6,6),(0,8,8),(0,10,10)],
  [(0,0,0),(0,6,6)],
  [(0,0,0),(0,6,6),(6,0,6),(6,6,0)],
  [(0,0,0),(2,0,2),(4,0,4),(6,0,6),(8,0,8),(10,0,10)],
  [(0,0,0),(2,2,0),(4,4,0),(6,6,0),(8,8,0),(10,10,0)],
  [(0,0,0),(3,6,9),(6,0,6),(9,6,3)],
  [(0,0,0),(3,9,6),(6,6,0),(9,3,6)],
  [(0,0,0),(4,4,8),(8,8,4)],
  [(0,0,0),(4,8,4),(8,4,8)],
  [(0,0,0),(6,0,6)],
  [(0,0,0),(6,6,0)],
  [(0,0,0),(6,6,6)]]

private def residueIds : Array ℕ := #[
  11,11,11,11,5,2,8,3,5,2,3,8,7,4,0,8,11,7,0,10,
  9,10,9,7,4,5,2,3,8,6,2,1,1,0,8,7,0,11,7,0,
  1,1,11,0,8,2,5,2,6,5,2,7,4,6,2,2,5,2,6,7,
  0,1,1,6,2,3,8,6,2,3,8,5,2,7,4,0,8,1,1,0,
  7,0,8,1,1,11,0,7,5,2,8,0,1,1,0,7,2,5,4,7,
  6,2,3,8]

def residues (c : Fin 104) : List Residue := residueTypes[residueIds[c.val]!]!

def coeffPoint (c : Fin 104) (i j k : ℕ) : Vec :=
  shiftVector (ray (activeRay c 0)) i + shiftVector (ray (activeRay c 1)) j +
    shiftVector (ray (activeRay c 2)) k

def divide12 (p : Vec) : Vec := (p.1/12,p.2.1/12,p.2.2/12)

def width (c : Fin 104) (j : Fin 3) (r : ℕ) : ℕ :=
  3 + variation (activeRay c j) - (if r=0 then 0 else 1)

def point (c : Fin 104) (r : Residue) (m₀ m₁ m₂ : ℕ) : Vec :=
  divide12 (coeffPoint c r.1 r.2.1 r.2.2) + coeffPoint c m₀ m₁ m₂

def checkCone (ok : Vec → Bool) (c : Fin 104) : Bool :=
  (residues c).all fun r => (List.range (width c 0 r.1)).all fun m₀ =>
    (List.range (width c 1 r.2.1)).all fun m₁ => (List.range (width c 2 r.2.2)).all fun m₂ =>
      let p := point c r m₀ m₁ m₂
      FastChart.locate p != c || ok p

theorem checkCone_point {ok : Vec → Bool} {c : Fin 104} (h : checkCone ok c = true)
    {r : Residue} {m₀ m₁ m₂ : ℕ} (hr : r ∈ residues c)
    (h₀ : m₀ < width c 0 r.1) (h₁ : m₁ < width c 1 r.2.1) (h₂ : m₂ < width c 2 r.2.2)
    (hc : FastChart.locate (point c r m₀ m₁ m₂) = c) : ok (point c r m₀ m₁ m₂) = true := by
  simp only [checkCone, List.all_eq_true, List.mem_range] at h
  simpa only [hc, bne_self_eq_false, Bool.false_or] using h r hr m₀ h₀ m₁ h₁ m₂ h₂

end OpenMath.A299274.HalCore

/-! Exhaustion of the hal Bellman region. The modular-image argument used
to count anchors also covers the distance scan. Its residue triples are
converted to the native natural-number table used by the fast checker. -/

namespace OpenMath.A299274.HalCore

open HalData OpenMath.A299896

set_option maxRecDepth 16384 in
private def rem12 (z : ℤ) : ℕ := (z % 12).toNat

set_option maxRecDepth 16384 in
def signature (c : Fin 104) (p : Vec) : Residue :=
  (rem12 (dot (row12 c 0) p), rem12 (dot (row12 c 1) p), rem12 (dot (row12 c 2) p))

set_option maxRecDepth 16384 in
private def naturalResidue (r : HalHistogram.Residue) : Residue := (r.1.val,r.2.1.val,r.2.2.val)

set_option maxRecDepth 16384 in
private theorem val_eq_rem (z : ℤ) : (z : ZMod 12).val = rem12 z := by
  exact congrArg Int.toNat (ZMod.val_intCast (n := 12) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem residue_table : ∀ (c : Fin 104),
    (HalHistogram.residues c).all (fun r => (residues c).contains (naturalResidue r)) = true :=
  by decide +kernel

/- The 392 entries in the natural-number table include the entire integral
image in each cone. This uses the same subgroup proof as anchor enumeration. -/
set_option maxRecDepth 16384 in
theorem signature_mem (c : Fin 104) (p : Vec) : signature c p ∈ residues c := by
  have hb := List.all_eq_true.mp (residue_table c) _ (HalHistogram.image_mem c p)
  have h := List.contains_iff_mem.mp hb
  simpa only [naturalResidue, HalHistogram.imageAt, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, val_eq_rem, signature] using h

set_option maxRecDepth 16384 in
private theorem split_ray (v : Vec) {z : ℤ} (hz : 0 ≤ z) :
    z • v = shiftVector v (rem12 z) + (12 : ℤ) • shiftVector v (z.toNat / 12) := by
  rw [shiftVector_eq_smul, shiftVector_eq_smul, ← natCast_zsmul v (rem12 z),
    ← natCast_zsmul v (z.toNat / 12), ← mul_zsmul, ← add_zsmul]
  congr 1
  unfold rem12
  omega

set_option maxRecDepth 16384 in
private theorem divide_remainder {p a b : Vec} (h : (12:ℤ) • p = a + (12:ℤ) • b) :
    divide12 a + b = p := by
  rcases p with ⟨px,py,pz⟩
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,by_,bz⟩
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun v : Vec => v.2.1) h
  have hz := congrArg (fun v : Vec => v.2.2) h
  simp at hx hy hz
  simp [divide12, Prod.ext_iff]
  omega

/- The lookup selects a containing chart even at boundaries. Splitting its
three coordinates into remainders and whole ray counts recovers the input
point and yields exactly the upper bounds used in the executable loops. -/
set_option maxRecDepth 16384 in
theorem core_checked {F : RationalFan (Fin 54) (Fin 104) Vec} (M : ChartModel F)
    (ok : Vec → Bool) (scan : ∀ c, checkCone ok c = true) (p : Vec)
    (inside : F.coreAt 2 (fun i => variation i) p) : ok p = true := by
  let c := FastChart.locate p
  have hc : hasPoint c p = true := FastChart.locates p
  let u (j : Fin 3) := dot (row12 c j) p
  let m (j : Fin 3) := (u j).toNat / 12
  have hn (j : Fin 3) : 0 ≤ u j := (hasPoint_iff c p).mp hc j
  have hu (j : Fin 3) : u j ≤ 12 * (2 + (variation (activeRay c j) : ℤ)) := by
    have hj := inside (activeRay c j)
    rw [M.on_row c p hc j, div_le_iff₀ (by norm_num : (0 : ℚ) < 12), mul_comm] at hj
    change (u j : ℚ) ≤ 12 * (2 + (variation (activeRay c j) : ℚ)) at hj
    exact_mod_cast hj
  have hm (j : Fin 3) : m j < width c j (rem12 (u j)) := by
    have := hu j
    have := hn j
    unfold width rem12 m
    split_ifs <;> omega
  let r := signature c p
  have hpoint : point c r (m 0) (m 1) (m 2) = p := by
    apply divide_remainder
    rw [reconstruct c p]
    change u 0 • _ + u 1 • _ + u 2 • _ = _
    rw [split_ray _ (hn 0),split_ray _ (hn 1),split_ray _ (hn 2)]
    simp only [coeffPoint, r, signature, m, u, smul_add]
    abel
  have hloc : FastChart.locate (point c r (m 0) (m 1) (m 2)) = c := by rw [hpoint]
  have h := checkCone_point (scan c) (signature_mem c p) (hm 0) (hm 1) (hm 2) hloc
  change ok (point c r (m 0) (m 1) (m 2)) = true at h
  simpa only [hpoint] using h

end OpenMath.A299274.HalCore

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

/- The predecessor witnesses yield a finite walk to the root of exactly the certified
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

/- A finite-valued Bellman potential with zero at the root equals the extended graph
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

/- Natural-number version of the same certificate. -/
theorem dist_eq_of_bellman (zero : D root = 0)
    (edge : ∀ {u v}, G.Adj u v → D u ≤ D v + 1)
    (predecessor : ∀ x, x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) :
    G.dist root x = D x := by
  simp [SimpleGraph.dist, edist_eq_of_bellman zero edge predecessor x]

/- The two local graph checks needed at a vertex. -/
def BellmanAt (G : SimpleGraph V) (root : V) (D : V → ℕ) (x : V) : Prop :=
  (∀ y, G.Adj x y → D x ≤ D y + 1) ∧
    (x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1)

/- It is enough to check a core if every vertex outside can be shifted to lower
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

/-! The Bellman checker for the four outgoing moves at each of the 24 hal
labels. The move order is exactly the one defined by the Systre edge table. -/

namespace OpenMath.A299274.Hal

open OpenMath.A299896

set_option maxRecDepth 10000 in
def quad (s : Label) : Move × Move × Move × Move :=
  let l := moves s
  (l[0]!, l[1]!, l[2]!, l[3]!)

set_option maxRecDepth 10000 in
private theorem quad_correct : ∀ s : Label, moves s =
    let (a,b,c,d) := quad s
    [a,b,c,d] := by decide +kernel

set_option maxRecDepth 10000 in
theorem adj_iff_targets (x y : Vertex) : graph.Adj x y ↔ y ∈ (moves x.1).map (addMove x) := by
  rw [← mem_neighbors]
  simp [neighbors]

set_option maxRecDepth 10000 in
def localOK (dist : Cell → Label → ℕ) (p : Cell) (s : Label) : Bool :=
  let v := dist p s
  if p = 0 ∧ s = 0 then v == 0 else
  let (a,b,c,d) := quad s
  let cost := fun e : Move => dist (p+e.2) e.1
  v == 1 + min (min (cost a) (cost b)) (min (cost c) (cost d))

set_option maxRecDepth 10000 in
def cellOK (dist : Cell → Label → ℕ) (p : Cell) : Bool :=
  (List.finRange 24).all (localOK dist p)

set_option maxRecDepth 10000 in
def vertexValue (dist : Cell → Label → ℕ) (x : Vertex) : ℕ := dist x.2 x.1

set_option maxRecDepth 10000 in
theorem zero_of_local {dist : Cell → Label → ℕ} (h : localOK dist origin.2 origin.1 = true) :
    vertexValue dist origin = 0 := by simpa [localOK, vertexValue, origin] using h

set_option maxRecDepth 10000 in
theorem bellmanAt_of_localOK (dist : Cell → Label → ℕ) (x : Vertex) (h : localOK dist x.2 x.1 = true) :
    BellmanAt graph origin (vertexValue dist) x := by
  by_cases hr : x = origin
  · subst x
    have hz := zero_of_local h
    exact ⟨fun _ _ => hz.le.trans (Nat.zero_le _), fun hn => (hn rfl).elim⟩
  have hnr : ¬ (x.2 = 0 ∧ x.1 = 0) := by
    rintro ⟨h₁,h₂⟩; exact hr (Prod.ext h₂ h₁)
  generalize ht : quad x.1 = q
  obtain ⟨a,b,c,d⟩ := q
  have hd : moves x.1 = [a,b,c,d] := by simpa only [ht] using quad_correct x.1
  let f (e : Move) := vertexValue dist (addMove x e)
  have hh : vertexValue dist x = 1 + min (min (f a) (f b)) (min (f c) (f d)) := by
    simpa only [localOK, if_neg hnr, ht, beq_iff_eq, vertexValue, f, addMove] using h
  have he (e : Move) (hm : e ∈ [a,b,c,d]) : graph.Adj x (addMove x e) := by
    apply (adj_iff_targets _ _).mpr
    exact List.mem_map.mpr ⟨e, hd ▸ hm, rfl⟩
  constructor
  · intro y hy
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp ((adj_iff_targets _ _).mp hy)
    rw [hd] at hm
    change vertexValue dist x ≤ f e + 1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> omega
  · intro _
    have hx : vertexValue dist x = f a + 1 ∨ vertexValue dist x = f b + 1 ∨
        vertexValue dist x = f c + 1 ∨ vertexValue dist x = f d + 1 := by omega
    rcases hx with ha | hb | hc | hd'
    · exact ⟨_, he a (by simp), ha⟩
    · exact ⟨_, he b (by simp), hb⟩
    · exact ⟨_, he c (by simp), hc⟩
    · exact ⟨_, he d (by simp), hd'⟩

set_option maxRecDepth 10000 in
theorem periodic (x y : Vertex) (v : Cell) :
    graph.Adj x y ↔ graph.Adj (RationalFan.shift v x) (RationalFan.shift v y) := by
  change (_,y.2 - x.2) ∈ _ ↔ (_,y.2 - v - (x.2 - v)) ∈ _
  have eq : y.2 - v - (x.2 - v) = y.2 - x.2 := by abel
  rw [eq]
  rfl

/- The 13 translations in the two orientations of the Systre edges. -/
set_option maxRecDepth 10000 in
def edgeShifts : List Cell :=
  [(-1,0,0),(-1,0,1),(-1,1,0),(0,-1,0),(0,-1,1),(0,0,-1),(0,0,0),
   (0,0,1),(0,1,-1),(0,1,0),(1,-1,0),(1,0,-1),(1,0,0)]

set_option maxRecDepth 10000 in
private theorem shifts_checked : ∀ s : Label, ∀ e ∈ moves s, e.2 ∈ edgeShifts := by decide +kernel

set_option maxRecDepth 10000 in
theorem edge_displacement {x y : Vertex} (h : graph.Adj x y) : x.2-y.2 ∈ edgeShifts :=
  shifts_checked y.1 _ h.symm

set_option maxHeartbeats 0 in
/- All 104 × 3 × 13 chart-gradient upper bounds in exact twelfths. -/
set_option maxRecDepth 10000 in
theorem gradient_table : ∀ (c : Fin 104) (j : Fin 3), ∀ e ∈ edgeShifts,
    HalData.dot (HalData.row12 c j) e ≤ 12 * (HalData.variation (HalData.activeRay c j) : ℤ) := by
  decide +kernel

end OpenMath.A299274.Hal

namespace OpenMath.A299274.HalQuick

open HalData HalTable

abbrev locate := FastChart.locate

structure Axis where
  normal : Vec
  ray : Vec
  len : ℕ
  bound : ℕ
  deriving DecidableEq, Inhabited

abbrev Model := Axis × Axis × Axis

private def model0 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(12, 6, 0), (0, 2, -1), 10, 5⟩, ⟨(-12, -6, -12), (-1, 2, -1), 10, 5⟩, ⟨(0, 6, 12), (-1, 2, 0), 10, 5⟩)
  | 1 => (⟨(12, 12, 6), (1, 1, -2), 10, 5⟩, ⟨(0, -12, -6), (1, 0, -2), 10, 5⟩, ⟨(-12, 0, -6), (0, 1, -2), 10, 5⟩)
  | 2 => (⟨(-12, -12, -6), (-1, -1, 2), 10, 4⟩, ⟨(12, 0, 6), (0, -1, 2), 10, 5⟩, ⟨(0, 12, 6), (-1, 0, 2), 10, 5⟩)
  | 3 => (⟨(-6, 6, 6), (0, 1, 1), 10, 4⟩, ⟨(6, -6, 6), (1, 0, 1), 10, 5⟩, ⟨(6, 6, -6), (1, 1, 0), 10, 5⟩)
  | 4 => (⟨(-6, -3, -9), (3, -1, -3), 18, 4⟩, ⟨(24, 18, 18), (2, -1, -1), 10, 5⟩, ⟨(-6, -9, -3), (3, -3, -1), 18, 4⟩)
  | 5 => (⟨(6, 6, 0), (3, -1, -3), 18, 4⟩, ⟨(6, 0, 6), (3, -3, -1), 18, 4⟩, ⟨(-24, -18, -18), (1, -1, -1), 8, 5⟩)
  | 6 => (⟨(0, -4, -8), (-1, 3, -3), 18, 4⟩, ⟨(-12, 4, 8), (-1, 2, -1), 10, 5⟩, ⟨(12, 8, 4), (0, 2, -1), 10, 5⟩)
  | _ => (⟨(-6, -2, -4), (-1, 3, -3), 18, 4⟩, ⟨(0, 12, 12), (0, 2, -1), 10, 5⟩, ⟨(6, -2, -4), (1, 3, -3), 18, 4⟩)

private def model1 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-9, -6, -3), (-3, 3, -1), 18, 4⟩, ⟨(18, 24, 18), (-1, 2, -1), 10, 5⟩, ⟨(-3, -6, -9), (-1, 3, -3), 18, 4⟩)
  | 1 => (⟨(0, 6, 6), (-3, 3, -1), 18, 4⟩, ⟨(6, 6, 0), (-1, 3, -3), 18, 4⟩, ⟨(-18, -24, -18), (-1, 1, -1), 8, 5⟩)
  | 2 => (⟨(-4, -2, -6), (-3, 3, -1), 18, 4⟩, ⟨(-12, -12, 0), (-2, 1, 1), 10, 5⟩, ⟨(8, 10, 6), (-3, 3, 1), 18, 4⟩)
  | 3 => (⟨(4, 8, 0), (-3, 3, -1), 18, 4⟩, ⟨(-16, -20, -12), (-2, 1, 0), 10, 5⟩, ⟨(4, 8, 12), (-2, 1, 1), 10, 5⟩)
  | 4 => (⟨(-8, -4, 0), (-3, 3, -1), 18, 4⟩, ⟨(4, 8, 12), (-1, 2, 0), 10, 5⟩, ⟨(8, 4, -12), (-1, 2, -1), 10, 5⟩)
  | 5 => (⟨(-4, -2, -6), (-3, 3, -1), 18, 4⟩, ⟨(-4, -2, 6), (-3, 3, 1), 18, 4⟩, ⟨(12, 12, 0), (-1, 2, 0), 10, 5⟩)
  | 6 => (⟨(0, -12, -12), (1, 1, -2), 10, 5⟩, ⟨(-6, -2, -4), (-1, 3, -3), 18, 4⟩, ⟨(6, 10, 8), (1, 3, -3), 18, 4⟩)
  | _ => (⟨(12, 8, 4), (1, 1, -2), 10, 5⟩, ⟨(-12, -20, -16), (0, 1, -2), 10, 5⟩, ⟨(0, 8, 4), (-1, 3, -3), 18, 4⟩)

private def model2 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-6, -12, 0), (-2, 0, 1), 10, 5⟩, ⟨(6, 12, 12), (-2, 1, 1), 10, 5⟩, ⟨(-6, 0, -12), (-2, 1, 0), 10, 5⟩)
  | 1 => (⟨(-8, -12, -4), (-2, 0, 1), 10, 5⟩, ⟨(4, 0, 8), (-3, 1, 3), 18, 4⟩, ⟨(-4, 12, -8), (-2, 1, 1), 10, 5⟩)
  | 2 => (⟨(-12, 0, -12), (-2, 0, 1), 10, 5⟩, ⟨(2, -6, 4), (-3, -1, 3), 18, 4⟩, ⟨(2, 6, 4), (-3, 1, 3), 18, 4⟩)
  | 3 => (⟨(12, 6, 18), (-1, 1, 1), 8, 5⟩, ⟨(0, 6, -6), (-3, 3, 1), 18, 4⟩, ⟨(-12, -12, 0), (-2, 1, 1), 10, 5⟩)
  | 4 => (⟨(12, 18, 6), (-1, 1, 1), 8, 5⟩, ⟨(-12, 0, -12), (-2, 1, 1), 10, 5⟩, ⟨(0, -6, 6), (-3, 1, 3), 18, 4⟩)
  | 5 => (⟨(12, 18, 6), (-1, 1, 1), 8, 5⟩, ⟨(-12, -6, -6), (-3, 1, 3), 18, 4⟩, ⟨(12, 0, 12), (-1, 0, 2), 10, 5⟩)
  | 6 => (⟨(-12, 6, -6), (-1, 1, 1), 8, 5⟩, ⟨(-12, -12, 0), (-1, 0, 2), 10, 5⟩, ⟨(12, 6, 6), (-1, 1, 3), 18, 4⟩)
  | _ => (⟨(8, 0, 4), (3, 1, -3), 18, 4⟩, ⟨(-4, -12, -8), (1, 0, -2), 10, 5⟩, ⟨(-8, 12, -4), (1, 1, -2), 10, 5⟩)

private def model3 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(4, 6, 2), (3, 1, -3), 18, 4⟩, ⟨(4, -6, 2), (3, -1, -3), 18, 4⟩, ⟨(-12, 0, -12), (1, 0, -2), 10, 5⟩)
  | 1 => (⟨(9, 3, 6), (3, 1, -3), 18, 4⟩, ⟨(-18, -18, -24), (1, 1, -2), 10, 5⟩, ⟨(3, 9, 6), (1, 3, -3), 18, 4⟩)
  | 2 => (⟨(0, -6, -6), (3, 1, -3), 18, 4⟩, ⟨(-6, 0, -6), (1, 3, -3), 18, 4⟩, ⟨(18, 18, 24), (1, 1, -1), 8, 5⟩)
  | 3 => (⟨(4, 6, 2), (3, 1, -3), 18, 4⟩, ⟨(12, 0, 12), (2, -1, -1), 10, 5⟩, ⟨(-8, -6, -10), (3, -1, -3), 18, 4⟩)
  | 4 => (⟨(-4, 0, -8), (3, 1, -3), 18, 4⟩, ⟨(16, 12, 20), (2, 0, -1), 10, 5⟩, ⟨(-4, -12, -8), (2, -1, -1), 10, 5⟩)
  | 5 => (⟨(-3, 3, -6), (3, 1, -3), 18, 4⟩, ⟨(3, 9, 6), (3, 1, -1), 18, 4⟩, ⟨(6, -18, 0), (2, 0, -1), 10, 5⟩)
  | 6 => (⟨(0, -6, -6), (3, 1, -3), 18, 4⟩, ⟨(-6, 18, 0), (1, 1, -1), 8, 5⟩, ⟨(6, 0, 6), (3, 1, -1), 18, 4⟩)
  | _ => (⟨(0, -12, -12), (1, -2, 1), 10, 4⟩, ⟨(18, 12, 6), (1, -1, 1), 8, 5⟩, ⟨(-6, 0, 6), (1, -3, 3), 18, 4⟩)

private def model4 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-12, -12, 0), (1, -2, 1), 10, 4⟩, ⟨(6, 0, -6), (3, -3, 1), 18, 4⟩, ⟨(6, 12, 18), (1, -1, 1), 8, 5⟩)
  | 1 => (⟨(-12, -12, 0), (1, -2, 1), 10, 4⟩, ⟨(-2, -4, -6), (3, -3, -1), 18, 4⟩, ⟨(10, 8, 6), (3, -3, 1), 18, 4⟩)
  | 2 => (⟨(8, 4, 12), (1, -2, 1), 10, 4⟩, ⟨(-20, -16, -12), (1, -2, 0), 10, 5⟩, ⟨(8, 4, 0), (3, -3, -1), 18, 4⟩)
  | 3 => (⟨(12, 4, 8), (1, -2, 1), 10, 4⟩, ⟨(0, 4, 8), (-1, -3, 3), 18, 4⟩, ⟨(-12, -16, -20), (0, -2, 1), 10, 5⟩)
  | 4 => (⟨(0, -12, -12), (1, -2, 1), 10, 4⟩, ⟨(6, 8, 10), (1, -3, 3), 18, 4⟩, ⟨(-6, -4, -2), (-1, -3, 3), 18, 4⟩)
  | 5 => (⟨(12, 6, 12), (1, -2, 1), 10, 4⟩, ⟨(-12, -6, 0), (0, -2, 1), 10, 5⟩, ⟨(0, -6, -12), (1, -2, 0), 10, 5⟩)
  | 6 => (⟨(8, 4, 12), (2, -1, 0), 10, 4⟩, ⟨(-4, -8, 0), (3, -3, -1), 18, 4⟩, ⟨(4, 8, -12), (2, -1, -1), 10, 5⟩)
  | _ => (⟨(12, 12, 0), (2, -1, 0), 10, 4⟩, ⟨(-2, -4, 6), (3, -3, 1), 18, 4⟩, ⟨(-2, -4, -6), (3, -3, -1), 18, 4⟩)

private def model5 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, -12, -12), (2, -1, 0), 10, 4⟩, ⟨(6, 12, 6), (3, -1, 1), 18, 4⟩, ⟨(-6, -12, 6), (1, -1, 1), 8, 5⟩)
  | 1 => (⟨(12, 12, 0), (2, -1, 0), 10, 4⟩, ⟨(6, 12, 18), (1, -1, 1), 8, 5⟩, ⟨(-6, -12, -6), (3, -3, 1), 18, 4⟩)
  | 2 => (⟨(6, 0, 12), (2, -1, 0), 10, 4⟩, ⟨(-6, -12, -12), (2, -1, -1), 10, 5⟩, ⟨(6, 12, 0), (2, 0, -1), 10, 5⟩)
  | 3 => (⟨(0, -12, -12), (2, -1, 0), 10, 4⟩, ⟨(2, 4, -2), (3, 1, -1), 18, 4⟩, ⟨(2, 4, 10), (3, -1, 1), 18, 4⟩)
  | 4 => (⟨(4, -4, 8), (2, -1, 0), 10, 4⟩, ⟨(-4, -8, -20), (2, 0, -1), 10, 5⟩, ⟨(4, 8, 8), (3, 1, -1), 18, 4⟩)
  | 5 => (⟨(-6, 0, -6), (1, -1, -3), 18, 4⟩, ⟨(6, 6, 0), (3, -1, -3), 18, 4⟩, ⟨(0, -18, 6), (1, -1, -1), 8, 5⟩)
  | 6 => (⟨(-6, -9, -3), (1, -1, -3), 18, 4⟩, ⟨(0, 18, -6), (1, 0, -2), 10, 5⟩, ⟨(6, -3, 3), (3, -1, -3), 18, 4⟩)
  | _ => (⟨(-6, -6, 0), (1, -3, -1), 18, 4⟩, ⟨(0, 6, -18), (1, -1, -1), 8, 5⟩, ⟨(6, 0, 6), (3, -3, -1), 18, 4⟩)

private def model6 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-6, -3, -9), (1, -3, -1), 18, 4⟩, ⟨(6, 3, -3), (3, -3, -1), 18, 4⟩, ⟨(0, -6, 18), (1, -2, 0), 10, 5⟩)
  | 1 => (⟨(-9, -3, -6), (-1, -3, 1), 18, 4⟩, ⟨(18, -6, 0), (0, -2, 1), 10, 5⟩, ⟨(-3, 3, 6), (-1, -3, 3), 18, 4⟩)
  | 2 => (⟨(0, -6, -6), (-1, -3, 1), 18, 4⟩, ⟨(6, 0, 6), (-1, -3, 3), 18, 4⟩, ⟨(-18, 6, 0), (-1, -1, 1), 8, 5⟩)
  | 3 => (⟨(-8, -4, -8), (-1, -3, 1), 18, 4⟩, ⟨(4, -4, -8), (1, -2, 0), 10, 5⟩, ⟨(8, 4, 20), (0, -2, 1), 10, 5⟩)
  | 4 => (⟨(-4, -2, 2), (-1, -3, 1), 18, 4⟩, ⟨(-4, -2, -10), (1, -3, -1), 18, 4⟩, ⟨(12, 0, 12), (1, -2, 0), 10, 5⟩)
  | 5 => (⟨(-3, -9, -6), (-3, -1, 1), 18, 4⟩, ⟨(3, -3, 6), (-3, -1, 3), 18, 4⟩, ⟨(-6, 18, 0), (-2, 0, 1), 10, 5⟩)
  | 6 => (⟨(-6, 0, -6), (-3, -1, 1), 18, 4⟩, ⟨(6, -18, 0), (-1, -1, 1), 8, 5⟩, ⟨(0, 6, 6), (-3, -1, 3), 18, 4⟩)
  | _ => (⟨(-6, 0, -6), (-3, -1, 1), 18, 4⟩, ⟨(0, -6, -6), (-1, -3, 1), 18, 4⟩, ⟨(6, 6, 24), (-1, -1, 1), 8, 5⟩)

private def model7 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-3, 3, 6), (-3, -1, 1), 18, 4⟩, ⟨(-6, -6, -24), (-1, -1, 0), 10, 5⟩, ⟨(3, -3, 6), (-1, -3, 1), 18, 4⟩)
  | 1 => (⟨(0, 6, 6), (1, -1, 3), 18, 4⟩, ⟨(-6, -24, -6), (1, -1, 1), 8, 5⟩, ⟨(6, 6, 0), (3, -1, 1), 18, 4⟩)
  | 2 => (⟨(-3, -6, 3), (1, -1, 3), 18, 4⟩, ⟨(3, -6, -3), (3, -1, 1), 18, 4⟩, ⟨(6, 24, 6), (1, 0, 1), 10, 5⟩)
  | 3 => (⟨(8, -4, 4), (0, -1, 2), 10, 5⟩, ⟨(8, 8, 4), (-1, 1, 3), 18, 4⟩, ⟨(-20, -8, -4), (-1, 0, 2), 10, 5⟩)
  | 4 => (⟨(-12, -12, 0), (0, -1, 2), 10, 5⟩, ⟨(10, 4, 2), (1, -1, 3), 18, 4⟩, ⟨(-2, 4, 2), (-1, 1, 3), 18, 4⟩)
  | 5 => (⟨(-12, -12, 0), (0, -1, 2), 10, 5⟩, ⟨(6, -12, -6), (1, -1, 1), 8, 5⟩, ⟨(6, 12, 6), (1, -1, 3), 18, 4⟩)
  | 6 => (⟨(0, 12, 12), (0, -1, 2), 10, 5⟩, ⟨(-6, -12, -6), (1, -3, 3), 18, 4⟩, ⟨(18, 12, 6), (1, -1, 1), 8, 5⟩)
  | _ => (⟨(-9, -6, -3), (-1, 1, -3), 18, 4⟩, ⟨(-3, 6, 3), (-1, 3, -3), 18, 4⟩, ⟨(18, 0, -6), (0, 1, -2), 10, 5⟩)

private def model8 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, -6, -6), (-1, 1, -3), 18, 4⟩, ⟨(-18, 0, 6), (-1, 1, -1), 8, 5⟩, ⟨(6, 6, 0), (-1, 3, -3), 18, 4⟩)
  | 1 => (⟨(-4, 2, -2), (-1, 1, -3), 18, 4⟩, ⟨(12, 12, 0), (1, 0, -2), 10, 5⟩, ⟨(-4, -10, -2), (1, -1, -3), 18, 4⟩)
  | 2 => (⟨(-8, -8, -4), (-1, 1, -3), 18, 4⟩, ⟨(8, 20, 4), (0, 1, -2), 10, 5⟩, ⟨(4, -8, -4), (1, 0, -2), 10, 5⟩)
  | 3 => (⟨(-3, 6, 3), (-3, 1, -1), 18, 4⟩, ⟨(3, 6, -3), (-1, 1, -3), 18, 4⟩, ⟨(-6, -24, -6), (-1, 0, -1), 10, 5⟩)
  | 4 => (⟨(-6, -6, 0), (-3, 1, -1), 18, 4⟩, ⟨(6, 24, 6), (-1, 1, -1), 8, 5⟩, ⟨(0, -6, -6), (-1, 1, -3), 18, 4⟩)
  | 5 => (⟨(-2, 2, -4), (-3, 1, -1), 18, 4⟩, ⟨(0, -12, -12), (-1, -1, 0), 10, 5⟩, ⟨(-2, 2, 8), (-3, -1, 1), 18, 4⟩)
  | 6 => (⟨(-4, 4, 4), (-3, 1, -1), 18, 4⟩, ⟨(4, -4, -16), (-1, 0, -1), 10, 5⟩, ⟨(-4, -8, 4), (-1, -1, 0), 10, 5⟩)
  | _ => (⟨(-3, -6, -9), (-3, 1, -1), 18, 4⟩, ⟨(-6, 0, 18), (-2, 1, 0), 10, 5⟩, ⟨(3, 6, -3), (-3, 3, -1), 18, 4⟩)

private def model9 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-6, -6, 0), (-3, 1, -1), 18, 4⟩, ⟨(0, 6, 6), (-3, 3, -1), 18, 4⟩, ⟨(6, 0, -18), (-1, 1, -1), 8, 5⟩)
  | 1 => (⟨(-4, -8, -8), (-3, 1, -1), 18, 4⟩, ⟨(-4, -8, 4), (-2, 0, 1), 10, 5⟩, ⟨(4, 20, 8), (-2, 1, 0), 10, 5⟩)
  | 2 => (⟨(-2, 2, -4), (-3, 1, -1), 18, 4⟩, ⟨(-2, -10, -4), (-3, -1, 1), 18, 4⟩, ⟨(0, 12, 12), (-2, 0, 1), 10, 5⟩)
  | 3 => (⟨(12, 0, 12), (-1, -1, 2), 10, 4⟩, ⟨(2, 6, 4), (-3, 1, 3), 18, 4⟩, ⟨(-10, -6, -8), (-3, -1, 3), 18, 4⟩)
  | 4 => (⟨(-8, -12, -4), (-1, -1, 2), 10, 4⟩, ⟨(20, 12, 16), (-1, 0, 2), 10, 5⟩, ⟨(-8, 0, -4), (-3, 1, 3), 18, 4⟩)
  | 5 => (⟨(0, 12, 12), (-1, -1, 2), 10, 4⟩, ⟨(-18, -6, -12), (-1, -1, 1), 8, 5⟩, ⟨(6, -6, 0), (-1, -3, 3), 18, 4⟩)
  | 6 => (⟨(12, 0, 12), (-1, -1, 2), 10, 4⟩, ⟨(-6, 6, 0), (-3, -1, 3), 18, 4⟩, ⟨(-6, -18, -12), (-1, -1, 1), 8, 5⟩)
  | _ => (⟨(0, 12, 12), (-1, -1, 2), 10, 4⟩, ⟨(-6, -10, -8), (-1, -3, 3), 18, 4⟩, ⟨(6, 2, 4), (1, -3, 3), 18, 4⟩)

private def model10 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-12, -8, -4), (-1, -1, 2), 10, 4⟩, ⟨(0, -8, -4), (1, -3, 3), 18, 4⟩, ⟨(12, 20, 16), (0, -1, 2), 10, 5⟩)
  | 1 => (⟨(-12, -12, 0), (0, -1, -1), 10, 4⟩, ⟨(-4, 2, -2), (-1, 1, -3), 18, 4⟩, ⟨(8, 2, -2), (1, -1, -3), 18, 4⟩)
  | 2 => (⟨(4, -8, -4), (0, -1, -1), 10, 4⟩, ⟨(-16, -4, 4), (-1, 0, -1), 10, 5⟩, ⟨(4, 4, -4), (-1, 1, -3), 18, 4⟩)
  | 3 => (⟨(-12, -12, 0), (0, -1, -1), 10, 4⟩, ⟨(0, 6, -6), (1, -1, -3), 18, 4⟩, ⟨(12, -6, 6), (1, -1, -1), 8, 5⟩)
  | 4 => (⟨(-12, 0, -12), (0, -1, -1), 10, 4⟩, ⟨(12, 6, -6), (1, -1, -1), 8, 5⟩, ⟨(0, -6, 6), (1, -3, -1), 18, 4⟩)
  | 5 => (⟨(6, -6, -6), (0, -1, -1), 10, 4⟩, ⟨(-6, -6, 6), (-1, -1, 0), 10, 5⟩, ⟨(-6, 6, -6), (-1, 0, -1), 10, 5⟩)
  | 6 => (⟨(-12, 0, -12), (0, -1, -1), 10, 4⟩, ⟨(8, -2, 2), (1, -3, -1), 18, 4⟩, ⟨(-4, -2, 2), (-1, -3, 1), 18, 4⟩)
  | _ => (⟨(4, -4, -8), (0, -1, -1), 10, 4⟩, ⟨(4, -4, 4), (-1, -3, 1), 18, 4⟩, ⟨(-16, 4, -4), (-1, -1, 0), 10, 5⟩)

private def model11 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(6, 3, 9), (-1, 3, 1), 18, 4⟩, ⟨(0, 6, -18), (-1, 2, 0), 10, 5⟩, ⟨(-6, -3, 3), (-3, 3, 1), 18, 4⟩)
  | 1 => (⟨(6, 6, 0), (-1, 3, 1), 18, 4⟩, ⟨(-6, 0, -6), (-3, 3, 1), 18, 4⟩, ⟨(0, -6, 18), (-1, 1, 1), 8, 5⟩)
  | 2 => (⟨(4, 8, -4), (1, 1, 0), 10, 5⟩, ⟨(-4, 4, 16), (1, 0, 1), 10, 5⟩, ⟨(4, -4, -4), (3, -1, 1), 18, 4⟩)
  | 3 => (⟨(0, 12, 12), (1, 1, 0), 10, 5⟩, ⟨(2, -2, 4), (3, -1, 1), 18, 4⟩, ⟨(2, -2, -8), (3, 1, -1), 18, 4⟩)
  | 4 => (⟨(12, 12, 0), (0, 1, 1), 10, 4⟩, ⟨(-12, 6, -6), (-1, 1, 1), 8, 5⟩, ⟨(0, -6, 6), (-1, 1, 3), 18, 4⟩)
  | 5 => (⟨(12, 0, 12), (0, 1, 1), 10, 4⟩, ⟨(0, 6, -6), (-1, 3, 1), 18, 4⟩, ⟨(-12, -6, 6), (-1, 1, 1), 8, 5⟩)
  | 6 => (⟨(12, 12, 0), (0, 1, 1), 10, 4⟩, ⟨(-8, -2, 2), (-1, 1, 3), 18, 4⟩, ⟨(4, -2, 2), (1, -1, 3), 18, 4⟩)
  | _ => (⟨(-4, 8, 4), (0, 1, 1), 10, 4⟩, ⟨(-4, -4, 4), (1, -1, 3), 18, 4⟩, ⟨(16, 4, -4), (1, 0, 1), 10, 5⟩)

private def model12 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, 6, 6), (1, 3, -1), 18, 4⟩, ⟨(6, 0, 6), (3, 1, -1), 18, 4⟩, ⟨(-6, -6, -24), (1, 1, -1), 8, 5⟩)
  | 1 => (⟨(-3, 3, -6), (1, 3, -1), 18, 4⟩, ⟨(6, 6, 24), (1, 1, 0), 10, 5⟩, ⟨(3, -3, -6), (3, 1, -1), 18, 4⟩)
  | 2 => (⟨(4, 2, -2), (1, 3, -1), 18, 4⟩, ⟨(-8, 2, -2), (-1, 3, 1), 18, 4⟩, ⟨(12, 0, 12), (0, 1, 1), 10, 4⟩)
  | 3 => (⟨(-4, 4, -4), (1, 3, -1), 18, 4⟩, ⟨(-4, 4, 8), (0, 1, 1), 10, 4⟩, ⟨(16, -4, 4), (1, 1, 0), 10, 5⟩)
  | 4 => (⟨(9, 3, 6), (1, 3, -1), 18, 4⟩, ⟨(3, -3, -6), (1, 3, -3), 18, 4⟩, ⟨(-18, 6, 0), (0, 2, -1), 10, 5⟩)
  | 5 => (⟨(0, 6, 6), (1, 3, -1), 18, 4⟩, ⟨(18, -6, 0), (1, 1, -1), 8, 5⟩, ⟨(-6, 0, -6), (1, 3, -3), 18, 4⟩)
  | 6 => (⟨(4, 2, -2), (1, 3, -1), 18, 4⟩, ⟨(-12, 0, -12), (-1, 2, 0), 10, 5⟩, ⟨(4, 2, 10), (-1, 3, 1), 18, 4⟩)
  | _ => (⟨(8, 4, 8), (1, 3, -1), 18, 4⟩, ⟨(-8, -4, -20), (0, 2, -1), 10, 5⟩, ⟨(-4, 4, 8), (-1, 2, 0), 10, 5⟩)

def model (n : ℕ) : Model :=
  match n/8 with
  | 0 => model0 n
  | 1 => model1 n
  | 2 => model2 n
  | 3 => model3 n
  | 4 => model4 n
  | 5 => model5 n
  | 6 => model6 n
  | 7 => model7 n
  | 8 => model8 n
  | 9 => model9 n
  | 10 => model10 n
  | 11 => model11 n
  | _ => model12 n


def step (a : Axis) (p : Vec) : Vec × ℕ × Bool :=
  let n := dot a.normal p
  let s := shiftCount n
  (shiftVector a.ray s, s*a.len, decide (n ≤ 12*(a.bound : ℤ)))

def localFold (p : Vec) : Vec × ℕ × Bool :=
  let (a,b,c) := model (locate p).val
  let (u,i,f) := step a p
  let (v,j,g) := step b p
  let (w,k,h) := step c p
  (p-u-v-w,i+j+k,f && g && h)

def row (p : Vec) : ℕ × ℕ :=
  let (b,c,_) := localFold p
  let code := anchorCode b
  (c+(code >>> 8), offsets (code%256))

def val (s : ℕ) (r : ℕ × ℕ) := r.1 + (r.2 >>> (3*s)) % 8

def star (p : Vec) := #[row p, row (p+(-1, 0, 0)), row (p+(-1, 0, 1)), row (p+(-1, 1, 0)), row (p+(0, -1, 0)), row (p+(0, -1, 1)), row (p+(0, 0, -1)), row (p+(0, 0, 1)), row (p+(0, 1, -1)), row (p+(0, 1, 0)), row (p+(1, -1, 0)), row (p+(1, 0, -1)), row (p+(1, 0, 0))]
def check (p : Vec) : Bool :=
  let b := star p
  let a := b[0]!
  (if p=0 then val 0 a == 0 else (val 0 a == 1 + min (min (val 1 a) (val 2 a)) (min (val 3 a) (val 4 a)))) &&
  (val 1 a == 1 + min (min (val 2 a) (val 5 a)) (min (val 6 a) (val 0 a))) &&
  (val 2 a == 1 + min (min (val 7 a) (val 8 a)) (min (val 0 a) (val 1 a))) &&
  (val 3 a == 1 + min (min (val 9 a) (val 10 a)) (min (val 11 a) (val 0 a))) &&
  (val 4 a == 1 + min (min (val 11 a) (val 12 a)) (min (val 13 a) (val 0 a))) &&
  (val 5 a == 1 + min (min (val 14 a) (val 15 a)) (min (val 16 a) (val 1 a))) &&
  (val 6 a == 1 + min (min (val 14 a) (val 17 a)) (min (val 18 a) (val 1 a))) &&
  (val 7 a == 1 + min (min (val 19 a) (val 20 a)) (min (val 21 a) (val 2 a))) &&
  (val 8 a == 1 + min (min (val 21 a) (val 22 a)) (min (val 23 a) (val 2 a))) &&
  (val 9 a == 1 + min (min (val 10 a) (val 16 (b[12]!))) (min (val 17 a) (val 3 a))) &&
  (val 10 a == 1 + min (min (val 20 a) (val 22 (b[12]!))) (min (val 3 a) (val 9 a))) &&
  (val 11 a == 1 + min (min (val 14 (b[7]!)) (val 21 (b[9]!))) (min (val 3 a) (val 4 a))) &&
  (val 12 a == 1 + min (min (val 13 a) (val 20 (b[3]!))) (min (val 22 (b[9]!)) (val 4 a))) &&
  (val 13 a == 1 + min (min (val 16 (b[7]!)) (val 17 (b[2]!))) (min (val 4 a) (val 12 a))) &&
  (val 14 a == 1 + min (min (val 21 (b[8]!)) (val 5 a)) (min (val 6 a) (val 11 (b[6]!)))) &&
  (val 15 a == 1 + min (min (val 16 a) (val 19 (b[3]!))) (min (val 23 (b[8]!)) (val 5 a))) &&
  (val 16 a == 1 + min (min (val 5 a) (val 9 (b[1]!))) (min (val 13 (b[6]!)) (val 15 a))) &&
  (val 17 a == 1 + min (min (val 18 a) (val 6 a)) (min (val 9 a) (val 13 (b[11]!)))) &&
  (val 18 a == 1 + min (min (val 19 a) (val 23 (b[11]!))) (min (val 6 a) (val 17 a))) &&
  (val 19 a == 1 + min (min (val 20 a) (val 7 a)) (min (val 15 (b[10]!)) (val 18 a))) &&
  (val 20 a == 1 + min (min (val 7 a) (val 10 a)) (min (val 12 (b[10]!)) (val 19 a))) &&
  (val 21 a == 1 + min (min (val 7 a) (val 8 a)) (min (val 11 (b[4]!)) (val 14 (b[5]!)))) &&
  (val 22 a == 1 + min (min (val 23 a) (val 8 a)) (min (val 10 (b[1]!)) (val 12 (b[4]!)))) &&
  (val 23 a == 1 + min (min (val 8 a) (val 15 (b[5]!))) (min (val 18 (b[2]!)) (val 22 a)))

end OpenMath.A299274.HalQuick

/-! The unrolled 24-label checker evaluates a single cached row for each of
the 13 edge displacements. Its Boolean result equals the ordinary move-table
checker for every cell. -/

namespace OpenMath.A299274.HalQuick

open HalData Hal

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private def shifted (p e : Vec) : Vec := if e = 0 then p else p + e

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem shifted_eq (p e : Vec) : shifted p e = p + e := by
  by_cases h : e = 0 <;> simp [shifted, h]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private def quickAt (p : Vec) (s : Fin 24) : Bool :=
  let v := val s.val (row p)
  let (a,b,c,d) := quad s
  let cost := fun e : Move => val e.1.val (row (shifted p e.2))
  let ordinary := v == 1 + min (min (cost a) (cost b)) (min (cost c) (cost d))
  if s = 0 then (if p = 0 then v == 0 else ordinary) else ordinary

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem quickAt_eq (hval : ∀ p (s : Fin 24), val s.val (row p) = HalTable.distance p s)
    (p : Vec) (s : Fin 24) : quickAt p s = localOK HalTable.distance p s := by
  generalize he : quad s = q
  obtain ⟨a,b,c,d⟩ := q
  by_cases hs : s = 0 <;> by_cases hp : p = 0 <;>
    simp only [quickAt, localOK, he, hs, hp, and_true, and_false,
      if_true, if_false, shifted_eq, hval]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem all_labels : List.finRange 24 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem fold_checks {α : Type*} (f : α → Bool) (l : List α) (start : Bool) :
    l.foldl (fun b x => b && f x) start = (start && l.all f) := by
  induction l generalizing start with
  | nil => simp
  | cons a l ih => simp [ih, Bool.and_assoc]

/- The move-table circuit specializes definitionally to the unrolled circuit
after expanding the fixed 24-entry label list. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem check_eq_all (p : Vec) : check p = (List.finRange 24).all (quickAt p) := by
  rw [← Bool.true_and ((List.finRange 24).all (quickAt p)), ← fold_checks, all_labels]
  rfl

/- It suffices to prove that a cached row returns the certified distance for
each label. Then the explicit array code implements exactly `cellOK`. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem check_eq_cellOK (hval : ∀ p (s : Fin 24), val s.val (row p) = HalTable.distance p s)
    (p : Vec) : check p = cellOK HalTable.distance p := by
  rw [check_eq_all]
  unfold cellOK
  congr 1
  funext s
  exact quickAt_eq hval p s

end OpenMath.A299274.HalQuick

/-! The accelerated row lookup preserves the mathematical candidate at every
integer point and every graph label. The finite tests here concern only the
two representations of the chart normals, ray data and the packed distance formula. -/

namespace OpenMath.A299274.HalQuick

open HalData OpenMath.A299896


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def canonicalAxis (c : Fin 104) (j : Fin 3) : Axis :=
  let i := activeRay c j
  ⟨row12 c j, ray i, length i, 3 + variation i⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem model_eq :
    ∀ c : Fin 104, model c.val = (canonicalAxis c 0, canonicalAxis c 1, canonicalAxis c 2) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem localFold_eq_foldIn (p : Vec) :
    localFold p = foldIn (FastChart.locate p) p := by
  unfold localFold
  rw [model_eq]
  change _ = foldIn (locate p) p
  simp only [step, canonicalAxis, foldIn, Nat.cast_add, Nat.cast_ofNat]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row_value {F : RationalFan (Fin 54) (Fin 104) Vec} (M : ChartModel F)
    (p : Vec) (s : Fin 24) : val s.val (row p) = HalTable.distance p s := by
  unfold row
  rw [localFold_eq_foldIn, ← M.fold_eq_foldIn (FastChart.locates p)]
  generalize hh : fold p = f
  rw [HalTable.distance, hh]
  rcases f with ⟨b,c,t⟩
  change c + (HalTable.anchorCode b >>> 8) +
      ((HalTable.offsets (HalTable.anchorCode b % 256) >>> (3*s.val)) % 8) =
    c + ((HalTable.anchorCode b >>> 8) +
      ((HalTable.offsets (HalTable.anchorCode b % 256) >>> (3*s.val)) % 8))
  rw [Nat.add_assoc]

end OpenMath.A299274.HalQuick

/-! The clipped 54-ray candidate is the actual distance on the infinite
Systre hal graph once the 104 finite, tightly bounded cone checks pass. -/

namespace OpenMath.A299274

open OpenMath.A299896 HalData

private theorem edge_drop (x y : Hal.Vertex) (h : Hal.graph.Adj x y) (i : Fin 54) :
    fan.coord x.2 i - fan.coord y.2 i ≤ variation i := by
  apply rows.edge_drop_le expands sandwiches
  intro c
  change (dot (extRow12 c i) (x.2-y.2) : ℚ)/12 ≤ (variation i : ℚ)
  by_cases hi : ∃ j, activeRay c j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [ext_on, div_le_iff₀ (by norm_num : (0 : ℚ) < 12), mul_comm]
    exact_mod_cast Hal.gradient_table c j _ (Hal.edge_displacement h)
  · push Not at hi
    simp [ext_off c i hi, dot]

private theorem value_eq (s : Hal.Label) (p : Vec) :
    fan.value 2 length (fun t q => HalTable.anchorDist q t) s p = HalTable.distance p s := by
  exact model.value_eq_distance (fun t q => HalTable.anchorDist q t) p s

/- All 24 labels and all integer displacements are covered, including
intersections between cones. -/
theorem metric_of_scan (scan : ∀ c, HalCore.checkCone HalQuick.check c = true) (x : Hal.Vertex) :
    Hal.graph.edist Hal.origin x = HalTable.distance x.2 x.1 := by
  let D := Hal.vertexValue HalTable.distance
  let core : Hal.Vertex → Prop := fun y => fan.coreAt 2 (fun i => variation i) y.2
  have local_of_core (y : Hal.Vertex) (hy : core y) : Hal.localOK HalTable.distance y.2 y.1 = true := by
    have hh := HalCore.core_checked model HalQuick.check scan y.2 hy
    rw [HalQuick.check_eq_cellOK (HalQuick.row_value model)] at hh
    exact List.all_eq_true.mp hh _ (List.mem_finRange y.1)
  have root_core : core Hal.origin := by
    intro i
    change fan.coord 0 i ≤ (2 : ℚ) + (variation i : ℚ)
    rw [fan.coord_zero]
    positivity
  change Hal.graph.edist Hal.origin x = D x
  refine edist_eq_of_bellman_core core (fun y => fan.rank y.2)
    (Hal.zero_of_local (local_of_core _ root_core))
    (fun y hy => Hal.bellmanAt_of_localOK _ y (local_of_core y hy)) ?_ x
  intro y hy
  have h := fan.reduce_outside_coreAt Hal.graph (0 : Hal.Label) 2 2 (by decide) (by decide)
    (fun i => (variation i : ℚ)) (fun _ => Nat.cast_nonneg _) length
    (fun t q => HalTable.anchorDist q t) Hal.periodic edge_drop y hy
  have hp : Hal.origin = ((0 : Hal.Label), (0 : Hal.Cell)) := by decide +kernel
  simpa only [D, Hal.vertexValue, value_eq, hp] using h

end OpenMath.A299274

/-! The original ColeBallard statement follows from the checked histogram
and the individual local distance checks on the 104 hal cones. -/
namespace OpenMath.A299274

theorem source_of_scan (scan : ∀ c, HalCore.checkCone HalQuick.check c = true) :
    OpenMath.A299274.Correspondence.HalGoal :=
  HalHistogram.root_of_ledger HalData.model HalHistogram.ledger_checked (metric_of_scan scan)

end OpenMath.A299274

/-! Closed finite certificates for the 104 cones of the sharpened distance
check. A checked index is data, so Lean elaborates these records in sequence.
Each proof tests all admissible lattice residues and the 24 graph labels. -/

namespace OpenMath.A299274.HalCoreCertificate

abbrev CheckedCone := {c : Fin 104 // HalCore.checkCone HalQuick.check c = true}

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone000 : CheckedCone := ⟨0, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone001 : CheckedCone := ⟨1, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone002 : CheckedCone := ⟨2, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone003 : CheckedCone := ⟨3, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone004 : CheckedCone := ⟨4, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone005 : CheckedCone := ⟨5, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone006 : CheckedCone := ⟨6, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone007 : CheckedCone := ⟨7, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone008 : CheckedCone := ⟨8, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone009 : CheckedCone := ⟨9, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone010 : CheckedCone := ⟨10, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone011 : CheckedCone := ⟨11, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone012 : CheckedCone := ⟨12, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone013 : CheckedCone := ⟨13, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone014 : CheckedCone := ⟨14, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone015 : CheckedCone := ⟨15, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone016 : CheckedCone := ⟨16, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone017 : CheckedCone := ⟨17, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone018 : CheckedCone := ⟨18, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone019 : CheckedCone := ⟨19, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone020 : CheckedCone := ⟨20, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone021 : CheckedCone := ⟨21, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone022 : CheckedCone := ⟨22, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone023 : CheckedCone := ⟨23, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone024 : CheckedCone := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone025 : CheckedCone := ⟨25, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone026 : CheckedCone := ⟨26, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone027 : CheckedCone := ⟨27, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone028 : CheckedCone := ⟨28, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone029 : CheckedCone := ⟨29, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone030 : CheckedCone := ⟨30, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone031 : CheckedCone := ⟨31, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone032 : CheckedCone := ⟨32, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone033 : CheckedCone := ⟨33, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone034 : CheckedCone := ⟨34, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone035 : CheckedCone := ⟨35, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone036 : CheckedCone := ⟨36, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone037 : CheckedCone := ⟨37, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone038 : CheckedCone := ⟨38, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone039 : CheckedCone := ⟨39, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone040 : CheckedCone := ⟨40, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone041 : CheckedCone := ⟨41, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone042 : CheckedCone := ⟨42, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone043 : CheckedCone := ⟨43, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone044 : CheckedCone := ⟨44, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone045 : CheckedCone := ⟨45, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone046 : CheckedCone := ⟨46, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone047 : CheckedCone := ⟨47, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone048 : CheckedCone := ⟨48, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone049 : CheckedCone := ⟨49, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone050 : CheckedCone := ⟨50, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone051 : CheckedCone := ⟨51, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone052 : CheckedCone := ⟨52, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone053 : CheckedCone := ⟨53, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone054 : CheckedCone := ⟨54, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone055 : CheckedCone := ⟨55, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone056 : CheckedCone := ⟨56, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone057 : CheckedCone := ⟨57, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone058 : CheckedCone := ⟨58, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone059 : CheckedCone := ⟨59, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone060 : CheckedCone := ⟨60, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone061 : CheckedCone := ⟨61, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone062 : CheckedCone := ⟨62, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone063 : CheckedCone := ⟨63, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone064 : CheckedCone := ⟨64, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone065 : CheckedCone := ⟨65, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone066 : CheckedCone := ⟨66, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone067 : CheckedCone := ⟨67, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone068 : CheckedCone := ⟨68, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone069 : CheckedCone := ⟨69, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone070 : CheckedCone := ⟨70, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone071 : CheckedCone := ⟨71, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone072 : CheckedCone := ⟨72, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone073 : CheckedCone := ⟨73, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone074 : CheckedCone := ⟨74, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone075 : CheckedCone := ⟨75, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone076 : CheckedCone := ⟨76, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone077 : CheckedCone := ⟨77, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone078 : CheckedCone := ⟨78, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone079 : CheckedCone := ⟨79, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone080 : CheckedCone := ⟨80, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone081 : CheckedCone := ⟨81, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone082 : CheckedCone := ⟨82, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone083 : CheckedCone := ⟨83, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone084 : CheckedCone := ⟨84, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone085 : CheckedCone := ⟨85, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone086 : CheckedCone := ⟨86, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone087 : CheckedCone := ⟨87, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone088 : CheckedCone := ⟨88, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone089 : CheckedCone := ⟨89, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone090 : CheckedCone := ⟨90, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone091 : CheckedCone := ⟨91, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone092 : CheckedCone := ⟨92, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone093 : CheckedCone := ⟨93, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone094 : CheckedCone := ⟨94, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone095 : CheckedCone := ⟨95, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone096 : CheckedCone := ⟨96, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone097 : CheckedCone := ⟨97, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone098 : CheckedCone := ⟨98, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone099 : CheckedCone := ⟨99, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone100 : CheckedCone := ⟨100, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone101 : CheckedCone := ⟨101, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone102 : CheckedCone := ⟨102, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private def cone103 : CheckedCone := ⟨103, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem tight_scan (c : Fin 104) : HalCore.checkCone HalQuick.check c = true := by
  fin_cases c
  · exact cone000.property
  · exact cone001.property
  · exact cone002.property
  · exact cone003.property
  · exact cone004.property
  · exact cone005.property
  · exact cone006.property
  · exact cone007.property
  · exact cone008.property
  · exact cone009.property
  · exact cone010.property
  · exact cone011.property
  · exact cone012.property
  · exact cone013.property
  · exact cone014.property
  · exact cone015.property
  · exact cone016.property
  · exact cone017.property
  · exact cone018.property
  · exact cone019.property
  · exact cone020.property
  · exact cone021.property
  · exact cone022.property
  · exact cone023.property
  · exact cone024.property
  · exact cone025.property
  · exact cone026.property
  · exact cone027.property
  · exact cone028.property
  · exact cone029.property
  · exact cone030.property
  · exact cone031.property
  · exact cone032.property
  · exact cone033.property
  · exact cone034.property
  · exact cone035.property
  · exact cone036.property
  · exact cone037.property
  · exact cone038.property
  · exact cone039.property
  · exact cone040.property
  · exact cone041.property
  · exact cone042.property
  · exact cone043.property
  · exact cone044.property
  · exact cone045.property
  · exact cone046.property
  · exact cone047.property
  · exact cone048.property
  · exact cone049.property
  · exact cone050.property
  · exact cone051.property
  · exact cone052.property
  · exact cone053.property
  · exact cone054.property
  · exact cone055.property
  · exact cone056.property
  · exact cone057.property
  · exact cone058.property
  · exact cone059.property
  · exact cone060.property
  · exact cone061.property
  · exact cone062.property
  · exact cone063.property
  · exact cone064.property
  · exact cone065.property
  · exact cone066.property
  · exact cone067.property
  · exact cone068.property
  · exact cone069.property
  · exact cone070.property
  · exact cone071.property
  · exact cone072.property
  · exact cone073.property
  · exact cone074.property
  · exact cone075.property
  · exact cone076.property
  · exact cone077.property
  · exact cone078.property
  · exact cone079.property
  · exact cone080.property
  · exact cone081.property
  · exact cone082.property
  · exact cone083.property
  · exact cone084.property
  · exact cone085.property
  · exact cone086.property
  · exact cone087.property
  · exact cone088.property
  · exact cone089.property
  · exact cone090.property
  · exact cone091.property
  · exact cone092.property
  · exact cone093.property
  · exact cone094.property
  · exact cone095.property
  · exact cone096.property
  · exact cone097.property
  · exact cone098.property
  · exact cone099.property
  · exact cone100.property
  · exact cone101.property
  · exact cone102.property
  · exact cone103.property

end OpenMath.A299274.HalCoreCertificate

theorem OMA.solution : type_of% @OMA.S_oeis_a299274.main :=
  OpenMath.A299274.source_of_scan OpenMath.A299274.HalCoreCertificate.tight_scan
