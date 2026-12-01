import OMAStatements.S_oeis_a367147

/-! Conditional reduction of the A367147 upper-bound conjecture to the
published Elser dodecagon construction. The geometric existence assertion
is an explicit hypothesis of the final theorem. -/

/- LocalFinite -/
section
namespace OpenMath.A367147
open OMA.S_oeis_a367147

private def normSq (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2
private def form (p : Index) : ℝ :=
  (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * p.2 + (p.2 : ℝ) ^ 2

private lemma blue_norm (p : Index) : normSq (blue p) = form p := by
  simp only [blue, normSq, form]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private lemma red_norm (p : Index) : normSq (red p) = form p := by
  simp only [red, normSq, form]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

private lemma bound_target (u v : ℝ × ℝ) :
    normSq v ≤ 2 * ((u.1-v.1)^2 + (u.2-v.2)^2) + 2 * normSq u := by
  dsimp [normSq]
  nlinarith [sq_nonneg (2 * u.1 - v.1), sq_nonneg (2 * u.2 - v.2)]

private lemma finite_form (K : ℝ) : {p : Index | form p ≤ K}.Finite := by
  obtain ⟨N,hN⟩ := exists_int_gt (2*K+1)
  apply ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset
  intro p hp
  change form p ≤ K at hp
  dsimp [form] at hp
  have sumsq : (p.1:ℝ)^2 + (p.2:ℝ)^2 ≤ 2*K := by
    nlinarith [sq_nonneg ((p.1:ℝ)+(p.2:ℝ))]
  have coords (x y : ℝ) (h : x^2+y^2 ≤ 2*K) :
      -(N:ℝ) ≤ x ∧ x ≤ (N:ℝ) := by
    constructor <;> nlinarith [sq_nonneg (x-1/2), sq_nonneg (x+1/2), sq_nonneg y]
  have hx := coords _ _ sumsq
  have hy := coords _ _ ((add_comm _ _).trans_le sumsq)
  change (-N ≤ p.1 ∧ p.1 ≤ N) ∧ (-N ≤ p.2 ∧ p.2 ≤ N)
  exact_mod_cast And.intro hx hy

/-- A bounded squared-distance neighborhood meets the rotated lattice finitely. -/
theorem finite_row (p : Index) (R : ℝ) : {q : Index | cost p q ≤ R}.Finite := by
  apply (finite_form (2*R+2*normSq (blue p))).subset
  intro q h
  change cost p q ≤ R at h
  change form q ≤ _
  rw [← red_norm]
  exact (bound_target (blue p) (red q)).trans (by unfold cost at h; linarith)

/-- A bounded squared-distance neighborhood meets the unrotated lattice finitely. -/
theorem finite_col (q : Index) (R : ℝ) : {p : Index | cost p q ≤ R}.Finite := by
  apply (finite_form (2*R+2*normSq (red q))).subset
  intro p h
  change cost p q ≤ R at h
  change form p ≤ _
  rw [← blue_norm]
  apply (bound_target (red q) (blue p)).trans
  unfold cost at h
  nlinarith

end OpenMath.A367147
end

/- Matching -/
section
namespace OpenMath.A367147.Matching

/-- A finite list of costs has a positive gap immediately above every budget. -/
private theorem finite_gap {ι : Type*} (s : Finset ι) (cost : ι → ℝ) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i ∈ s, cost i ≤ R+ε → cost i ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ,pos,small,old⟩ := ih
    by_cases h : cost a ≤ R
    · refine ⟨δ,pos,small,?_⟩
      intro i hi hcost
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h
      · exact old i hi hcost
    · let ε := min δ ((cost a-R)/2)
      have ep : 0<ε := lt_min pos (by linarith)
      have ed : ε≤δ := min_le_left _ _
      have ea : ε≤(cost a-R)/2 := min_le_right _ _
      refine ⟨ε,ep,ed.trans small,?_⟩
      intro i hi hcost
      rcases Finset.mem_insert.mp hi with rfl | hi
      · linarith
      · exact old i hi (by linarith)

/-- A left matching at every enlarged budget closes at the limiting budget when
every radius-(R+1) neighborhood is finite. This works for arbitrary index types. -/
theorem injection_at_limit {α β : Type*} (cost : α → β → ℝ) (R : ℝ)
    (localFin : ∀ a, {b : β | cost a b ≤ R+1}.Finite)
    (approxMatch : ∀ ε : ℝ, 0<ε → ∃ f : α → β, Function.Injective f ∧
      ∀ a, cost a (f a) ≤ R+ε) :
    ∃ f : α → β, Function.Injective f ∧ ∀ a, cost a (f a) ≤ R := by
  classical
  let ball (a : α) : Finset β := (localFin a).toFinset
  let nbr (a : α) : Finset β := (ball a).filter (fun b => cost a b ≤ R)
  have mem_ball (a : α) (b : β) : b∈ball a ↔ cost a b ≤ R+1 := Set.Finite.mem_toFinset _
  have hHall (s : Finset α) : s.card ≤ (s.biUnion nbr).card := by
    let edges : Finset (α×β) := s.biUnion (fun a => (ball a).image (Prod.mk a))
    obtain ⟨ε,pos,small,gap⟩ := finite_gap edges (fun e => cost e.1 e.2) R
    obtain ⟨f,inj,good⟩ := approxMatch ε pos
    apply Finset.card_le_card_of_injOn f _ inj.injOn
    intro a ha
    have inBall := (mem_ball a (f a)).2 <| (good a).trans (by linarith)
    have inEdges : (a,f a) ∈ edges := Finset.mem_biUnion.mpr
      ⟨a,ha,Finset.mem_image.mpr ⟨f a,inBall,rfl⟩⟩
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨inBall,gap _ inEdges (good a)⟩⟩
  obtain ⟨f,inj,good⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hHall
  exact ⟨f,inj,fun a => (Finset.mem_filter.mp (good a)).2⟩

/-- Arbitrarily small enlargements of a bipartite matching budget can be removed.
The two finiteness assumptions hold, for example, for locally finite point sets
in Euclidean space with their distance as the edge cost. -/
theorem bijection_at_limit {α β : Type*} (cost : α → β → ℝ) (R : ℝ)
    (rows : ∀ a, {b : β | cost a b ≤ R+1}.Finite)
    (cols : ∀ b, {a : α | cost a b ≤ R+1}.Finite)
    (approxMatch : ∀ ε : ℝ, 0<ε → ∃ e : α ≃ β, ∀ a, cost a (e a) ≤ R+ε) :
    ∃ e : α ≃ β, ∀ a, cost a (e a) ≤ R := by
  obtain ⟨f,hf,cf⟩ := injection_at_limit cost R rows <| by
    intro ε he
    obtain ⟨e,good⟩ := approxMatch ε he
    exact ⟨e,e.injective,good⟩
  obtain ⟨g,hg,cg⟩ := injection_at_limit (fun b a => cost a b) R cols <| by
    intro ε he
    obtain ⟨e,good⟩ := approxMatch ε he
    exact ⟨e.symm,e.symm.injective,fun b => by simpa using good (e.symm b)⟩
  obtain ⟨h,bh,ch⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg
    (fun a b => cost a b ≤ R) cf cg
  exact ⟨Equiv.ofBijective h bh,ch⟩

end OpenMath.A367147.Matching
end

/- CommonDomain -/
section
namespace OpenMath.A367147.CommonDomain

variable {E α β : Type*} [NormedAddCommGroup E] [BaireSpace E]
  [AddGroup α] [Countable α] [AddGroup β] [Countable β]

/-- Closed tiles may meet on their boundaries. Their translates cover every point
and at most one translate can contain a point of its interior. -/
structure Tiles {ι : Type*} (points : ι → E) (F : Set E) : Prop where
  cover : ∀ x : E, ∃ i, x - points i ∈ F
  unique_interior : ∀ (x : E) (i j : ι), x-points i ∈ interior F →
    x-points j ∈ interior F → i=j

omit [AddGroup α] [AddGroup β] in
private theorem avoids_boundaries (r : α → E) (b : β → E) {F : Set E}
    (closed : IsClosed F) {ε : ℝ} (pos : 0<ε) :
    ∃ t : E, ‖t‖<ε ∧ ∀ a j, t+(r a-b j) ∉ frontier F := by
  let U (i : α×β) : Set E := (fun t => t+(r i.1-b i.2)) ⁻¹' (frontier F)ᶜ
  have den : Dense (frontier F)ᶜ := by
    rw [dense_iff_closure_eq,closure_compl,interior_frontier closed,Set.compl_empty]
  have hd : Dense (⋂ i, U i) := dense_iInter_of_isOpen
    (fun i => isClosed_frontier.isOpen_compl.preimage (continuous_id.add_const _))
    (fun i => den.preimage (isOpenMap_add_right _))
  obtain ⟨t,good,near⟩ := hd.exists_dist_lt 0 pos
  exact ⟨t,by simpa using near,fun a j => Set.mem_iInter.mp good (a,j)⟩

/-- Generic tiny translations of one common closed fundamental domain give an
actual bijection. No notion of measure or null boundary is needed. -/
theorem approximate (r : α →+ E) (b : β →+ E) (F : Set E) (R : ℝ)
    (closed : IsClosed F) (rb : ∀ x∈F, ‖x‖≤R) (red : Tiles r F) (blue : Tiles b F)
    (ε : ℝ) (pos : 0<ε) : ∃ e : α≃β, ∀ a, ‖r a-b (e a)‖ ≤ R+ε := by
  classical
  obtain ⟨t,near,avoids⟩ := avoids_boundaries r b closed pos
  let z (a : α) (j : β) := t+(r a-b j)
  have inside {a : α} {j : β} (h : z a j ∈ F) : z a j ∈ interior F := by
    by_contra hn
    exact avoids a j ⟨subset_closure h,hn⟩
  have row (a : α) (j : β) : z a j = (t+r a)-b j := by dsimp [z]; abel
  have col (a : α) (j : β) : z a j = (t-b j)-r (-a) := by dsimp [z]; rw [map_neg]; abel
  have rows (a : α) : ∃! j : β, z a j ∈ interior F := by
    obtain ⟨j,h⟩ := blue.cover (t+r a)
    have hj : z a j ∈ interior F := inside (by simpa only [row] using h)
    exact ⟨j,hj,fun j' h' => blue.unique_interior (t+r a) j' j
      (by simpa only [row] using h') (by simpa only [row] using hj)⟩
  have cols (j : β) : ∃! a : α, z a j ∈ interior F := by
    obtain ⟨a,h⟩ := red.cover (t-b j)
    have ha : z (-a) j ∈ interior F := inside (by simpa only [col,neg_neg] using h)
    refine ⟨-a,ha,fun a' h' => neg_injective ?_⟩
    exact red.unique_interior (t-b j) (-a') (- -a)
      (by simpa only [col] using h') (by simpa only [col] using ha)
  choose f hf onlyF using rows
  have inj : Function.Injective f := by
    intro a a' e
    exact (cols (f a')).unique (e ▸ hf a) (hf a')
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨a,ha,_⟩ := cols j
    exact ⟨a,(onlyF a j ha).symm⟩
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩,?_⟩
  intro a
  change ‖r a-b (f a)‖ ≤ R+ε
  have hr := rb _ (interior_subset (hf a))
  have eq : r a-b (f a) = z a (f a)-t := by dsimp [z]; abel
  calc ‖r a-b (f a)‖ = ‖z a (f a)-t‖ := congrArg norm eq
       _ ≤ ‖z a (f a)‖+‖t‖ := norm_sub_le _ _
       _ ≤ R+ε := by linarith

/-- A common closed domain, tiled by both additive point sets, lying in the
closed R-ball yields an exact displacement-R perfect matching. -/
theorem exact_bijection (r : α →+ E) (b : β →+ E) (F : Set E) (R : ℝ)
    (closed : IsClosed F) (bound : ∀ x∈F, ‖x‖≤R) (red : Tiles r F) (blue : Tiles b F)
    (rows : ∀ a, {j : β | ‖r a-b j‖ ≤ R+1}.Finite)
    (cols : ∀ j, {a : α | ‖r a-b j‖ ≤ R+1}.Finite) :
    ∃ e : α≃β, ∀ a, ‖r a-b (e a)‖ ≤ R :=
  Matching.bijection_at_limit (fun a j => ‖r a-b j‖) R rows cols
    (approximate r b F R closed bound red blue)

end OpenMath.A367147.CommonDomain
end

/- LatticeDomain -/
section
namespace OpenMath.A367147.LatticeDomain
open OMA.S_oeis_a367147

noncomputable def blueMap : Index →+ ℂ where
  toFun p := ⟨(blue p).1, (blue p).2⟩
  map_zero' := by apply Complex.ext <;> simp [blue]
  map_add' p q := by apply Complex.ext <;> simp [blue] <;> ring

noncomputable def redMap : Index →+ ℂ where
  toFun p := ⟨(red p).1, (red p).2⟩
  map_zero' := by apply Complex.ext <;> simp [red]
  map_add' p q := by apply Complex.ext <;> simp [red] <;> ring

noncomputable def phase : ℂ := ⟨Real.sqrt 3/2,1/2⟩

theorem red_eq_phase (p : Index) : redMap p = phase * blueMap p := by
  apply Complex.ext <;> simp [phase,blueMap,redMap,red,blue,Complex.mul_im,Complex.mul_re] <;>
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    congrArg (fun x : ℝ => x * (p.2 : ℝ)) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

theorem phase_norm : ‖phase‖ = 1 := by
  have e := Complex.sq_norm phase
  change ‖phase‖^2 = Real.sqrt 3/2*(Real.sqrt 3/2) + 1/2*(1/2) at e
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), norm_nonneg phase]

theorem cost_norm (p q : Index) : cost p q = ‖blueMap p - redMap q‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [cost,blueMap,redMap,pow_two]

theorem matching_of_domain (F : Set ℂ) (hc : IsClosed F)
    (hb : ∀ z ∈ F, ‖z‖ ≤ Real.sqrt 2/2)
    (one : CommonDomain.Tiles blueMap F) (two : CommonDomain.Tiles redMap F) :
    ∃ f : Index ≃ Index, ∀ p, cost p (f p) ≤ (1:ℝ)/2 := by
  let R := Real.sqrt 2 / 2
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have near {p q} (h : ‖blueMap p-redMap q‖ ≤ R+1) : cost p q ≤ (R+1)^2 := by
    rw [cost_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  obtain ⟨f,hf⟩ := CommonDomain.exact_bijection blueMap redMap F R hc hb one two
    (fun p => (finite_row p ((R+1)^2)).subset (fun _ h => near h))
    (fun q => (finite_col q ((R+1)^2)).subset (fun _ h => near h))
  refine ⟨f, fun p => ?_⟩
  rw [cost_norm]
  have e := pow_le_pow_left₀ (norm_nonneg _) (hf p) 2
  dsimp [R] at e
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end OpenMath.A367147.LatticeDomain
end

/- RotatedTile -/
section
namespace OpenMath.A367147.RotatedTile
open CommonDomain

/-- Multiplication by a nonzero complex number preserves any invariant tile's
interior, since it is a homeomorphism of the plane. -/
theorem mem_interior_iff {u : ℂ} (hu : u ≠ 0) {F : Set ℂ}
    (invariant : ∀ z : ℂ, u*z ∈ F ↔ z ∈ F) (z : ℂ) :
    u*z ∈ interior F ↔ z ∈ interior F := by
  let e := Homeomorph.mulLeft₀ u hu
  have fixed : e ⁻¹' F = F := Set.ext invariant
  change z ∈ e ⁻¹' interior F ↔ z ∈ interior F
  rw [e.preimage_interior, fixed]

/-- Rotating the centers of a tiling preserves coverage and uniqueness in the
interiors whenever the same rotation fixes the prototile. -/
theorem tiles {ι : Type*} (blue red : ι → ℂ) (u : ℂ) (hu : u ≠ 0)
    (rot : ∀ i, red i = u * blue i) (F : Set ℂ)
    (invariant : ∀ z : ℂ, u*z ∈ F ↔ z ∈ F) (blueTiles : Tiles blue F) :
    Tiles red F := by
  let e := Homeomorph.mulLeft₀ u hu
  have shift (y : ℂ) (i : ι) : u * (y - blue i) = u*y - red i := by
    rw [mul_sub, rot]
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨i, hi⟩ := blueTiles.cover y
    exact ⟨i, shift y i ▸ (invariant _).2 hi⟩
  · intro x i j hi hj
    obtain ⟨y, rfl⟩ := e.surjective x
    exact blueTiles.unique_interior y i j
      ((mem_interior_iff hu invariant _).1 ((shift y i).symm ▸ hi))
      ((mem_interior_iff hu invariant _).1 ((shift y j).symm ▸ hj))

open LatticeDomain

/-- The twelvefold-symmetric tile for the blue lattice also tiles by the red lattice. -/
theorem red_tiles (F : Set ℂ) (invariant : ∀ z : ℂ, phase*z ∈ F ↔ z ∈ F)
    (blueTiles : Tiles blueMap F) : Tiles redMap F := by
  have hu : phase ≠ 0 := by
    intro h
    simpa [h] using phase_norm
  exact tiles blueMap redMap phase hu red_eq_phase F invariant blueTiles

end OpenMath.A367147.RotatedTile
end

/- Radius -/
section
/-!
# Circumradius of a tree of regular dodecagons

In Proposition 2.4 of Damasco, Frettlöh and Loquias, the initial dodecagons
are inscribed in the hexagon cells of a unit triangular lattice. Subsequent
dodecagons are centered at vertices of the preceding generation. The
construction and its fundamental-domain property are inputs from that paper.
This file proves the bound on the radius of the closure of such a tree.
See https://arxiv.org/abs/1305.1798 and its Figure 10.
-/

namespace OpenMath.A367147.Radius
open Real Metric

noncomputable section

abbrev angle : ℝ := Real.pi / 12

private theorem sin_angle_pos : 0 < sin angle := by
  apply sin_pos_of_pos_of_lt_pi <;> unfold angle <;> linarith [pi_pos]

private theorem cos_angle_pos : 0 < cos angle := by
  apply cos_pos_of_mem_Ioo
  constructor <;> unfold angle <;> linarith [pi_pos]

/-- The cosine addition formula at 15 and 45 degrees gives the exact radius constant. -/
theorem radius_identity : (cos angle-sin angle) * Real.sqrt 2 = 1 := by
  have h := Real.cos_add angle (Real.pi/4)
  rw [show angle + Real.pi/4 = Real.pi/3 by unfold angle; ring,
    cos_pi_div_three,cos_pi_div_four,sin_pi_div_four] at h
  linarith

private theorem denominator_pos : 0 < cos angle-sin angle := by
  have h := radius_identity
  have hroot : 0 < Real.sqrt 2 := by positivity
  by_contra! hn
  have := mul_nonpos_of_nonpos_of_nonneg hn hroot.le
  linarith

/-- The remaining boundary term pays for the next layer. -/
theorem radius_budget {R : ℕ → ℝ} (initial : 2*R 0*cos angle ≤ 1)
    (children : ∀ n, 2*R (n+1)*cos angle ≤ 2*R n*sin angle) (n : ℕ) :
    2*(cos angle-sin angle)*(∑ i ∈ Finset.range (n+1), R i) + 2*R n*sin angle ≤ 1 := by
  induction n with
  | zero => simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using
      (show 2*(cos angle-sin angle)*R 0 + 2*R 0*sin angle ≤ 1 by linarith)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [children n]

/-- Every finite sum of circumradii is at most the radius of the disk. -/
theorem sum_range_le {R : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ R n) (initial : 2*R 0*cos angle ≤ 1)
    (children : ∀ n, 2*R (n+1)*cos angle ≤ 2*R n*sin angle) (n : ℕ) :
    (∑ i ∈ Finset.range n, R i) ≤ Real.sqrt 2/2 := by
  cases n with
  | zero => simp only [Finset.sum_range_zero]; positivity
  | succ n =>
    have h := radius_budget initial children n
    have tail : 0 ≤ 2*R n*sin angle := mul_nonneg (by linarith [nonneg n]) sin_angle_pos.le
    apply le_of_mul_le_mul_left (a := 2*(cos angle-sin angle)) _ (by linarith [denominator_pos])
    linarith [radius_identity]

theorem series_bound {R : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ R n) (initial : 2*R 0*cos angle ≤ 1)
    (children : ∀ n, 2*R (n+1)*cos angle ≤ 2*R n*sin angle) :
    Summable R ∧ (∑' n, R n) ≤ Real.sqrt 2/2 := by
  have h := sum_range_le nonneg initial children
  exact ⟨summable_of_sum_range_le nonneg h,Real.tsum_le_of_sum_range_le nonneg h⟩

/-- Radius bounds on all finite generations also hold on their closure. -/
theorem closure_subset {E : Type*} [PseudoMetricSpace E] (o : E)
    (pieces : ℕ → Set E) {R : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ R n)
    (initial : 2*R 0*cos angle ≤ 1)
    (children : ∀ n, 2*R (n+1)*cos angle ≤ 2*R n*sin angle)
    (reach : ∀ n, ∀ x ∈ pieces n, dist x o ≤ ∑ i ∈ Finset.range (n+1), R i) :
    closure (⋃ n, pieces n) ⊆ closedBall o (Real.sqrt 2/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  exact (reach n x hn).trans (sum_range_le nonneg initial children (n+1))

/-- Finite reach follows by taking one center-to-vertex step per ancestor,
and one circumradius from the last center to the point of interest. -/
theorem reach_of_tree {E : Type*} [PseudoMetricSpace E] (o : E)
    (centers pieces : ℕ → Set E) (R : ℕ → ℝ)
    (start : ∀ c ∈ centers 0, c=o)
    (parent : ∀ n, ∀ c ∈ centers (n+1), ∃ p ∈ centers n, dist c p ≤ R n)
    (cover : ∀ n, ∀ x ∈ pieces n, ∃ c ∈ centers n, dist x c ≤ R n) :
    ∀ n, ∀ x ∈ pieces n, dist x o ≤ ∑ i ∈ Finset.range (n+1), R i := by
  have path : ∀ n, ∀ c ∈ centers n, dist c o ≤ ∑ i ∈ Finset.range n, R i := by
    intro n
    induction n with
    | zero =>
      intro c hc
      simp [start c hc]
    | succ n ih =>
      intro c hc
      obtain ⟨p,hp,hstep⟩ := parent n c hc
      rw [Finset.sum_range_succ]
      linarith [dist_triangle c p o, ih p hp]
  intro n x hx
  obtain ⟨c,hc,hstep⟩ := cover n x hx
  rw [Finset.sum_range_succ]
  linarith [dist_triangle x c o,path n c hc]

/-- Disjoint inscribed open balls bound the common inradius by half the
distance between their centers. The zero-radius case is included. -/
theorem two_inballs {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (r : ℝ) (dis : Disjoint (ball x r) (ball y r)) : 2*r ≤ dist x y := by
  by_cases hp : 0 < r
  · have := (disjoint_ball_ball_iff hp hp).mp dis
    linarith
  · linarith [dist_nonneg (x:=x) (y:=y)]

/-- The first packing has neighboring centers one lattice unit apart. -/
theorem initial_of_packing {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (r : ℝ) (unit : dist x y = 1)
    (dis : Disjoint (ball x (r*cos angle)) (ball y (r*cos angle))) : 2*r*cos angle ≤ 1 := by
  have h := two_inballs _ _ _ dis
  rw [unit] at h
  linarith

/-- A regular dodecagon given by its twelve supporting half-planes. Its
vertices have arguments phase + kπ/6 relative to the center. The outward
normal to the next edge bisects two successive vertex directions. -/
def dodecagon (center : ℂ) (R phase : ℝ) : Set ℂ :=
  {z | ∀ j : Fin 12,
    ((z-center)*Complex.exp (((-(phase+(2*(j.val:ℝ)+1)*angle):ℝ):ℂ)*Complex.I)).re ≤
      R*cos angle}

/-- Orthogonal projection onto each unit outward normal is at most the norm.
Thus every open inball lies inside the polygon's topological interior. -/
theorem inball_subset_interior (center : ℂ) (R phase : ℝ) :
    ball center (R*cos angle) ⊆ interior (dodecagon center R phase) := by
  apply interior_maximal _ isOpen_ball
  intro z hz j
  have hb : ‖z-center‖ < R*cos angle := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
  refine le_trans (Complex.re_le_norm _) ?_
  simpa only [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one] using hb.le

theorem disjoint_inballs {a b : ℂ} {R φ ψ : ℝ}
    (packing : Disjoint (interior (dodecagon a R φ)) (interior (dodecagon b R ψ))) :
    Disjoint (ball a (R*cos angle)) (ball b (R*cos angle)) :=
  packing.mono (inball_subset_interior a R φ) (inball_subset_interior b R ψ)

/-- The distance between consecutive vertices of a regular dodecagon of
circumradius R, allowing any phase and any translation. -/
theorem adjacent_chord (a z : ℂ) (R : ℝ) (hz : ‖z‖ = R) :
    dist (a + z * Complex.exp (Complex.I * ((Real.pi/6:ℝ):ℂ))) (a + z) =
      2*R*sin angle := by
  rw [dist_eq_norm,show a + z * Complex.exp (Complex.I * ((Real.pi/6:ℝ):ℂ)) - (a+z)
    = z*(Complex.exp (Complex.I * ((Real.pi/6:ℝ):ℂ))-1) by ring,norm_mul,hz,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rw [show (Real.pi/6)/2 = angle by unfold angle; ring,abs_of_nonneg (by linarith [sin_angle_pos])]
  ring

theorem children_of_packing (a z : ℂ) (R r : ℝ) (hz : ‖z‖ = R)
    (dis : Disjoint (ball (a+z*Complex.exp (Complex.I*((Real.pi/6:ℝ):ℂ))) (r*cos angle))
      (ball (a+z) (r*cos angle))) : 2*r*cos angle ≤ 2*R*sin angle := by
  have h := two_inballs _ _ _ dis
  rw [adjacent_chord a z R hz] at h
  linarith

theorem children_of_disjoint_dodecagons (a z : ℂ) (R r φ ψ : ℝ) (hz : ‖z‖ = R)
    (packing : Disjoint
      (interior (dodecagon (a+z*Complex.exp (Complex.I*((Real.pi/6:ℝ):ℂ))) r φ))
      (interior (dodecagon (a+z) r ψ))) : 2*r*cos angle ≤ 2*R*sin angle :=
  children_of_packing a z R r hz (disjoint_inballs packing)

/-- The per-generation ratio supplied by disjoint child inballs. -/
theorem geometric_majorant {R : ℕ → ℝ}
    (children : ∀ n, 2*R (n+1)*cos angle ≤ 2*R n*sin angle) (n : ℕ) :
    R n ≤ R 0 * (Real.tan angle)^n := by
  have qt : 0 ≤ tan angle := by rw [Real.tan_eq_sin_div_cos]; exact div_nonneg sin_angle_pos.le cos_angle_pos.le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih qt)
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc,le_div_iff₀ cos_angle_pos]
    linarith [children n]

end
end OpenMath.A367147.Radius
end

/- FromElser -/
section
namespace OpenMath.A367147.FromElser
open OMA.S_oeis_a367147
open LatticeDomain Metric

/-- Geometric data supplied by the dodecagon construction in Proposition 2.4
of Damasco, Frettlöh and Loquias. No matching or target radius occurs here.
The two local packing conditions ask for just one neighboring pair per
generation; the paper has the packing of all congruent dodecagons. -/
structure Construction where
  tile : Set ℂ
  closed : IsClosed tile
  tiles : CommonDomain.Tiles blueMap tile
  invariant : ∀ z : ℂ, phase*z ∈ tile ↔ z ∈ tile
  centers : ℕ → Set ℂ
  pieces : ℕ → Set ℂ
  radius : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ radius n
  limit : tile ⊆ closure (⋃ n, pieces n)
  start : ∀ c ∈ centers 0, c=0
  parent : ∀ n, ∀ c ∈ centers (n+1), ∃ p ∈ centers n, dist c p ≤ radius n
  cover : ∀ n, ∀ x ∈ pieces n, ∃ c ∈ centers n, dist x c ≤ radius n
  first_packing : ∃ (x y : ℂ) (φ ψ : ℝ), dist x y = 1 ∧
    Disjoint (interior (Radius.dodecagon x (radius 0) φ))
      (interior (Radius.dodecagon y (radius 0) ψ))
  child_packing : ∀ n, ∃ (a z : ℂ) (φ ψ : ℝ), ‖z‖ = radius n ∧
    Disjoint (interior (Radius.dodecagon
      (a+z*Complex.exp (Complex.I*((Real.pi/6:ℝ):ℂ))) (radius (n+1)) φ))
      (interior (Radius.dodecagon (a+z) (radius (n+1)) ψ))

/-- A conditional formal proof of exactly the proposed corrected statement.
The sole external mathematical input is the existence of the construction. -/
theorem matching (input : Nonempty Construction) : type_of% @OMA.S_oeis_a367147.main := by
  obtain ⟨D⟩ := input
  obtain ⟨x,y,φ,ψ,unit,pair⟩ := D.first_packing
  have initial := Radius.initial_of_packing x y (D.radius 0) unit (Radius.disjoint_inballs pair)
  have children : ∀ n, 2*D.radius (n+1)*Real.cos Radius.angle ≤
      2*D.radius n*Real.sin Radius.angle := by
    intro n
    obtain ⟨a,z,φ,ψ,hz,dis⟩ := D.child_packing n
    exact Radius.children_of_disjoint_dodecagons a z _ _ φ ψ hz dis
  have bound := Radius.closure_subset (0 : ℂ) D.pieces D.nonneg initial children
    (Radius.reach_of_tree 0 D.centers D.pieces D.radius D.start D.parent D.cover)
  apply matching_of_domain D.tile D.closed _ D.tiles (RotatedTile.red_tiles _ D.invariant D.tiles)
  intro z hz
  simpa only [mem_closedBall,dist_zero_right] using bound (D.limit hz)

end OpenMath.A367147.FromElser
end

namespace OpenMath.A367147

theorem conditional_matching (h : Nonempty FromElser.Construction) :
    type_of% @_root_.OMA.S_oeis_a367147.main :=
  FromElser.matching h

example (h : Nonempty FromElser.Construction) :
    ∃ f : OMA.S_oeis_a367147.Index ≃ OMA.S_oeis_a367147.Index,
      ∀ p, OMA.S_oeis_a367147.cost p (f p) ≤ (1 : ℝ) / 2 :=
  conditional_matching h

#print axioms conditional_matching
end OpenMath.A367147
