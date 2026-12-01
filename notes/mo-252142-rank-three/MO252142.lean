import Mathlib

/-!
# Hamming weights of special vectors in ranks at most three

For an integer lattice in the coordinate-sum-zero hyperplane, a witness for x
is a vector y such that every coordinate pair (xᵢ,yᵢ) lies on one of the rays
(1,0), (0,1), and (-1,-1). The theorem `SpecialLattice.lattice_bound`
gives a bound of 128 on the number of distinct weights, uniformly in the
ambient dimension. The proof first encodes zero sets by three four-way
choices and one bit in the real span.

Original question: https://mathoverflow.net/questions/252142
-/

namespace SpecialLattice

def Allowed (x y : ℝ) : Prop :=
  (0 ≤ x ∧ y = 0) ∨ (x = 0 ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y = x)

private lemma mid_incompatible {a b c d x y r : ℝ} (h₁ : a < 0) (h₂ : 0 < b)
    (hx : Allowed a c) (hy : Allowed b d) (hm : Allowed x y)
    (_hr₁ : 0 < r) (hr₂ : r < 1)
    (fx : x = (1-r)*a+r*b) (fy : y = (1-r)*c+r*d) (hz : x = 0) : False := by
  have hc : c = a := by rcases hx with h | h | h <;> grind
  have hd : d = 0 := by rcases hy with h | h | h <;> grind
  have hneg : y < 0 := by rw [fy, hc, hd]; nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hr₂) h₁]
  rcases hm with h | h | h <;> grind

theorem interior_zero_forces_const {a b c d l m r : ℝ}
    (hl : l < m) (hr : m < r)
    (hL : Allowed (a+b*l) (c+d*l)) (hM : Allowed (a+b*m) (c+d*m))
    (hR : Allowed (a+b*r) (c+d*r)) (hm : a+b*m=0) : b=0 := by
  let t := (m-l)/(r-l)
  have ht : 0 < t := div_pos (sub_pos.mpr hl) (sub_pos.mpr (hl.trans hr))
  have ht' : t < 1 := by
    dsimp [t]; rw [div_lt_one (sub_pos.mpr (hl.trans hr))]; linarith
  have mix (A B : ℝ) : A+B*m=(1-t)*(A+B*l)+t*(A+B*r) := by
    dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr (hl.trans hr))]; ring
  rcases lt_trichotomy b 0 with hb|hb|hb
  · exfalso
    apply mid_incompatible (a := a+b*r) (b := a+b*l) (r := 1-t)
        (x := a+b*m) (y := c+d*m) (c := c+d*r) (d := c+d*l)
    · nlinarith [mul_neg_of_neg_of_pos hb (sub_pos.mpr hr)]
    · nlinarith [mul_neg_of_neg_of_pos hb (sub_pos.mpr hl)]
    · exact hR
    · exact hL
    · exact hM
    · linarith
    · linarith
    · linarith [mix a b]
    · linarith [mix c d]
    · exact hm
  · exact hb
  · exfalso
    apply mid_incompatible (a := a+b*l) (b := a+b*r) (r := t)
        (x := a+b*m) (y := c+d*m) (c := c+d*l) (d := c+d*r)
    · nlinarith [mul_pos hb (sub_pos.mpr hl)]
    · nlinarith [mul_pos hb (sub_pos.mpr hr)]
    · exact hL
    · exact hR
    · exact hM
    · exact ht
    · exact ht'
    · exact mix a b
    · exact mix c d
    · exact hm

def zeroPatterns {ι : Type*} (I : Set ι) (t : ι → ℝ) : Fin 4 → Set ι
  | 0 => ∅
  | 1 => I
  | 2 => {i | i ∈ I ∧ ∀ j ∈ I, t i ≤ t j}
  | 3 => {i | i ∈ I ∧ ∀ j ∈ I, t j ≤ t i}

theorem four_patterns {ι : Type*} (I : Set ι) (t : ι → ℝ) {a b c d : ℝ}
    (hs : ∀ i ∈ I, Allowed (a+b*t i) (c+d*t i)) :
    ∃ k : Fin 4, {i | i ∈ I ∧ a+b*t i=0} = zeroPatterns I t k := by
  classical
  by_cases hzero : ∃ i ∈ I, a+b*t i=0
  · obtain ⟨z,hz,hz₀⟩ := hzero
    by_cases hb : b = 0
    · refine ⟨1, ?_⟩
      have ha : a = 0 := by simpa [hb] using hz₀
      ext i
      simp [zeroPatterns, hb, ha]
    have h_unique (i : ι) : a+b*t i=0 ↔ t i=t z := by
      constructor
      · intro h
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show b*(t i-t z)=0 by linarith)).resolve_left hb
      · intro h; simpa [h] using hz₀
    by_cases hmin : ∀ j ∈ I, t z ≤ t j
    · refine ⟨2, ?_⟩
      ext i
      change (i ∈ I ∧ a+b*t i=0) ↔ i ∈ I ∧ ∀ j ∈ I, t i ≤ t j
      constructor
      · rintro ⟨hi,h⟩; exact ⟨hi, (h_unique i).mp h ▸ hmin⟩
      · rintro ⟨hi,h⟩; exact ⟨hi, (h_unique i).mpr (le_antisymm (h z hz) (hmin i hi))⟩
    · have hmax : ∀ j ∈ I, t j ≤ t z := by
        push Not at hmin
        obtain ⟨l,hl,hlt⟩ := hmin
        intro r hr
        by_contra! hrt
        exact hb (interior_zero_forces_const hlt hrt (hs l hl) (hs z hz) (hs r hr) hz₀)
      refine ⟨3, ?_⟩
      ext i
      change (i ∈ I ∧ a+b*t i=0) ↔ i ∈ I ∧ ∀ j ∈ I, t j ≤ t i
      constructor
      · rintro ⟨hi,h⟩; exact ⟨hi, (h_unique i).mp h ▸ hmax⟩
      · rintro ⟨hi,h⟩; exact ⟨hi, (h_unique i).mpr (le_antisymm (hmax i hi) (h z hz))⟩
  · refine ⟨0, ?_⟩
    ext i
    change (i ∈ I ∧ a+b*t i=0) ↔ False
    exact iff_false_intro (fun h => hzero ⟨i,h.1,h.2⟩)

lemma allowed_pos_mul_iff {g x y : ℝ} (hg : 0 < g) :
    Allowed (g*x) (g*y) ↔ Allowed x y := by
  have hn : g*x ≤ 0 ↔ x ≤ 0 := by
    constructor
    · intro h
      by_contra! hp
      exact (not_lt.mpr h) (mul_pos hg hp)
    · exact mul_nonpos_of_nonneg_of_nonpos hg.le
  simp [Allowed, mul_nonneg_iff_of_pos_left hg, hn, hg.ne', mul_eq_zero]

def combination {ι : Type*} (u v w : ι → ℝ) (a b c : ℝ) (i : ι) : ℝ :=
  a*u i + b*v i + c*w i

theorem block_patterns {ι : Type*} {u v w g : ι → ℝ} {I : Set ι}
    {p q a b c d e f : ℝ}
    (hcoord : ∀ i ∈ I, 0 < g i ∧ u i = g i*p ∧ v i = g i*q)
    (hA : ∀ i ∈ I, Allowed (combination u v w a b c i) (combination u v w d e f i)) :
    ∃ k : Fin 4, {i | i ∈ I ∧ combination u v w a b c i = 0}
      = zeroPatterns I (fun i => w i / g i) k := by
  have form (a b c : ℝ) (i : ι) (hi : i ∈ I) :
      combination u v w a b c i = g i * ((a*p+b*q) + c * (w i/g i)) := by
    obtain ⟨hg,hu,hv⟩ := hcoord i hi
    rw [combination, hu, hv]; field_simp [hg.ne']
  have hA' (i : ι) (hi : i ∈ I) :
      Allowed ((a*p+b*q)+c*(w i/g i)) ((d*p+e*q)+f*(w i/g i)) := by
    apply (allowed_pos_mul_iff (hcoord i hi).1).mp
    simpa only [← form a b c i hi, ← form d e f i hi] using hA i hi
  obtain ⟨k,hk⟩ := four_patterns I (fun i => w i/g i) hA'
  refine ⟨k, ?_⟩
  rw [← hk]
  ext i
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro hi
  rw [form a b c i hi]
  simp [(hcoord i hi).1.ne']

abbrev Code := Fin 4 × Fin 4 × Fin 4 × Bool

def family {ι : Type*} (u v w : ι → ℝ) (k : Code) : Set ι :=
  zeroPatterns {i | 0 < u i} (fun i => w i / u i) k.1 ∪
  zeroPatterns {i | 0 < v i} (fun i => w i / v i) k.2.1 ∪
  zeroPatterns {i | u i < 0} (fun i => w i / (-u i)) k.2.2.1 ∪
  {i | u i = 0 ∧ v i = 0 ∧ (k.2.2.2 = true ∨ w i = 0)}

theorem zero_sets_encoded {ι : Type*} {u v w : ι → ℝ} (hUV : ∀ i, Allowed (u i) (v i))
    {a b c d e f : ℝ}
    (hXY : ∀ i, Allowed (combination u v w a b c i) (combination u v w d e f i)) :
    ∃ k : Code, {i | combination u v w a b c i = 0} = family u v w k := by
  classical
  have h₀ (i : ι) (hi : 0 < u i) : 0 < u i ∧ u i = u i*1 ∧ v i = u i*0 := by
    have h := hUV i
    rcases h with h | h | h <;> grind
  have h₁ (i : ι) (hi : 0 < v i) : 0 < v i ∧ u i = v i*0 ∧ v i = v i*1 := by
    have h := hUV i
    rcases h with h | h | h <;> grind
  have h₂ (i : ι) (hi : u i < 0) : 0 < -u i ∧ u i = (-u i)*(-1) ∧ v i = (-u i)*(-1) := by
    have h := hUV i
    rcases h with h | h | h <;> grind
  obtain ⟨k₀,hk₀⟩ := block_patterns (I:={i | 0 < u i}) h₀ (fun i _ => hXY i)
  obtain ⟨k₁,hk₁⟩ := block_patterns (I:={i | 0 < v i}) h₁ (fun i _ => hXY i)
  obtain ⟨k₂,hk₂⟩ := block_patterns (I:={i | u i < 0}) h₂ (fun i _ => hXY i)
  refine ⟨(k₀,k₁,k₂,decide (c=0)), ?_⟩
  unfold family
  simp only [← hk₀, ← hk₁, ← hk₂]
  ext i
  simp only [Set.mem_union, Set.mem_ofPred_eq, decide_eq_true_eq]
  have hc (hu : u i = 0) (hv : v i = 0) : combination u v w a b c i = 0 ↔ c = 0 ∨ w i = 0 := by
    simp [combination, hu, hv, mul_eq_zero]
  have hcover : 0 < u i ∨ 0 < v i ∨ u i < 0 ∨ (u i = 0 ∧ v i = 0) := by
    obtain h|h|h := hUV i <;> grind
  tauto

theorem code_size : Fintype.card Code = 128 := by norm_num [Code, Fintype.card_prod]

private theorem witnesses_independent {ι : Type*} [Fintype ι] (V : Submodule ℝ (ι → ℝ))
    (sumZero : ∀ x : V, ∑ i, (x : ι → ℝ) i = 0)
    (u v : V) (hu : u ≠ 0) (hUV : ∀ i, Allowed ((u : ι → ℝ) i) ((v : ι → ℝ) i)) :
    LinearIndependent ℝ ![u,v] := by
  classical
  have hpos : ∃ i, 0 < (u : ι → ℝ) i := by
    by_contra! hn
    have hsum := (Finset.sum_eq_zero_iff_of_nonpos (fun i (_ : i ∈ Finset.univ) => hn i)).mp (sumZero u)
    apply hu; ext i
    exact hsum i (Finset.mem_univ _)
  have hneg : ∃ j, (u : ι → ℝ) j < 0 := by
    by_contra! hp
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => hp j)).mp (sumZero u)
    apply hu; ext i
    exact hsum i (Finset.mem_univ _)
  apply (LinearIndependent.pair_iff' hu).mpr
  intro t ht
  obtain ⟨i,hi⟩ := hpos
  obtain ⟨j,hj⟩ := hneg
  have eqn (k : ι) : t * (u : ι → ℝ) k = (v : ι → ℝ) k := by
    exact congrArg (fun z : V => (z : ι → ℝ) k) ht
  have hvi : (v : ι → ℝ) i = 0 := by rcases hUV i with h|h|h <;> grind
  have hvj : (v : ι → ℝ) j = (u : ι → ℝ) j := by rcases hUV j with h|h|h <;> grind
  have htz : t = 0 := (mul_eq_zero.mp ((eqn i).trans hvi)).resolve_right hi.ne'
  have := eqn j
  rw [htz, zero_mul, hvj] at this
  linarith

private theorem span_three {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 3)
    (u v : E) (hpair : LinearIndependent ℝ ![u,v]) :
    ∃ w : E, ∀ x : E, ∃ a b c : ℝ, a • u + b • v + c • w = x := by
  classical
  let pair : Fin 2 → E := ![u,v]
  by_cases htop : Submodule.span ℝ (Set.range pair) = ⊤
  · refine ⟨0, fun x => ?_⟩
    have hx : x ∈ Submodule.span ℝ (Set.range pair) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨s,hs⟩ := hx
    refine ⟨s 0,s 1,0,?_⟩
    simpa [pair,Fin.sum_univ_two] using hs
  · obtain ⟨w,hw⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr htop)
    let triple : Fin 3 → E := Fin.cons w pair
    have htr : LinearIndependent ℝ triple := linearIndependent_finCons.mpr ⟨hpair,hw.2⟩
    have hle := htr.fintype_card_le_finrank
    have h₃ : Fintype.card (Fin 3) = Module.finrank ℝ E := by
      simpa using Nat.le_antisymm (by simpa using hle) hdim
    have htop₃ := htr.span_eq_top_of_card_eq_finrank h₃
    refine ⟨w, fun x => ?_⟩
    have hx : x ∈ Submodule.span ℝ (Set.range triple) := htop₃ ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨s,hs⟩ := hx
    refine ⟨s 1,s 2,s 0,?_⟩
    simp [triple, pair, Fin.sum_univ_succ] at hs
    rw [← hs]
    abel

/-- A rank-at-most-three zero-sum real subspace admits a fixed list of 128 patterns
containing the zero set of every vector that has a special witness in the subspace. -/
theorem rank_le_three {ι : Type*} [Fintype ι] (V : Submodule ℝ (ι → ℝ))
    (dim : Module.finrank ℝ V ≤ 3) (sumZero : ∀ x : V, ∑ i, (x : ι → ℝ) i = 0) :
    ∃ patterns : Code → Set ι, ∀ x y : V,
      (∀ i, Allowed ((x : ι → ℝ) i) ((y : ι → ℝ) i)) →
      ∃ k, {i | (x : ι → ℝ) i = 0} = patterns k := by
  classical
  by_cases hnontriv : ∃ u v : V, u ≠ 0 ∧ ∀ i, Allowed ((u : ι → ℝ) i) ((v : ι → ℝ) i)
  · obtain ⟨u,v,hu,hUV⟩ := hnontriv
    have h_indep := witnesses_independent V sumZero u v hu hUV
    obtain ⟨w,spans⟩ := span_three dim u v h_indep
    refine ⟨family (u : ι → ℝ) (v : ι → ℝ) (w : ι → ℝ), ?_⟩
    intro x y hxy
    obtain ⟨a,b,c,hx⟩ := spans x
    obtain ⟨d,e,f,hy⟩ := spans y
    have formX (i : ι) : combination (u : ι → ℝ) (v : ι → ℝ) (w : ι → ℝ) a b c i = (x : ι → ℝ) i :=
      congrArg (fun z : V => (z : ι → ℝ) i) hx
    have formY (i : ι) : combination (u : ι → ℝ) (v : ι → ℝ) (w : ι → ℝ) d e f i = (y : ι → ℝ) i :=
      congrArg (fun z : V => (z : ι → ℝ) i) hy
    obtain ⟨k,hk⟩ := zero_sets_encoded hUV (fun i => (formX i) ▸ (formY i) ▸ hxy i)
    exact ⟨k, by simpa only [formX] using hk⟩
  · refine ⟨fun _ => Set.univ, ?_⟩
    intro x y hxy
    have hx : x = 0 := by
      by_contra h
      exact hnontriv ⟨x,y,h,hxy⟩
    refine ⟨(0,0,0,false), ?_⟩
    simp [hx]

def AllowedInt (x y : ℤ) : Prop :=
  (0 ≤ x ∧ y = 0) ∨ (x = 0 ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y = x)

/-- All Hamming weights of lattice vectors admitting a witness. -/
def weights {ι : Type*} [Fintype ι] (L : Submodule ℤ (ι → ℤ)) : Set ℕ :=
  {k | ∃ x y : L, (∀ i, AllowedInt ((x : ι → ℤ) i) ((y : ι → ℤ) i)) ∧
        k = ({i | (x : ι → ℤ) i ≠ 0} : Set ι).ncard}

/-- The requested dimension-three upper bound for integer sublattices. -/
theorem lattice_bound {ι : Type*} [Fintype ι] (L : Submodule ℤ (ι → ℤ))
    (dim : Module.finrank ℤ L ≤ 3) (sumZero : ∀ x : L, ∑ i, (x : ι → ℤ) i = 0) :
    (weights L).Finite ∧ (weights L).ncard ≤ 128 := by
  classical
  let B := Module.finBasis ℤ L
  let J := Fin (Module.finrank ℤ L)
  let lift (x : L) : ι → ℝ := fun i => ((x : ι → ℤ) i : ℝ)
  let g : J → ι → ℝ := fun j => lift (B j)
  let V := Submodule.span ℝ (Set.range g)
  have hdim : Module.finrank ℝ V ≤ 3 := by
    exact (finrank_range_le_card (R := ℝ) g).trans (by simpa [J] using dim)
  have hlift (x : L) : lift x ∈ V := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨fun j => (B.repr x j : ℝ), ?_⟩
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hi := congrArg (fun z : L => (z : ι → ℤ) i) (B.sum_repr x)
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hi
    change ∑ j, (B.repr x j : ℝ) * (((B j : L) : ι → ℤ) i : ℝ) = ((x : ι → ℤ) i : ℝ)
    exact_mod_cast hi
  have hzero (X : V) : ∑ i, (X : ι → ℝ) i = 0 := by
    obtain ⟨s,hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp X.property
    rw [← hs]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.mul_sum]
    have hg : ∑ i, g j i = 0 := by
      change (∑ i, (((B j : L) : ι → ℤ) i : ℝ)) = 0
      exact_mod_cast sumZero (B j)
    simp [hg]
  obtain ⟨patterns,hpatterns⟩ := rank_le_three V hdim hzero
  let candidates : Code → ℕ := fun k => (patterns k)ᶜ.ncard
  have hsub : weights L ⊆ candidates '' Set.univ := by
    rintro n ⟨x,y,hxy,rfl⟩
    let X : V := ⟨lift x,hlift x⟩
    let Y : V := ⟨lift y,hlift y⟩
    have hpair (i : ι) : Allowed ((X : ι → ℝ) i) ((Y : ι → ℝ) i) := by
      change Allowed (((x : ι → ℤ) i : ℤ) : ℝ) (((y : ι → ℤ) i : ℤ) : ℝ)
      simpa [Allowed, AllowedInt] using hxy i
    obtain ⟨k,hk⟩ := hpatterns X Y hpair
    refine ⟨k,Set.mem_univ _,?_⟩
    change (patterns k)ᶜ.ncard = _
    rw [← hk]
    apply congrArg Set.ncard
    ext i
    change (¬(((x : ι → ℤ) i : ℤ) : ℝ) = 0) ↔ _
    simp
  refine ⟨(Set.finite_univ.image candidates).subset hsub, ?_⟩
  calc
    (weights L).ncard ≤ (candidates '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.finite_univ.image _)
    _ ≤ (Set.univ : Set Code).ncard := Set.ncard_image_le
    _ = 128 := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

end SpecialLattice

#print axioms SpecialLattice.lattice_bound
