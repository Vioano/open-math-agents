import OMAStatements.S_oeis_a211008

/-! Rectangular faces in ordinary toothpick growth and hearts in Q-toothpick
growth, as conjectured by Omar E. Pol. The ordinary clock proof uses the
dyadic recurrence. The four-residue chart carries interior Q continuations
to ordinary parents. Translation and finite clock certificates cover the seam. -/

/- LocalTemplate -/
section
namespace OpenMath.A211008.LocalTemplate

/-- A Q anchor is an integer cell in the Johnston convention. Ordinary
coordinates use the vertical length-two toothpick centered at the origin. -/
abbrev Cell := ℤ × ℤ

def plus (p q : Cell) : Cell := (p.1+q.1, p.2+q.2)

def chartOffset (i j : Int) : Cell :=
  if i < 2 then
    if j = 0 then (1,-1) else if j=1 then (1,1) else if i=0 then (0,0) else (2,0)
  else
    if j < 2 then (if i=2 then 0 else 2, 0) else if j=2 then (1,-1) else (1,1)

def chart (p : Cell) : Cell := plus (p.1/2,p.2/2) (chartOffset (p.1%4) (p.2%4))

def direction (p : Cell) : Fin 4 :=
  if p.2%2=0 then (if p.1%2=0 then 0 else 1) else (if p.1%2=0 then 3 else 2)

def rotate (o : Fin 4) (p : Cell) : Cell :=
  if o=0 then p else if o=1 then (-p.2,p.1) else if o=2 then (-p.1,-p.2) else (p.2,-p.1)

def rim : Finset Cell := {(0,0),(-1,1),(-1,2),(0,2),(1,2),(2,2),(2,1),(1,0)}
def hole : Finset Cell := {(0,1),(1,1)}

def stencil (s : Finset Cell) (q : Cell) : Finset Cell :=
  s.image (fun d => chart (plus q (rotate (direction q) d)))

def doubleOffset (o : Fin 4) : Cell :=
  if o=0 then (2,1) else if o=1 then (0,0) else if o=2 then (1,-2) else (3,-1)

def doubled (q : Cell) : Cell := plus q (doubleOffset (direction q))

def wide (q : Cell) : Bool := direction q=0 || direction q=2

def lower (q : Cell) : Cell :=
  let c := doubled q
  if wide q then ((c.1-2)/2,(c.2-1)/2) else ((c.1-1)/2,(c.2-2)/2)

/-- A horizontal unit edge is supplied by the odd-sum endpoint, and a vertical
one by the even-sum endpoint. The arguments are ordered along the unit edge. -/
def wall (a b : Cell) : Cell :=
  if (a.1+a.2)%2 = (if a.2=b.2 then 1 else 0) then a else b

def corners (q : Cell) : Finset Cell :=
  let p := lower q
  let a : Cell := if wide q then (1,0) else (0,1)
  let b : Cell := if wide q then (0,1) else (1,0)
  let p1 := plus p a
  let p2 := plus p1 a
  let t := plus p b
  let t1 := plus p1 b
  let t2 := plus p2 b
  {wall p p1,wall p1 p2,wall t t1,wall t1 t2,wall p t,wall p2 t2}

def interior (q : Cell) : Cell :=
  let p := lower q
  let t := if wide q then plus p (1,0) else plus p (0,1)
  wall t (plus p (1,1))

def parents (p : Cell) : Finset Cell :=
  if (p.1+p.2)%2 = 0 then {plus p (-1,0),plus p (1,0)} else {plus p (0,-1),plus p (0,1)}

/-- This center belongs to the perimeter; its two possible parents give the
only extra condition in an admissible heart's stencil. -/
def parentMid (q : Cell) : Cell :=
  let p := lower q
  let t := if wide q then plus p (1,0) else plus p (0,1)
  if interior q=t then plus p (1,1) else t

def on (B : Cell → Prop) (s : Finset Cell) : Prop := ∀ p ∈ s, B p

def off (B : Cell → Prop) (s : Finset Cell) : Prop := ∀ p ∈ s, ¬B p

def heart (B : Cell → Prop) (q : Cell) : Prop := on B (stencil rim q) ∧ off B (stencil hole q)

def rectangle (B : Cell → Prop) (q : Cell) : Prop := on B (corners q) ∧ ¬B (interior q)

def admissible (q : Cell) : Prop := Disjoint (stencil rim q) (stencil hole q)

private theorem rawTable : ∀ i j : Fin 4, let q : Cell := (i.val,j.val)
    (stencil rim q ∩ stencil hole q).Nonempty ∨
      (stencil hole q = {interior q} ∧ parentMid q ∈ corners q ∧
       interior q ∈ parents (parentMid q) ∧
       stencil rim q = corners q ∪ ((parents (parentMid q)).erase (interior q))) := by
  decide +kernel



def scale (n : ℤ) (p : Cell) : Cell := (n*p.1,n*p.2)

def shiftSet (z : Cell) (s : Finset Cell) : Finset Cell := s.image (plus z)

theorem plus_assoc (a b c : Cell) : plus (plus a b) c = plus a (plus b c) := by
  ext <;> simp [plus,add_assoc]

private theorem translate_inj (z : Cell) : Function.Injective (plus z) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [plus] using h

private theorem rmod (z p : ℤ) : (4*z+p)%4 = p%4 := by omega
private theorem emod (z p : ℤ) : (2*z+p)%2 = p%2 := by omega
private theorem fmod (z p : ℤ) : (4*z+p)%2 = p%2 := by omega
private theorem half (z p : ℤ) : (4*z+p)/2 = 2*z+p/2 := by omega

theorem direction_shift (z p : Cell) : direction (plus (scale 4 z) p) = direction p := by
  simp [direction,plus,scale,fmod]
private theorem wide_shift (z p : Cell) : wide (plus (scale 4 z) p) = wide p := by
  simp [wide,direction_shift]
theorem chart_shift (z p : Cell) : chart (plus (scale 4 z) p) = plus (scale 2 z) (chart p) := by
  ext <;> simp [chart,plus,scale,half,add_assoc]
theorem doubled_shift (z p : Cell) :
    doubled (plus (scale 4 z) p) = plus (scale 4 z) (doubled p) := by
  simp [doubled,direction_shift,plus_assoc]
theorem lower_shift (z p : Cell) :
    lower (plus (scale 4 z) p) = plus (scale 2 z) (lower p) := by
  simp only [lower,wide_shift,doubled_shift]
  split <;> ext <;> simp [plus,scale] <;> omega
private theorem wall_shift (z a b : Cell) :
    wall (plus (scale 2 z) a) (plus (scale 2 z) b) = plus (scale 2 z) (wall a b) := by
  have h : (2*z.1+a.1+(2*z.2+a.2))%2 = (a.1+a.2)%2 := by omega
  simp only [wall,plus,scale,add_right_inj,h]
  split <;> split <;> rfl
theorem interior_shift (z q : Cell) :
    interior (plus (scale 4 z) q) = plus (scale 2 z) (interior q) := by
  simp only [interior,lower_shift,wide_shift]
  split <;> simp only [plus_assoc,wall_shift]
theorem pm_shift (z q : Cell) :
    parentMid (plus (scale 4 z) q) = plus (scale 2 z) (parentMid q) := by
  simp only [parentMid,lower_shift,wide_shift,interior_shift]
  split <;> simp only [plus_assoc,(translate_inj _).eq_iff] <;> split <;> rfl
theorem corners_shift (z q : Cell) :
    corners (plus (scale 4 z) q) = shiftSet (scale 2 z) (corners q) := by
  simp only [corners,lower_shift,wide_shift,plus_assoc,wall_shift,shiftSet,Finset.image_insert,
    Finset.image_singleton]
private theorem parents_shift (z p : Cell) :
    parents (plus (scale 2 z) p) = shiftSet (scale 2 z) (parents p) := by
  have h : ((plus (scale 2 z) p).1+(plus (scale 2 z) p).2)%2=(p.1+p.2)%2 := by
    simp only [plus,scale]; omega
  simp only [parents,h]
  split <;> simp [shiftSet,plus_assoc]
theorem stencil_shift (z q : Cell) (s : Finset Cell) :
    stencil s (plus (scale 4 z) q) = shiftSet (scale 2 z) (stencil s q) := by
  simp [stencil,shiftSet,Finset.image_image,Function.comp_def,direction_shift,plus_assoc,chart_shift]


private theorem other_parent {m i a b : Cell} (hi : i ∈ parents m) (ha : a ∈ parents m)
    (hb : b ∈ parents m) (hai : a≠i) (hbi : b≠i) : a=b := by
  unfold parents at *
  split at hi <;> rename_i h <;> simp only [h,if_true,if_false,Finset.mem_insert,
    Finset.mem_singleton] at hi ha hb <;> rcases hi with rfl|rfl <;> grind

private theorem local_iff {q : Cell} (B : Cell → Prop)
    (born : B (parentMid q) → ∃ p∈parents (parentMid q), B p)
    (tab : (stencil rim q ∩ stencil hole q).Nonempty ∨
      stencil hole q = {interior q} ∧ parentMid q ∈ corners q ∧
      interior q ∈ parents (parentMid q) ∧
      stencil rim q = corners q ∪ ((parents (parentMid q)).erase (interior q))) :
    heart B q ↔ admissible q ∧ rectangle B q := by
  rcases tab with ⟨p,hp⟩ | ⟨empty,mid,inside,present⟩
  · have pos := (Finset.mem_inter.mp hp).1
    have neg := (Finset.mem_inter.mp hp).2
    constructor
    · intro h; exact False.elim (h.2 _ neg (h.1 _ pos))
    · rintro ⟨h,_⟩; exact False.elim (Finset.disjoint_left.mp h pos neg)
  · constructor
    · rintro ⟨h,n⟩
      refine ⟨Finset.disjoint_left.mpr (fun _ a b => n _ b (h _ a)),?_,?_⟩
      · intro p hp; apply h; rw [present]; exact Finset.mem_union_left _ hp
      · apply n; simp [empty]
    · rintro ⟨_,h,n⟩
      refine ⟨?_,?_⟩
      · intro p hp
        rw [present,Finset.mem_union] at hp
        rcases hp with simple|extra
        · exact h p simple
        · obtain ⟨j,hj,yes⟩ := born (h _ mid)
          have dif : j ≠ interior q := by rintro rfl; exact n yes
          obtain ⟨ne,mem⟩ := Finset.mem_erase.mp extra
          rwa [other_parent inside mem hj ne dif]
      · intro p hp
        rw [empty,Finset.mem_singleton] at hp
        simpa [hp] using n

/-- For any translated ordinary occupancy field, the upper-sector heart test
coincides with the admissible rectangle test on each residue representative.
Only the supporting center's existence-of-a-parent implication is required. -/
theorem representative_iff (i j : Fin 4) (B : Cell → Prop)
    (born : let q : Cell := (i.val,j.val)
            B (parentMid q) → ∃ p∈parents (parentMid q), B p) :
    let q : Cell := (i.val,j.val)
    heart B q ↔ admissible q ∧ rectangle B q :=
  local_iff B born (rawTable i j)


private theorem on_shift (B : Cell → Prop) (s : Finset Cell) (z : Cell) :
    on B (shiftSet z s) ↔ on (fun p => B (plus z p)) s := by
  constructor
  · intro h p hp; exact h _ (Finset.mem_image_of_mem _ hp)
  · intro h a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact h _ hp
private theorem off_shift (B : Cell → Prop) (s : Finset Cell) (z : Cell) :
    off B (shiftSet z s) ↔ off (fun p => B (plus z p)) s := by
  exact on_shift (fun p => ¬B p) s z

theorem heart_shift (z q : Cell) (B : Cell → Prop) :
    heart B (plus (scale 4 z) q) ↔ heart (fun p => B (plus (scale 2 z) p)) q := by
  unfold heart
  rw [stencil_shift,stencil_shift,on_shift,off_shift]

theorem rectangle_shift (z q : Cell) (B : Cell → Prop) :
    rectangle B (plus (scale 4 z) q) ↔ rectangle (fun p => B (plus (scale 2 z) p)) q := by
  unfold rectangle
  rw [corners_shift,interior_shift,on_shift]

theorem admissible_shift (z q : Cell) :
    admissible (plus (scale 4 z) q) ↔ admissible q := by
  unfold admissible
  rw [stencil_shift,stencil_shift]
  exact Finset.disjoint_image (translate_inj _)

private theorem shifted_iff (z : Cell) (i j : Fin 4) (B : Cell → Prop) :
    let q : Cell := plus (scale 4 z) (i.val,j.val)
    (B (parentMid q) → ∃ p∈parents (parentMid q), B p) →
    (heart B q ↔ admissible q ∧ rectangle B q) := by
  let q : Cell := (i.val,j.val)
  change (B (parentMid (plus (scale 4 z) q)) →
    ∃ p∈parents (parentMid (plus (scale 4 z) q)), B p) → _
  rw [heart_shift,rectangle_shift,admissible_shift,pm_shift,parents_shift]
  intro h
  apply representative_iff i j (fun p => B (plus (scale 2 z) p))
  change B (plus (scale 2 z) (parentMid q)) → ∃ p ∈ parents (parentMid q), B (plus (scale 2 z) p)
  intro hq
  obtain ⟨p,hp,bp⟩ := h hq
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨v,hv,bp⟩

/-- The all-cell, all-occupancy equivalence. The parent hypothesis needs to be
checked only if the designated supporting center is the single initial seed. -/
theorem every_iff (q : Cell) (B : Cell → Prop)
    (born : B (parentMid q) → ∃ p∈parents (parentMid q), B p) :
    heart B q ↔ admissible q ∧ rectangle B q := by
  let z : Cell := (q.1/4,q.2/4)
  let i : Fin 4 := ⟨(q.1%4).toNat,by omega⟩
  let j : Fin 4 := ⟨(q.2%4).toNat,by omega⟩
  have rep : plus (scale 4 z) (i.val,j.val) = q := by
    ext <;> simp [plus,scale,z,i,j] <;> omega
  have h := shifted_iff z i j B
  dsimp only at h
  rw [rep] at h
  exact h born

instance (q : Cell) : Decidable (admissible q) :=
  inferInstanceAs (Decidable (Disjoint (stencil rim q) (stencil hole q)))

/-- A doubled face center has exactly one admissible anchor residue if its
coordinates have opposite parity. Both possible orientations are included. -/
theorem admissible_residue_count : ∀ a b : Fin 4,
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun ij =>
      let q : Cell := (ij.1.val,ij.2.val)
      admissible q ∧ (doubled q).1%4 = a.val ∧ (doubled q).2%4 = b.val)).card =
      if a.val%2 = b.val%2 then 0 else 1 := by decide +kernel

end OpenMath.A211008.LocalTemplate
end

/- FaceModel -/
section
namespace OpenMath.A211008.FaceModel
open LocalTemplate

abbrev Clock := ℤ → ℤ → ℕ

def occupied (clock : Clock) (n : ℕ) (p : Cell) : Bool :=
  let t := clock p.1 p.2
  decide (0 < t ∧ t ≤ n)

def slot (c : Cell) (reverse : Bool) : Fin 4 :=
  if c.1 % 2 = 0 then (if reverse then 2 else 0) else (if reverse then 3 else 1)

def anchor (c : Cell) (reverse : Bool) : Cell :=
  c - doubleOffset (slot c reverse)

def boxOffset (o : Fin 4) : Cell :=
  if o=0 then (1,2) else if o=1 then (-2,1) else if o=2 then (-1,-2) else (2,-1)

/-- Test the position of the geometric center of the Q heart. -/
def upper (q : Cell) : Bool :=
  let d := boxOffset (direction q)
  decide (2*q.1+d.1 < 2*q.2+d.2)

def arcCell (q d : Cell) : Cell := plus q (rotate (direction q) d)

def isHeart (qclock : Clock) (n : ℕ) (q : Cell) : Bool :=
  decide ((∀ d ∈ rim, occupied qclock n (arcCell q d) = true) ∧
          (∀ d ∈ hole, occupied qclock n (arcCell q d) = false))

def isFace (ordinary : Clock) (n : ℕ) (q : Cell) : Bool :=
  decide ((∀ p ∈ corners q, occupied ordinary n p = true) ∧
    occupied ordinary n (interior q) = false)

def indicator (value : Bool) : ℕ := if value then 1 else 0

def hit (qclock : Clock) (n : ℕ) (q : Cell) : ℕ :=
  indicator (upper q && isHeart qclock n q)

def comparison (ordinary qclock : Clock) (n : ℕ) (c : Cell) : Bool :=
  let p := anchor c false
  let r := anchor c true
  decide (hit qclock (n+2) p + hit qclock (n+2) r =
    indicator (decide (c.1 < c.2) && isFace ordinary n p))

end OpenMath.A211008.FaceModel
end

/- GeometryPair -/
section
namespace OpenMath.A211008.GeometryPair

open LocalTemplate FaceModel

/-- Translating twice an ordinary face center by four lattice units leaves
its two candidate orientations unchanged and translates both anchors by four. -/
theorem anchor_shift (z c : Cell) (r : Bool) :
    anchor (plus (scale 4 z) c) r = plus (scale 4 z) (anchor c r) := by
  have h : (plus (scale 4 z) c).1%2 = c.1%2 := by simp only [plus,scale]; omega
  simp only [anchor,slot,h]
  ext <;> simp [plus,scale,sub_eq_add_neg,add_assoc]

private theorem table : ∀ i j : Fin 4, i.val%2 ≠ j.val%2 →
    let c : Cell := (i.val,j.val)
    let p := anchor c false
    let q := anchor c true
    (corners p = corners q ∧ interior p = interior q) ∧
    ((admissible p ∧ ¬admissible q) ∨ (¬admissible p ∧ admissible q)) ∧
    (direction p = slot c false ∧ direction q = slot c true ∧ doubled p=c ∧ doubled q=c) := by
  decide +kernel

private theorem universal (c : Cell) (par : c.1%2 ≠ c.2%2) :
    let p := anchor c false
    let q := anchor c true
    (corners p = corners q ∧ interior p = interior q) ∧
    ((admissible p ∧ ¬admissible q) ∨ (¬admissible p ∧ admissible q)) ∧
    (direction p = slot c false ∧ direction q = slot c true ∧ doubled p=c ∧ doubled q=c) := by
  let z : Cell := (c.1/4,c.2/4)
  let i : Fin 4 := ⟨(c.1%4).toNat,by omega⟩
  let j : Fin 4 := ⟨(c.2%4).toNat,by omega⟩
  let s : Cell := (i.val,j.val)
  have rep : plus (scale 4 z) s = c := by ext <;> simp [plus,scale,z,s,i,j] <;> omega
  have residue : i.val % 2 ≠ j.val % 2 := by dsimp [i,j]; omega
  have h := table i j residue
  change (corners (anchor s false) = corners (anchor s true) ∧ _) ∧ _ ∧ _ at h
  obtain ⟨⟨corn,mid⟩,one,kind1,kind2,cen1,cen2⟩ := h
  rw [← rep]
  dsimp only
  have slot_pres (r : Bool) : slot (plus (scale 4 z) s) r = slot s r := by
    have e : (plus (scale 4 z) s).1%2=s.1%2 := by simp only [plus,scale]; omega
    simp [slot,e]
  simp only [anchor_shift,corners_shift,interior_shift,admissible_shift,direction_shift,
    doubled_shift,slot_pres]
  exact ⟨⟨congrArg (shiftSet (scale 2 z)) corn,congrArg (plus (scale 2 z)) mid⟩,
    one,kind1,kind2,congrArg (plus (scale 4 z)) cen1,congrArg (plus (scale 4 z)) cen2⟩

theorem same_face (c : Cell) (par : c.1%2 ≠ c.2%2) :
    corners (anchor c false) = corners (anchor c true) ∧
    interior (anchor c false) = interior (anchor c true) := (universal c par).1

theorem one_admissible (c : Cell) (par : c.1%2 ≠ c.2%2) :
    (admissible (anchor c false) ∧ ¬admissible (anchor c true)) ∨
    (¬admissible (anchor c false) ∧ admissible (anchor c true)) := (universal c par).2.1

theorem anchor_kind (c : Cell) (par : c.1%2 ≠ c.2%2) (r : Bool) :
    direction (anchor c r) = slot c r := by
  rcases r with _ | _
  · exact (universal c par).2.2.1
  · exact (universal c par).2.2.2.1

theorem anchor_center (c : Cell) (par : c.1%2 ≠ c.2%2) (r : Bool) :
    doubled (anchor c r) = c := by
  rcases r with _ | _
  · exact (universal c par).2.2.2.2.1
  · exact (universal c par).2.2.2.2.2


/-- The two admissible-or-inconsistent candidates point in opposite directions. -/
def reverseFor (q : Cell) : Bool := decide (2 ≤ (direction q).val)

theorem doubled_parity (q : Cell) : (doubled q).1%2 ≠ (doubled q).2%2 := by
  obtain ⟨x,y⟩ := q
  by_cases hx : x%2=0 <;> by_cases hy : y%2=0 <;>
    simp [doubled,doubleOffset,direction,plus,hx,hy] <;> omega

theorem inverse_slot (q : Cell) : slot (doubled q) (reverseFor q) = direction q := by
  obtain ⟨x,y⟩ := q
  by_cases hx : x%2=0 <;> by_cases hy : y%2=0 <;>
    simp [slot,doubled,doubleOffset,direction,reverseFor,plus,hx,hy] <;>
    omega

theorem anchor_doubled (q : Cell) : anchor (doubled q) (reverseFor q) = q := by
  rw [anchor,inverse_slot]
  ext <;> simp [doubled,plus]

theorem reverseFor_anchor (c : Cell) (par : c.1%2 ≠ c.2%2) (r : Bool) :
    reverseFor (anchor c r) = r := by
  simp only [reverseFor,anchor_kind c par]
  by_cases h : c.1%2=0 <;> cases r <;> simp [slot,h]

/-- Reindex all arc anchors by a possible doubled face center and a side.
This covers the entire integer lattice, independently of growth or time. -/
def anchorEquiv : Cell ≃ {c : Cell // c.1%2 ≠ c.2%2} × Bool where
  toFun q := (⟨doubled q,doubled_parity q⟩,reverseFor q)
  invFun s := anchor s.1.val s.2
  left_inv := anchor_doubled
  right_inv := by
    rintro ⟨⟨c,par⟩,r⟩
    apply Prod.ext
    · apply Subtype.ext; exact anchor_center c par r
    · exact reverseFor_anchor c par r

end OpenMath.A211008.GeometryPair
end

/- Counting -/
section
namespace OpenMath.A211008.Counting
open LocalTemplate FaceModel GeometryPair

/-- An involution exchanging the two sides pairs all marked points, including
when the underlying ambient lattice is infinite. -/
theorem twice_half {α : Type*} (P U : α → Prop) (f : α → α)
    (inv : ∀ x, f (f x) = x) (marked : ∀ x, P (f x) ↔ P x)
    (other : ∀ x, P x → (U (f x) ↔ ¬ U x)) :
    {x | P x}.ncard = 2 * {x | P x ∧ U x}.ncard := by
  classical
  let forward (x : {x // P x}) : Bool × {x // P x ∧ U x} :=
    if h : U x.val then (true, ⟨x.val,x.property,h⟩)
    else (false, ⟨f x.val,(marked _).mpr x.property,(other _ x.property).mpr h⟩)
  let back (y : Bool × {x // P x ∧ U x}) : {x // P x} :=
    if y.1 then ⟨y.2.val,y.2.property.1⟩ else ⟨f y.2.val,(marked _).mpr y.2.property.1⟩
  let e : {x // P x} ≃ Bool × {x // P x ∧ U x} := {
    toFun := forward
    invFun := back
    left_inv := by
      intro x
      by_cases h : U x.val <;> simp [back,forward,h,inv]
    right_inv := by
      rintro ⟨b,x,hx,h⟩
      have hn : ¬ U (f x) := fun hh => (other _ hx).mp hh h
      cases b <;> simp [back,forward,h,hn,inv] }
  change Nat.card {x // P x} = 2 * Nat.card {x // P x ∧ U x}
  rw [Nat.card_congr e,Nat.card_prod]
  simp

def mixed (c : Cell) : Prop := c.1%2 ≠ c.2%2

def reverse (q : Cell) : Bool := decide (2 ≤ (direction q).val)

theorem doubled_mixed (q : Cell) : mixed (doubled q) := by
  obtain ⟨x,y⟩ := q
  have hx : x%2 = 0 ∨ x%2 = 1 := by omega
  have hy : y%2 = 0 ∨ y%2 = 1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    norm_num [show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide,show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,mixed,doubled,doubleOffset,direction,plus,hx,hy] <;> omega

theorem reverse_slot (q : Cell) : slot (doubled q) (reverse q) = direction q := by
  obtain ⟨x,y⟩ := q
  have hx : x%2 = 0 ∨ x%2 = 1 := by omega
  have hy : y%2 = 0 ∨ y%2 = 1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    norm_num [reverse,slot,doubled,doubleOffset,direction,plus,hx,hy] <;>
    try (split_ifs <;> omega)

theorem inverse_anchor (q : Cell) : anchor (doubled q) (reverse q) = q := by
  rw [anchor,reverse_slot]
  exact add_sub_cancel_right q _

private theorem bits (a b r : Bool) (h : indicator a + indicator b = indicator r) :
    (a = true → r = true) ∧ (b = true → r = true) ∧
    (r = true → a = true ∨ b = true) ∧ (a = true → b = true → False) := by
  cases a <;> cases b <;> cases r <;> simp_all [indicator]

/-- Every double center has exactly two possible arc anchors. An equality of
their indicator sum with a single bit gives a bijection of the marked sets. -/
theorem count_fibers (A R : Cell → Bool)
    (cmp : ∀ c, mixed c →
      indicator (A (anchor c false)) + indicator (A (anchor c true)) = indicator (R c)) :
    {q | A q = true}.ncard = {c | mixed c ∧ R c = true}.ncard := by
  let pick (c : Cell) : Cell := if A (anchor c false) then anchor c false else anchor c true
  have laws (c : Cell) (hc : mixed c) := bits _ _ _ (cmp c hc)
  have marked (q : Cell) (hq : A q = true) : R (doubled q) = true := by
    obtain hl := laws (doubled q) (doubled_mixed q)
    obtain hi := inverse_anchor q
    cases e : reverse q <;> rw [e] at hi
    · exact hl.1 (by simpa only [hi] using hq)
    · exact hl.2.1 (by simpa only [hi] using hq)
  have picked (q : Cell) (hq : A q = true) : pick (doubled q) = q := by
    obtain hl := laws (doubled q) (doubled_mixed q)
    obtain hi := inverse_anchor q
    cases e : reverse q <;> rw [e] at hi
    · simp [pick,hi,hq]
    · have notleft : A (anchor (doubled q) false) ≠ true := fun h =>
        hl.2.2.2 h (by simpa only [hi] using hq)
      simp [pick,notleft,hi]
  let f (q : {q // A q = true}) : {c // mixed c ∧ R c = true} :=
    ⟨doubled q.val,doubled_mixed _,marked _ q.property⟩
  have inj : Function.Injective f := by
    intro u v e
    have ee : doubled u.val = doubled v.val := congrArg Subtype.val e
    exact Subtype.ext ((picked _ u.property).symm.trans ((congrArg pick ee).trans (picked _ v.property)))
  have surj : Function.Surjective f := by
    rintro ⟨c,hc,hr⟩
    obtain hp | hp := (laws c hc).2.2.1 hr
    · exact ⟨⟨anchor c false,hp⟩,Subtype.ext (anchor_center c hc false)⟩
    · exact ⟨⟨anchor c true,hp⟩,Subtype.ext (anchor_center c hc true)⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)

end OpenMath.A211008.Counting
end

/- OMAStatements.S_oeis_a336532 -/
section
/-! The set-valued form of the ordinary toothpick rule and its wall relation.
Definitions through IsWall are reproduced from the Left to Solve A336532
statement by @romechenko. The proof relates this rule to the A211008 Finsets. -/
namespace OpenMath.A211008.OrdinarySource

abbrev Point := ℤ × ℤ
abbrev Toothpick := Point × Bool

/-- A true orientation is vertical. -/
def axis (t : Toothpick) : Point :=
  if t.2 then (0, 1) else (1, 0)

def IsEndpoint (t : Toothpick) (p : Point) : Prop :=
  p = t.1 + axis t ∨ p = t.1 - axis t

def Touches (t : Toothpick) (p : Point) : Prop :=
  p = t.1 ∨ IsEndpoint t p

/-- Place a perpendicular toothpick at each exposed endpoint. -/
def grow (T : Set Toothpick) : Set Toothpick :=
  T ∪ {t | ∃ s ∈ T, IsEndpoint s t.1 ∧ t.2 = !s.2 ∧
    ∀ u ∈ T, Touches u t.1 → u = s}

def toothpicks : ℕ → Set Toothpick
  | 0 => ∅
  | 1 => {((0, 0), true)}
  | n + 2 => grow (toothpicks (n + 1))

/-- A unit lattice edge covered by a toothpick. -/
def IsWall (T : Set Toothpick) (p q : Point) : Prop :=
  ∃ t ∈ T, (p = t.1 ∧ IsEndpoint t q) ∨ (q = t.1 ∧ IsEndpoint t p)

end OpenMath.A211008.OrdinarySource
end

/- Ordinary -/
section
namespace OpenMath.A211008
open OMA.S_oeis_a211008
namespace Ordinary
open OpenMath.A211008.OrdinarySource (IsEndpoint Touches IsWall)
theorem mem_ends (p : Point) (t : Tooth) : p ∈ ends t ↔ IsEndpoint t p := by
  simp [ends, IsEndpoint, direction, OpenMath.A211008.OrdinarySource.axis]
theorem mem_contacts (p : Point) (t : Tooth) : p ∈ contacts t ↔ Touches t p := by
  simp [contacts, Touches, mem_ends]
private theorem unique_contact {T : Finset Tooth} {t : Tooth} {p : Point}
    (ht : t ∈ T) (hp : IsEndpoint t p) :
    T.filter (fun u => p ∈ contacts u) = {t} ↔ ∀ u ∈ T, Touches u p → u = t := by
  constructor
  · intro h u hu hpu
    have hm : u ∈ T.filter (fun u => p ∈ contacts u) :=
      Finset.mem_filter.mpr ⟨hu, (mem_contacts p u).mpr hpu⟩
    simpa [h] using hm
  · intro h
    ext u
    simp only [Finset.mem_filter, mem_contacts, Finset.mem_singleton]
    exact ⟨fun ⟨hu, hpu⟩ => h u hu hpu, fun e => e ▸ ⟨ht, Or.inr hp⟩⟩
theorem grow_eq (T : Finset Tooth) :
    (growTeeth T : Set Tooth) = OpenMath.A211008.OrdinarySource.grow (T : Set Tooth) := by
  ext a
  rcases a with ⟨p, o⟩
  simp only [growTeeth, OpenMath.A211008.OrdinarySource.grow, Finset.mem_coe, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Set.mem_union, Set.mem_ofPred_eq]
  apply or_congr_right
  constructor
  · rintro ⟨s, hs, p', ⟨he, hu⟩, eq⟩
    cases eq
    exact ⟨s, hs, (mem_ends p s).mp he, rfl, (unique_contact hs ((mem_ends p s).mp he)).mp hu⟩
  · rintro ⟨s, hs, he, ho, hu⟩
    exact ⟨s, hs, p, ⟨(mem_ends p s).mpr he, (unique_contact hs he).mpr hu⟩,
      Prod.ext rfl ho.symm⟩
theorem stages_eq (n : ℕ) : (teeth n : Set Tooth) = OpenMath.A211008.OrdinarySource.toothpicks n := by
  match n with
  | 0 => simp [teeth, OpenMath.A211008.OrdinarySource.toothpicks]
  | 1 => simp [teeth, OpenMath.A211008.OrdinarySource.toothpicks]
  | n + 2 => simp only [teeth, OpenMath.A211008.OrdinarySource.toothpicks, grow_eq, stages_eq (n+1)]
theorem wall_iff (n : ℕ) (p q : Point) :
    wall (teeth n) p q = true ↔ IsWall (OpenMath.A211008.OrdinarySource.toothpicks n) p q := by
  rw [← stages_eq]
  simp only [wall, IsWall, decide_eq_true_eq, Finset.mem_coe, mem_ends]
  grind
end Ordinary
end OpenMath.A211008
end

/- LocalGrowth -/
section
/-! A local update on toothpick centres. The induction on the official growth
rule fixes the orientation at every occupied lattice point. At an empty point,
the only possible contacts are therefore the endpoints of its two parents. -/
namespace OpenMath.A336532.LocalGrowth

open OpenMath.A211008.OrdinarySource

def vertical (x y : ℤ) : Bool := decide ((x+y)%2=0)

def occupied (n : ℕ) (x y : ℤ) : Prop := ((x,y),vertical x y) ∈ toothpicks n

theorem orientation {n : ℕ} {s : Toothpick} (hs : s ∈ toothpicks n) :
    s.2 = vertical s.1.1 s.1.2 := by
  induction n generalizing s with
  | zero => exact False.elim hs
  | succ n ih =>
    cases n with
    | zero =>
      obtain rfl : s = ((0,0),true) := hs
      decide
    | succ n =>
      rcases hs with old | ⟨t,ht,endpoint,perp,_⟩
      · exact ih old
      · obtain ⟨⟨a,b⟩,dir⟩ := t
        obtain ⟨⟨x,y⟩,ori⟩ := s
        have prev := ih ht
        change ori = !dir at perp
        subst ori
        cases dir <;> simp [vertical,IsEndpoint,axis,Prod.ext_iff] at * <;> omega

theorem mem_iff {n : ℕ} {x y : ℤ} {b : Bool} :
    ((x,y),b) ∈ toothpicks n ↔ b = vertical x y ∧ occupied n x y := by
  constructor
  · intro h
    have hb := orientation h
    change b = vertical x y at hb
    exact ⟨hb,by simpa only [hb,occupied] using h⟩
  · rintro ⟨rfl,h⟩
    exact h

def firstParent (x y : ℤ) : Toothpick :=
  if vertical x y then ((x-1,y),false) else ((x,y-1),true)

def secondParent (x y : ℤ) : Toothpick :=
  if vertical x y then ((x+1,y),false) else ((x,y+1),true)

private theorem parents_ne (x y : ℤ) : firstParent x y ≠ secondParent x y := by
  cases h : vertical x y <;> simp [firstParent,secondParent,h,Prod.ext_iff] <;> omega

private theorem parent_perp {x y : ℤ} {s : Toothpick}
    (hs : s = firstParent x y ∨ s = secondParent x y) : vertical x y = !s.2 := by
  rcases hs with rfl | rfl <;> cases h : vertical x y <;> simp [firstParent,secondParent,h]

theorem endpoint_iff {n : ℕ} {s : Toothpick} {x y : ℤ} (hs : s ∈ toothpicks n) :
    IsEndpoint s (x,y) ↔ s = firstParent x y ∨ s = secondParent x y := by
  obtain ⟨⟨u,v⟩,b⟩ := s
  have hi := orientation hs
  cases b <;> by_cases h : (x+y)%2=0 <;>
    simp [vertical] at hi <;>
    simp [IsEndpoint,axis,firstParent,secondParent,vertical,h,Prod.ext_iff] <;> omega

private theorem centre_eq {n : ℕ} {s : Toothpick} {x y : ℤ} (hs : s ∈ toothpicks n)
    (h : (x,y) = s.1) : s = ((x,y),vertical x y) := by
  obtain ⟨p,b⟩ := s
  change (x,y) = p at h
  subst p
  exact Prod.ext rfl (orientation hs)

def exactlyOne (a b : Prop) : Prop := (a ∧ ¬b) ∨ (b ∧ ¬a)

private theorem occupied_next_parents {n : ℕ} (x y : ℤ) :
    occupied (n+2) x y ↔ occupied (n+1) x y ∨
      exactlyOne (firstParent x y ∈ toothpicks (n+1)) (secondParent x y ∈ toothpicks (n+1)) := by
  change ((x,y),vertical x y) ∈ grow (toothpicks (n+1)) ↔ _
  constructor
  · rintro (old | ⟨s,hs,endpoint,_,only⟩)
    · exact Or.inl old
    · apply Or.inr
      rcases (endpoint_iff hs).mp endpoint with rfl | rfl
      · refine Or.inl ⟨hs,fun hb => parents_ne x y ?_⟩
        exact (only _ hb (Or.inr ((endpoint_iff hb).mpr (Or.inr rfl)))).symm
      · refine Or.inr ⟨hs,fun ha => parents_ne x y ?_⟩
        exact only _ ha (Or.inr ((endpoint_iff ha).mpr (Or.inl rfl)))
  · rintro (old | h)
    · exact Or.inl old
    · by_cases old : occupied (n+1) x y
      · exact Or.inl old
      · apply Or.inr
        have noCentre (s : Toothpick) (hs : s ∈ toothpicks (n+1)) : (x,y) ≠ s.1 := by
          intro e
          apply old
          unfold occupied
          rwa [← centre_eq hs e]
        rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩
        · refine ⟨_,ha,(endpoint_iff ha).mpr (Or.inl rfl),parent_perp (Or.inl rfl),?_⟩
          intro u hu touch
          have point := (endpoint_iff hu).mp (touch.resolve_left (noCentre u hu))
          exact point.resolve_right (fun e => hb (e ▸ hu))
        · refine ⟨_,hb,(endpoint_iff hb).mpr (Or.inr rfl),parent_perp (Or.inr rfl),?_⟩
          intro u hu touch
          have point := (endpoint_iff hu).mp (touch.resolve_left (noCentre u hu))
          exact point.resolve_left (fun e => ha (e ▸ hu))

theorem occupied_succ {n : ℕ} (hn : 0<n) (x y : ℤ) :
    occupied (n+1) x y ↔ occupied n x y ∨
      (if vertical x y then exactlyOne (occupied n (x-1) y) (occupied n (x+1) y)
       else exactlyOne (occupied n x (y-1)) (occupied n x (y+1))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [occupied_next_parents]
  by_cases h : (x+y)%2=0
  · have hl : vertical (x-1) y = false := by simp [vertical]; omega
    have hr : vertical (x+1) y = false := by simp [vertical]; omega
    simpa only [firstParent,secondParent,vertical,h,decide_true,ite_true] using
      (show (occupied (k+1) x y ∨ exactlyOne (((x-1,y),false) ∈ toothpicks (k+1))
        (((x+1,y),false) ∈ toothpicks (k+1))) ↔ occupied (k+1) x y ∨
        exactlyOne (occupied (k+1) (x-1) y) (occupied (k+1) (x+1) y) by
        simp only [occupied,hl,hr])
  · have hl : vertical x (y-1) = true := by simp [vertical]; omega
    have hr : vertical x (y+1) = true := by simp [vertical]; omega
    simpa only [firstParent,secondParent,vertical,h,decide_false,ite_false,Bool.false_eq_true] using
      (show (occupied (k+1) x y ∨ exactlyOne (((x,y-1),true) ∈ toothpicks (k+1))
        (((x,y+1),true) ∈ toothpicks (k+1))) ↔ occupied (k+1) x y ∨
        exactlyOne (occupied (k+1) x (y-1)) (occupied (k+1) x (y+1)) by
        simp only [occupied,hl,hr])

theorem occupied_zero (x y : ℤ) : ¬ occupied 0 x y := by
  simp [occupied,toothpicks]

theorem occupied_one (x y : ℤ) : occupied 1 x y ↔ x=0 ∧ y=0 := by
  simp [occupied,toothpicks,Prod.ext_iff,vertical]
  omega

/-- A proposed time-indexed description needs only the seed and the pointwise
update. This form permits an arbitrary Boolean or arithmetic model to be
substituted after interpreting it as a predicate. -/
theorem model_correct (A : ℕ → ℤ → ℤ → Prop)
    (empty : ∀ x y, ¬ A 0 x y)
    (seed : ∀ x y, A 1 x y ↔ x=0 ∧ y=0)
    (rule : ∀ n, 0<n → ∀ x y, A (n+1) x y ↔ A n x y ∨
      (if vertical x y then exactlyOne (A n (x-1) y) (A n (x+1) y)
       else exactlyOne (A n x (y-1)) (A n x (y+1)))) :
    ∀ n x y, A n x y ↔ occupied n x y := by
  intro n
  induction n with
  | zero => exact fun x y => iff_of_false (empty x y) (occupied_zero x y)
  | succ n ih =>
    intro x y
    cases n with
    | zero => exact (seed x y).trans (occupied_one x y).symm
    | succ k =>
      rw [rule (k+1) (by omega),occupied_succ (by omega : 0<k+1)]
      simp only [ih]

end OpenMath.A336532.LocalGrowth
end

/- BirthCertificate -/
section
/-! A pointwise certificate for the entire time evolution. The label 0 means
that a centre never appears. All other labels are one-based birth stages. -/
namespace OpenMath.A336532.LocalGrowth

def appeared (birth stage : ℕ) : Prop := 0 < birth ∧ birth ≤ stage

def fromParents (a b : ℕ) : ℕ :=
  if a = b then 0 else if a = 0 then b+1 else if b = 0 then a+1 else min a b+1

theorem parents_not_seed (a b : ℕ) : fromParents a b ≠ 1 := by
  simp only [fromParents,min_def]
  split_ifs <;> omega

theorem appeared_next (a b n : ℕ) :
    appeared (fromParents a b) (n+1) ↔
      appeared (fromParents a b) n ∨ exactlyOne (appeared a n) (appeared b n) := by
  simp only [appeared,fromParents,exactlyOne,min_def]
  split_ifs <;> omega

/-- The pointwise time equation suffices even for a candidate function that
assigns zero to infinitely many centres. No growth condition at infinity
or independent monotonicity assumption is required. -/
theorem birth_table_correct (birth : ℤ → ℤ → ℕ) (origin : birth 0 0 = 1)
    (parents : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) →
      birth x y = if vertical x y then fromParents (birth (x-1) y) (birth (x+1) y)
        else fromParents (birth x (y-1)) (birth x (y+1))) :
    ∀ n x y, appeared (birth x y) n ↔ occupied n x y := by
  apply model_correct (fun n x y => appeared (birth x y) n)
  · intro x y
    simp [appeared]; omega
  · intro x y
    constructor
    · intro h
      have hb : birth x y = 1 := by unfold appeared at h; omega
      by_contra bad
      rw [parents x y (by omega)] at hb
      split at hb <;> exact parents_not_seed _ _ hb
    · rintro ⟨rfl,rfl⟩
      simp [origin,appeared]
  · intro n hn x y
    by_cases same : x=0 ∧ y=0
    · obtain ⟨rfl,rfl⟩ := same
      exact iff_of_true (by simp [appeared,origin]) (Or.inl (by simp [appeared,origin];omega))
    · rw [parents x y (by omega)]
      cases h : vertical x y <;>
        simp only [Bool.false_eq_true,ite_true,ite_false] <;> exact appeared_next _ _ _

end OpenMath.A336532.LocalGrowth
end

/- CentreTiles -/
section
namespace OpenMath.A336532.CentreTiles

/-- Clock 0 denotes a centre that is absent. -/
def shift (delay t : ℕ) : ℕ := if t=0 then 0 else delay+t

/-- Quarter-window after four stages, in coordinates of the toothpick centres. -/
def base (x y : ℤ) : ℕ :=
  if x=0 ∧ y=0 then 1 else if x=0 ∧ y=1 then 2 else
  if x=1 ∧ y=1 then 3 else if x=1 ∧ y=2 then 4 else 0

def expand (l : ℕ) (q : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ :=
  let L : ℤ := l
  if x<0 ∨ y<0 ∨ 2*L≤x ∨ 2*L<y then 0
  else if x<L ∧ y≤L then q x y
  else if L≤y then
    if x=0 then 0 else shift (2*l) (q |x-L| (y-L))
  else if y=0 then 0 else shift (2*l-1) (q (L-y) (x-L+1))

def clock : ℕ → ℤ → ℤ → ℕ
  | 0 => base
  | k+1 => expand (2^(k+1)) (clock k)

def mirrored (q : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ := q |x| |y|

@[simp] theorem shift_zero (d : ℕ) : shift d 0 = 0 := by simp [shift]

theorem shift_shift (a b t : ℕ) : shift a (shift b t) = shift (a+b) t := by
  unfold shift
  split_ifs <;> omega

theorem shift_parents (d a b : ℕ) :
    LocalGrowth.fromParents (shift d a) (shift d b) = shift d (LocalGrowth.fromParents a b) := by
  unfold shift LocalGrowth.fromParents
  simp only [min_def]
  split_ifs <;> omega

end OpenMath.A336532.CentreTiles
end

/- TileRule -/
section
namespace OpenMath.A336532.CentreTiles

open LocalGrowth

def parents (q : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ :=
  if (x+y)%2=0 then fromParents (q (x-1) y) (q (x+1) y)
  else fromParents (q x (y-1)) (q x (y+1))

def Fits (l : ℕ) (q : ℤ → ℤ → ℕ) : Prop :=
  ∀ x y, 0<x → x<(l:ℤ) → 0<y → y≤(l:ℤ) → q x y = parents q x y

theorem parents_comm (a b : ℕ) : fromParents a b = fromParents b a := by
  unfold fromParents
  simp only [min_def]
  split_ifs <;> omega

theorem fits_base : Fits 2 base := by
  intro x y hx hx' hy hy'
  change x<2 at hx'
  change y≤2 at hy'
  interval_cases x; interval_cases y <;> decide

/-- At a nonzero previously born centre, a hitherto absent parent whose
first appearance is later than its birth cannot affect the time equation. -/
theorem later_parent {a b : ℕ} (old : 0 < fromParents a 0)
    (h : b=0 ∨ fromParents a 0 ≤ b) : fromParents a b = fromParents a 0 := by
  unfold fromParents at *
  simp only [min_def] at *
  split_ifs at * <;> omega

end OpenMath.A336532.CentreTiles
end

/- TileBoundary -/
section
namespace OpenMath.A336532.CentreTiles

structure Border (l : ℕ) (q : ℤ → ℤ → ℕ) : Prop where
  left : ∀ (y : ℤ), q 0 y = if y=0 then 1 else if y=1 then 2 else 0
  bottom : ∀ (x : ℤ), q x 0 = if x=0 then 1 else 0
  top : ∀ (x : ℤ), 0 ≤ x → x < l → q x l = if x%2=1 then 2*l else 0
  right : ∀ (y : ℤ), 0 ≤ y → y < l → q ((l:ℤ)-1) y = if y%2=1 then 2*l-1 else 0
  seam : ∀ (z : ℤ), 0 ≤ z → z < l → q 1 (z+1) = shift 1 (q z 1)
  bound : ∀ (x y : ℤ), q x y ≤ 2*l
  outside : ∀ (x y : ℤ), x < 0 ∨ y < 0 ∨ (l:ℤ) ≤ x ∨ (l:ℤ) < y → q x y = 0

private theorem base_border : Border 2 base := by
  constructor
  · intro y
    simp [base]
  · intro x
    simp [base]
  · intro x hx hx'
    interval_cases x <;> decide
  · intro y hy hy'
    interval_cases y <;> decide
  · intro z hz hz'
    interval_cases z <;> decide
  · intro x y
    simp only [base]
    split_ifs <;> decide
  · intro x y h
    simp only [base]
    split_ifs <;> omega

theorem old_part {l : ℕ} {q : ℤ → ℤ → ℕ} {x y : ℤ}
    (hx : 0 ≤ x) (hx' : x < l) (hy : 0 ≤ y) (hy' : y ≤ l) : expand l q x y = q x y := by
  dsimp only [expand]
  split_ifs <;> first | rfl | omega

theorem upper_part {l : ℕ} {q : ℤ → ℤ → ℕ} {x y : ℤ}
    (hx : 0 < x) (hx' : x < 2*(l:ℤ)) (hy : (l:ℤ) ≤ y) (hy' : y ≤ 2*(l:ℤ))
    (skip : (l:ℤ) ≤ x ∨ (l:ℤ) < y) :
    expand l q x y = shift (2*l) (q |x-(l:ℤ)| (y-(l:ℤ))) := by
  dsimp only [expand]
  split_ifs <;> first | rfl | omega

theorem turned_part {l : ℕ} {q : ℤ → ℤ → ℕ} {x y : ℤ}
    (hx : (l:ℤ) ≤ x) (hx' : x < 2*(l:ℤ)) (hy : 0 < y) (hy' : y < l) :
    expand l q x y = shift (2*l-1) (q ((l:ℤ)-y) (x-(l:ℤ)+1)) := by
  dsimp only [expand]
  split_ifs <;> first | rfl | omega

private theorem border_double {l : ℕ} {q : ℤ → ℤ → ℕ} (hl : 2 ≤ l)
    (heven : (l:ℤ)%2=0) (h : Border l q) : Border (2*l) (expand l q) := by
  constructor
  · intro y
    dsimp only [expand]
    simp only [h.left]
    split_ifs <;> omega
  · intro x
    dsimp only [expand]
    simp only [h.bottom]
    split_ifs <;> omega
  · intro x hx hx'
    push_cast at hx' ⊢
    by_cases hzero : x=0
    · subst x
      dsimp only [expand]
      split_ifs <;> omega
    · rw [upper_part (by omega) (by omega) (by omega) (by omega) (by omega)]
      have habs : |x-(l:ℤ)| < l := abs_lt.mpr ⟨by omega,by omega⟩
      have hy : 2*(l:ℤ)-(l:ℤ) = (l:ℤ) := by omega
      rw [hy,h.top _ (abs_nonneg _) habs]
      have parity : |x-(l:ℤ)| % 2 = x%2 := by
        by_cases hpos : 0 ≤ x-(l:ℤ)
        · rw [abs_of_nonneg hpos]; omega
        · rw [abs_of_neg (by omega : x-(l:ℤ)<0)]; omega
      rw [parity]
      simp only [shift]
      split_ifs <;> omega
  · intro y hy hy'
    push_cast at hy' ⊢
    by_cases hhigh : (l:ℤ) ≤ y
    · rw [upper_part (by omega) (by omega) hhigh (by omega) (by omega)]
      have ha : |2*(l:ℤ)-1-(l:ℤ)| = (l:ℤ)-1 := by rw [abs_of_nonneg (by omega)]; omega
      rw [ha,h.right _ (by omega) (by omega)]
      have hp : (y-(l:ℤ))%2 = y%2 := by omega
      rw [hp]
      simp only [shift]
      split_ifs <;> omega
    · by_cases hz : y=0
      · subst y
        dsimp only [expand]
        split_ifs <;> omega
      · rw [turned_part (by omega) (by omega) (by omega) (by omega)]
        have ha : 2*(l:ℤ)-1-(l:ℤ)+1 = (l:ℤ) := by omega
        rw [ha,h.top _ (by omega) (by omega)]
        have hp : ((l:ℤ)-y)%2 = y%2 := by omega
        rw [hp]
        simp only [shift]
        split_ifs <;> omega
  · intro z hz hz'
    push_cast at hz'
    by_cases small : z < (l:ℤ)
    · rw [old_part (by omega) (by omega) (by omega) (by omega),
        old_part hz small (by omega) (by omega)]
      exact h.seam _ hz small
    · rw [upper_part (by omega) (by omega) (by omega) (by omega) (by omega),
        turned_part (by omega) (by omega) (by omega) (by omega), shift_shift]
      have ha : |1-(l:ℤ)| = (l:ℤ)-1 := by rw [abs_of_nonpos (by omega)]; omega
      have hb : z+1-(l:ℤ) = z-(l:ℤ)+1 := by omega
      rw [ha,hb,show 1+(2*l-1) = 2*l by omega]
  · intro x y
    have hold := h.bound x y
    have hup := h.bound |x-(l:ℤ)| (y-(l:ℤ))
    have hturn := h.bound ((l:ℤ)-y) (x-(l:ℤ)+1)
    dsimp only [expand,shift]
    split_ifs <;> omega
  · intro x y ho
    push_cast at ho
    dsimp only [expand]
    rw [if_pos ho]

theorem clock_border (k : ℕ) : Border (2^(k+1)) (clock k) := by
  induction k with
  | zero => exact base_border
  | succ k ih =>
    rw [pow_succ']
    apply border_double _ _ ih
    · rw [pow_succ]
      have pos : 0 < 2^k := by positivity
      omega
    · push_cast
      rw [pow_succ]
      omega

theorem clock_left (k : ℕ) (y : ℤ) : clock k 0 y = if y=0 then 1 else if y=1 then 2 else 0 :=
  (clock_border k).left y

theorem clock_bottom (k : ℕ) (x : ℤ) : clock k x 0 = if x=0 then 1 else 0 :=
  (clock_border k).bottom x

theorem clock_top (k : ℕ) (x : ℤ) (hx : 0 ≤ x) (hx' : x < ((2^(k+1) : ℕ) : ℤ)) :
    clock k x (2^(k+1) : ℕ) = if x%2=1 then 2*2^(k+1) else 0 := (clock_border k).top x hx hx'

theorem clock_right (k : ℕ) (y : ℤ) (hy : 0 ≤ y) (hy' : y < ((2^(k+1) : ℕ) : ℤ)) :
    clock k (((2^(k+1) : ℕ) : ℤ)-1) y = if y%2=1 then 2*2^(k+1)-1 else 0 :=
  (clock_border k).right y hy hy'

theorem clock_seam (k : ℕ) (z : ℤ) (hz : 0 ≤ z) (hz' : z < ((2^(k+1) : ℕ) : ℤ)) :
    clock k 1 (z+1) = shift 1 (clock k z 1) := (clock_border k).seam z hz hz'

theorem clock_bound (k : ℕ) (x y : ℤ) : clock k x y ≤ 2*2^(k+1) := (clock_border k).bound x y

theorem clock_outside (k : ℕ) (x y : ℤ)
    (h : x<0 ∨ y<0 ∨ ((2^(k+1) : ℕ) : ℤ)≤x ∨ ((2^(k+1) : ℕ) : ℤ)<y) :
    clock k x y = 0 := (clock_border k).outside x y h

end OpenMath.A336532.CentreTiles
end

/- TileUpper -/
section
namespace OpenMath.A336532.CentreTiles

open LocalGrowth

/-- Reflect the time equation across the vertical axis of the source copy. -/
theorem signed_x_rule {l : ℕ} {q : ℤ → ℤ → ℕ} (hq : Fits l q) (ed : Border l q)
    (u v : ℤ) (hu : |u|<(l:ℤ)) (hv : 0<v) (hv' : v≤(l:ℤ)) :
    q |u| v = parents (fun x y => q |x| y) u v := by
  rcases lt_trichotomy u 0 with hn|rfl|hp
  · have h := hq (-u) v (by omega) (by simpa [abs_of_neg hn] using hu) hv hv'
    have e : (-u+v)%2=0 ↔ (u+v)%2=0 := by omega
    rw [abs_of_neg hn]
    simp only [parents,e] at h ⊢
    rw [abs_of_neg hn,abs_of_nonpos (by omega : u-1≤0),abs_of_nonpos (by omega : u+1≤0)]
    rw [show -(u-1)=-u+1 by omega, show -(u+1)=-u-1 by omega]
    by_cases par : (u+v)%2=0
    · simpa [par,parents_comm (q (-u-1) v) (q (-u+1) v)] using h
    · simpa [par] using h
  · simp only [abs_zero,parents,zero_add,ed.left]
    by_cases par : v%2=0
    · simp [par,show v≠0 by omega,show v≠1 by omega,fromParents]
    · simp only [if_neg par]
      unfold fromParents
      split_ifs <;> omega
  · have h := hq u v hp (by simpa [abs_of_pos hp] using hu) hv hv'
    simpa [parents,abs_of_pos hp,abs_of_nonneg (by omega : 0≤u-1),
      abs_of_nonneg (by omega : 0≤u+1)] using h

theorem upper_value {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q)
    {x y : ℤ} (hx : 0≤x) (hx' : x≤2*(l:ℤ)) (hy : (l:ℤ)<y) :
    expand l q x y = shift (2*l) (q |x-(l:ℤ)| (y-l)) := by
  rw [expand]
  split_ifs with bound old top axis
  · rw [ed.outside,shift_zero]
    rcases bound with h|h|h|h
    · omega
    · omega
    · have eq : x=2*(l:ℤ) := by omega
      subst x
      rw [show 2*(l:ℤ)-l=l by omega,abs_of_nonneg (by positivity)]
      omega
    · omega
  · omega
  · subst x
    rw [zero_sub,abs_neg,abs_of_nonneg (by positivity : (0:ℤ)≤l),ed.outside,shift_zero]
    omega
  · rfl
  · omega
  · omega

theorem upper_even_seam {l : ℕ} {q : ℤ → ℤ → ℕ} (ed : Border l q)
    {x : ℤ} (hx : 0<x) (hx' : x<2*(l:ℤ)) (he : x%2=0) :
    expand l q x l = shift (2*l) (q |x-(l:ℤ)| 0) := by
  rw [expand]
  split_ifs with bound old top axis
  · omega
  · rw [ed.top x (by omega) old.1, ed.bottom]
    have h : |x-(l:ℤ)| ≠ 0 := by simp; omega
    simp [he,h,shift]
  · omega
  · simp
  · omega
  · omega

theorem upper_rule {l : ℕ} {q : ℤ → ℤ → ℕ} (ih : Fits l q) (ed : Border l q)
    (even : (l:ℤ)%2=0) {x y : ℤ}
    (hx : 0<x) (hx' : x<2*(l:ℤ)) (hy : (l:ℤ)<y) (hy' : y≤2*(l:ℤ)) :
    expand l q x y = parents (expand l q) x y := by
  have u := signed_x_rule ih ed (x-l) (y-l) (abs_lt.mpr (by omega)) (by omega) (by omega)
  have par : ((x-(l:ℤ))+(y-l))%2=0 ↔ (x+y)%2=0 := by omega
  simp only [parents,par] at u ⊢
  rw [upper_value ed (by omega) (by omega) hy]
  by_cases hv : (x+y)%2=0
  · simp only [if_pos hv] at u ⊢
    rw [upper_value ed (x := x-1) (by omega) (by omega) hy,
        upper_value ed (x := x+1) (by omega) (by omega) hy,shift_parents,u]
    rw [show x-1-(l:ℤ)=x-l-1 by omega, show x+1-(l:ℤ)=x-l+1 by omega]
  · simp only [if_neg hv] at u ⊢
    have low : expand l q x (y-1) = shift (2*l) (q |x-(l:ℤ)| ((y-1)-l)) := by
      by_cases h : y-1=(l:ℤ)
      · rw [h,sub_self]
        exact upper_even_seam ed hx hx' (by omega)
      · exact upper_value ed (by omega) (by omega) (by omega)
    rw [low,upper_value ed (y := y+1) (by omega) (by omega) (by omega),shift_parents,u]
    congr 3 <;> omega

end OpenMath.A336532.CentreTiles
end

/- CentreLimit -/
section
namespace OpenMath.A336532.CentreTiles

open LocalGrowth

theorem below_width (k : ℕ) : k < 2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem clock_stable {a b : ℕ} (hab : a≤b) {u v : ℤ} (hu : 0≤u) (hv : 0≤v)
    (hu' : u<((2^(a+1):ℕ):ℤ)) (hv' : v≤((2^(a+1):ℕ):ℤ)) :
    clock b u v = clock a u v := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have le : 2^(a+1) ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [clock,old_part hu (by exact_mod_cast lt_of_lt_of_le hu' (Int.ofNat_le.mpr le)) hv
      (le_trans hv' (Int.ofNat_le.mpr le)),ih]

/-- In any dyadic window containing a point the centre clock has stabilized. -/
def birth (x y : ℤ) : ℕ := clock (x.natAbs+y.natAbs) |x| |y|

theorem birth_in_window (k : ℕ) {x y : ℤ}
    (hx : |x| < ((2^(k+1):ℕ):ℤ)) (hy : |y| ≤ ((2^(k+1):ℕ):ℤ)) :
    birth x y = clock k |x| |y| := by
  let a := x.natAbs+y.natAbs
  change clock a _ _ = clock k _ _
  rcases le_total k a with h|h
  · exact clock_stable h (abs_nonneg _) (abs_nonneg _) hx hy
  · have bound := below_width a
    have hu : |x| < ((2^(a+1):ℕ):ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast (show x.natAbs < 2^(a+1) by dsimp [a] at *; omega)
    have hv : |y| ≤ ((2^(a+1):ℕ):ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast (show y.natAbs ≤ 2^(a+1) by dsimp [a] at *; omega)
    exact (clock_stable h (abs_nonneg _) (abs_nonneg _) hu hv).symm

@[simp] theorem birth_neg_x (x y : ℤ) : birth (-x) y = birth x y := by simp [birth]
@[simp] theorem birth_neg_y (x y : ℤ) : birth x (-y) = birth x y := by simp [birth]
@[simp] theorem birth_axis_y (y : ℤ) :
    birth 0 y = if y=0 then 1 else if |y|=1 then 2 else 0 := by
  simp only [birth,abs_zero,clock_left,abs_eq_zero]
@[simp] theorem birth_axis_x (x : ℤ) : birth x 0 = if x=0 then 1 else 0 := by
  simp [birth,clock_bottom]

private theorem parents_neg_x (x y : ℤ) :
    parents birth (-x) y = parents birth x y := by
  have hp : (-x+y)%2=0 ↔ (x+y)%2=0 := by omega
  simp only [parents,hp,birth_neg_x]
  rw [show -x-1 = -(x+1) by omega,show -x+1 = -(x-1) by omega]
  simp only [birth_neg_x]
  rw [parents_comm (birth (x+1) y) (birth (x-1) y)]

private theorem parents_neg_y (x y : ℤ) :
    parents birth x (-y) = parents birth x y := by
  have hp : (x+ -y)%2=0 ↔ (x+y)%2=0 := by omega
  simp only [parents,hp,birth_neg_y]
  rw [show -y-1 = -(y+1) by omega,show -y+1 = -(y-1) by omega]
  simp only [birth_neg_y]
  rw [parents_comm (birth x (y+1)) (birth x (y-1))]

private theorem birth_axis_rule (x y : ℤ) (xn : 0≤x) (yn : 0≤y)
    (hx : x=0 ∨ y=0) (hne : x≠0 ∨ y≠0) : birth x y = parents birth x y := by
  rcases hx with rfl|rfl
  · have h : y ≠ 0 := by omega
    by_cases even : y%2=0
    · have e : birth (-1) y=birth 1 y := birth_neg_x 1 y
      simp [parents,even,e,fromParents,h,abs_of_nonneg yn,show y≠1 by omega]
    · by_cases h₁ : y=1
      · subst y
        norm_num [parents,fromParents]
      · have lo : 2≤y-1 := by omega
        have hi : 2≤y+1 := by omega
        simp [parents,even,fromParents,h,h₁,abs_of_nonneg yn, abs_of_nonneg (by omega : 0≤y-1),
          abs_of_nonneg (by omega : 0≤y+1),show y-1≠0 by omega,show y+1≠0 by omega,
          show y-1≠1 by omega,show y+1≠1 by omega]
  · have h : x ≠ 0 := by omega
    by_cases even : x%2=0
    · simp [parents,even,fromParents,h,show x-1≠0 by omega,show x+1≠0 by omega]
    · have e : birth x (-1) = birth x 1 := birth_neg_y x 1
      simp [parents,even,h,e,fromParents]

theorem birth_parents_of_fits (all : ∀k, Fits (2^(k+1)) (clock k)) (x y : ℤ)
    (hne : x≠0 ∨ y≠0) : birth x y = parents birth x y := by
  suffices pos : ∀u v : ℤ, 0≤u → 0≤v → (u≠0 ∨ v≠0) → birth u v = parents birth u v by
    have h := pos |x| |y| (abs_nonneg _) (abs_nonneg _) (by simpa using hne)
    rcases abs_cases x with ⟨hx,_⟩|⟨hx,_⟩ <;> rcases abs_cases y with ⟨hy,_⟩|⟨hy,_⟩ <;>
      simpa only [hx,hy,birth_neg_x,birth_neg_y,parents_neg_x,parents_neg_y] using h
  intro u v hu hv nonzero
  by_cases axes : u=0 ∨ v=0
  · exact birth_axis_rule _ _ hu hv axes nonzero
  let k := u.natAbs+v.natAbs+4
  let l := 2^(k+1)
  have e : ((u.natAbs:ℕ):ℤ)=u := by simp [abs_of_nonneg hu]
  have f : ((v.natAbs:ℕ):ℤ)=v := by simp [abs_of_nonneg hv]
  have hw : (k:ℤ)<(l:ℤ) := by exact_mod_cast below_width k
  have sumk : (k:ℤ) = u+v+4 := by simp only [k,Nat.cast_add,Nat.cast_ofNat,e,f]
  have uk : u+1<(l:ℤ) := by omega
  have vk : v+1≤(l:ℤ) := by omega
  have within (a b : ℤ) (ha : 0≤a) (ha' : a<(l:ℤ)) (hb : 0≤b) (hb' : b≤(l:ℤ)) :
      birth a b = clock k a b := by
    have h := birth_in_window k (x := a) (y := b)
    rw [abs_of_nonneg ha,abs_of_nonneg hb] at h
    exact h ha' hb'
  simp only [parents]
  rw [within u v hu (by omega) hv (by omega),
    within (u-1) v (by omega) (by omega) hv (by omega),
    within (u+1) v (by omega) uk hv (by omega),
    within u (v-1) hu (by omega) (by omega) (by omega),
    within u (v+1) hu (by omega) (by omega) vk]
  exact all k u v (by omega) (by omega) (by omega) (by omega)

end OpenMath.A336532.CentreTiles
end

/- TileOld -/
section
namespace OpenMath.A336532.CentreTiles

open LocalGrowth

private theorem delayed {d t : ℕ} : shift d t = 0 ∨ d ≤ shift d t := by
  by_cases h : t=0 <;> simp [shift,h]

/-- In the inherited rectangle only the old top and right have a new parent.
Any new parent there is born too late to change the older centre. -/
private theorem old_rule {l : ℕ} {q : ℤ → ℤ → ℕ} (hl : 2 ≤ l)
    (ev : (l:ℤ)%2=0) (ih : Fits l q)
    (top : ∀ z : ℤ, 0≤z → z<l → q z l = if z%2=1 then 2*l else 0)
    (right : ∀ z : ℤ, 0≤z → z<l → q ((l:ℤ)-1) z = if z%2=1 then 2*l-1 else 0)
    (outside : ∀ a b : ℤ, a<0 ∨ b<0 ∨ (l:ℤ)≤a ∨ (l:ℤ)<b → q a b = 0)
    (x y : ℤ) (hx : 0<x) (hx' : x<l) (hy : 0<y) (hy' : y≤l) :
    expand l q x y = parents (expand l q) x y := by
  rw [old_part (by omega) hx' (by omega) hy']
  have old := ih x y hx hx' hy hy'
  by_cases par : (x+y)%2=0
  · simp only [parents,if_pos par] at old ⊢
    rw [old_part (by omega) (by omega) (by omega) hy']
    by_cases inside : x+1 < l
    · rw [old_part (by omega) inside (by omega) hy']
      exact old
    · have corner : x=(l:ℤ)-1 := by omega
      have yodd : y%2=1 := by omega
      have ylt : y<l := by omega
      have value : q x y = 2*l-1 := by rw [corner,right y (by omega) ylt,if_pos yodd]
      rw [outside (x+1) y (by omega)] at old
      rw [turned_part (by omega) (by omega) hy ylt]
      have hb := delayed (d:=2*l-1) (t:=q ((l:ℤ)-y) (x+1-(l:ℤ)+1))
      exact old.trans (later_parent (by omega) (by omega)).symm
  · simp only [parents,if_neg par] at old ⊢
    rw [old_part (by omega) hx' (by omega) (by omega)]
    by_cases inside : y+1 ≤ l
    · rw [old_part (by omega) hx' (by omega) inside]
      exact old
    · have edge : y=(l:ℤ) := by omega
      have xodd : x%2=1 := by omega
      have value : q x y = 2*l := by rw [edge,top x (by omega) hx',if_pos xodd]
      rw [outside x (y+1) (by omega)] at old
      rw [upper_part hx (by omega) (by omega) (by omega) (by omega)]
      have hb := delayed (d:=2*l) (t:=q |x-(l:ℤ)| (y+1-(l:ℤ)))
      exact old.trans (later_parent (by omega) (by omega)).symm

private theorem seam_rule {l : ℕ} {q : ℤ → ℤ → ℕ}
    (hl : 2≤l) (ev : (l:ℤ)%2=0)
    (bottom : ∀ z : ℤ, q z 0 = if z=0 then 1 else 0)
    (top : ∀ z : ℤ, 0≤z → z<l → q z l = if z%2=1 then 2*l else 0)
    (seam : ∀ z : ℤ, 0≤z → z<l → q 1 (z+1) = shift 1 (q z 1))
    (x : ℤ) (hx : (l:ℤ)≤x) (hx' : x<2*(l:ℤ)) :
    expand l q x l = parents (expand l q) x l := by
  have empty : ∀ z : ℤ, (l:ℤ)<z → expand l q z l = 0 := by
    intro z hz
    by_cases inside : z<2*(l:ℤ)
    · rw [upper_part (by omega) inside (by omega) (by omega) (by omega),sub_self,bottom,
        if_neg (abs_ne_zero.mpr (by omega)),shift_zero]
    · dsimp only [expand]
      rw [if_pos (by omega)]
  by_cases mid : x=(l:ℤ)
  · subst x
    have par : ((l:ℤ)+l)%2=0 := by omega
    rw [upper_part (by omega) (by omega) (by omega) (by omega) (by omega),
      sub_self,abs_zero,bottom,if_pos rfl,parents,if_pos par,
      old_part (by omega) (by omega) (by omega) (by omega),
      top _ (by omega) (by omega),if_pos (by omega),empty _ (by omega)]
    simp only [shift,fromParents]
    split_ifs <;> omega
  · rw [empty x (by omega)]
    by_cases par : (x+(l:ℤ))%2=0
    · rw [parents,if_pos par,empty _ (by omega),empty _ (by omega)]
      simp [fromParents]
    · rw [parents,if_neg par,turned_part hx hx' (by omega) (by omega),
        upper_part (by omega) hx' (by omega) (by omega) (by omega)]
      rw [show (l:ℤ)-((l:ℤ)-1)=1 by omega,show (l:ℤ)+1-(l:ℤ)=1 by omega,
        abs_of_nonneg (by omega),seam (x-(l:ℤ)) (by omega) (by omega),shift_shift,
        show 2*l-1+1=2*l by omega]
      simp [fromParents]

theorem tile_old (k : ℕ) (ih : Fits (2^(k+1)) (clock k))
    (x y : ℤ) (hx : 0<x) (hx' : x<((2^(k+1):ℕ):ℤ))
    (hy : 0<y) (hy' : y≤((2^(k+1):ℕ):ℤ)) :
    expand (2^(k+1)) (clock k) x y = parents (expand (2^(k+1)) (clock k)) x y := by
  apply old_rule _ _ ih (clock_top k) (clock_right k) (clock_outside k) x y hx hx' hy hy'
  · rw [pow_succ]
    have pos : 0 < 2^k := by positivity
    omega
  · push_cast
    rw [pow_succ]
    omega

theorem tile_seam (k : ℕ) (x : ℤ) (hx : ((2^(k+1):ℕ):ℤ)≤x)
    (hx' : x<2*((2^(k+1):ℕ):ℤ)) :
    expand (2^(k+1)) (clock k) x (2^(k+1):ℕ) =
      parents (expand (2^(k+1)) (clock k)) x (2^(k+1):ℕ) := by
  apply seam_rule _ _ (clock_bottom k) (clock_top k) (clock_seam k) x hx hx'
  · rw [pow_succ]
    have pos : 0 < 2^k := by positivity
    omega
  · push_cast
    rw [pow_succ]
    omega

end OpenMath.A336532.CentreTiles
end

/- TileTurned -/
section
namespace OpenMath.A336532.CentreTiles

/-- The quarter-turn interchanges the two parent directions. At the four
extremities we identify the neighbouring old, upper, and exterior clocks. -/
theorem turned_rule {l : ℕ} {q : ℤ → ℤ → ℕ} (ih : Fits l q) (ed : Border l q)
    (hl : 2 ≤ l) (heven : (l:ℤ)%2 = 0) {x y : ℤ} (hx : (l:ℤ) ≤ x)
    (hx' : x < 2*(l:ℤ)) (hy : 0 < y) (hy' : y < l) :
    expand l q x y = parents (expand l q) x y := by
  let u : ℤ := l-y
  let v : ℤ := x-l+1
  have hu : u = (l:ℤ)-y := rfl
  have hv : v = x-(l:ℤ)+1 := rfl
  have source := ih u v (by omega) (by omega) (by omega) (by omega)
  rw [turned_part hx hx' hy hy', ←hu, ←hv, source]
  by_cases even : (x+y)%2 = 0
  · have west : expand l q (x-1) y = shift (2*l-1) (q u (v-1)) := by
      by_cases h : x = l
      · subst x
        rw [old_part (by omega) (by omega) (by omega) (by omega),
          ed.right y (by omega) hy', if_neg (by omega),
          show v-1=0 by omega, ed.bottom u, if_neg (by omega)]
        rfl
      · rw [turned_part (by omega) (by omega) hy hy', ←hu,
          show x-1-(l:ℤ)+1=v-1 by omega]
    have east : expand l q (x+1) y = shift (2*l-1) (q u (v+1)) := by
      by_cases h : x+1 < 2*(l:ℤ)
      · rw [turned_part (by omega) h hy hy', ←hu, show x+1-(l:ℤ)+1=v+1 by omega]
      · dsimp only [expand]
        rw [if_pos (by omega), ed.outside u (v+1) (by omega)]
        rfl
    simp only [parents, if_pos even, if_neg (show (u+v)%2 ≠ 0 by omega), west, east,
      shift_parents]
  · have south : expand l q x (y-1) = shift (2*l-1) (q (u+1) v) := by
      by_cases h : 0 < y-1
      · rw [turned_part hx hx' h (by omega), ←hv, show (l:ℤ)-(y-1)=u+1 by omega]
      · rw [show y-1=0 by omega, ed.outside (u+1) v (by omega)]
        dsimp only [expand]
        split_ifs <;> first | rfl | omega
    have north : expand l q x (y+1) = shift (2*l-1) (q (u-1) v) := by
      by_cases h : y+1 < l
      · rw [turned_part hx hx' (by omega) h, ←hv, show (l:ℤ)-(y+1)=u-1 by omega]
      · rw [show y+1=(l:ℤ) by omega,
          upper_part (by omega) hx' (by omega) (by omega) (Or.inl hx),
          sub_self, abs_of_nonneg (by omega), ed.bottom, show u-1=0 by omega, ed.left]
        unfold shift
        split_ifs <;> omega
    simp only [parents, if_neg even, if_pos (show (u+v)%2=0 by omega), south, north,
      shift_parents]
    rw [parents_comm (q (u-1) v) (q (u+1) v)]

end OpenMath.A336532.CentreTiles
end

/- CentreDynamics -/
section
namespace OpenMath.A336532.CentreTiles

open LocalGrowth

theorem clock_fits (k : ℕ) : Fits (2^(k+1)) (clock k) := by
  induction k with
  | zero => exact fits_base
  | succ k ih =>
    let l := 2^(k+1)
    have size : 2 ≤ l := by
      dsimp [l]
      rw [pow_succ]
      have h : 0<2^k := by positivity
      omega
    have even : (l:ℤ)%2=0 := by dsimp [l]; rw [pow_succ]; omega
    rw [pow_succ']
    intro x y hx hx' hy hy'
    change x < ((2*l:ℕ):ℤ) at hx'
    change y ≤ ((2*l:ℕ):ℤ) at hy'
    push_cast at hx' hy'
    change expand l (clock k) x y = parents (expand l (clock k)) x y
    rcases lt_trichotomy y (l:ℤ) with below|rfl|above
    · by_cases old : x < (l:ℤ)
      · exact tile_old k ih x y hx old hy below.le
      · exact turned_rule ih (clock_border k) size even (by omega) hx' hy below
    · by_cases old : x < (l:ℤ)
      · exact tile_old k ih x _ hx old hy le_rfl
      · exact tile_seam k x (by omega) hx'
    · exact upper_rule ih (clock_border k) even hx hx' above hy'

/-- Every proposed centre time is the true growth time for the official automaton. -/
theorem clock_correct (n : ℕ) (x y : ℤ) :
    appeared (birth x y) n ↔ occupied n x y := by
  apply birth_table_correct
  · simp
  · intro u v h
    simpa [parents,vertical] using birth_parents_of_fits clock_fits u v h

end OpenMath.A336532.CentreTiles
end

/- WallClock -/
section
namespace OpenMath.A336532.WallClock

open OpenMath.A211008.OrdinarySource LocalGrowth

/-- Select the unique endpoint in the orientation class of the unit edge. -/
def vCentre (x y : ℤ) : Point := if (x+y)%2=0 then (x,y) else (x,y+1)
def hCentre (x y : ℤ) : Point := if (x+y)%2=0 then (x+1,y) else (x,y)

private theorem vertical_candidates (T : Set Toothpick) (x y : ℤ) :
    IsWall T (x,y) (x,y+1) ↔ ((x,y),true) ∈ T ∨ ((x,y+1),true) ∈ T := by
  constructor
  · rintro ⟨⟨p,b⟩,ht,⟨rfl,ep⟩|⟨rfl,ep⟩⟩ <;> cases b <;>
      simp [IsEndpoint,axis,Prod.ext_iff] at ep <;> tauto
  · rintro (h|h)
    · exact ⟨_,h, Or.inl ⟨rfl,Or.inl (by simp [axis])⟩⟩
    · exact ⟨_,h, Or.inr ⟨rfl,Or.inr (by simp [axis])⟩⟩

private theorem horizontal_candidates (T : Set Toothpick) (x y : ℤ) :
    IsWall T (x,y) (x+1,y) ↔ ((x,y),false) ∈ T ∨ ((x+1,y),false) ∈ T := by
  constructor
  · rintro ⟨⟨p,b⟩,ht,⟨rfl,ep⟩|⟨rfl,ep⟩⟩ <;> cases b <;>
      simp [IsEndpoint,axis,Prod.ext_iff] at ep <;> tauto
  · rintro (h|h)
    · exact ⟨_,h, Or.inl ⟨rfl,Or.inl (by simp [axis])⟩⟩
    · exact ⟨_,h, Or.inr ⟨rfl,Or.inr (by simp [axis])⟩⟩

theorem vertical_wall_iff (n : ℕ) (x y : ℤ) :
    IsWall (toothpicks n) (x,y) (x,y+1) ↔ occupied n (vCentre x y).1 (vCentre x y).2 := by
  rw [vertical_candidates, mem_iff, mem_iff]
  by_cases h : (x+y)%2=0
  · have h' : (x+(y+1))%2 ≠ 0 := by omega
    simp [vertical,h,h',vCentre]
  · have h' : (x+(y+1))%2 = 0 := by omega
    simp [vertical,h,h',vCentre]

theorem horizontal_wall_iff (n : ℕ) (x y : ℤ) :
    IsWall (toothpicks n) (x,y) (x+1,y) ↔ occupied n (hCentre x y).1 (hCentre x y).2 := by
  rw [horizontal_candidates, mem_iff, mem_iff]
  by_cases h : (x+y)%2=0
  · have h' : (x+1+y)%2 ≠ 0 := by omega
    simp [vertical,h,h',hCentre]
  · have h' : (x+1+y)%2 = 0 := by omega
    simp [vertical,h,h',hCentre]

/-- A wall clock is zero for a permanently absent side. -/
def vTime (birth : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ := birth (vCentre x y).1 (vCentre x y).2
def hTime (birth : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ := birth (hCentre x y).1 (hCentre x y).2

def Correct (birth : ℤ → ℤ → ℕ) : Prop :=
  ∀ n x y, appeared (birth x y) n ↔ occupied n x y

theorem v_wall_clock {birth : ℤ → ℤ → ℕ} (hc : Correct birth) (n : ℕ) (x y : ℤ) :
    IsWall (toothpicks n) (x,y) (x,y+1) ↔ appeared (vTime birth x y) n :=
  (vertical_wall_iff _ _ _).trans (hc _ _ _).symm

theorem h_wall_clock {birth : ℤ → ℤ → ℕ} (hc : Correct birth) (n : ℕ) (x y : ℤ) :
    IsWall (toothpicks n) (x,y) (x+1,y) ↔ appeared (hTime birth x y) n :=
  (horizontal_wall_iff _ _ _).trans (hc _ _ _).symm


end OpenMath.A336532.WallClock
end

/- OrdinaryFaces -/
section
namespace OpenMath.A211008.OrdinaryFaces
open OMA.S_oeis_a211008
open OpenMath.A336532
open OpenMath.A336532.WallClock (h_wall_clock v_wall_clock hTime vTime hCentre vCentre)
open LocalTemplate (Cell)

private theorem horizontal (n : ℕ) (x y : ℤ) :
    FaceModel.occupied CentreTiles.birth n (LocalTemplate.wall (x,y) (x+1,y)) =
    wall (teeth n) (x,y) (x+1,y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Ordinary.wall_iff, h_wall_clock CentreTiles.clock_correct]
  by_cases h : (x+y)%2 = 0
  · simp [FaceModel.occupied, LocalTemplate.wall, hTime, hCentre, h,
      OpenMath.A336532.LocalGrowth.appeared]
  · have h' : (x+y)%2 = 1 := by omega
    simp [FaceModel.occupied, LocalTemplate.wall, hTime, hCentre, h',
      OpenMath.A336532.LocalGrowth.appeared]

private theorem vertical (n : ℕ) (x y : ℤ) :
    FaceModel.occupied CentreTiles.birth n (LocalTemplate.wall (x,y) (x,y+1)) =
    wall (teeth n) (x,y) (x,y+1) := by
  apply Bool.eq_iff_iff.mpr
  rw [Ordinary.wall_iff, v_wall_clock CentreTiles.clock_correct]
  by_cases h : (x+y)%2 = 0 <;>
    simp [FaceModel.occupied, LocalTemplate.wall, vTime, vCentre, h,
      OpenMath.A336532.LocalGrowth.appeared]

theorem isFace_eq (n : ℕ) (q : Cell) :
    FaceModel.isFace CentreTiles.birth n q =
      rectangleAt (teeth n) (LocalTemplate.lower q) (!LocalTemplate.wide q) := by
  unfold FaceModel.isFace LocalTemplate.corners LocalTemplate.interior rectangleAt
  generalize LocalTemplate.lower q = p
  rcases p with ⟨x,y⟩
  cases LocalTemplate.wide q <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp [LocalTemplate.plus, Prod.mk_add_mk, horizontal, vertical, and_assoc]

private theorem wall_contact {T : Finset Tooth} {p q : Point} (h : wall T p q = true) :
    p ∈ T.biUnion contacts := by
  obtain ⟨t,ht,h₁|h₂⟩ := (of_decide_eq_true h)
  · exact Finset.mem_biUnion.mpr ⟨t,ht, by simp [contacts, h₁.1]⟩
  · exact Finset.mem_biUnion.mpr ⟨t,ht, Finset.mem_insert_of_mem h₂.2⟩

theorem rectangleAt_corner {T : Finset Tooth} {p : Point} {v : Bool}
    (h : rectangleAt T p v = true) : p ∈ T.biUnion contacts := by
  simp only [rectangleAt,Bool.and_eq_true] at h
  exact wall_contact h.1.1.1.1.1.1

theorem isFace_corner {n : ℕ} {q : Cell} (h : FaceModel.isFace CentreTiles.birth n q = true) :
    LocalTemplate.lower q ∈ (teeth n).biUnion contacts :=
  rectangleAt_corner ((isFace_eq n q).symm.trans h)


/-- Encode a lower-left corner and a long-side orientation by twice the face centre. -/
def encode (r : Point × Bool) : Cell :=
  if r.2 then (2*r.1.1+1,2*r.1.2+2) else (2*r.1.1+2,2*r.1.2+1)

private def decode (c : Cell) : Point × Bool :=
  if c.1%2=0 then (((c.1-2)/2,(c.2-1)/2),false) else (((c.1-1)/2,(c.2-2)/2),true)

private theorem decode_encode (r : Point × Bool) : decode (encode r) = r := by
  obtain ⟨⟨x,y⟩,v⟩ := r
  cases v <;> simp [encode,decode]

private theorem encode_parity (r : Point × Bool) : (encode r).1%2 ≠ (encode r).2%2 := by
  obtain ⟨⟨x,y⟩,v⟩ := r
  cases v <;> simp [encode]

private theorem encode_decode (c : Cell) (h : c.1%2 ≠ c.2%2) : encode (decode c) = c := by
  rcases c with ⟨x,y⟩
  dsimp only at h
  by_cases hx : x%2=0 <;> simp [encode,decode,hx,Prod.ext_iff] <;> omega

private theorem face_decode (c : Cell) (h : c.1%2 ≠ c.2%2) :
    (LocalTemplate.lower (FaceModel.anchor c false), !LocalTemplate.wide (FaceModel.anchor c false))
      = decode c := by
  have hc := GeometryPair.anchor_center c h false
  have hd := GeometryPair.anchor_kind c h false
  unfold LocalTemplate.lower LocalTemplate.wide
  simp only [hc,hd]
  by_cases hx : c.1%2=0 <;> simp [FaceModel.slot,decode,hx]

/-- The ordinary face centres occurring at stage n, in doubled coordinates. -/
def centres (n : ℕ) : Set Cell := {c | c.1%2 ≠ c.2%2 ∧
  FaceModel.isFace CentreTiles.birth n (FaceModel.anchor c false) = true}

private def rectangles (n : ℕ) : Finset (Point × Bool) :=
  (((teeth n).biUnion contacts) ×ˢ (Finset.univ : Finset Bool)).filter
    (fun r => rectangleAt (teeth n) r.1 r.2)

private theorem mem_rectangles (n : ℕ) (r : Point × Bool) :
    r ∈ rectangles n ↔ rectangleAt (teeth n) r.1 r.2 = true := by
  simp only [rectangles,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true]
  exact ⟨And.right,fun h => ⟨rectangleAt_corner h,h⟩⟩

private theorem centres_image (n : ℕ) :
    ((rectangles n).image encode : Set Cell) = centres n := by
  ext c
  change (c ∈ (rectangles n).image encode) ↔ c.1%2 ≠ c.2%2 ∧ _
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨r,hr,rfl⟩
    have par := encode_parity r
    refine ⟨par,?_⟩
    have de := (face_decode _ par).trans (decode_encode r)
    obtain ⟨dl,dv⟩ := Prod.ext_iff.mp de
    dsimp only at dl dv
    rw [isFace_eq,dl,dv]
    exact (mem_rectangles n r).mp hr
  · rintro ⟨par,h⟩
    refine ⟨decode c,(mem_rectangles _ _).mpr ?_,encode_decode c par⟩
    have de := face_decode c par
    obtain ⟨dl,dv⟩ := Prod.ext_iff.mp de
    dsimp only at dl dv
    rw [isFace_eq,dl,dv] at h
    exact h

theorem finite_centres (n : ℕ) : (centres n).Finite := by
  rw [← centres_image]
  exact Finset.finite_toSet _

theorem ordinary_count (n : ℕ) : rectangleCount n =
    {c : Cell | c.1%2 ≠ c.2%2 ∧
      FaceModel.isFace CentreTiles.birth n (FaceModel.anchor c false) = true}.ncard := by
  change (rectangles n).card = (centres n).ncard
  rw [← centres_image,Set.ncard_coe_finset,Finset.card_image_of_injective _]
  exact Function.LeftInverse.injective decode_encode

end OpenMath.A211008.OrdinaryFaces
end

/- QDynamics -/
section
namespace OpenMath.A211008.QDynamics
open OMA.S_oeis_a211008

def kind (p : Point) : Fin 4 :=
  if p.1 % 2 = 0 then (if p.2 % 2 = 0 then 0 else 3) else (if p.2 % 2 = 0 then 1 else 2)

def localRule (v : Point → Bool) (p : Point) : Bool :=
  let (u,w) := neighbors (p,kind p)
  v p || (xor (v u.1.1) (v u.2.1) || xor (v w.1.1) (v w.2.1))

def qState (n : ℕ) (p : Point) : Bool := decide ((p,kind p) ∈ arcs n)

theorem candidate_symmetric {a b : Arc} (h : b ∈ candidates a) : a ∈ candidates b := by
  obtain ⟨⟨x,y⟩,o⟩ := a
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    fin_cases o <;> simp [candidates,neighbors,relativeArc,rotate,Prod.ext_iff]
theorem candidates_kind {a b : Arc} (h : b ∈ candidates a) (hf : a.2 = kind a.1) :
    b.2 = kind b.1 := by
  obtain ⟨⟨x,y⟩,o⟩ := a
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    fin_cases o <;> simp [neighbors,relativeArc,rotate,kind] at * <;>
    split_ifs at * <;> first | contradiction | rfl | omega
theorem orientation (n : ℕ) {a : Arc} (ha : a ∈ arcs n) : a.2 = kind a.1 := by
  induction n generalizing a with
  | zero => simp [arcs] at ha
  | succ n ih =>
    cases n with
    | zero =>
      simp only [arcs, Finset.mem_singleton] at ha
      subst a
      decide
    | succ n =>
      change a ∈ growArcs (arcs (n+1)) at ha
      simp only [growArcs,Finset.mem_union,Finset.mem_filter,Finset.mem_biUnion] at ha
      rcases ha with old | ⟨⟨s,hs,ha⟩,_⟩
      · exact ih old
      · exact candidates_kind ha (ih hs)
theorem mem_iff {a : Arc} {n : ℕ} :
    a ∈ arcs n ↔ a.2 = kind a.1 ∧ qState n a.1 = true := by
  obtain ⟨p,o⟩ := a
  constructor
  · intro ha
    obtain rfl : o = kind p := orientation n ha
    exact ⟨rfl, decide_eq_true ha⟩
  · rintro ⟨ho,ha⟩
    change o = kind p at ho
    subst o
    exact of_decide_eq_true ha

end OpenMath.A211008.QDynamics
end

/- QModel -/
section
namespace OpenMath.A211008.QDynamics
open OMA.S_oeis_a211008

private theorem pair_mem (a : Arc) :
    (neighbors a).1.1 ∈ candidates a ∧ (neighbors a).1.2 ∈ candidates a ∧
    (neighbors a).2.1 ∈ candidates a ∧ (neighbors a).2.2 ∈ candidates a := by simp [candidates]

theorem state_next (n : ℕ) (p : Point) :
    qState (n+2) p = localRule (qState (n+1)) p := by
  let Q := arcs (n+1)
  let a : Arc := (p,kind p)
  let u := (neighbors a).1
  let v := (neighbors a).2
  let hit := xor (decide (u.1 ∈ Q)) (decide (u.2 ∈ Q)) ||
    xor (decide (v.1 ∈ Q)) (decide (v.2 ∈ Q))
  have hsq : p ∈ Q.image Prod.fst ↔ a ∈ Q := by
    constructor
    · rintro h
      obtain ⟨⟨s,o⟩,hs,e⟩ := Finset.mem_image.mp h
      change s = p at e
      subst s
      have ho : o = kind p := orientation (n+1) hs
      subst o
      exact hs
    · intro h
      exact Finset.mem_image.mpr ⟨a,h,rfl⟩
  obtain ⟨hu₁,hu₂,hv₁,hv₂⟩ := pair_mem a
  have hgen (hh : hit = true) : a ∈ Q.biUnion candidates := by
    by_contra h
    have none (b : Arc) (hb : b ∈ candidates a) : b ∉ Q := fun hm =>
      h (Finset.mem_biUnion.mpr ⟨b,hm,candidate_symmetric hb⟩)
    simp [hit, none _ hu₁,none _ hu₂,none _ hv₁,none _ hv₂,u,v] at hh
  have grow : a ∈ growArcs Q ↔ a ∈ Q ∨ hit = true := by
    simp only [growArcs,Finset.mem_union,Finset.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    change a ∈ Q ∨ a ∈ Q.biUnion candidates ∧ (p ∉ Q.image Prod.fst ∧ hit = true) ↔ _
    rw [hsq]
    constructor
    · rintro (h|⟨_,_,h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact Or.inl h
      · by_cases old : a ∈ Q
        · exact Or.inl old
        · exact Or.inr ⟨hgen h,old,h⟩
  have compat (b : Arc) (hb : b ∈ candidates a) :
      decide (b ∈ Q) = qState (n+1) b.1 := by
    obtain ⟨z,w⟩ := b
    have h : w = kind z := candidates_kind hb (by rfl)
    subst w
    rfl
  apply Bool.eq_iff_iff.mpr
  change decide (a ∈ growArcs Q) = true ↔ (decide (a ∈ Q) ||
    (xor (qState (n+1) u.1.1) (qState (n+1) u.2.1) ||
     xor (qState (n+1) v.1.1) (qState (n+1) v.2.1))) = true
  rw [← compat _ hu₁,← compat _ hu₂,← compat _ hv₁,← compat _ hv₂]
  simpa only [hit,u,v,decide_eq_true_eq,Bool.or_eq_true] using grow

theorem state_unique (v : ℕ → Point → Bool) (h0 : ∀ p, v 0 p = false)
    (h1 : ∀ p, v 1 p = decide (p = (0,0)))
    (hs : ∀ n p, v (n+2) p = localRule (v (n+1)) p) :
    ∀ n p, v n p = qState n p := by
  intro n
  induction n with
  | zero => intro p; simp [h0,qState,arcs]
  | succ n ih =>
    cases n with
    | zero =>
      intro p
      rw [h1]
      by_cases h : p = (0,0)
      · subst p; decide
      · simp [qState,arcs,Prod.ext_iff,h]
    | succ n =>
      intro p
      rw [hs,state_next,funext ih]
end OpenMath.A211008.QDynamics
end

/- QClock -/
section
namespace OpenMath.A211008.QClock
open OpenMath.A336532 CentreTiles LocalGrowth
open LocalTemplate

/-- Earlier of two birth times, with zero representing an absent cell. -/
def earliest (a b : ℕ) : ℕ :=
  if a=0 then b else if b=0 then a else min a b

def projected (x y : ℤ) : ℕ :=
  let c := chart (x,y)
  shift 2 (birth c.1 c.2)

def upperTime (x y : ℤ) : ℕ :=
  if x=y then
    if x=0 then 1 else if x%2=0 then 0 else if x<0 then (2-x).toNat else (x+4).toNat
  else if y-x≤2 ∧ -1≤x ∧ x%4=3 then if x= -1 then 2 else (x+7).toNat
  else projected x y

def time (x y : ℤ) : ℕ := upperTime (min x y) (max x y)

theorem reflect (x y : ℤ) : time y x=time x y := by simp [time,min_comm,max_comm]
theorem time_upper {x y : ℤ} (h : x≤y) : time x y=upperTime x y := by
  simp [time,min_eq_left h,max_eq_right h]
theorem time_projected {x y : ℤ} (h : 3≤y-x) : time x y=projected x y := by
  rw [time_upper (by omega)]
  simp [upperTime,show x≠y by omega,show ¬y-x≤2 by omega]
theorem origin : time 0 0=1 := by decide

/-- Positions of the four continuations in the counterclockwise convention. -/
def port (p v : Cell) : Cell := plus p (rotate (direction p) v)

def update (C : ℤ → ℤ → ℕ) (p : Cell) : ℕ :=
  let sample := fun d => let q := port p d; C q.1 q.2
  earliest (fromParents (sample (-1,1)) (sample (-1,0)))
    (fromParents (sample (0,-1)) (sample (1,-1)))

def scheduled (x y : ℤ) : ℕ := update time (x,y)

theorem earliest_comm (a b : ℕ) : earliest a b=earliest b a := by
  simp only [earliest,min_def]; split_ifs <;> omega

@[simp] theorem earliest_zero (a : ℕ) : earliest 0 a = a := by simp [earliest]
@[simp] theorem earliest_zero_right (a : ℕ) : earliest a 0 = a := by by_cases h : a=0 <;> simp [earliest,h]

theorem shift_earliest (d a b : ℕ) :
    earliest (shift d a) (shift d b) = shift d (earliest a b) := by
  simp only [earliest,shift,min_def]; split_ifs <;> omega

theorem unseeded_not_one {a b c d : ℕ} : earliest (fromParents a b) (fromParents c d) ≠ 1 := by
  have h := parents_not_seed a b
  have h' := parents_not_seed c d
  simp only [earliest,min_def]; split_ifs <;> omega

end OpenMath.A211008.QClock
end

/- QSchedule -/
section
namespace OpenMath.A211008.QDynamics
open OMA.S_oeis_a211008 OpenMath.A336532.LocalGrowth
open QClock FaceModel

theorem kind_direction (p : Point) : kind p = LocalTemplate.direction p := by
  simp only [kind,LocalTemplate.direction]; split_ifs <;> rfl

theorem rotation_agrees (o : Fin 4) (v : Point) : rotate o v = LocalTemplate.rotate o v := by
  fin_cases o <;> rfl

private theorem earliest_appeared (a b n : ℕ) :
    appeared (earliest a b) n ↔ appeared a n ∨ appeared b n := by
  simp only [appeared,earliest,min_def]
  split_ifs <;> omega

private theorem four_parents (a b c d n : ℕ) :
    appeared (earliest (fromParents a b) (fromParents c d)) (n+1) ↔
    appeared (earliest (fromParents a b) (fromParents c d)) n ∨
    exactlyOne (appeared a n) (appeared b n) ∨ exactlyOne (appeared c n) (appeared d n) := by
  simp only [earliest_appeared,appeared_next]
  tauto

private theorem xor_exactlyOne (a b : Prop) [Decidable a] [Decidable b] :
    xor (decide a) (decide b) = true ↔ exactlyOne a b := by
  by_cases h : a <;> by_cases g : b <;> simp [h,g,exactlyOne]

private theorem offset (p d : Point) (o : Fin 4) :
    (relativeArc (p,kind p) d o).1 = port p d := by
  simp [relativeArc,port,kind_direction,rotation_agrees,LocalTemplate.plus]
  rfl

theorem state_of_clock (C : Clock) (seed : C 0 0 = 1)
    (equation : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → C x y = update C (x,y)) :
    ∀ n p, qState n p = occupied C n p := by
  let (a n : ℕ) : Decidable (appeared a n) := inferInstanceAs (Decidable (0 < a ∧ a ≤ n))
  intro n p
  symm
  apply state_unique (fun n => FaceModel.occupied C n) _ _ _ n p
  · intro z
    simp [FaceModel.occupied]; omega
  · rintro ⟨x,y⟩
    by_cases z : x = 0 ∧ y=0
    · obtain ⟨rfl,rfl⟩ := z; simp [FaceModel.occupied,seed]
    · have hh := equation x y (by omega)
      have hne : C x y ≠ 1 := by
        rw [hh]; exact unseeded_not_one
      simp only [FaceModel.occupied,Prod.mk.injEq,decide_eq_decide]
      omega
  · intro k p
    obtain ⟨x,y⟩ := p
    by_cases z : x = 0 ∧ y=0
    · obtain ⟨rfl,rfl⟩ := z
      simp [localRule,FaceModel.occupied,seed]
    · let p : Point := (x,y)
      have hh := equation x y (by omega)
      apply Bool.eq_iff_iff.mpr
      change decide (appeared (C x y) (k+2)) = true ↔
        (decide (appeared (C x y) (k+1)) ||
         (xor (FaceModel.occupied C (k+1) (relativeArc (p,kind p) (-1,1) 2).1)
           (FaceModel.occupied C (k+1) (relativeArc (p,kind p) (-1,0) 1).1) ||
         xor (FaceModel.occupied C (k+1) (relativeArc (p,kind p) (0,-1) 3).1)
           (FaceModel.occupied C (k+1) (relativeArc (p,kind p) (1,-1) 2).1))) = true
      simp only [offset, Bool.or_eq_true,decide_eq_true_eq]
      change appeared (C x y) (k+2) ↔ appeared (C x y) (k+1) ∨
        xor (decide (appeared _ _)) (decide (appeared _ _)) = true ∨
        xor (decide (appeared _ _)) (decide (appeared _ _)) = true
      rw [hh]
      simp only [xor_exactlyOne]
      exact four_parents _ _ _ _ _
end OpenMath.A211008.QDynamics
end

/- QGeometry -/
section
namespace OpenMath.A211008.QClock
open OpenMath.A336532 CentreTiles LocalGrowth
open LocalTemplate

private theorem update_reflect (C : ℤ → ℤ → ℕ) (symm : ∀ x y, C y x = C x y) (x y : ℤ) :
    update C (y,x) = update C (x,y) := by
  have f30 : (3 : Fin 4) ≠ 0 := by decide
  have f31 : (3 : Fin 4) ≠ 1 := by decide
  have f32 : (3 : Fin 4) ≠ 2 := by decide
  have f20 : (2 : Fin 4) ≠ 0 := by decide
  have f21 : (2 : Fin 4) ≠ 1 := by decide
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    norm_num [update,port,rotate,direction,plus,hx,hy,f30,f31,f32,f20,f21] <;>
    simp only [symm,earliest_comm,parents_comm]

theorem scheduled_reflect (x y : ℤ) : scheduled y x = scheduled x y := update_reflect time reflect x y

private theorem gap_port (x y : ℤ) (d : Cell) (h : 5≤y-x)
    (h₁ : -1≤d.1 ∧ d.1≤1) (h₂ : -1≤d.2 ∧ d.2≤1) :
    3 ≤ (port (x,y) d).2 - (port (x,y) d).1 := by
  unfold port rotate
  split_ifs <;> simp only [plus] <;> omega

theorem interior_update (x y : ℤ) (h : 5≤y-x) :
    scheduled x y = update projected (x,y) := by
  have each (d : Cell) (h₁ : -1≤d.1 ∧ d.1≤1) (h₂ : -1≤d.2 ∧ d.2≤1) :
      time (port (x,y) d).1 (port (x,y) d).2 =
        projected (port (x,y) d).1 (port (x,y) d).2 :=
    time_projected (gap_port x y d h h₁ h₂)
  simp only [scheduled,update]
  rw [each (-1,1) (by decide) (by decide),each (-1,0) (by decide) (by decide),
    each (0,-1) (by decide) (by decide),each (1,-1) (by decide) (by decide)]

theorem interior_nonseed (x y : ℤ) (h : 5≤y-x) :
    (chart (x,y)).1 ≠ 0 ∨ (chart (x,y)).2 ≠ 0 := by
  by_contra! h'
  obtain ⟨ha,hb⟩ := h'
  simp only [chart,plus,chartOffset] at ha hb
  split_ifs at ha hb <;> push_cast at * <;> omega

theorem shift_ordinary (s : ℕ) (u v : ℤ) :
    CentreTiles.parents (fun i j => shift s (birth i j)) u v = shift s (CentreTiles.parents birth u v) := by
  unfold CentreTiles.parents
  split <;> apply shift_parents

end OpenMath.A211008.QClock
end

/- QInterior -/
section
namespace OpenMath.A211008.QClock
open OpenMath.A336532 CentreTiles LocalGrowth
open LocalTemplate

private theorem port_translate (z p d : Cell) :
    port (plus (scale 4 z) p) d = plus (scale 4 z) (port p d) := by
  simp [port, direction_shift, plus_assoc]

private theorem update_translate (z p : Cell) (C : ℤ → ℤ → ℕ) :
    update C (plus (scale 4 z) p) =
      update (fun x y => let a := plus (scale 4 z) (x,y); C a.1 a.2) p := by
  simp [update,port_translate]

private theorem parents_translate (z p : Cell) (f : Cell → ℕ) :
    let c := plus (scale 2 z) p
    CentreTiles.parents (fun x y => f (x,y)) c.1 c.2 =
      CentreTiles.parents (fun x y => f (plus (scale 2 z) (x,y))) p.1 p.2 := by
  have h : (2*z.1+p.1+(2*z.2+p.2))%2 = (p.1+p.2)%2 := by omega
  simp only [CentreTiles.parents,plus,scale,h]
  simp only [add_sub_assoc,add_assoc]

private theorem parents_same (t : ℕ) : fromParents t t = 0 := by simp [fromParents]

private theorem update_chart_fundamental (f : Cell → ℕ) (i j : Fin 4) :
    let p : Cell := (i.val,j.val)
    update (fun x y => f (chart (x,y))) p =
      CentreTiles.parents (fun x y => f (x,y)) (chart p).1 (chart p).2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [update,port,direction,rotate,chart,chartOffset,plus,CentreTiles.parents,
      parents_same] <;> simp [parents_same,parents_comm]

/-- The Q update on a clock pulled back to the chart agrees at every square with
the ordinary two-parent clock update. -/
theorem update_chart (f : Cell → ℕ) (p : Cell) :
    update (fun x y => f (chart (x,y))) p =
      CentreTiles.parents (fun x y => f (x,y)) (chart p).1 (chart p).2 := by
  let i : Fin 4 := ⟨(p.1%4).toNat, by omega⟩
  let j : Fin 4 := ⟨(p.2%4).toNat, by omega⟩
  let z : Cell := (p.1 / 4,p.2 / 4)
  have hp : p = plus (scale 4 z) ((i.val : ℤ),(j.val : ℤ)) := by
    ext <;> simp [plus,scale,z,i,j] <;> omega
  conv_lhs => rw [hp]
  conv_rhs => rw [hp]
  rw [update_translate,chart_shift,parents_translate]
  simpa only [Prod.mk.eta,chart_shift] using
    update_chart_fundamental (fun a => f (plus (scale 2 z) a)) i j

end OpenMath.A211008.QClock
end

/- FastClocks -/
section
namespace OpenMath.A211008.FastClocks

open OpenMath.A336532.CentreTiles LocalTemplate

/-- Select the fixed 128-window inside the finite certificate. -/
def birth (x y : ℤ) : ℕ :=
  if |x| < 128 ∧ |y| ≤ 128 then clock 6 |x| |y| else OpenMath.A336532.CentreTiles.birth x y

theorem birth_eq (x y : ℤ) : birth x y = OpenMath.A336532.CentreTiles.birth x y := by
  unfold birth
  split_ifs with h
  · exact (birth_in_window 6 h.1 h.2).symm
  · rfl

def time (x y : ℤ) : ℕ :=
  let a := min x y
  let b := max x y
  if a=b then
    if a=0 then 1 else if a%2=0 then 0 else if a<0 then (2-a).toNat else (a+4).toNat
  else if b-a≤2 ∧ -1≤a ∧ a%4=3 then if a= -1 then 2 else (a+7).toNat
  else
    let c := chart (a,b)
    shift 2 (birth c.1 c.2)

theorem time_eq (x y : ℤ) : time x y = QClock.time x y := by
  simp only [time,QClock.time,QClock.upperTime,QClock.projected,birth_eq]

end OpenMath.A211008.FastClocks
end

/- QBoundary -/
section
namespace OpenMath.A211008.QClock
open OpenMath.A336532 CentreTiles LocalGrowth
open LocalTemplate

private def baseOK (i : Fin 96) (j : Fin 5) : Bool :=
  let x : ℤ := i.val - 48
  let y := x + (j.val : ℤ)
  decide ((x=0 ∧ y=0) ∨ FastClocks.time x y = update FastClocks.time (x,y))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem baseChecked : ∀ i j, baseOK i j=true := by decide +kernel

theorem boundary_small (x d : ℤ) (lo : -48≤x) (hi : x<48) (d₁ : 0≤d) (d₂ : d≤4)
    (nonseed : x≠0 ∨ x+d≠0) :
    time x (x+d) = scheduled x (x+d) := by
  let i : Fin 96 := ⟨(x+48).toNat,by omega⟩
  let j : Fin 5 := ⟨d.toNat,by omega⟩
  have hi' : (i.val : ℤ)-48=x := by dsimp [i]; omega
  have hj' : (j.val : ℤ)=d := by dsimp [j]; omega
  have checked := baseChecked i j
  simp only [baseOK,decide_eq_true_eq,hi',hj'] at checked
  rcases checked with h|h
  · omega
  · change time x (x+d) = update time (x,x+d)
    have fast : FastClocks.time=time := funext fun u => funext (FastClocks.time_eq u)
    simpa only [fast] using h

end OpenMath.A211008.QClock
end

/- CentrePeriod -/
section
namespace OpenMath.A211008.CentrePeriod

open OpenMath.A336532.CentreTiles

private theorem in_window (k : ℕ) {i j : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hx : i < ((2^(k+1) : ℕ) : ℤ))
    (hy : j ≤ ((2^(k+1) : ℕ) : ℤ)) : birth i j = clock k i j := by
  simpa only [abs_of_nonneg hi, abs_of_nonneg hj] using
    (birth_in_window k (x := i) (y := j) (by simpa [abs_of_nonneg hi] using hx)
      (by simpa [abs_of_nonneg hj] using hy))

private theorem shift_nothing (v : ℕ) : shift 0 v = v := by
  unfold shift
  split_ifs <;> omega

/-- Local coordinates span at most two adjacent 16-blocks. -/
theorem diagonal_blocks (k q : ℕ) (x y i j : ℤ)
    (ex : x = 16*(q:ℤ) + i) (ey : y = 16*(q:ℤ) + j)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hi' : i < 32) (hj' : j < 32)
    (lo : i < 16 ∨ j < 16) (d1 : i-j < 16) (d2 : j-i < 16)
    (hx : x < ((2^(k+4) : ℕ) : ℤ)) (hy : y ≤ ((2^(k+4) : ℕ) : ℤ)) :
    clock (k+3) x y = shift (32*q) (birth i j) := by
  induction k generalizing q x y with
  | zero =>
    norm_num at hx hy
    have : q = 0 := by omega
    subst q
    simp only [Nat.cast_zero, mul_zero, zero_add] at ex ey
    subst x
    subst y
    rw [mul_zero, shift_nothing]
    exact (in_window 3 hi hj hx hy).symm
  | succ k ih =>
    let h := 2^k
    let L := 2^(k+4)
    have hL : L = 16*h := by dsimp [L,h]; rw [pow_add]; ring
    have Lpos : 0 < h := by simp [h]
    have hL' : (L:ℤ) = 16*(h:ℤ) := by exact_mod_cast hL
    have big : 2^(k+1+4) = 2*L := by change 2^((k+4)+1) = _; rw [pow_succ]; omega
    rw [big] at hx hy
    push_cast at hx hy
    change expand L (clock (k+3)) x y = _
    by_cases old : x < (L:ℤ) ∧ y ≤ (L:ℤ)
    · rw [old_part (by omega) old.1 (by omega) old.2]
      exact ih q x y ex ey old.1 old.2
    by_cases high : (L:ℤ) ≤ x ∧ (L:ℤ) ≤ y
    · have hq : h ≤ q := by omega
      have hx' : x-(L:ℤ) = 16*((q-h:ℕ):ℤ)+i := by omega
      have hy' : y-(L:ℤ) = 16*((q-h:ℕ):ℤ)+j := by omega
      rw [upper_part (by omega) (by omega) high.2 (by omega) (Or.inl high.1),
        abs_of_nonneg (by omega : 0 ≤ x-(L:ℤ)),
        ih (q-h) _ _ hx' hy' (by omega) (by omega), shift_shift]
      congr 1
      omega
    have hq : q+1 = h := by omega
    have bx := in_window 4 hi hj (show i < 32 by omega) (show j ≤ 32 by omega)
    change birth i j = expand 16 (clock 3) i j at bx
    by_cases north : x < (L:ℤ)
    · have hxloc : (L:ℤ)-x = 16-i := by omega
      have hyloc : y-(L:ℤ) = j-16 := by omega
      have small := clock_stable (a:=3) (b:=k+3) (u:=16-i) (v:=j-16)
        (by omega) (by omega) (by omega) (by norm_num; omega) (by norm_num; omega)
      rw [upper_part (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
        abs_of_nonpos (by omega : x-(L:ℤ) ≤ 0), show -(x-(L:ℤ)) = 16-i by omega, hyloc, small]
      rw [upper_part (by omega) (by norm_num; omega) (by norm_num; omega)
        (by norm_num; omega) (Or.inr (by norm_num; omega))] at bx
      push_cast at bx
      rw [abs_of_nonpos (by omega : i-(16:ℤ) ≤ 0), show -(i-(16:ℤ)) = 16-i by omega] at bx
      rw [bx,shift_shift]
      congr 1
      omega
    · have hxloc : x-(L:ℤ)+1 = i-16+1 := by omega
      have hyloc : (L:ℤ)-y = 16-j := by omega
      have small := clock_stable (a:=3) (b:=k+3) (u:=16-j) (v:=i-16+1)
        (by omega) (by omega) (by omega) (by norm_num; omega) (by norm_num; omega)
      rw [turned_part (by omega) (by omega) (by omega) (by omega), hyloc, hxloc, small]
      rw [turned_part (by norm_num; omega) (by norm_num; omega) (by omega)
        (by norm_num; omega)] at bx
      rw [bx,shift_shift]
      congr 1
      omega

/-- The stabilized ordinary clock, reduced to a single representative in the strip. -/
theorem birth_blocks (q : ℕ) (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hi' : i < 32) (hj' : j < 32) (lo : i < 16 ∨ j < 16)
    (d1 : i-j < 16) (d2 : j-i < 16) :
    birth (16*(q:ℤ)+i) (16*(q:ℤ)+j) = shift (32*q) (birth i j) := by
  let k := 16*q+32
  have room := below_width (k+3)
  change k+3 < 2^(k+4) at room
  have hroom : (16*(q:ℤ)+32+3) < ((2^(k+4):ℕ):ℤ) := by exact_mod_cast room
  have wx : 16*(q:ℤ)+i < ((2^(k+4):ℕ):ℤ) := by omega
  have wy : 16*(q:ℤ)+j ≤ ((2^(k+4):ℕ):ℤ) := by omega
  rw [in_window (k+3) (by omega) (by omega) wx wy]
  exact diagonal_blocks k q _ _ i j rfl rfl hi hj hi' hj' lo d1 d2 (by omega) (by omega)

/-- Along the nonnegative diagonal strip, translating one block delays every
finite birth by 32 and preserves nonbirth. -/
theorem diagonal_period (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (d1 : x-y < 16) (d2 : y-x < 16) :
    birth (x+16) (y+16) = shift 32 (birth x y) := by
  let q := (min x y / 16).toNat
  let i := x-16*(q:ℤ)
  let j := y-16*(q:ℤ)
  have hmin : min x y = x ∨ min x y = y := min_choice _ _
  have hlx := min_le_left x y
  have hly := min_le_right x y
  have hq : (q:ℤ) = min x y / 16 := by dsimp only [q]; omega
  have hi : 0 ≤ i := by dsimp only [i]; omega
  have hj : 0 ≤ j := by dsimp only [j]; omega
  have hi' : i < 32 := by dsimp only [i]; omega
  have hj' : j < 32 := by dsimp only [j]; omega
  have lo : i < 16 ∨ j < 16 := by dsimp only [i,j]; omega
  have di : i-j < 16 := by dsimp only [i,j]; omega
  have dj : j-i < 16 := by dsimp only [i,j]; omega
  have e := birth_blocks q i j hi hj hi' hj' lo di dj
  have f := birth_blocks (q+1) i j hi hj hi' hj' lo di dj
  rw [show 16*(q:ℤ)+i = x by dsimp only [i]; omega,
      show 16*(q:ℤ)+j = y by dsimp only [j]; omega] at e
  rw [show 16*((q+1:ℕ):ℤ)+i = x+16 by dsimp only [i]; omega,
      show 16*((q+1:ℕ):ℤ)+j = y+16 by dsimp only [j]; omega] at f
  rw [f,e,shift_shift]
  congr 1
  omega

end OpenMath.A211008.CentrePeriod
end

/- QTail -/
section
namespace OpenMath.A211008.QTail
open OpenMath.A336532.CentreTiles
open LocalTemplate QClock

private theorem offset_bounds (i j : ℤ) :
    0 ≤ (chartOffset i j).1 ∧ (chartOffset i j).1 ≤ 2 ∧
    -1 ≤ (chartOffset i j).2 ∧ (chartOffset i j).2 ≤ 1 := by
  unfold chartOffset
  split_ifs <;> decide

private theorem chart_bounds (x y : ℤ) :
    let c := chart (x,y)
    x/2 ≤ c.1 ∧ c.1 ≤ x/2 + 2 ∧ y/2 - 1 ≤ c.2 ∧ c.2 ≤ y/2 + 1 := by
  have h := offset_bounds (x%4) (y%4)
  simp only [chart,plus] at *
  omega

private theorem chart_translate (x y k : ℤ) :
    chart (x+4*k,y+4*k) = plus (chart (x,y)) (2*k,2*k) := by
  have hx : (x+4*k)%4 = x%4 := by omega
  have hy : (y+4*k)%4 = y%4 := by omega
  ext <;> simp [chart,plus,hx,hy] <;> omega

private theorem delayed_birth {u v a b : ℕ} (h : u=shift 32 v) (ha : a=shift 2 u)
    (hb : b=shift 2 v) : a = shift 32 b := by
  rw [ha,hb,h,shift_shift,shift_shift]

private theorem projected_pos (x y : ℤ) (hx : 12 ≤ x) (hy : 12 ≤ y)
    (hab : x-y ≤ 24) (hba : y-x ≤ 24) :
    projected (x+32) (y+32) = shift 32 (projected x y) := by
  obtain ⟨a,b,c,d⟩ := chart_bounds x y
  have h := CentrePeriod.diagonal_period (chart (x,y)).1 (chart (x,y)).2
    (by omega) (by omega) (by omega) (by omega)
  have e := chart_translate x y 8
  norm_num at e
  apply delayed_birth h _ rfl
  simp [projected,e,plus]

private theorem projected_neg (x y : ℤ) (hx : x ≤ -12) (hy : y ≤ -12)
    (hab : x-y ≤ 24) (hba : y-x ≤ 24) :
    projected (x-32) (y-32) = shift 32 (projected x y) := by
  obtain ⟨a,b,c,d⟩ := chart_bounds x y
  let u := (chart (x,y)).1
  let v := (chart (x,y)).2
  have h := CentrePeriod.diagonal_period (-u) (-v)
    (by dsimp [u]; omega) (by dsimp [v]; omega)
    (by dsimp [u,v]; omega) (by dsimp [u,v]; omega)
  have e := chart_translate x y (-8)
  norm_num at e
  have left : -u+16 = -(u-16) := by omega
  have right : -v+16 = -(v-16) := by omega
  rw [left,right,birth_neg_x,birth_neg_y,birth_neg_x,birth_neg_y] at h
  apply delayed_birth h _ rfl
  simp [projected,sub_eq_add_neg,e,plus,u,v]

private theorem upper_pos (x y : ℤ) (h : x≤y) (hx : 12 ≤ x) (d : y-x ≤ 24) :
    upperTime (x+32) (y+32) = shift 32 (upperTime x y) := by
  have per := projected_pos x y hx (by omega) (by omega) d
  by_cases eq : x=y
  · subst y
    simp only [upperTime, ↓reduceIte]
    split_ifs <;> simp_all [shift] <;> (try split_ifs) <;> omega
  · have ne : x+32 ≠ y+32 := by omega
    simp only [upperTime,eq,ne,if_false]
    split_ifs <;> first | assumption | simp_all [shift] <;> (try split_ifs) <;> omega

private theorem upper_neg (x y : ℤ) (h : x≤y) (hy : y ≤ -12) (d : y-x ≤ 24) :
    upperTime (x-32) (y-32) = shift 32 (upperTime x y) := by
  have per := projected_neg x y (by omega) hy (by omega) d
  by_cases eq : x=y
  · subst y
    simp only [upperTime, ↓reduceIte]
    split_ifs <;> simp_all [shift] <;> (try split_ifs) <;> omega
  · have ne : x-32 ≠ y-32 := by omega
    simp only [upperTime,eq,ne,if_false]
    split_ifs <;> first | assumption | simp_all [shift] <;> (try split_ifs) <;> omega

/-- On the positive tail of the Q seam, one-period translation delays all
finite births equally, including the explicit diagonal and near-diagonal sites. -/
theorem time_pos (x y : ℤ) (hx : 12 ≤ x) (hy : 12 ≤ y)
    (hab : x-y ≤ 24) (hba : y-x ≤ 24) :
    time (x+32) (y+32) = shift 32 (time x y) := by
  rcases le_total x y with h | h
  · rw [time_upper (by omega),time_upper h]
    exact upper_pos x y h hx hba
  · rw [← reflect (x+32) (y+32),← reflect x y,time_upper (by omega),time_upper h]
    exact upper_pos y x h hy hab

/-- The negative tail uses simultaneous coordinate reflection only for the
ordinary clock. The Q clock itself has different corrections in its two tails. -/
theorem time_neg (x y : ℤ) (hx : x ≤ -12) (hy : y ≤ -12)
    (hab : x-y ≤ 24) (hba : y-x ≤ 24) :
    time (x-32) (y-32) = shift 32 (time x y) := by
  rcases le_total x y with h | h
  · rw [time_upper (by omega),time_upper h]
    exact upper_neg x y h hy hba
  · rw [← reflect (x-32) (y-32),← reflect x y,time_upper (by omega),time_upper h]
    exact upper_neg y x h hx hab

private theorem direction_move (x y k : ℤ) (hk : k%2=0) :
    direction (x+k,y+k) = direction (x,y) := by
  have a : (x+k)%2 = x%2 := by omega
  have b : (y+k)%2 = y%2 := by omega
  simp [direction,a,b]

private theorem scheduled_translate (x y k : ℤ) (hk : k%2=0)
    (same : ∀ (i j : ℤ), (-1 ≤ i) → (i ≤ 1) → (-1 ≤ j) → (j ≤ 1) →
      time (x+i+k) (y+j+k) = shift 32 (time (x+i) (y+j))) :
    scheduled (x+k) (y+k) = shift 32 (scheduled x y) := by
  have step (d : Cell) (a : -1≤d.1) (b : d.1≤1) (c : -1≤d.2) (e : d.2≤1) :
      time (port (x+k,y+k) d).1 (port (x+k,y+k) d).2 =
        shift 32 (time (port (x,y) d).1 (port (x,y) d).2) := by
    have dir := direction_move x y k hk
    simp only [port,plus,dir]
    have bounds : ∀ (o : Fin 4), -1 ≤ (rotate o d).1 ∧ (rotate o d).1≤1 ∧
        -1≤(rotate o d).2 ∧ (rotate o d).2≤1 := by
      intro o
      fin_cases o <;> simp [rotate] <;> omega
    obtain ⟨i,j,l,m⟩ := bounds (direction (x,y))
    simpa only [add_right_comm x k,add_right_comm y k] using
      same _ _ i j l m
  simp only [scheduled,update,step (-1,1) (by decide) (by decide) (by decide) (by decide),
    step (-1,0) (by decide) (by decide) (by decide) (by decide),
    step (0,-1) (by decide) (by decide) (by decide) (by decide),
    step (1,-1) (by decide) (by decide) (by decide) (by decide),shift_parents,shift_earliest]

theorem scheduled_pos (x y : ℤ) (hx : 13≤x) (hy : 13≤y)
    (dx : x-y≤22) (dy : y-x≤22) :
    scheduled (x+32) (y+32) = shift 32 (scheduled x y) := by
  apply scheduled_translate x y 32 (by decide)
  intro i j ai bi aj bj
  exact time_pos _ _ (by omega) (by omega) (by omega) (by omega)

theorem scheduled_neg (x y : ℤ) (hx : x≤-13) (hy : y≤-13)
    (dx : x-y≤22) (dy : y-x≤22) :
    scheduled (x-32) (y-32) = shift 32 (scheduled x y) := by
  change scheduled (x+(-32)) (y+(-32)) = _
  apply scheduled_translate x y (-32) (by decide)
  intro i j ai bi aj bj
  exact time_neg _ _ (by omega) (by omega) (by omega) (by omega)

/-- In each outer tail, the stages zero through two are empty. -/
theorem far_time (x y : ℤ) (h : (12≤x ∧ 12≤y) ∨ (x≤-12 ∧ y≤-12)) :
    time x y = 0 ∨ 2 < time x y := by
  have a : min x y = x ∨ min x y = y := min_choice _ _
  simp only [time,upperTime,projected,shift]
  split_ifs <;> omega

end OpenMath.A211008.QTail
end

/- QGlobal -/
section
namespace OpenMath.A211008.QClock
open OpenMath.A336532 CentreTiles LocalGrowth
open LocalTemplate

theorem equation_interior (x y : ℤ) (h : 5≤y-x) : time x y=scheduled x y := by
  rw [time_projected (by omega),interior_update x y h]
  let p := chart (x,y)
  change shift 2 (birth p.1 p.2) = update (fun x y => shift 2 (birth (chart (x,y)).1 (chart (x,y)).2)) (x,y)
  rw [update_chart (fun a => shift 2 (birth a.1 a.2))]
  rw [shift_ordinary]
  exact congrArg (shift 2) (birth_parents_of_fits clock_fits _ _ (interior_nonseed x y h))

private theorem boundary (x d : ℤ) (d₁ : 0≤d) (d₂ : d≤4) (hn : x≠0 ∨ x+d≠0) :
    time x (x+d) = scheduled x (x+d) := by
  by_cases hi : 48≤x
  · have prev := boundary (x-32) d d₁ d₂ (by omega)
    have a := QTail.time_pos (x-32) (x-32+d) (by omega) (by omega) (by omega) (by omega)
    have b := QTail.scheduled_pos (x-32) (x-32+d) (by omega) (by omega) (by omega) (by omega)
    rw [show x-32+32=x by omega,show x-32+d+32=x+d by omega] at a b
    exact a.trans ((congrArg (shift 32) prev).trans b.symm)
  · by_cases lo : x < -48
    · have prev := boundary (x+32) d d₁ d₂ (by omega)
      have a := QTail.time_neg (x+32) (x+32+d) (by omega) (by omega) (by omega) (by omega)
      have b := QTail.scheduled_neg (x+32) (x+32+d) (by omega) (by omega) (by omega) (by omega)
      rw [show x+32-32=x by omega,show x+32+d-32=x+d by omega] at a b
      exact a.trans ((congrArg (shift 32) prev).trans b.symm)
    · exact boundary_small x d (by omega) (by omega) d₁ d₂ hn
termination_by x.natAbs
decreasing_by all_goals omega

private theorem upper_equation (x y : ℤ) (h : x≤y) (hn : x≠0 ∨ y≠0) :
    time x y=scheduled x y := by
  by_cases d : 5≤y-x
  · exact equation_interior x y d
  · simpa only [add_sub_cancel] using boundary x (y-x) (by omega) (by omega) (by omega)

theorem equation (x y : ℤ) (hn : x≠0 ∨ y≠0) : time x y=scheduled x y := by
  rcases le_total x y with h|h
  · exact upper_equation x y h hn
  · rw [← reflect x y, ←scheduled_reflect x y]
    exact upper_equation y x h hn.symm

theorem time_one_iff (x y : ℤ) : time x y=1 ↔ x=0 ∧ y=0 := by
  by_cases h : x=0 ∧ y=0
  · obtain ⟨rfl,rfl⟩ := h
    simp [origin]
  · have hn : x≠0 ∨ y≠0 := by omega
    simp only [h,iff_false]
    rw [equation x y hn]
    exact unseeded_not_one

end OpenMath.A211008.QClock
end

/- QShape -/
section
namespace OpenMath.A211008.QShape
open OMA.S_oeis_a211008 QDynamics
open FaceModel (occupied isHeart arcCell Clock)

private theorem kind_direction (p : Point) : kind p = LocalTemplate.direction p := by
  simp only [kind,LocalTemplate.direction]
  split_ifs <;> rfl

private theorem rotations (o : Fin 4) (d : Point) :
    rotate o d = LocalTemplate.rotate o d := by fin_cases o <;> rfl

private theorem anchor_point (p d : Point) :
    p + rotate (kind p) d = arcCell p d := by
  rw [kind_direction,rotations]
  rfl

private theorem relative_kind (p d : Point) :
    (relativeArc (p,kind p) d (kind d)).2 =
      kind (relativeArc (p,kind p) d (kind d)).1 := by
  rcases p with ⟨x,y⟩; rcases d with ⟨u,v⟩
  have px : x%2=0 ∨ x%2=1 := by omega
  have py : y%2=0 ∨ y%2=1 := by omega
  have pu : u%2=0 ∨ u%2=1 := by omega
  have pv : v%2=0 ∨ v%2=1 := by omega
  rcases px with hx|hx <;> rcases py with hy|hy <;> rcases pu with hu|hu <;>
    rcases pv with hv|hv <;> norm_num [relativeArc,kind,rotate,hx,hy,hu,hv] <;>
    split_ifs <;> first | rfl | omega

private def boundary : List (Point × Fin 4) :=
  [((0,0),0),((-1,1),2),((-1,2),1),((0,2),0),
   ((1,2),1),((2,2),0),((2,1),3),((1,0),1)]

private theorem boundary_dirs : ∀ w ∈ boundary, w.2 = kind w.1 := by decide +kernel
private theorem boundary_points : (boundary.map Prod.fst).toFinset = LocalTemplate.rim := by decide

private theorem boundary_iff (C : Clock) (n : ℕ) (p : Point)
    (h : ∀ q, qState n q = occupied C n q) :
    boundary.all (fun w => decide (relativeArc (p,kind p) w.1 w.2 ∈ arcs n)) = true ↔
      ∀ d ∈ LocalTemplate.rim, occupied C n (arcCell p d) = true := by
  have each (w : Point × Fin 4) (hw : w ∈ boundary) :
      relativeArc (p,kind p) w.1 w.2 ∈ arcs n ↔ occupied C n (arcCell p w.1) = true := by
    rw [boundary_dirs w hw,mem_iff,and_iff_right (relative_kind p w.1),h]
    simp [relativeArc,anchor_point]
  rw [List.all_eq_true,← boundary_points]
  simp only [decide_eq_true_eq,List.mem_toFinset,List.mem_map]
  constructor
  · rintro hb d ⟨w,hw,rfl⟩
    exact (each w hw).mp (hb w hw)
  · intro hb w hw
    exact (each w hw).mpr (hb _ ⟨w,hw,rfl⟩)

private theorem square_iff (C : Clock) (n : ℕ) (p : Point)
    (h : ∀ q, qState n q = occupied C n q) :
    p ∈ (arcs n).image Prod.fst ↔ occupied C n p = true := by
  rw [← h]
  constructor
  · rintro hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact (mem_iff.mp ha).2
  · intro hp
    exact Finset.mem_image.mpr ⟨(p,kind p),mem_iff.mpr ⟨rfl,hp⟩,rfl⟩

/-- The actual eight oriented boundary arcs and two empty squares give exactly
the clock model's pointwise test. -/
theorem heartAt_eq (C : Clock) (n : ℕ) (p : Point)
    (h : ∀ q, qState n q = occupied C n q) :
    heartAt (arcs n) ((arcs n).image Prod.fst) (p,kind p) = isHeart C n p := by
  apply Bool.eq_iff_iff.mpr
  change ((boundary.all (fun w => decide (relativeArc (p,kind p) w.1 w.2 ∈ arcs n)) &&
    decide (p + rotate (kind p) (0,1) ∉ (arcs n).image Prod.fst) &&
    decide (p + rotate (kind p) (1,1) ∉ (arcs n).image Prod.fst)) = true) ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,boundary_iff C n p h,isHeart,
    LocalTemplate.hole,Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq,
    square_iff C n _ h,anchor_point]
  simp [and_assoc]


/-- Sites carrying an actual heart. Each occupied square has one possible orientation. -/
def sites (n : ℕ) : Finset Point :=
  ((arcs n).filter (fun a => heartAt (arcs n) ((arcs n).image Prod.fst) a)).image Prod.fst

private theorem occupied_anchor (C : Clock) (n : ℕ) (p : Point) (hp : isHeart C n p = true) :
    occupied C n p = true := by
  obtain ⟨hr,_⟩ := of_decide_eq_true hp
  have hzero : (0,0) ∈ LocalTemplate.rim := by decide
  have he := hr (0,0) hzero
  have e : arcCell p (0,0) = p := by
    unfold arcCell LocalTemplate.rotate
    split_ifs <;> ext <;> simp [LocalTemplate.plus]
  simpa only [e] using he

theorem sites_eq (C : Clock) (n : ℕ) (h : ∀ q, qState n q = occupied C n q) :
    (sites n : Set Point) = {p | isHeart C n p = true} := by
  ext p
  constructor
  · intro hp
    obtain ⟨⟨q,o⟩,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨a,b⟩ := Finset.mem_filter.mp ha
    obtain rfl : o = kind q := orientation n a
    exact (heartAt_eq C n q h).symm.trans b
  · intro hp
    have ha : (p,kind p) ∈ arcs n := mem_iff.mpr ⟨rfl,(h p).trans (occupied_anchor C n p hp)⟩
    exact Finset.mem_image.mpr ⟨(p,kind p), Finset.mem_filter.mpr
      ⟨ha,(heartAt_eq C n p h).trans hp⟩,rfl⟩

theorem heartCount_ncard (C : Clock) (n : ℕ) (h : ∀ q, qState n q = occupied C n q) :
    heartCount n = {p | isHeart C n p = true}.ncard := by
  rw [← sites_eq C n h,Set.ncard_coe_finset]
  symm
  unfold sites heartCount
  apply Finset.card_image_of_injOn
  intro a ha b hb e
  apply Prod.ext e
  rw [orientation n (Finset.mem_filter.mp ha).1,orientation n (Finset.mem_filter.mp hb).1,e]

end OpenMath.A211008.QShape
end

/- FaceCounting -/
section
namespace OpenMath.A211008
open LocalTemplate (Cell)
open FaceModel Counting
open OMA.S_oeis_a211008 (Point rectangleCount heartCount)
open OpenMath.A336532.CentreTiles (birth)

/-- The pointwise true-automaton model, for every grid square and stage. -/
theorem arc_clock (n : ℕ) (q : Point) : QDynamics.qState n q = occupied QClock.time n q :=
  QDynamics.state_of_clock QClock.time QClock.origin QClock.equation n q

/-- The universal two-anchor face test identifies a unique upper Q heart per
upper ordinary rectangle. Reflection pairs each half with its complement. -/
theorem counts_of_comparison (n : ℕ)
    (cmp : ∀ c : Cell, mixed c → comparison birth QClock.time n c = true)
    (mirror : Cell → Cell) (inv : ∀ q, mirror (mirror q) = q)
    (qside : ∀ q, upper (mirror q) = !upper q)
    (qsymm : ∀ q, isHeart QClock.time (n+2) (mirror q) = isHeart QClock.time (n+2) q)
    (rsymm : ∀ c : Cell, mixed c →
      isFace birth n (anchor (-c) false) = isFace birth n (anchor c false)) :
    rectangleCount n = heartCount (n+2) := by
  let H := isHeart QClock.time (n+2)
  let F := fun c : Cell => isFace birth n (anchor c false)
  let P := fun c : Cell => mixed c ∧ F c = true
  let U := fun c : Cell => c.1 < c.2
  have qhalves := twice_half (fun q => H q = true) (fun q => upper q = true) mirror inv
    (fun q => by simp only [H,qsymm]) (fun q _ => by simp [qside])
  have negmixed (c : Cell) : mixed (-c) ↔ mixed c := by
    change (-c.1)%2 ≠ (-c.2)%2 ↔ c.1%2 ≠ c.2%2
    omega
  have ps (c : Cell) : P (-c) ↔ P c := by
    change (mixed (-c) ∧ F (-c) = true) ↔ (mixed c ∧ F c = true)
    rw [negmixed]
    by_cases h : mixed c
    · simp only [h,true_and,F,rsymm c h]
    · simp [h]
  have us (c : Cell) (h : P c) : U (-c) ↔ ¬ U c := by
    change -c.1 < -c.2 ↔ ¬ c.1 < c.2
    have hi : c.1%2 ≠ c.2%2 := h.1
    omega
  have rhalves := twice_half P U (fun c => -c) (fun c => neg_neg c) ps us
  have fiber := count_fibers (fun q => upper q && H q)
    (fun c => decide (U c) && F c) (fun c h => of_decide_eq_true (cmp c h))
  have halves : {c | P c ∧ U c}.ncard = {q | H q = true ∧ upper q = true}.ncard := by
    simpa only [P,U,Bool.and_eq_true,decide_eq_true_eq,and_assoc,and_left_comm,and_comm]
      using fiber.symm
  rw [OrdinaryFaces.ordinary_count,QShape.heartCount_ncard _ _ (arc_clock (n+2))]
  change {c | P c}.ncard = {q | H q = true}.ncard
  rw [rhalves,qhalves,halves]

end OpenMath.A211008
end

/- FaceSymmetry -/
section
namespace OpenMath.A211008.FaceSymmetry

open LocalTemplate FaceModel OpenMath.A336532.CentreTiles

private def swap (q : Cell) : Cell := (q.2,q.1)

private def displacement (o : Fin 4) : Cell :=
  if o=0 then (0,1) else if o=1 then (1,0) else if o=2 then (0,-1) else (-1,0)

/-- Transposing the physical heart changes which of its eight arcs is the
Johnston anchor. The displacement selects that arc in the transposed rim. -/
def mirror (q : Cell) : Cell := plus (swap q) (displacement (direction q))

private def center (q : Cell) : Cell := plus (scale 2 q) (boxOffset (direction q))

private def cells (s : Finset Cell) (q : Cell) : Finset Cell := s.image (arcCell q)

private theorem mirror_shift (z q : Cell) :
    mirror (plus (scale 4 z) q) = plus (scale 4 (swap z)) (mirror q) := by
  simp only [mirror,direction_shift]
  ext <;> simp [plus,scale,swap,add_assoc]

private theorem center_shift (z q : Cell) :
    center (plus (scale 4 z) q) = plus (scale 8 z) (center q) := by
  simp only [center,direction_shift]
  ext <;> simp [plus,scale] <;> ring

private theorem cells_shift (s : Finset Cell) (z q : Cell) :
    cells s (plus (scale 4 z) q) = shiftSet (scale 4 z) (cells s q) := by
  unfold cells shiftSet
  rw [Finset.image_image]
  apply Finset.image_congr
  intro d _
  simp [arcCell,direction_shift,plus_assoc]

private theorem swap_shift (z : Cell) (s : Finset Cell) :
    (shiftSet (scale 4 z) s).image swap = shiftSet (scale 4 (swap z)) (s.image swap) := by
  simp [shiftSet,Finset.image_image,Function.comp_def,plus,scale,swap]

private theorem table : ∀ i j : Fin 4,
    let q : Cell := (i.val, j.val)
    mirror (mirror q)=q ∧ center (mirror q)=swap (center q) ∧
      cells rim (mirror q)=(cells rim q).image swap ∧
      cells hole (mirror q)=(cells hole q).image swap := by decide +kernel

private theorem decompose (q : Cell) :
    ∃ (z : Cell) (i j : Fin 4), q=plus (scale 4 z) ((i.val:ℤ),(j.val:ℤ)) := by
  refine ⟨(q.1/4,q.2/4),⟨(q.1%4).toNat,by omega⟩,⟨(q.2%4).toNat,by omega⟩,?_⟩
  ext <;> simp [plus,scale] <;> omega

private theorem checks (q : Cell) :
    mirror (mirror q)=q ∧ center (mirror q)=swap (center q) ∧
      cells rim (mirror q)=(cells rim q).image swap ∧
      cells hole (mirror q)=(cells hole q).image swap := by
  obtain ⟨z,i,j,rfl⟩ := decompose q
  obtain ⟨a,b,c,d⟩ := table i j
  simp only [mirror_shift,center_shift,cells_shift,swap_shift,a,b,c,d]
  exact ⟨rfl,rfl,trivial,trivial⟩

theorem mirror_mirror (q : Cell) : mirror (mirror q)=q := (checks q).1

theorem upper_mirror (q : Cell) : upper (mirror q) = !upper q := by
  have different : (center q).1 ≠ (center q).2 := by
    unfold center boxOffset
    generalize direction q = o
    fin_cases o <;> simp [plus,scale] <;> omega
  change decide ((center (mirror q)).1 < (center (mirror q)).2)=
    !decide ((center q).1 < (center q).2)
  rw [(checks q).2.1]
  change decide ((center q).2 < (center q).1) = !decide ((center q).1 < (center q).2)
  rcases lt_or_gt_of_ne different with a|a
  · simp [a,not_lt.mpr a.le]
  · simp [a,not_lt.mpr a.le]

private theorem occupied_swap (n : ℕ) (q : Cell) :
    occupied QClock.time n (swap q) = occupied QClock.time n q := by
  simp [occupied,swap,QClock.reflect q.1 q.2]

private theorem heart_iff (n : ℕ) (q : Cell) :
    isHeart QClock.time n q = true ↔
      (∀ p∈cells rim q, occupied QClock.time n p = true) ∧
      (∀ p∈cells hole q, occupied QClock.time n p = false) := by
  simp only [isHeart,decide_eq_true_eq,cells,Finset.forall_mem_image]

theorem heart_mirror (n : ℕ) (q : Cell) :
    isHeart QClock.time n (mirror q) = isHeart QClock.time n q := by
  apply Bool.eq_iff_iff.mpr
  rw [heart_iff,heart_iff,(checks q).2.2.1,(checks q).2.2.2]
  simp only [Finset.forall_mem_image,occupied_swap]

private theorem face_table : ∀ i j : Fin 4, i.val%2 ≠ j.val%2 →
    let c : Cell := (i.val,j.val)
    corners (anchor (-c) false) = (corners (anchor c false)).image Neg.neg ∧
      interior (anchor (-c) false) = -interior (anchor c false) := by decide +kernel

private theorem neg_sum (z q : Cell) (k : ℤ) :
    -plus (scale k z) q=plus (scale k (-z)) (-q) := by
  ext <;> simp [plus,scale] <;> ring

private theorem neg_shift (z : Cell) (s : Finset Cell) :
    (shiftSet (scale 2 z) s).image Neg.neg=shiftSet (scale 2 (-z)) (s.image Neg.neg) := by
  simp [shiftSet,Finset.image_image,Function.comp_def,neg_sum]

theorem face_neg (n : ℕ) (c : Cell) (h : c.1%2 ≠ c.2%2) :
    isFace birth n (anchor (-c) false)=isFace birth n (anchor c false) := by
  have geom : corners (anchor (-c) false)=(corners (anchor c false)).image Neg.neg ∧
      interior (anchor (-c) false) = -interior (anchor c false) := by
    obtain ⟨z,i,j,rfl⟩ := decompose c
    simp [plus,scale] at h
    obtain ⟨a,b⟩ := face_table i j (by omega)
    simp only [neg_sum,GeometryPair.anchor_shift,corners_shift,interior_shift,neg_shift,a,b]
    exact ⟨trivial,trivial⟩
  have occ (p : Cell) : occupied birth n (-p) = occupied birth n p := by
    simp [occupied]
  unfold isFace
  rw [geom.1,geom.2]
  simp only [Finset.forall_mem_image,occ]

end OpenMath.A211008.FaceSymmetry
end

/- FarFaces -/
section
namespace OpenMath.A211008.FarFaces
open OpenMath.A336532
open LocalTemplate FaceModel

private theorem double_bounds (o : Fin 4) :
    0 ≤ (doubleOffset o).1 ∧ (doubleOffset o).1 ≤ 3 ∧
    -2 ≤ (doubleOffset o).2 ∧ (doubleOffset o).2 ≤ 1 := by
  fin_cases o <;> decide

private theorem box_bounds (o : Fin 4) :
    -2 ≤ (boxOffset o).1 ∧ (boxOffset o).1 ≤ 2 ∧
    -2 ≤ (boxOffset o).2 ∧ (boxOffset o).2 ≤ 2 := by
  fin_cases o <;> decide

theorem upper_far (q : Cell) (h : 3 ≤ q.2-q.1) : upper q = true := by
  have b := box_bounds (direction q)
  simp [upper]
  omega

theorem not_upper_far (q : Cell) (h : q.2-q.1 ≤ -3) : upper q = false := by
  have b := box_bounds (direction q)
  simp [upper]
  omega

theorem anchor_far (c : Cell) (rev : Bool) (h : 17 ≤ c.2-c.1) :
    16 ≤ (anchor c rev).2 - (anchor c rev).1 := by
  have b := double_bounds (slot c rev)
  change 16 ≤ c.2 - (doubleOffset (slot c rev)).2 - (c.1 - (doubleOffset (slot c rev)).1)
  omega

theorem anchor_low (c : Cell) (rev : Bool) (h : c.2-c.1 ≤ -17) :
    (anchor c rev).2 - (anchor c rev).1 ≤ -3 := by
  have b := double_bounds (slot c rev)
  change c.2 - (doubleOffset (slot c rev)).2 - (c.1 - (doubleOffset (slot c rev)).1) ≤ -3
  omega

private theorem offset_bounds : ∀ o : Fin 4, ∀ d ∈ rim ∪ hole,
    -4 ≤ (rotate o d).2 - (rotate o d).1 := by decide +kernel

theorem stencil_occupied (n : ℕ) (q d : Cell) (far : 8 ≤ q.2-q.1) (hd : d ∈ rim ∪ hole) :
    occupied QClock.time (n+2) (arcCell q d) =
    occupied CentreTiles.birth n (chart (arcCell q d)) := by
  have bound := offset_bounds (direction q) d hd
  have high : 3 ≤ (arcCell q d).2-(arcCell q d).1 := by simp only [arcCell,plus]; omega
  generalize he : arcCell q d = u at high ⊢
  rcases u with ⟨ux,uy⟩
  simp only [occupied, QClock.time_projected high, QClock.projected]
  generalize CentreTiles.birth (chart (ux,uy)).1 (chart (ux,uy)).2 = t
  by_cases z : t=0
  · simp [CentreTiles.shift,z]
  · simp only [CentreTiles.shift,z,ite_false]
    congr 1
    apply propext
    omega

def ordinary (n : ℕ) (p : Cell) : Prop := occupied CentreTiles.birth n p = true

theorem heart_far (n : ℕ) (q : Cell) (far : 8 ≤ q.2 - q.1) :
    isHeart QClock.time (n+2) q = true ↔ heart (ordinary n) q := by
  simp only [isHeart,decide_eq_true_eq,heart,on,off,stencil,ordinary]
  constructor
  · rintro ⟨hp,hn⟩
    constructor
    · intro z hz
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
      exact (stencil_occupied n q d far (Finset.mem_union_left _ hd)).symm.trans (hp d hd)
    · intro z hz
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
      have a := (stencil_occupied n q d far (Finset.mem_union_right _ hd)).symm.trans (hn d hd)
      simp [arcCell] at a
      simp [a]
  · rintro ⟨hp,hn⟩
    constructor
    · intro d hd
      rw [stencil_occupied n q d far (Finset.mem_union_left _ hd)]
      exact hp _ (Finset.mem_image.mpr ⟨d,hd,rfl⟩)
    · intro d hd
      rw [stencil_occupied n q d far (Finset.mem_union_right _ hd)]
      exact Bool.eq_false_iff.mpr (hn _ (Finset.mem_image.mpr ⟨d,hd,rfl⟩))

theorem midpoint_ne_zero (q : Cell) (far : 16 ≤ q.2-q.1) : parentMid q ≠ (0,0) := by
  have b := double_bounds (direction q)
  have eq : (doubled q).1 = q.1 + (doubleOffset (direction q)).1 ∧
      (doubled q).2 = q.2 + (doubleOffset (direction q)).2 := ⟨rfl,rfl⟩
  rcases eq with ⟨ex,ey⟩
  intro zero
  have hx := congrArg Prod.fst zero
  have hy := congrArg Prod.snd zero
  simp only [parentMid,lower,ex,ey] at hx hy
  split_ifs at hx hy <;> simp only [plus] at hx hy <;> omega

private theorem early_parent (a b n : ℕ) (h : 0 < LocalGrowth.fromParents a b ∧
    LocalGrowth.fromParents a b ≤ n) : (0<a ∧ a≤n) ∨ (0<b ∧ b≤n) := by
  simp only [LocalGrowth.fromParents,min_def] at h
  split_ifs at h <;> omega

theorem parent_exists (n : ℕ) (m : Cell) (hne : m ≠ (0,0)) (yes : ordinary n m) :
    ∃ p ∈ LocalTemplate.parents m, ordinary n p := by
  rcases m with ⟨x,y⟩
  have hxy : x ≠ 0 ∨ y ≠ 0 := by contrapose! hne; simp [hne.1,hne.2]
  have eqn := CentreTiles.birth_parents_of_fits CentreTiles.clock_fits x y hxy
  simp only [ordinary,occupied,decide_eq_true_eq] at yes ⊢
  rw [eqn] at yes
  unfold CentreTiles.parents at yes
  simp only [LocalTemplate.parents,plus]
  split at yes <;> rename_i h <;> simp only [h,if_true,if_false] <;>
    rcases early_parent _ _ _ yes with hp|hp
  · exact ⟨(x-1,y), by simp [sub_eq_add_neg], hp⟩
  · exact ⟨(x+1,y), by simp, hp⟩
  · exact ⟨(x,y-1), by simp [sub_eq_add_neg], hp⟩
  · exact ⟨(x,y+1), by simp, hp⟩

theorem isFace_iff (n : ℕ) (q : Cell) :
    isFace CentreTiles.birth n q = true ↔ rectangle (ordinary n) q := by
  simp [isFace,rectangle,on,ordinary]

theorem isHeart_iff (n : ℕ) (q : Cell) (far : 16 ≤ q.2-q.1) :
    isHeart QClock.time (n+2) q = true ↔ admissible q ∧ isFace CentreTiles.birth n q = true := by
  rw [heart_far n q (by omega), isFace_iff]
  exact every_iff q _ (parent_exists n _ (midpoint_ne_zero q far))

theorem far_low (n : ℕ) (c : Cell) (hl : c.2-c.1 ≤ -17) :
    comparison CentreTiles.birth QClock.time n c = true := by
  have h0 := not_upper_far _ (anchor_low c false hl)
  have h1 := not_upper_far _ (anchor_low c true hl)
  simp [comparison,hit,h0,h1,show ¬c.1<c.2 by omega,indicator]

theorem far_high (n : ℕ) (c : Cell) (par : c.1%2 ≠ c.2%2) (hh : 17 ≤ c.2-c.1) :
    comparison CentreTiles.birth QClock.time n c = true := by
  have f0 := anchor_far c false hh
  have f1 := anchor_far c true hh
  have upper0 := upper_far (anchor c false) (by omega)
  have upper1 := upper_far (anchor c true) (by omega)
  have h0 := isHeart_iff n _ f0
  have h1 := isHeart_iff n _ f1
  obtain ⟨support,inside⟩ := GeometryPair.same_face c par
  have same : isFace CentreTiles.birth n (anchor c false) = isFace CentreTiles.birth n (anchor c true) := by
    simp only [isFace,support,inside]
  rw [← same] at h1
  rcases GeometryPair.one_admissible c par with ⟨a,b⟩ | ⟨a,b⟩ <;>
    simp only [a,b,true_and,false_and] at h0 h1 <;>
    simp only [comparison, hit, upper0, upper1, Bool.true_and, decide_eq_true_eq,
      show c.1<c.2 by omega,decide_true] <;>
    cases t : isFace CentreTiles.birth n (anchor c false) <;>
    cases i : isHeart QClock.time (n+2) (anchor c false) <;>
    cases j : isHeart QClock.time (n+2) (anchor c true) <;>
    simp_all [indicator]

end OpenMath.A211008.FarFaces
end

/- SeamGeometry -/
section
namespace OpenMath.A211008.SeamGeometry
open LocalTemplate FaceModel

/-- All arc displacements depend only on the two selected quarter-turns and the stencil. -/
private theorem arc_offsets : ∀ s o : Fin 4, ∀ d ∈ rim ∪ hole,
    let a := doubleOffset s
    let b := rotate o d
    (-6 ≤ b.1-a.1 ∧ b.1-a.1 ≤ 6 ∧ -6 ≤ b.2-a.2 ∧ b.2-a.2 ≤ 6 ∧
      -9 ≤ (b.2-a.2)-(b.1-a.1) ∧ (b.2-a.2)-(b.1-a.1) ≤ 9) := by
  decide +kernel

theorem arc_bounds (c : Cell) (rev : Bool) (d : Cell)
    (hl : -15 ≤ c.2-c.1) (hu : c.2-c.1 ≤ 15) (hd : d ∈ rim ∪ hole) :
    let p := arcCell (anchor c rev) d
    c.1-6 ≤ p.1 ∧ p.1 ≤ c.1+6 ∧ c.2-6 ≤ p.2 ∧ p.2 ≤ c.2+6 ∧
      -24 ≤ p.2-p.1 ∧ p.2-p.1 ≤ 24 := by
  have h := arc_offsets (slot c rev) (direction (anchor c rev)) d hd
  dsimp only at h
  dsimp only [arcCell,plus,anchor,Prod.fst_sub,Prod.snd_sub] at *
  omega

private theorem face_offsets : ∀ i j : Fin 4, ∀ r : Bool,
    let c : Cell := (i.val,j.val)
    let q := anchor c r
    ∀ p ∈ insert (interior q) (corners q),
      c.1/2-3 ≤ p.1 ∧ p.1 ≤ c.1/2+3 ∧ c.2/2-3 ≤ p.2 ∧ p.2 ≤ c.2/2+3 := by
  decide +kernel

theorem face_bounds (c : Cell) (rev : Bool) (p : Cell)
    (hl : -15 ≤ c.2-c.1) (hu : c.2-c.1 ≤ 15)
    (hp : p ∈ corners (anchor c rev) ∨ p = interior (anchor c rev)) :
    c.1/2-4 ≤ p.1 ∧ p.1 ≤ c.1/2+4 ∧ c.2/2-4 ≤ p.2 ∧ p.2 ≤ c.2/2+4 ∧
      -16 < p.2-p.1 ∧ p.2-p.1 < 16 := by
  let z : Cell := (c.1/4,c.2/4)
  let i : Fin 4 := ⟨(c.1%4).toNat,by omega⟩
  let j : Fin 4 := ⟨(c.2%4).toNat,by omega⟩
  let s : Cell := (i.val,j.val)
  have rep : plus (scale 4 z) s = c := by ext <;> simp [plus,scale,z,s,i,j] <;> omega
  rw [← rep,GeometryPair.anchor_shift,corners_shift,interior_shift] at hp
  obtain ⟨t,ht,e⟩ : ∃ t ∈ insert (interior (anchor s rev)) (corners (anchor s rev)),
      plus (scale 2 z) t = p := by
    rcases hp with h | h
    · obtain ⟨t,ht,e⟩ := Finset.mem_image.mp h
      exact ⟨t,Finset.mem_insert_of_mem ht,e⟩
    · exact ⟨_,Finset.mem_insert_self _ _,h.symm⟩
  have h := face_offsets i j rev t ht
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  dsimp only [s,i,j,z,plus,scale] at h hx hy
  have i' := Int.toNat_of_nonneg (Int.emod_nonneg c.1 (by decide : (4:ℤ) ≠ 0))
  have j' := Int.toNat_of_nonneg (Int.emod_nonneg c.2 (by decide : (4:ℤ) ≠ 0))
  omega

end OpenMath.A211008.SeamGeometry
end

/- SeamFaces -/
section
namespace OpenMath.A211008.SeamFaces

open OpenMath.A336532.CentreTiles LocalTemplate FaceModel

/-- The first positive forbidden date; zero means that no forbidden date exists. -/
def first (s : Finset ℕ) : ℕ :=
  if h : (s.erase 0).Nonempty then (s.erase 0).min' h else 0

abbrev Interval := ℕ × ℕ

/-- The pair (lo+1,hi) represents [lo,hi); zero in the second component means
no upper bound, while (0,0) denotes the empty interval. -/
def interval (on : Bool) (required forbidden : Finset ℕ) : Interval :=
  let lo := required.sup id
  let hi := first forbidden
  if on ∧ 0 ∉ required ∧ (hi=0 ∨ lo < hi) then (lo+1,hi) else (0,0)

def heartCode (C : Clock) (q : Cell) : Interval :=
  let read := fun d => let p := arcCell q d; C p.1 p.2
  interval (upper q) (rim.image read) (hole.image read)

def faceCode (C : Clock) (c : Cell) : Interval :=
  let q := anchor c false
  let read := fun (p : Cell) => shift 2 (C p.1 p.2)
  interval (decide (c.1<c.2)) ((corners q).image read) {read (interior q)}

def pairOK (C Q : Clock) (c : Cell) : Bool :=
  let a := heartCode Q (anchor c false)
  let b := heartCode Q (anchor c true)
  let r := faceCode C c
  decide ((a=r ∧ b=(0,0)) ∨ (a=(0,0) ∧ b=r))

private theorem first_iff (s : Finset ℕ) (n : ℕ) :
    (first s=0 ∨ n<first s) ↔ ∀ t ∈ s, ¬(0<t ∧ t≤n) := by
  unfold first
  split_ifs with h
  · let m := (s.erase 0).min' h
    have mem : m ∈ s.erase 0 := Finset.min'_mem _ _
    have mpos : 0 < m := by have := (Finset.mem_erase.mp mem).1; omega
    constructor
    · intro e t ht ⟨htp,htn⟩
      have := Finset.min'_le (s.erase 0) t (Finset.mem_erase.mpr ⟨by omega,ht⟩)
      change m ≤ t at this
      change m=0 ∨ n < m at e
      omega
    · intro hn
      have := hn m (Finset.mem_erase.mp mem).2
      right
      change n < m
      omega
  · simp only [true_or, true_iff]
    intro t ht ⟨hp,_⟩
    exact h ⟨t,Finset.mem_erase.mpr ⟨by omega,ht⟩⟩

def active (r : Interval) (n : ℕ) : Prop :=
  0 < r.1 ∧ r.1 ≤ n+1 ∧ (r.2=0 ∨ n<r.2)

private theorem interval_active (on : Bool) (s f : Finset ℕ) (n : ℕ) :
    active (interval on s f) n ↔ on = true ∧ (∀t∈s, 0<t ∧ t≤n) ∧
      (∀t∈f, ¬(0<t ∧ t≤n)) := by
  have yes : (0∉s ∧ s.sup id ≤ n) ↔ ∀t∈s, 0<t ∧ t≤n := by
    rw [Finset.sup_le_iff]
    constructor
    · intro ⟨h,hd⟩ t ht
      exact ⟨by by_contra! he; exact h (by simpa [show t=0 by omega] using ht),hd t ht⟩
    · intro h
      exact ⟨fun hz => by have := (h 0 hz).1; omega,fun t ht => (h t ht).2⟩
  rw [← yes,← first_iff]
  dsimp only [interval, active]
  split_ifs <;> grind

private theorem heart_active (C : Clock) (q : Cell) (n : ℕ) :
    active (heartCode C q) n ↔ upper q && isHeart C n q := by
  unfold heartCode
  rw [interval_active]
  simp only [Finset.forall_mem_image, Bool.and_eq_true, isHeart, occupied, decide_eq_true_eq,
    decide_eq_false_iff_not]

private theorem face_active (C : Clock) (c : Cell) (n : ℕ) :
    active (faceCode C c) (n+2) ↔ (decide (c.1<c.2) && isFace C n (anchor c false)) := by
  unfold faceCode
  rw [interval_active]
  have e (t : ℕ) : (0<shift 2 t ∧ shift 2 t≤n+2) ↔ (0<t ∧ t≤n) := by
    unfold shift
    split_ifs <;> omega
  simp only [Finset.forall_mem_image, Finset.mem_singleton, forall_eq, Bool.and_eq_true, isFace,
    occupied, decide_eq_true_eq, decide_eq_false_iff_not, e]

private theorem empty_inactive (n : ℕ) : ¬ active (0,0) n := by simp [active]

theorem comparison_of_pair {C Q : Clock} {c : Cell} (h : pairOK C Q c=true) (n : ℕ) :
    comparison C Q n c=true := by
  have ha := heart_active Q (anchor c false) (n+2)
  have hb := heart_active Q (anchor c true) (n+2)
  have hr := face_active C c n
  have he := empty_inactive (n+2)
  simp only [pairOK,decide_eq_true_eq] at h
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rw [h1] at ha <;> rw [h2] at hb <;>
    simp only [comparison, hit, indicator] <;> split_ifs <;> grind

def representative (x : Fin 160) (d : Fin 16) : Cell :=
  (x.val-80,(x.val:ℤ)-80+2*d.val-15)


private def groupOK (g : Fin 20) : Prop :=
  ∀ r : Fin 8, ∀ d : Fin 16, pairOK FastClocks.birth FastClocks.time
    (representative ⟨8*g.val+r.val, by have := g.isLt; have := r.isLt; omega⟩ d) = true

private instance (g : Fin 20) : Decidable (groupOK g) := by unfold groupOK; infer_instance

private def group00 : {g : Fin 20 // groupOK g} := ⟨0, by decide +kernel⟩
private def group01 : {g : Fin 20 // groupOK g} := ⟨1, by decide +kernel⟩
private def group02 : {g : Fin 20 // groupOK g} := ⟨2, by decide +kernel⟩
private def group03 : {g : Fin 20 // groupOK g} := ⟨3, by decide +kernel⟩
private def group04 : {g : Fin 20 // groupOK g} := ⟨4, by decide +kernel⟩
private def group05 : {g : Fin 20 // groupOK g} := ⟨5, by decide +kernel⟩
private def group06 : {g : Fin 20 // groupOK g} := ⟨6, by decide +kernel⟩
private def group07 : {g : Fin 20 // groupOK g} := ⟨7, by decide +kernel⟩
private def group08 : {g : Fin 20 // groupOK g} := ⟨8, by decide +kernel⟩
private def group09 : {g : Fin 20 // groupOK g} := ⟨9, by decide +kernel⟩
private def group10 : {g : Fin 20 // groupOK g} := ⟨10, by decide +kernel⟩
private def group11 : {g : Fin 20 // groupOK g} := ⟨11, by decide +kernel⟩
private def group12 : {g : Fin 20 // groupOK g} := ⟨12, by decide +kernel⟩
private def group13 : {g : Fin 20 // groupOK g} := ⟨13, by decide +kernel⟩
private def group14 : {g : Fin 20 // groupOK g} := ⟨14, by decide +kernel⟩
private def group15 : {g : Fin 20 // groupOK g} := ⟨15, by decide +kernel⟩
private def group16 : {g : Fin 20 // groupOK g} := ⟨16, by decide +kernel⟩
private def group17 : {g : Fin 20 // groupOK g} := ⟨17, by decide +kernel⟩
private def group18 : {g : Fin 20 // groupOK g} := ⟨18, by decide +kernel⟩
private def group19 : {g : Fin 20 // groupOK g} := ⟨19, by decide +kernel⟩


private theorem group_checked (g : Fin 20) : groupOK g := by
  fin_cases g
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
  · exact group14.property
  · exact group15.property
  · exact group16.property
  · exact group17.property
  · exact group18.property
  · exact group19.property


theorem middle (c : Cell) (hx : -80 ≤ c.1) (hx' : c.1 < 80)
    (lo : -15 ≤ c.2-c.1) (hi : c.2-c.1 ≤ 15) (par : c.1%2 ≠ c.2%2) (n : ℕ) :
    comparison OpenMath.A336532.CentreTiles.birth QClock.time n c = true := by
  let u := (c.1+80).toNat
  let g : Fin 20 := ⟨u/8, by dsimp [u]; omega⟩
  let r : Fin 8 := ⟨u%8, by omega⟩
  let d : Fin 16 := ⟨((c.2-c.1+15)/2).toNat, by omega⟩
  have h := group_checked g r d
  have rep : representative ⟨8*g.val+r.val, by have := g.isLt; have := r.isLt; omega⟩ d = c := by
    apply Prod.ext <;> dsimp [representative,g,r,d,u] <;> omega
  rw [rep] at h
  have eqB : FastClocks.birth = OpenMath.A336532.CentreTiles.birth := by
    funext x y; exact FastClocks.birth_eq x y
  have eqQ : FastClocks.time = QClock.time := by funext x y; exact FastClocks.time_eq x y
  rw [eqB,eqQ] at h
  exact comparison_of_pair h n

end OpenMath.A211008.SeamFaces
end

/- SeamTail -/
section
namespace OpenMath.A211008.SeamTail
open OpenMath.A336532.CentreTiles
open LocalTemplate FaceModel

private def move (k : ℤ) (p : Cell) : Cell := plus (scale 4 (k,k)) p
private def halfMove (k : ℤ) (p : Cell) : Cell := plus (scale 2 (k,k)) p

private theorem slot_move (k : ℤ) (c : Cell) (r : Bool) : slot (move k c) r = slot c r := by
  have h : (4*k+c.1)%2 = c.1%2 := by omega
  simp [slot,move,plus,scale,h]

private theorem anchor_move (k : ℤ) (c : Cell) (r : Bool) :
    anchor (move k c) r = move k (anchor c r) := by
  rw [anchor,slot_move,anchor]
  ext <;> simp [move,plus,scale] <;> omega

private theorem upper_move (k : ℤ) (q : Cell) : upper (move k q)=upper q := by
  unfold upper
  rw [show direction (move k q) = direction q from direction_shift (k,k) q]
  dsimp only
  congr 1
  apply propext
  simp only [move,plus,scale]
  omega

private theorem arc_move (k : ℤ) (q d : Cell) :
    arcCell (move k q) d = move k (arcCell q d) := by
  simp only [arcCell,move,direction_shift,plus_assoc]

private theorem ordinary_occupancy (t n : ℕ) :
    (0 < shift 32 t ∧ shift 32 t ≤ n) ↔ (0 < t ∧ t ≤ n-32) := by
  unfold shift
  split_ifs <;> omega

private theorem q_occupancy (t n : ℕ) (h : t=0 ∨ 2<t) :
    (0 < shift 32 t ∧ shift 32 t ≤ n+2) ↔ (0 < t ∧ t ≤ n-32+2) := by
  unfold shift
  split_ifs <;> omega

private theorem heart_transport (k : ℤ) (q : Cell) (n : ℕ)
    (ht : ∀ d ∈ rim ∪ hole, let p := arcCell q d
       QClock.time (move k p).1 (move k p).2 = shift 32 (QClock.time p.1 p.2))
    (far : ∀ d ∈ rim ∪ hole, let p := arcCell q d
       QClock.time p.1 p.2 = 0 ∨ 2 < QClock.time p.1 p.2) :
    hit QClock.time (n+2) (move k q) = hit QClock.time (n-32+2) q := by
  have occ {d} (hd : d ∈ rim ∪ hole) :
      occupied QClock.time (n+2) (arcCell (move k q) d) =
        occupied QClock.time (n-32+2) (arcCell q d) := by
    simp only [arc_move,occupied,ht d hd,q_occupancy _ _ (far d hd)]
  simp only [hit,upper_move,isHeart]
  congr 3
  apply propext
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun d hd => (occ (Finset.mem_union_left _ hd)) ▸ a d hd,
      fun d hd => (occ (Finset.mem_union_right _ hd)) ▸ b d hd⟩
  · rintro ⟨a,b⟩
    exact ⟨fun d hd => (occ (Finset.mem_union_left _ hd)).symm ▸ a d hd,
      fun d hd => (occ (Finset.mem_union_right _ hd)).symm ▸ b d hd⟩

private theorem face_transport (k : ℤ) (q : Cell) (n : ℕ)
    (ht : ∀ p : Cell, p ∈ corners q ∨ p=interior q →
      birth (halfMove k p).1 (halfMove k p).2 = shift 32 (birth p.1 p.2)) :
    isFace birth n (move k q) = isFace birth (n-32) q := by
  have occ {p} (hp : p∈corners q ∨ p=interior q) :
      occupied birth n (halfMove k p) = occupied birth (n-32) p := by
    simp only [occupied,ht p hp,ordinary_occupancy]
  simp only [isFace,move,corners_shift,interior_shift,shiftSet,Finset.forall_mem_image]
  change decide ((∀ p∈corners q, occupied birth n (halfMove k p)=true) ∧
    occupied birth n (halfMove k (interior q))=false) = _
  congr 1
  apply propext
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun p hp => (occ (Or.inl hp)) ▸ a p hp, (occ (Or.inr rfl)) ▸ b⟩
  · rintro ⟨a,b⟩
    exact ⟨fun p hp => (occ (Or.inl hp)).symm ▸ a p hp, (occ (Or.inr rfl)).symm ▸ b⟩

private theorem ordinary_neg (x y : ℤ) (hx : x≤0) (hy : y≤0)
    (a : x-y<16) (b : y-x<16) : birth (x-16) (y-16) = shift 32 (birth x y) := by
  have e := CentrePeriod.diagonal_period (-x) (-y) (by omega) (by omega) (by omega) (by omega)
  rw [show -x+16 = -(x-16) by omega,show -y+16 = -(y-16) by omega] at e
  simpa only [birth_neg_x,birth_neg_y] using e

private def ArcBounds (c p : Cell) : Prop :=
    c.1-6 ≤ p.1 ∧ p.1 ≤ c.1+6 ∧ c.2-6 ≤ p.2 ∧ p.2 ≤ c.2+6 ∧
    -24 ≤ p.2-p.1 ∧ p.2-p.1 ≤ 24

private def FaceBounds (c p : Cell) : Prop :=
    c.1/2-4 ≤ p.1 ∧ p.1 ≤ c.1/2+4 ∧ c.2/2-4 ≤ p.2 ∧ p.2 ≤ c.2/2+4 ∧
    -16 < p.2-p.1 ∧ p.2-p.1 < 16

private theorem comparison_step (k : ℤ) (c : Cell) (n : ℕ)
    (tail : (k=8 ∧ 48≤c.1) ∨ (k= -8 ∧ c.1≤-49))
    (lo : -15≤c.2-c.1) (hi : c.2-c.1≤15)
    (ab : ∀ r d, d∈rim ∪ hole → ArcBounds c (arcCell (anchor c r) d))
    (fb : ∀ p, p∈corners (anchor c false) ∨ p=interior (anchor c false) → FaceBounds c p) :
    comparison birth QClock.time n (move k c) =
      comparison birth QClock.time (n-32) c := by
  have tq (r : Bool) (d : Cell) (hd : d∈rim ∪ hole) :
      let p := arcCell (anchor c r) d
      QClock.time (move k p).1 (move k p).2 = shift 32 (QClock.time p.1 p.2) := by
    obtain ⟨a,b,e,f,g,h⟩ := ab r d hd
    rcases tail with ⟨rfl,j⟩ | ⟨rfl,j⟩
    · simpa only [move,plus,scale,show (4:ℤ)*8 = 32 by decide,add_comm (32:ℤ)] using
        QTail.time_pos (arcCell (anchor c r) d).1 (arcCell (anchor c r) d).2 (by omega) (by omega) (by omega) (by omega)
    · simpa only [move,plus,scale,show (4:ℤ)*(-8) = -32 by decide,add_comm (-32:ℤ),sub_eq_add_neg] using
        QTail.time_neg (arcCell (anchor c r) d).1 (arcCell (anchor c r) d).2 (by omega) (by omega) (by omega) (by omega)
  have fq (r : Bool) (d : Cell) (hd : d∈rim ∪ hole) :
      let p := arcCell (anchor c r) d
      QClock.time p.1 p.2 = 0 ∨ 2 < QClock.time p.1 p.2 := by
    obtain ⟨a,b,e,f,g,h⟩ := ab r d hd
    apply QTail.far_time
    rcases tail with ⟨_,j⟩ | ⟨_,j⟩
    · left; constructor <;> omega
    · right; constructor <;> omega
  have tb (p : Cell) (hp : p∈corners (anchor c false) ∨ p=interior (anchor c false)) :
      birth (halfMove k p).1 (halfMove k p).2 = shift 32 (birth p.1 p.2) := by
    obtain ⟨a,b,e,f,g,h⟩ := fb p hp
    rcases tail with ⟨rfl,j⟩ | ⟨rfl,j⟩
    · simpa only [halfMove,plus,scale,show (2:ℤ)*8 =16 by decide,add_comm (16:ℤ)] using
        CentrePeriod.diagonal_period p.1 p.2 (by omega) (by omega) (by omega) (by omega)
    · simpa only [halfMove,plus,scale,show (2:ℤ)*(-8) = -16 by decide,add_comm (-16:ℤ),sub_eq_add_neg] using
        ordinary_neg p.1 p.2 (by omega) (by omega) (by omega) (by omega)
  have ord : (move k c).1 < (move k c).2 ↔ c.1 < c.2 := by simp [move,plus,scale]
  simp only [comparison,anchor_move,heart_transport k _ n (tq false) (fq false),
    heart_transport k _ n (tq true) (fq true),face_transport k _ n tb,ord]

private theorem period_strip
    (middle : ∀ (c : Cell), -80≤c.1 → c.1<80 → -15≤c.2-c.1 → c.2-c.1≤15 →
      c.1%2≠c.2%2 → ∀ n : ℕ, comparison birth QClock.time n c=true)
    (ab : ∀ (c : Cell), -15≤c.2-c.1 → c.2-c.1≤15 →
      ∀ r d, d∈rim ∪ hole → ArcBounds c (arcCell (anchor c r) d))
    (fb : ∀ (c : Cell), -15≤c.2-c.1 → c.2-c.1≤15 →
      ∀ p, p∈corners (anchor c false) ∨ p=interior (anchor c false) → FaceBounds c p)
    (c : Cell) (lo : -15≤c.2-c.1) (hi : c.2-c.1≤15) (par : c.1%2≠c.2%2) (n : ℕ) :
    comparison birth QClock.time n c=true := by
  generalize hm : c.1.natAbs = m
  induction m using Nat.strong_induction_on generalizing c n with
  | h m ih =>
    by_cases left : -80≤c.1
    · by_cases right : c.1<80
      · exact middle c left right lo hi par n
      let p : Cell := (c.1-32,c.2-32)
      have roundtrip : move 8 p = c := by ext <;> simp [move,plus,scale,p]
      have l : -15≤p.2-p.1 := by dsimp [p]; omega
      have h : p.2-p.1≤15 := by dsimp [p]; omega
      have step := comparison_step 8 p n (Or.inl ⟨rfl,by dsimp [p]; omega⟩)
        l h (ab p l h) (fb p l h)
      rw [roundtrip] at step
      rw [step]
      have small : p.1.natAbs < m := by
        rw [← hm]
        have e : ((p.1.natAbs:ℕ):ℤ) = p.1 := by simp [p,abs_of_nonneg (show 0≤c.1-32 by omega)]
        have f : ((c.1.natAbs:ℕ):ℤ) = c.1 := by simp [abs_of_nonneg (show 0≤c.1 by omega)]
        dsimp [p] at e ⊢; omega
      exact ih _ small p l h (by dsimp [p]; omega) (n-32) rfl
    · let p : Cell := (c.1+32,c.2+32)
      have roundtrip : move (-8) p = c := by ext <;> simp [move,plus,scale,p]
      have l : -15≤p.2-p.1 := by dsimp [p]; omega
      have h : p.2-p.1≤15 := by dsimp [p]; omega
      have step := comparison_step (-8) p n (Or.inr ⟨rfl,by dsimp [p]; omega⟩)
        l h (ab p l h) (fb p l h)
      rw [roundtrip] at step
      rw [step]
      have small : p.1.natAbs < m := by
        rw [← hm]
        have e : ((p.1.natAbs:ℕ):ℤ) = -p.1 := by simp [p,abs_of_nonpos (show c.1+32≤0 by omega)]
        have f : ((c.1.natAbs:ℕ):ℤ) = -c.1 := by simp [abs_of_nonpos (show c.1≤0 by omega)]
        dsimp [p] at e ⊢; omega
      exact ih _ small p l h (by dsimp [p]; omega) (n-32) rfl

/-- The 160 central columns decide the whole diagonal strip at all stages. -/
theorem tail_of_middle
    (middle : ∀ (c : Cell), -80≤c.1 → c.1<80 → -15≤c.2-c.1 → c.2-c.1≤15 →
      c.1%2≠c.2%2 → ∀ n : ℕ, comparison birth QClock.time n c=true)
    (c : Cell) (lo : -15≤c.2-c.1) (hi : c.2-c.1≤15) (par : c.1%2≠c.2%2) (n : ℕ) :
    comparison birth QClock.time n c=true :=
  period_strip middle (fun c hl hu r d hd => SeamGeometry.arc_bounds c r d hl hu hd)
    (fun c hl hu p hp => SeamGeometry.face_bounds c false p hl hu hp) c lo hi par n

/-- The exact heart/rectangle match at every point of the diagonal strip. -/
theorem all_stages (c : Cell) (lo : -15≤c.2-c.1) (hi : c.2-c.1≤15)
    (par : c.1%2≠c.2%2) (n : ℕ) : comparison birth QClock.time n c=true :=
  tail_of_middle SeamFaces.middle c lo hi par n

end OpenMath.A211008.SeamTail
end

/- AllFaces -/
section
namespace OpenMath.A211008.AllFaces
open OpenMath.A336532 LocalTemplate FaceModel

/-- Count the upper Q hearts over a fixed doubled ordinary center,
including centers whose matching preimage crosses the reflection line. -/
theorem comparison_all (n : ℕ) (c : Cell) (par : c.1%2 ≠ c.2%2) :
    comparison CentreTiles.birth QClock.time n c = true := by
  by_cases up : 17 ≤ c.2-c.1
  · exact FarFaces.far_high n c par up
  by_cases down : c.2-c.1 ≤ -17
  · exact FarFaces.far_low n c down
  exact SeamTail.tail_of_middle SeamFaces.middle c (by omega) (by omega) par n

end OpenMath.A211008.AllFaces
end

/- Full -/
section
namespace OpenMath.A211008
open OMA.S_oeis_a211008

/-- Each two-unit rectangular face at stage n corresponds to one geometric
heart among the Q-toothpicks at stage n+2. -/
theorem full (n : ℕ) (_hn : 1 ≤ n) : rectangleCount n = heartCount (n+2) :=
  counts_of_comparison n (AllFaces.comparison_all n) FaceSymmetry.mirror
    FaceSymmetry.mirror_mirror FaceSymmetry.upper_mirror (FaceSymmetry.heart_mirror (n+2))
    (FaceSymmetry.face_neg n)
end OpenMath.A211008
end

theorem OMA.solution : type_of% @OMA.S_oeis_a211008.main := OpenMath.A211008.full
