import QGlobal
import QSchedule

namespace OpenMath.A211008.PhysicalTips

open OpenMath.A336532.CentreTiles LocalTemplate QClock

private def unitBox (d : Cell) : Prop := -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1
private instance (d : Cell) : Decidable (unitBox d) := by unfold unitBox; infer_instance

/-- Each port has two possible parent arcs and a same-side sibling. -/
def paired {α : Type} (C : Cell → α) (p : Cell) : Prop :=
  let read := fun d => C (port p d)
  (read (-1,1) = read (-1,0) ∨ read (0,1) = read (0,0)) ∧
  (read (0,-1) = read (1,-1) ∨ read (1,0) = read (0,0))

private instance {α : Type} [DecidableEq α] (C : Cell → α) (p : Cell) : Decidable (paired C p) := by
  unfold paired
  infer_instance

private theorem transport {α β : Type} {C : Cell → α} {D : Cell → β} (f : α → β)
    {p r : Cell} (h : ∀ d, unitBox d → D (port r d) = f (C (port p d)))
    (old : paired C p) : paired D r := by
  unfold paired at *
  dsimp only at *
  rw [h (-1,1) (by decide),h (-1,0) (by decide),h (0,1) (by decide),h (0,0) (by decide),
    h (0,-1) (by decide),h (1,-1) (by decide),h (1,0) (by decide)]
  grind

private theorem port_translate (z p d : Cell) :
    port (plus (scale 4 z) p) d = plus (scale 4 z) (port p d) := by
  simp [port,direction_shift,plus_assoc]

private theorem chart_checked : ∀ i j : Fin 4, paired chart ((i.val:ℤ),(j.val:ℤ)) := by
  decide +kernel

theorem paired_chart (p : Cell) : paired chart p := by
  let i : Fin 4 := ⟨(p.1%4).toNat,by omega⟩
  let j : Fin 4 := ⟨(p.2%4).toNat,by omega⟩
  let z : Cell := (p.1/4,p.2/4)
  have hp : p = plus (scale 4 z) ((i.val:ℤ),(j.val:ℤ)) := by
    ext <;> simp [plus,scale,z,i,j] <;> omega
  apply transport (plus (scale 2 z)) _ (chart_checked i j)
  intro d _
  rw [hp,port_translate,chart_shift]

private theorem port_bounds (p d : Cell) (hd : unitBox d) :
    p.1-1 ≤ (port p d).1 ∧ (port p d).1 ≤ p.1+1 ∧
    p.2-1 ≤ (port p d).2 ∧ (port p d).2 ≤ p.2+1 := by
  unfold unitBox at hd
  unfold port rotate
  split_ifs <;> dsimp only [plus] <;> omega

private abbrev T (p : Cell) := time p.1 p.2

private theorem far (x y : ℤ) (gap : 5 ≤ y-x) : paired T (x,y) := by
  apply transport (fun p : Cell => shift 2 (birth p.1 p.2)) _ (paired_chart (x,y))
  intro d hd
  have b := port_bounds (x,y) d hd
  dsimp only at b
  exact time_projected (by omega)

private def baseTest (i : Fin 96) (j : Fin 5) : Prop :=
  let x : ℤ := i.val - 48
  paired (fun p => FastClocks.time p.1 p.2) (x,x+j.val)
private instance (i : Fin 96) (j : Fin 5) : Decidable (baseTest i j) := by unfold baseTest; infer_instance

set_option maxRecDepth 16384 in
private theorem base_checked : ∀ i j, baseTest i j := by decide +kernel

private theorem middle (x d : ℤ) (hx : -48≤x) (hx' : x<48) (d₁ : 0≤d) (d₂ : d≤4) :
    paired T (x,x+d) := by
  let i : Fin 96 := ⟨(x+48).toNat,by omega⟩
  let j : Fin 5 := ⟨d.toNat,by omega⟩
  have hi : (i.val:ℤ)-48=x := by dsimp [i]; omega
  have hj : (j.val:ℤ)=d := by dsimp [j]; omega
  simpa only [baseTest,FastClocks.time_eq,hi,hj] using base_checked i j

private theorem push (x y k : ℤ) (hs : (k=8 ∧ 13≤x ∧ 13≤y) ∨ (k= -8 ∧ x≤ -13 ∧ y≤ -13))
    (gap : 0≤y-x ∧ y-x≤4) (h : paired T (x,y)) : paired T (x+4*k,y+4*k) := by
  apply transport (shift 32) _ h
  intro d hd
  have b := port_bounds (x,y) d hd
  dsimp only at b
  have tr := port_translate (k,k) (x,y) d
  change port (4*k+x,4*k+y) d = _ at tr
  rw [add_comm _ x,add_comm _ y] at tr
  rw [tr]
  rcases hs with ⟨rfl,hx,hy⟩|⟨rfl,hx,hy⟩
  · change time (32+_) (32+_) = _
    rw [add_comm 32 _,add_comm 32 _]
    exact QTail.time_pos (port (x,y) d).1 (port (x,y) d).2 (by omega) (by omega) (by omega) (by omega)
  · simpa only [T,plus,scale,show 4*(-8:ℤ)= -32 by decide,add_comm (-32), sub_eq_add_neg] using
      QTail.time_neg (port (x,y) d).1 (port (x,y) d).2 (by omega) (by omega) (by omega) (by omega)

private theorem boundary (x d : ℤ) (lo : 0≤d) (hi : d≤4) : paired T (x,x+d) := by
  by_cases a : 48≤x
  · have h := push (x-32) (x-32+d) 8 (Or.inl ⟨rfl,by omega,by omega⟩) (by omega)
      (boundary (x-32) d lo hi)
    convert h using 2 <;> omega
  by_cases b : x < -48
  · have h := push (x+32) (x+32+d) (-8) (Or.inr ⟨rfl,by omega,by omega⟩) (by omega)
      (boundary (x+32) d lo hi)
    convert h using 2 <;> omega
  exact middle x d (by omega) (by omega) lo hi
termination_by x.natAbs
decreasing_by all_goals omega

private theorem mirror (x y : ℤ) : paired T (y,x) ↔ paired T (x,y) := by
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    norm_num [paired,port,rotate,direction,plus,hx,hy,T] <;>
    simp only [time,min_comm,max_comm] <;> grind

/-- At either endpoint the two possible parents have the same history, or the
sibling has exactly the same history as the candidate. -/
theorem clock_paired (p : Cell) : paired (fun q => time q.1 q.2) p := by
  have upper (x y : ℤ) (h : x≤y) : paired T (x,y) := by
    by_cases d : 5≤y-x
    · exact far x y d
    · simpa only [add_sub_cancel] using boundary x (y-x) (by omega) (by omega)
  rcases le_total p.1 p.2 with h|h
  · exact upper _ _ h
  · exact (mirror _ _).mpr (upper _ _ h)


/-- Integer corner in the candidate's unit square, in counterclockwise order
from orientation zero, whose first and second tips are (0,1) and (1,0). -/
def tipOffset (o : Fin 4) (second : Bool) : Cell :=
  if o=0 then (if second then (1,0) else (0,1))
  else if o=1 then (if second then (1,1) else (0,0))
  else if o=2 then (if second then (0,1) else (1,0))
  else (if second then (0,0) else (1,1))

/-- All four unit squares having the specified lattice point as a corner. -/
def incidentSquares (v : Cell) : Finset Cell :=
  {v, plus v (-1,0), plus v (0,-1), plus v (-1,-1)}

/-- The candidate, its two smooth continuations and its sibling exhaust the
four available incident squares, in every orientation and at either tip. -/
theorem four_squares : ∀ o : Fin 4, ∀ second : Bool,
    incidentSquares (tipOffset o second) =
    if second then {(0,0), rotate o (0,-1), rotate o (1,-1), rotate o (1,0)}
    else {(0,0), rotate o (-1,1), rotate o (-1,0), rotate o (0,1)} := by
  decide +kernel

theorem four_distinct : ∀ o : Fin 4, ∀ second : Bool,
    (if second then [(0,0), rotate o (0,-1), rotate o (1,-1), rotate o (1,0)]
     else [(0,0), rotate o (-1,1), rotate o (-1,0), rotate o (0,1)]).Nodup := by
  decide +kernel

/-- Every allowed arc in these four squares actually meets the tip.
Translation preserves the parity of the allowed orientations modulo two. -/
theorem each_meets : ∀ i j : Fin 2, ∀ second : Bool,
    let p : Cell := (i.val,j.val)
    let o := direction p
    let v := tipOffset o second
    ∀ d ∈ incidentSquares v,
      let u := direction (plus p d)
      plus d (tipOffset u false) = v ∨ plus d (tipOffset u true) = v := by
  decide +kernel

/-- Count the occupied arcs in the four distinct incident squares. A new arc
can continue the unique old arc when that arc belongs to one of the two parents. -/
def exposed (candidate parent1 parent2 sibling : Bool) : Bool :=
  decide ([candidate,parent1,parent2,sibling].count true = 1) && (parent1 || parent2)

def exposedRule (v : Cell → Bool) (p : Cell) : Bool :=
  let r := fun d => v (port p d)
  v p || (exposed (v p) (r (-1,1)) (r (-1,0)) (r (0,1)) ||
    exposed (v p) (r (0,-1)) (r (1,-1)) (r (1,0)))

private theorem boolean_rule : ∀ p a b c d s t : Bool,
    ((a=b ∨ s=p) ∧ (c=d ∨ t=p)) →
    (p || (xor a b || xor c d)) = (p || (exposed p a b s || exposed p c d t)) := by
  decide +kernel

private theorem port_zero (p : Cell) : port p (0,0)=p := by
  unfold port rotate
  split_ifs <;> simp [plus]

private theorem actual_paired (n : ℕ) (p : Cell) : paired (QDynamics.qState n) p := by
  apply transport (fun t : ℕ => decide (0<t ∧ t≤n)) _ (clock_paired p)
  intro d _
  exact QDynamics.state_of_clock time origin equation n (port p d)

private theorem rel_pos (p d : Cell) (o : Fin 4) :
    (OMA.S_oeis_a211008.relativeArc (p,QDynamics.kind p) d o).1 = port p d := by
  simp [OMA.S_oeis_a211008.relativeArc,port,QDynamics.kind_direction,QDynamics.rotation_agrees,plus]
  rfl

/-- Johnston's endpoint-counting update agrees with the exposed-tip update
on every reachable stage of the single-arc process. -/
theorem original_eq_exposed (n : ℕ) (p : Cell) :
    QDynamics.localRule (QDynamics.qState n) p = exposedRule (QDynamics.qState n) p := by
  have h := actual_paired n p
  simp only [paired,port_zero] at h
  simp only [QDynamics.localRule,OMA.S_oeis_a211008.neighbors,rel_pos,exposedRule]
  exact boolean_rule _ _ _ _ _ _ _ h

theorem exposed_next (n : ℕ) (p : Cell) :
    QDynamics.qState (n+2) p = exposedRule (QDynamics.qState (n+1)) p :=
  (QDynamics.state_next n p).trans (original_eq_exposed (n+1) p)

/-- Growth with a single initial arc and a direct count of all four incident arcs. -/
def physical : ℕ → Cell → Bool
  | 0, _ => false
  | 1, p => decide (p=(0,0))
  | n+2, p => exposedRule (physical (n+1)) p

theorem physical_eq_johnston (n : ℕ) : physical n = QDynamics.qState n := by
  induction n with
  | zero => funext p; simp [physical,QDynamics.qState,OMA.S_oeis_a211008.arcs]
  | succ n ih =>
    cases n with
    | zero =>
      funext p
      by_cases h : p=(0,0)
      · subst p; decide
      · simp [physical,QDynamics.qState,OMA.S_oeis_a211008.arcs,h,Prod.ext_iff]
    | succ n =>
      funext p
      change exposedRule (physical (n+1)) p = QDynamics.qState (n+2) p
      rw [ih,exposed_next]

end OpenMath.A211008.PhysicalTips
