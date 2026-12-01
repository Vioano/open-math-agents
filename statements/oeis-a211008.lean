import Mathlib

/-!
# Area-two toothpick faces and Q-toothpick hearts

Source: Omar E. Pol's conjecture in https://oeis.org/A211008 and
https://oeis.org/A188346 (September 2012).
The ordinary growth rule is A139250. The arc orientations, endpoint rule and
eight-arc heart are described by Nathaniel Johnston in
https://njohnston.ca/2011/03/the-q-toothpick-cellular-automaton/
and its linked count_shapes.c. One unit is half an ordinary toothpick.
-/

namespace OMA.S_oeis_a211008

abbrev Point := ℤ × ℤ
abbrev Tooth := Point × Bool

/-- The tooth is vertical when its orientation is true. -/
def direction (t : Tooth) : Point := if t.2 then (0, 1) else (1, 0)

def ends (t : Tooth) : Finset Point := {t.1 + direction t, t.1 - direction t}

def contacts (t : Tooth) : Finset Point := insert t.1 (ends t)

/-- At each exposed end, add a perpendicular tooth centered at that end. -/
def growTeeth (T : Finset Tooth) : Finset Tooth :=
  T ∪ T.biUnion fun t =>
    ((ends t).filter fun p => (T.filter fun u => p ∈ contacts u) = {t}).image
      fun p => (p, !t.2)

def teeth : ℕ → Finset Tooth
  | 0 => ∅
  | 1 => {((0, 0), true)}
  | n + 2 => growTeeth (teeth (n + 1))

/-- The undirected unit edge from p to q is covered by an ordinary tooth. -/
def wall (T : Finset Tooth) (p q : Point) : Bool :=
  decide (∃ t ∈ T, (t.1 = p ∧ q ∈ ends t) ∨ (t.1 = q ∧ p ∈ ends t))

/-- The six boundary unit edges are present and the shared internal edge is free.
The lower-left corner and the direction of the long side specify a face uniquely. -/
def rectangleAt (T : Finset Tooth) (p : Point) (vertical : Bool) : Bool :=
  let a : Point := if vertical then (0, 1) else (1, 0)
  let b : Point := if vertical then (1, 0) else (0, 1)
  let u := p + a
  let v := u + a
  wall T p u && wall T u v && wall T (p + b) (u + b) && wall T (u + b) (v + b) &&
    wall T p (p + b) && wall T v (v + b) && !wall T u (u + b)

def rectangleCount (n : ℕ) : ℕ :=
  let T := teeth n
  let corners := T.biUnion contacts
  ((corners ×ˢ (Finset.univ : Finset Bool)).filter fun r => rectangleAt T r.1 r.2).card

/-- A quarter-circle in the unit square with the given lower-left corner.
The second coordinate gives the circle center within that square:
0 = southwest, 1 = southeast, 2 = northeast, 3 = northwest. -/
abbrev Arc := Point × Fin 4

def rotate (o : Fin 4) (v : Point) : Point :=
  match o.val with
  | 0 => v
  | 1 => (-v.2, v.1)
  | 2 => (-v.1, -v.2)
  | _ => (v.2, -v.1)

/-- Place a relative pattern of arcs after a quarter-turn rotation and translation. -/
def relativeArc (a : Arc) (v : Point) (o : Fin 4) : Arc :=
  (a.1 + rotate a.2 v, a.2 + o)

/-- At each endpoint there are two possible smooth continuations.
The pairs below describe them at the two endpoints of the candidate arc. -/
def neighbors (a : Arc) : (Arc × Arc) × (Arc × Arc) :=
  ((relativeArc a (-1, 1) 2, relativeArc a (-1, 0) 1),
   (relativeArc a (0, -1) 3, relativeArc a (1, -1) 2))

def candidates (a : Arc) : Finset Arc :=
  let (u, v) := neighbors a
  {u.1, u.2, v.1, v.2}

/-- A single occupied continuation at either endpoint exposes it.
All additions use the previous generation simultaneously. -/
def growArcs (Q : Finset Arc) : Finset Arc :=
  let squares := Q.image Prod.fst
  Q ∪ (Q.biUnion candidates).filter fun a =>
    let (u, v) := neighbors a
    decide (a.1 ∉ squares) &&
      (xor (decide (u.1 ∈ Q)) (decide (u.2 ∈ Q)) ||
       xor (decide (v.1 ∈ Q)) (decide (v.2 ∈ Q)))

def arcs : ℕ → Finset Arc
  | 0 => ∅
  | 1 => {((0, 0), 0)}
  | n + 2 => growArcs (arcs (n + 1))

/-- Johnston's heart has eight boundary arcs and two unoccupied adjacent squares.
The anchor is the first boundary arc, and its orientation selects one of the four
rotations of the heart. -/
def heartAt (Q : Finset Arc) (occupied : Finset Point) (a : Arc) : Bool :=
  let rim : List (Point × Fin 4) :=
    [((0, 0), 0), ((-1, 1), 2), ((-1, 2), 1), ((0, 2), 0),
     ((1, 2), 1), ((2, 2), 0), ((2, 1), 3), ((1, 0), 1)]
  rim.all (fun w => decide (relativeArc a w.1 w.2 ∈ Q)) &&
    decide (a.1 + rotate a.2 (0, 1) ∉ occupied) &&
    decide (a.1 + rotate a.2 (1, 1) ∉ occupied)

def heartCount (n : ℕ) : ℕ :=
  let Q := arcs n
  let occupied := Q.image Prod.fst
  (Q.filter fun a => heartAt Q occupied a).card

theorem main : ∀ n : ℕ, 1 ≤ n → rectangleCount n = heartCount (n + 2) := by
  sorry

end OMA.S_oeis_a211008
