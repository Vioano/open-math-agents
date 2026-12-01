import HoneycombData
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! All-layer shell counts for the published geodesic regular tree of {3,5,3}.
The geometric identification of this tree with the honeycomb is the result
of Celińska-Kopczyńska and Kopczyński cited in the accompanying proof. -/
namespace A356837

set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev State := Fin 569
abbrev Counts := State → ℤ

def root : State := 568

def rootVector (s : State) : ℤ := if s = root then 1 else 0

/-- The little-endian base-1024 digits encode predecessor labels plus one. -/
def predecessors : ℕ → ℕ → List State
  | 0, _ => []
  | k + 1, word =>
    if word = 0 then [] else
      ⟨((word % 1024) - 1) % 569, Nat.mod_lt _ (by decide)⟩ ::
        predecessors k (word / 1024)

def ports (s : State) : List State :=
  predecessors TreeData.predecessorFuel TreeData.predecessorWords[s.val]!

private def gather (v : Counts) : List State → ℤ
  | [] => 0
  | s :: ss => v s + gather v ss

def transfer : Counts →ₗ[ℤ] Counts where
  toFun v s := gather v (ports s)
  map_add' f g := by
    funext s
    change gather (f + g) (ports s) = gather f (ports s) + gather g (ports s)
    induction ports s with
    | nil => simp [gather]
    | cons a l ih => simp [gather, ih, add_add_add_comm]
  map_smul' c f := by
    funext s
    change gather (c • f) (ports s) = c * gather f (ports s)
    induction ports s with
    | nil => simp [gather]
    | cons a l ih =>
      change c * f a + gather (c • f) l = c * (f a + gather f l)
      rw [ih, mul_add]

/-- Each occurrence of a predecessor contributes separately to the next layer. -/
theorem transfer_apply (v : Counts) (s : State) :
    transfer v s = ∑ j : Fin (ports s).length, v ((ports s).get j) := by
  change gather v (ports s) = _
  generalize ports s = l
  induction l with
  | nil => simp [gather]
  | cons a l ih =>
    change v a + gather v l = ∑ j : Fin (l.length+1), v ((a::l).get j)
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at ih ⊢
    exact congrArg (fun z => v a + z) ih

/-- Layer populations obtained by counting walks down the rooted child table. -/
def population : ℕ → Counts
  | 0 => rootVector
  | n + 1 => transfer (population n)

def total : Counts →ₗ[ℤ] ℤ :=
  ∑ s : State, LinearMap.proj s

def shells (n : ℕ) : ℤ := total (population n)

def witness (n : ℕ) (s : State) : ℤ :=
  Int.ofNat (((TreeData.witnesses[n]!)[s.val / 16]! >>> (TreeData.bitsPerCount * (s.val % 16)))
    % (2 ^ TreeData.bitsPerCount))

/-- Apply the denominator in ascending degree to a window of eight layers. -/
def window {V : Type*} [AddCommGroup V] [Module ℤ V]
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V) : V :=
  v₇ + (-13 : ℤ) • v₆ + (11 : ℤ) • v₅ + (-29 : ℤ) • v₄ +
    (29 : ℤ) • v₃ + (-11 : ℤ) • v₂ + (13 : ℤ) • v₁ - v₀

theorem map_window {V W : Type*} [AddCommGroup V] [Module ℤ V]
    [AddCommGroup W] [Module ℤ W] (f : V →ₗ[ℤ] W) (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V) :
    f (window v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇) =
      window (f v₀) (f v₁) (f v₂) (f v₃) (f v₄) (f v₅) (f v₆) (f v₇) := by
  simp [window]

def residual (k : ℕ) : Counts :=
  window (population k) (population (k+1)) (population (k+2)) (population (k+3))
    (population (k+4)) (population (k+5)) (population (k+6)) (population (k+7))

theorem residual_succ (k : ℕ) : residual (k+1) = transfer (residual k) := by
  rw [residual, residual, map_window]
  rfl


/-- Finite verifications indexed by the destination state. -/
def checkState (index : ℕ) : Bool :=
  let s : State := ⟨index % 569, Nat.mod_lt _ (by decide)⟩
  (List.range 9).all (fun n => decide (transfer (witness n) s = witness (n+1) s)) &&
    decide (window (witness 2) (witness 3) (witness 4) (witness 5)
      (witness 6) (witness 7) (witness 8) (witness 9) s = 0)

end A356837
