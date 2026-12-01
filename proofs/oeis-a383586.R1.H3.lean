import OMAReductions.R_oeis_a383586_R1


/-! A residue certificate for the seven reservoir witnesses in
lefttosolve2/open-math-agents pull request 168638 by Air-crypto, using hulkholden's statement.
It verifies all seven depths from four through ten by the Lean kernel. -/

/-! A large fourth vessel projects to three vessels with one additional
operation: any coordinate may double. The bound on the sum of the three
small coordinates propagates at every move, and keeps the reservoir positive. -/
namespace OpenMath.Pour

open OMA.S_oeis_a383586

abbrev Trip := ℕ × ℕ × ℕ

def drop (a : State) : Trip := (a 0, a 1, a 2)
def dropSum (a : State) : ℕ := a 0 + a 1 + a 2

def smallZero (t : Trip) : Prop := t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0

inductive smallStep : Trip → Trip → Prop where
  | xy (x y z : ℕ) (h : x ≤ y) : smallStep (x,y,z) (2*x,y-x,z)
  | xz (x y z : ℕ) (h : x ≤ z) : smallStep (x,y,z) (2*x,y,z-x)
  | yx (x y z : ℕ) (h : y ≤ x) : smallStep (x,y,z) (x-y,2*y,z)
  | yz (x y z : ℕ) (h : y ≤ z) : smallStep (x,y,z) (x,2*y,z-y)
  | zx (x y z : ℕ) (h : z ≤ x) : smallStep (x,y,z) (x-z,y,2*z)
  | zy (x y z : ℕ) (h : z ≤ y) : smallStep (x,y,z) (x,y-z,2*z)
  | doubleX (x y z : ℕ) : smallStep (x,y,z) (2*x,y,z)
  | doubleY (x y z : ℕ) : smallStep (x,y,z) (x,2*y,z)
  | doubleZ (x y z : ℕ) : smallStep (x,y,z) (x,y,2*z)

def smallEmpty : ℕ → Trip → Prop
  | 0, t => smallZero t
  | d+1, t => smallZero t ∨ ∃ u, smallStep t u ∧ smallEmpty d u

private theorem total_split (a : State) : total a = dropSum a + a 3 := by
  simp [total, dropSum, Fin.sum_univ_four, Nat.add_assoc]

private theorem zero_small {a : State} (h : 0 < a 3) (hz : hasZero a) : smallZero (drop a) := by
  obtain ⟨i,hi⟩ := hz
  fin_cases i <;> simp_all [smallZero,drop]

private theorem project_move {a b : State} (hr : dropSum a < a 3) (h : pour a b) :
    smallStep (drop a) (drop b) ∧ dropSum b ≤ 2*dropSum a ∧ total b = total a := by
  obtain ⟨i,j,hij,hle,rfl⟩ := h
  rw [total_split,total_split]
  unfold dropSum at hr ⊢
  unfold drop
  fin_cases i <;> fin_cases j <;> simp_all
  all_goals first
    | exact ⟨smallStep.xy _ _ _ (by omega), by omega, by omega⟩
    | exact ⟨smallStep.xz _ _ _ (by omega), by omega, by omega⟩
    | exact ⟨smallStep.yx _ _ _ (by omega), by omega, by omega⟩
    | exact ⟨smallStep.yz _ _ _ (by omega), by omega, by omega⟩
    | exact ⟨smallStep.zx _ _ _ (by omega), by omega, by omega⟩
    | exact ⟨smallStep.zy _ _ _ (by omega), by omega, by omega⟩
    | exact ⟨smallStep.doubleX _ _ _, by omega, by omega⟩
    | exact ⟨smallStep.doubleY _ _ _, by omega, by omega⟩
    | exact ⟨smallStep.doubleZ _ _ _, by omega, by omega⟩
    | omega

theorem smallEmpty_of_reservoir {d : ℕ} {a : State}
    (large : 2^d * dropSum a < total a) (reach : canEmptyWithin d a) : smallEmpty d (drop a) := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero,one_mul,total_split] at large
    exact zero_small (by omega) reach
  | succ d ih =>
    have one : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    have s : 2*dropSum a ≤ 2^(d+1)*dropSum a := by
      rw [pow_succ,Nat.mul_assoc]
      exact le_mul_of_one_le_left (by omega) one
    have r := total_split a
    have hr : dropSum a < a 3 := by omega
    rcases reach with already|⟨b,m,next⟩
    · exact Or.inl (zero_small (by omega) already)
    · obtain ⟨move,bound,equal⟩ := project_move hr m
      refine Or.inr ⟨_,move,ih ?_ next⟩
      rw [equal]
      calc
        2^d * dropSum b ≤ 2^d * (2*dropSum a) := Nat.mul_le_mul_left _ bound
        _ = 2^(d+1) * dropSum a := by rw [pow_succ,Nat.mul_assoc]
        _ < total a := large

end OpenMath.Pour

/-! An emptying within d moves forces a nonzero integer relation among the
three small vessels. The four integers consisting of the coefficients and
zero have pairwise differences of magnitude at most 2^d. -/
namespace OpenMath.Pour

def coeffBound (B u v w : ℤ) : Prop :=
  |u| ≤ B ∧ |v| ≤ B ∧ |w| ≤ B ∧ |u-v| ≤ B ∧ |u-w| ≤ B ∧ |v-w| ≤ B

def hasRelation (B : ℤ) (t : Trip) : Prop :=
  ∃ u v w : ℤ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ coeffBound B u v w ∧
    u*t.1 + v*t.2.1 + w*t.2.2 = 0

private theorem zero_relation {B : ℤ} {t : Trip} (hB : 1 ≤ B) (h : smallZero t) :
    hasRelation B t := by
  rcases t with ⟨x,y,z⟩
  rcases h with hx|hy|hz
  · exact ⟨1,0,0,by decide,by simp [coeffBound];omega,by simp_all⟩
  · exact ⟨0,1,0,by decide,by simp [coeffBound];omega,by simp_all⟩
  · exact ⟨0,0,1,by decide,by simp [coeffBound];omega,by simp_all⟩

private theorem pull_relation {t t' : Trip} {B : ℤ} (step : smallStep t t')
    (h : hasRelation B t') : hasRelation (2*B) t := by
  obtain ⟨u,v,w,nonzero,bound,lineq⟩ := h
  simp only [coeffBound,abs_le] at bound
  cases step with
  | xy x y z h =>
    refine ⟨2*u-v,v,w, ?_, ?_, ?_⟩
    · omega
    · simp only [coeffBound,abs_le]; omega
    · simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h] at lineq ⊢
      linear_combination lineq
  | xz x y z h =>
    refine ⟨2*u-w,v,w, ?_, ?_, ?_⟩
    · omega
    · simp only [coeffBound,abs_le]; omega
    · simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h] at lineq ⊢
      linear_combination lineq
  | yx x y z h =>
    refine ⟨u,2*v-u,w, ?_, ?_, ?_⟩
    · omega
    · simp only [coeffBound,abs_le]; omega
    · simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h] at lineq ⊢
      linear_combination lineq
  | yz x y z h =>
    refine ⟨u,2*v-w,w, ?_, ?_, ?_⟩
    · omega
    · simp only [coeffBound,abs_le]; omega
    · simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h] at lineq ⊢
      linear_combination lineq
  | zx x y z h =>
    refine ⟨u,v,2*w-u, ?_, ?_, ?_⟩
    · omega
    · simp only [coeffBound,abs_le]; omega
    · simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h] at lineq ⊢
      linear_combination lineq
  | zy x y z h =>
    refine ⟨u,v,2*w-v, ?_, ?_, ?_⟩
    · omega
    · simp only [coeffBound,abs_le]; omega
    · simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h] at lineq ⊢
      linear_combination lineq
  | doubleX x y z =>
    refine ⟨2*u,v,w, ?_, ?_, ?_⟩
    · omega
    · simp only [coeffBound,abs_le]; omega
    · simp only [Nat.cast_mul,Nat.cast_ofNat] at lineq ⊢
      linear_combination lineq
  | doubleY x y z =>
    refine ⟨u,2*v,w, ?_, ?_, ?_⟩
    · omega
    · simp only [coeffBound,abs_le]; omega
    · simp only [Nat.cast_mul,Nat.cast_ofNat] at lineq ⊢
      linear_combination lineq
  | doubleZ x y z =>
    refine ⟨u,v,2*w, ?_, ?_, ?_⟩
    · omega
    · simp only [coeffBound,abs_le]; omega
    · simp only [Nat.cast_mul,Nat.cast_ofNat] at lineq ⊢
      linear_combination lineq

theorem linear_of_smallEmpty {d : ℕ} {t : Trip} (h : smallEmpty d t) :
    hasRelation (2^d) t := by
  induction d generalizing t with
  | zero => exact zero_relation (by norm_num) h
  | succ d ih =>
    rcases h with immediate | ⟨t',step,later⟩
    · exact zero_relation (by exact one_le_pow₀ (by norm_num) ) immediate
    · simpa [pow_succ, mul_comm] using (pull_relation step (ih later))

end OpenMath.Pour

/-! A one-dimensional residue test for absence of a bounded integer relation
among three nonnegative coefficients. A bounded Euclidean algorithm chooses the multiplier. The exclusion
argument applies to every integer returned, including the fuel-zero case. -/
namespace OpenMath.Pour

private def multiplier : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, s, _ => s
  | k+1, a, b, s, t => if b = 0 then s else
      multiplier k b (a%b) t (s-(a/b : ℕ)*t)

def boxClear (B x y z : ℕ) : Bool :=
  decide (B*(B+1) < z) &&
  let t := multiplier 32 x z 1 0
  let g := (t*x) % (z : ℤ)
  let r := (t*y) % (z : ℤ)
  decide (0 < z ∧ 0 < g ∧ g*B < z) && (List.range B).all fun i =>
    let a := (r*((i : ℤ)+1)) % (z : ℤ)
    decide (g*B < a ∧ a < (z : ℤ)-g*B)

private theorem not_interior {a z : ℤ} (e : a ≡ 0 [ZMOD z]) (h₀ : 0 < a) (h₁ : a < z) : False := by
  have h := e.eq
  rw [Int.emod_eq_of_lt h₀.le h₁,Int.zero_emod] at h
  omega

private theorem small_multiple {a z : ℤ} (h : a ≡ 0 [ZMOD z]) (l : -z < a) (r : a < z) : a = 0 := by
  rcases lt_trichotomy a 0 with e|e|e
  · have neg : -a ≡ 0 [ZMOD z] := by simpa only [neg_zero] using h.neg
    exact False.elim (not_interior neg (by omega) (by omega))
  · exact e
  · exact False.elim (not_interior h e r)

theorem boxClear_sound {B x y z : ℕ} {u v w : ℤ} (ok : boxClear B x y z = true)
    (hu : |u| ≤ (B : ℤ)) (hv : |v| ≤ (B : ℤ)) (_hw : |w| ≤ (B : ℤ))
    (linear : u*x + v*y + w*z = 0) : u=0 ∧ v=0 ∧ w=0 := by
  let t := multiplier 32 x z 1 0
  let g := (t*x) % (z : ℤ)
  let r := (t*y) % (z : ℤ)
  simp only [boxClear, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  change B*(B+1) < z ∧ (0 < z ∧ 0 < g ∧ g*B < z) ∧
    ∀ i < B, g*B < (r*((i : ℤ)+1)) % z ∧ (r*((i : ℤ)+1)) % z < (z : ℤ)-g*B at ok
  obtain ⟨_,⟨hz,hg,hb⟩,within⟩ := ok
  have hz' : 0 < (z : ℤ) := by exact_mod_cast hz
  have base : (t*x)*u + (t*y)*v = -(t*w)*(z : ℤ) := by linear_combination t*linear
  have left : g*u+r*v ≡ (t*x)*u+(t*y)*v [ZMOD (z : ℤ)] :=
    ((Int.mod_modEq (t*x) z).mul_right u).add ((Int.mod_modEq (t*y) z).mul_right v)
  have eq : g*u+r*v ≡ 0 [ZMOD (z : ℤ)] := left.trans (by
    rw [base]
    exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
  have exclude (u' v' : ℤ) (cu : |u'| ≤ (B : ℤ)) (vpos : 0 < v') (vle : v' ≤ B)
      (eq' : g*u'+r*v' ≡ 0 [ZMOD (z : ℤ)]) : False := by
    let i := v'.toNat-1
    have hv' : (i : ℤ)+1 = v' := by dsimp [i]; omega
    have h := within i (by dsimp [i]; omega)
    rw [hv'] at h
    have e := ((Int.mod_modEq (r*v') z).add_left (g*u')).trans eq'
    obtain ⟨lu,uu⟩ := abs_le.mp cu
    have gl := mul_le_mul_of_nonneg_left lu hg.le
    have gu := mul_le_mul_of_nonneg_left uu hg.le
    rw [mul_neg] at gl
    exact not_interior e (by omega) (by omega)
  have vzero : v = 0 := by
    rcases lt_trichotomy v 0 with vneg|e|vpos
    · have neg : g*(-u) + r*(-v) ≡ 0 [ZMOD (z : ℤ)] := by
        simpa only [mul_neg,← neg_add,neg_zero] using eq.neg
      exact False.elim (exclude (-u) (-v) (by simpa using hu) (by omega)
        (by have := (abs_le.mp hv).1; omega) neg)
    · exact e
    · exact False.elim (exclude u v hu vpos (abs_le.mp hv).2 eq)
  subst v
  simp only [mul_zero,add_zero] at eq
  obtain ⟨lu,uu⟩ := abs_le.mp hu
  have gl := mul_le_mul_of_nonneg_left lu hg.le
  have gu := mul_le_mul_of_nonneg_left uu hg.le
  rw [mul_neg] at gl
  have ux := small_multiple eq (by omega) (by omega)
  have u0 := (mul_eq_zero.mp ux).resolve_left hg.ne'
  subst u
  simp only [zero_mul,zero_add] at linear
  exact ⟨rfl,rfl,(mul_eq_zero.mp linear).resolve_right hz'.ne'⟩

end OpenMath.Pour

/-! Exact negative certificates for the bounded three-vessel game. A modular
test rules out every possible integer relation in the coefficient box. At a
state where that test gives no information, check the legal successors. -/
namespace OpenMath.Pour

private def someBox (B x y z : ℕ) : Bool :=
  boxClear B x y z || boxClear B y x z || boxClear B x z y ||
  boxClear B z x y || boxClear B y z x || boxClear B z y x

private theorem someBox_sound {B x y z : ℕ} (h : someBox B x y z = true) :
    ¬ hasRelation B (x,y,z) := by
  rintro ⟨u,v,w,nz,bounds,eqn⟩
  obtain ⟨hu,hv,hw,_⟩ := bounds
  change u*x+v*y+w*z=0 at eqn
  simp only [someBox,Bool.or_eq_true,or_assoc] at h
  rcases h with hit|hit|hit|hit|hit|hit
  · have trivial := boxClear_sound hit hu hv hw (by linear_combination eqn)
    tauto
  · have trivial := boxClear_sound hit hv hu hw (by linear_combination eqn)
    tauto
  · have trivial := boxClear_sound hit hu hw hv (by linear_combination eqn)
    tauto
  · have trivial := boxClear_sound hit hw hu hv (by linear_combination eqn)
    tauto
  · have trivial := boxClear_sound hit hv hw hu (by linear_combination eqn)
    tauto
  · have trivial := boxClear_sound hit hw hv hu (by linear_combination eqn)
    tauto

private def movesSafe (f : ℕ → ℕ → ℕ → Bool) (x y z : ℕ) : Bool :=
  (decide (y < x) || f (2*x) (y-x) z) &&
  (decide (z < x) || f (2*x) y (z-x)) &&
  (decide (x < y) || f (x-y) (2*y) z) &&
  (decide (z < y) || f x (2*y) (z-y)) &&
  (decide (x < z) || f (x-z) y (2*z)) &&
  (decide (y < z) || f x (y-z) (2*z)) &&
  f (2*x) y z && f x (2*y) z && f x y (2*z)

private theorem movesSafe_next {f : ℕ → ℕ → ℕ → Bool} {x y z : ℕ} {t : Trip}
    (h : movesSafe f x y z = true) (m : smallStep (x,y,z) t) :
    f t.1 t.2.1 t.2.2 = true := by
  simp only [movesSafe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  simp only [and_assoc] at h
  obtain ⟨hxy,hxz,hyx,hyz,hzx,hzy,hx,hy,hz⟩ := h
  cases m with
  | xy _ _ _ e => exact hxy.resolve_left (by omega)
  | xz _ _ _ e => exact hxz.resolve_left (by omega)
  | yx _ _ _ e => exact hyx.resolve_left (by omega)
  | yz _ _ _ e => exact hyz.resolve_left (by omega)
  | zx _ _ _ e => exact hzx.resolve_left (by omega)
  | zy _ _ _ e => exact hzy.resolve_left (by omega)
  | doubleX => exact hx
  | doubleY => exact hy
  | doubleZ => exact hz

def certified : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x,y,z => decide (0<x ∧ 0<y ∧ 0<z)
  | d+1, x,y,z =>
    decide (0<x ∧ 0<y ∧ 0<z) &&
      ((decide (d+1 ≤ 6) && someBox (2^(d+1)) x y z) || movesSafe (certified d) x y z)

theorem certified_step {d x y z : ℕ} (pos : 0<x ∧ 0<y ∧ 0<z)
    (xy : y<x ∨ certified d (2*x) (y-x) z = true)
    (xz : z<x ∨ certified d (2*x) y (z-x) = true)
    (yx : x<y ∨ certified d (x-y) (2*y) z = true)
    (yz : z<y ∨ certified d x (2*y) (z-y) = true)
    (zx : x<z ∨ certified d (x-z) y (2*z) = true)
    (zy : y<z ∨ certified d x (y-z) (2*z) = true)
    (dx : certified d (2*x) y z = true) (dy : certified d x (2*y) z = true)
    (dz : certified d x y (2*z) = true) : certified (d+1) x y z = true := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  refine ⟨pos,Or.inr ?_⟩
  simp only [movesSafe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,and_assoc]
  exact ⟨xy,xz,yx,yz,zx,zy,dx,dy,dz⟩

theorem certified_sound {d x y z : ℕ} (ok : certified d x y z = true) :
    ¬ smallEmpty d (x,y,z) := by
  induction d generalizing x y z with
  | zero =>
    simp only [certified,decide_eq_true_eq] at ok
    simp only [smallEmpty,smallZero]; omega
  | succ d ih =>
    simp only [certified,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨pos,box | children⟩ := ok
    · intro h
      apply someBox_sound box.2
      simpa using linear_of_smallEmpty h
    · rintro (z0 | ⟨t,step,h⟩)
      · unfold smallZero at z0; simp at z0; omega
      · exact ih (movesSafe_next children step) h

end OpenMath.Pour

namespace OpenMath.Pour

open OMA.S_oeis_a383586

/-- A certified three-vessel obstruction gives a hard four-vessel state
at every total above its reservoir bound. -/
theorem reservoir_tail_certified {d x y z S : ℕ} (ok : certified d x y z = true)
    (large : 2^d * (x+y+z) < S) : ¬diameterAtMost S d := by
  let a : State := ![x,y,z,S-(x+y+z)]
  have low : x+y+z ≤ 2^d*(x+y+z) :=
    le_mul_of_one_le_left (by omega) (Nat.one_le_pow _ _ (by decide))
  have total_eq : total a = S := by
    simp [a,total,Fin.sum_univ_four]
    omega
  intro all
  have bound : 2^d*dropSum a < total a := by
    rw [total_eq]
    simpa [a,dropSum] using large
  have reach := smallEmpty_of_reservoir bound (all a total_eq)
  exact certified_sound ok (by simpa [a,drop] using reach)

end OpenMath.Pour

namespace OpenMath.Pour

open OMA.S_oeis_a383586

set_option maxRecDepth 100000 in
private theorem c4_5_13_19 : certified 4 5 13 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c5_13_23_27 : certified 5 13 23 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_27_46_53 : certified 6 27 46 53 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_16_62_291 : certified 7 16 62 291 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_128_36_485 : certified 6 128 36 485 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_128_100_421 : certified 6 128 100 421 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_64_200_385 : certified 6 64 200 385 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_128_100_485 : certified 6 128 100 485 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_64_200_485 : certified 6 64 200 485 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_64_100_970 : certified 6 64 100 970 = true := by decide +kernel

private theorem c7_64_100_485 : certified 7 64 100 485 = true := by
  exact certified_step (by decide)
    (Or.inr c6_128_36_485) (Or.inr c6_128_100_421) (Or.inl (by decide))
    (Or.inr c6_64_200_385) (Or.inl (by decide)) (Or.inl (by decide))
    c6_128_100_485 c6_64_200_485 c6_64_100_970

set_option maxRecDepth 100000 in
private theorem c6_128_68_453 : certified 6 128 68 453 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_128_132_389 : certified 6 128 132 389 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_64_264_321 : certified 6 64 264 321 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_128_132_453 : certified 6 128 132 453 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_64_264_453 : certified 6 64 264 453 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_64_132_906 : certified 6 64 132 906 = true := by decide +kernel

private theorem c7_64_132_453 : certified 7 64 132 453 = true := by
  exact certified_step (by decide)
    (Or.inr c6_128_68_453) (Or.inr c6_128_132_389) (Or.inl (by decide))
    (Or.inr c6_64_264_321) (Or.inl (by decide)) (Or.inl (by decide))
    c6_128_132_453 c6_64_264_453 c6_64_132_906

set_option maxRecDepth 100000 in
private theorem c6_64_232_353 : certified 6 64 232 353 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_32_528_89 : certified 6 32 528 89 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_64_264_353 : certified 6 64 264 353 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_32_528_353 : certified 6 32 528 353 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_32_264_706 : certified 6 32 264 706 = true := by decide +kernel

private theorem c7_32_264_353 : certified 7 32 264 353 = true := by
  exact certified_step (by decide)
    (Or.inr c6_64_232_353) (Or.inr c6_64_264_321) (Or.inl (by decide))
    (Or.inr c6_32_528_89) (Or.inl (by decide)) (Or.inl (by decide))
    c6_64_264_353 c6_32_528_353 c6_32_264_706

set_option maxRecDepth 100000 in
private theorem c6_128_68_485 : certified 6 128 68 485 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_128_132_421 : certified 6 128 132 421 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_128_132_485 : certified 6 128 132 485 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_64_264_485 : certified 6 64 264 485 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_64_132_970 : certified 6 64 132 970 = true := by decide +kernel

private theorem c7_64_132_485 : certified 7 64 132 485 = true := by
  exact certified_step (by decide)
    (Or.inr c6_128_68_485) (Or.inr c6_128_132_421) (Or.inl (by decide))
    (Or.inr c6_64_264_353) (Or.inl (by decide)) (Or.inl (by decide))
    c6_128_132_485 c6_64_264_485 c6_64_132_970

set_option maxRecDepth 100000 in
private theorem c6_64_232_485 : certified 6 64 232 485 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_32_528_221 : certified 6 32 528 221 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_32_528_485 : certified 6 32 528 485 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_32_264_970 : certified 6 32 264 970 = true := by decide +kernel

private theorem c7_32_264_485 : certified 7 32 264 485 = true := by
  exact certified_step (by decide)
    (Or.inr c6_64_232_485) (Or.inr c6_64_264_453) (Or.inl (by decide))
    (Or.inr c6_32_528_221) (Or.inl (by decide)) (Or.inl (by decide))
    c6_64_264_485 c6_32_528_485 c6_32_264_970

set_option maxRecDepth 100000 in
private theorem c6_64_132_938 : certified 6 64 132 938 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_32_264_838 : certified 6 32 264 838 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c6_32_132_1940 : certified 6 32 132 1940 = true := by decide +kernel

private theorem c7_32_132_970 : certified 7 32 132 970 = true := by
  exact certified_step (by decide)
    (Or.inr c6_64_100_970) (Or.inr c6_64_132_938) (Or.inl (by decide))
    (Or.inr c6_32_264_838) (Or.inl (by decide)) (Or.inl (by decide))
    c6_64_132_970 c6_32_264_970 c6_32_132_1940

private theorem c8_32_132_485 : certified 8 32 132 485 = true := by
  exact certified_step (by decide)
    (Or.inr c7_64_100_485) (Or.inr c7_64_132_453) (Or.inl (by decide))
    (Or.inr c7_32_264_353) (Or.inl (by decide)) (Or.inl (by decide))
    c7_64_132_485 c7_32_264_485 c7_32_132_970

set_option maxRecDepth 100000 in
private theorem c7_944_44_1775 : certified 7 944 44 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_944_516_1303 : certified 7 944 516 1303 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_472_1032_1259 : certified 7 472 1032 1259 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_944_516_1775 : certified 7 944 516 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_472_1032_1775 : certified 7 472 1032 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_472_516_3550 : certified 7 472 516 3550 = true := by decide +kernel

private theorem c8_472_516_1775 : certified 8 472 516 1775 = true := by
  exact certified_step (by decide)
    (Or.inr c7_944_44_1775) (Or.inr c7_944_516_1303) (Or.inl (by decide))
    (Or.inr c7_472_1032_1259) (Or.inl (by decide)) (Or.inl (by decide))
    c7_944_516_1775 c7_472_1032_1775 c7_472_516_3550

set_option maxRecDepth 100000 in
private theorem c7_944_280_1539 : certified 7 944 280 1539 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_944_752_1067 : certified 7 944 752 1067 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_472_1504_787 : certified 7 472 1504 787 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_944_752_1539 : certified 7 944 752 1539 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_472_1504_1539 : certified 7 472 1504 1539 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_472_752_3078 : certified 7 472 752 3078 = true := by decide +kernel

private theorem c8_472_752_1539 : certified 8 472 752 1539 = true := by
  exact certified_step (by decide)
    (Or.inr c7_944_280_1539) (Or.inr c7_944_752_1067) (Or.inl (by decide))
    (Or.inr c7_472_1504_787) (Or.inl (by decide)) (Or.inl (by decide))
    c7_944_752_1539 c7_472_1504_1539 c7_472_752_3078

set_option maxRecDepth 100000 in
private theorem c7_472_1268_1023 : certified 7 472 1268 1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_236_481_2046 : certified 7 236 481 2046 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_472_1504_1023 : certified 7 472 1504 1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_236_3008_1023 : certified 7 236 3008 1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_236_1504_2046 : certified 7 236 1504 2046 = true := by decide +kernel

private theorem c8_236_1504_1023 : certified 8 236 1504 1023 = true := by
  exact certified_step (by decide)
    (Or.inr c7_472_1268_1023) (Or.inr c7_472_1504_787) (Or.inl (by decide))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr c7_236_481_2046)
    c7_472_1504_1023 c7_236_3008_1023 c7_236_1504_2046

set_option maxRecDepth 100000 in
private theorem c7_944_280_1775 : certified 7 944 280 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_944_752_1303 : certified 7 944 752 1303 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_944_752_1775 : certified 7 944 752 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_472_1504_1775 : certified 7 472 1504 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_472_752_3550 : certified 7 472 752 3550 = true := by decide +kernel

private theorem c8_472_752_1775 : certified 8 472 752 1775 = true := by
  exact certified_step (by decide)
    (Or.inr c7_944_280_1775) (Or.inr c7_944_752_1303) (Or.inl (by decide))
    (Or.inr c7_472_1504_1023) (Or.inl (by decide)) (Or.inl (by decide))
    c7_944_752_1775 c7_472_1504_1775 c7_472_752_3550

set_option maxRecDepth 100000 in
private theorem c7_472_1268_1775 : certified 7 472 1268 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_236_3008_271 : certified 7 236 3008 271 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_236_3008_1775 : certified 7 236 3008 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_236_1504_3550 : certified 7 236 1504 3550 = true := by decide +kernel

private theorem c8_236_1504_1775 : certified 8 236 1504 1775 = true := by
  exact certified_step (by decide)
    (Or.inr c7_472_1268_1775) (Or.inr c7_472_1504_1539) (Or.inl (by decide))
    (Or.inr c7_236_3008_271) (Or.inl (by decide)) (Or.inl (by decide))
    c7_472_1504_1775 c7_236_3008_1775 c7_236_1504_3550

set_option maxRecDepth 100000 in
private theorem c7_472_752_3314 : certified 7 472 752 3314 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_236_1504_2798 : certified 7 236 1504 2798 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c7_236_752_7100 : certified 7 236 752 7100 = true := by decide +kernel

private theorem c8_236_752_3550 : certified 8 236 752 3550 = true := by
  exact certified_step (by decide)
    (Or.inr c7_472_516_3550) (Or.inr c7_472_752_3314) (Or.inl (by decide))
    (Or.inr c7_236_1504_2798) (Or.inl (by decide)) (Or.inl (by decide))
    c7_472_752_3550 c7_236_1504_3550 c7_236_752_7100

private theorem c9_236_752_1775 : certified 9 236 752 1775 = true := by
  exact certified_step (by decide)
    (Or.inr c8_472_516_1775) (Or.inr c8_472_752_1539) (Or.inl (by decide))
    (Or.inr c8_236_1504_1023) (Or.inl (by decide)) (Or.inl (by decide))
    c8_472_752_1775 c8_236_1504_1775 c8_236_752_3550

set_option maxRecDepth 100000 in
private theorem c8_5832_46_2089 : certified 8 5832 46 2089 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_2870_92_5005 : certified 8 2870 92 5005 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_2916_92_4959 : certified 8 2916 92 4959 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_5832_46_5005 : certified 8 5832 46 5005 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_2916_92_5005 : certified 8 2916 92 5005 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_2916_46_10010 : certified 8 2916 46 10010 = true := by decide +kernel

private theorem c9_2916_46_5005 : certified 9 2916 46 5005 = true := by
  exact certified_step (by decide)
    (Or.inl (by decide)) (Or.inr c8_5832_46_2089) (Or.inr c8_2870_92_5005)
    (Or.inr c8_2916_92_4959) (Or.inl (by decide)) (Or.inl (by decide))
    c8_5832_46_5005 c8_2916_92_5005 c8_2916_46_10010

set_option maxRecDepth 100000 in
private theorem c8_5832_1504_631 : certified 8 5832 1504 631 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_1412_3008_3547 : certified 8 1412 3008 3547 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_2916_3008_2043 : certified 8 2916 3008 2043 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_5832_1504_3547 : certified 8 5832 1504 3547 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_2916_3008_3547 : certified 8 2916 3008 3547 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_2916_1504_7094 : certified 8 2916 1504 7094 = true := by decide +kernel

private theorem c9_2916_1504_3547 : certified 9 2916 1504 3547 = true := by
  exact certified_step (by decide)
    (Or.inl (by decide)) (Or.inr c8_5832_1504_631) (Or.inr c8_1412_3008_3547)
    (Or.inr c8_2916_3008_2043) (Or.inl (by decide)) (Or.inl (by decide))
    c8_5832_1504_3547 c8_2916_3008_3547 c8_2916_1504_7094

set_option maxRecDepth 100000 in
private theorem c8_2916_1550_3501 : certified 8 2916 1550 3501 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_1458_6016_493 : certified 8 1458 6016 493 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_2916_3008_3501 : certified 8 2916 3008 3501 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_1458_6016_3501 : certified 8 1458 6016 3501 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_1458_3008_7002 : certified 8 1458 3008 7002 = true := by decide +kernel

private theorem c9_1458_3008_3501 : certified 9 1458 3008 3501 = true := by
  exact certified_step (by decide)
    (Or.inr c8_2916_1550_3501) (Or.inr c8_2916_3008_2043) (Or.inl (by decide))
    (Or.inr c8_1458_6016_493) (Or.inl (by decide)) (Or.inl (by decide))
    c8_2916_3008_3501 c8_1458_6016_3501 c8_1458_3008_7002

set_option maxRecDepth 100000 in
private theorem c8_5832_1504_2089 : certified 8 5832 1504 2089 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_1412_3008_5005 : certified 8 1412 3008 5005 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_5832_1504_5005 : certified 8 5832 1504 5005 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_2916_3008_5005 : certified 8 2916 3008 5005 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_2916_1504_10010 : certified 8 2916 1504 10010 = true := by decide +kernel

private theorem c9_2916_1504_5005 : certified 9 2916 1504 5005 = true := by
  exact certified_step (by decide)
    (Or.inl (by decide)) (Or.inr c8_5832_1504_2089) (Or.inr c8_1412_3008_5005)
    (Or.inr c8_2916_3008_3501) (Or.inl (by decide)) (Or.inl (by decide))
    c8_5832_1504_5005 c8_2916_3008_5005 c8_2916_1504_10010

set_option maxRecDepth 100000 in
private theorem c8_2916_1550_5005 : certified 8 2916 1550 5005 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_1458_6016_1997 : certified 8 1458 6016 1997 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_1458_6016_5005 : certified 8 1458 6016 5005 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_1458_3008_10010 : certified 8 1458 3008 10010 = true := by decide +kernel

private theorem c9_1458_3008_5005 : certified 9 1458 3008 5005 = true := by
  exact certified_step (by decide)
    (Or.inr c8_2916_1550_5005) (Or.inr c8_2916_3008_3547) (Or.inl (by decide))
    (Or.inr c8_1458_6016_1997) (Or.inl (by decide)) (Or.inl (by decide))
    c8_2916_3008_5005 c8_1458_6016_5005 c8_1458_3008_10010

set_option maxRecDepth 100000 in
private theorem c8_2916_1504_8552 : certified 8 2916 1504 8552 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_1458_3008_8506 : certified 8 1458 3008 8506 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem c8_1458_1504_20020 : certified 8 1458 1504 20020 = true := by decide +kernel

private theorem c9_1458_1504_10010 : certified 9 1458 1504 10010 = true := by
  exact certified_step (by decide)
    (Or.inr c8_2916_46_10010) (Or.inr c8_2916_1504_8552) (Or.inl (by decide))
    (Or.inr c8_1458_3008_8506) (Or.inl (by decide)) (Or.inl (by decide))
    c8_2916_1504_10010 c8_1458_3008_10010 c8_1458_1504_20020

private theorem c10_1458_1504_5005 : certified 10 1458 1504 5005 = true := by
  exact certified_step (by decide)
    (Or.inr c9_2916_46_5005) (Or.inr c9_2916_1504_3547) (Or.inl (by decide))
    (Or.inr c9_1458_3008_3501) (Or.inl (by decide)) (Or.inl (by decide))
    c9_2916_1504_5005 c9_1458_3008_5005 c9_1458_1504_10010

private theorem actual {d x y z : ℕ} (ok : certified d x y z = true) :
    ¬ canEmptyWithin d (![x,y,z,(2^d*(x+y+z)+1)-(x+y+z)] : State) := by
  intro h
  apply certified_sound ok
  let a : State := ![x,y,z,(2^d*(x+y+z)+1)-(x+y+z)]
  have mul : (x+y+z) ≤ 2^d*(x+y+z) :=
    le_mul_of_one_le_left (by omega) (Nat.one_le_pow _ _ (by decide))
  have large : 2^d * dropSum a < total a := by
    simp [a,dropSum,total,Fin.sum_univ_four]
    omega
  simpa [a,drop] using smallEmpty_of_reservoir large h

/-- These are the seven individual hard states used in the reservoir-tail
reduction of GitHub pull request 168638. -/
theorem reservoirWitnesses :
  ∀ p ∈ ([(4,5,13,19), (5,13,23,27), (6,27,46,53), (7,16,62,291),
    (8,32,132,485), (9,236,752,1775), (10,1458,1504,5005)] : List (ℕ × ℕ × ℕ × ℕ)),
    let x := p.2.1
    let y := p.2.2.1
    let z := p.2.2.2
    ¬ canEmptyWithin p.1 (![x,y,z,(2^p.1*(x+y+z)+1)-(x+y+z)] : State) := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact actual c4_5_13_19
  · exact actual c5_13_23_27
  · exact actual c6_27_46_53
  · exact actual c7_16_62_291
  · exact actual c8_32_132_485
  · exact actual c9_236_752_1775
  · exact actual c10_1458_1504_5005

/-- At all totals strictly above the given reservoir threshold, the
worst-case distance exceeds the indicated depth. -/
theorem reservoirHardTails :
  ∀ p ∈ ([(4,5,13,19), (5,13,23,27), (6,27,46,53), (7,16,62,291),
    (8,32,132,485), (9,236,752,1775), (10,1458,1504,5005)] : List (ℕ × ℕ × ℕ × ℕ)),
    ∀ S : ℕ, 2^p.1 * (p.2.1+p.2.2.1+p.2.2.2) < S → ¬diameterAtMost S p.1 := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun _ h => reservoir_tail_certified c4_5_13_19 h
  · exact fun _ h => reservoir_tail_certified c5_13_23_27 h
  · exact fun _ h => reservoir_tail_certified c6_27_46_53 h
  · exact fun _ h => reservoir_tail_certified c7_16_62_291 h
  · exact fun _ h => reservoir_tail_certified c8_32_132_485 h
  · exact fun _ h => reservoir_tail_certified c9_236_752_1775 h
  · exact fun _ h => reservoir_tail_certified c10_1458_1504_5005 h

end OpenMath.Pour

theorem OMA.solution : OMA.R_oeis_a383586_R1.H3 := OpenMath.Pour.reservoirWitnesses
