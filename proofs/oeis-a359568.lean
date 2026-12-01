import OMAStatements.S_oeis_a359568

/-! S. Brunner's folded-edge conjecture (OEIS A359568).
The physical statement and its original-sheet counting convention are by @sullibar.
A connected segment network bounds the number of histories; rational parallel folds
attain the bound. See the public mathematical proof:
https://github.com/Vioano/open-math-agents/tree/e30386d3e5876a29274089aa84e74d4b513f4a0f/notes/oeis-a359568-folded-edges
-/

namespace OpenMath.A359568.Parallel

open OMA.S_oeis_a359568

noncomputable section

/-- Coordinates normal and tangential to the family of parallel fold axes. -/
def height (p : Plane) : ℝ := -p 0 + 2 * p 1 - 1 / 2
def along (p : Plane) : ℝ := 2 * p 0 + p 1 - 3 / 2

def normal : Plane := WithLp.toLp 2 ![1, -2]

def axis (c : ℝ) : FoldLine where
  v := normal
  c := -(c + 1 / 2)
  v_ne := by
    intro eq
    have h := congrArg (fun p : Plane => p 0) eq
    norm_num [normal] at h

theorem side_axis (c : ℝ) (p : Plane) : (axis c).side p = c - height p := by
  simp [FoldLine.side, axis, normal, height, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  ring

theorem normal_norm_sq : ‖normal‖ ^ 2 = 5 := by
  norm_num [normal, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- This is the actual fold operation of the proposed statement. -/
theorem fold_coordinates (c : ℝ) (p : Plane) :
    along ((axis c).fold p) = along p ∧
    height ((axis c).fold p) =
      if height p ≤ c then height p else 2 * c - height p := by
  by_cases h : height p ≤ c
  · simp [FoldLine.fold, side_axis, sub_nonneg.mpr h, h]
  · have neg : ¬ 0 ≤ (axis c).side p := by rwa [side_axis, sub_nonneg]
    rw [FoldLine.fold, if_neg neg, if_neg h, side_axis]
    change along (p - (2 * (c - height p) / ‖normal‖ ^ 2) • normal) = along p ∧
      height (p - (2 * (c - height p) / ‖normal‖ ^ 2) • normal) = 2 * c - height p
    rw [normal_norm_sq]
    simp [along, height, PiLp.sub_apply, PiLp.smul_apply, normal]
    constructor <;> ring

/-- The intercept multiplied by 3 to the power of the word length.
The head of a word is its most recent reflection choice. -/
def intercept : List Bool → ℤ
  | [] => 0
  | false :: w => 3 * intercept w
  | true :: w => 1 - 3 * intercept w

theorem intercept_unique {v w : List Bool} (len : v.length = w.length)
    (same : intercept v = intercept w) : v = w := by
  induction v generalizing w with
  | nil => simpa using len.symm
  | cons a v ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      cases a <;> cases b <;> simp only [intercept] at same
      · rw [ih len (by omega)]
      · omega
      · omega
      · rw [ih len (by omega)]

def level (j : ℕ) : ℝ := 1 / (2 * 3^j)

theorem level_pos (j : ℕ) : 0 < level j := by unfold level; positivity

theorem level_previous (j : ℕ) : level j = 3 * level (j + 1) := by
  unfold level
  rw [pow_succ]
  field_simp

/-- Work backwards from a final height on the selected side of each fold. -/
def source : List Bool → ℝ → ℝ
  | [], t => t
  | false :: w, t => source w t
  | true :: w, t => source w (2 * level (w.length + 1) - t)

def stack : ℕ → Plane → Plane
  | 0, p => p
  | j + 1, p => (axis (level (j + 1))).fold (stack j p)

def follows : List Bool → Plane → Prop
  | [], _ => True
  | false :: w, p => follows w p ∧ height (stack w.length p) < level (w.length + 1)
  | true :: w, p => follows w p ∧ level (w.length + 1) < height (stack w.length p)

/-- Each word is realized throughout an entire open interval on its initial
segment and stays strictly off every intervening fold axis. -/
theorem realizes (w : List Bool) (t : ℝ) (ht : 0 < t) (hc : t < level w.length) :
    0 < source w t ∧ source w t < level 0 ∧ ∀ p : Plane, height p = source w t →
      follows w p ∧ height (stack w.length p) = t ∧ along (stack w.length p) = along p := by
  induction w generalizing t with
  | nil =>
    exact ⟨ht, hc, fun p h => ⟨True.intro, h, rfl⟩⟩
  | cons b w ih =>
    simp only [List.length_cons] at hc ⊢
    have prev := level_previous w.length
    cases b with
    | false =>
      obtain ⟨hpos, hlt, hw⟩ := ih t ht (by linarith)
      refine ⟨hpos, hlt, fun p hp => ?_⟩
      obtain ⟨history, hh, hs⟩ := hw p hp
      have ⟨a, b⟩ := fold_coordinates (level (w.length + 1)) (stack w.length p)
      exact ⟨⟨history, hh ▸ hc⟩, by simpa [stack, hh, hc.le] using b, a.trans hs⟩
    | true =>
      let u := 2 * level (w.length + 1) - t
      have hu : level (w.length + 1) < u := by dsimp [u]; linarith
      have hu' : u < level w.length := by dsimp [u]; linarith
      obtain ⟨hpos, hlt, hw⟩ := ih u (lt_trans (level_pos _) hu) hu'
      refine ⟨hpos, hlt, fun p hp => ?_⟩
      obtain ⟨history, hh, hs⟩ := hw p hp
      have ⟨a, b⟩ := fold_coordinates (level (w.length + 1)) (stack w.length p)
      have he : height (stack (w.length + 1) p) = t := by
        rw [hh, if_neg (not_le.mpr hu)] at b
        change height ((axis _).fold _) = t
        rw [b]
        dsimp [u]
        ring
      exact ⟨⟨history, hh ▸ hu⟩, he, a.trans hs⟩

def orientation : List Bool → ℝ
  | [] => 1
  | false :: w => orientation w
  | true :: w => -orientation w

theorem orientation_ne_zero (w : List Bool) : orientation w ≠ 0 := by
  induction w with
  | nil => norm_num [orientation]
  | cons b w ih => cases b <;> simp [orientation, ih]

theorem affine_source (w : List Bool) (t : ℝ) :
    orientation w * source w t + (intercept w : ℝ) / 3^w.length = t := by
  induction w generalizing t with
  | nil => simp [orientation, source, intercept]
  | cons b w ih =>
    have d : (3 : ℝ)^w.length ≠ 0 := by positivity
    cases b with
    | false =>
      have h := ih t
      simp only [orientation, source, intercept, List.length_cons, Int.cast_mul,
        Int.cast_ofNat, pow_succ]
      field_simp [d] at h ⊢
      linarith
    | true =>
      have h := ih (2 * level (w.length + 1) - t)
      simp only [orientation, source, intercept, List.length_cons, Int.cast_sub,
        Int.cast_mul, Int.cast_ofNat, Int.cast_one, pow_succ]
      simp only [level, pow_succ] at h ⊢
      field_simp [d] at h ⊢
      linarith

inductive Ray | vertical | horizontal | diagonal
  deriving DecidableEq

def Ray.ratio : Ray → ℝ
  | .vertical => 1 / 2
  | .horizontal => -2
  | .diagonal => 3

def Ray.point : Ray → ℝ → Plane
  | .vertical, t => WithLp.toLp 2 ![1 / 2, 1 / 2 + t / 2]
  | .horizontal, t => WithLp.toLp 2 ![1 / 2 - t, 1 / 2]
  | .diagonal, t => WithLp.toLp 2 ![1 / 2 + t, 1 / 2 + t]

theorem ray_coordinates (r : Ray) (t : ℝ) :
    height (r.point t) = t ∧ along (r.point t) = r.ratio * t := by
  cases r <;> constructor <;> norm_num [Ray.point, height, along, Ray.ratio] <;> ring

/-- The pair is the slope and intercept in the (along,height) coordinate plane. -/
def lineKey (r : Ray) (w : List Bool) : ℝ × ℝ :=
  (orientation w / r.ratio, (intercept w : ℝ) / 3^w.length)

theorem lineKey_unique {r s : Ray} {v w : List Bool} (len : v.length = w.length)
    (same : lineKey r v = lineKey s w) : r = s ∧ v = w := by
  have hs := congrArg Prod.snd same
  change (intercept v : ℝ) / 3^v.length = (intercept w : ℝ) / 3^w.length at hs
  rw [len] at hs
  have d : (3 : ℝ)^w.length ≠ 0 := by positivity
  have hi : intercept v = intercept w := by
    exact_mod_cast (div_left_inj' d).mp hs
  have vw := intercept_unique len hi
  subst v
  have hm := congrArg Prod.fst same
  change orientation w / r.ratio = orientation w / s.ratio at hm
  have hne := orientation_ne_zero w
  refine ⟨?_, rfl⟩
  cases r <;> cases s <;> first | rfl | (norm_num [Ray.ratio] at hm; exfalso; apply hne; linarith)

end
end OpenMath.A359568.Parallel

namespace OpenMath.A359568

open MeasureTheory Set OMA.S_oeis_a359568

/-- The affine half of the exact fold map used in the proposed statement. -/
noncomputable def mirror (l : FoldLine) (x : Plane) : Plane :=
  x - (2 * l.side x / ‖l.v‖ ^ 2) • l.v

theorem mirror_isometry (l : FoldLine) : Isometry (mirror l) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have diff : mirror l x-mirror l y =
      (x-y) - (2 * inner ℝ l.v (x-y) / ‖l.v‖^2) • l.v := by
    unfold mirror FoldLine.side
    rw [inner_sub_right]
    have coeff : 2 * (inner ℝ l.v x - inner ℝ l.v y) / ‖l.v‖^2 =
      2 * (inner ℝ l.v x-l.c) / ‖l.v‖^2 - 2 * (inner ℝ l.v y-l.c) / ‖l.v‖^2 := by ring
    rw [coeff, sub_smul]
    abel
  rw [diff,norm_sub_sq_real,real_inner_smul_right,real_inner_comm (x-y) l.v,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp [norm_ne_zero_iff.mpr l.v_ne]
  ring

/-- A whole-stack fold preserves which sets have zero length. The two
half-sheets need neither be disjoint after projection nor be measurable. -/
theorem fold_image_null (l : FoldLine) (p : Set Plane) :
    μH[1] (l.fold '' p)=0 ↔ μH[1] p=0 := by
  let a := p ∩ {x | 0≤l.side x}
  let b := p ∩ {x | l.side x<0}
  have cover : p=a∪b := by
    ext x
    simp only [a,b,mem_union,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro h; rcases le_or_gt 0 (l.side x) with hx|hx
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr ⟨h,hx⟩
    · rintro (h|h) <;> exact h.1
  have fa : l.fold '' a=a := by
    have eq : l.fold '' a=id '' a := Set.image_congr fun x hx => by
      change (if 0≤l.side _ then _ else _)=_
      exact if_pos (show 0≤l.side x from hx.2)
    simpa using eq
  have fb : l.fold '' b=mirror l '' b := Set.image_congr fun x hx => by
    change (if 0≤l.side _ then _ else _)=_
    exact if_neg (not_le_of_gt (show l.side x<0 from hx.2))
  rw [cover,Set.image_union,fa,fb,measure_union_null_iff,measure_union_null_iff,
    (mirror_isometry l).hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ)≤1))]

/-- Positive length of a labelled set of original paper points is equivalent
to positive length of its physical image after any finite fold history. -/
theorem stack_image_null (ls : List FoldLine) (s : FoldState)
    (init : ∀ p : Set Plane, μH[1] (s.pos '' p)=0 ↔ μH[1] p=0) (p : Set Plane) :
    μH[1] ((ls.foldl FoldState.step s).pos '' p)=0 ↔ μH[1] p=0 := by
  induction ls generalizing s with
  | nil => exact init p
  | cons l ls ih =>
    apply ih
    intro q
    change μH[1] ((l.fold ∘ s.pos) '' q)=0 ↔ μH[1] q=0
    rw [Set.image_comp,fold_image_null,init]

theorem stack_image_pos (ls : List FoldLine) (p : Set Plane) :
    0<μH[1] ((ls.foldl FoldState.step FoldState.init).pos '' p) ↔ 0<μH[1] p := by
  simpa only [pos_iff_ne_zero] using
    not_congr (stack_image_null ls FoldState.init (fun _ => by simp [FoldState.init]) p)

end OpenMath.A359568

namespace OpenMath.A359568.Parallel

open OMA.S_oeis_a359568 MeasureTheory Set

noncomputable section

def axes : ℕ → List FoldLine
  | 0 => []
  | j + 1 => axes j ++ [axis (level (j + 1))]

@[simp] theorem axes_length (j : ℕ) : (axes j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [axes, ih]

def after (s : FoldState) (j : ℕ) := (axes j).foldl FoldState.step s

@[simp] theorem after_succ (s : FoldState) (j : ℕ) :
    after s (j + 1) = (after s j).step (axis (level (j + 1))) := by
  simp [after, axes, List.foldl_append]

theorem after_pos (s : FoldState) (j : ℕ) (p : Plane) :
    (after s j).pos p = stack j (s.pos p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [after_succ]
    change (axis (level (j + 1))).fold ((after s j).pos p) = _
    rw [ih]
    rfl

def descendant (s : FoldState) (P : Set Plane) : List Bool → Set Plane
  | [] => P
  | false :: w => descendant s P w ∩
      {p | 0 < (axis (level (w.length + 1))).side ((after s w.length).pos p)}
  | true :: w => descendant s P w ∩
      {p | (axis (level (w.length + 1))).side ((after s w.length).pos p) < 0}

theorem descendant_mem (s : FoldState) (P : Set Plane) (hP : P ∈ s.folds) (w : List Bool) :
    descendant s P w ∈ (after s w.length).folds := by
  induction w with
  | nil => exact hP
  | cons b w ih =>
    rw [List.length_cons, after_succ]
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨_, ih, ?_⟩
    cases b <;> simp [descendant]

theorem mem_descendant (s : FoldState) (P : Set Plane) (w : List Bool) (p : Plane) :
    p ∈ descendant s P w ↔ p ∈ P ∧ follows w (s.pos p) := by
  induction w with
  | nil => simp [descendant, follows]
  | cons b w ih =>
    cases b <;> simp [descendant, follows, ih, side_axis, after_pos, and_assoc]

theorem interval_implies_pos (X : Set Plane) {c : ℝ} (hc : 0 < c)
    (cover : Ioo 0 c ⊆ height '' X) : 0 < μH[1] X := by
  let linear := innerSL ℝ normal
  have hl : LipschitzWith ‖linear‖₊ height := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hp (p : Plane) : height p = -(linear p) - 1/2 := by
      simp [height, linear, normal, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      ring
    simpa [hp, Real.dist_eq] using linear.lipschitz.dist_le_mul x y
  have hvol : 0 < μH[1] (Ioo 0 c) := by
    rw [hausdorffMeasure_real, Real.volume_Ioo]
    simpa using hc
  have bound := hl.hausdorffMeasure_image_le (d := 1) (by norm_num) X
  apply pos_iff_ne_zero.mpr
  intro hx
  rw [hx, mul_zero] at bound
  exact (not_lt_of_ge (le_trans (measure_mono cover) bound)) hvol

/-- Positive length of each original-paper history, from an entire interval
of initial positions on one ray inside a positive-length true fold label. -/
theorem descendant_positive (s : FoldState)
    (null : ∀ P : Set Plane, μH[1] (s.pos '' P) = 0 ↔ μH[1] P = 0)
    (P : Set Plane) (r : Ray) (cover : ∀ t : ℝ, 0 < t → t < level 0 →
      r.point t ∈ s.pos '' P) (w : List Bool) : 0 < μH[1] (descendant s P w) := by
  have hpos : 0 < μH[1] ((after s w.length).pos '' descendant s P w) := by
    apply interval_implies_pos _ (level_pos w.length)
    intro t ht
    obtain ⟨ha, hb, ready⟩ := realizes w t ht.1 ht.2
    obtain ⟨x, hx, eq⟩ := cover _ ha hb
    obtain ⟨history, finalHeight, _⟩ := ready _ (ray_coordinates r _).1
    exact ⟨_, ⟨x, (mem_descendant s P w x).mpr ⟨hx, eq ▸ history⟩, rfl⟩,
      by rw [after_pos, eq]; exact finalHeight⟩
  apply pos_iff_ne_zero.mpr
  intro h
  exact hpos.ne' ((OpenMath.A359568.stack_image_null (axes w.length) s null _).mpr h)

end
end OpenMath.A359568.Parallel

namespace OpenMath.A359568.Parallel

open Set OMA.S_oeis_a359568

noncomputable section

/-- The first fold keeps the right half of the unit square. -/
def firstAxis : FoldLine where
  v := WithLp.toLp 2 ![1, 0]
  c := 1/2
  v_ne := by
    intro h
    have := congrArg (fun p : Plane => p 0) h
    norm_num at this

/-- The second fold keeps the half-plane above the diagonal. -/
def secondAxis : FoldLine where
  v := WithLp.toLp 2 ![-1, 1]
  c := 0
  v_ne := by
    intro h
    have := congrArg (fun p : Plane => p 0) h
    norm_num at this

def initialState : FoldState := (FoldState.init.step firstAxis).step secondAxis

theorem initialState_eq_foldl :
    initialState = [firstAxis, secondAxis].foldl FoldState.step FoldState.init := rfl

theorem first_side (p : Plane) : firstAxis.side p = p 0 - 1/2 := by
  simp [FoldLine.side, firstAxis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

theorem second_side (p : Plane) : secondAxis.side p = p 1 - p 0 := by
  simp [FoldLine.side, secondAxis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

theorem first_coordinates (p : Plane) :
    (firstAxis.fold p) 0 = 1/2 + |p 0 - 1/2| ∧ (firstAxis.fold p) 1 = p 1 := by
  have normSq : ‖firstAxis.v‖^2 = 1 := by
    norm_num [firstAxis, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  by_cases h : 1/2 ≤ p 0
  · rw [FoldLine.fold, first_side, if_pos (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨by ring, rfl⟩
  · have hn := sub_neg.mpr (lt_of_not_ge h)
    rw [FoldLine.fold, if_neg (by rw [first_side]; linarith), normSq, first_side, abs_of_neg hn]
    simp [PiLp.sub_apply, PiLp.smul_apply, firstAxis]
    ring

private theorem second_fold_swap (p : Plane) (h : p 1 < p 0) :
    secondAxis.fold p = WithLp.toLp 2 ![p 1, p 0] := by
  have normSq : ‖secondAxis.v‖^2 = 2 := by
    norm_num [secondAxis, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [FoldLine.fold, if_neg (by rw [second_side]; linarith), normSq, second_side]
  ext i
  fin_cases i <;> simp [PiLp.sub_apply, PiLp.smul_apply, secondAxis]

def firstCrease : Set Plane := {p | p ∈ sheet ∧ p 0 = 1/2}

theorem first_folds : (FoldState.init.step firstAxis).folds = [firstCrease] := by
  simp [FoldState.step, FoldState.init, firstCrease, first_side, sub_eq_zero]

/-- The two strict descendants of the first crease and the newly created second crease. -/
def Ray.label : Ray → Set Plane
  | .vertical => firstCrease ∩ {p | 0 < secondAxis.side (firstAxis.fold p)}
  | .horizontal => firstCrease ∩ {p | secondAxis.side (firstAxis.fold p) < 0}
  | .diagonal => {p | p ∈ sheet ∧ secondAxis.side (firstAxis.fold p) = 0} \ firstCrease

theorem initial_folds :
    initialState.folds =
      [Ray.vertical.label, Ray.horizontal.label,
        firstCrease ∩ {p | secondAxis.side (firstAxis.fold p) = 0}, Ray.diagonal.label] := by
  unfold initialState
  change (FoldState.init.step firstAxis).folds.flatMap _ ++ [_] = _
  rw [first_folds]
  simp [Ray.label, FoldState.step, FoldState.init]

theorem Ray.label_mem (r : Ray) : r.label ∈ initialState.folds := by
  rw [initial_folds]
  cases r <;> simp

/-- All three label tests are expressed here in coordinates of the unfolded sheet. -/
theorem Ray.mem_label (r : Ray) (p : Plane) :
    p ∈ r.label ↔ p ∈ sheet ∧
      match r with
      | .vertical => p 0 = 1/2 ∧ 1/2 < p 1
      | .horizontal => p 0 = 1/2 ∧ p 1 < 1/2
      | .diagonal => p 0 ≠ 1/2 ∧ p 1 = 1/2 + |p 0 - 1/2| := by
  obtain ⟨hx, hy⟩ := first_coordinates p
  cases r <;> simp only [Ray.label, firstCrease, Set.mem_inter_iff, Set.mem_sdiff,
    Set.mem_ofPred_eq, second_side, hx, hy, sub_pos, sub_neg, sub_eq_zero]
  · constructor
    · rintro ⟨⟨hs, x⟩, y⟩
      exact ⟨hs, x, by simpa [x] using y⟩
    · rintro ⟨hs, x, y⟩
      exact ⟨⟨hs, x⟩, by simpa [x] using y⟩
  · constructor
    · rintro ⟨⟨hs, x⟩, y⟩
      exact ⟨hs, x, by simpa [x] using y⟩
    · rintro ⟨hs, x, y⟩
      exact ⟨⟨hs, x⟩, by simpa [x] using y⟩
  · tauto

/-- A point of the original sheet carrying the indicated parameter value. -/
def Ray.paper : Ray → ℝ → Plane
  | .vertical, t => WithLp.toLp 2 ![1/2, 1/2 + t/2]
  | .horizontal, t => WithLp.toLp 2 ![1/2, 1/2 - t]
  | .diagonal, t => WithLp.toLp 2 ![1/2 + t, 1/2 + t]

theorem Ray.paper_mem_sheet (r : Ray) (t : ℝ) (ht : 0<t) (hc : t<1/2) :
    r.paper t ∈ sheet := by
  intro i
  cases r <;> fin_cases i <;> norm_num [Ray.paper] <;> constructor <;> linarith

theorem Ray.paper_spec (r : Ray) (t : ℝ) (ht : 0<t) (hc : t<1/2) :
    r.paper t ∈ r.label ∧ initialState.pos (r.paper t) = r.point t := by
  constructor
  · rw [Ray.mem_label]
    refine ⟨r.paper_mem_sheet t ht hc, ?_⟩
    cases r <;> norm_num [Ray.paper, abs_of_pos ht] <;> linarith
  · have pos : 0 ≤ firstAxis.side (r.paper t) := by
      rw [first_side]
      cases r <;> norm_num [Ray.paper]
      linarith
    have fixed : firstAxis.fold (r.paper t) = r.paper t := if_pos pos
    change secondAxis.fold (firstAxis.fold (r.paper t)) = r.point t
    rw [fixed]
    cases r with
    | vertical =>
      apply if_pos
      rw [second_side]
      norm_num [Ray.paper]
      linarith
    | horizontal =>
      rw [second_fold_swap]
      · rfl
      · norm_num [Ray.paper]
        linarith
    | diagonal =>
      apply if_pos
      rw [second_side]
      norm_num [Ray.paper]

theorem Ray.label_injective : Function.Injective Ray.label := by
  intro r s he
  have hm : r.paper (1/4) ∈ s.label := he ▸ (r.paper_spec (1/4) (by norm_num) (by norm_num)).1
  have hc := (s.mem_label _).mp hm
  cases r <;> cases s <;> first | rfl | norm_num [Ray.paper] at hc

theorem Ray.segment_subset (r : Ray) :
    r.point '' Set.Ioo 0 (1/2) ⊆ initialState.pos '' r.label := by
  rintro _ ⟨t, ⟨ht,hc⟩, rfl⟩
  exact ⟨r.paper t, r.paper_spec t ht hc⟩

end

end OpenMath.A359568.Parallel

namespace OpenMath.A359568.Parallel

open OMA.S_oeis_a359568 MeasureTheory Set

noncomputable section

def rayAt : Fin 3 → Ray := ![Ray.vertical, Ray.horizontal, Ray.diagonal]

theorem rayAt_injective : Function.Injective rayAt := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [rayAt]

theorem Ray.same_of_mem {r s : Ray} {p : Plane} (h : p ∈ r.label) (k : p ∈ s.label) :
    r = s := by
  have h' := (r.mem_label _).mp h
  have k' := (s.mem_label _).mp k
  cases r <;> cases s <;> simp_all <;> linarith

theorem follows_unique {p : Plane} {v w : List Bool} (len : v.length = w.length)
    (hv : follows v p) (hw : follows w p) : v = w := by
  induction v generalizing w with
  | nil => simpa using len.symm
  | cons b v ih =>
    cases w with
    | nil => simp at len
    | cons c w =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      cases b <;> cases c <;> simp only [follows] at hv hw
      · rw [ih len hv.1 hw.1]
      · rw [len] at hv; exact False.elim (lt_asymm hv.2 hw.2)
      · rw [len] at hv; exact False.elim (lt_asymm hv.2 hw.2)
      · rw [ih len hv.1 hw.1]

def OldIndex (m : ℕ) := Fin 3 × (Fin m → Bool)

def oldLabel {m : ℕ} (i : OldIndex m) : Set Plane :=
  descendant initialState (rayAt i.1).label (List.ofFn i.2)

theorem oldLabel_mem {m : ℕ} (i : OldIndex m) :
    oldLabel i ∈ (after initialState m).folds := by
  simpa [oldLabel] using descendant_mem initialState _ (rayAt i.1).label_mem (List.ofFn i.2)

theorem initial_null (P : Set Plane) : μH[1] (initialState.pos '' P) = 0 ↔ μH[1] P = 0 := by
  exact OpenMath.A359568.stack_image_null [firstAxis, secondAxis] FoldState.init
    (fun _ => by simp [FoldState.init]) P

theorem oldLabel_positive {m : ℕ} (i : OldIndex m) : 0 < μH[1] (oldLabel i) := by
  apply descendant_positive initialState initial_null _ (rayAt i.1)
  intro t ht hlt
  apply (rayAt i.1).segment_subset
  exact ⟨t, ⟨ht, by simpa [level] using hlt⟩, rfl⟩

theorem oldLabel_injective (m : ℕ) : Function.Injective (@oldLabel m) := by
  intro i j eq
  obtain ⟨p, hp⟩ := nonempty_of_measure_ne_zero (oldLabel_positive i).ne'
  obtain ⟨hr, hv⟩ := (mem_descendant _ _ _ p).mp hp
  obtain ⟨hs, hw⟩ := (mem_descendant _ _ _ p).mp (eq ▸ hp)
  exact Prod.ext (rayAt_injective (Ray.same_of_mem hr hs))
    (List.ofFn_injective (follows_unique (by simp) hv hw))

/-- Every one of the old labels spans an open interval of final heights. -/
theorem oldLabel_interval {m : ℕ} (i : OldIndex m) : Ioo 0 (level m) ⊆
    height '' ((after initialState m).pos '' oldLabel i) := by
  intro t ht
  let w := List.ofFn i.2
  have len : w.length = m := List.length_ofFn
  obtain ⟨ha, hb, ready⟩ := realizes w t ht.1 (len ▸ ht.2)
  obtain ⟨p, hp, eq⟩ := (rayAt i.1).segment_subset
    (show (rayAt i.1).point (source w t) ∈ (rayAt i.1).point '' Ioo 0 (1/2) from
      ⟨_, ⟨ha, by simpa [level] using hb⟩, rfl⟩)
  obtain ⟨history, finalHeight, _⟩ := ready _ (ray_coordinates (rayAt i.1) _).1
  exact ⟨_, ⟨p, (mem_descendant initialState _ w p).mpr ⟨hp, eq ▸ history⟩, rfl⟩,
    by rw [after_pos, eq]; simpa only [len] using finalHeight⟩

/-- Any injectively indexed family of actual positive histories is counted,
even when the FoldState list contains empty or duplicated null labels. -/
theorem count_family {ι : Type*} [Fintype ι] (s : FoldState) (f : ι → Set Plane)
    (inj : Function.Injective f) (mem : ∀ i, f i ∈ s.folds) (pos : ∀ i, 0 < μH[1] (f i)) :
    Fintype.card ι ≤ s.count := by
  classical
  let selected := s.folds.filter (fun P => decide (0 < μH[1] P))
  have sub : Finset.univ.image f ⊆ selected.toFinset := by
    intro P h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    simpa [selected] using And.intro (mem i) (pos i)
  calc
    Fintype.card ι = (Finset.univ.image f).card := by simp [Finset.card_image_of_injective _ inj]
    _ ≤ selected.toFinset.card := Finset.card_le_card sub
    _ ≤ selected.length := List.toFinset_card_le selected
    _ = s.count := by simp [selected, FoldState.count, List.countP_eq_length_filter]

theorem three_families (m : ℕ) : 3 * 2^m ≤ (after initialState m).count := by
  have h := @count_family (Fin 3 × (Fin m → Bool)) _ (after initialState m) (@oldLabel m)
    (oldLabel_injective m) oldLabel_mem oldLabel_positive
  simpa using h

theorem oldLabel_not_constant {m : ℕ} (i : OldIndex m) (c : ℝ) :
    ¬ ∀ p ∈ oldLabel i, height ((after initialState m).pos p) = c := by
  intro constant
  have interior (t : ℝ) (ht : t ∈ Ioo 0 (level m)) : t = c := by
    obtain ⟨_, ⟨p, hp, rfl⟩, eq⟩ := oldLabel_interval i ht
    exact eq.symm.trans (constant p hp)
  have h := level_pos m
  have h1 := interior (level m / 2) ⟨by linarith, by linarith⟩
  have h2 := interior (level m / 3) ⟨by linarith, by linarith⟩
  linarith

/-- Add the later parallel creases to the three families. Their constant
height makes each disjoint as a label choice from every old family. -/
theorem combine_families (m : ℕ) (late : Fin m → Set Plane)
    (inj : Function.Injective late) (mem : ∀ j, late j ∈ (after initialState m).folds)
    (pos : ∀ j, 0 < μH[1] (late j))
    (constant : ∀ j, ∃ c, ∀ p ∈ late j, height ((after initialState m).pos p) = c) :
    3 * 2^m + m ≤ (after initialState m).count := by
  let family : (Fin 3 × (Fin m → Bool)) ⊕ Fin m → Set Plane := Sum.elim (@oldLabel m) late
  have distinct (i : OldIndex m) (j : Fin m) : oldLabel i ≠ late j := by
    intro eq
    obtain ⟨c, hc⟩ := constant j
    exact oldLabel_not_constant i c (eq ▸ hc)
  apply le_trans _ (count_family _ family ?_ ?_ ?_)
  · simp
  · intro x y eq
    cases x with
    | inl i =>
      cases y with
      | inl k => exact congrArg Sum.inl (oldLabel_injective m eq)
      | inr j => exact False.elim (distinct i j eq)
    | inr j =>
      cases y with
      | inl i => exact False.elim (distinct i j eq.symm)
      | inr k => exact congrArg Sum.inr (inj eq)
  · rintro (i | j)
    · exact oldLabel_mem i
    · exact mem j
  · rintro (i | j)
    · exact oldLabel_positive i
    · exact pos j

end
end OpenMath.A359568.Parallel

namespace OpenMath.A359568

open Set OMA.S_oeis_a359568

private def coord (a b : ℝ) : Plane := WithLp.toLp 2 (![a,b] : Fin 2 → ℝ)

theorem axis_line (l : FoldLine) :
    ∃ a v : Plane, ∀ x : Plane, l.side x=0 → ∃ t : ℝ, x=a+t • v := by
  have dot (x : Plane) : inner ℝ l.v x=l.v 0*x 0 + l.v 1*x 1 := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
  by_cases v1 : l.v 1=0
  · have v0 : l.v 0≠0 := by
      intro h
      apply l.v_ne
      ext i
      fin_cases i <;> first | exact h | exact v1
    refine ⟨coord (l.c/l.v 0) 0,coord 0 1,fun x h => ⟨x 1,?_⟩⟩
    unfold FoldLine.side at h
    rw [dot,v1,zero_mul,add_zero] at h
    ext i
    fin_cases i
    · change x 0=l.c/l.v 0+x 1*0
      rw [mul_zero,add_zero,eq_div_iff v0]
      linarith
    · change x 1=0+x 1*1
      ring
  · refine ⟨coord 0 (l.c/l.v 1),coord 1 (-l.v 0/l.v 1),fun x h => ⟨x 0,?_⟩⟩
    unfold FoldLine.side at h
    rw [dot] at h
    ext i
    fin_cases i
    · change x 0=0+x 0*1
      ring
    · change x 1=l.c/l.v 1+x 0*(-l.v 0/l.v 1)
      field_simp [v1]
      linarith

/-- Affine reflection maps the whole supporting line, including gaps, into one line. -/
private theorem mirror_line (l : FoldLine) (a v : Plane) (t : ℝ) :
    mirror l (a+t • v)=mirror l a+t • (v-(2*inner ℝ l.v v/‖l.v‖^2) • l.v) := by
  unfold mirror FoldLine.side
  rw [inner_add_right,real_inner_smul_right]
  have coeff : 2*(inner ℝ l.v a+t*inner ℝ l.v v-l.c)/‖l.v‖^2 =
      2*(inner ℝ l.v a-l.c)/‖l.v‖^2+t*(2*inner ℝ l.v v/‖l.v‖^2) := by ring
  rw [coeff,add_smul,smul_sub,smul_smul]
  abel

private def OnLine (f : Plane→Plane) (p : Set Plane) : Prop :=
  ∃ a v : Plane, ∀ x ∈ p, ∃ t : ℝ, f x = a+t • v

private theorem keep_part {s : FoldState} {q p : Set Plane} {l : FoldLine}
    (old : OnLine s.pos p) (sub : q⊆p) (keep : ∀ x ∈ q, 0≤l.side (s.pos x)) :
    OnLine (s.step l).pos q := by
  obtain ⟨a,v,h⟩ := old
  refine ⟨a,v,fun x hx => ?_⟩
  rcases h x (sub hx) with ⟨t,ht⟩
  exact ⟨t,by simpa [FoldState.step,FoldLine.fold,keep x hx] using ht⟩

private theorem reflected_part {s : FoldState} {q p : Set Plane} {l : FoldLine}
    (old : OnLine s.pos p) (sub : q⊆p) (neg : ∀ x ∈ q, l.side (s.pos x)<0) :
    OnLine (s.step l).pos q := by
  obtain ⟨a,v,h⟩ := old
  refine ⟨mirror l a,v-(2*inner ℝ l.v v/‖l.v‖^2) • l.v,fun x hx => ?_⟩
  rcases h x (sub hx) with ⟨t,ht⟩
  refine ⟨t,?_⟩
  change l.fold (s.pos x)=_
  rw [FoldLine.fold,if_neg (not_le_of_gt (neg x hx))]
  change mirror l (s.pos x)=_
  rw [ht,mirror_line]

private theorem step_supports {s : FoldState} (l : FoldLine)
    (old : ∀ p∈s.folds, OnLine s.pos p) (q : Set Plane) (hq : q∈(s.step l).folds) :
    OnLine (s.step l).pos q := by
  simp only [FoldState.step,List.mem_append,List.mem_flatMap,List.mem_cons,
    List.not_mem_nil,or_false] at hq
  rcases hq with ⟨p,hp,rfl|rfl|rfl⟩|rfl
  · exact keep_part (old p hp) inter_subset_left fun _ h => le_of_lt h.2
  · exact reflected_part (old p hp) inter_subset_left fun _ h => h.2
  · exact keep_part (old p hp) inter_subset_left fun _ h => le_of_eq h.2.symm
  · obtain ⟨a,v,line⟩ := axis_line l
    refine ⟨a,v,fun x hx => ?_⟩
    have wall : l.side (s.pos x)=0 := hx.1.2
    obtain ⟨t,ht⟩ := line (s.pos x) wall
    exact ⟨t,by simpa [FoldState.step,FoldLine.fold,wall] using ht⟩

private theorem foldl_supports (ls : List FoldLine) (s : FoldState)
    (old : ∀ q∈s.folds, OnLine s.pos q) :
    ∀ q∈(ls.foldl FoldState.step s).folds, OnLine (ls.foldl FoldState.step s).pos q := by
  induction ls generalizing s with
  | nil => exact old
  | cons l ls ih => exact ih _ (step_supports l old)

/-- Each individual historical label is supported on one line in the folded
stack. Distinct labels can share a supporting line. -/
theorem crease_supported (ls : List FoldLine) (p : Set Plane)
    (hp : p∈(ls.foldl FoldState.step FoldState.init).folds) :
    ∃ a v : Plane, ∀ x ∈ (ls.foldl FoldState.step FoldState.init).pos '' p,
      ∃ t : ℝ, x=a+t • v := by
  obtain ⟨a,v,h⟩ := foldl_supports ls FoldState.init (by simp [FoldState.init]) p hp
  exact ⟨a,v,fun _ ⟨x,hx,e⟩ => e ▸ h x hx⟩

end OpenMath.A359568

namespace OpenMath.A359568.HistoryCount

open MeasureTheory Set OMA.S_oeis_a359568

/-- Points of the stack on both strict sides of the fold axis. -/
def Straddles (L : FoldLine) (S : Set Plane) : Prop :=
  (∃ x ∈ S, 0 < L.side x) ∧ ∃ x ∈ S, L.side x < 0

/-- A carrier may include artificial points between disconnected pieces. -/
def Straight (S : Set Plane) : Prop :=
  ∃ a v : Plane, ∀ x ∈ S, ∃ t : ℝ, x = a + t • v

private theorem side_param (L : FoldLine) (a v : Plane) (t : ℝ) :
    L.side (a+t•v) = L.side a+t*inner ℝ L.v v := by
  simp only [FoldLine.side,inner_add_right,real_inner_smul_right]
  ring

/-- A straight carrier is wholly parallel to the axis (its side is constant),
or its intersection with the axis contains at most one point. -/
theorem axis_dichotomy {S : Set Plane} (line : Straight S) (L : FoldLine) :
    (∃ c, ∀ x ∈ S, L.side x = c) ∨ (S ∩ {x | L.side x = 0}).Subsingleton := by
  obtain ⟨a,v,restr⟩ := line
  by_cases parallel : inner ℝ L.v v = 0
  · left
    refine ⟨L.side a,?_⟩
    intro x hx
    obtain ⟨t,rfl⟩ := restr x hx
    simp [side_param,parallel]
  · right
    rintro x ⟨xs,xz⟩ y ⟨ys,yz⟩
    obtain ⟨t,rfl⟩ := restr x xs
    obtain ⟨u,rfl⟩ := restr y ys
    change L.side (a+t•v)=0 at xz
    change L.side (a+u•v)=0 at yz
    rw [side_param] at xz yz
    have e : t=u := mul_right_cancel₀ parallel (by linarith :
      t*inner ℝ L.v v=u*inner ℝ L.v v)
    rw [e]

private noncomputable def live (p : Set Plane) : Bool := decide (0 < μH[1] p)

private noncomputable def pieces (s : FoldState) (L : FoldLine) (p : Set Plane) :
    List (Set Plane) :=
  [p ∩ {x | 0 < L.side (s.pos x)}, p ∩ {x | L.side (s.pos x) < 0},
   p ∩ {x | L.side (s.pos x) = 0}]

private theorem piece_count (s : FoldState) (L : FoldLine) (p : Set Plane)
    (line : Straight (s.pos '' p))
    (image_pos : ∀ q : Set Plane, 0 < μH[1] (s.pos '' q) ↔ 0<μH[1] q)
    (ch : Bool) (pay : live p = true → Straddles L (s.pos '' p) → ch = true) :
    ((pieces s L p).countP live) ≤ (if live p then 1 else 0)+(if ch then 1 else 0) := by
  classical
  let A := p ∩ {x | 0 < L.side (s.pos x)}
  let B := p ∩ {x | L.side (s.pos x) < 0}
  let C := p ∩ {x | L.side (s.pos x) = 0}
  have huv : (pieces s L p).countP live =
      (if live A then 1 else 0)+(if live B then 1 else 0)+(if live C then 1 else 0) := by
    simp [pieces,A,B,C,List.countP_cons]
    omega
  rw [huv]
  have yes {q : Set Plane} (hq : live q = true) : 0 < μH[1] q := of_decide_eq_true hq
  have smaller {q : Set Plane} (sub : q ⊆ p) (hq : live q = true) : live p = true :=
    decide_eq_true ((yes hq).trans_le (measure_mono sub))
  have point {q : Set Plane} (hq : live q = true) : q.Nonempty := by
    by_contra! empty
    have := yes hq
    simp [empty] at this
  have contrib (ha : live A = true) (hb : live B = true) : ch = true := by
    apply pay (smaller inter_subset_left ha)
    obtain ⟨a,ha'⟩ := point ha
    obtain ⟨b,hb'⟩ := point hb
    exact ⟨⟨s.pos a,⟨a,ha'.1,rfl⟩,ha'.2⟩,⟨s.pos b,⟨b,hb'.1,rfl⟩,hb'.2⟩⟩
  have unique_axis (hc : live C = true) : live A = false ∧ live B = false := by
    rcases axis_dichotomy line L with ⟨c,constant⟩|sub
    · obtain ⟨z,hz⟩ := point hc
      have cz : c=0 := (constant _ ⟨z,hz.1,rfl⟩).symm.trans hz.2
      subst c
      constructor
      · apply Bool.eq_false_iff.mpr
        intro ha
        obtain ⟨a,hs⟩ := point ha
        exact (ne_of_gt hs.2) (constant _ ⟨a,hs.1,rfl⟩)
      · apply Bool.eq_false_iff.mpr
        intro hb
        obtain ⟨b,hs⟩ := point hb
        exact (ne_of_lt hs.2) (constant _ ⟨b,hs.1,rfl⟩)
    · have img : (s.pos '' C).Subsingleton := sub.anti (by
        rintro x ⟨y,hy,rfl⟩
        exact ⟨⟨y,hy.1,rfl⟩,hy.2⟩)
      let _ := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0:ℝ)<1)
      have null : μH[1] (s.pos '' C)=0 := img.countable.measure_zero _
      exact False.elim ((ne_of_gt ((image_pos C).mpr (yes hc))) null)
  have sa : live A = true → live p = true := smaller inter_subset_left
  have sb : live B = true → live p = true := smaller inter_subset_left
  have sc : live C = true → live p = true := smaller inter_subset_left
  by_cases hc : live C = true
  · obtain ⟨za,zb⟩ := unique_axis hc
    simp [za,zb,hc, sc hc]
  · by_cases ha : live A = true
    · by_cases hb : live B = true
      · simp [ha,hb,hc,sa ha,contrib ha hb]
      · simp [ha,hb,hc,sa ha]
    · by_cases hb : live B = true
      · simp [ha,hb,hc,sb hb]
      · simp [ha,hb,hc]

/-- A capacity bound for the actual Hausdorff-positive history labels. Each
positive parent with material on both sides can be charged to its carrier, and
the newly created label contributes at most one. -/
theorem step_count_le (ls : List FoldLine) (L : FoldLine)
    (charge : Set Plane → Bool)
    (lines : ∀ p ∈ (ls.foldl FoldState.step FoldState.init).folds,
      0<μH[1] p → Straight ((ls.foldl FoldState.step FoldState.init).pos '' p))
    (pay : ∀ p ∈ (ls.foldl FoldState.step FoldState.init).folds, 0<μH[1] p →
      Straddles L ((ls.foldl FoldState.step FoldState.init).pos '' p) → charge p = true) :
    ((ls.foldl FoldState.step FoldState.init).step L).count ≤
      (ls.foldl FoldState.step FoldState.init).count +
      (ls.foldl FoldState.step FoldState.init).folds.countP charge + 1 := by
  classical
  let s := ls.foldl FoldState.step FoldState.init
  have hlist (ps : List (Set Plane)) (belong : ∀ p ∈ ps, p ∈ s.folds) :
      (ps.flatMap (pieces s L)).countP live ≤ ps.countP live + ps.countP charge := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := belong p (by simp)
      have hrest := ih fun x hx => belong x (by simp [hx])
      have single : (pieces s L p).countP live ≤ (if live p then 1 else 0)+(if charge p then 1 else 0) := by
        by_cases hp' : 0 < μH[1] p
        · exact piece_count s L p (lines p hp hp') (stack_image_pos ls) (charge p)
            (fun _ => pay p hp hp')
        · have z : μH[1] p = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hp')
          have dead (q : Set Plane) : live (p ∩ q) = false := by
            apply decide_eq_false
            exact not_lt.mpr (measure_mono inter_subset_left |>.trans z.le)
          simp [pieces,dead]
      simp only [List.flatMap_cons,List.countP_append,List.countP_cons]
      split_ifs at * <;> omega
  have cap := hlist s.folds (fun _ h => h)
  change (_ ++ [_]).countP live ≤ s.folds.countP live + s.folds.countP charge + 1
  rw [List.countP_append]
  change (s.folds.flatMap (pieces s L)).countP live + [_].countP live ≤ _
  calc
    _ ≤ (s.folds.flatMap (pieces s L)).countP live + 1 := by
      exact Nat.add_le_add_left (by simpa only [List.length_singleton] using
        (List.countP_le_length (p:=live) (l:=[_]))) _
    _ ≤ _ := by omega

/-- In every reachable state the required supporting line for each old history
label follows inductively from the original fold operation. -/
theorem step_count_charged (ls : List FoldLine) (L : FoldLine)
    (charge : Set Plane → Bool)
    (pay : ∀ p ∈ (ls.foldl FoldState.step FoldState.init).folds, 0<μH[1] p →
      Straddles L ((ls.foldl FoldState.step FoldState.init).pos '' p) → charge p = true) :
    ((ls.foldl FoldState.step FoldState.init).step L).count ≤
      (ls.foldl FoldState.step FoldState.init).count +
      (ls.foldl FoldState.step FoldState.init).folds.countP charge + 1 :=
  step_count_le ls L charge (fun p hp _ => crease_supported ls p hp) pay

private theorem side_combination (L : FoldLine) (A B : Plane) (r s : ℝ) (h : r+s=1) :
    L.side (r • A + s • B) = r * L.side A + s * L.side B := by
  simp only [FoldLine.side,inner_add_right,real_inner_smul_right]
  nlinarith [congrArg (· * L.c) h]

/-- For a label carried on a segment, a genuine two-sided split requires
strictly opposite endpoint signs. This permits both strict and half-open
notions of a test line crossing a carrier. -/
theorem endpoints_opposite {S : Set Plane} {A B : Plane} (L : FoldLine)
    (sub : S ⊆ segment ℝ A B) (cross : Straddles L S) :
    (0<L.side A ∧ L.side B<0) ∨ (L.side A<0 ∧ 0<L.side B) := by
  obtain ⟨⟨x,hx,px⟩,⟨y,hy,ny⟩⟩ := cross
  obtain ⟨r,s,hr,hs,hrs,rx⟩ := sub hx
  obtain ⟨u,v,hu,hv,huv,uy⟩ := sub hy
  rw [← rx,side_combination L _ _ _ _ hrs] at px
  rw [← uy,side_combination L _ _ _ _ huv] at ny
  have pos : 0<L.side A ∨ 0<L.side B := by
    by_contra! z
    exact (not_le_of_gt px) (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr z.1)
      (mul_nonpos_of_nonneg_of_nonpos hs z.2))
  have neg : L.side A<0 ∨ L.side B<0 := by
    by_contra! z
    exact (not_le_of_gt ny) (add_nonneg (mul_nonneg hu z.1) (mul_nonneg hv z.2))
  rcases pos with h|h <;> rcases neg with g|g <;> first
    | exact Or.inl ⟨h,g⟩
    | exact Or.inr ⟨g,h⟩
    | linarith

/-- Halving and reflecting each child all at once can at most double the
number of positive old labels; one new label can be born. -/
theorem step_count_double (ls : List FoldLine) (L : FoldLine) :
    ((ls.foldl FoldState.step FoldState.init).step L).count ≤
      2*(ls.foldl FoldState.step FoldState.init).count+1 := by
  have cap := step_count_charged ls L live (fun p _ hp _ => decide_eq_true hp)
  change _ ≤ (ls.foldl FoldState.step FoldState.init).count +
    (ls.foldl FoldState.step FoldState.init).count+1 at cap
  omega

theorem count_le_pow (ls : List FoldLine) :
    (ls.foldl FoldState.step FoldState.init).count+1 ≤ 2^ls.length := by
  induction ls using List.reverseRecOn with
  | nil => decide
  | append_singleton ls L ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,pow_succ]
    have cap := step_count_double ls L
    omega

private def counts (n : ℕ) : Set ℕ := {m | ∃ ls : List FoldLine, ls.length=n ∧
  (ls.foldl FoldState.step FoldState.init).count=m}

private theorem counts_bounded (n : ℕ) : BddAbove (counts n) := by
  refine ⟨2^n-1,?_⟩
  rintro m ⟨ls,rfl,rfl⟩
  have h := count_le_pow ls
  omega

/-- The numeral-valued supremum used by the proposed statement is attained
by a genuine fold history for every n. -/
theorem maximum_attained (n : ℕ) : ∃ ls : List FoldLine, ls.length = n ∧
    (ls.foldl FoldState.step FoldState.init).count = a n := by
  change sSup (counts n) ∈ counts n
  apply Nat.sSup_mem _ (counts_bounded n)
  let L : FoldLine := ⟨WithLp.toLp 2 (![1,0] : Fin 2 → ℝ),0,by
    intro h
    have e := congrArg (fun x : Plane => x 0) h
    norm_num at e⟩
  exact ⟨_,List.replicate n L, List.length_replicate, rfl⟩

theorem count_le_maximum (ls : List FoldLine) :
    (ls.foldl FoldState.step FoldState.init).count ≤ a ls.length :=
  le_csSup (counts_bounded _) ⟨ls,rfl,rfl⟩

theorem maximum_le_pow (n : ℕ) : a n ≤ 2^n-1 := by
  obtain ⟨ls,elen,endCount⟩ := maximum_attained n
  rw [←endCount,←elen]
  have h := count_le_pow ls
  omega

end OpenMath.A359568.HistoryCount

namespace OpenMath.A359568.Exact

open OMA.S_oeis_a359568 Parallel

def number (m : ℕ) := 3 * 2^m + m

theorem count_constructed (m : ℕ) : (after initialState m).count ≤ a (m + 2) := by
  have h := HistoryCount.count_le_maximum ([firstAxis, secondAxis] ++ axes m)
  simpa only [after, initialState_eq_foldl, List.foldl_append, List.length_append,
    List.length_cons, List.length_nil, axes_length, Nat.add_comm 2 m] using h

/-- Counts along arbitrary continuations of any two initial folds control the
supremum in the original OEIS statement, since that supremum is attained. -/
theorem maximum_upper
    (run : ∀ (A B : FoldLine) (ls : List FoldLine),
      (ls.foldl FoldState.step ((FoldState.init.step A).step B)).count ≤ number ls.length)
    (m : ℕ) : a (m + 2) ≤ number m := by
  obtain ⟨ls, len, complete⟩ := HistoryCount.maximum_attained (m + 2)
  cases ls with
  | nil => simp at len
  | cons x rest =>
    cases rest with
    | nil => simp at len
    | cons y rest =>
      simp only [List.length_cons] at len
      have eq : rest.length = m := by omega
      rw [← complete, ← eq]
      exact run x y rest

theorem recurrence
    (upper : ∀ m, a (m + 2) ≤ number m)
    (constructed : ∀ m, number m ≤ (after initialState m).count) :
    ∀ n : ℕ, 2 < n →
      (a n : ℤ) = 2 * (a (n - 1) : ℤ) + 4 - (n : ℤ) := by
  have eq (m : ℕ) : a (m + 2) = number m :=
    Nat.le_antisymm (upper m) ((constructed m).trans (count_constructed m))
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 = (m + 1) + 2 by omega,
    eq (m + 1), eq m]
  simp only [number, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    Nat.cast_one]
  ring

end OpenMath.A359568.Exact

namespace OpenMath.A359568.Parallel

open OMA.S_oeis_a359568 Set MeasureTheory

noncomputable section

/-- Material still outside all previous creases. -/
private def fresh (s : FoldState) (p : Plane) : Prop := ∀ P ∈ s.folds, p ∉ P

private theorem fresh_step {s : FoldState} {l : FoldLine} {p : Plane}
    (unused : fresh s p) (off : l.side (s.pos p) ≠ 0) : fresh (s.step l) p := by
  intro P hP hp
  change P ∈ _ ++ [_] at hP
  rcases List.mem_append.mp hP with old | new
  · rcases List.mem_flatMap.mp old with ⟨Q, hQ, piece⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at piece
    rcases piece with rfl | rfl | rfl <;> exact unused Q hQ hp.1
  · rcases List.mem_singleton.mp new with rfl
    exact off hp.1.2

private def raw (c x : ℝ) : Plane := WithLp.toLp 2 ![1/2+x, 1/2+(c+x)/2]

private theorem raw_height (c x : ℝ) : height (raw c x) = c := by
  simp [height, raw]
  ring

private theorem raw_first (c x : ℝ) : firstAxis.side (raw c x) = x := by
  simp [first_side, raw]

private theorem raw_initial {c x : ℝ} (hx : 0 < x) (hxc : x < c) (hc : c ≤ 1/2) :
    raw c x ∈ sheet ∧ initialState.pos (raw c x) = raw c x ∧ fresh initialState (raw c x) := by
  have first : 0 < firstAxis.side (raw c x) := by rwa [raw_first]
  have second : 0 < secondAxis.side (raw c x) := by
    simp [second_side, raw]
    linarith
  have fix₁ : firstAxis.fold (raw c x) = raw c x := if_pos first.le
  have fix₂ : secondAxis.fold (raw c x) = raw c x := if_pos second.le
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [raw] <;> constructor <;> linarith
  · change secondAxis.fold (firstAxis.fold (raw c x)) = raw c x
    rw [fix₁, fix₂]
  · apply fresh_step (s := FoldState.init.step firstAxis)
    · apply fresh_step (s := FoldState.init)
      · simp [fresh, FoldState.init]
      · exact first.ne'
    · change secondAxis.side (firstAxis.fold (raw c x)) ≠ 0
      rw [fix₁]
      exact second.ne'

theorem level_strictAnti : StrictAnti level := by
  apply strictAnti_nat_of_succ_lt
  intro j
  linarith [level_previous j, level_pos (j+1)]

private theorem raw_before {j : ℕ} {x : ℝ} (hx : 0<x) (hxj : x<level (j+1))
    (k : ℕ) (hk : k≤j) :
    (after initialState k).pos (raw (level (j+1)) x) = raw (level (j+1)) x ∧
      fresh (after initialState k) (raw (level (j+1)) x) := by
  induction k with
  | zero =>
    have bound : level (j+1) ≤ 1/2 := by
      have h := level_strictAnti (show 0 < j+1 by omega)
      simpa [level] using h.le
    exact (raw_initial hx hxj bound).2
  | succ k ih =>
    obtain ⟨fixed, clear⟩ := ih (by omega)
    have side : 0 < (axis (level (k+1))).side
        ((after initialState k).pos (raw (level (j+1)) x)) := by
      rw [fixed, side_axis, raw_height]
      exact sub_pos.mpr (level_strictAnti (by omega : k+1 < j+1))
    rw [after_succ]
    constructor
    · change (axis _).fold _ = _
      exact (if_pos side.le).trans fixed
    · exact fresh_step clear side.ne'

/-- The single new official history, in raw-sheet coordinates, born at
parallel fold number j+1, following the first two folds. -/
def lateLabel (j : ℕ) : Set Plane :=
  let s := after initialState j
  {p | p ∈ sheet ∧ (axis (level (j+1))).side (s.pos p) = 0} \ ⋃ P ∈ s.folds, P

private theorem raw_mem {j : ℕ} {x : ℝ} (hx : 0<x) (hxj : x<level (j+1)) :
    raw (level (j+1)) x ∈ lateLabel j := by
  obtain ⟨fixed, clear⟩ := raw_before hx hxj j le_rfl
  have hc : level (j+1) ≤ 1/2 := by
    have h := level_strictAnti (show 0 < j+1 by omega)
    simpa [level] using h.le
  refine ⟨⟨(raw_initial hx hxj hc).1, ?_⟩, ?_⟩
  · rw [fixed, side_axis, raw_height, sub_self]
  · simpa [fresh, Set.mem_iUnion] using clear

/-- Positive raw Hausdorff length, witnessed by an open interval of
first coordinates of actual, previously uncreased, unit-square material. -/
theorem late_positive (j : ℕ) : 0 < μH[1] (lateLabel j) := by
  let linear := innerSL ℝ firstAxis.v
  have lip : LipschitzWith ‖linear‖₊ firstAxis.side := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simpa [FoldLine.side, linear, innerSL_apply_apply, Real.dist_eq] using
      linear.lipschitz.dist_le_mul p q
  have cover : Ioo 0 (level (j+1)) ⊆ firstAxis.side '' lateLabel j := by
    intro x hx
    exact ⟨raw (level (j+1)) x, raw_mem hx.1 hx.2, raw_first _ _⟩
  have pos : 0 < μH[1] (Ioo 0 (level (j+1))) := by
    rw [hausdorffMeasure_real, Real.volume_Ioo]
    simpa using level_pos (j+1)
  have bound := lip.hausdorffMeasure_image_le (d := 1) (by norm_num) (lateLabel j)
  apply pos_iff_ne_zero.mpr
  intro h
  rw [h, mul_zero] at bound
  exact (not_le_of_gt pos) ((measure_mono cover).trans bound)

private theorem carried_step {s : FoldState} {l : FoldLine} {P : Set Plane}
    (present : P ∈ s.folds)
    (sign : (∀ p ∈ P, 0 < l.side (s.pos p)) ∨ (∀ p ∈ P, l.side (s.pos p) < 0)) :
    P ∈ (s.step l).folds := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨P, present, ?_⟩
  rcases sign with plus | minus
  · exact List.mem_cons.mpr (Or.inl (inter_eq_left.mpr plus).symm)
  · apply List.mem_cons_of_mem
    exact List.mem_cons.mpr (Or.inl (inter_eq_left.mpr minus).symm)

private theorem born (j : ℕ) :
    lateLabel j ∈ (after initialState (j+1)).folds ∧
    ∀ p ∈ lateLabel j, height ((after initialState (j+1)).pos p) = level (j+1) := by
  rw [after_succ]
  refine ⟨List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
  intro p hp
  have hz : (axis (level (j+1))).side ((after initialState j).pos p) = 0 := hp.1.2
  have height_eq := sub_eq_zero.mp ((side_axis _ _).symm.trans hz)
  change height ((axis _).fold _) = _
  rw [(fold_coordinates _ _).2, height_eq, if_pos le_rfl]

private theorem past (j k : ℕ) :
    lateLabel j ∈ (after initialState (j+2+k)).folds ∧
    ∀ p ∈ lateLabel j, height ((after initialState (j+2+k)).pos p) = -level (j+2) := by
  induction k with
  | zero =>
    have birth := born j
    have decrease : level (j+2) < level (j+1) := level_strictAnti (by omega)
    rw [Nat.add_zero, show j+2=(j+1)+1 by omega, after_succ]
    constructor
    · apply carried_step birth.1 (Or.inr ?_)
      intro p hp
      rw [side_axis, birth.2 p hp]
      exact sub_neg.mpr decrease
    · intro p hp
      change height ((axis _).fold _) = _
      rw [(fold_coordinates _ _).2, birth.2 p hp, if_neg decrease.not_ge]
      linarith [level_previous (j+1)]
  | succ k ih =>
    have pos : 0 < level (j+2+k+1) := level_pos _
    have oldpos := level_pos (j+2)
    rw [show j+2+(k+1)=(j+2+k)+1 by omega, after_succ]
    constructor
    · apply carried_step ih.1 (Or.inl ?_)
      intro p hp
      rw [side_axis, ih.2 p hp]
      linarith
    · intro p hp
      change height ((axis _).fold _) = _
      rw [(fold_coordinates _ _).2, ih.2 p hp, if_pos (by linarith)]

/-- A crease born on the last parallel fold is on its own axis. Every
earlier parallel crease has undergone exactly one reflection since birth. -/
def lateHeight (m j : ℕ) : ℝ := if m = j+1 then level (j+1) else -level (j+2)

theorem late_spec {m j : ℕ} (hj : j < m) :
    lateLabel j ∈ (after initialState m).folds ∧
    0 < μH[1] (lateLabel j) ∧
    ∀ p ∈ lateLabel j, height ((after initialState m).pos p) = lateHeight m j := by
  by_cases now : m=j+1
  · subst m
    exact ⟨(born j).1,late_positive j,by simpa [lateHeight] using (born j).2⟩
  · have e : j+2+(m-(j+2))=m := by omega
    have h := past j (m-(j+2))
    rw [e] at h
    exact ⟨h.1,late_positive j,by simpa [lateHeight,now] using h.2⟩

theorem lateHeight_injective (m : ℕ) : Function.Injective (fun j : Fin m => lateHeight m j) := by
  intro j k eqn
  apply Fin.ext
  by_cases a : m=j.val+1 <;> by_cases b : m=k.val+1
  · omega
  · simp only [lateHeight, if_pos a, if_neg b] at eqn
    linarith [level_pos (j.val+1), level_pos (k.val+2)]
  · simp only [lateHeight, if_pos b, if_neg a] at eqn
    linarith [level_pos (j.val+2), level_pos (k.val+1)]
  · simp only [lateHeight, if_neg a, if_neg b, neg_inj] at eqn
    have e := level_strictAnti.injective eqn
    omega

theorem lateLabel_injective (m : ℕ) : Function.Injective (fun j : Fin m => lateLabel j.val) := by
  intro j k h
  apply lateHeight_injective m
  have x : (lateLabel j.val).Nonempty := by
    by_contra! empty
    have pos := late_positive j.val
    simp [empty] at pos
  obtain ⟨p,hp⟩ := x
  change lateLabel j.val = lateLabel k.val at h
  have hpk : p ∈ lateLabel k.val := h ▸ hp
  exact ((late_spec j.isLt).2.2 p hp).symm.trans ((late_spec k.isLt).2.2 p hpk)

end
end OpenMath.A359568.Parallel

namespace OpenMath.A359568.Exact

open OMA.S_oeis_a359568 Parallel

/-- The explicit rational construction achieves the conjectured count in
the original sheet-and-Hausdorff-measure model at every depth. -/
theorem constructed_lower (m : ℕ) : number m ≤ (after initialState m).count :=
  combine_families m (fun j => lateLabel j.val) (lateLabel_injective m)
    (fun j => (late_spec j.isLt).1) (fun j => (late_spec j.isLt).2.1)
    (fun j => ⟨lateHeight m j.val, (late_spec j.isLt).2.2⟩)

theorem maximum_lower (m : ℕ) : number m ≤ a (m + 2) :=
  (constructed_lower m).trans (count_constructed m)

end OpenMath.A359568.Exact

namespace OpenMath.A359568.Piercing

open OMA.S_oeis_a359568

abbrev Edge := Plane × Plane
abbrev Network := List Edge

/-- The two classes of a half-open line test are convex. This convention
counts a segment ending on the test line from its open side exactly once,
even after inserting an extra vertex at that endpoint. -/
structure Test where
  colour : Plane → Bool
  between : ∀ {a b p : Plane}, p ∈ segment ℝ a b →
    colour a = colour b → colour p = colour a

noncomputable def lineTest (L : FoldLine) : Test where
  colour x := decide (0 < L.side x)
  between := by
    intro a b p hp eq
    have lin : IsLinearMap ℝ (inner ℝ L.v) :=
      ⟨inner_add_right _, fun r x => real_inner_smul_right _ _ _⟩
    by_cases ha : 0 < L.side a
    · have hb : 0 < L.side b := of_decide_eq_true ((decide_eq_true ha).symm.trans eq).symm
      have hc := (convex_halfSpace_gt lin L.c).segment_subset
        (show L.c < inner ℝ L.v a from sub_pos.mp ha)
        (show L.c < inner ℝ L.v b from sub_pos.mp hb) hp
      simp [ha,show 0 < L.side p from sub_pos.mpr hc]
    · have hb : ¬0 < L.side b := of_decide_eq_false ((decide_eq_false ha).symm.trans eq).symm
      have hc := (convex_halfSpace_le lin L.c).segment_subset
        (show inner ℝ L.v a ≤ L.c from sub_nonpos.mp (le_of_not_gt ha))
        (show inner ℝ L.v b ≤ L.c from sub_nonpos.mp (le_of_not_gt hb)) hp
      simp [ha,show ¬0 < L.side p from not_lt.mpr (sub_nonpos.mpr hc)]

def crossing (c : Plane → Bool) (e : Edge) : Bool := c e.1 != c e.2

def count (c : Plane → Bool) (G : Network) : ℕ := G.countP (crossing c)

def bounded (G : Network) (m : ℕ) : Prop := ∀ T : Test, count T.colour G ≤ m

/-- The edges retain their list multiplicities. A cut either assigns the whole
old edge to one side, or splits it at a point on the old segment. -/
inductive Cut : Network → Network → Network → Prop where
  | nil : Cut [] [] []
  | keep {G A B} (e) : Cut G A B → Cut (e :: G) (e :: A) B
  | move {G A B} (e) : Cut G A B → Cut (e :: G) A (e :: B)
  | split {G A B} (a b q) : q ∈ segment ℝ a b → Cut G A B →
      Cut ((a,b) :: G) ((a,q) :: A) ((q,b) :: B)
  | splitRev {G A B} (a b q) : q ∈ segment ℝ a b → Cut G A B →
      Cut ((a,b) :: G) ((q,b) :: A) ((a,q) :: B)

theorem cut_one (T : Test) {a b q : Plane} (hq : q ∈ segment ℝ a b) :
    (if crossing T.colour (a,q) then 1 else 0) +
      (if crossing T.colour (q,b) then 1 else 0) =
      (if crossing T.colour (a,b) then 1 else 0 : ℕ) := by
  have h := T.between hq
  cases ha : T.colour a <;> cases hb : T.colour b <;> cases hq' : T.colour q <;>
    simp_all [crossing]

theorem Cut.count_eq {G A B} (split : Cut G A B) (T : Test) :
    count T.colour A + count T.colour B = count T.colour G := by
  induction split with
  | nil => rfl
  | keep e h ih | move e h ih =>
    simp only [count,List.countP_cons] at *
    split_ifs <;> omega
  | split a b q h s ih | splitRev a b q h s ih =>
    have one := cut_one T h
    simp only [count,List.countP_cons] at *
    split_ifs at * <;> omega

def mapEdges (f : Plane → Plane) (G : Network) : Network :=
  G.map (fun e => (f e.1, f e.2))

theorem count_map (c : Plane → Bool) (f : Plane → Plane) (G : Network) :
    count c (mapEdges f G) = count (c ∘ f) G := by
  simp only [count,mapEdges,List.countP_map]
  rfl

theorem mirror_mem_segment (L : FoldLine) {a b q : Plane}
    (hq : q ∈ segment ℝ a b) : mirror L q ∈ segment ℝ (mirror L a) (mirror L b) := by
  obtain ⟨u,v,hu,hv,hs,rfl⟩ := hq
  refine ⟨u,v,hu,hv,hs,?_⟩
  have coeff :
      2*L.side (u•a+v•b)/‖L.v‖^2 =
        u*(2*L.side a/‖L.v‖^2)+v*(2*L.side b/‖L.v‖^2) := by
    unfold FoldLine.side
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      show v = 1-u by linarith]
    ring
  simp only [mirror,coeff,smul_sub,smul_smul,add_smul]
  abel

noncomputable def reflectedTest (T : Test) (L : FoldLine) : Test where
  colour := T.colour ∘ mirror L
  between h := T.between (mirror_mem_segment L h)

/-- An undirected path through endpoints of the listed edges. -/
inductive Path (G : Network) : Plane → Plane → Prop where
  | refl (a) : Path G a a
  | forward {a b d} : Path G a b → (b,d) ∈ G → Path G a d
  | backward {a b d} : Path G a b → (d,b) ∈ G → Path G a d

private theorem same_of_zero {G : Network} (c : Plane → Bool) (h : count c G=0)
    {a b : Plane} (p : Path G a b) : c a=c b := by
  have no : ∀ e ∈ G, c e.1=c e.2 := by
    simpa [count,List.countP_eq_zero,crossing] using h
  induction p with
  | refl => rfl
  | forward p mem ih => exact ih.trans (no _ mem)
  | backward p mem ih => exact ih.trans (no _ mem).symm

theorem path_pays {G : Network} (c : Plane → Bool) {a b : Plane}
    (p : Path G a b) : (if crossing c (a,b) then 1 else 0) ≤ count c G := by
  by_cases h : count c G=0
  · simp [crossing,same_of_zero c h p]
  · split_ifs <;> omega

/-- Count the two possible folded networks together. Their old pieces
account exactly for testing the unfolded network twice, even when some
edges lie on the folding or testing line. -/
theorem two_sides {G A B : Network} (L : FoldLine) (split : Cut G A B) (T : Test) :
    count T.colour (A ++ mapEdges (mirror L) B) +
      count T.colour (mapEdges (mirror L) A ++ B) =
      count T.colour G + count (reflectedTest T L).colour G := by
  have first := split.count_eq T
  have second := split.count_eq (reflectedTest T L)
  change count (T.colour ∘ mirror L) A + count (T.colour ∘ mirror L) B = _ at second
  rw [← count_map T.colour (mirror L) A, ← count_map T.colour (mirror L) B] at second
  simp only [count,List.countP_append] at *
  omega

/-- The endpoints of the supplemental axis interval are linked on the
opposite folded copy. That copy pays for every crossing of the new interval. -/
theorem folded_bound {G A B : Network} {m : ℕ} (L : FoldLine)
    (split : Cut G A B) (old : bounded G m) (a b : Plane)
    (otherPath : Path (mapEdges (mirror L) A ++ B) a b) :
    bounded ((a,b) :: (A ++ mapEdges (mirror L) B)) (2*m) := by
  intro T
  have both := two_sides L split T
  have pay := path_pays T.colour otherPath
  have first := old T
  have second := old (reflectedTest T L)
  simp only [count,List.countP_cons] at *
  split_ifs at * <;> omega

end OpenMath.A359568.Piercing

namespace OpenMath.A359568.NetworkSections

open Set OMA.S_oeis_a359568

/-- A bounded slice of a set by a line is bracketed by two points of its
ambient frontier. The set may be disconnected or have empty interior. -/
theorem bracket {C : Set Plane} (hC : Bornology.IsBounded C) {x v : Plane}
    (hx : x ∈ C) (hv : v ≠ 0) :
    ∃ l u : ℝ, l ≤ 0 ∧ 0 ≤ u ∧
      x + l • v ∈ frontier C ∧ x + u • v ∈ frontier C := by
  let f : ℝ → Plane := fun t => x + t • v
  let S := f ⁻¹' C
  have cont : Continuous f := by dsimp [f]; fun_prop
  have zero : (0:ℝ) ∈ S := by simpa [S,f] using hx
  obtain ⟨R, hR⟩ := hC.exists_norm_le
  have pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have bound (t : ℝ) (ht : t ∈ S) : |t| ≤ (R+‖x‖)/‖v‖ := by
    apply (le_div_iff₀ pos).mpr
    have dist := norm_sub_le (f t) x
    have cancel : f t - x = t • v := by dsimp [f]; abel
    rw [cancel,norm_smul,Real.norm_eq_abs] at dist
    exact dist.trans (add_le_add_left (hR (f t) ht) _)
  have below : BddBelow S := ⟨-((R+‖x‖)/‖v‖),fun t ht => (abs_le.mp (bound t ht)).1⟩
  have above : BddAbove S := ⟨(R+‖x‖)/‖v‖,fun t ht => (abs_le.mp (bound t ht)).2⟩
  have low : S ⊆ Ici (sInf S) := fun t ht => csInf_le below ht
  have high : S ⊆ Iic (sSup S) := fun t ht => le_csSup above ht
  refine ⟨sInf S,sSup S,low zero,high zero,cont.frontier_preimage_subset C ?_,
    cont.frontier_preimage_subset C ?_⟩
  · refine ⟨csInf_mem_closure ⟨0,zero⟩ below,fun hi => ?_⟩
    have h := interior_mono low hi
    simp at h
  · refine ⟨csSup_mem_closure ⟨0,zero⟩ above,fun hi => ?_⟩
    have h := interior_mono high hi
    simp at h

/-- A fold axis admits a nonzero direction even when it is horizontal or vertical. -/
private theorem tangent (L : FoldLine) : ∃ v : Plane, v ≠ 0 ∧ inner ℝ L.v v = 0 := by
  let v : Plane := WithLp.toLp 2 (![-L.v 1,L.v 0] : Fin 2 → ℝ)
  refine ⟨v,fun h => L.v_ne ?_,?_⟩
  · have h0 := congrArg (fun q : Plane => q 0) h
    have h1 := congrArg (fun q : Plane => q 1) h
    change -L.v 1=0 at h0
    change L.v 0=0 at h1
    ext i
    fin_cases i <;> simpa using (by first | exact h1 | exact neg_eq_zero.mp h0)
  · simp [v,PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

/-- If an interval covers the old boundary on the axis, it covers every
new crease point of the region, including sections consisting of one point. -/
theorem section_subset {C : Set Plane} (hC : Bornology.IsBounded C)
    (L : FoldLine) {a b : Plane}
    (boundary : ∀ x ∈ frontier C, L.side x = 0 → x ∈ segment ℝ a b)
    {x : Plane} (hx : x ∈ C) (axis : L.side x = 0) : x ∈ segment ℝ a b := by
  obtain ⟨v,hv,orth⟩ := tangent L
  obtain ⟨l,u,hl,hu,pl,pu⟩ := bracket hC hx hv
  have along (t : ℝ) : L.side (x + t • v) = 0 := by
    simpa [FoldLine.side,inner_add_right,real_inner_smul_right,orth] using axis
  have left := boundary _ pl (along l)
  have right := boundary _ pu (along u)
  have mid : (0 : ℝ) ∈ segment ℝ l u := by
    rw [segment_eq_Icc (hl.trans hu)]
    exact ⟨hl,hu⟩
  obtain ⟨s,t,hs,ht,hsum,hm⟩ := mid
  change s*l+t*u=0 at hm
  have comb : s • (x + l • v) + t • (x + u • v) = x := by
    rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul,hsum,hm]
    simp
  exact comb ▸ (convex_segment a b) left right hs ht hsum

/-- Combine an old polygon boundary cover with the interval spanning all
intersections of the old network and the axis. -/
theorem network_section_subset {C : Set Plane} (hC : IsCompact C)
    (G : Piercing.Network) (L : FoldLine) {a b : Plane}
    (cover : ∀ x ∈ frontier C, ∃ e ∈ G, x ∈ segment ℝ e.1 e.2)
    (span : ∀ e ∈ G, ∀ x ∈ segment ℝ e.1 e.2, L.side x=0 → x ∈ segment ℝ a b)
    {x : Plane} (hx : x ∈ C) (axis : L.side x=0) : x ∈ segment ℝ a b := by
  apply section_subset hC.isBounded L _ hx axis
  intro y hy wall
  obtain ⟨e,he,mem⟩ := cover y hy
  exact span e he y mem wall

end OpenMath.A359568.NetworkSections

namespace OpenMath.A359568.Piercing.Clip

open OMA.S_oeis_a359568

/-- For a segment with strictly opposite signed endpoints, this is its point
on the axis. The same expression works in either orientation. -/
noncomputable def joint (L : FoldLine) (a b : Plane) : Plane :=
  (L.side b / (L.side b - L.side a)) • a + (-L.side a / (L.side b - L.side a)) • b

theorem joint_spec (L : FoldLine) {a b : Plane}
    (cross : (L.side a < 0 ∧ 0 < L.side b) ∨ (0 < L.side a ∧ L.side b < 0)) :
    joint L a b ∈ segment ℝ a b ∧ L.side (joint L a b) = 0 := by
  let u := L.side b / (L.side b - L.side a)
  let v := -L.side a / (L.side b - L.side a)
  have nz : L.side b-L.side a ≠ 0 := by rcases cross with h|h <;> linarith
  have uv : u+v=1 := by dsimp [u,v]; field_simp; ring
  constructor
  · refine ⟨u,v,?_,?_,uv,rfl⟩
    · rcases cross with h|h
      · exact div_nonneg h.2.le (by linarith)
      · exact div_nonneg_of_nonpos h.2.le (by linarith)
    · rcases cross with h|h
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · have ha : inner ℝ L.v a = L.side a+L.c := by simp [FoldLine.side]
    have hb : inner ℝ L.v b = L.side b+L.c := by simp [FoldLine.side]
    change inner ℝ L.v (u•a+v•b)-L.c=0
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,ha,hb]
    dsimp [u,v]
    field_simp
    ring

/-- The positive and negative parts of a single old segment. An edge on the
axis is retained exactly once, on the positive side. -/
noncomputable def one (L : FoldLine) (e : Edge) : Network × Network :=
  if L.side e.1 < 0 ∧ 0 < L.side e.2 then
    ([(joint L e.1 e.2, e.2)], [(e.1, joint L e.1 e.2)])
  else if 0 < L.side e.1 ∧ L.side e.2 < 0 then
    ([(e.1, joint L e.1 e.2)], [(joint L e.1 e.2, e.2)])
  else if L.side e.1 < 0 ∨ L.side e.2 < 0 then ([],[e])
  else ([e],[])

noncomputable def parts (L : FoldLine) (G : Network) : Network × Network :=
  (G.flatMap fun e => (one L e).1, G.flatMap fun e => (one L e).2)

theorem legal (L : FoldLine) (G : Network) : Cut G (parts L G).1 (parts L G).2 := by
  induction G with
  | nil => exact .nil
  | cons e G ih =>
    rcases e with ⟨a,b⟩
    change Cut ((a,b)::G) ((one L (a,b)).1++(parts L G).1) ((one L (a,b)).2++(parts L G).2)
    unfold one
    split_ifs with h k n
    · exact .splitRev a b _ (joint_spec L (Or.inl h)).1 ih
    · exact .split a b _ (joint_spec L (Or.inr k)).1 ih
    · exact .move _ ih
    · exact .keep _ ih

theorem one_sides (L : FoldLine) (e : Edge) :
    (∀ s ∈ (one L e).1, 0 ≤ L.side s.1 ∧ 0 ≤ L.side s.2) ∧
    (∀ s ∈ (one L e).2, L.side s.1 ≤ 0 ∧ L.side s.2 ≤ 0) := by
  rcases e with ⟨a,b⟩
  unfold one
  split_ifs with h k n
  · simp [h.1.le,h.2.le,(joint_spec L (Or.inl h)).2]
  · simp [k.1.le,k.2.le,(joint_spec L (Or.inr k)).2]
  · simp only [List.mem_nil_iff, false_implies, implies_true, List.mem_singleton,
      forall_eq, true_and]
    grind
  · simp only [List.mem_nil_iff, false_implies, implies_true, List.mem_singleton,
      forall_eq, and_true]
    grind

theorem keep_nonneg (L : FoldLine) {G : Network} {s : Edge} (hs : s∈(parts L G).1) :
    0 ≤ L.side s.1 ∧ 0 ≤ L.side s.2 := by
  obtain ⟨e,he,part⟩ := List.mem_flatMap.mp hs
  exact (one_sides L e).1 _ part

theorem move_nonpos (L : FoldLine) {G : Network} {s : Edge} (hs : s∈(parts L G).2) :
    L.side s.1 ≤ 0 ∧ L.side s.2 ≤ 0 := by
  obtain ⟨e,he,part⟩ := List.mem_flatMap.mp hs
  exact (one_sides L e).2 _ part

end OpenMath.A359568.Piercing.Clip

namespace OpenMath.A359568.Piercing

open OMA.S_oeis_a359568

def Vertex (G : Network) (x : Plane) : Prop := ∃ e ∈ G, x=e.1 ∨ x=e.2

def Connected (G : Network) : Prop := ∀ a b, Vertex G a → Vertex G b → Path G a b

theorem Path.edge {G : Network} {a b : Plane} (h : (a,b)∈G) : Path G a b :=
  .forward (.refl _) h

theorem Path.trans {G : Network} {a b d : Plane} (p : Path G a b) (q : Path G b d) :
    Path G a d := by
  induction q with
  | refl => exact p
  | forward q h ih => exact .forward ih h
  | backward q h ih => exact .backward ih h

theorem Path.symm {G : Network} {a b : Plane} (p : Path G a b) : Path G b a := by
  induction p with
  | refl => exact .refl _
  | forward p h ih => exact (.backward (.refl _) h : Path G _ _).trans ih
  | backward p h ih => exact (Path.edge h).trans ih

theorem Path.mono {G H : Network} (sub : ∀ e∈G, e∈H) {a b : Plane} (p : Path G a b) :
    Path H a b := by
  induction p with
  | refl => exact .refl _
  | forward p h ih => exact .forward ih (sub _ h)
  | backward p h ih => exact .backward ih (sub _ h)

theorem Path.mapped {G : Network} (f : Plane → Plane) {a b : Plane} (p : Path G a b) :
    Path (mapEdges f G) (f a) (f b) := by
  induction p with
  | refl => exact .refl _
  | forward p h ih => exact .forward ih (List.mem_map.mpr ⟨_,h,rfl⟩)
  | backward p h ih => exact .backward ih (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem Connected.mapped {G : Network} (con : Connected G) (f : Plane → Plane) :
    Connected (mapEdges f G) := by
  intro x y hx hy
  obtain ⟨e,ex,xe⟩ := hx
  obtain ⟨g,gm,rfl⟩ := List.mem_map.mp ex
  obtain ⟨e,ey,ye⟩ := hy
  obtain ⟨h,hm,rfl⟩ := List.mem_map.mp ey
  rcases xe with rfl|rfl <;> rcases ye with rfl|rfl <;>
    apply Path.mapped f <;> apply con <;> first
      | exact ⟨g,gm,Or.inl rfl⟩ | exact ⟨g,gm,Or.inr rfl⟩
      | exact ⟨h,hm,Or.inl rfl⟩ | exact ⟨h,hm,Or.inr rfl⟩

namespace Clip

noncomputable def raw (L : FoldLine) (G : Network) : Network :=
  (parts L G).1 ++ (parts L G).2

private theorem one_subset (L : FoldLine) {G : Network} {e : Edge} (he : e∈G) :
    ∀ d ∈ (one L e).1 ++ (one L e).2, d∈raw L G := by
  intro d hd
  rcases List.mem_append.mp hd with h|h
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,h⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,h⟩)

private theorem local_connected (L : FoldLine) (e : Edge) :
    let G := (one L e).1 ++ (one L e).2
    Path G e.1 e.2 ∧ (∀ x, Vertex G x → Path G e.1 x) := by
  rcases e with ⟨a,b⟩
  unfold one
  split_ifs with h k n
  · let q := joint L a b
    let G : Network := [(q,b),(a,q)]
    have aq : Path G a q := .edge (by simp [G])
    have ab : Path G a b := .forward aq (by simp [G])
    refine ⟨ab,?_⟩
    rintro x ⟨e,he,ex⟩
    change e ∈ G at he
    simp [G] at he
    rcases he with rfl|rfl <;> rcases ex with rfl|rfl <;> first | exact .refl _ | exact ab | exact aq
  · let q := joint L a b
    let G : Network := [(a,q),(q,b)]
    have aq : Path G a q := .edge (by simp [G])
    have ab : Path G a b := .forward aq (by simp [G])
    refine ⟨ab,?_⟩
    rintro x ⟨e,he,ex⟩
    change e ∈ G at he
    simp [G] at he
    rcases he with rfl|rfl <;> rcases ex with rfl|rfl <;> first | exact .refl _ | exact ab | exact aq
  all_goals
    have ab : Path [(a,b)] a b := .edge (by simp)
    refine ⟨ab,?_⟩
    rintro x ⟨e,he,ex⟩
    change e∈[(a,b)] at he
    obtain rfl := List.mem_singleton.mp he
    rcases ex with rfl|rfl
    · exact .refl _
    · exact ab

theorem lift_path {G : Network} (L : FoldLine) {a b : Plane} (p : Path G a b) :
    Path (raw L G) a b := by
  induction p with
  | refl => exact .refl _
  | forward p h ih => exact ih.trans ((local_connected L _).1.mono (one_subset L h))
  | backward p h ih => exact ih.trans ((local_connected L _).1.mono (one_subset L h)).symm

private theorem source_vertex (L : FoldLine) {G : Network} {x : Plane} (hx : Vertex (raw L G) x) :
    ∃ a, Vertex G a ∧ Path (raw L G) a x := by
  obtain ⟨d,hd,xd⟩ := hx
  rcases List.mem_append.mp hd with h|h
  · obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp h
    exact ⟨e.1,⟨e,he,Or.inl rfl⟩,((local_connected L e).2 x
      ⟨d,List.mem_append_left _ mem,xd⟩).mono (one_subset L he)⟩
  · obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp h
    exact ⟨e.1,⟨e,he,Or.inl rfl⟩,((local_connected L e).2 x
      ⟨d,List.mem_append_right _ mem,xd⟩).mono (one_subset L he)⟩

theorem connected_raw (L : FoldLine) {G : Network} (con : Connected G) : Connected (raw L G) := by
  intro x y hx hy
  obtain ⟨a,ha,ax⟩ := source_vertex L hx
  obtain ⟨b,hb,by'⟩ := source_vertex L hy
  exact ax.symm.trans ((lift_path L (con a b ha hb)).trans by')

theorem mirror_axis (L : FoldLine) {x : Plane} (hx : L.side x=0) : mirror L x=x := by
  simp [mirror,hx]

noncomputable def other (L : FoldLine) (x : Plane) : Plane :=
  if 0 ≤ L.side x then mirror L x else x

private theorem other_neg (L : FoldLine) {x : Plane} (hx : L.side x ≤ 0) : other L x=x := by
  rcases hx.lt_or_eq with h|h
  · simp [other,not_le.mpr h]
  · simp [other,h,mirror_axis L h]

private theorem fold_neg (L : FoldLine) {x : Plane} (hx : L.side x ≤ 0) : L.fold x=mirror L x := by
  rcases hx.lt_or_eq with h|h
  · simp [FoldLine.fold,mirror,not_le.mpr h]
  · simp [FoldLine.fold,h,mirror_axis L h]

theorem mapped_other (L : FoldLine) (G : Network) :
    mapEdges (other L) (raw L G) = mapEdges (mirror L) (parts L G).1 ++ (parts L G).2 := by
  simp only [raw,mapEdges,List.map_append]
  congr 1
  · apply List.map_congr_left
    intro e he
    simp [other,(keep_nonneg L he).1,(keep_nonneg L he).2]
  · conv_rhs => rw [←List.map_id (parts L G).2]
    apply List.map_congr_left
    intro e he
    simp [other_neg L (move_nonpos L he).1,other_neg L (move_nonpos L he).2]

theorem mapped_fold (L : FoldLine) (G : Network) :
    mapEdges L.fold (raw L G) = (parts L G).1 ++ mapEdges (mirror L) (parts L G).2 := by
  simp only [raw,mapEdges,List.map_append]
  congr 1
  · conv_rhs => rw [←List.map_id (parts L G).1]
    apply List.map_congr_left
    intro e he
    simp [FoldLine.fold,(keep_nonneg L he).1,(keep_nonneg L he).2]
  · apply List.map_congr_left
    intro e he
    simp [fold_neg L (move_nonpos L he).1,fold_neg L (move_nonpos L he).2]

end Clip
end OpenMath.A359568.Piercing

namespace OpenMath.A359568.Piercing

open OMA.S_oeis_a359568 Set

def Trace (G : Network) (x : Plane) : Prop := ∃ e∈G, x∈segment ℝ e.1 e.2

private noncomputable def onAxis (L : FoldLine) (G : Network) : Finset Plane :=
  ((G.flatMap fun e => [e.1,e.2]).toFinset).filter fun x => L.side x=0

private theorem mem_onAxis (L : FoldLine) (G : Network) (x : Plane) :
    x∈onAxis L G ↔ Vertex G x ∧ L.side x=0 := by
  simp [onAxis,Vertex,List.mem_flatMap]

/-- The extremes can be chosen among actual vertices, even when the
section degenerates to one point or several edges lie on its line. -/
theorem extrema (L : FoldLine) (G : Network) (present : ∃x, Vertex G x ∧ L.side x=0) :
    ∃ a b : Plane, (Vertex G a ∧ L.side a=0) ∧ (Vertex G b ∧ L.side b=0) ∧
      ∀ x, Vertex G x → L.side x=0 → x∈segment ℝ a b := by
  classical
  let S := onAxis L G
  obtain ⟨x,hx⟩ := present
  have ne : S.Nonempty := ⟨x,(mem_onAxis L G x).mpr hx⟩
  obtain ⟨o,v,axis⟩ := axis_line L
  let f : Plane → ℝ := fun z => if h : L.side z=0 then (axis z h).choose else 0
  let φ : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap o (o+v)
  have image (z : Plane) (hz : z∈S) : φ (f z)=z := by
    have zero := ((mem_onAxis L G z).mp hz).2
    simpa [φ,f,zero,AffineMap.lineMap_apply_module',add_comm] using
      (axis z zero).choose_spec.symm
  obtain ⟨a,ha,amin⟩ := S.exists_min_image f ne
  obtain ⟨b,hb,bmax⟩ := S.exists_max_image f ne
  refine ⟨a,b,(mem_onAxis L G a).mp ha,(mem_onAxis L G b).mp hb,?_⟩
  intro z hv hz
  have zm := (mem_onAxis L G z).mpr ⟨hv,hz⟩
  rw [←image a ha,←image b hb,←image z zm,←image_segment]
  apply Set.mem_image_of_mem
  rw [segment_eq_Icc (amin b hb)]
  exact ⟨amin z zm,bmax z zm⟩

/-- The axis can meet the interior of a half-segment only if both
endpoints are on the axis. -/
theorem axis_points (L : FoldLine) {a b x : Plane} (hp : x∈segment ℝ a b)
    (hz : L.side x=0)
    (sides : (0≤L.side a ∧ 0≤L.side b) ∨ (L.side a≤0 ∧ L.side b≤0)) :
    (x=a ∧ L.side a=0) ∨ (x=b ∧ L.side b=0) ∨ (L.side a=0 ∧ L.side b=0) := by
  obtain ⟨u,v,hu,hv,hs,hx⟩ := hp
  by_cases h : u=0
  · have v1 : v=1 := by linarith
    have xb : x=b := by simpa [h,v1] using hx.symm
    exact Or.inr (Or.inl ⟨xb,xb ▸ hz⟩)
  by_cases k : v=0
  · have u1 : u=1 := by linarith
    have xa : x=a := by simpa [k,u1] using hx.symm
    exact Or.inl ⟨xa,xa ▸ hz⟩
  have total : u*L.side a+v*L.side b=0 := by
    have eq : inner ℝ L.v x = u*inner ℝ L.v a+v*inner ℝ L.v b := by
      rw [←hx,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    unfold FoldLine.side at *
    linarith [mul_add L.c u v,show L.c*(u+v)=L.c by rw [hs,mul_one]]
  have van : u*L.side a=0 ∧ v*L.side b=0 := by
    rcases sides with ⟨ha,hb⟩|⟨ha,hb⟩
    · constructor <;> linarith [mul_nonneg hu ha,mul_nonneg hv hb]
    · constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos hu ha,
        mul_nonpos_of_nonneg_of_nonpos hv hb]
  exact Or.inr (Or.inr ⟨(mul_eq_zero.mp van.1).resolve_left h,
    (mul_eq_zero.mp van.2).resolve_left k⟩)

theorem raw_axis_hull (L : FoldLine) (G : Network) {a b : Plane}
    (cover : ∀ x, Vertex (Clip.raw L G) x → L.side x=0 → x∈segment ℝ a b)
    {x : Plane} (hx : Trace (Clip.raw L G) x) (hz : L.side x=0) : x∈segment ℝ a b := by
  obtain ⟨e,he,seg⟩ := hx
  have sides := (List.mem_append.mp he).imp (Clip.keep_nonneg L) (Clip.move_nonpos L)
  have ha : Vertex (Clip.raw L G) e.1 := ⟨e,he,Or.inl rfl⟩
  have hb : Vertex (Clip.raw L G) e.2 := ⟨e,he,Or.inr rfl⟩
  rcases axis_points L seg hz sides with ⟨rfl,za⟩|⟨rfl,zb⟩|⟨za,zb⟩
  · exact cover _ ha za
  · exact cover _ hb zb
  · exact (convex_segment a b).segment_subset (cover _ ha za) (cover _ hb zb) seg

end OpenMath.A359568.Piercing

namespace OpenMath.A359568.Marked

open MeasureTheory Set OMA.S_oeis_a359568
open HistoryCount

/-- Positions of positive histories, retaining multiplicities of identical
geometric data in the official list of folds. -/
abbrev Positive (s : FoldState) := {i : Fin s.folds.length // 0 < μH[1] (s.folds.get i)}

/-- Each positive history owns one distinct network edge. Coincident segments
can occur at different network positions and need not be identified. -/
structure Carried (s : FoldState) (G : List (Plane × Plane)) where
  slot : Positive s ↪ Fin G.length
  inside (i : Positive s) : s.pos '' s.folds.get i.val ⊆
    segment ℝ (G.get (slot i)).1 (G.get (slot i)).2

private theorem indexed_count {α : Type*} (xs : List α) (p : α → Bool) :
    xs.countP p = Fintype.card {i : Fin xs.length // p (xs.get i) = true} := by
  classical
  rw [Fintype.card_subtype, ← List.toFinset_finRange,
    (List.nodup_finRange _).card_eq_countP]
  calc
    _ = ((List.finRange xs.length).map xs.get).countP p := congrArg (List.countP p) (List.map_get_finRange xs).symm
    _ = _ := by rw [List.countP_map]; simp [Function.comp_def]

/-- Sends the list positions of actual charged histories injectively to the
half-open line test crossings of their carriers. -/
theorem count_step (ls : List FoldLine) (L : FoldLine) (G : List (Plane × Plane))
    (car : Carried (ls.foldl FoldState.step FoldState.init) G) :
    ((ls.foldl FoldState.step FoldState.init).step L).count ≤
      (ls.foldl FoldState.step FoldState.init).count +
      G.countP (fun e => decide (0<L.side e.1) != decide (0<L.side e.2)) + 1 := by
  classical
  let s := ls.foldl FoldState.step FoldState.init
  let ch (P : Set Plane) := decide (0<μH[1] P ∧ Straddles L (s.pos '' P))
  let test (e : Plane × Plane) := decide (0<L.side e.1) != decide (0<L.side e.2)
  have cap := step_count_charged ls L ch (fun _ _ hp cross => decide_eq_true ⟨hp,cross⟩)
  change (s.step L).count ≤ s.count + G.countP test + 1
  have injection : {i : Fin s.folds.length // ch (s.folds.get i) = true} ↪
      {j : Fin G.length // test (G.get j) = true} := by
    let source (i : {i : Fin s.folds.length // ch (s.folds.get i) = true}) : Positive s :=
      ⟨i.val,(of_decide_eq_true i.property).1⟩
    refine ⟨fun i => ⟨car.slot (source i),?_⟩,?_⟩
    · have h := endpoints_opposite L (car.inside (source i)) (of_decide_eq_true i.property).2
      change (decide (0<L.side _) != decide (0<L.side _)) = true
      rcases h with ⟨hp,hn⟩|⟨hn,hp⟩
      · rw [decide_eq_true hp,decide_eq_false (not_lt_of_ge hn.le)]; rfl
      · rw [decide_eq_false (not_lt_of_ge hn.le),decide_eq_true hp]; rfl
    · intro i j e
      have h : car.slot (source i) = car.slot (source j) := congrArg Subtype.val e
      exact Subtype.ext (congrArg (fun x : Positive s => x.val) (car.slot.injective h))
  have ct : s.folds.countP ch ≤ G.countP test := by
    rw [indexed_count,indexed_count]
    exact Fintype.card_le_of_embedding injection
  change (s.step L).count ≤ s.count + s.folds.countP ch + 1 at cap
  omega

end OpenMath.A359568.Marked

namespace OpenMath.A359568.MarkedClip

open MeasureTheory Set OMA.S_oeis_a359568 Piercing

theorem segment_cover {a b q x : Plane} (hq : q ∈ segment ℝ a b)
    (hx : x∈segment ℝ a b) : x∈segment ℝ a q ∨ x∈segment ℝ q b := by
  have line : q ∈ Set.range (AffineMap.lineMap a b : ℝ → Plane) := by
    rw [segment_eq_image_lineMap] at hq
    exact Set.image_subset_range _ _ hq
  rw [← insert_endpoints_openSegment] at hx
  rcases hx with eq|eq|h
  · exact Or.inl (eq ▸ left_mem_segment ℝ a q)
  · exact Or.inr (eq ▸ right_mem_segment ℝ q b)
  · rcases openSegment_subset_union a b line h with eq|h|h
    · exact Or.inl (eq ▸ right_mem_segment ℝ a q)
    · exact Or.inl (openSegment_subset_segment _ _ _ h)
    · exact Or.inr (openSegment_subset_segment _ _ _ h)

/-- Cutting an old edge leaves no gap, including for edges on the axis. -/
theorem cover_point (L : FoldLine) (e : Edge) {x : Plane} (hx : x ∈ segment ℝ e.1 e.2) :
    ∃ f ∈ (Clip.one L e).1 ++ (Clip.one L e).2, x ∈ segment ℝ f.1 f.2 := by
  unfold Clip.one
  split_ifs with h₁ h₂ h₃
  · have t := segment_cover (Clip.joint_spec L (Or.inl h₁)).1 hx
    simpa only [List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,
      or_false,Prod.fst,Prod.snd,exists_prop,exists_eq_or_imp,exists_eq_left] using t.symm
  · have t := segment_cover (Clip.joint_spec L (Or.inr h₂)).1 hx
    simpa only [List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,
      or_false,Prod.fst,Prod.snd,exists_prop,exists_eq_or_imp,exists_eq_left] using t
  · exact ⟨e,by simp,hx⟩
  · exact ⟨e,by simp,hx⟩

private theorem side_on_segment (L : FoldLine) {a b x : Plane} (hx : x∈segment ℝ a b) :
    min (L.side a) (L.side b) ≤ L.side x ∧ L.side x ≤ max (L.side a) (L.side b) := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hx
  have linear : L.side (r•a+s•b) = r*L.side a+s*L.side b := by
    simp only [FoldLine.side,inner_add_right,real_inner_smul_right]
    nlinarith [congrArg (· * L.c) hrs]
  rw [linear]
  rcases le_total (L.side a) (L.side b) with h|h
  · rw [min_eq_left h,max_eq_right h]
    constructor <;> nlinarith [mul_nonneg hr (sub_nonneg.mpr h),mul_nonneg hs (sub_nonneg.mpr h),
      congrArg (· * L.side a) hrs,congrArg (· * L.side b) hrs]
  · rw [min_eq_right h,max_eq_left h]
    constructor <;> nlinarith [mul_nonneg hr (sub_nonneg.mpr h),mul_nonneg hs (sub_nonneg.mpr h),
      congrArg (· * L.side a) hrs,congrArg (· * L.side b) hrs]

theorem keep_point (L : FoldLine) (e : Edge) {x : Plane} (hx : x∈segment ℝ e.1 e.2)
    (hp : 0<L.side x) : ∃ f ∈ (Clip.one L e).1, x∈segment ℝ f.1 f.2 := by
  obtain ⟨f,hf,sub⟩ := cover_point L e hx
  rcases List.mem_append.mp hf with keep|move
  · exact ⟨f,keep,sub⟩
  · have hm := (Clip.one_sides L e).2 f move
    exact False.elim ((not_le_of_gt hp) ((side_on_segment L sub).2.trans (max_le hm.1 hm.2)))

theorem move_point (L : FoldLine) (e : Edge) {x : Plane} (hx : x∈segment ℝ e.1 e.2)
    (hp : L.side x<0) : ∃ f ∈ (Clip.one L e).2, x∈segment ℝ f.1 f.2 := by
  obtain ⟨f,hf,sub⟩ := cover_point L e hx
  rcases List.mem_append.mp hf with keep|move
  · have hm := (Clip.one_sides L e).1 f keep
    exact False.elim ((not_le_of_gt hp) ((le_min hm.1 hm.2).trans (side_on_segment L sub).1))
  · exact ⟨f,move,sub⟩

theorem one_keep_subsingleton (L : FoldLine) (e : Edge) :
    ({f : Edge | f∈(Clip.one L e).1} : Set Edge).Subsingleton := by
  unfold Clip.one
  split_ifs <;> simp [Set.Subsingleton]

theorem one_move_subsingleton (L : FoldLine) (e : Edge) :
    ({f : Edge | f∈(Clip.one L e).2} : Set Edge).Subsingleton := by
  unfold Clip.one
  split_ifs <;> simp [Set.Subsingleton]

end OpenMath.A359568.MarkedClip

namespace OpenMath.A359568.Piercing

open OMA.S_oeis_a359568

theorem Vertex.mapped {G : Network} (f : Plane → Plane) {x : Plane} (vx : Vertex G x) :
    Vertex (mapEdges f G) (f x) := by
  obtain ⟨e,he,h⟩ := vx
  exact ⟨(f e.1,f e.2),List.mem_map.mpr ⟨e,he,rfl⟩,h.imp (congrArg f) (congrArg f)⟩

theorem Connected.link {G : Network} (con : Connected G) {a b : Plane}
    (va : Vertex G a) (vb : Vertex G b) : Connected ((a,b)::G) := by
  have old {x : Plane} (h : Vertex ((a,b)::G) x) : Vertex G x := by
    obtain ⟨e,he,hx⟩ := h
    rcases List.mem_cons.mp he with rfl|h
    · rcases hx with rfl|rfl
      · exact va
      · exact vb
    · exact ⟨e,h,hx⟩
  exact fun x y vx vy => (con x y (old vx) (old vy)).mono fun e he => List.mem_cons_of_mem _ he

namespace Clip

noncomputable def base (L : FoldLine) (G : Network) : Network :=
  (parts L G).1 ++ mapEdges (mirror L) (parts L G).2

noncomputable def next (L : FoldLine) (G : Network) (I : Edge) : Network :=
  I :: base L G

theorem raw_trace (L : FoldLine) {G : Network} {x : Plane} (hx : Trace G x) : Trace (raw L G) x := by
  obtain ⟨e,he,mem⟩ := hx
  obtain ⟨f,hf,mf⟩ := MarkedClip.cover_point L e mem
  rcases List.mem_append.mp hf with pos|neg
  · exact ⟨f,List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,pos⟩),mf⟩
  · exact ⟨f,List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,neg⟩),mf⟩

/-- The physical image of every old network point belongs to a carried
edge after the fold, regardless of which supplementary segment is added. -/
theorem fold_trace (L : FoldLine) (G : Network) (I : Edge) {x : Plane}
    (hx : Trace G x) : Trace (next L G I) (L.fold x) := by
  obtain ⟨e,he,mem⟩ := hx
  have positive {f : Edge} (h : f∈(one L e).1) (contains : x∈segment ℝ f.1 f.2)
      (same : L.fold x=x) : Trace (next L G I) (L.fold x) :=
    ⟨f,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,h⟩)),
      by rw [same]; exact contains⟩
  have negative {f : Edge} (h : f∈(one L e).2) (contains : x∈segment ℝ f.1 f.2)
      (same : L.fold x=mirror L x) : Trace (next L G I) (L.fold x) :=
    ⟨(mirror L f.1,mirror L f.2),List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨f,List.mem_flatMap.mpr ⟨e,he,h⟩,rfl⟩)),
      by rw [same]; exact mirror_mem_segment L contains⟩
  rcases lt_trichotomy 0 (L.side x) with h|h|h
  · obtain ⟨f,hf,sub⟩ := MarkedClip.keep_point L e mem h
    exact positive hf sub (by simp [FoldLine.fold,h.le])
  · obtain ⟨f,hf,sub⟩ := MarkedClip.cover_point L e mem
    rcases List.mem_append.mp hf with pos|neg
    · exact positive pos sub (by simp [FoldLine.fold,h.symm])
    · exact negative neg sub (by simp [FoldLine.fold,h.symm,mirror_axis L h.symm])
  · obtain ⟨f,hf,sub⟩ := MarkedClip.move_point L e mem h
    exact negative hf sub (by simp [FoldLine.fold,mirror,not_le.mpr h])

/-- A real fold of an endpoint-connected, nonempty network has a supplemental
edge which covers every old axis intersection and at most doubles the piercing
bound. For a missed axis the supplemental edge is a point of the folded network. -/
theorem exists_next (L : FoldLine) (G : Network) {m : ℕ} (con : Connected G)
    (inh : ∃ z, Vertex G z) (bound : bounded G m) :
    ∃ I : Edge, Connected (next L G I) ∧ bounded (next L G I) (2*m) ∧
      ∀ e∈G, ∀ x∈segment ℝ e.1 e.2, L.side x=0 → x∈segment ℝ I.1 I.2 := by
  have conn := connected_raw L con
  have eq := mapped_fold L G
  change mapEdges L.fold (raw L G)=base L G at eq
  have connBase : Connected (base L G) := eq ▸ conn.mapped L.fold
  have vert {z : Plane} (v : Vertex (raw L G) z) : Vertex (base L G) (L.fold z) :=
    eq ▸ v.mapped L.fold
  by_cases meet : ∃z, Vertex (raw L G) z ∧ L.side z=0
  · obtain ⟨a,b,⟨va,za⟩,⟨vb,zb⟩,hull⟩ := extrema L _ meet
    have fa : L.fold a=a := by simp [FoldLine.fold,za]
    have fb : L.fold b=b := by simp [FoldLine.fold,zb]
    have paid := (conn a b va vb).mapped (other L)
    rw [mapped_other] at paid
    simp only [other,za,zb,le_refl,if_true,mirror_axis L za,mirror_axis L zb] at paid
    exact ⟨(a,b),connBase.link (fa ▸ vert va) (fb ▸ vert vb),
      folded_bound L (legal L G) bound a b paid,
      fun e he x hx hz => raw_axis_hull L G hull (raw_trace L ⟨e,he,hx⟩) hz⟩
  · obtain ⟨z,e,he,hz⟩ := inh
    have inside : Trace G e.1 := ⟨e,he,left_mem_segment ℝ _ _⟩
    obtain ⟨f,hf,inc⟩ := raw_trace L inside
    have vx : Vertex (raw L G) f.1 := ⟨f,hf,Or.inl rfl⟩
    let z := L.fold f.1
    refine ⟨(z,z),connBase.link (vert vx) (vert vx),folded_bound L (legal L G)
      bound z z (.refl _),?_⟩
    intro d hd x hi wall
    apply raw_axis_hull L G (fun t ht h => False.elim (meet ⟨t,ht,h⟩)) (raw_trace L ⟨d,hd,hi⟩) wall

end Clip
end OpenMath.A359568.Piercing

namespace OpenMath.A359568.NetworkEnvelope

open Set Piercing OMA.S_oeis_a359568

/-- One compact region contains every physical sheet point. Its entire
boundary is represented by the network. The folded region can have gaps. -/
structure Envelope (s : FoldState) (G : Network) (C : Set Plane) : Prop where
  compact : IsCompact C
  paper : ∀ p ∈ sheet, s.pos p ∈ C
  boundary : ∀ x ∈ frontier C, Trace G x

abbrev Spans (L : FoldLine) (G : Network) (I : Edge) : Prop :=
  ∀ e ∈ G, ∀ x ∈ segment ℝ e.1 e.2, L.side x=0 → x ∈ segment ℝ I.1 I.2

theorem Envelope.section {s G C} (env : Envelope s G C) (L : FoldLine) {I : Edge}
    (span : Spans L G I) {p : Plane} (hp : p∈sheet) (axis : L.side (s.pos p)=0) :
    s.pos p ∈ segment ℝ I.1 I.2 :=
  NetworkSections.network_section_subset env.compact G L env.boundary span (env.paper _ hp) axis

theorem Envelope.fresh {s G C} (env : Envelope s G C) (L : FoldLine) {I : Edge}
    (span : Spans L G I) :
    (s.step L).pos '' ({p | p∈sheet ∧ L.side (s.pos p)=0} \ ⋃ P∈s.folds, P)
      ⊆ segment ℝ I.1 I.2 := by
  rintro x ⟨p,hp,rfl⟩
  have zero : L.side (s.pos p)=0 := hp.1.2
  simpa [FoldState.step,FoldLine.fold,zero] using env.section L span hp.1.1 zero

private theorem cont_side (L : FoldLine) : Continuous L.side := by
  unfold FoldLine.side
  fun_prop

private theorem mirror_twice (L : FoldLine) (p : Plane) : mirror L (mirror L p)=p := by
  have opposite : L.side (mirror L p) = -L.side p := by
    unfold mirror FoldLine.side
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr L.v_ne]
    ring
  unfold mirror
  change p - (2*L.side p/‖L.v‖^2) • L.v - (2*L.side (mirror L p)/‖L.v‖^2) • L.v = p
  rw [opposite, mul_neg,neg_div,neg_smul]
  abel

private noncomputable def flip (L : FoldLine) : Plane ≃ₜ Plane where
  toFun := mirror L
  invFun := mirror L
  left_inv := mirror_twice L
  right_inv := mirror_twice L
  continuous_toFun := (mirror_isometry L).continuous
  continuous_invFun := (mirror_isometry L).continuous

private def keep (L : FoldLine) : Set Plane := {x | 0 ≤ L.side x}
private def move (L : FoldLine) : Set Plane := {x | L.side x ≤ 0}

private theorem fold_of_move (L : FoldLine) {x : Plane} (h : x ∈ move L) :
    L.fold x=mirror L x := by
  change L.side x≤0 at h
  rcases h.lt_or_eq with h|h
  · simp [FoldLine.fold,mirror,not_le.mpr h]
  · simp [FoldLine.fold,mirror,h]

private theorem fold_image (L : FoldLine) (C : Set Plane) :
    L.fold '' C=(C ∩ keep L) ∪ (flip L) '' (C ∩ move L) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases h : 0≤L.side x
    · exact Or.inl (by simpa [FoldLine.fold,h] using (show x∈C∩keep L from ⟨hx,h⟩))
    · exact Or.inr ⟨x,⟨hx,le_of_lt (not_le.mp h)⟩,
        (fold_of_move L (le_of_lt (not_le.mp h))).symm⟩
  · rintro (⟨hc,hk⟩|⟨x,⟨hc,hm⟩,rfl⟩)
    · exact ⟨y,hc,if_pos hk⟩
    · exact ⟨x,hc,fold_of_move L hm⟩

/-- The full boundary of the folded envelope lies either on the physical
image of its old boundary or on the fold axis inside the old envelope. -/
theorem frontier_fold {C : Set Plane} (hC : IsClosed C) (L : FoldLine) {y : Plane}
    (hy : y∈frontier (L.fold '' C)) :
    (∃ x ∈ frontier C, L.fold x=y) ∨ (y∈C ∧ L.side y=0) := by
  rw [fold_image] at hy
  have hk : IsClosed (keep L) := isClosed_le continuous_const (cont_side L)
  have hm : IsClosed (move L) := isClosed_le (cont_side L) continuous_const
  rcases frontier_union_subset _ _ hy with pos|neg
  · rcases frontier_inter_subset _ _ pos.1 with old|cut
    · have wall : y∈keep L := hk.closure_eq ▸ old.2
      exact Or.inl ⟨y,old.1,if_pos wall⟩
    · have zero : (0:ℝ)=L.side y := frontier_le_subset_eq continuous_const (cont_side L) cut.2
      exact Or.inr ⟨hC.closure_eq ▸ cut.1,zero.symm⟩
  · have moved := neg.2
    rw [← (flip L).image_frontier] at moved
    obtain ⟨x,hx,rfl⟩ := moved
    rcases frontier_inter_subset _ _ hx with old|cut
    · exact Or.inl ⟨x,old.1,fold_of_move L (hm.closure_eq ▸ old.2)⟩
    · have zero : L.side x=0 := frontier_le_subset_eq (cont_side L) continuous_const cut.2
      have fixed : flip L x=x := by change mirror L x=x; simp [mirror,zero]
      apply Or.inr
      rw [fixed]
      exact ⟨hC.closure_eq ▸ cut.1,zero⟩

/-- Transport all three envelope properties through one genuine whole-stack fold. -/
theorem Envelope.advance {s G C} (env : Envelope s G C) (L : FoldLine) {I : Edge}
    (span : Spans L G I) : Envelope (s.step L) (Clip.next L G I) (L.fold '' C) where
  compact := by
    rw [fold_image]
    exact (env.compact.inter_right (isClosed_le continuous_const (cont_side L))).union
      ((env.compact.inter_right (isClosed_le (cont_side L) continuous_const)).image (flip L).continuous)
  paper p hp := ⟨s.pos p,env.paper p hp,rfl⟩
  boundary y hy := by
    rcases frontier_fold env.compact.isClosed L hy with ⟨x,hx,rfl⟩|⟨hc,hz⟩
    · exact Clip.fold_trace L G I (env.boundary x hx)
    · exact ⟨I,List.mem_cons_self,
        NetworkSections.network_section_subset env.compact G L env.boundary span hc hz⟩

end OpenMath.A359568.NetworkEnvelope

namespace OpenMath.A359568.NetworkEnvelope

open Set OMA.S_oeis_a359568

theorem fold_continuous (L : FoldLine) : Continuous L.fold := by
  have cs : Continuous L.side := by unfold FoldLine.side; fun_prop
  apply continuous_if_le continuous_const cs continuous_id.continuousOn
    (mirror_isometry L).continuous.continuousOn
  intro x h
  simp [mirror,← h]

theorem stack_continuous (ls : List FoldLine) (s : FoldState) (hs : Continuous s.pos) :
    Continuous (ls.foldl FoldState.step s).pos := by
  induction ls generalizing s with
  | nil => exact hs
  | cons L ls ih => exact ih (s.step L) ((fold_continuous L).comp hs)

/-- Compactness of the closed square supplies one strict positive bound for
both chart coordinates of the true open sheet after any given fold history. -/
theorem bounded_sheet_coords (ls : List FoldLine) {u v : Plane→ℝ} (hu : Continuous u)
    (hv : Continuous v) : ∃ M : ℝ, 0<M ∧ ∀ p∈sheet,
      |u ((ls.foldl FoldState.step FoldState.init).pos p)|≤M ∧
      |v ((ls.foldl FoldState.step FoldState.init).pos p)|≤M := by
  let K := (WithLp.toLp 2) '' Icc (0 : Fin 2 → ℝ) 1
  have kc : IsCompact K := isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
  have enclosed {p : Plane} (hp : p∈sheet) : p∈K := by
    exact ⟨WithLp.ofLp p,⟨fun i => (hp i).1.le,fun i => (hp i).2.le⟩,rfl⟩
  let f := (ls.foldl FoldState.step FoldState.init).pos
  have cf : Continuous f := stack_continuous ls FoldState.init continuous_id
  obtain ⟨A,hA⟩ := (kc.image (hu.comp cf)).isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := (kc.image (hv.comp cf)).isBounded.exists_norm_le
  refine ⟨max 1 (max A B),lt_of_lt_of_le zero_lt_one (le_max_left ..),fun p hp => ?_⟩
  constructor
  · exact (hA _ ⟨p,enclosed hp,rfl⟩).trans ((le_max_left ..).trans (le_max_right ..))
  · exact (hB _ ⟨p,enclosed hp,rfl⟩).trans ((le_max_right ..).trans (le_max_right ..))

end OpenMath.A359568.NetworkEnvelope

namespace OpenMath.A359568.Box

open OMA.S_oeis_a359568
open Piercing

def sides (a b c d : Plane) : Network := [(a,b),(b,c),(c,d),(d,a)]

theorem bounded_sides {a b c d : Plane} (mid : midpoint ℝ a c=midpoint ℝ b d) :
    bounded (sides a b c d) 2 := by
  intro T
  have nonalternating (ac : T.colour a=T.colour c) (bd : T.colour b=T.colour d) :
      T.colour a=T.colour b :=
    (T.between (midpoint_mem_segment a c) ac).symm.trans
      ((congrArg T.colour mid).trans (T.between (midpoint_mem_segment b d) bd))
  cases ha : T.colour a <;> cases hb : T.colour b <;>
    cases hc : T.colour c <;> cases hd : T.colour d <;>
    simp_all [sides,count,crossing]

private def chain (a : Plane) : List Plane → Network
  | [] => []
  | b::rest => (a,b)::chain b rest

private theorem chain_connected (a : Plane) (xs : List Plane) : Connected (chain a xs) := by
  have reachable (a : Plane) (xs : List Plane) (z : Plane) :
      Vertex (chain a xs) z → Path (chain a xs) a z := by
    induction xs generalizing a with
    | nil => rintro ⟨e,he,_⟩; simp [chain] at he
    | cons b xs ih =>
      let G := chain a (b::xs)
      have ab : Path G a b := Path.edge (List.mem_cons_self ..)
      rintro ⟨e,he,hz⟩
      rcases List.mem_cons.mp he with h | h
      · subst e
        rcases hz with rfl | rfl
        · exact .refl _
        · exact ab
      · exact ab.trans ((ih b ⟨e,h,hz⟩).mono (fun _ mem => List.mem_cons_of_mem _ mem))
  intro u v hu hv
  exact (reachable a xs u hu).symm.trans (reachable a xs v hv)

theorem connected_sides (a b c d : Plane) : Connected (sides a b c d) :=
  chain_connected a [b,c,d,a]

theorem bounded_cons {G : Network} {n : ℕ} (h : bounded G n) (e : Edge) :
    bounded (e::G) (n+1) := by
  intro T
  have le := h T
  simp only [count,List.countP_cons] at le ⊢
  split <;> omega

theorem connected_cons {G : Network} {a : Plane} (h : Connected G) (ha : Vertex G a)
    (x : Plane) : Connected ((a,x)::G) := by
  have reach (z : Plane) (hz : Vertex ((a,x)::G) z) : Path ((a,x)::G) a z := by
    obtain ⟨e,he,eq⟩ := hz
    rcases List.mem_cons.mp he with h' | old
    · subst e
      rcases eq with rfl | rfl
      · exact .refl _
      · exact .edge (List.mem_cons_self ..)
    · exact (h a z ha ⟨e,old,eq⟩).mono (fun _ mem => List.mem_cons_of_mem _ mem)
  exact fun u v hu hv => (reach u hu).symm.trans (reach v hv)

theorem bounded_sides_extra {a b c d : Plane} (x : Plane)
    (mid : midpoint ℝ a c=midpoint ℝ b d) : bounded ((a,x)::sides a b c d) 3 :=
  bounded_cons (bounded_sides mid) (a,x)

theorem connected_sides_extra (a b c d x : Plane) : Connected ((a,x)::sides a b c d) :=
  connected_cons (connected_sides a b c d) ⟨(a,b),by simp [sides],Or.inl rfl⟩ x

def splitSides (a b c d z : Plane) : Network := [(a,b),(b,c),(c,d),(d,z),(z,a)]

theorem bounded_splitSides {a b c d z : Plane} (mid : midpoint ℝ a c=midpoint ℝ b d)
    (hz : z ∈ segment ℝ d a) : bounded (splitSides a b c d z) 2 := by
  intro T
  have bound := bounded_sides mid T
  have split := cut_one T hz
  simp only [count,sides,splitSides,List.countP_cons,List.countP_nil] at bound ⊢
  omega

theorem connected_splitSides (a b c d z : Plane) : Connected (splitSides a b c d z) :=
  chain_connected a [b,c,d,z,a]

theorem bounded_splitSides_extra {a b c d z : Plane} (x : Plane)
    (mid : midpoint ℝ a c=midpoint ℝ b d) (hz : z∈segment ℝ d a) :
    bounded ((z,x)::splitSides a b c d z) 3 :=
  bounded_cons (bounded_splitSides mid hz) (z,x)

theorem connected_splitSides_extra (a b c d z x : Plane) :
    Connected ((z,x)::splitSides a b c d z) :=
  connected_cons (connected_splitSides a b c d z) ⟨(z,a),by simp [splitSides],Or.inl rfl⟩ x

end OpenMath.A359568.Box

namespace OpenMath.A359568.InitialSector

open MeasureTheory Set OMA.S_oeis_a359568

noncomputable section

def state (L H : FoldLine) : FoldState := (FoldState.init.step L).step H

def original (L : FoldLine) : Set Plane := {p | p ∈ sheet ∧ L.side p = 0}
def keep (L H : FoldLine) := original L ∩ {p | 0 < H.side (L.fold p)}
def move (L H : FoldLine) := original L ∩ {p | H.side (L.fold p) < 0}
def wall (L H : FoldLine) := original L ∩ {p | H.side (L.fold p) = 0}
def fresh (L H : FoldLine) := {p | p ∈ sheet ∧ H.side (L.fold p) = 0} \ original L

theorem labels (L H : FoldLine) :
    (state L H).folds = [keep L H, move L H, wall L H, fresh L H] := by
  simp [state, FoldState.step, FoldState.init, original, keep, move, wall, fresh]

def coeff (L H : FoldLine) : ℝ := 2 * inner ℝ L.v H.v / ‖H.v‖^2

/-- The two candidate supporting half-planes are nested on the kept side of the second fold. -/
theorem side_mirror (L H : FoldLine) (p : Plane) :
    L.side (mirror H p) = L.side p - coeff L H * H.side p := by
  unfold mirror FoldLine.side coeff
  rw [inner_sub_right, real_inner_smul_right]
  ring

theorem coeff_self (H : FoldLine) : coeff H H = 2 := by
  rw [coeff, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr H.v_ne]

theorem side_after (H : FoldLine) (p : Plane) : H.side (H.fold p) = |H.side p| := by
  by_cases h : 0 ≤ H.side p
  · rw [FoldLine.fold, if_pos h, abs_of_nonneg h]
  · rw [FoldLine.fold, if_neg h, abs_of_neg (lt_of_not_ge h)]
    change H.side (mirror H p) = _
    rw [side_mirror, coeff_self]
    ring

def u (L H : FoldLine) (p : Plane) : ℝ :=
  L.side p - min 0 (coeff L H) * H.side p

theorem nonnegative (L H : FoldLine) (p : Plane) :
    0 ≤ u L H ((state L H).pos p) ∧ 0 ≤ H.side ((state L H).pos p) := by
  let q := L.fold p
  have hq : 0 ≤ L.side q := by dsimp [q]; rw [side_after]; exact abs_nonneg _
  change 0 ≤ u L H (H.fold q) ∧ 0 ≤ H.side (H.fold q)
  constructor
  · unfold u
    by_cases h : 0 ≤ H.side q
    · rw [FoldLine.fold, if_pos h]
      exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (min_le_left _ _) h).trans hq)
    · have hn : H.side q ≤ 0 := (lt_of_not_ge h).le
      rw [FoldLine.fold, if_neg h]
      change 0 ≤ L.side (mirror H q) - min 0 (coeff L H) * H.side (mirror H q)
      rw [side_mirror, side_mirror H H, coeff_self]
      have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (min_le_right 0 (coeff L H))) hn
      nlinarith
  · rw [side_after]
    exact abs_nonneg _

private theorem fold_fixed {L : FoldLine} {p : Plane} (h : L.side p=0) : L.fold p = p := by
  rw [FoldLine.fold, if_pos (le_of_eq h.symm)]

/-- In the corrected first coordinate the kept part of the original crease has constant slope. -/
theorem keep_support (L H : FoldLine) {q : Plane}
    (hq : q ∈ (state L H).pos '' keep L H) :
    u L H q = -min 0 (coeff L H) * H.side q := by
  rcases hq with ⟨p,⟨⟨_,hp⟩,hs⟩,rfl⟩
  have fixed := fold_fixed hp
  change 0 < H.side (L.fold p) at hs
  rw [fixed] at hs
  change u L H (H.fold (L.fold p)) = -min 0 _ * H.side (H.fold (L.fold p))
  rw [fixed, FoldLine.fold, if_pos hs.le]
  simp [u,hp]

theorem move_support (L H : FoldLine) {q : Plane}
    (hq : q ∈ (state L H).pos '' move L H) :
    u L H q = (coeff L H - min 0 (coeff L H)) * H.side q := by
  rcases hq with ⟨p,⟨⟨_,hp⟩,hs⟩,rfl⟩
  have fixed := fold_fixed hp
  change H.side (L.fold p) < 0 at hs
  rw [fixed] at hs
  change u L H (H.fold (L.fold p)) = _ * H.side (H.fold (L.fold p))
  rw [fixed, FoldLine.fold, if_neg (not_le.mpr hs)]
  change u L H (mirror H p) = _ * H.side (mirror H p)
  rw [u, side_mirror, hp, side_mirror H H, coeff_self]
  ring

theorem fresh_support (L H : FoldLine) {q : Plane}
    (hq : q ∈ (state L H).pos '' fresh L H) : H.side q=0 := by
  rcases hq with ⟨p,⟨⟨_,hp⟩,_⟩,rfl⟩
  change H.side (H.fold (L.fold p))=0
  rw [side_after, hp, abs_zero]

theorem wall_support (L H : FoldLine) {p : Plane} (hp : p∈wall L H) :
    L.side p=0 ∧ H.side p=0 := by
  have h := hp.1.2
  exact ⟨h, by simpa [fold_fixed h] using hp.2⟩

end

end OpenMath.A359568.InitialSector

namespace OpenMath.A359568.InitialSector

open OMA.S_oeis_a359568

noncomputable section

structure Chart where
  u : Plane → ℝ
  v : Plane → ℝ
  o : Plane
  a : Plane
  b : Plane
  cu : Continuous u
  cv : Continuous v
  repr (p : Plane) : p = o + u p • a + v p • b

def Chart.place (C : Chart) (x y : ℝ) : Plane := C.o + x • C.a + y • C.b

theorem Chart.injective (C : Chart) {p q : Plane} (hu : C.u p=C.u q) (hv : C.v p=C.v q) :
    p=q := by
  calc
    p = C.place (C.u p) (C.v p) := C.repr p
    _ = C.place (C.u q) (C.v q) := by rw [hu,hv]
    _ = q := (C.repr q).symm

def determinant (v w : Plane) : ℝ := v 0*w 1-v 1*w 0
private def vec (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

private theorem inner_xy (v p : Plane) :
    inner ℝ v p = v 0*p 0+v 1*p 1 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

private def dualA (v w : Plane) : Plane :=
  vec (w 1/determinant v w) (-w 0/determinant v w)

private def dualB (v w : Plane) : Plane :=
  vec (-v 1/determinant v w) (v 0/determinant v w)

private theorem represent (v w : Plane) (hd : determinant v w≠0) (p : Plane) :
    p = inner ℝ v p • dualA v w + inner ℝ w p • dualB v w := by
  rw [inner_xy, inner_xy]
  ext i
  fin_cases i <;> simp [dualA,dualB,vec,PiLp.add_apply,PiLp.smul_apply] <;>
    field_simp [hd] <;> unfold determinant <;> ring

def rawChart (v w : Plane) (c d : ℝ) (hd : determinant v w≠0) : Chart where
  u p := inner ℝ v p - c
  v p := inner ℝ w p - d
  o := c • dualA v w + d • dualB v w
  a := dualA v w
  b := dualB v w
  cu := by fun_prop
  cv := by fun_prop
  repr p := by
    calc
      p = inner ℝ v p • dualA v w + inner ℝ w p • dualB v w := represent _ _ hd p
      _ = _ := by module

def Chart.shear (C : Chart) (m : ℝ) : Chart where
  u p := C.u p-m*C.v p
  v := C.v
  o := C.o
  a := C.a
  b := C.b+m•C.a
  cu := C.cu.sub (continuous_const.mul C.cv)
  cv := C.cv
  repr p := (C.repr p).trans (by module)

def Chart.shift (C : Chart) (h : ℝ) : Chart where
  u p := C.u p+h
  v := C.v
  o := C.o-h•C.a
  a := C.a
  b := C.b
  cu := C.cu.add continuous_const
  cv := C.cv
  repr p := (C.repr p).trans (by module)

def sectorChart (L H : FoldLine) (hd : determinant L.v H.v≠0) : Chart :=
  (rawChart L.v H.v L.c H.c hd).shear (min 0 (coeff L H))

@[simp] theorem sector_u (L H : FoldLine) (hd) (p : Plane) :
    (sectorChart L H hd).u p=u L H p := rfl

@[simp] theorem sector_v (L H : FoldLine) (hd) (p : Plane) :
    (sectorChart L H hd).v p=H.side p := rfl

theorem parallel_of_det (L H : FoldLine) (hd : determinant L.v H.v=0) :
    ∃ k : ℝ, H.v=k•L.v := by
  unfold determinant at hd
  by_cases h0 : L.v 0=0
  · have h1 : L.v 1≠0 := by
      intro h
      apply L.v_ne
      ext i
      fin_cases i <;> assumption
    have hz : H.v 0=0 := by
      rw [h0,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hd
      exact hd.resolve_left h1
    refine ⟨H.v 1/L.v 1,?_⟩
    ext i
    fin_cases i <;> simp [PiLp.smul_apply,hz,h0,h1]
  · refine ⟨H.v 0/L.v 0,?_⟩
    ext i
    fin_cases i
    · simp [PiLp.smul_apply,h0]
    · change H.v 1=H.v 0/L.v 0 * L.v 1
      field_simp [h0]
      linarith

def tangent (v : Plane) : Plane := vec (v 1) (-v 0)

theorem tangent_regular (H : FoldLine) : determinant (tangent H.v) H.v≠0 := by
  have ne : H.v 0 ≠ 0 ∨ H.v 1 ≠ 0 := by
    by_contra! hn
    apply H.v_ne
    ext i
    fin_cases i <;> simp_all
  simp only [determinant,tangent,vec,WithLp.ofLp_toLp,Matrix.cons_val_zero,
    Matrix.cons_val_one,neg_mul,sub_neg_eq_add]
  rcases ne with h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg (H.v 0),sq_nonneg (H.v 1)]

def tangentChart (H : FoldLine) : Chart := rawChart (tangent H.v) H.v 0 H.c (tangent_regular H)

@[simp] theorem tangent_v (H : FoldLine) (p : Plane) : (tangentChart H).v p=H.side p := rfl

end
end OpenMath.A359568.InitialSector

namespace OpenMath.A359568.InitialRectangle

open Set Piercing OMA.S_oeis_a359568

noncomputable def place (O A B : Plane) (x y : ℝ) : Plane := O+x • A+y • B

def window (u v : Plane → ℝ) (W V : ℝ) : Set Plane :=
  {p | u p ∈ Icc 0 W ∧ v p ∈ Icc 0 V}

noncomputable def sides (O A B : Plane) (W V : ℝ) : Network :=
  let f := place O A B
  [(f 0 0, f W 0), (f W 0, f W V), (f W V, f 0 V), (f 0 V, f 0 0)]

theorem place_segment (O A B : Plane) (a b c d t : ℝ) (ht : t∈Icc 0 1) :
    place O A B ((1-t)*a+t*c) ((1-t)*b+t*d) ∈
      segment ℝ (place O A B a b) (place O A B c d) := by
  refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,?_⟩
  dsimp [place]
  module

theorem horizontal (O A B : Plane) {W x : ℝ} (y : ℝ) (h : x∈Icc 0 W) :
    place O A B x y ∈ segment ℝ (place O A B 0 y) (place O A B W y) := by
  have mem : x∈segment ℝ (0:ℝ) W := by rw [segment_eq_Icc (h.1.trans h.2)]; exact h
  obtain ⟨a,b,ha,hb,hs,hx⟩ := mem
  change a*0+b*W=x at hx
  refine ⟨a,b,ha,hb,hs,?_⟩
  dsimp [place]
  rw [← hx,show a=1-b by linarith]
  module

theorem vertical (O A B : Plane) (x : ℝ) {V y : ℝ} (h : y∈Icc 0 V) :
    place O A B x y ∈ segment ℝ (place O A B x 0) (place O A B x V) := by
  have mem : y∈segment ℝ (0:ℝ) V := by rw [segment_eq_Icc (h.1.trans h.2)]; exact h
  obtain ⟨a,b,ha,hb,hs,hy⟩ := mem
  change a*0+b*V=y at hy
  refine ⟨a,b,ha,hb,hs,?_⟩
  dsimp [place]
  rw [← hy,show a=1-b by linarith]
  module

private theorem window_closed {u v : Plane→ℝ} (hu : Continuous u) (hv : Continuous v) (W V : ℝ) :
    IsClosed (window u v W V) :=
  (isClosed_Icc.preimage hu).inter (isClosed_Icc.preimage hv)

theorem window_compact (O A B : Plane) {u v : Plane→ℝ} (hu : Continuous u) (hv : Continuous v)
    (repr : ∀ p, p=place O A B (u p) (v p)) (W V : ℝ) : IsCompact (window u v W V) := by
  let f : ℝ×ℝ → Plane := fun q => place O A B q.1 q.2
  have cont : Continuous f := by dsimp [f,place]; fun_prop
  have compact : IsCompact (f '' (Icc 0 W ×ˢ Icc 0 V)) :=
    (isCompact_Icc.prod isCompact_Icc).image cont
  exact compact.of_isClosed_subset (window_closed hu hv W V) fun p hp =>
    ⟨(u p,v p),hp,(repr p).symm⟩

theorem window_boundary (O A B : Plane) {u v : Plane→ℝ} (hu : Continuous u) (hv : Continuous v)
    (repr : ∀ p, p=place O A B (u p) (v p)) (W V : ℝ)
    {p : Plane} (hp : p∈frontier (window u v W V)) :
    ∃ e∈sides O A B W V, p∈segment ℝ e.1 e.2 := by
  have closed := window_closed hu hv W V
  have inside : p ∈ window u v W V := closed.closure_eq ▸ hp.1
  obtain ⟨hx,hy⟩ := inside
  have edge : u p=0 ∨ u p=W ∨ v p=0 ∨ v p=V := by
    by_contra! h
    apply hp.2
    let insideOpen := u ⁻¹' Ioo 0 W ∩ v ⁻¹' Ioo 0 V
    have op : IsOpen insideOpen := (isOpen_Ioo.preimage hu).inter (isOpen_Ioo.preimage hv)
    apply interior_maximal (t:=insideOpen) (s:=window u v W V) _ op
    · exact ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm h.1),lt_of_le_of_ne hx.2 h.2.1⟩,
          ⟨lt_of_le_of_ne hy.1 (Ne.symm h.2.2.1),lt_of_le_of_ne hy.2 h.2.2.2⟩⟩
    · exact fun _ q => ⟨Ioo_subset_Icc_self q.1,Ioo_subset_Icc_self q.2⟩
  let f := place O A B
  rcases edge with l|r|b|t
  · refine ⟨(f 0 V,f 0 0),by simp [sides,f],?_⟩
    change p ∈ segment ℝ (f 0 V) (f 0 0)
    rw [segment_symm,repr p,l]
    exact vertical O A B 0 hy
  · refine ⟨(f W 0,f W V),by simp [sides,f],?_⟩
    change p ∈ segment ℝ (f W 0) (f W V)
    rw [repr p,r]
    exact vertical O A B W hy
  · refine ⟨(f 0 0,f W 0),by simp [sides,f],?_⟩
    change p ∈ segment ℝ (f 0 0) (f W 0)
    rw [repr p,b]
    exact horizontal O A B 0 hx
  · refine ⟨(f W V,f 0 V),by simp [sides,f],?_⟩
    change p ∈ segment ℝ (f W V) (f 0 V)
    rw [segment_symm,repr p,t]
    exact horizontal O A B V hx

end OpenMath.A359568.InitialRectangle

namespace OpenMath.A359568.InitialSector
open Set OMA.S_oeis_a359568

theorem Chart.mid_rect (C : Chart) (W V : ℝ) :
    midpoint ℝ (C.place 0 0) (C.place W V)=midpoint ℝ (C.place W 0) (C.place 0 V) := by
  simp only [midpoint_eq_smul_add,Chart.place,zero_smul,add_zero]
  congr 1
  abel

theorem Chart.element_ray (C : Chart) (q : Plane) (k M : ℝ) (hM : 0<M)
    (hv : 0≤C.v q ∧ C.v q≤M) (hu : C.u q=k*C.v q) :
    q∈segment ℝ (C.place 0 0) (C.place (k*M) M) := by
  let t := C.v q / M
  have ht : t∈Icc 0 1 := ⟨div_nonneg hv.1 hM.le,(div_le_one hM).mpr hv.2⟩
  have h := InitialRectangle.place_segment C.o C.a C.b 0 0 (k*M) M t ht
  have tx : (1-t)*0+t*(k*M)=C.u q := by dsimp [t]; rw [hu]; field_simp; ring
  have ty : (1-t)*0+t*M=C.v q := by dsimp [t]; field_simp; ring
  rw [tx,ty] at h
  rw [C.repr q]
  exact h

theorem Chart.element_left (C : Chart) (q : Plane) (V : ℝ)
    (hu : C.u q=0) (hv : C.v q∈Icc 0 V) :
    q∈segment ℝ (C.place 0 V) (C.place 0 0) := by
  rw [segment_symm]
  rw [C.repr q,hu]
  exact InitialRectangle.vertical C.o C.a C.b 0 hv

theorem Chart.element_horizontal (C : Chart) (q : Plane) (W y : ℝ)
    (hv : C.v q=y) (hu : C.u q∈Icc 0 W) :
    q∈segment ℝ (C.place 0 y) (C.place W y) := by
  rw [C.repr q,hv]
  exact InitialRectangle.horizontal C.o C.a C.b y hu

end OpenMath.A359568.InitialSector

namespace OpenMath.A359568.InitialNonparallel

open MeasureTheory Set OMA.S_oeis_a359568 InitialSector Piercing

noncomputable section

/-- Two independent axes meet in at most one material point. -/
private theorem wall_null (L H : FoldLine) (hd : determinant L.v H.v ≠ 0) :
    μH[1] (wall L H) = 0 := by
  have singleton : (wall L H).Subsingleton := by
    intro p hp q hq
    obtain ⟨lp,hp⟩ := wall_support L H hp
    obtain ⟨lq,hq⟩ := wall_support L H hq
    apply (sectorChart L H hd).injective
    · simp [u,lp,hp,lq,hq]
    · simp [hp,hq]
  let _ := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0:ℝ)<1)
  exact singleton.countable.measure_zero _

private def hist (L H : FoldLine) (i : Fin 4) :=
  [keep L H,move L H,wall L H,fresh L H].get i

private def index (L H : FoldLine) (i : Fin (state L H).folds.length) : Fin 4 :=
  Fin.cast (by rw [labels]; rfl) i

private theorem get_congr {α : Type*} {xs ys : List α} (h : xs=ys) (i : Fin xs.length) :
    xs.get i = ys.get (Fin.cast (congrArg List.length h) i) := by subst ys; rfl

private theorem read_hist (L H : FoldLine) (i : Fin (state L H).folds.length) :
    (state L H).folds.get i = hist L H (index L H i) := get_congr (labels L H) i

private theorem on_three_edges (L H : FoldLine) (hd : determinant L.v H.v ≠ 0)
    (G : Network) (a b c : Fin G.length) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ka : (state L H).pos '' keep L H ⊆ segment ℝ (G.get a).1 (G.get a).2)
    (mb : (state L H).pos '' move L H ⊆ segment ℝ (G.get b).1 (G.get b).2)
    (fc : (state L H).pos '' fresh L H ⊆ segment ℝ (G.get c).1 (G.get c).2) :
    Nonempty (Marked.Carried (state L H) G) := by
  classical
  let pick (i : Fin 4) := if i=0 then a else if i=1 then b else c
  have free (i : Marked.Positive (state L H)) : index L H i.val ≠ 2 := by
    intro hi
    have h := i.property
    rw [read_hist,hi] at h
    change 0 < μH[1] (wall L H) at h
    simp [wall_null L H hd] at h
  have unique {i j : Fin 4} (hi : i≠2) (hj : j≠2) (h : pick i=pick j) : i=j := by
    fin_cases i <;> fin_cases j <;> simp_all [pick,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
  refine ⟨⟨⟨fun i => pick (index L H i.val),?_⟩,?_⟩⟩
  · intro i j h
    exact Subtype.ext (Fin.ext (congrArg Fin.val (unique (free i) (free j) h)))
  · intro i
    have nz := free i
    change (state L H).pos '' (state L H).folds.get i.val ⊆
      segment ℝ (G.get (pick (index L H i.val))).1 (G.get (pick (index L H i.val))).2
    rw [read_hist]
    generalize he : index L H i.val = t at *
    fin_cases t
    · exact ka
    · exact mb
    · exact (nz rfl).elim
    · exact fc

/-- Match the three surviving history slots to the two first-crease rays
and the horizontal second crease. The sign decides which ray was reflected. -/
theorem carried (L H : FoldLine) (hd : determinant L.v H.v ≠ 0) (G : Network)
    (iv ii ih : Fin G.length) (hvi : iv≠ii) (hvh : iv≠ih) (hih : ii≠ih)
    (vertical : ∀ p∈sheet, u L H ((state L H).pos p)=0 →
      (state L H).pos p ∈ segment ℝ (G.get iv).1 (G.get iv).2)
    (innerEdge : ∀ p∈sheet, u L H ((state L H).pos p) = |coeff L H| * H.side ((state L H).pos p) →
      (state L H).pos p ∈ segment ℝ (G.get ii).1 (G.get ii).2)
    (horizontal : ∀ p∈sheet, H.side ((state L H).pos p)=0 →
      (state L H).pos p ∈ segment ℝ (G.get ih).1 (G.get ih).2) :
    Nonempty (Marked.Carried (state L H) G) := by
  have fresh_on : (state L H).pos '' fresh L H ⊆ segment ℝ (G.get ih).1 (G.get ih).2 := by
    rintro _ ⟨p,hp,rfl⟩
    exact horizontal p hp.1.1 (fresh_support L H ⟨p,hp,rfl⟩)
  by_cases sign : 0 ≤ coeff L H
  · apply on_three_edges L H hd G iv ii ih hvi hvh hih _ _ fresh_on
    · rintro _ ⟨p,hp,rfl⟩
      apply vertical p hp.1.1
      simpa [min_eq_left sign] using (keep_support L H ⟨p,hp,rfl⟩)
    · rintro _ ⟨p,hp,rfl⟩
      apply innerEdge p hp.1.1
      simpa [min_eq_left sign,abs_of_nonneg sign] using (move_support L H ⟨p,hp,rfl⟩)
  · have neg := (lt_of_not_ge sign).le
    apply on_three_edges L H hd G ii iv ih hvi.symm hih hvh _ _ fresh_on
    · rintro _ ⟨p,hp,rfl⟩
      apply innerEdge p hp.1.1
      simpa [min_eq_right neg,abs_of_nonpos neg] using (keep_support L H ⟨p,hp,rfl⟩)
    · rintro _ ⟨p,hp,rfl⟩
      apply vertical p hp.1.1
      simpa [min_eq_right neg] using (move_support L H ⟨p,hp,rfl⟩)

end
end OpenMath.A359568.InitialNonparallel

namespace OpenMath.A359568.Marked

open MeasureTheory Set OMA.S_oeis_a359568 Piercing MarkedClip

abbrev children (s : FoldState) (L : FoldLine) (P : Set Plane) : List (Set Plane) :=
  [P ∩ {x | 0<L.side (s.pos x)}, P ∩ {x | L.side (s.pos x)<0},
    P ∩ {x | L.side (s.pos x)=0}]

def birth (s : FoldState) (L : FoldLine) : Set Plane :=
  {x | x∈sheet ∧ L.side (s.pos x)=0} \ ⋃ P ∈ s.folds, P

abbrev PosChild (s : FoldState) (L : FoldLine) (P : Set Plane) :=
  {i : Fin (children s L P).length // 0<μH[1] ((children s L P).get i)}

abbrev Output (L : FoldLine) (e : Edge) :=
  Fin (Clip.one L e).1.length ⊕ Fin (Clip.one L e).2.length

noncomputable def outputEdge (L : FoldLine) (e : Edge) : Output L e → Edge
  | .inl i => (Clip.one L e).1.get i
  | .inr i => let f := (Clip.one L e).2.get i; (mirror L f.1,mirror L f.2)

private theorem nonempty_of_live {P : Set Plane} (pos : 0<μH[1] P) : P.Nonempty := by
  by_contra! empty
  simp [empty] at pos

theorem child_parent_live (s : FoldState) (L : FoldLine) (P : Set Plane) (i : PosChild s L P) :
    0 < μH[1] P := by
  apply i.property.trans_le
  apply measure_mono
  have options : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases options i.val with h|h|h <;> rw [h] <;> exact inter_subset_left

/-- Positive original-paper length on the axis forces the entire carrying
segment to lie on that axis. -/
private theorem axis_edge (ls : List FoldLine) (L : FoldLine) {e : Edge} {P : Set Plane}
    (sub : (ls.foldl FoldState.step FoldState.init).pos '' P ⊆ segment ℝ e.1 e.2)
    (hc : 0<μH[1] ((children (ls.foldl FoldState.step FoldState.init) L P).get (2:Fin 3))) :
    L.side e.1=0 ∧ L.side e.2=0 := by
  let s := ls.foldl FoldState.step FoldState.init
  let C := P ∩ {x | L.side (s.pos x)=0}
  change 0<μH[1] C at hc
  have cover : s.pos '' C ⊆ segment ℝ e.1 e.2 ∩ {x | L.side x=0} := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨sub ⟨x,hx.1,rfl⟩,hx.2⟩
  have straight : HistoryCount.Straight (segment ℝ e.1 e.2) := by
    refine ⟨e.1,e.2-e.1,?_⟩
    intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨t,_,v⟩ := hx
    exact ⟨t,v.symm⟩
  rcases HistoryCount.axis_dichotomy straight L with ⟨c,same⟩|single
  · obtain ⟨x,hx⟩ := nonempty_of_live hc
    have cz := (same _ (sub ⟨x,hx.1,rfl⟩)).symm.trans hx.2
    exact ⟨(same _ (left_mem_segment ..)).trans cz,(same _ (right_mem_segment ..)).trans cz⟩
  · let _ := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0:ℝ)<1)
    have hz : μH[1] (s.pos '' C)=0 := (single.anti cover).countable.measure_zero _
    exact False.elim ((ne_of_gt ((stack_image_pos ls C).mpr hc)) hz)

private theorem keep_slot (s : FoldState) (L : FoldLine) {e : Edge} {P : Set Plane}
    (sub : s.pos '' P ⊆ segment ℝ e.1 e.2) (pos : 0<μH[1] ((children s L P).get (0:Fin 3))) :
    ∃ j : Fin (Clip.one L e).1.length, (s.step L).pos '' (children s L P).get (0:Fin 3) ⊆
      segment ℝ ((Clip.one L e).1.get j).1 ((Clip.one L e).1.get j).2 := by
  obtain ⟨x,hx⟩ := nonempty_of_live pos
  obtain ⟨f,hf,_⟩ := keep_point L e (sub ⟨x,hx.1,rfl⟩) hx.2
  obtain ⟨j,rfl⟩ := List.get_of_mem hf
  refine ⟨j,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨g,hg,sg⟩ := keep_point L e (sub ⟨y,hy.1,rfl⟩) hy.2
  have eq := one_keep_subsingleton L e hf hg
  change (if 0 ≤ L.side (s.pos y) then s.pos y else _) ∈ _
  rw [if_pos (le_of_lt hy.2),eq]
  exact sg

private theorem move_slot (s : FoldState) (L : FoldLine) {e : Edge} {P : Set Plane}
    (sub : s.pos '' P ⊆ segment ℝ e.1 e.2) (pos : 0<μH[1] ((children s L P).get (1:Fin 3))) :
    ∃ j : Fin (Clip.one L e).2.length, (s.step L).pos '' (children s L P).get (1:Fin 3) ⊆
      segment ℝ (mirror L ((Clip.one L e).2.get j).1) (mirror L ((Clip.one L e).2.get j).2) := by
  obtain ⟨x,hx⟩ := nonempty_of_live pos
  obtain ⟨f,hf,_⟩ := move_point L e (sub ⟨x,hx.1,rfl⟩) hx.2
  obtain ⟨j,rfl⟩ := List.get_of_mem hf
  refine ⟨j,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨g,hg,sg⟩ := move_point L e (sub ⟨y,hy.1,rfl⟩) hy.2
  have eq := one_move_subsingleton L e hf hg
  change (if 0 ≤ L.side (s.pos y) then s.pos y else mirror L (s.pos y)) ∈ _
  rw [if_neg (not_le_of_gt hy.2),eq]
  exact mirror_mem_segment L sg

private theorem axis_slot (ls : List FoldLine) (L : FoldLine) {e : Edge} {P : Set Plane}
    (sub : (ls.foldl FoldState.step FoldState.init).pos '' P ⊆ segment ℝ e.1 e.2)
    (pos : 0<μH[1] ((children (ls.foldl FoldState.step FoldState.init) L P).get (2:Fin 3))) :
    ∃ j : Fin (Clip.one L e).1.length,
      ((ls.foldl FoldState.step FoldState.init).step L).pos ''
        (children (ls.foldl FoldState.step FoldState.init) L P).get (2:Fin 3) ⊆
      segment ℝ ((Clip.one L e).1.get j).1 ((Clip.one L e).1.get j).2 := by
  have he := axis_edge ls L sub pos
  have whole : (Clip.one L e).1=[e] := by simp [Clip.one,he.1,he.2]
  obtain ⟨j,ej⟩ := List.get_of_mem (show e ∈ (Clip.one L e).1 by simp [whole])
  refine ⟨j,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  let s := ls.foldl FoldState.step FoldState.init
  change (if 0 ≤ L.side (s.pos x) then s.pos x else _) ∈ _
  have zero : L.side (s.pos x)=0 := hx.2
  rw [if_pos zero.ge,ej]
  exact sub ⟨x,hx.1,rfl⟩

private theorem choose_route (ls : List FoldLine) (L : FoldLine) {e : Edge} {P : Set Plane}
    (sub : (ls.foldl FoldState.step FoldState.init).pos '' P ⊆ segment ℝ e.1 e.2)
    (i : PosChild (ls.foldl FoldState.step FoldState.init) L P) :
    ∃ o : Output L e, ((∃ j, o=Sum.inr j) ↔ i.val=(1:Fin 3)) ∧
      ((ls.foldl FoldState.step FoldState.init).step L).pos ''
        (children (ls.foldl FoldState.step FoldState.init) L P).get i.val ⊆
      segment ℝ (outputEdge L e o).1 (outputEdge L e o).2 := by
  let s := ls.foldl FoldState.step FoldState.init
  have options : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  have live := i.property
  rcases options i.val with h|h|h
  · rw [h] at live ⊢
    obtain ⟨k,hk⟩ := keep_slot s L sub live
    exact ⟨.inl k,by simp, hk⟩
  · rw [h] at live ⊢
    obtain ⟨k,hk⟩ := move_slot s L sub live
    exact ⟨.inr k,by simp, hk⟩
  · rw [h] at live ⊢
    obtain ⟨k,hk⟩ := axis_slot ls L sub live
    exact ⟨.inl k,by simp, hk⟩

private theorem remaining_child_unique (ls : List FoldLine) (L : FoldLine)
    {e : Edge} {P : Set Plane}
    (sub : (ls.foldl FoldState.step FoldState.init).pos '' P ⊆ segment ℝ e.1 e.2)
    (i j : PosChild (ls.foldl FoldState.step FoldState.init) L P)
    (same : (i.val=(1:Fin 3)) ↔ (j.val=(1:Fin 3))) : i=j := by
  let s := ls.foldl FoldState.step FoldState.init
  have exclusive : 0<μH[1] ((children s L P).get (0:Fin 3)) →
      0<μH[1] ((children s L P).get (2:Fin 3)) → False := by
    intro pp pa
    have axis := axis_edge ls L sub pa
    obtain ⟨x,hx⟩ := nonempty_of_live pp
    have both : (lineTest L).colour e.1 = (lineTest L).colour e.2 := by
      simp [lineTest,axis.1,axis.2]
    have contradiction := (lineTest L).between (sub ⟨x,hx.1,rfl⟩) both
    change decide (0<L.side (s.pos x)) = decide (0<L.side e.1) at contradiction
    simp [show 0<L.side (s.pos x) from hx.2,axis.1] at contradiction
  have options : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  have pi := i.property
  have pj := j.property
  apply Subtype.ext
  rcases options i.val with h|h|h <;> rcases options j.val with k|k|k <;>
    rw [h] at pi same ⊢ <;> rw [k] at pj same ⊢
  all_goals first | rfl | exact False.elim (exclusive pi pj) | exact False.elim (exclusive pj pi) | norm_num at same
  all_goals first | exact same | exact same.symm

/-- The genuine children of one positive label choose distinct portions of
its unique input segment, with all of each child's actual image on that part. -/
noncomputable def childSlots (ls : List FoldLine) (L : FoldLine) {e : Edge} {P : Set Plane}
    (sub : (ls.foldl FoldState.step FoldState.init).pos '' P ⊆ segment ℝ e.1 e.2) :
    PosChild (ls.foldl FoldState.step FoldState.init) L P ↪ Output L e where
  toFun i := (choose_route ls L sub i).choose
  inj' := by
    intro i j h
    apply remaining_child_unique ls L sub
    rw [← (choose_route ls L sub i).choose_spec.1,← (choose_route ls L sub j).choose_spec.1]
    exact Iff.of_eq (congrArg (fun o : Output L e => ∃ k, o=Sum.inr k) h)

theorem childSlots_cover (ls : List FoldLine) (L : FoldLine) {e : Edge} {P : Set Plane}
    (sub : (ls.foldl FoldState.step FoldState.init).pos '' P ⊆ segment ℝ e.1 e.2)
    (i : PosChild (ls.foldl FoldState.step FoldState.init) L P) :
    ((ls.foldl FoldState.step FoldState.init).step L).pos ''
      (children (ls.foldl FoldState.step FoldState.init) L P).get i.val ⊆
    segment ℝ (outputEdge L e (childSlots ls L sub i)).1 (outputEdge L e (childSlots ls L sub i)).2 :=
  (choose_route ls L sub i).choose_spec.2

end OpenMath.A359568.Marked

namespace OpenMath.A359568.Marked

variable {α β : Type*}

/-- Identify the positions in an appended list with those in its two pieces. -/
def appendSlot (xs ys : List α) : Fin xs.length ⊕ Fin ys.length ≃ Fin (xs ++ ys).length :=
  finSumFinEquiv.trans (finCongr (List.length_append ..).symm)

@[simp] theorem appendSlot_left_get (xs ys : List α) (i : Fin xs.length) :
    (xs ++ ys).get (appendSlot xs ys (.inl i)) = xs.get i := by
  change (xs ++ ys)[i.val] = xs[i.val]
  exact List.getElem_append_left i.isLt

@[simp] theorem appendSlot_right_get (xs ys : List α) (i : Fin ys.length) :
    (xs ++ ys).get (appendSlot xs ys (.inr i)) = ys.get i := by
  change (xs ++ ys)[xs.length+i.val] = ys[i.val]
  rw [List.getElem_append_right (by omega)]
  simp

private def splitCons (x : α) (xs : List α) (f : α → List β) :
    (Σ i : Fin (x::xs).length, Fin (f ((x::xs).get i)).length) ≃
      Fin (f x).length ⊕ (Σ i : Fin xs.length, Fin (f (xs.get i)).length) where
  toFun u := Fin.cases (fun j => Sum.inl j) (fun i j => Sum.inr ⟨i,j⟩) u.1 u.2
  invFun := Sum.elim (fun j => ⟨0,j⟩) (fun u => ⟨u.1.succ,u.2⟩)
  left_inv := by
    rintro ⟨i,j⟩
    revert j
    refine Fin.cases ?_ ?_ i
    · intro j; rfl
    · intro i j; rfl
  right_inv := by rintro (j | ⟨i,j⟩) <;> rfl

/-- A slot in the expanded list remembers the outer position and the position
in that particular fiber, including when different fibers contain equal values. -/
def flatSlot (xs : List α) (f : α → List β) :
    (Σ i : Fin xs.length, Fin (f (xs.get i)).length) ≃ Fin (xs.flatMap f).length :=
  match xs with
  | [] =>
    { toFun := fun u => Fin.elim0 u.1
      invFun := Fin.elim0
      left_inv := fun u => Fin.elim0 u.1
      right_inv := fun i => Fin.elim0 i }
  | x::tail =>
    (splitCons x tail f).trans
      ((Equiv.sumCongr (Equiv.refl _) (flatSlot tail f)).trans
        (appendSlot (f x) (tail.flatMap f)))

@[simp] theorem flatSlot_get (xs : List α) (f : α → List β) (i : Fin xs.length)
    (j : Fin (f (xs.get i)).length) :
    (xs.flatMap f).get (flatSlot xs f ⟨i,j⟩) = (f (xs.get i)).get j := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    revert j
    refine Fin.cases ?_ ?_ i
    · intro j
      exact appendSlot_left_get (f x) (xs.flatMap f) j
    · intro k j
      exact (appendSlot_right_get (f x) (xs.flatMap f) (flatSlot xs f ⟨k,j⟩)).trans (ih k j)

theorem flatSlot_get_pair (xs : List α) (f : α → List β)
    (u : Σ i : Fin xs.length, Fin (f (xs.get i)).length) :
    (xs.flatMap f).get (flatSlot xs f u) = (f (xs.get u.1)).get u.2 :=
  flatSlot_get xs f u.1 u.2

end OpenMath.A359568.Marked

namespace OpenMath.A359568.Marked
open MeasureTheory Set OMA.S_oeis_a359568

abbrev RawKey (s : FoldState) (L : FoldLine) :=
  (Σ i : Fin s.folds.length, Fin (children s L (s.folds.get i)).length) ⊕ Fin 1

abbrev SourceKey (s : FoldState) (L : FoldLine) :=
  Unit ⊕ (Σ i : Positive s, PosChild s L (s.folds.get i.val))

def keySet (s : FoldState) (L : FoldLine) : RawKey s L → Set Plane
  | .inl ⟨i,j⟩ => (children s L (s.folds.get i)).get j
  | .inr _ => birth s L

def historySlot (s : FoldState) (L : FoldLine) : RawKey s L ≃ Fin (s.step L).folds.length :=
  (Equiv.sumCongr (flatSlot s.folds (children s L)) (Equiv.refl _)).trans
    (appendSlot (s.folds.flatMap (children s L)) [birth s L])

theorem historySlot_get (s : FoldState) (L : FoldLine) (z : RawKey s L) :
    (s.step L).folds.get (historySlot s L z) = keySet s L z := by
  cases z with
  | inl u =>
    change (_ ++ [birth s L]).get (appendSlot _ _ (.inl _)) = _
    rw [appendSlot_left_get, flatSlot_get_pair]
    rfl
  | inr j =>
    change (_ ++ [birth s L]).get (appendSlot _ _ (.inr j)) = _
    rw [appendSlot_right_get]
    have eq : j=0 := Subsingleton.elim _ _
    subst j
    rfl

def rawOrigin (s : FoldState) (L : FoldLine) : SourceKey s L → RawKey s L
  | .inl _ => .inr 0
  | .inr ⟨i,j⟩ => .inl ⟨i.val,j.val⟩

noncomputable def sourceOf (s : FoldState) (L : FoldLine) (z : RawKey s L)
    (h : 0<μH[1] (keySet s L z)) : SourceKey s L :=
  match z with
  | .inl ⟨i,j⟩ =>
    let k : PosChild s L (s.folds.get i) := ⟨j,h⟩
    .inr ⟨⟨i,child_parent_live s L _ k⟩,k⟩
  | .inr _ => .inl ()

theorem raw_sourceOf (s : FoldState) (L : FoldLine) (z : RawKey s L)
    (h : 0<μH[1] (keySet s L z)) : rawOrigin s L (sourceOf s L z h) = z := by
  rcases z with ⟨i,j⟩|k
  · rfl
  · exact congrArg Sum.inr (Subsingleton.elim _ _)

noncomputable def locate (s : FoldState) (L : FoldLine) :
    Positive (s.step L) ↪ SourceKey s L where
  toFun i := sourceOf s L ((historySlot s L).symm i.val) (by
    rw [← historySlot_get,Equiv.apply_symm_apply]; exact i.property)
  inj' := by
    intro i j eq
    have back := congrArg (rawOrigin s L) eq
    dsimp only at back
    simp only [raw_sourceOf] at back
    exact Subtype.ext ((historySlot s L).symm.injective back)

theorem locate_get (s : FoldState) (L : FoldLine) (i : Positive (s.step L)) :
    (s.step L).folds.get i.val = keySet s L (rawOrigin s L (locate s L i)) := by
  change _ = keySet s L (rawOrigin s L (sourceOf s L _ _))
  rw [raw_sourceOf,←historySlot_get,Equiv.apply_symm_apply]

end OpenMath.A359568.Marked

namespace OpenMath.A359568.Marked

open OMA.S_oeis_a359568 Piercing

abbrev Route (L : FoldLine) (G : Network) :=
  Σ i : Fin G.length, Fin (Clip.one L (G.get i)).1.length ⊕ Fin (Clip.one L (G.get i)).2.length

private def consSlot {α : Type*} (x : α) (xs : List α) :
    Unit ⊕ Fin xs.length ≃ Fin (x::xs).length where
  toFun := Sum.elim (fun _=>0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩ | i) <;> rfl
  right_inv := fun i => Fin.cases rfl (fun _ =>rfl) i

private def mappedSlot (f : Plane → Plane) (G : Network) :
    Fin G.length ≃ Fin (mapEdges f G).length :=
  finCongr (by simp [mapEdges])

private theorem mapped_get (f : Plane → Plane) (G : Network) (i : Fin G.length) :
    (mapEdges f G).get (mappedSlot f G i) = (f (G.get i).1,f (G.get i).2) := by
  simp [mapEdges,mappedSlot,finCongr,List.get_eq_getElem]
  constructor <;> rfl

private noncomputable def routedOld (L : FoldLine) (G : Network) :
    Route L G ≃ Fin ((Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2).length :=
  (Equiv.sigmaSumDistrib
    (fun i : Fin G.length => Fin (Clip.one L (G.get i)).1.length)
    (fun i : Fin G.length => Fin (Clip.one L (G.get i)).2.length)).trans
      ((Equiv.sumCongr (flatSlot G fun e => (Clip.one L e).1)
        ((flatSlot G fun e => (Clip.one L e).2).trans (mappedSlot (mirror L) (Clip.parts L G).2))).trans
          (appendSlot (Clip.parts L G).1 (mapEdges (mirror L) (Clip.parts L G).2)))

/-- Preserve each old position and the identity of each of its two optional
pieces while inserting the newly born edge at the front. -/
noncomputable def routing (L : FoldLine) (G : Network) (born : Edge) :
    Unit ⊕ Route L G ≃ Fin (born :: (Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2).length :=
  (Equiv.sumCongr (Equiv.refl _) (routedOld L G)).trans
    (consSlot born ((Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2))

@[simp] theorem routing_born_get (L : FoldLine) (G : Network) (born : Edge) :
    (born :: (Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2).get
      (routing L G born (.inl ())) = born := rfl

@[simp] theorem routing_keep_get (L : FoldLine) (G : Network) (born : Edge) (i : Fin G.length)
    (j : Fin (Clip.one L (G.get i)).1.length) :
    (born :: (Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2).get
      (routing L G born (.inr ⟨i,.inl j⟩)) = (Clip.one L (G.get i)).1.get j := by
  exact (appendSlot_left_get (Clip.parts L G).1 (mapEdges (mirror L) (Clip.parts L G).2)
    (flatSlot G (fun e => (Clip.one L e).1) ⟨i,j⟩)).trans
      (flatSlot_get G (fun e => (Clip.one L e).1) i j)

@[simp] theorem routing_move_get (L : FoldLine) (G : Network) (born : Edge) (i : Fin G.length)
    (j : Fin (Clip.one L (G.get i)).2.length) :
    let e := (Clip.one L (G.get i)).2.get j
    (born :: (Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2).get
      (routing L G born (.inr ⟨i,.inr j⟩)) = (mirror L e.1,mirror L e.2) := by
  let u := flatSlot G (fun e => (Clip.one L e).2) ⟨i,j⟩
  have child : (Clip.parts L G).2.get u = (Clip.one L (G.get i)).2.get j :=
    flatSlot_get G (fun e => (Clip.one L e).2) i j
  exact (appendSlot_right_get (Clip.parts L G).1 (mapEdges (mirror L) (Clip.parts L G).2)
    (mappedSlot (mirror L) _ u)).trans ((mapped_get (mirror L) _ u).trans
      (congrArg (fun e : Edge => (mirror L e.1,mirror L e.2)) child))

end OpenMath.A359568.Marked

namespace OpenMath.A359568.Marked

open MeasureTheory Set OMA.S_oeis_a359568 Piercing

private noncomputable def sendChildren (ls : List FoldLine) (L : FoldLine) (G : Network)
    (car : Carried (ls.foldl FoldState.step FoldState.init) G) :
    SourceKey (ls.foldl FoldState.step FoldState.init) L ↪ Unit ⊕ Route L G :=
  Function.Embedding.sumMap (Function.Embedding.refl _) (Function.Embedding.sigmaMap
    car.slot (fun i => childSlots ls L (car.inside i)))

private theorem routed_edge (L : FoldLine) (G : Network) (I : Edge) (i : Fin G.length)
    (o : Output L (G.get i)) :
    (I :: (Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2).get
      (routing L G I (.inr ⟨i,o⟩)) = outputEdge L (G.get i) o := by
  cases o with
  | inl j => exact routing_keep_get L G I i j
  | inr j => exact routing_move_get L G I i j

/-- Transport the injective assignment of all positive histories through the
original fold. The supplied section contains every point of the physical
paper meeting the new axis, even across gaps in the new crease. -/
noncomputable def Carried.step (ls : List FoldLine) (L : FoldLine) (G : Network) (I : Edge)
    (car : Carried (ls.foldl FoldState.step FoldState.init) G)
    (cover : ∀ p ∈ sheet, L.side ((ls.foldl FoldState.step FoldState.init).pos p)=0 →
      (ls.foldl FoldState.step FoldState.init).pos p∈segment ℝ I.1 I.2) :
    Carried ((ls.foldl FoldState.step FoldState.init).step L)
      (I :: (Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2) := by
  let s := ls.foldl FoldState.step FoldState.init
  refine ⟨((locate s L).trans (sendChildren ls L G car)).trans (routing L G I).toEmbedding,?_⟩
  intro i
  change (s.step L).pos '' (s.step L).folds.get i.val ⊆
    segment ℝ ((I :: (Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2).get
      (routing L G I (sendChildren ls L G car (locate s L i)))).1
      ((I :: (Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2).get
      (routing L G I (sendChildren ls L G car (locate s L i)))).2
  rw [locate_get]
  rcases hx : locate s L i with ⟨⟩|⟨j,k⟩
  · change (s.step L).pos '' birth s L ⊆ segment ℝ I.1 I.2
    rintro _ ⟨p,hp,rfl⟩
    have onAxis : L.side (s.pos p)=0 := hp.1.2
    change (if 0≤L.side (s.pos p) then s.pos p else _) ∈ _
    rw [if_pos onAxis.ge]
    exact cover p hp.1.1 onAxis
  · change (s.step L).pos '' (children s L (s.folds.get j.val)).get k.val ⊆
      segment ℝ ((I :: (Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2).get
        (routing L G I (.inr ⟨car.slot j, childSlots ls L (car.inside j) k⟩))).1
        ((I :: (Clip.parts L G).1 ++ mapEdges (mirror L) (Clip.parts L G).2).get
        (routing L G I (.inr ⟨car.slot j, childSlots ls L (car.inside j) k⟩))).2
    rw [routed_edge]
    exact childSlots_cover ls L (car.inside j) k

end OpenMath.A359568.Marked

namespace OpenMath.A359568.NetworkInduction

open Set OMA.S_oeis_a359568 Piercing NetworkEnvelope

/-- At a fixed time the network contains both the boundary of a compact
paper enclosure and one marked carrier for every positive history. -/
def Model (s : FoldState) (m : ℕ) : Prop :=
  ∃ (C : Set Plane) (G : Network), Envelope s G C ∧ Connected G ∧
    (∃ z, Vertex G z) ∧ bounded G m ∧ Nonempty (Marked.Carried s G)

/-- Geometric data sufficient at the end of the first two folds. -/
abbrev Initial : Prop := ∀ l₁ l₂ : FoldLine,
  let s := (FoldState.init.step l₁).step l₂
  ∃ (C : Set Plane) (G : Network), IsCompact C ∧ s.pos '' sheet ⊆ C ∧
    (∀ x∈frontier C,Trace G x) ∧ Connected G ∧ (∃z,Vertex G z) ∧
    bounded G 3 ∧ Nonempty (Marked.Carried s G)

theorem initial_of_models (models : ∀ L H : FoldLine,
    Model ((FoldState.init.step L).step H) 3) : Initial := by
  intro L H
  obtain ⟨C,G,env,con,inh,B,car⟩ := models L H
  exact ⟨C,G,env.compact,fun _ ⟨p,hp,eq⟩ => eq ▸ env.paper p hp,
    env.boundary,con,inh,B,car⟩

theorem next_model (ls : List FoldLine) (L : FoldLine) {m : ℕ}
    (w : Model (ls.foldl FoldState.step FoldState.init) m) :
    let s := ls.foldl FoldState.step FoldState.init
    Model (s.step L) (2*m) ∧ (s.step L).count ≤ s.count+m+1 := by
  obtain ⟨C,G,env,con,inh,B,⟨car⟩⟩ := w
  obtain ⟨I,newCon,newBound,span⟩ := Clip.exists_next L G con inh B
  refine ⟨⟨L.fold '' C,Clip.next L G I,env.advance L span,newCon,
    ⟨I.1,I,List.mem_cons_self,Or.inl rfl⟩,newBound,
    ⟨Marked.Carried.step ls L G I car (fun p hp hz => env.section L span hp hz)⟩⟩,?_⟩
  have step := Marked.count_step ls L G car
  have bound := B (lineTest L)
  change G.countP (fun e => decide (0<L.side e.1) != decide (0<L.side e.2)) ≤ m at bound
  exact step.trans (Nat.add_le_add_right (Nat.add_le_add_left bound _) 1)

private theorem start (initial : Initial) (l₁ l₂ : FoldLine) :
    Model ((FoldState.init.step l₁).step l₂) 3 := by
  obtain ⟨C,G,compact,paper,front,con,inh,B,car⟩ := initial l₁ l₂
  exact ⟨C,G,⟨compact,fun p hp => paper ⟨p,hp,rfl⟩,front⟩,con,inh,B,car⟩

theorem fold_history (initial : Initial) (l₁ l₂ : FoldLine)
    (rest : List FoldLine) :
    let s := (l₁::l₂::rest).foldl FoldState.step FoldState.init
    Model s (3*2^rest.length) ∧ s.count ≤ 3*2^rest.length+rest.length := by
  induction rest using List.reverseRecOn with
  | nil =>
    have small := HistoryCount.count_le_pow [l₁,l₂]
    change ((FoldState.init.step l₁).step l₂).count+1 ≤ 4 at small
    exact ⟨by simpa using start initial l₁ l₂,by simpa using (by omega :
      ((FoldState.init.step l₁).step l₂).count≤3)⟩
  | append_singleton rest L ih =>
    have newer := next_model (l₁::l₂::rest) L ih.1
    have glue : l₁::l₂::(rest++[L])=(l₁::l₂::rest)++[L] := rfl
    simp only [glue,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.length_append,List.length_singleton,pow_succ]
    change Model _ (2*(3*2^rest.length)) ∧ _ at newer
    refine ⟨?_,?_⟩
    · rw [show 3*(2^rest.length * 2)=2*(3*2^rest.length) by ring]
      exact newer.1
    · have count := ih.2
      have nextCount := newer.2
      simp only [List.foldl_cons] at count nextCount
      omega

/-- The conjectured upper bound follows for the actual natural supremum. -/
theorem maximum (initial : Initial) (m : ℕ) :
    a (m+2) ≤ 3*2^m+m := by
  obtain ⟨ls,len,attained⟩ := HistoryCount.maximum_attained (m+2)
  cases ls with
  | nil => simp at len
  | cons l₁ ls =>
    cases ls with
    | nil => simp at len
    | cons l₂ rest =>
      have size : rest.length=m := by simp at len; omega
      rw [←attained,←size]
      exact (fold_history initial l₁ l₂ rest).2

end OpenMath.A359568.NetworkInduction

namespace OpenMath.A359568.InitialSectorModel

open Set OMA.S_oeis_a359568 Piercing InitialSector NetworkInduction

/-- The two independent external supports bound a coordinate quadrant.
A square in these coordinates encloses the paper; the fifth edge carries
the remaining old history, including when it coincides with the left edge. -/
theorem model (L H : FoldLine) (hd : determinant L.v H.v ≠ 0) :
    Model (state L H) 3 := by
  let T := sectorChart L H hd
  obtain ⟨M, hM, bound⟩ := NetworkEnvelope.bounded_sheet_coords [L,H] T.cu T.cv
  let s := state L H
  let D := InitialRectangle.window T.u T.v M M
  let a := T.place 0 0
  let b := T.place M 0
  let c := T.place M M
  let d := T.place 0 M
  let x := T.place (|coeff L H| * M) M
  let G := (a,x)::Box.sides a b c d
  have inside (p : Plane) (hp : p∈sheet) : s.pos p ∈ D := by
    obtain ⟨hu,hv⟩ := bound p hp
    obtain ⟨up,vp⟩ := nonnegative L H p
    refine ⟨⟨up,?_⟩,⟨vp,?_⟩⟩
    · exact (le_abs_self _).trans hu
    · exact (le_abs_self _).trans hv
  refine ⟨D,G,⟨InitialRectangle.window_compact T.o T.a T.b T.cu T.cv T.repr M M,
    inside,?_⟩,Box.connected_sides_extra a b c d x,
    ⟨a,(a,x),List.mem_cons_self,Or.inl rfl⟩,Box.bounded_sides_extra x (T.mid_rect M M),?_⟩
  · intro p hp
    obtain ⟨edge, he, support⟩ :=
      InitialRectangle.window_boundary T.o T.a T.b T.cu T.cv T.repr M M hp
    exact ⟨edge,List.mem_cons_of_mem (a,x) he,support⟩
  · let iv : Fin G.length := ⟨4,by change 4<5; decide⟩
    let ii : Fin G.length := ⟨0,by change 0<5; decide⟩
    let ih : Fin G.length := ⟨1,by change 1<5; decide⟩
    apply InitialNonparallel.carried L H hd G iv ii ih
      (fun e => (by decide : (4:ℕ)≠0) (congrArg Fin.val e))
      (fun e => (by decide : (4:ℕ)≠1) (congrArg Fin.val e))
      (fun e => (by decide : (0:ℕ)≠1) (congrArg Fin.val e))
    · intro p hp hy
      exact T.element_left (s.pos p) M hy (inside p hp).2
    · intro p hp hy
      exact T.element_ray (s.pos p) |coeff L H| M hM (inside p hp).2 hy
    · intro p hp hx
      exact T.element_horizontal (s.pos p) M 0 hx (inside p hp).1

end OpenMath.A359568.InitialSectorModel

namespace OpenMath.A359568.InitialParallel

open MeasureTheory Set OMA.S_oeis_a359568
open InitialSector Piercing

noncomputable section

/-- The first crease has constant second signed distance when the two normals
are parallel. Folding again replaces this signed distance by its absolute value. -/
theorem axis_height (L H : FoldLine) (k : ℝ) (par : H.v=k • L.v) {p : Plane}
    (axis : L.side p=0) : H.side (L.fold p)=k*L.c-H.c := by
  have fix : L.fold p=p := by simp [FoldLine.fold,axis]
  have left : inner ℝ L.v p=L.c := sub_eq_zero.mp axis
  rw [fix]
  change inner ℝ H.v p-H.c=_
  rw [par,real_inner_smul_left,left]

private def tag (L H : FoldLine) (i : Fin (state L H).folds.length) : Fin 4 :=
  Fin.cast (by rw [labels]; rfl) i

private def label (L H : FoldLine) (i : Fin 4) : Set Plane :=
  [keep L H,move L H,wall L H,fresh L H].get i

private theorem get_cast {α : Type*} {xs ys : List α} (h : xs=ys) (i : Fin xs.length) :
    xs.get i=ys.get (Fin.cast (congrArg List.length h) i) := by subst ys; rfl

private theorem label_get (L H : FoldLine) (i : Fin (state L H).folds.length) :
    (state L H).folds.get i=label L H (tag L H i) :=
  get_cast (labels L H) i

private def oldTag (h : ℝ) : Fin 4 := if 0<h then 0 else if h<0 then 1 else 2

private theorem old_mem (L H : FoldLine) (k : ℝ) (par : H.v=k • L.v) (i : Fin 4)
    (hi : i≠3) {p : Plane} (hp : p∈label L H i) :
    p∈sheet ∧ H.side ((state L H).pos p)=|k*L.c-H.c| ∧ i=oldTag (k*L.c-H.c) := by
  have level (h : p∈original L) : H.side (L.fold p)=k*L.c-H.c :=
    axis_height L H k par h.2
  have after (h : p∈original L) : H.side ((state L H).pos p)=|k*L.c-H.c| := by
    change H.side (H.fold (L.fold p))=_
    rw [side_after,level h]
  fin_cases i
  · change p ∈ keep L H at hp
    obtain ⟨orig,sign⟩ := hp
    change 0<H.side (L.fold p) at sign
    rw [level orig] at sign
    exact ⟨orig.1,after orig,by simp [oldTag,sign]⟩
  · change p ∈ move L H at hp
    obtain ⟨orig,sign⟩ := hp
    change H.side (L.fold p)<0 at sign
    rw [level orig] at sign
    exact ⟨orig.1,after orig,by simp [oldTag,sign,not_lt.mpr sign.le]⟩
  · change p ∈ wall L H at hp
    obtain ⟨orig,sign⟩ := hp
    change H.side (L.fold p)=0 at sign
    rw [level orig] at sign
    exact ⟨orig.1,after orig,by simp [oldTag,sign]⟩
  · exact (hi rfl).elim

theorem carried (L H : FoldLine) (k : ℝ) (par : H.v=k • L.v) (G : Network)
    (iold ifresh : Fin G.length) (distinct : iold≠ifresh)
    (oldEdge : ∀ p∈sheet, H.side ((state L H).pos p)=|k*L.c-H.c| →
      (state L H).pos p∈segment ℝ (G.get iold).1 (G.get iold).2)
    (freshEdge : ∀ p∈sheet, H.side ((state L H).pos p)=0 →
      (state L H).pos p∈segment ℝ (G.get ifresh).1 (G.get ifresh).2) :
    Nonempty (Marked.Carried (state L H) G) := by
  classical
  let slot (i : Marked.Positive (state L H)) := if tag L H i.val=3 then ifresh else iold
  have key (i : Marked.Positive (state L H)) (hn : tag L H i.val≠3) :
      tag L H i.val=oldTag (k*L.c-H.c) := by
    have pos := i.property
    rw [label_get L H] at pos
    have nonempty : (label L H (tag L H i.val)).Nonempty := by
      by_contra! he
      simp [he] at pos
    obtain ⟨p,hp⟩ := nonempty
    exact (old_mem L H k par _ hn hp).2.2
  have one : Function.Injective slot := by
    intro i j same
    apply Subtype.ext
    apply Fin.ext
    change (tag L H i.val).val=(tag L H j.val).val
    by_cases hi : tag L H i.val=3 <;> by_cases hj : tag L H j.val=3
    · rw [hi,hj]
    · exact (distinct (by simpa [slot,hi,hj] using same.symm)).elim
    · exact (distinct (by simpa [slot,hi,hj] using same)).elim
    · rw [key i hi,key j hj]
  refine ⟨⟨⟨slot,one⟩,?_⟩⟩
  rintro i _ ⟨p,hp,rfl⟩
  rw [label_get] at hp
  by_cases hi : tag L H i.val=3
  · rw [hi] at hp
    change p∈fresh L H at hp
    change (state L H).pos p∈segment ℝ (G.get (slot i)).1 (G.get (slot i)).2
    simp only [slot,if_pos hi]
    exact freshEdge p hp.1.1 (fresh_support L H ⟨p,hp,rfl⟩)
  · have info := old_mem L H k par _ hi hp
    change (state L H).pos p∈segment ℝ (G.get (slot i)).1 (G.get (slot i)).2
    simp only [slot,if_neg hi]
    exact oldEdge p info.1 info.2.1

end

end OpenMath.A359568.InitialParallel

namespace OpenMath.A359568.InitialParallelModel

open Set OMA.S_oeis_a359568 InitialSector Piercing NetworkInduction
open InitialRectangle

/-- For parallel first and second folds, the surviving old crease is parallel
to the new bottom side of the bounding rectangle. Divide the left side at its
height so that the extra carrier belongs to the endpoint graph. -/
theorem model (L H : FoldLine) (k : ℝ) (par : H.v=k • L.v) :
    Model (state L H) 3 := by
  let T := tangentChart H
  obtain ⟨B,bpos,clamp⟩ := NetworkEnvelope.bounded_sheet_coords
    [L,H] T.cu T.cv
  let h := |k*L.c-H.c|
  let M := B+h+1
  have hnon : 0≤h := abs_nonneg _
  have hm : h≤M := by dsimp [M]; linarith
  let Q := T.shift M
  let f := Q.place
  let a := f 0 0
  let b := f (2*M) 0
  let c := f (2*M) M
  let d := f 0 M
  let z := f 0 h
  let t := f (2*M) h
  let G := (z,t)::Box.splitSides a b c d z
  let C := window Q.u Q.v (2*M) M
  have coords (p : Plane) (hp : p∈sheet) :
      Q.u ((state L H).pos p)∈Icc 0 (2*M) ∧ Q.v ((state L H).pos p)∈Icc 0 M := by
    obtain ⟨rawx,rawy⟩ := clamp p hp
    change |T.u ((state L H).pos p)|≤B at rawx
    change |H.side ((state L H).pos p)|≤B at rawy
    have xp := abs_le.mp rawx
    have yp := abs_le.mp rawy
    have zero := (nonnegative L H p).2
    change (0≤T.u ((state L H).pos p)+M ∧ T.u ((state L H).pos p)+M≤2*M) ∧
      0≤H.side ((state L H).pos p) ∧ H.side ((state L H).pos p)≤M
    dsimp [M]
    exact ⟨⟨by linarith,by linarith⟩,zero,by linarith⟩
  have left : z∈segment ℝ d a := by
    rw [segment_symm]
    exact vertical Q.o Q.a Q.b 0 (show h∈Icc 0 M from ⟨hnon,hm⟩)
  have mid : midpoint ℝ a c=midpoint ℝ b d := Q.mid_rect (2*M) M
  have front : ∀ x∈frontier C, Trace G x := by
    intro x hx
    obtain ⟨e,he,within⟩ := window_boundary Q.o Q.a Q.b Q.cu Q.cv Q.repr (2*M) M hx
    change e∈[(a,b),(b,c),(c,d),(d,a)] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact ⟨(a,b),by simp [G,Box.splitSides],within⟩
    · exact ⟨(b,c),by simp [G,Box.splitSides],within⟩
    · exact ⟨(c,d),by simp [G,Box.splitSides],within⟩
    · rcases MarkedClip.segment_cover left within with l|r
      · exact ⟨(d,z),by simp [G,Box.splitSides],l⟩
      · exact ⟨(z,a),by simp [G,Box.splitSides],r⟩
  have along (p : Plane) (hp : p∈sheet) (y : ℝ) (hy : H.side ((state L H).pos p)=y) :
      (state L H).pos p ∈ segment ℝ (f 0 y) (f (2*M) y) := by
    have eq := Q.repr ((state L H).pos p)
    change _=f (Q.u ((state L H).pos p)) (H.side ((state L H).pos p)) at eq
    rw [hy] at eq
    exact eq ▸ horizontal Q.o Q.a Q.b y (coords p hp).1
  refine ⟨C,G,⟨window_compact Q.o Q.a Q.b Q.cu Q.cv Q.repr (2*M) M,coords,front⟩,
    Box.connected_splitSides_extra a b c d z t,⟨z,(z,t),List.mem_cons_self,Or.inl rfl⟩,
    Box.bounded_splitSides_extra t mid left,?_⟩
  exact InitialParallel.carried L H k par G ⟨0,by change 0<6; decide⟩
    ⟨1,by change 1<6; decide⟩ (fun h => Nat.zero_ne_one (congrArg Fin.val h))
    (fun p hp h' => along p hp h h') (fun p hp h' => along p hp 0 h')

end OpenMath.A359568.InitialParallelModel

namespace OpenMath.A359568.InitialNetwork

open Set OMA.S_oeis_a359568 Piercing InitialSector NetworkInduction

/-- Every pair of whole-stack folds admits a compact enclosure whose edge
network has piercing number at most three and carries every positive history. -/
theorem model (L H : FoldLine) : Model (state L H) 3 := by
  by_cases hd : determinant L.v H.v=0
  · obtain ⟨k,hk⟩ := parallel_of_det L H hd
    exact InitialParallelModel.model L H k hk
  · exact InitialSectorModel.model L H hd

theorem exists_initial : Initial := by
  intro L H
  obtain ⟨C,G,env,connected,vertex,bound,carried⟩ := model L H
  exact ⟨C,G,env.compact,Set.image_subset_iff.mpr env.paper,env.boundary,
    connected,vertex,bound,carried⟩

end OpenMath.A359568.InitialNetwork
theorem OMA.solution : type_of% @OMA.S_oeis_a359568.main :=
  OpenMath.A359568.Exact.recurrence
    (OpenMath.A359568.NetworkInduction.maximum OpenMath.A359568.InitialNetwork.exists_initial)
    OpenMath.A359568.Exact.constructed_lower
