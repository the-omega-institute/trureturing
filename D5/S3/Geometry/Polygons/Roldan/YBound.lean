/- GID: D5/S3/Geometry/Polygons/Roldan/YBound
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Area formulas and lower bounds for Y partitions. -/

import D5.S3.Geometry.Polygons.Roldan.Lattice

/-! Area formulas and lower bounds for Y partitions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.YBound

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Defect
open Finset

/-- Strict interior lattice apex in the paper's cube coordinates
    (a, b, -a-b), expressed in the existing axial coordinates (a, b). -/
def InteriorApex (n a b : ℤ) : Prop :=
  -n < a ∧ a < n ∧ -n < b ∧ b < n ∧ -n < a+b ∧ a+b < n

def firstWedge (n b s : ℤ) : Bounds := {hex n with ylo := b, slo := s}
def secondWedge (n a s : ℤ) : Bounds := {hex n with xhi := a, shi := s}
def thirdWedge (n a b : ℤ) : Bounds := {hex n with xlo := a, yhi := b}

/-- Class A uses rays at 0°, 120°, 240°. Class B uses the central
    inverses of the class-A wedges at the negated apex. -/
def wedgeBounds (classB : Bool) (n a b : ℤ) : Bounds × Bounds × Bounds :=
  if classB then
    ((firstWedge n (-b) (-a-b)).reflect, (secondWedge n (-a) (-a-b)).reflect,
      (thirdWedge n (-a) (-b)).reflect)
  else (firstWedge n b (a+b), secondWedge n a (a+b), thirdWedge n a b)

private def yPieces (classB : Bool) (n a b : ℤ) : Pieces :=
  let w := wedgeBounds classB n a b
  pieces w.1 w.2.1 w.2.2

private theorem adjacent_sum (f : ℤ → ℤ) {l m u : ℤ} (hl : l ≤ m) (hu : m ≤ u) :
    (∑ i ∈ Ico l u, f i) = (∑ i ∈ Ico l m, f i) + ∑ i ∈ Ico m u, f i := by
  rw [← sum_union (Ico_disjoint_Ico_consecutive l m u), Ico_union_Ico_eq_Ico hl hu]

private theorem telescoping_sum (f : ℤ → ℤ) {l u : ℤ} (h : l ≤ u) :
    (∑ i ∈ Ico l u, (f (i+1)-f i)) = f u-f l := by
  suffices ∀ k : ℕ, (∑ i ∈ Ico l (l+k), (f (i+1)-f i)) = f (l+k)-f l by
    simpa only [show l + ((u-l).toNat : ℤ) = u by omega] using this (u-l).toNat
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, adjacent_sum _ (m := l+k) (by omega) (by omega), ih]
    have hs : Ico (l+k) (l+k+1) = {l+k} := by
      ext i
      simp only [mem_Ico, mem_singleton]
      omega
    rw [hs, sum_singleton]
    ring

/-- Proposition 4.2 in triangle units. The two subtracted squares count
    triangles clipped by the two bounds on the sum coordinate. -/
def wedgeArea (n a b : ℤ) : ℤ :=
  2*(n-a)*(n+b) - (max (-a) 0)^2 - (max b 0)^2

theorem thirdWedge_area {n a b : ℤ} (ha : -n ≤ a) (ha' : a ≤ n)
    (hb : -n ≤ b) (hb' : b ≤ n) (hab : a+b ≤ n) (hab' : -n ≤ a+b) :
    (thirdWedge n a b).area = wedgeArea n a b := by
  let l := max a 0
  let u := min n (n-b)
  have hal : a ≤ l := by dsimp [l]; omega
  have hlu : l ≤ u := by dsimp [l,u]; omega
  have hun : u ≤ n := by dsimp [u]; omega
  let width (i : ℤ) :=
    ((Ico ((thirdWedge n a b).stripLo i) ((thirdWedge n a b).stripHi i)).card : ℤ)
  let rectangle (i : ℤ) := 2*(n+b)*i
  rw [Bounds.area_strips]
  change (∑ i ∈ Ico a n, width i) = _
  rw [adjacent_sum width hal (hlu.trans hun), adjacent_sum width hlu hun]
  have lower : (∑ i ∈ Ico a l, width i) =
      (rectangle l + l^2) - (rectangle a + a^2) := by
    rw [← telescoping_sum (fun i => rectangle i+i^2) hal]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_Ico.mp hi
    have hneg : i < 0 := by dsimp [l] at hi'; omega
    have hcut : i < n-b := by omega
    simp only [width, thirdWedge, hex, Bounds.stripLo, Bounds.stripHi, rectangle]
    rw [max_eq_right (by omega), min_eq_left (by omega),
      Int.card_Ico_of_le _ _ (by omega)]
    ring
  have middle : (∑ i ∈ Ico l u, width i) = rectangle u - rectangle l := by
    rw [← telescoping_sum rectangle hlu]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_Ico.mp hi
    dsimp [l,u] at hi'
    simp only [width, thirdWedge, hex, Bounds.stripLo, Bounds.stripHi, rectangle]
    rw [max_eq_left (by omega), min_eq_left (by omega),
      Int.card_Ico_of_le _ _ (by omega)]
    ring
  have upper : (∑ i ∈ Ico u n, width i) =
      (rectangle n-(n-(n-b))^2) - (rectangle u-(u-(n-b))^2) := by
    rw [← telescoping_sum (fun i => rectangle i-(i-(n-b))^2) hun]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_Ico.mp hi
    dsimp [u] at hi'
    simp only [width, thirdWedge, hex, Bounds.stripLo, Bounds.stripHi, rectangle]
    rw [max_eq_left (by omega), min_eq_right (by omega),
      Int.card_Ico_of_le _ _ (by omega)]
    ring
  rw [lower, middle, upper]
  by_cases h₁ : 0 ≤ a <;> by_cases h₂ : 0 ≤ b
  all_goals
    have hl : l = if 0 ≤ a then a else 0 := by dsimp [l]; omega
    have hu : u = if 0 ≤ b then n-b else n := by dsimp [u]; omega
    rw [hl, hu]
    simp only [h₁, h₂, ite_true, ite_false, rectangle, wedgeArea]
    rw [show max (-a) 0 = (if 0 ≤ a then 0 else -a) by omega,
      show max b 0 = (if 0 ≤ b then b else 0) by omega]
    simp only [h₁, h₂, ite_true, ite_false]
    ring

/-- The cyclic change (x,y) ↦ (y,-x-y) permutes cube coordinates. -/
private def rotateBounds (b : Bounds) : Bounds :=
  ⟨b.ylo,b.yhi,-b.shi,-b.slo,-b.xhi,-b.xlo⟩

private def rotateCell (c : Cell) : Cell := ⟨c.y, -c.x-c.y-c.bit-1, c.upper⟩
private def rotateCellInv (c : Cell) : Cell := ⟨-c.x-c.y-c.bit-1, c.x, c.upper⟩

private theorem area_rotate (b : Bounds) : (rotateBounds b).area = b.area := by
  unfold Bounds.area
  apply congrArg (fun k : ℕ => (k : ℤ))
  refine card_bij' (fun c _ => rotateCellInv c) (fun c _ => rotateCell c) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Bounds.mem_cells, Bounds.whole, rotateBounds, rotateCellInv, Cell.bit] at hc ⊢
    omega
  · intro c hc
    simp only [Bounds.mem_cells, Bounds.whole, rotateBounds, rotateCell, Cell.bit] at hc ⊢
    omega
  · rintro ⟨x,y,_|_⟩ _ <;> simp [rotateCell, rotateCellInv, Cell.bit] <;> ring
  · rintro ⟨x,y,_|_⟩ _ <;> simp [rotateCell, rotateCellInv, Cell.bit] <;> ring

private theorem firstWedge_area {n a b : ℤ} (h : InteriorApex n a b) :
    (firstWedge n b (a+b)).area = wedgeArea n b (-a-b) := by
  have he : rotateBounds (firstWedge n b (a+b)) = thirdWedge n b (-a-b) := by
    simp [rotateBounds, firstWedge, thirdWedge, hex]
    omega
  rw [← area_rotate, he]
  unfold InteriorApex at h
  exact thirdWedge_area (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem secondWedge_area {n a b : ℤ} (h : InteriorApex n a b) :
    (secondWedge n a (a+b)).area = wedgeArea n (-a-b) a := by
  have he : rotateBounds (rotateBounds (secondWedge n a (a+b))) =
      thirdWedge n (-a-b) a := by
    simp [rotateBounds, secondWedge, thirdWedge, hex]
    omega
  rw [← area_rotate, ← area_rotate, he]
  unfold InteriorApex at h
  exact thirdWedge_area (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem negative_apex {n a b : ℤ} (h : InteriorApex n a b) :
    InteriorApex n (-a) (-b) := by
  unfold InteriorApex at *
  omega

private theorem yPiece_areas {n a b : ℤ} (h : InteriorApex n a b) (classB : Bool) :
    let x := if classB then -a else a
    let y := if classB then -b else b
    let z := -x-y
    let p := yPieces classB n a b
    (p.first.card : ℤ) = wedgeArea n y z ∧
    (p.second.card : ℤ) = wedgeArea n z x ∧
    (p.third.card : ℤ) = wedgeArea n x y := by
  have formulas {x y : ℤ} (h : InteriorApex n x y) :
      (firstWedge n y (x+y)).area = wedgeArea n y (-x-y) ∧
      (secondWedge n x (x+y)).area = wedgeArea n (-x-y) x ∧
      (thirdWedge n x y).area = wedgeArea n x y := by
    refine ⟨firstWedge_area h, secondWedge_area h, ?_⟩
    unfold InteriorApex at h
    exact thirdWedge_area (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  cases classB
  · exact formulas h
  · change (firstWedge n (-b) (-a-b)).reflect.area = wedgeArea n (-b) (-(-a)-(-b)) ∧
      (secondWedge n (-a) (-a-b)).reflect.area = wedgeArea n (-(-a)-(-b)) (-a) ∧
      (thirdWedge n (-a) (-b)).reflect.area = wedgeArea n (-a) (-b)
    rw [Bounds.area_reflect, Bounds.area_reflect, Bounds.area_reflect]
    simpa only [sub_eq_add_neg] using formulas (negative_apex h)

/-- Defect in elementary triangles, before the factor of two in doubledDefect. -/
private def apexDefect (n a b c : ℤ) : ℤ :=
  spread (wedgeArea n b c) (wedgeArea n c a) (wedgeArea n a b)

private theorem wedgeArea_reflection (n a b : ℤ) :
    wedgeArea n (-b) (-a) = wedgeArea n a b := by
  simp only [wedgeArea, sub_neg_eq_add, ← sub_eq_add_neg, neg_neg]
  ring

private theorem apexDefect_cycle (n a b c : ℤ) :
    apexDefect n b c a = apexDefect n a b c := by
  unfold apexDefect spread
  omega

private theorem apexDefect_reflection (n a b c : ℤ) :
    apexDefect n (-c) (-b) (-a) = apexDefect n a b c := by
  simp only [apexDefect, wedgeArea_reflection, spread]
  omega

private def apexDistance (a b c : ℤ) : ℤ := max |a| (max |b| |c|)

private theorem sector_representative {a b c : ℤ} (hs : a+b+c = 0) :
    ∃ p q : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ p+q = apexDistance a b c ∧
      ((a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) → 1 ≤ p ∧ 1 ≤ q) ∧
      ∀ n : ℤ, apexDefect n a b c = apexDefect n p q (-p-q) := by
  have signs : (0 ≤ a ∧ 0 ≤ b) ∨ (0 ≤ b ∧ 0 ≤ c) ∨ (0 ≤ c ∧ 0 ≤ a) ∨
      (a ≤ 0 ∧ b ≤ 0) ∨ (b ≤ 0 ∧ c ≤ 0) ∨ (c ≤ 0 ∧ a ≤ 0) := by omega
  rcases signs with h | h | h | h | h | h
  · refine ⟨a,b,h.1,h.2,?_,?_,fun n => ?_⟩
    · simp only [apexDistance, abs_eq_max_neg]; omega
    · omega
    · rw [show -a-b = c by omega]
  · refine ⟨b,c,h.1,h.2,?_,?_,fun n => ?_⟩
    · simp only [apexDistance, abs_eq_max_neg]; omega
    · omega
    · rw [show -b-c = a by omega]
      exact (apexDefect_cycle n a b c).symm
  · refine ⟨c,a,h.1,h.2,?_,?_,fun n => ?_⟩
    · simp only [apexDistance, abs_eq_max_neg]; omega
    · omega
    · rw [show -c-a = b by omega, apexDefect_cycle, apexDefect_cycle]
  · refine ⟨-b,-a,by omega,by omega,?_,?_,fun n => ?_⟩
    · simp only [apexDistance, abs_eq_max_neg]; omega
    · omega
    · rw [show -(-b)-(-a) = -c by omega, apexDefect_cycle, apexDefect_reflection]
  · refine ⟨-c,-b,by omega,by omega,?_,?_,fun n => ?_⟩
    · simp only [apexDistance, abs_eq_max_neg]; omega
    · omega
    · rw [show -(-c)-(-b) = -a by omega, apexDefect_reflection]
  · refine ⟨-a,-c,by omega,by omega,?_,?_,fun n => ?_⟩
    · simp only [apexDistance, abs_eq_max_neg]; omega
    · omega
    · rw [show -(-a)-(-c) = -b by omega, ← apexDefect_cycle, apexDefect_reflection]

private theorem sector_defect {n p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q < n) :
    let d := p+q
    apexDefect n p q (-p-q) = 3*d*(2*n-d) + p*(4*d-p) := by
  have hn : 0 < n := by omega
  have parts :
      wedgeArea n q (-p-q) = 2*(n-q)*(n-(p+q)) ∧
      wedgeArea n (-p-q) p = 2*(n+(p+q))*(n+p) - (p+q)^2 - p^2 ∧
      wedgeArea n p q = 2*(n-p)*(n+q) - q^2 := by
    unfold wedgeArea
    simp only [max_eq_right (show -q ≤ 0 by omega), max_eq_right (show -p-q ≤ 0 by omega),
      max_eq_left (show 0 ≤ -(-p-q) by omega), max_eq_left hp, max_eq_left hq,
      max_eq_right (show -p ≤ 0 by omega)]
    constructor
    · ring
    constructor <;> ring
  have h₁ := mul_nonneg hq (show 0 ≤ 6*n-4*p-3*q by omega)
  have h₂ := mul_nonneg hp (show 0 ≤ 2*(3*n+q) by omega)
  have low : wedgeArea n q (-p-q) ≤ wedgeArea n p q := by
    rw [parts.1, parts.2.2]
    nlinarith only [h₁]
  have high : wedgeArea n p q ≤ wedgeArea n (-p-q) p := by
    rw [parts.2.1, parts.2.2]
    nlinarith only [h₂]
  unfold apexDefect spread
  rw [max_eq_left high, max_eq_right (low.trans high), min_eq_right high, min_eq_left low]
  rw [parts.1, parts.2.1]
  dsimp only
  ring

private theorem apex_defect_lower {n a b c : ℤ} (hs : a+b+c = 0)
    (hi : apexDistance a b c < n) :
    3*apexDistance a b c*(2*n-apexDistance a b c) ≤ apexDefect n a b c := by
  obtain ⟨p,q,hp,hq,hd,_,he⟩ := sector_representative hs
  rw [← hd] at hi ⊢
  rw [he, sector_defect hp hq hi]
  exact le_add_of_nonneg_right (mul_nonneg hp (by omega))

private theorem apex_defect_admissible_lower {n a b c : ℤ} (hs : a+b+c = 0)
    (hi : apexDistance a b c < n) (hoff : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) :
    3 ≤ n ∧ 12*n-5 ≤ apexDefect n a b c ∧
      (apexDefect n a b c = 12*n-5 ↔ apexDistance a b c = 2) := by
  obtain ⟨p,q,hp,hq,hd,ho,he⟩ := sector_representative hs
  obtain ⟨hp',hq'⟩ := ho hoff
  rw [← hd] at hi ⊢
  rw [he, sector_defect hp hq hi]
  let d := p+q
  have hfactor : 3*d*(2*n-d)+p*(4*d-p)-(12*n-5) =
      (p-1)*(4*d-p-1)+(d-2)*(6*n-3*d-2) := by ring
  have first : 0 ≤ (p-1)*(4*d-p-1) := mul_nonneg (by omega) (by dsimp [d]; omega)
  have last : 0 < 6*n-3*d-2 := by dsimp [d]; omega
  have second : 0 ≤ (d-2)*(6*n-3*d-2) := mul_nonneg (by dsimp [d]; omega) last.le
  change 3 ≤ n ∧ 12*n-5 ≤ 3*d*(2*n-d)+p*(4*d-p) ∧
    (3*d*(2*n-d)+p*(4*d-p) = 12*n-5 ↔ d = 2)
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro equality
    by_contra hne
    have hpos : 0 < d-2 := by dsimp [d] at *; omega
    have := mul_pos hpos last
    omega
  · intro equality
    have hp1 : p = 1 := by dsimp [d] at equality; omega
    simp only [equality, hp1]
    ring

private theorem yPiece_defect {n a b : ℤ} (h : InteriorApex n a b) (classB : Bool) :
    let a' := if classB then -a else a
    let b' := if classB then -b else b
    doubledDefect (yPieces classB n a b) = 2 * apexDefect n a' b' (-a'-b') := by
  obtain ⟨h₁,h₂,h₃⟩ := yPiece_areas h classB
  unfold doubledDefect apexDefect
  rw [h₁,h₂,h₃]

private theorem interior_distance {n a b : ℤ} (h : InteriorApex n a b) :
    apexDistance a b (-a-b) < n := by
  unfold InteriorApex at h
  simp only [apexDistance, abs_eq_max_neg]
  omega

private theorem offMirror_yBound {n a b : ℤ} (h : InteriorApex n a b)
    (hoff : a ≠ 0 ∧ b ≠ 0 ∧ a+b ≠ 0) (classB : Bool) :
    3 ≤ n ∧ 2*(12*n-5) ≤ doubledDefect (yPieces classB n a b) ∧
      (doubledDefect (yPieces classB n a b) = 2*(12*n-5) ↔ apexDistance a b (-a-b) = 2) := by
  have bound {x y : ℤ} (hi : InteriorApex n x y)
      (hne : x ≠ 0 ∧ y ≠ 0 ∧ x+y ≠ 0) :=
    apex_defect_admissible_lower (a := x) (b := y) (c := -x-y) (by omega)
      (interior_distance hi) (by omega : x ≠ 0 ∧ y ≠ 0 ∧ -x-y ≠ 0)
  have hd := yPiece_defect h classB
  cases classB
  · change doubledDefect (yPieces false n a b) = 2*apexDefect n a b (-a-b) at hd
    obtain ⟨_,_,_⟩ := bound h hoff
    omega
  · change doubledDefect (yPieces true n a b) = 2*apexDefect n (-a) (-b) (-(-a)-(-b)) at hd
    have hneg : apexDistance (-a) (-b) (-(-a)-(-b)) = apexDistance a b (-a-b) := by
      simp only [apexDistance, abs_eq_max_neg]
      omega
    obtain ⟨_,_,key⟩ := bound (negative_apex h) (by omega)
    rw [hneg] at key
    omega

private theorem whole_reflect_iff (w : Bounds) (t : Cell) :
    w.reflect.whole t.reflect ↔ w.whole t := by
  rcases t with ⟨x,y,_|_⟩ <;>
    simp [Bounds.reflect, Bounds.whole, Cell.reflect, Cell.bit] <;> omega

private theorem yWedges_whole {n a b : ℤ} (h : InteriorApex n a b) (classB : Bool) :
    let w := wedgeBounds classB n a b
    (∃ t, w.1.whole t) ∧ (∃ t, w.2.1.whole t) ∧ (∃ t, w.2.2.whole t) := by
  have witnesses {a b : ℤ} (h : InteriorApex n a b) :
      (firstWedge n b (a+b)).whole ⟨a,b,false⟩ ∧
      (secondWedge n a (a+b)).whole ⟨a-1,b,false⟩ ∧
      (thirdWedge n a b).whole ⟨a,b-1,false⟩ := by
    unfold InteriorApex at h
    simp [firstWedge, secondWedge, thirdWedge, hex, Bounds.whole, Cell.bit]
    omega
  cases classB
  · obtain ⟨h₁,h₂,h₃⟩ := witnesses h
    exact ⟨⟨_,h₁⟩,⟨_,h₂⟩,⟨_,h₃⟩⟩
  · obtain ⟨h₁,h₂,h₃⟩ := witnesses (negative_apex h)
    rw [show -a + -b = -a-b by omega] at h₁ h₂
    exact ⟨⟨_, (whole_reflect_iff _ _).2 h₁⟩, ⟨_, (whole_reflect_iff _ _).2 h₂⟩,
      ⟨_, (whole_reflect_iff _ _).2 h₃⟩⟩

private theorem realized_convex {w : Bounds} (h : ∃ t, w.whole t) :
    w.cells.Nonempty ∧ realization w.cells = w.region := by
  obtain ⟨t,ht⟩ := h
  exact ⟨⟨t,(w.mem_cells t).2 ht⟩, w.realization_cells
    ⟨t.center, (w.whole_iff_center t).1 ht⟩⟩

private theorem yPiece_realizations {n a b : ℤ} (h : InteriorApex n a b) (classB : Bool) :
    let w := wedgeBounds classB n a b
    let p := yPieces classB n a b
    realization p.first = w.1.region ∧ realization p.second = w.2.1.region ∧
    realization p.third = w.2.2.region := by
  obtain ⟨h₁,h₂,h₃⟩ := yWedges_whole h classB
  exact ⟨(realized_convex h₁).2,(realized_convex h₂).2,(realized_convex h₃).2⟩
private def rotation : Plane ≃ Plane where
  toFun p := (p.2,-p.1-p.2)
  invFun p := (-p.1-p.2,p.1)
  left_inv p := Prod.ext (by change -p.2-(-p.1-p.2) = p.1; ring) rfl
  right_inv p := Prod.ext rfl (by change -(-p.1-p.2)-p.1 = p.2; ring)

private theorem rotation_distance (p q : Plane) :
    normSq (rotation p - rotation q) = normSq (p-q) := by
  simp [rotation,normSq]
  ring

private theorem rotation_mem (w : Bounds) (p : Plane) :
    rotation p ∈ (rotateBounds w).region ↔ p ∈ w.region := by
  simp only [rotation, Equiv.coe_fn_mk, rotateBounds, Bounds.region, between,
    Set.mem_ofPred_eq, Int.cast_neg]
  obtain ⟨a,b⟩ := p
  dsimp only
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private def middleMirror : Plane ≃ Plane where
  toFun p := (p.1+p.2,-p.2)
  invFun p := (p.1+p.2,-p.2)
  left_inv p := Prod.ext (by change p.1+p.2+(-p.2) = p.1; ring) (neg_neg _)
  right_inv p := Prod.ext (by change p.1+p.2+(-p.2) = p.1; ring) (neg_neg _)

private theorem middleMirror_distance (p q : Plane) :
    normSq (middleMirror p - middleMirror q) = normSq (p-q) := by
  simp [middleMirror,normSq]
  ring

private theorem congruent_of_mem (e : Plane ≃ Plane) {s t : Set Plane}
    (hm : ∀ p, e p ∈ t ↔ p ∈ s)
    (hd : ∀ p q, normSq (e p - e q) = normSq (p-q)) : Congruent s t := by
  refine ⟨e,?_,hd⟩
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (hm q).2 hq
  · intro hp
    exact ⟨e.symm p,(hm _).1 (by simpa using hp),e.apply_symm_apply p⟩

private theorem congruent_trans {s t u : Set Plane}
    (h₁ : Congruent s t) (h₂ : Congruent t u) : Congruent s u := by
  obtain ⟨f,hf,df⟩ := h₁
  obtain ⟨g,hg,dg⟩ := h₂
  refine ⟨f.trans g, ?_, fun p q => (dg (f p) (f q)).trans (df p q)⟩
  change (g ∘ f) '' s = u
  rwa [Set.image_comp, hf]

private theorem congruent_symm {s t : Set Plane} (h : Congruent s t) : Congruent t s := by
  obtain ⟨f,hf,df⟩ := h
  apply congruent_of_mem f.symm
  · intro p
    rw [← hf]
    constructor
    · intro hp
      exact ⟨_,hp,f.apply_symm_apply p⟩
    · rintro ⟨q,hq,rfl⟩
      simpa using hq
  · intro p q
    simpa using (df (f.symm p) (f.symm q)).symm

private theorem rotate_congruent (w : Bounds) :
    Congruent w.region (rotateBounds w).region :=
  congruent_of_mem rotation (rotation_mem w) rotation_distance

private theorem reflect_congruent (w : Bounds) :
    Congruent w.region w.reflect.region := by
  apply congruent_of_mem (Equiv.neg Plane)
  · rintro ⟨x,y⟩
    simp only [Equiv.neg_apply, Bounds.reflect, Bounds.region, between, Set.mem_ofPred_eq,
      Int.cast_neg, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro p q
    simp [normSq]
    ring

private theorem middleMirror_congruent (n a : ℤ) :
    Congruent (firstWedge n 0 a).region (thirdWedge n a 0).region := by
  apply congruent_of_mem middleMirror _ middleMirror_distance
  rintro ⟨x,y⟩
  simp only [middleMirror, Equiv.coe_fn_mk, firstWedge, thirdWedge, hex, Bounds.region,
    between, Set.mem_ofPred_eq, Int.cast_neg, Int.cast_zero]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem wedge_rotations (n a b : ℤ) :
    rotateBounds (firstWedge n b (a+b)) = thirdWedge n b (-a-b) ∧
    rotateBounds (secondWedge n a (a+b)) = firstWedge n (-a-b) (-a) ∧
    rotateBounds (thirdWedge n a b) = secondWedge n b (-a) := by
  simp [rotateBounds, firstWedge, secondWedge, thirdWedge, hex, sub_eq_add_neg, add_comm]

private theorem mirror_congruences (n a b : ℤ) :
    (a = 0 → Congruent (secondWedge n a (a+b)).region (thirdWedge n a b).region) ∧
    (b = 0 → Congruent (firstWedge n b (a+b)).region (thirdWedge n a b).region) ∧
    (a+b = 0 → Congruent (firstWedge n b (a+b)).region (secondWedge n a (a+b)).region) := by
  have rotate {u v : Bounds} (h : Congruent (rotateBounds u).region (rotateBounds v).region) :
      Congruent u.region v.region :=
    congruent_trans (rotate_congruent u) (congruent_trans h (congruent_symm (rotate_congruent v)))
  have rotateTwo {u v : Bounds}
      (h : Congruent (rotateBounds (rotateBounds u)).region
        (rotateBounds (rotateBounds v)).region) : Congruent u.region v.region :=
    rotate (rotate h)
  refine ⟨?_,?_,?_⟩
  · intro ha
    subst a
    apply rotateTwo
    have h₁ := (wedge_rotations n 0 b).2.1
    have h₂ := (wedge_rotations n 0 b).2.2
    have h₃ := (wedge_rotations n b (-b)).1
    have h₄ := (wedge_rotations n b (-b)).2.1
    simp at h₁ h₂ h₃ h₄
    rw [zero_add,h₁,h₂,h₃,h₄]
    exact congruent_symm (middleMirror_congruent n (-b))
  · intro hb
    subst b
    simpa using middleMirror_congruent n a
  · intro hs
    apply rotate
    rw [(wedge_rotations n a b).1,(wedge_rotations n a b).2.1,
      show -a-b = 0 by omega]
    rw [show -a = b by omega]
    exact congruent_symm (middleMirror_congruent n b)

private theorem noncongruent_offMirror {n a b : ℤ} (h : InteriorApex n a b) (classB : Bool)
    (hnc : (yPieces classB n a b).Noncongruent) : a ≠ 0 ∧ b ≠ 0 ∧ a+b ≠ 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := yPiece_realizations h classB
  unfold Pieces.Noncongruent at hnc
  rw [h₁,h₂,h₃] at hnc
  cases classB
  · change (¬ Congruent (firstWedge n b (a+b)).region (secondWedge n a (a+b)).region) ∧
      (¬ Congruent (firstWedge n b (a+b)).region (thirdWedge n a b).region) ∧
      (¬ Congruent (secondWedge n a (a+b)).region (thirdWedge n a b).region) at hnc
    have hm := mirror_congruences n a b
    exact ⟨fun ha => hnc.2.2 (hm.1 ha),fun hb => hnc.2.1 (hm.2.1 hb),
      fun hs => hnc.1 (hm.2.2 hs)⟩
  · change (¬ Congruent (firstWedge n (-b) (-a-b)).reflect.region
        (secondWedge n (-a) (-a-b)).reflect.region) ∧
      (¬ Congruent (firstWedge n (-b) (-a-b)).reflect.region
        (thirdWedge n (-a) (-b)).reflect.region) ∧
      (¬ Congruent (secondWedge n (-a) (-a-b)).reflect.region
        (thirdWedge n (-a) (-b)).reflect.region) at hnc
    rw [show -a-b = -a + -b by omega] at hnc
    have reflect {u v : Bounds} (hc : Congruent u.region v.region) :
        Congruent u.reflect.region v.reflect.region :=
      congruent_trans (congruent_symm (reflect_congruent u))
        (congruent_trans hc (reflect_congruent v))
    have hm := mirror_congruences n (-a) (-b)
    exact ⟨fun ha => hnc.2.2 (reflect (hm.1 (by omega))),
      fun hb => hnc.2.1 (reflect (hm.2.1 (by omega))),
      fun hs => hnc.1 (reflect (hm.2.2 (by omega)))⟩

private theorem genuine_y_lower {n a b : ℤ} (h : InteriorApex n a b) (classB : Bool)
    (hnc : (yPieces classB n a b).Noncongruent) :
    3 ≤ n ∧ 2*(12*n-5) ≤ doubledDefect (yPieces classB n a b) ∧
      (doubledDefect (yPieces classB n a b) = 2*(12*n-5) ↔ apexDistance a b (-a-b) = 2) :=
  offMirror_yBound h (noncongruent_offMirror h classB hnc) classB
private theorem center_mem_realization (s : Finset Cell) (t : Cell) :
    t.center ∈ realization s ↔ t ∈ s := by
  simp only [realization, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨u,hu,hm⟩
    have whole := t.bounds.whole_of_strict_mem u t.center_strict hm
    have he : t = u := by
      rcases t with ⟨x,y,_|_⟩ <;> rcases u with ⟨X,Y,_|_⟩ <;>
        simp [Bounds.whole, Cell.bounds, Cell.bit] at whole ⊢ <;> omega
    exact he ▸ hu
  · intro ht
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := t.center_strict
    exact ⟨t,ht,⟨⟨h₁.le,h₂.le⟩,⟨h₃.le,h₄.le⟩,h₅.le,h₆.le⟩⟩

private theorem realization_injective : Function.Injective realization := by
  intro s t h
  ext c
  rw [← center_mem_realization s c, ← center_mem_realization t c, h]

def cyclePieces (p : Pieces) : Pieces := ⟨p.second,p.third,p.first⟩
def swapPieces (p : Pieces) : Pieces := ⟨p.second,p.first,p.third⟩

private theorem yPieces_eq_of_realizations {n a b : ℤ} {p : Pieces} (h : InteriorApex n a b)
    (classB : Bool)
    (h₁ : realization p.first = (wedgeBounds classB n a b).1.region)
    (h₂ : realization p.second = (wedgeBounds classB n a b).2.1.region)
    (h₃ : realization p.third = (wedgeBounds classB n a b).2.2.region) :
    p = yPieces classB n a b := by
  obtain ⟨e₁,e₂,e₃⟩ := yPiece_realizations h classB
  have first := realization_injective (h₁.trans e₁.symm)
  have second := realization_injective (h₂.trans e₂.symm)
  have third := realization_injective (h₃.trans e₃.symm)
  rcases p with ⟨x,y,z⟩
  change x = _ at first
  change y = _ at second
  change z = _ at third
  rw [first, second, third]

/-- The three realized pieces are the clipped wedges for one strict interior
    lattice apex and one alternating triple of ray directions. The order can
    be chosen independently of the labels in the input partition. -/
def IsY (n : ℤ) (p : Pieces) : Prop :=
  ∃ (classB : Bool) (a b : ℤ) (q : Pieces), InteriorApex n a b ∧
    realization q.first = (wedgeBounds classB n a b).1.region ∧
    realization q.second = (wedgeBounds classB n a b).2.1.region ∧
    realization q.third = (wedgeBounds classB n a b).2.2.region ∧
    (p = q ∨ p = cyclePieces q ∨ p = cyclePieces (cyclePieces q) ∨
      p = swapPieces q ∨ p = swapPieces (cyclePieces q) ∨
      p = swapPieces (cyclePieces (cyclePieces q)))

private theorem cycle_noncongruent (p : Pieces) :
    (cyclePieces p).Noncongruent ↔ p.Noncongruent := by
  simp only [Pieces.Noncongruent, cyclePieces]
  exact ⟨fun h => ⟨fun e => h.2.1 (congruent_symm e),fun e => h.2.2 (congruent_symm e),h.1⟩,
    fun h => ⟨h.2.2,fun e => h.1 (congruent_symm e),fun e => h.2.1 (congruent_symm e)⟩⟩

private theorem swap_noncongruent (p : Pieces) :
    (swapPieces p).Noncongruent ↔ p.Noncongruent := by
  simp only [Pieces.Noncongruent, swapPieces]
  exact ⟨fun h => ⟨fun e => h.1 (congruent_symm e),h.2.2,h.2.1⟩,
    fun h => ⟨fun e => h.1 (congruent_symm e),h.2.2,h.2.1⟩⟩

private theorem cycle_defect (p : Pieces) : doubledDefect (cyclePieces p) = doubledDefect p := by
  simp only [doubledDefect, cyclePieces, spread]
  omega

private theorem swap_defect (p : Pieces) : doubledDefect (swapPieces p) = doubledDefect p := by
  simp only [doubledDefect, swapPieces, spread]
  omega

private theorem IsY.lower {n : ℤ} {p : Pieces} (hy : IsY n p) (hnc : p.Noncongruent) :
    3 ≤ n ∧ 2*(12*n-5) ≤ doubledDefect p := by
  obtain ⟨classB,a,b,q,hi,h₁,h₂,h₃,order⟩ := hy
  have eq := yPieces_eq_of_realizations hi classB h₁ h₂ h₃
  have lower (h : q.Noncongruent) : 3 ≤ n ∧ 2*(12*n-5) ≤ doubledDefect q := by
    rw [eq] at h ⊢
    obtain ⟨hn, hd, _⟩ := genuine_y_lower hi classB h
    exact ⟨hn, hd⟩
  rcases order with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [cycle_noncongruent, swap_noncongruent, cycle_defect, swap_defect] at hnc ⊢) <;>
    exact lower hnc
theorem minimum_at_source_floor_with_y (n : ℕ) (hn : 2 ≤ n)
    (classification : ∀ p : Pieces, p.Partitions n → p.Noncongruent →
      3*(n:ℤ)^2 ≤ doubledDefect p ∨ IsY n p ∨
      (∃ x : ℤ, (n:ℤ) < x ∧ x < 2*n ∧ tDefect n x ≤ doubledDefect p) ∨
      (∃ x y : ℤ, (n:ℤ) < x ∧ x < y ∧ y < 2*n ∧ doubledDefect p = fullDefect n x y))
    (tNoncongruent : ∀ m : ℤ, 0 < m → m < n → (tCut n m (bestOffset m)).Noncongruent) :
    let k : ℤ := (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ)
    Attainable n (candidate n k) ∧ ∀ d, Attainable n d → candidate n k ≤ d := by
  apply minimum_at_source_floor n hn ?_ tNoncongruent
  rintro d ⟨p,hp,hnc,rfl⟩
  rcases classification p hp hnc with h | hy | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hy.lower hnc).2)
  · exact Or.inr (Or.inr h)

end D5.S3.Geometry.Polygons.Roldan.YBound
