/- GID: D5/S3/Analytic/EqualNormFourProbeSign
   generality: G
   mirror-B: D5/B/S3/Analytic/EqualNormFourProbeSign
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: recover equal-norm vectors from four unlabeled readings -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.EqualNormFourProbeSign

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ


def dot (a b : Vec) := a.x*b.x + a.y*b.y + a.z*b.z
def cross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩
def zero : Vec := ⟨0,0,0⟩
def neg (a : Vec) : Vec := ⟨-a.x,-a.y,-a.z⟩
def plus (a b : Vec) : Vec := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def minus (a b : Vec) : Vec := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def det (a b c : Vec) := dot (cross a b) c
def guard (a b c d : Vec) := dot (cross a b) (cross c d)

private theorem dot_comm (a b : Vec) : dot a b = dot b a := by unfold dot; grind

private theorem test_zero (u : Vec) (h : ∀ e, dot u e = 0) : u = zero := by
  have x := h ⟨1,0,0⟩
  have y := h ⟨0,1,0⟩
  have z := h ⟨0,0,1⟩
  cases u
  simp [dot, zero] at *
  exact ⟨x, y, z⟩

private theorem cramer (a b c u e : Vec) :
    det a b c * dot u e = dot a u * dot (cross b c) e +
      dot b u * dot (cross c a) e + dot c u * dot (cross a b) e := by
  unfold det dot cross
  grind

private theorem triple (a b c u : Vec) (hn : det a b c ≠ 0)
    (ha : dot a u = 0) (hb : dot b u = 0) (hc : dot c u = 0) : u = zero := by
  apply test_zero
  intro e
  have h := cramer a b c u e
  rw [ha, hb, hc] at h
  exact (mul_eq_zero.mp (by simpa using h)).resolve_left hn

private theorem normal_minor (a b u e f : Vec) :
    dot (cross a b) e * dot u f - dot (cross a b) f * dot u e =
      dot a u * dot b (cross e f) - dot b u * dot a (cross e f) := by
  unfold dot cross
  grind

private theorem parallel (a b u e f : Vec) (ha : dot a u = 0) (hb : dot b u = 0) :
    dot (cross a b) e * dot u f = dot (cross a b) f * dot u e := by
  have h := normal_minor a b u e f
  rw [ha, hb] at h
  linarith only [h]

private theorem pair_split (a b c d u v : Vec) (hn : guard a b c d ≠ 0)
    (ha : dot a u = 0) (hb : dot b u = 0) (hc : dot c v = 0) (hd : dot d v = 0)
    (ortho : dot u v = 0) : u = zero ∨ v = zero := by
  by_cases hm : dot u (cross c d) = 0
  · left
    apply test_zero
    intro e
    have h := parallel a b u (cross c d) e ha hb
    rw [hm] at h
    exact (mul_eq_zero.mp (by simpa [guard] using h)).resolve_left hn
  · right
    apply test_zero
    intro e
    have h := parallel c d v u e hc hd
    rw [dot_comm (cross c d) u, dot_comm v u, ortho] at h
    exact (mul_eq_zero.mp (by simpa using h)).resolve_left hm

/-- All four triple determinants and all three complementary pair-normal products. -/
def certified (a b c d : Vec) : Prop :=
  det a b c ≠ 0 ∧ det a b d ≠ 0 ∧ det a c d ≠ 0 ∧ det b c d ≠ 0 ∧
  guard a b c d ≠ 0 ∧ guard a c b d ≠ 0 ∧ guard a d b c ≠ 0

private theorem branches (a b c d u v : Vec) (h : certified a b c d) (ho : dot u v = 0)
    (ha : dot a u = 0 ∨ dot a v = 0) (hb : dot b u = 0 ∨ dot b v = 0)
    (hc : dot c u = 0 ∨ dot c v = 0) (hd : dot d u = 0 ∨ dot d v = 0) :
    u = zero ∨ v = zero := by
  obtain ⟨abc,abd,acd,bcd,ab,ac,ad⟩ := h
  have rev : dot v u = 0 := (dot_comm v u).trans ho
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals first
    | exact Or.inl (triple a b c u abc ha hb hc)
    | exact Or.inl (triple a b d u abd ha hb hd)
    | exact Or.inl (triple a c d u acd ha hc hd)
    | exact Or.inl (triple b c d u bcd hb hc hd)
    | exact Or.inr (triple a b c v abc ha hb hc)
    | exact Or.inr (triple a b d v abd ha hb hd)
    | exact Or.inr (triple a c d v acd ha hc hd)
    | exact Or.inr (triple b c d v bcd hb hc hd)
    | exact pair_split a b c d u v ab ha hb hc hd ho
    | exact pair_split a c b d u v ac ha hc hb hd ho
    | exact pair_split a d b c u v ad ha hd hb hc ho
    | exact (pair_split a b c d v u ab ha hb hc hd rev).symm
    | exact (pair_split a c b d v u ac ha hc hb hd rev).symm
    | exact (pair_split a d b c v u ad ha hd hb hc rev).symm

def same (a x y : Vec) : Prop := dot a x * dot a x = dot a y * dot a y

private theorem local_sign (a x y : Vec) (h : same a x y) :
    dot a (minus x y) = 0 ∨ dot a (plus x y) = 0 := by
  have product : dot a (minus x y) * dot a (plus x y) =
      dot a x * dot a x - dot a y * dot a y := by unfold dot minus plus; grind
  unfold same at h
  rw [h] at product
  exact mul_eq_zero.mp (by simpa using product)

/-- Equal norms and four squared probe readings recover a vector up to one overall sign. -/
theorem recover (a b c d x y : Vec) (h : certified a b c d) (norm : dot x x = dot y y)
    (ha : same a x y) (hb : same b x y) (hc : same c x y) (hd : same d x y) :
    x = y ∨ x = neg y := by
  have ident : dot (minus x y) (plus x y) = dot x x - dot y y := by
    unfold dot minus plus
    grind
  have ho : dot (minus x y) (plus x y) = 0 := by rw [ident, norm]; simp
  rcases branches a b c d (minus x y) (plus x y) h ho (local_sign a x y ha)
    (local_sign b x y hb) (local_sign c x y hc) (local_sign d x y hd) with pos | minusCase
  · left
    cases x
    cases y
    simp [minus, zero] at pos
    grind
  · right
    cases x
    cases y
    simp [plus, zero, neg] at *
    grind

/-- Integer rows of the rational tilted schedule, all on denominator 625. -/
def rowA : Vec := ⟨500,0,375⟩
def rowB : Vec := ⟨300,400,375⟩
def rowC : Vec := ⟨-140,480,375⟩
def rowD : Vec := ⟨-468,176,375⟩

/-- Seven exact nonzero witnesses for the rational tilted circle. -/
theorem tilted_certified : certified rowA rowB rowC rowD := by
  norm_num [certified, rowA, rowB, rowC, rowD, det, guard, dot, cross]

/-- This four-reading schedule identifies every pair of equal-norm cleared rational states. -/
theorem tilted_recover (x y : Vec) (norm : dot x x = dot y y)
    (ha : same rowA x y) (hb : same rowB x y) (hc : same rowC x y) (hd : same rowD x y) :
    x = y ∨ x = neg y :=
  recover rowA rowB rowC rowD x y tilted_certified norm ha hb hc hd

end D5.S3.Analytic.EqualNormFourProbeSign
