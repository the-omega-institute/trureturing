/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy
   mirror-E: none(waiver:ideal-edge-atlas-obstruction)
   anchors: []
   utility: none
   digest: Ordered ideal rays can close with normal return identity but nonzero axial rapidity holonomy. -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.IdealAxialHolonomy
open Real

abbrev V := ℝ × ℝ × ℝ × ℝ

/-- Polarized split light-cone form, twice the usual Lorentz product. -/
def lorentz (p q : V) : ℝ :=
  -(p.1*q.2.1+p.2.1*q.1)+2*(p.2.2.1*q.2.2.1+p.2.2.2*q.2.2.2)

def ePlus : V := (1,0,0,0)
def eMinus : V := (0,1,0,0)

/-- Ray labels in isolation supply opposite dilations, not pointwise fixing. -/
theorem seam_null_coordinates
    (F : V → V) (hF : ∀ p q, lorentz (F p) (F q) = lorentz p q)
    (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hPlus : F ePlus = (a,0,0,0)) (hMinus : F eMinus = (0,b,0,0)) :
    a*b=1 ∧ ∀ p : V, (F p).1 = a*p.1 ∧ (F p).2.1 = b*p.2.1 := by
  have h := hF ePlus eMinus
  rw [hPlus,hMinus] at h
  simp [lorentz,ePlus,eMinus] at h
  refine ⟨by linarith, fun p => ?_⟩
  have hp := hF p ePlus
  have hm := hF p eMinus
  rw [hPlus] at hp
  rw [hMinus] at hm
  simp [lorentz,ePlus,eMinus] at hp hm
  have hab : a*b=1 := by linarith
  constructor
  · have h' : b * ((F p).1 - a*p.1) = 0 := by linear_combination hm - p.1*hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hb.ne')
  · have h' : a * ((F p).2.1 - b*p.2.1) = 0 := by linear_combination hp - p.2.1*hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left ha.ne')

/-- Fermi axial coordinate from a future null-coordinate pair. -/
noncomputable def axial (p : V) : ℝ := (log p.1-log p.2.1)/2

theorem seam_axial_translation
    (F : V → V) (hF : ∀ p q, lorentz (F p) (F q) = lorentz p q)
    (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hPlus : F ePlus = (a,0,0,0)) (hMinus : F eMinus = (0,b,0,0))
    (p : V) (hp : 0<p.1) (hq : 0<p.2.1) :
    axial (F p)=axial p+log a := by
  obtain ⟨hab, h⟩ := seam_null_coordinates F hF a b ha hb hPlus hMinus
  have hl : log a+log b=0 := by
    rw [←log_mul ha.ne' hb.ne',hab,log_one]
  unfold axial
  rw [(h p).1,(h p).2,log_mul ha.ne' hp.ne',log_mul hb.ne' hq.ne']
  linarith

noncomputable def scale (a : ℝ) (p : V) : V := (a*p.1,p.2.1/a,p.2.2.1,p.2.2.2)

theorem scale_lorentz (a : ℝ) (h : a≠0) (p q : V) :
    lorentz (scale a p) (scale a q) = lorentz p q := by
  simp only [lorentz,scale]
  field_simp

/-- Finite reference on the axis fixes the dilation, as does one shared
horospherical level expressed by a nonzero future null coordinate. -/
theorem fix_level_forces_trivial (a : ℝ) (p : V)
    (hp : p.1≠0) (hf : (scale a p).1=p.1) : a=1 := by
  change a*p.1=p.1 at hf
  have h : (a-1)*p.1=0 := by linarith only [hf,show (a-1)*p.1=a*p.1-p.1 by ring]
  have h' := (mul_eq_zero.mp h).resolve_right hp
  linarith

/-- One actual ordered ideal seam, with its two measured positive scales. -/
structure NullSeam where
  map : V → V
  plusScale : ℝ
  minusScale : ℝ
  plus_pos : 0 < plusScale
  minus_pos : 0 < minusScale
  isometry : ∀ p q, lorentz (map p) (map q) = lorentz p q
  plus_ray : map ePlus = (plusScale,0,0,0)
  minus_ray : map eMinus = (0,minusScale,0,0)

def followSeams (ss : List NullSeam) (p : V) : V :=
  ss.foldl (fun p seam => seam.map p) p

/-- Compose the actual seams, with no assumption on their normal blocks.
A nonzero incoming null coordinate returns exactly when the product of
its measured positive scales is one. -/
theorem actual_seam_cycle (ss : List NullSeam) (p : V) :
    (followSeams ss p).1 = (ss.map NullSeam.plusScale).prod * p.1 ∧
    (followSeams ss p).2.1 = (ss.map NullSeam.minusScale).prod * p.2.1 := by
  induction ss generalizing p with
  | nil => simp [followSeams]
  | cons S ss ih =>
    obtain ⟨_, hS⟩ := seam_null_coordinates S.map S.isometry S.plusScale S.minusScale
      S.plus_pos S.minus_pos S.plus_ray S.minus_ray
    simpa [followSeams, (hS p).1, (hS p).2, mul_assoc, mul_left_comm, mul_comm] using ih (S.map p)

theorem actual_cycle_level_iff (ss : List NullSeam) (p : V) (hp : p.1 ≠ 0) :
    (followSeams ss p).1 = p.1 ↔ (ss.map NullSeam.plusScale).prod = 1 := by
  rw [(actual_seam_cycle ss p).1]
  constructor
  · intro h
    exact fix_level_forces_trivial _ p hp h
  · intro h
    simp [h]

/-- Exact model of an ideal cyclic return: the normal block can be the
identity throughout while the axial point does not close. -/
theorem normal_identity_not_axial_closure :
    ∃ F : V → V, (∀ p q, lorentz (F p) (F q)=lorentz p q) ∧
      (∀ p, (F p).2.2=p.2.2) ∧ F ePlus=(2,0,0,0) ∧
      F eMinus=(0,1/2,0,0) ∧ F (1,1,0,0)≠(1,1,0,0) := by
  refine ⟨scale 2,scale_lorentz 2 (by norm_num),fun _=>rfl,?_,?_,?_⟩
  · norm_num [scale,ePlus]
  · norm_num [scale,eMinus]
  · intro h
    have h' := congrArg Prod.fst h
    norm_num [scale] at h'

/-- Four positive quarter-turns in the actual normal plane; matching the
ordered null rays at each step still leaves independent boost holonomy. -/
noncomputable def quarterBoost (p : V) : V :=
  (2*p.1,p.2.1/2,-p.2.2.2,p.2.2.1)

theorem quarter_boost_isometry (p q : V) :
    lorentz (quarterBoost p) (quarterBoost q)=lorentz p q := by
  simp only [lorentz,quarterBoost]
  ring

theorem four_quarter_boost (p : V) :
    quarterBoost (quarterBoost (quarterBoost (quarterBoost p))) =
      (16*p.1,p.2.1/16,p.2.2.1,p.2.2.2) := by
  simp only [quarterBoost,Prod.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  · simp

/-- Four identical positively oriented quarter-turn seams may return the
ordinary normal coordinates exactly while moving a finite axial level. -/
theorem four_quarter_turn_counterexample :
    (∀ p q, lorentz (quarterBoost p) (quarterBoost q) = lorentz p q) ∧
    (∀ p, (quarterBoost (quarterBoost (quarterBoost (quarterBoost p)))).2.2 = p.2.2) ∧
    (quarterBoost (quarterBoost (quarterBoost (quarterBoost (1,1,0,0))))).1 ≠ 1 := by
  refine ⟨quarter_boost_isometry, fun p => ?_, ?_⟩
  · rw [four_quarter_boost]
  · rw [four_quarter_boost]
    norm_num

#print axioms seam_null_coordinates
#print axioms seam_axial_translation
#print axioms scale_lorentz
#print axioms fix_level_forces_trivial
#print axioms actual_cycle_level_iff
#print axioms normal_identity_not_axial_closure
#print axioms quarter_boost_isometry
#print axioms four_quarter_boost
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.IdealAxialHolonomy
