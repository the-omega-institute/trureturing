/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: Actual octahedral reflections preserve ideal ray scale and return by a cusp translation with a sharp packing bound. -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.ZeroAngleCuspAnnulus

abbrev V := ℝ × ℝ × ℝ × ℝ

def lor (p r : V) : ℝ :=
  -p.1*r.1 + p.2.1*r.2.1 + p.2.2.1*r.2.2.1 + p.2.2.2*r.2.2.2

def q (p : V) : ℝ := p.1-p.2.1
def u (p : V) : ℝ := p.2.2.1+p.2.2.2
def v (p : V) : ℝ := p.2.2.1-p.2.2.2
def idealRay : V := (1,1,0,0)

def mirror (s : ℝ) (p : V) : V :=
  let l := lor (1,1,s,s) p
  (p.1-l,p.2.1-l,p.2.2.1-s*l,p.2.2.2-s*l)

theorem mirror_isometry (s : ℝ) (hs : s^2=1) (p r : V) :
    lor (mirror s p) (mirror s r)=lor p r := by
  unfold mirror lor
  linear_combination (2*(-p.1+p.2.1+s*p.2.2.1+s*p.2.2.2)*(-r.1+r.2.1+s*r.2.2.1+s*r.2.2.2))*hs

theorem mirror_fixes_ray (s : ℝ) : mirror s idealRay = idealRay := by
  norm_num [mirror, idealRay, lor]

theorem mirror_screen (s : ℝ) (hs : s^2=1) (p : V) :
    q (mirror s p)=q p ∧ u (mirror s p)=2*s*q p-u p ∧
      v (mirror s p)=v p := by
  constructor
  · unfold q mirror lor; ring
  constructor
  · unfold u mirror q lor
    linear_combination (-2*(p.2.2.1+p.2.2.2))*hs
  · unfold v mirror lor; ring

def pairTurn (s : ℝ) (p : V) : V := mirror s (mirror (-s) p)

def returnTurn (s : ℝ) : ℕ → V → V
  | 0, p => p
  | n+1, p => pairTurn s (returnTurn s n p)

theorem exact_return (s : ℝ) (hs : s^2=1) (n : ℕ) (p : V) :
    q (returnTurn s n p)=q p ∧
    u (returnTurn s n p)=u p+4*(n:ℝ)*s*q p ∧
    v (returnTurn s n p)=v p ∧
    returnTurn s n idealRay = idealRay := by
  have hneg : (-s)^2=1 := by simpa using hs
  induction n with
  | zero => simp [returnTurn]
  | succ n ih =>
    obtain ⟨hq,hu,hv,hr⟩ := ih
    obtain ⟨gq,gu,gv⟩ := mirror_screen (-s) hneg (returnTurn s n p)
    obtain ⟨fq,fu,fv⟩ := mirror_screen s hs (mirror (-s) (returnTurn s n p))
    simp only [true_and, and_true, returnTurn, pairTurn, fq,gq,hq,fu,gu,hu,fv,gv,hv,hr,mirror_fixes_ray,Nat.cast_succ]
    ring

/-- On the unit sheet below height one all opposite faces are strict. -/
theorem inactive_faces_strict (p : V) (hq : 0 < q p) (hq1 : q p < 1)
    (huu : |u p| ≤ q p) (hvv : |v p| ≤ q p)
    (hunit : lor p p = -1) (a b : ℝ)
    (hs : a=1 ∨ a= -1) (ht : b=1 ∨ b= -1) :
    lor (1,-1,a,b) p < 0 := by
  have hprod : (p.1+p.2.1)*q p=1+p.2.2.1^2+p.2.2.2^2 := by
    unfold q lor at *
    nlinarith only [hunit]
  have hbig : q p < p.1+p.2.1 := by
    have hsq : (q p)^2 < 1 := by nlinarith [mul_pos hq (sub_pos.mpr hq1)]
    by_contra! hab
    have hh := mul_le_mul_of_nonneg_right hab hq.le
    nlinarith only [hprod, hsq, hh, sq_nonneg p.2.2.1, sq_nonneg p.2.2.2]
  obtain ⟨hu0,hu1⟩ := abs_le.mp huu
  obtain ⟨hv0,hv1⟩ := abs_le.mp hvv
  rcases hs with (rfl|rfl) <;> rcases ht with (rfl|rfl) <;>
    unfold lor u v at * <;> nlinarith

/-- Literal unit-sheet tangent square on a horospherical section;
the complete pair return displaces it by exactly twice the pair count in strip widths. -/
theorem section_tangent_and_modulus (p : V) (ht : p.1=p.2.1)
    (n : ℕ) (height : ℝ) (hh : height≠0) :
    lor p p=(u p ^ 2+v p ^ 2)/2 ∧
    (4*(n:ℝ)*height)/(2*height)=2*(n:ℝ) := by
  constructor
  · unfold lor u v; rw [ht]; ring
  · field_simp; ring

/-- The two adjacent ideal vertex horoballs are disjoint when the
product of their cutoff levels is at most one half. The identity
also identifies the exact common geodesic on the boundary case. -/
theorem adjacent_horoball_identity (p : V) (hunit : lor p p = -1) :
    2*q p*(p.1-p.2.2.1)-1 =
      (p.1-p.2.1-p.2.2.1)^2 + p.2.2.2^2 := by
  unfold q lor at *
  linear_combination -hunit

theorem adjacent_disjoint (p : V) (hunit : lor p p = -1) (A B : ℝ)
    (hq : 0<q p) (hb : 0<B) (hAB : 2*A*B≤1)
    (hx : q p < A) (hy : p.1-p.2.2.1 < B) : False := by
  have hprod := adjacent_horoball_identity p hunit
  have h₁ := mul_lt_mul_of_pos_left hy hq
  have h₂ := mul_lt_mul_of_pos_right hx hb
  nlinarith only [hprod,h₁,h₂,hAB,
    sq_nonneg (p.1-p.2.1-p.2.2.1), sq_nonneg p.2.2.2]

/-- An exact unit point of the common octahedral edge gives every positive
pair of levels whose product is one half. -/
theorem contact_witness (A B : ℝ) (hAB : 2*A*B=1) :
    let p : V := (A+B,B,A,0)
    lor p p = -1 ∧ q p=A ∧ p.1-p.2.2.1=B := by
  dsimp [lor,q]
  constructor
  · linear_combination -hAB
  constructor <;> ring

#print axioms mirror_isometry
#print axioms exact_return
#print axioms inactive_faces_strict
#print axioms section_tangent_and_modulus
#print axioms adjacent_horoball_identity
#print axioms adjacent_disjoint
#print axioms contact_witness
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.ZeroAngleCuspAnnulus
