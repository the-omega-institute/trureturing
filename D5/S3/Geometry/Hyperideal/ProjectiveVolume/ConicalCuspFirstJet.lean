/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet
   mirror-E: none(waiver:regular-hyperideal-cusp-specialization)
   anchors: []
   utility: none
   digest: First jet of the actual two-reflection regular edge return at its ideal cusp. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.LinearAlgebra.Matrix.Adjugate
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet

@[ext] structure Screen where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ


def identity : Screen := ⟨1,0,0,1⟩
def zero : Screen := ⟨0,0,0,0⟩
def add (P Q : Screen) : Screen := ⟨P.a+Q.a,P.b+Q.b,P.c+Q.c,P.d+Q.d⟩
def dot (P Q : Screen) : Screen :=
  ⟨P.a*Q.a+P.b*Q.c, P.a*Q.b+P.b*Q.d,
   P.c*Q.a+P.d*Q.c, P.c*Q.b+P.d*Q.d⟩

def c (e : ℝ) := (2-e)/(2+e)
def x (e : ℝ) := 2*e/(2+e)
def h (e : ℝ) := 4/(2+e)
def firstReflection (e : ℝ) : Screen := ⟨c e,x e,h e,-c e⟩
def secondReflection (e : ℝ) : Screen := ⟨c e,-x e,-h e,-c e⟩

/-- Return from the physical active face pair, in the measured screen with
    W=τT−X and U=Y+Z. The Lorentz reflection formula has denominator 3−τ². -/
theorem physical_first_reflection (tau T X Y Z : ℝ) (he : 3-tau^2 ≠ 0) :
    let e := 1-tau^2
    let W := tau*T-X
    let U := Y+Z
    let k := 2*(-tau*T+X+Y+Z)/(3-tau^2)
    tau*(T-k*tau)-(X-k) = c e*W+x e*U ∧
      (Y-k)+(Z-k) = h e*W-c e*U := by
  dsimp [c,x,h]
  have hh : 2+(1-tau^2) ≠ 0 := by
    intro z; exact he (by linarith)
  constructor <;> field_simp [he,hh] <;> ring

/-- The second face is the first face conjugated by U ↦ −U. -/
theorem physical_second_reflection (tau T X Y Z : ℝ) (he : 3-tau^2 ≠ 0) :
    let e := 1-tau^2
    let W := tau*T-X
    let U := Y+Z
    let k := 2*(-tau*T+X-Y-Z)/(3-tau^2)
    tau*(T-k*tau)-(X-k) = c e*W-x e*U ∧
      (Y+k)+(Z+k) = -h e*W-c e*U := by
  dsimp [c,x,h]
  have hh : 2+(1-tau^2) ≠ 0 := by
    intro z; exact he (by linarith)
  constructor <;> field_simp [he,hh] <;> ring

def shear (m : ℝ) : Screen := ⟨1,0,4*m,1⟩
def jet (m : ℝ) : Screen := ⟨-4*m^2,-2*m,-(16*m^3+2*m)/3,-4*m^2⟩
def coeff (P Q : Screen) : Screen := add (dot P (jet 1)) (dot Q (shear 1))

/-- Entrywise exact second-order remainder of the physical return. -/
theorem exact_pair_remainder (e : ℝ) (he : 2+e ≠ 0) :
    let P := dot (firstReflection e) (secondReflection e)
    let H := (2+e)^2
    P.a = 1-4*e+e^2*(16+4*e)/H ∧
    P.b = -2*e+e^2*(12+2*e)/H ∧
    P.c = 4-6*e+e^2*(20+6*e)/H ∧
    P.d = 1-4*e+e^2*(16+4*e)/H := by
  dsimp [dot,firstReflection,secondReflection,c,x,h]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [he] <;> ring

/-- True ghost-free first jet: multiplication in the truncated parameter ring. -/
def powers : ℕ → Screen × Screen
  | 0 => (identity,zero)
  | n+1 => (dot (powers n).1 (shear 1), coeff (powers n).1 (powers n).2)

/-- The actual 2m-sector return has a cubic first deformation in its translation entry. -/
theorem star_return_first_jet (m : ℕ) :
    powers m = (shear m,jet m) := by
  induction m with
  | zero => norm_num [powers,identity,zero,shear,jet]
  | succ m ih =>
    simp only [powers,ih,Nat.cast_succ]
    congr 1 <;> apply Screen.ext <;> simp [coeff,dot,add,shear,jet] <;> ring

theorem axis_cap_intersections (tau T X U V : ℝ) (hX : X=tau*T) (hU : U=0) :
    T-tau*X+tau*V = (1-tau^2)*T+tau*V ∧
    T-tau*X-tau*V = (1-tau^2)*T-tau*V ∧
    -T^2+X^2+(U^2+V^2)/2 = -(1-tau^2)*T^2+V^2/2 := by
  rw [hX,hU]
  refine ⟨?_,?_,?_⟩ <;> ring


/-- The two physical cap endpoints have opposite V and are unit future vectors.
This makes the Lorentz distance on the regular axis explicit in terms of its
measured face angle cosine, rather than a limit with uncontrolled scale. -/
theorem regular_axis_length_angle (tau T V : ℝ)
    (hlo : 1<3*tau^2) (hhi : tau^2<1)
    (hcap : tau*V=(1-tau^2)*T)
    (hunit : -(1-tau^2)*T^2+V^2/2 = -1) :
    (1-tau^2)*T^2+V^2/2 = c (1-tau^2)/(2*c (1-tau^2)-1) := by
  have hs : tau^2*V^2=(1-tau^2)^2*T^2 := by
    calc
      _ = (tau*V)^2 := by ring
      _ = ((1-tau^2)*T)^2 := by rw [hcap]
      _ = _ := by ring
  have hup : 3-tau^2 ≠ 0 := by linarith
  have hl : 3*tau^2-1 ≠ 0 := by linarith
  have hf : 2+(1-tau^2) ≠ 0 := by intro h; exact hup (by linarith)
  have hc : 2*c (1-tau^2)-1 = (3*tau^2-1)/(3-tau^2) := by
    unfold c
    field_simp [hup,hf]
    ring
  have hd : 2*c (1-tau^2)-1 ≠ 0 := by rw [hc]; exact div_ne_zero hl hup
  rw [eq_div_iff hd, hc]
  unfold c
  field_simp [hup,hf]
  have hu := congrArg (fun q : ℝ => (2*tau^2)*q) hunit
  have hv := congrArg (fun q : ℝ => (1-tau^2)*q) hunit
  nlinarith only [hu, hv, hs]


/-- The actual pair acts only on its normal screen: T−τX and V are fixed,
and points on the axis (W=U=0) are fixed before any projectivization. -/
theorem reflection_fixes_axial_coordinates (tau T X Y Z k sg : ℝ) :
    (T-k*tau)-tau*(X-k) = T-tau*X ∧
    (Y-k*sg)-(Z-k*sg) = Y-Z := by
  constructor <;> ring

/-- Renormalizing W by the vanishing normal scale gives an exact Euclidean rotation.
Its conjugating scale r²=ε/2 is the only singular step at the cusp. -/
theorem rotation_conjugate (e r w u : ℝ) (he : 0<e) (hr : 0<r)
    (hhalf : r^2=e/2) :
    let s := h e*r
    let C := (c e)^2-s^2
    let S := 2*c e*s
    (c e)^2+s^2=1 ∧
    (dot (firstReflection e) (secondReflection e)).a*(r*w)/r
        +(dot (firstReflection e) (secondReflection e)).b*u/r = C*w-S*u ∧
    (dot (firstReflection e) (secondReflection e)).c*(r*w)
        +(dot (firstReflection e) (secondReflection e)).d*u = S*w+C*u := by
  dsimp [dot,firstReflection,secondReflection]
  have hD : 2+e ≠ 0 := by linarith
  have hx : x e = h e*r^2 := by
    unfold x h
    rw [hhalf]
    field_simp [hD]
    ring
  have hunit : (c e)^2+(h e*r)^2=1 := by
    unfold c h
    field_simp [hD]
    linarith only [hhalf]
  refine ⟨hunit,?_,?_⟩ <;> rw [hx]
  · field_simp [hr.ne']
    ring
  · ring

#print axioms reflection_fixes_axial_coordinates
#print axioms rotation_conjugate
#print axioms regular_axis_length_angle
#print axioms physical_first_reflection
#print axioms physical_second_reflection
#print axioms exact_pair_remainder
#print axioms star_return_first_jet
#print axioms axis_cap_intersections
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet

noncomputable section
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet.MultivariateVolume

def principal (a b c : ℝ) := 1-a^2-b^2-c^2-2*a*b*c

def crossCofactor (a b c d e f : ℝ) :=
  a*(1-f^2)+b*d+c*e+b*e*f+c*d*f

def polarDet (a b c d e f : ℝ) :=
  1-(a^2+b^2+c^2+d^2+e^2+f^2)-2*(a*b*d+a*c*e+b*c*f+d*e*f)
    +(a^2*f^2+b^2*e^2+c^2*d^2)-2*(a*b*e*f+a*c*d*f+b*c*d*e)

def polarGram (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -a, -b, -c; -a, 1, -d, -e; -b, -d, 1, -f; -c, -e, -f, 1]

theorem polarGram_det (a b c d e f : ℝ) :
    (polarGram a b c d e f).det = polarDet a b c d e f := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [polarGram, polarDet, Fin.succAbove, Fin.lt_def]
  ring

theorem polarGram_cofactors (a b c d e f : ℝ) :
    let G := polarGram a b c d e f
    G.adjugate 0 0 = principal d e f ∧
    G.adjugate 1 1 = principal b c f ∧
    G.adjugate 0 1 = crossCofactor a b c d e f := by
  dsimp
  refine ⟨?_,?_,?_⟩ <;>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three] <;>
    norm_num [Matrix.submatrix_apply, polarGram, principal, crossCofactor, Fin.succAbove, Fin.lt_def] <;>
    ring

/-- Complement principal minor, before division by the Gram determinant. -/
theorem complement_minor (a b c d e f : ℝ) :
    principal d e f * principal b c f - (crossCofactor a b c d e f)^2 =
      (1-f^2)*polarDet a b c d e f := by
  unfold principal crossCofactor polarDet
  ring

/-- The deficit in the squared angular cosine factors by the one complementary edge,
    even when the other five edge lengths approach the cusp at unrelated rates. -/
theorem sine_sq_factors (a b c d e f : ℝ)
    (hA : principal d e f ≠ 0) (hB : principal b c f ≠ 0) :
    1 - (crossCofactor a b c d e f)^2/(principal d e f*principal b c f)
      = (1-f^2)*polarDet a b c d e f/(principal d e f*principal b c f) := by
  have h := complement_minor a b c d e f
  field_simp [hA,hB]
  linarith only [h]

/-- First variation of the analytic denominator in squared-length variables.
    A, B and D are the derivatives of its two principal cofactors and determinant.
    The last coordinate is the measured edge, the first its opposite. -/
theorem squared_scale_first_jet (a b c d e f : ℝ) :
    let A := -2*(d+e+f)
    let B := -2*(b+c+f)
    let D := -4*(a+b+c+d+e+f)
    let p0 : ℝ := -4
    let d0 : ℝ := -16
    ((-(A*p0+p0*B))*d0-(-(p0*p0))*D)/d0^2 =
      (3*f - a + b + c + d + e)/4 := by
  dsimp
  ring

theorem angular_cubic (own opp adj : ℝ) :
    own / 3 - (3*own - opp + adj) / 8 = -own/24 + opp/8 - adj/8 := by ring

def quartic (a b c d e f : ℝ) :=
    (a^2+b^2+c^2+d^2+e^2+f^2)/192
      + ((a+b+c+d+e+f)^2 - (a^2+b^2+c^2+d^2+e^2+f^2))/64
      -(a*f+b*e+c*d)/16

/-- Exactly the fourth-degree radial Schläfli contribution of one tetrahedron.
    Inputs are the squared normalized cone angles in the six local edge slots.
    All unordered incidences are present once. -/
theorem radial_quartic (a b c d e f : ℝ) :
    quartic a b c d e f =
      ( a*(a/24 - f/8 + (b+c+d+e)/8) +
        b*(b/24 - e/8 + (a+c+d+f)/8) +
        c*(c/24 - d/8 + (a+b+e+f)/8) +
        d*(d/24 - c/8 + (a+b+e+f)/8) +
        e*(e/24 - b/8 + (a+c+d+f)/8) +
        f*(f/24 - a/8 + (b+c+d+e)/8) ) /8 := by
  unfold quartic
  ring

theorem regular_quartic (q : ℝ) : quartic q q q q q q = 5*q^2/16 := by
  unfold quartic
  ring

/-- The quartic correction does not have a fixed sign at the tetrahedron
    level: two unequal-angle opposite slots can reverse the regular sign. -/
theorem opposite_only_quartic (q : ℝ) : quartic q 0 0 0 0 q = -q^2/48 := by
  unfold quartic
  ring

#print axioms polarGram_det
#print axioms polarGram_cofactors
#print axioms sine_sq_factors
#print axioms squared_scale_first_jet
#print axioms angular_cubic
#print axioms radial_quartic
#print axioms regular_quartic
#print axioms opposite_only_quartic

open CFMPMixedSplice

/-- These are the two actual global edges, labelled by omitted face pair and
    owner-side orbit representative in the connected doubled carrier. -/
def longOwnerA (t : Nat) : Bool := key 0 1 t == (0,1,3)
def longOwnerB (t : Nat) : Bool := key 2 3 t == (2,3,41)

def ownerPairCounts : Nat × Nat × Nat × Nat :=
  let cells := List.range 160
  ((cells.filter (fun t => longOwnerA t && longOwnerB t)).length,
   (cells.filter (fun t => longOwnerA t && !longOwnerB t)).length,
   (cells.filter (fun t => !longOwnerA t && longOwnerB t)).length,
   (cells.filter (fun t => !longOwnerA t && !longOwnerB t)).length)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem literal_opposite_owner_counts : ownerPairCounts = (74,80,0,6) := by decide

/-- Aggregate the physical quartic contribution for the positive cone ray
    with the two distinguished normalized angles s and all others s/5.
    The volume is minus this contribution. -/
theorem opposite_owner_direction (s : ℝ) :
    74*quartic (s^2) ((s/5)^2) ((s/5)^2) ((s/5)^2) ((s/5)^2) (s^2) +
      80*quartic (s^2) ((s/5)^2) ((s/5)^2) ((s/5)^2) ((s/5)^2) ((s/5)^2) +
      6*quartic ((s/5)^2) ((s/5)^2) ((s/5)^2) ((s/5)^2) ((s/5)^2) ((s/5)^2)
      = -28*s^4/625 := by
  unfold quartic
  ring

theorem opposite_owner_quadratic (s : ℝ) :
    ((154+74 : ℝ)*s^2+(960-154-74 : ℝ)*(s/5)^2)/4 = (1608/25)*s^2 := by
  ring

#print axioms literal_opposite_owner_counts
#print axioms opposite_owner_direction
#print axioms opposite_owner_quadratic

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet.MultivariateVolume

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet.FixedCarrierBoundaryAtlas
open CFMPMixedSplice

/-- Certified path roots: path0 has two roots; path1–3 each have sole root 0. -/
def boundaryRoot (v t : Nat) : Nat :=
  if v = 0 then path0[t]!.1 else 0

def boundaryClasses : List (Nat × Nat) := [(0,0),(0,40),(1,0),(2,0),(3,0)]

def boundaryF (v r : Nat) : Nat :=
  ((List.range 160).filter (fun t => boundaryRoot v t == r)).length

def boundaryE (v r : Nat) : Nat := 3 * boundaryF v r / 2

/-- The omitted-face pair a,b meets the truncation at v exactly when v
is one of the two complementary endpoints. The first cell of the orbit row
determines which connected component this corner belongs to. -/
def boundaryV (v r : Nat) : Nat :=
  (orbitRows.filter fun (a,b,row) =>
     a != v && b != v && boundaryRoot v row.head! == r).length

def boundaryEuler (v r : Nat) : Int :=
  (boundaryV v r : Int) - boundaryE v r + boundaryF v r

def genusFromEuler (v r : Nat) : Int := (2 - boundaryEuler v r) / 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem actual_boundary_f_vector :
    (boundaryClasses.map fun (v,r) => (boundaryF v r,boundaryE v r,boundaryV v r)) =
    [(80,120,8),(80,120,6),(160,240,14),(160,240,12),(160,240,10)] := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem actual_boundary_euler :
    (boundaryClasses.map fun (v,r) => boundaryEuler v r) =
    [-32,-34,-66,-68,-70] := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem actual_boundary_genera :
    (boundaryClasses.map fun (v,r) => genusFromEuler v r) =
    [17,18,34,35,36] := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem actual_face_moves_reverse_half :
    ([0,1,2,3].all fun f => (List.range 160).all fun t =>
      decide (faceMove f t < 160) && ((t < 80) != (faceMove f t < 80))) = true := by
  decide

#print axioms actual_boundary_f_vector
#print axioms actual_boundary_euler
#print axioms actual_boundary_genera
#print axioms actual_face_moves_reverse_half

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
/-- In units of π the sum of boundary triangle defects is 540:
every quotient boundary vertex has a full 2π turn. -/
theorem actual_boundary_area_coefficient :
    (boundaryClasses.map fun (v,r) => (boundaryF v r : Int) - 2*boundaryV v r) =
      [64,68,132,136,140] ∧
    (boundaryClasses.map fun (v,r) => (boundaryF v r : Int) - 2*boundaryV v r).sum = 540 := by
  decide

#print axioms actual_boundary_area_coefficient

open Real

def lorentz (x y : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -x.1*y.1 + x.2.1*y.2.1 + x.2.2.1*y.2.2.1 + x.2.2.2*y.2.2.2

noncomputable def fermi (r z φ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (cosh r*cosh z, sinh r*cos φ, sinh r*sin φ, cosh r*sinh z)

/-- A plane perpendicular to the axis cuts an exact axial level. -/
theorem fermi_cap_pairing (r z z₀ φ : ℝ) :
    lorentz (fermi r z φ) (sinh z₀,0,0,cosh z₀) = cosh r*sinh (z-z₀) := by
  simp [lorentz,fermi,Real.sinh_sub]
  ring

/-- A plane containing the axis cuts an exact angular level, independently
of the axial coordinate. -/
theorem fermi_wall_pairing (r z φ φ₀ : ℝ) :
    lorentz (fermi r z φ) (0,-sin φ₀,cos φ₀,0) = sinh r*sin (φ-φ₀) := by
  simp [lorentz,fermi,Real.sin_sub]
  ring

theorem fermi_norm (r z φ : ℝ) : lorentz (fermi r z φ) (fermi r z φ) = -1 := by
  dsimp [lorentz,fermi]
  linear_combination
    -(cosh r)^2 * (Real.cosh_sq_sub_sinh_sq z) +
      (sinh r)^2 * (Real.sin_sq_add_cos_sq φ) -
      (Real.cosh_sq_sub_sinh_sq r)

#print axioms fermi_cap_pairing
#print axioms fermi_wall_pairing
#print axioms fermi_norm
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet.FixedCarrierBoundaryAtlas

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet.FixedCarrierAngleSlack

open CFMPMixedSplice (degAt)

def vertexDegrees (t v : Nat) : Nat × Nat × Nat :=
  match v with
  | 0 => (degAt 1 2 t, degAt 1 3 t, degAt 2 3 t)
  | 1 => (degAt 0 2 t, degAt 0 3 t, degAt 2 3 t)
  | 2 => (degAt 0 1 t, degAt 0 3 t, degAt 1 3 t)
  | _ => (degAt 0 1 t, degAt 0 2 t, degAt 1 2 t)

def hSlots : List (Nat × Nat) :=
  (List.range 160).flatMap fun t => (List.range 4).map fun v => (t,v)

def slackTest (t v : Nat) : Bool :=
  let (a,b,c) := vertexDegrees t v
  (0 < a && 0 < b && 0 < c) && 60*(b*c+a*c+a*b) ≤ 23*a*b*c

def tightTest (t v : Nat) : Bool :=
  let (a,b,c) := vertexDegrees t v
  60*(b*c+a*c+a*b) == 23*a*b*c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_literal_vertex_slacks :
    hSlots.all (fun (t,v) => slackTest t v) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unique_tight_slot :
    hSlots.filter (fun (t,v) => tightTest t v) = [(80,2)] := by decide

theorem tight_slot_degrees : vertexDegrees 80 2 = (6,6,20) := by decide

theorem scaled_slack_via_degrees {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hs : 60*(b*c+a*c+a*b) ≤ 23*a*b*c) :
    (2:ℚ)/a+2/b+2/c ≤ 23/30 := by
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have hb' : (0:ℚ)<b := by exact_mod_cast hb
  have hc' : (0:ℚ)<c := by exact_mod_cast hc
  have hh : (60:ℚ)*(b*c+a*c+a*b) ≤ 23*a*b*c := by exact_mod_cast hs
  field_simp [ha'.ne',hb'.ne',hc'.ne']
  nlinarith only [hh]

#print axioms all_literal_vertex_slacks
#print axioms unique_tight_slot
#print axioms tight_slot_degrees
#print axioms scaled_slack_via_degrees

open scoped BigOperators

/-- If each flat cell consumes a distinct owner having at least six slots,
all of these slots remain in flat cells, yet every cell has an unconsumed slot. -/
theorem flat_slot_count_forces_empty {F E : Type*} [Fintype F] [DecidableEq E]
    (label : F × Fin 6 → E) (selected : F → E)
    (other : F → Fin 6) (hinj : Function.Injective selected)
    (hdeg : ∀ c, 6 ≤ (Finset.univ.filter
      (fun q : F × Fin 6 => label q = selected c)).card)
    (hmiss : ∀ c d, label (c, other c) ≠ selected d) :
    Fintype.card F = 0 := by
  classical
  let S (c : F) : Finset (F × Fin 6) :=
    Finset.univ.filter (fun q => label q = selected c)
  let A := Finset.univ.biUnion S
  let B := Finset.univ.image (fun c : F => (c, other c))
  have disjS : (↑(Finset.univ : Finset F) : Set F).PairwiseDisjoint S := by
    intro c _ d _ hne
    apply Finset.disjoint_left.mpr
    intro q hqC hqD
    have hc := (Finset.mem_filter.mp hqC).2
    have hd := (Finset.mem_filter.mp hqD).2
    exact hne (hinj (hc.symm.trans hd))
  have hA : 6 * Fintype.card F ≤ A.card := by
    change _ ≤ (Finset.univ.biUnion S).card
    rw [Finset.card_biUnion disjS]
    calc
      _ = ∑ _c : F, 6 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun c _ => hdeg c)
  have hB : B.card = Fintype.card F := by
    change (Finset.univ.image (fun c : F => (c, other c))).card = _
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro q hqA hqB
    obtain ⟨d, _, hqd⟩ := Finset.mem_biUnion.mp hqA
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hqB
    exact hmiss c d ((Finset.mem_filter.mp hqd).2)
  have hc : (A ∪ B).card ≤ (Finset.univ : Finset (F × Fin 6)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hAB, hB, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hc
  omega

#print axioms flat_slot_count_forces_empty


open CFMPMixedSplice (key orbitRows)

abbrev Owner := Nat × Nat × Nat

def literalOwners : List Owner :=
  orbitRows.map fun (a,b,ls) => (a,b,ls.foldl min 80)

def sideChoices : List (Nat × Nat) := [(2,3),(1,3),(0,3)]

def highOwners : List Owner :=
  literalOwners.filter fun (a,b,_) => sideChoices.contains (a,b)

def oppositionMatching : List (Nat × Owner × Owner) :=
  [(1,(0,1,0),(2,3,1)),
   (41,(0,1,3),(2,3,41)),
   (6,(0,2,0),(1,3,6)),
   (59,(0,2,42),(1,3,40)),
   (88,(0,2,8),(1,3,2)),
   (128,(0,2,48),(1,3,42)),
   (6,(0,3,1),(1,2,0)),
   (12,(0,3,12),(1,2,1)),
   (43,(0,3,40),(1,2,41)),
   (134,(0,3,52),(1,2,40))]

def validOpposed (t : Nat) (e f : Owner) : Bool :=
  let (a,b,_) := e
  let (c,d,_) := f
  a != c && a != d && b != c && b != d &&
  key a b t == e && key c d t == f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem literal_matching_ten :
    oppositionMatching.length = 10 ∧
    (oppositionMatching.flatMap fun (_,e,f) => [e,f]).Nodup ∧
    (oppositionMatching.all fun (t,e,f) =>
      t < 160 && literalOwners.contains e && literalOwners.contains f &&
      validOpposed t e f) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem high_owners_fifteen :
    literalOwners.length = 25 ∧ literalOwners.Nodup ∧
    highOwners.length = 15 ∧
    (sideChoices.all fun (a,b) => a < b && b == 3) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem literal_minimum_degree :
    (List.range 160).all (fun t =>
      ([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] : List (Nat × Nat)).all
        (fun (a,b) => 6 ≤ degAt a b t)) = true := by decide

#print axioms literal_matching_ten
#print axioms high_owners_fifteen
#print axioms literal_minimum_degree

def mixedSlack (t v : Nat) : Bool :=
  let (a,b,c) := vertexDegrees t v
  let h := if v == 3 then 130 else 387
  130*b*c+h*(a*c+a*b) ≤ 130*a*b*c

def mixedTight (t v : Nat) : Bool :=
  let (a,b,c) := vertexDegrees t v
  let h := if v == 3 then 130 else 387
  130*b*c+h*(a*c+a*b) == 130*a*b*c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mixed_angle_box_exact :
    hSlots.all (fun (t,v) => mixedSlack t v) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mixed_angle_tight_slots :
    hSlots.filter (fun (t,v) => mixedTight t v) = [(0,1),(40,1),(83,1),(123,1)] := by decide

#print axioms mixed_angle_box_exact
#print axioms mixed_angle_tight_slots

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet.FixedCarrierAngleSlack

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet.FixedCarrierFlatAngleWitness

open CFMPMixedSplice
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

def flatCells : List (Nat × Nat) := [(1,0),(75,0),(36,1),(154,1),(98,1),(138,1),(106,2),(33,2),(120,2),(134,2)]
def edgePairs : Array (Nat × Nat) := #[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def ownerKeys : List (Nat × Nat × Nat) :=
  orbitRows.map (fun (a,b,r) => (a,b,r.foldl min 80))
def literalSlot (t j : Nat) : Nat :=
  let (a,b) := edgePairs[j]!
  ownerKeys.findIdx (· == key a b t)
def sectors : Array (Array Nat) := #[#[0,2,6,11,15,20],
  #[0,2,7,12,15,21],
  #[0,2,7,12,16,21],
  #[1,2,6,12,15,21],
  #[1,2,6,12,16,21],
  #[1,2,7,12,15,20],
  #[1,2,7,11,17,20],
  #[1,2,7,12,15,22],
  #[1,3,7,12,15,21],
  #[1,2,7,12,15,21],
  #[1,2,7,11,17,21],
  #[1,2,7,12,15,21],
  #[1,2,8,12,15,21],
  #[1,2,7,12,16,21],
  #[1,2,8,12,17,21],
  #[1,3,7,12,15,21],
  #[1,2,8,12,16,21],
  #[1,2,7,12,16,22],
  #[1,3,8,12,15,21],
  #[1,2,7,11,15,22],
  #[1,2,7,12,16,21],
  #[1,2,7,12,15,21],
  #[1,2,7,12,17,22],
  #[1,2,7,12,15,21],
  #[1,3,7,12,15,21],
  #[1,2,8,12,16,21],
  #[1,2,7,12,17,21],
  #[1,2,7,12,17,21],
  #[1,2,7,12,15,21],
  #[1,2,7,11,16,22],
  #[1,2,7,12,15,21],
  #[1,2,7,12,15,21],
  #[1,2,7,12,16,21],
  #[1,2,8,12,16,21],
  #[1,2,7,12,15,21],
  #[1,3,7,12,17,21],
  #[1,2,8,12,17,21],
  #[1,2,7,12,17,21],
  #[1,2,7,12,15,21],
  #[1,2,7,11,15,21],
  #[1,2,9,13,18,23],
  #[1,2,7,14,18,24],
  #[1,4,7,14,19,24],
  #[1,2,9,14,18,24],
  #[1,4,9,14,19,24],
  #[1,2,7,14,18,23],
  #[1,2,7,13,18,23],
  #[1,2,7,14,18,24],
  #[1,5,7,14,18,24],
  #[1,2,7,14,18,24],
  #[1,2,7,13,18,24],
  #[1,2,7,14,18,24],
  #[1,2,10,14,18,24],
  #[1,2,7,14,19,24],
  #[1,2,10,14,18,24],
  #[1,5,7,14,18,24],
  #[1,2,10,14,19,24],
  #[1,2,7,14,19,24],
  #[1,5,10,14,18,24],
  #[1,4,7,13,18,24],
  #[1,2,7,14,19,24],
  #[1,2,7,14,18,24],
  #[1,2,7,14,18,24],
  #[1,4,7,14,18,24],
  #[1,5,7,14,18,24],
  #[1,2,10,14,19,24],
  #[1,2,7,14,18,24],
  #[1,2,7,14,18,24],
  #[1,2,7,14,18,24],
  #[1,2,7,13,19,24],
  #[1,2,7,14,18,24],
  #[1,2,7,14,18,24],
  #[1,2,7,14,19,24],
  #[1,2,10,14,19,24],
  #[1,4,7,14,18,24],
  #[1,5,7,14,18,24],
  #[1,2,10,14,18,24],
  #[1,2,7,14,18,24],
  #[1,2,7,14,18,24],
  #[1,2,7,13,18,24],
  #[0,2,6,12,16,21],
  #[0,2,7,11,15,21],
  #[0,2,7,12,15,21],
  #[1,2,6,12,15,20],
  #[1,2,6,12,15,21],
  #[1,2,7,12,16,22],
  #[1,2,7,12,15,22],
  #[1,2,7,12,17,21],
  #[1,3,7,12,16,21],
  #[1,2,7,12,16,21],
  #[1,2,7,12,16,21],
  #[1,2,7,12,15,21],
  #[1,2,8,12,15,21],
  #[1,2,7,12,15,21],
  #[1,2,8,11,16,21],
  #[1,3,7,12,15,21],
  #[1,2,8,12,15,21],
  #[1,2,7,12,15,21],
  #[1,3,8,12,16,21],
  #[1,2,7,12,15,21],
  #[1,2,7,11,17,22],
  #[1,2,7,12,15,21],
  #[1,2,7,12,17,21],
  #[1,2,7,12,15,21],
  #[1,3,7,12,15,21],
  #[1,2,8,12,17,21],
  #[1,2,7,11,15,20],
  #[1,2,7,12,17,21],
  #[1,2,7,12,15,21],
  #[1,2,7,12,15,21],
  #[1,2,7,11,17,20],
  #[1,2,7,12,15,21],
  #[1,2,7,12,17,21],
  #[1,2,8,12,17,21],
  #[1,2,7,11,15,22],
  #[1,3,7,12,15,21],
  #[1,2,8,12,16,21],
  #[1,2,7,12,16,21],
  #[1,2,7,12,16,22],
  #[1,2,7,12,17,21],
  #[1,2,9,14,19,24],
  #[1,2,7,13,18,24],
  #[1,2,7,14,18,24],
  #[1,2,9,14,18,23],
  #[1,4,9,14,18,24],
  #[1,2,7,14,19,24],
  #[1,2,7,14,18,24],
  #[1,2,7,14,18,24],
  #[1,5,7,14,19,24],
  #[1,2,7,14,19,24],
  #[1,2,7,14,19,24],
  #[1,2,7,14,18,24],
  #[1,2,10,14,18,24],
  #[1,2,7,14,18,24],
  #[1,2,10,13,19,24],
  #[1,5,7,14,18,24],
  #[1,2,10,14,18,24],
  #[1,2,7,14,18,24],
  #[1,5,10,14,19,24],
  #[1,4,7,14,18,24],
  #[1,2,7,13,18,24],
  #[1,2,7,14,18,24],
  #[1,2,7,14,18,24],
  #[1,4,7,14,18,24],
  #[1,5,7,14,18,24],
  #[1,2,10,14,18,24],
  #[1,2,7,13,18,23],
  #[1,2,7,14,18,24],
  #[1,4,7,14,18,24],
  #[1,2,7,14,18,24],
  #[1,2,7,13,18,23],
  #[1,2,7,14,18,24],
  #[1,2,7,14,18,24],
  #[1,2,10,14,18,24],
  #[1,4,7,13,18,24],
  #[1,5,7,14,18,24],
  #[1,2,10,14,19,24],
  #[1,2,7,14,19,24],
  #[1,2,7,14,19,24],
  #[1,2,7,14,18,24]]
def slot (t j : Nat) : Nat := (sectors[t]!)[j]!
def flatType (t : Nat) : Option Nat := (flatCells.find? (fun p => p.1 == t)).map Prod.snd
def isFlat (t : Nat) : Bool := (flatType t).isSome
def isWide (t j : Nat) : Bool :=
  match flatType t with
  | none => false
  | some q => j == q || j == 5-q
def incidence (u : Nat) : Nat :=
  ((List.range 160).flatMap (fun t => (List.range 6).map (slot t))).count u
def rest (u : Nat) : Nat :=
  (((List.range 160).filter (fun t => !isFlat t)).flatMap
    (fun t => (List.range 6).map (slot t))).count u
def marked (u : Nat) : Nat :=
  (flatCells.flatMap (fun (t,q) => [slot t q,slot t (5-q)])).count u
def restTable : Array Nat := #[5,145,124,9,9,8,6,116,11,5,12,11,64,10,65,40,18,17,58,17,5,60,10,6,69]
def markedTable : Array Nat := #[1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,1,1,1,1,0,1,0,0,1]
def vertexIndices : Array (Nat × Nat × Nat) := #[(3,4,5),(1,2,5),(0,2,4),(0,1,3)]
def vertexTriple (t v : Nat) : Nat × Nat × Nat :=
  let (a,b,c) := vertexIndices[v]!
  (slot t a,slot t b,slot t c)
def vertexBound (t v : Nat) : Bool :=
  if isFlat t then true else
    let (a,b,c) := vertexTriple t v
    let (x,y,z) := (restTable[a]!,restTable[b]!,restTable[c]!)
    let (p,q,r) := (2-markedTable[a]!,2-markedTable[b]!,2-markedTable[c]!)
    decide (0 < x ∧ 0 < y ∧ 0 < z ∧
      1860*(p*y*z+q*x*z+r*x*y) ≤ 1379*(x*y*z) ∧
      (697*p+481)*y*z+(697*q+481)*x*z+(697*r+481)*x*y ≤ 697*(x*y*z))
def slotAudit (i : Nat) : Bool :=
  (List.range 10).all (fun t => (List.range 6).all fun j => slot (i+t) j == literalSlot (i+t) j)
theorem literal_sector_block_0 : slotAudit 0 = true := by decide
theorem literal_sector_block_1 : slotAudit 10 = true := by decide
theorem literal_sector_block_2 : slotAudit 20 = true := by decide
theorem literal_sector_block_3 : slotAudit 30 = true := by decide
theorem literal_sector_block_4 : slotAudit 40 = true := by decide
theorem literal_sector_block_5 : slotAudit 50 = true := by decide
theorem literal_sector_block_6 : slotAudit 60 = true := by decide
theorem literal_sector_block_7 : slotAudit 70 = true := by decide
theorem literal_sector_block_8 : slotAudit 80 = true := by decide
theorem literal_sector_block_9 : slotAudit 90 = true := by decide
theorem literal_sector_block_10 : slotAudit 100 = true := by decide
theorem literal_sector_block_11 : slotAudit 110 = true := by decide
theorem literal_sector_block_12 : slotAudit 120 = true := by decide
theorem literal_sector_block_13 : slotAudit 130 = true := by decide
theorem literal_sector_block_14 : slotAudit 140 = true := by decide
theorem literal_sector_block_15 : slotAudit 150 = true := by decide
theorem exact_owner_totals :
    (List.range 25).all (fun u =>
      decide (rest u = restTable[u]! ∧ 0 < rest u ∧
        marked u = markedTable[u]! ∧ marked u ≤ 1 ∧
        incidence u = 2 * (orbitRows[u]!).2.2.length)) = true := by decide
theorem exact_vertex_slack :
    (List.range 160).all (fun t => (List.range 4).all (vertexBound t)) = true := by decide
theorem ten_distinct_flat_cells :
    flatCells.length = 10 ∧ (flatCells.map Prod.fst).Nodup := by decide

theorem cap_tight_corner :
    vertexTriple 0 1 = (2,6,20) ∧
    (restTable[2]!,restTable[6]!,restTable[20]!) = (124,6,5) ∧
    (markedTable[2]!,markedTable[6]!,markedTable[20]!) = (1,0,0) ∧
    1860 * (1*6*5+2*124*5+2*124*6) = 1379*(124*6*5) ∧
    (697+481)*6*5+(697*2+481)*124*5+(697*2+481)*124*6 =
      697*(124*6*5) := by decide

/-- Angles are expressed in units of pi; the reserved flat contribution and
remaining equal shares give precisely two at each edge. -/
theorem residual_equal_share (m d : ℚ) (hd : d ≠ 0) :
    m + d*((2-m)/d) = 2 := by field_simp; ring

theorem cross_multiply_vertex {x y z p q r : ℚ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 1860*(p*y*z+q*x*z+r*x*y) ≤ 1379*(x*y*z)) :
    p/x+q/y+r/z ≤ 1379/1860 := by
  have hden : 0 < x*y*z := by positivity
  apply (mul_le_mul_iff_right₀ hden).mp
  calc
    _ = p*y*z+q*x*z+r*x*y := by field_simp
    _ ≤ (1379/1860)*(x*y*z) := by linarith
    _ = (x*y*z)*(1379/1860) := by ring

theorem one_flat_share_bound (d r m : ℚ) (hd : 6 ≤ d)
    (hr : d-1 ≤ r) (hm : 0 ≤ m) (hu : m ≤ 1) :
    0 < (2-m)/r ∧ (2-m)/r ≤ (6/5)*(2/d) := by
  have hd0 : 0 < d := by linarith
  have hr0 : 0 < r := by linarith
  constructor
  · exact div_pos (by linarith) hr0
  · calc
      _ ≤ 2/r := div_le_div_of_nonneg_right (by linarith) hr0.le
      _ ≤ (6/5)*(2/d) := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hr0 hd0).mpr
        linarith only [hd,hr]

theorem one_flat_vertex_slack (x y z a b c : ℚ)
    (hx : x ≤ (6/5)*a) (hy : y ≤ (6/5)*b) (hz : z ≤ (6/5)*c)
    (h : a+b+c ≤ 23/30) : x+y+z ≤ 23/25 := by linarith

#print axioms one_flat_share_bound
#print axioms one_flat_vertex_slack
#print axioms literal_sector_block_15
#print axioms exact_owner_totals
#print axioms exact_vertex_slack
#print axioms ten_distinct_flat_cells
#print axioms residual_equal_share
#print axioms cross_multiply_vertex
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet.FixedCarrierFlatAngleWitness
