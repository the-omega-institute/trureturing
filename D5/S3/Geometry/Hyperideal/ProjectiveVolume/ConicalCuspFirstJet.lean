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
