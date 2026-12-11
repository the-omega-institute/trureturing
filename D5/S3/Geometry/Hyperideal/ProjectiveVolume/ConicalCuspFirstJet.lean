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
