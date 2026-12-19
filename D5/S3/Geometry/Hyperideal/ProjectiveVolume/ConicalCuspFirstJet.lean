/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet
   mirror-E: none(waiver:regular-hyperideal-cusp-specialization)
   anchors: []
   utility: none
   digest: First jet of the actual two-reflection regular edge return at its ideal cusp. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.LinearAlgebra.Matrix.Adjugate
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
private theorem physical_first_reflection (tau T X Y Z : ℝ) (he : 3-tau^2 ≠ 0) :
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
private theorem physical_second_reflection (tau T X Y Z : ℝ) (he : 3-tau^2 ≠ 0) :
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
private def coeff (P Q : Screen) : Screen := add (dot P (jet 1)) (dot Q (shear 1))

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

/-- Multiplication of the constant and linear terms of the return. -/
private def powers : ℕ → Screen × Screen
  | 0 => (identity,zero)
  | n+1 => (dot (powers n).1 (shear 1), coeff (powers n).1 (powers n).2)

/-- The actual 2m-sector return has a cubic first deformation in its translation entry. -/
private theorem star_return_first_jet (m : ℕ) :
    powers m = (shear m,jet m) := by
  induction m with
  | zero => norm_num [powers,identity,zero,shear,jet]
  | succ m ih =>
    simp only [powers,ih,Nat.cast_succ]
    congr 1 <;> apply Screen.ext <;> simp [coeff,dot,add,shear,jet] <;> ring

private theorem axis_cap_intersections (tau T X U V : ℝ) (hX : X=tau*T) (hU : U=0) :
    T-tau*X+tau*V = (1-tau^2)*T+tau*V ∧
    T-tau*X-tau*V = (1-tau^2)*T-tau*V ∧
    -T^2+X^2+(U^2+V^2)/2 = -(1-tau^2)*T^2+V^2/2 := by
  rw [hX,hU]
  refine ⟨?_,?_,?_⟩ <;> ring


/-- The two physical cap endpoints have opposite V and are unit future vectors.
This makes the Lorentz distance on the regular axis explicit in terms of its
measured face angle cosine, rather than a limit with uncontrolled scale. -/
private theorem regular_axis_length_angle (tau T V : ℝ)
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


/-- The negative Lorentz pairing of opposite regular axial endpoints. -/
theorem regular_axis_cap_pairing (tau T X U V : ℝ)
    (hX : X = tau * T) (hU : U = 0)
    (hcap : T - tau * X - tau * V = 0)
    (hunit : -T ^ 2 + X ^ 2 + (U ^ 2 + V ^ 2) / 2 = -1) :
    T ^ 2 - X ^ 2 + V ^ 2 / 2 = c (1 - tau ^ 2) / (2 * c (1 - tau ^ 2) - 1) := by
  obtain ⟨_, hplane, hnorm⟩ := axis_cap_intersections tau T X U V hX hU
  rw [hplane] at hcap
  rw [hnorm] at hunit
  have hV : tau * V = (1 - tau ^ 2) * T := by linarith only [hcap]
  have hHigh : tau ^ 2 < 1 := by
    by_contra! hn
    nlinarith only [hunit, sq_nonneg V,
      mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg T)]
  have hTau : tau ≠ 0 := by
    intro hz
    subst tau
    norm_num at hV hunit
    rw [← hV] at hunit
    nlinarith only [hunit, sq_nonneg V]
  have hSq := congrArg (fun x : ℝ => x ^ 2) hV
  have hBalance : (1 - tau ^ 2) * (3 * tau ^ 2 - 1) * T ^ 2 = 2 * tau ^ 2 := by
    have hn := congrArg (fun x : ℝ => 2 * tau ^ 2 * x) hunit
    nlinarith only [hSq, hn]
  have hLow : 1 < 3 * tau ^ 2 := by
    by_contra! hn
    have hn' : 0 ≤ (1 - tau ^ 2) * (1 - 3 * tau ^ 2) * T ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hHigh.le) (sub_nonneg.mpr hn)) (sq_nonneg T)
    nlinarith only [hBalance, hn', sq_pos_of_ne_zero hTau]
  calc
    _ = (1 - tau ^ 2) * T ^ 2 + V ^ 2 / 2 := by rw [hX]; ring
    _ = _ := regular_axis_length_angle tau T V hLow hHigh hV hunit

/-- Renormalizing W by the vanishing normal scale gives an exact Euclidean rotation.
Its conjugating scale r²=ε/2 is the only singular step at the cusp. -/
theorem rotation_conjugate (e r w u : ℝ) (hr : r ≠ 0)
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
  have he : 0 < e := by nlinarith only [hhalf, sq_pos_of_ne_zero hr]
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
  · field_simp [hr]
    ring
  · ring

#print axioms rotation_conjugate
#print axioms regular_axis_length_angle
#print axioms physical_first_reflection
#print axioms physical_second_reflection
#print axioms exact_pair_remainder
#print axioms star_return_first_jet

private def HasScreenJet (f : ℝ → Screen) (v d : Screen) : Prop :=
  f 0 = v ∧ HasDerivAt (fun e => (f e).a) d.a 0 ∧
    HasDerivAt (fun e => (f e).b) d.b 0 ∧
    HasDerivAt (fun e => (f e).c) d.c 0 ∧
    HasDerivAt (fun e => (f e).d) d.d 0

private theorem dot_hasScreenJet {f g : ℝ → Screen} {fv fd gv gd : Screen}
    (hf : HasScreenJet f fv fd) (hg : HasScreenJet g gv gd) :
    HasScreenJet (fun e => dot (f e) (g e)) (dot fv gv)
      (add (dot fv gd) (dot fd gv)) := by
  rcases hf with ⟨hf0, hfa, hfb, hfc, hfd⟩
  rcases hg with ⟨hg0, hga, hgb, hgc, hgd⟩
  refine ⟨by dsimp only; rw [hf0, hg0], ?_, ?_, ?_, ?_⟩
  · convert (HasDerivAt.fun_add (HasDerivAt.fun_mul hfa hga) (HasDerivAt.fun_mul hfb hgc)) using 1 <;>
      simp only [dot, add, hf0, hg0] <;> ring
  · convert (HasDerivAt.fun_add (HasDerivAt.fun_mul hfa hgb) (HasDerivAt.fun_mul hfb hgd)) using 1 <;>
      simp only [dot, add, hf0, hg0] <;> ring
  · convert (HasDerivAt.fun_add (HasDerivAt.fun_mul hfc hga) (HasDerivAt.fun_mul hfd hgc)) using 1 <;>
      simp only [dot, add, hf0, hg0] <;> ring
  · convert (HasDerivAt.fun_add (HasDerivAt.fun_mul hfc hgb) (HasDerivAt.fun_mul hfd hgd)) using 1 <;>
      simp only [dot, add, hf0, hg0] <;> ring

private theorem deriv_from_quadratic_remainder {f g : ℝ → ℝ} (v slope : ℝ)
    (hg : DifferentiableAt ℝ g 0)
    (hEq : ∀ e, 2 + e ≠ 0 → f e = v + slope * e + e ^ 2 * g e) :
    HasDerivAt f slope 0 := by
  have hz : HasDerivAt (fun e : ℝ => e ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ))
  have hrem := HasDerivAt.fun_mul hz hg.hasDerivAt
  have hmain := HasDerivAt.fun_add
    (HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) v) (hasDerivAt_const_mul slope)) hrem
  have hlinear : HasDerivAt (fun e => v + slope * e + e ^ 2 * g e) slope 0 := by
    simpa using hmain
  have hden : ContinuousAt (fun e : ℝ => 2 + e) 0 := by fun_prop
  apply hlinear.congr_of_eventuallyEq
  filter_upwards [hden.eventually_ne (by norm_num : (fun e : ℝ => 2 + e) 0 ≠ 0)] with e hne
  exact hEq e hne

/-- The ordered product of the rational two-reflection screen maps at parameter e. -/
def actualScreenReturn : ℕ → ℝ → Screen
  | 0, _ => identity
  | n + 1, e => dot (actualScreenReturn n e) (dot (firstReflection e) (secondReflection e))

private theorem pair_hasScreenJet :
    HasScreenJet (fun e => dot (firstReflection e) (secondReflection e)) (shear 1) (jet 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Screen.ext <;> norm_num [dot, firstReflection, secondReflection, c, x, h, shear]
  · have hD := deriv_from_quadratic_remainder
      (f := fun e => (dot (firstReflection e) (secondReflection e)).a) (g := fun e => (16 + 4 * e) / (2 + e) ^ 2)
      1 (-4) (by fun_prop (disch := norm_num))
      (fun e he => by simpa only [sub_eq_add_neg, neg_mul, mul_div_assoc] using (exact_pair_remainder e he).1)
    simpa [jet] using hD
  · have hD := deriv_from_quadratic_remainder
      (f := fun e => (dot (firstReflection e) (secondReflection e)).b) (g := fun e => (12 + 2 * e) / (2 + e) ^ 2)
      0 (-2) (by fun_prop (disch := norm_num))
      (fun e he => by simpa [mul_div_assoc] using (exact_pair_remainder e he).2.1)
    simpa [jet] using hD
  · have hD := deriv_from_quadratic_remainder
      (f := fun e => (dot (firstReflection e) (secondReflection e)).c) (g := fun e => (20 + 6 * e) / (2 + e) ^ 2)
      4 (-6) (by fun_prop (disch := norm_num))
      (fun e he => by simpa only [sub_eq_add_neg, neg_mul, mul_div_assoc] using (exact_pair_remainder e he).2.2.1)
    norm_num [jet] at hD ⊢
    exact hD
  · have hD := deriv_from_quadratic_remainder
      (f := fun e => (dot (firstReflection e) (secondReflection e)).d) (g := fun e => (16 + 4 * e) / (2 + e) ^ 2)
      1 (-4) (by fun_prop (disch := norm_num))
      (fun e he => by simpa only [sub_eq_add_neg, neg_mul, mul_div_assoc] using (exact_pair_remainder e he).2.2.2)
    simpa [jet] using hD

private theorem return_hasScreenJet (m : ℕ) :
    HasScreenJet (actualScreenReturn m) (powers m).1 (powers m).2 := by
  induction m with
  | zero =>
    exact ⟨rfl, hasDerivAt_const _ _, hasDerivAt_const _ _,
      hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ m ih => exact dot_hasScreenJet ih pair_hasScreenJet

/-- The rational extension of the ordered reflection return has this value and
entrywise derivative at the cusp parameter e = 0. -/
theorem actualScreenReturn_hasDerivAt (m : ℕ) :
    actualScreenReturn m 0 = shear m ∧
    HasDerivAt (fun e => (actualScreenReturn m e).a) (jet m).a 0 ∧
    HasDerivAt (fun e => (actualScreenReturn m e).b) (jet m).b 0 ∧
    HasDerivAt (fun e => (actualScreenReturn m e).c) (jet m).c 0 ∧
    HasDerivAt (fun e => (actualScreenReturn m e).d) (jet m).d 0 := by
  have h := return_hasScreenJet m
  rw [star_return_first_jet] at h
  exact h

/-- Coordinates in the unnormalized Lorentz chart of the two active faces. -/
structure LorentzPoint where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def screenCoordinates (tau : ℝ) (p : LorentzPoint) : ℝ × ℝ :=
  (tau * p.t - p.x, p.y + p.z)

def screenAction (s : Screen) (p : ℝ × ℝ) : ℝ × ℝ :=
  (s.a * p.1 + s.b * p.2, s.c * p.1 + s.d * p.2)

private theorem screenAction_dot (s t : Screen) (p : ℝ × ℝ) :
    screenAction (dot s t) p = screenAction s (screenAction t p) := by
  simp only [screenAction, dot, Prod.mk.injEq]
  constructor <;> ring

private def physicalReflection (tau sign : ℝ) (p : LorentzPoint) : LorentzPoint :=
  let k := 2 * (-tau * p.t + p.x + sign * p.y + sign * p.z) / (3 - tau ^ 2)
  ⟨p.t - k * tau, p.x - k, p.y - k * sign, p.z - k * sign⟩

/-- One positive-face reflection after the negative-face reflection. -/
def physicalPair (tau : ℝ) (p : LorentzPoint) : LorentzPoint :=
  physicalReflection tau 1 (physicalReflection tau (-1) p)

private theorem first_face_action (tau : ℝ) (hp : 3 - tau ^ 2 ≠ 0) (p : LorentzPoint) :
    screenCoordinates tau (physicalReflection tau 1 p) =
      screenAction (firstReflection (1 - tau ^ 2)) (screenCoordinates tau p) := by
  have h := physical_first_reflection tau p.t p.x p.y p.z hp
  apply Prod.ext
  · simpa [screenCoordinates, physicalReflection, screenAction, firstReflection, sub_eq_add_neg] using h.1
  · simpa [screenCoordinates, physicalReflection, screenAction, firstReflection, sub_eq_add_neg] using h.2

private theorem second_face_action (tau : ℝ) (hp : 3 - tau ^ 2 ≠ 0) (p : LorentzPoint) :
    screenCoordinates tau (physicalReflection tau (-1) p) =
      screenAction (secondReflection (1 - tau ^ 2)) (screenCoordinates tau p) := by
  have h := physical_second_reflection tau p.t p.x p.y p.z hp
  apply Prod.ext
  · simpa [screenCoordinates, physicalReflection, screenAction, secondReflection, sub_eq_add_neg] using h.1
  · simpa [screenCoordinates, physicalReflection, screenAction, secondReflection, sub_eq_add_neg] using h.2

private theorem physicalPair_action (tau : ℝ) (hp : 3 - tau ^ 2 ≠ 0) (p : LorentzPoint) :
    screenCoordinates tau (physicalPair tau p) =
      screenAction (dot (firstReflection (1 - tau ^ 2)) (secondReflection (1 - tau ^ 2)))
        (screenCoordinates tau p) := by
  rw [physicalPair, first_face_action tau hp, second_face_action tau hp, screenAction_dot]

/-- The actual iterated physical return projects to the rational product
whose cusp derivative is computed by the screen theorem. -/
theorem physicalReturn_screenAction (m : ℕ) (tau : ℝ) (hp : 3 - tau ^ 2 ≠ 0)
    (p : LorentzPoint) :
    screenCoordinates tau ((physicalPair tau)^[m] p) =
      screenAction (actualScreenReturn m (1 - tau ^ 2)) (screenCoordinates tau p) := by
  induction m generalizing p with
  | zero => simp [actualScreenReturn, screenAction, identity]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, actualScreenReturn, screenAction_dot, physicalPair_action tau hp]


/-- The two coordinates complementary to the normal screen. -/
def axialCoordinates (tau : ℝ) (p : LorentzPoint) : ℝ × ℝ :=
  (p.t - tau * p.x, p.y - p.z)

private theorem physicalReflection_axialCoordinates (tau sign : ℝ) (p : LorentzPoint) :
    axialCoordinates tau (physicalReflection tau sign p) = axialCoordinates tau p := by
  simp only [axialCoordinates, physicalReflection, Prod.mk.injEq]
  constructor <;> ring

/-- Both axial coordinates are fixed by every iterated physical pair. -/
theorem physicalReturn_axialCoordinates (m : ℕ) (tau : ℝ) (p : LorentzPoint) :
    axialCoordinates tau ((physicalPair tau)^[m] p) = axialCoordinates tau p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, physicalPair,
      physicalReflection_axialCoordinates, physicalReflection_axialCoordinates]

#print axioms regular_axis_cap_pairing
#print axioms physicalReturn_axialCoordinates

#print axioms actualScreenReturn_hasDerivAt
#print axioms physicalReturn_screenAction

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.ConicalCuspFirstJet
