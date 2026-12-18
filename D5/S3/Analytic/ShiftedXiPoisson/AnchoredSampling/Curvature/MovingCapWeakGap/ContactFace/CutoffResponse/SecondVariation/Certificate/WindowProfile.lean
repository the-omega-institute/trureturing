/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/WindowProfile
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Window Profile for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.WindowTaylor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.RotatedChart

open Real
namespace NymanTaylor
namespace WindowProfile

private abbrev Jet (dimension : ℕ) := WindowTaylor dimension 5

variable {dimension : ℕ}

local instance (n : ℕ) : OfNat (Jet dimension) n := ⟨
  WindowTaylor.pack (CheckableTaylor.literal n (constantBounds n) (by exact_mod_cast constantBounds_sound (n : ℚ)))⟩
local instance : Add (Jet dimension) := ⟨fun x y => WindowTaylor.pack (x.unpack.add y.unpack 112)⟩
local instance : Sub (Jet dimension) := ⟨fun x y => WindowTaylor.pack (x.unpack.sub y.unpack 112)⟩
local instance : Mul (Jet dimension) := ⟨fun x y => WindowTaylor.pack (x.unpack.mul y.unpack 112)⟩
local instance : Div (Jet dimension) := ⟨fun x y => x * WindowTaylor.pack (y.unpack.inv (by decide) 112)⟩
local instance : Neg (Jet dimension) := ⟨fun x => 0-x⟩
private def power : Jet dimension → ℕ → Jet dimension
  | _, 0 => 1
  | x, j+1 => power x j * x
local instance : Pow (Jet dimension) ℕ := ⟨power⟩

private def sqrt (x : Jet dimension) : Jet dimension := WindowTaylor.pack (x.unpack.sqrt (by decide) 112)

def regularizedOuter (c m g a b : (Jet dimension)) : (Jet dimension) :=
  let lower := m-g
  let upper := m+g
  let denominator := upper*upper*(2-c*upper)*(2-c*lower-c*upper)
  let numerator := (1-c*lower)^2+3
  let numeratorFirst := -2*c*a*(1-c*lower)
  let numeratorSecond := 2*(c*a)^2
  let slopes := b/upper+b/upper+(-c*b)/(2-c*upper)+(-c*a-c*b)/(2-c*lower-c*upper)
  let slopesSq := (b/upper)^2+(b/upper)^2+((-c*b)/(2-c*upper))^2+
    ((-c*a-c*b)/(2-c*lower-c*upper))^2
  let first := (numeratorFirst-numerator*slopes)/denominator
  let second := (numeratorSecond-2*numeratorFirst*slopes+numerator*(slopes^2+slopesSq))/denominator
  let direction := (b-a)/2
  g^2/2*second-g*direction*first+direction^2*(numerator/denominator)

def radial (c rho m : (Jet dimension)) : (Jet dimension) :=
  let u (x : (Jet dimension)) := (1-x)*x^5
  let p := 8-7*rho+6*rho^2
  let h := c*m-rho
  c^7*(6*u rho-p*(10*rho^3-15*rho^4)+
      p*h*((20*rho^3-10*rho^2)+(15*rho^2-5*rho)*h+(6*rho-1)*h^2+h^3))/(2*u rho*u (c*m))

def gapCoefficient (c m g : (Jet dimension)) : (Jet dimension) :=
  let x := c*m
  let s := g^2/m^2
  let p := 6*x^2-7*x+8
  (60*x^2-66*x+72+(6*x^2-3*x-6*p)*s+4*p*s^2-p*s^3)/(2*m^7*(1-x)*(1-s)^4)

def separation (c m g : (Jet dimension)) : (Jet dimension) :=
  let x := c*m
  let j := g/m
  let mean := j^6*x^3+6*j^4*x^4-22*j^4*x^3+18*j^4*x^2-j^4*x+
    36*j^2*x^4-99*j^2*x^3+108*j^2*x^2-74*j^2*x+24*j^2+
    6*x^4-24*x^3+66*x^2-69*x+24
  let gap := (1-x)^2*(6*j^4*x^2-3*j^4*x+36*j^2*x^2-38*j^2*x+40*j^2+6*x^2-7*x+8)
  let denominator := 2*(m^5*(1-x)^3*(1-j^2)^4)
  mean/denominator-gap/denominator

def scaledMixed (rho c t w r q : (Jet dimension)) : (Jet dimension) :=
  let u := c*(q-w)
  let m := 1-t*q
  let x := c*m
  let j := t*r/m
  let a := -76+106*rho-72*rho^2-(53-72*rho)*t*u-24*(t*u)^2
  let k := 24*x^3-42*x^2+20*x-8
  r*(u*a+t*r^2*k/m^2-t^3*r^4*x^2/m^4)/(2*m^6*(1-x)^2*(1-j^2)^4)

def capData (rhoE e t w r q : Jet dimension) :
    Jet dimension × Jet dimension × Jet dimension × Jet dimension × Jet dimension × Jet dimension :=
  let c := rhoE/(1-t*w)
  let m := 1-t*q
  let g := t*r
  let Rg := regularizedOuter c m g (-e) e
  let Rm := regularizedOuter c m g e e
  let Rl := regularizedOuter c m g 1 0
  let Ru := regularizedOuter c m g 0 1
  let mixed := scaledMixed rhoE c t w r q+(Ru-Rl)/(2*r^3)
  let sep := separation c m g+t^2*(Rm-Rg)/r^3
  let eig := sqrt (sep^2+4*(t^2*mixed)^2)
  let gain := 2*mixed^2/(eig+sep)
  let profile := r^2*gapCoefficient c m g+(q-w)^2*radial c rhoE m+Rg/r^3-t^2*gain
  let axisGap := sep+t^4*gain
  let axisNorm := sqrt ((t^2*mixed)^2+axisGap^2)
  (profile, mixed, sep, eig, -mixed/axisNorm, axisGap/axisNorm)

def profile (rho k e : Jet 4) : Jet 4 :=
  (capData rho e (WindowTaylor.pack (.coordinate 0)) (k + WindowTaylor.pack (.coordinate 1)) (k + WindowTaylor.pack (.coordinate 2)) (k + WindowTaylor.pack (.coordinate 3))).1

set_option maxRecDepth 4096 in
theorem profile_expression {rho k : ℝ} {R K E : Bounds}
    (hr : R.Holds rho) (hk : K.Holds k) (he : E.Holds (√(2:ℝ)/2)) :
    (profile (WindowTaylor.pack (.literal rho R hr)) (WindowTaylor.pack (.literal k K hk))
      (WindowTaylor.pack (.literal (√(2:ℝ)/2) E he))).expression =
      profileExpression rho k := rfl

def rotatedData (rho e t w r q a b : Jet dimension) :
    Jet dimension × Jet dimension × Jet dimension :=
  let ref := capData rho e t w r q
  let sample := capData rho e t w a b
  let (p, mixed, sep, eig, u, v) := sample
  let ix := ref.2.2.2.2.1
  let iy := ref.2.2.2.2.2
  let contrast := u*iy-v*ix
  (p-ref.1+t^2*eig*contrast^2, -sep*ix*iy+mixed*((t^2*ix)^2-iy^2),
    sep*(iy^2-(t^2*ix)^2)-4*t^4*mixed*ix*iy)

def spatial (rho k e v₁ v₂ : Jet 7) : Jet 7 × Jet 7 × Jet 7 :=
  let t := WindowTaylor.pack (.coordinate 0)
  let w := k+WindowTaylor.pack (.coordinate 1)
  let x := k+WindowTaylor.pack (.coordinate 2)
  let y := k+WindowTaylor.pack (.coordinate 3)
  let u := v₁+WindowTaylor.pack (.coordinate 4)
  let z := v₂+WindowTaylor.pack (.coordinate 5)
  let offset := WindowTaylor.pack (.coordinate 6)
  rotatedData rho e t w x y (x+offset*u) (y+offset*z)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem spatial_expression {rho k : ℝ} {v : ℝ × ℝ} {R K E U Z : Bounds}
    (hr : R.Holds rho) (hk : K.Holds k) (he : E.Holds (√(2:ℝ)/2))
    (hu : U.Holds v.1) (hz : Z.Holds v.2) :
    let D := spatial (WindowTaylor.pack (.literal rho R hr)) (WindowTaylor.pack (.literal k K hk))
      (WindowTaylor.pack (.literal (√(2:ℝ)/2) E he)) (WindowTaylor.pack (.literal v.1 U hu))
      (WindowTaylor.pack (.literal v.2 Z hz))
    (D.1.expression,D.2.1.expression,D.2.2.expression) = spatialExpression rho k v := rfl


end WindowProfile
end NymanTaylor
