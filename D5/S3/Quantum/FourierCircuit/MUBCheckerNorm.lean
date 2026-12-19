/- GID: D5/S3/Quantum/FourierCircuit/MUBCheckerNorm
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MUBCheckerNorm
   mirror-E: none(waiver:literal-signed-checkerboard-phase)
   anchors: []
   utility: none
   digest: A literal checkerboard phase equation forces a compact pair-radical scalar half norm to vanish. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace D5.S3.Quantum.FourierCircuit.MUBCheckerNorm

variable {K : Type*} [CommRing K]

/-- Norm in the pair-radical algebra, without requiring independent radicals. -/
def pairNorm (d a b c x y z : K) : K :=
  let l := d^2+a^2*x*y-b^2*x*z-c^2*y*z
  let m := 2*(d*a-b*c*z)
  l^2 - m^2*x*y

theorem pairNorm_signs (d a b c X Y Z : K) :
    pairNorm d a b c (X^2) (Y^2) (Z^2) =
      ((d+a*X*Y+b*X*Z+c*Y*Z)*(d+a*X*Y-b*X*Z-c*Y*Z))*
      ((d-a*X*Y+b*X*Z-c*Y*Z)*(d-a*X*Y-b*X*Z+c*Y*Z)) := by
  unfold pairNorm
  ring

theorem pairNorm_zero (d a b c X Y Z : K)
    (h : d+a*X*Y+b*X*Z+c*Y*Z=0) :
    pairNorm d a b c (X^2) (Y^2) (Z^2)=0 := by
  rw [pairNorm_signs, h, zero_mul, zero_mul]

/-- The checkerboard half norm, after collapsing simultaneous sign reversal
of the three internal radicals and then taking the four pair-radical signs. -/
def halfNorm (u v w x y z H t : K) : K :=
  let a := v*(w^2-z)
  let b := u*(w^2-z)
  let c := -2*w*u*v
  let e := 2*w
  let M := (u^2+x)*(v^2+y)*(w^2+z)^2
  let S := (H^2+t)^2
  pairNorm
    (S*(a^2*x+b^2*y+c^2*z+e^2*x*y*z)-4*H^2*t*M)
    (2*S*(a*b+c*e*z)) (2*S*(a*c+b*e*y)) (2*S*(b*c+a*e*x)) x y z

def mkC (u v : ℝ) : ℂ := ⟨u,v⟩

theorem collapsed_phase (u v w X Y Z H T : ℝ)
    (h : ((mkC u X)*(mkC v Y)*(star (mkC w Z))^2*(star (mkC H T))^2).im=0) :
    halfNorm u v w (X^2) (Y^2) (Z^2) H (T^2)=0 := by
  unfold halfNorm
  apply pairNorm_zero
  let A := ((mkC u X)*(mkC v Y)*(star (mkC w Z))^2).re
  let B := ((mkC u X)*(mkC v Y)*(star (mkC w Z))^2).im
  have hphase : B*(H^2-T^2) = 2*H*T*A := by
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.star_def,
      Complex.conj_im, Complex.conj_re, mkC] at h
    dsimp [A,B,mkC]
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.star_def,
      Complex.conj_im, Complex.conj_re]
    linear_combination h
  have hsum : A^2+B^2 = (u^2+X^2)*(v^2+Y^2)*(w^2+Z^2)^2 := by
    dsimp [A,B,mkC]
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.star_def,
      Complex.conj_im, Complex.conj_re]
    ring
  have hB : B = v*(w^2-Z^2)*X+u*(w^2-Z^2)*Y-2*w*u*v*Z+2*w*X*Y*Z := by
    dsimp [B,mkC]
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.star_def,
      Complex.conj_im, Complex.conj_re]
    ring
  have h2 := congrArg (fun q : ℝ => q^2) hphase
  have hcollapse : (H^2+T^2)^2*B^2 - 4*H^2*T^2*((u^2+X^2)*(v^2+Y^2)*(w^2+Z^2)^2)=0 := by
    linear_combination h2 + 4*H^2*T^2*hsum
  rw [hB] at hcollapse
  linear_combination hcollapse

/-- Literal numerator variables: a=A/(2R²), C=Cn/(2R²),
g=(1+C)/2, h=(a+C)/2, q=ag²-h². -/
def gNum (R C : ℝ) := 2*R^2+C
def hNum (R A C : ℝ) := 2*R*(A+C)
def qNum (R A C : ℝ) := 2*A*(gNum R C)^2 - (hNum R A C)^2

theorem sector_scaled (R A C a c g h q : ℝ)
    (ha : 2*R^2*a=A) (hc : 2*R^2*c=C)
    (hg : 2*g=1+c) (hh : 2*h=a+c) (hq : q=a*g^2-h^2) :
    4*R^2*g=gNum R C ∧ 8*R^3*h=hNum R A C ∧
      64*R^6*q=qNum R A C := by
  have h1 : 4*R^2*g=gNum R C := by
    unfold gNum
    linear_combination 2*R^2*hg + hc
  have h2 : 8*R^3*h=hNum R A C := by
    unfold hNum
    linear_combination 4*R^3*hh+2*R*ha+2*R*hc
  refine ⟨h1,h2,?_⟩
  unfold qNum
  rw [← h1,← h2,← ha,hq]
  ring

theorem crossing_scaled (R Gi Gl Gj gi gl gj h t : ℝ)
    (hi : 4*R^2*gi=Gi) (hl : 4*R^2*gl=Gl) (hj : 4*R^2*gj=Gj)
    (hh : 2*h=gi*gl-gj*(gi+gl)) (ht : t=gj^2*gi*gl-h^2) :
    32*R^4*h=Gi*Gl-Gj*(Gi+Gl) ∧
      1024*R^8*t=4*Gj^2*Gi*Gl-(Gi*Gl-Gj*(Gi+Gl))^2 := by
  rw [← hi,← hl,← hj]
  have h1 : 32*R^4*h=(4*R^2*gi)*(4*R^2*gl)-(4*R^2*gj)*((4*R^2*gi)+(4*R^2*gl)) := by
    linear_combination 16*R^4*hh
  refine ⟨h1,?_⟩
  rw [← h1,ht]
  ring

theorem scale_zero_phase (u v w X Y Z H T k l : ℝ)
    (h : ((mkC u X)*(mkC v Y)*(star (mkC w Z))^2*(star (mkC H T))^2).im=0) :
    ((mkC (k*u) (k*X))*(mkC (k*v) (k*Y))*
      (star (mkC (k*w) (k*Z)))^2*(star (mkC (l*H) (l*T)))^2).im=0 := by
  simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_im, Complex.conj_re, mkC] at h ⊢
  linear_combination k^4*l^2*h


def denominator (r : ℝ) := r^2+r+1

def massNumerator (r : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then 3*r^2 else if i=1 then 3*r^2*(r+1)^2 else 3*(r+1)^2

def shiftNumerator (m r : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then 3*m*r*(r+1) else if i=1 then 3*m*r^2*(r+1)
  else -3*m*r*(r+1)^2

/-- The integer polynomial skeleton of the phase obstruction for any supplied
choice of order (remaining slots i,l, squared slot j). -/
def chartHalfNorm (m r : ℝ) (i l j : Fin 3) : ℝ :=
  let R := denominator r
  let a := massNumerator r
  let c := shiftNumerator m r
  let G (i : Fin 3) := gNum R (c i)
  let H := G i*G l-G j*(G i+G l)
  halfNorm (hNum R (a i) (c i)) (hNum R (a l) (c l)) (hNum R (a j) (c j))
    (qNum R (a i) (c i)) (qNum R (a l) (c l)) (qNum R (a j) (c j))
    H (4*(G j)^2*G i*G l-H^2)

theorem chart_phase_forces_polynomial (m r : ℝ) (i l j : Fin 3)
    (a c g h q X : Fin 3 → ℝ) (H T : ℝ)
    (ha : ∀ s, 2*(denominator r)^2*a s=massNumerator r s)
    (hc : ∀ s, 2*(denominator r)^2*c s=shiftNumerator m r s)
    (hg : ∀ s, 2*g s=1+c s) (hh : ∀ s, 2*h s=a s+c s)
    (hq : ∀ s, q s=a s*(g s)^2-(h s)^2)
    (hx : ∀ s, (X s)^2=q s)
    (hH : 2*H=g i*g l-g j*(g i+g l))
    (hT : T^2=(g j)^2*g i*g l-H^2)
    (hφ : ((mkC (h i) (X i))*(mkC (h l) (X l))*
        (star (mkC (h j) (X j)))^2*(star (mkC H T))^2).im=0) :
    chartHalfNorm m r i l j=0 := by
  let R := denominator r
  have hs (s : Fin 3) := sector_scaled R (massNumerator r s) (shiftNumerator m r s)
    (a s) (c s) (g s) (h s) (q s) (ha s) (hc s) (hg s) (hh s) (hq s)
  have Hs := crossing_scaled R _ _ _ (g i) (g l) (g j) H (T^2)
    (hs i).1 (hs l).1 (hs j).1 hH hT
  have Xs (s : Fin 3) : ((8*R^3)*(X s))^2 = qNum R (massNumerator r s) (shiftNumerator m r s) := by
    calc
      _ = 64*R^6*q s := by rw [← hx s]; ring
      _ = _ := (hs s).2.2
  have Ts : ((32*R^4)*T)^2 = _ := calc
    _ = 1024*R^8*T^2 := by ring
    _ = _ := Hs.2
  have hφ' := scale_zero_phase _ _ _ _ _ _ _ _ (8*R^3) (32*R^4) hφ
  have hz := collapsed_phase _ _ _ _ _ _ _ _ hφ'
  rw [(hs i).2.1,(hs l).2.1,(hs j).2.1,Xs i,Xs l,Xs j,Hs.1,Ts] at hz
  exact hz


end D5.S3.Quantum.FourierCircuit.MUBCheckerNorm
#print axioms D5.S3.Quantum.FourierCircuit.MUBCheckerNorm.collapsed_phase

#print axioms D5.S3.Quantum.FourierCircuit.MUBCheckerNorm.sector_scaled
#print axioms D5.S3.Quantum.FourierCircuit.MUBCheckerNorm.crossing_scaled
#print axioms D5.S3.Quantum.FourierCircuit.MUBCheckerNorm.scale_zero_phase

#print axioms D5.S3.Quantum.FourierCircuit.MUBCheckerNorm.chart_phase_forces_polynomial
