/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale
   mirror-E: none(waiver:exact-double-swap-scale-certificate)
   anchors: []
   utility: none
   digest: The reflected phase signal and nonzero double-swap scale polynomial at every physical overlap split. -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The four reduced observations in the actual double-swap phase gauge. -/
structure Lanes (R : Type*) where
  a : R
  b : R
  x : R
  y : R

def reflectedLanes (g c s d t : R) : Lanes R :=
  ⟨2*g*s^2, 2*g*t^2, g*(1-c*d-s*t), g*(1-c*d+s*t)⟩

def centerGap (L : Lanes R) : R := 2*(L.x+L.y)-L.a-L.b

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem crossDifference (g c s d t : R) :
    let L := reflectedLanes g c s d t
    (L.y-L.x)^2=L.a*L.b := by
  dsimp [reflectedLanes]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem centerGap_factor (g c s d t : R)
    (h1 : c^2+s^2=1) (h2 : d^2+t^2=1) :
    centerGap (reflectedLanes g c s d t) = 2*g*(c-d)^2 := by
  dsimp [centerGap, reflectedLanes]
  calc
    _ = 2*g*(c-d)^2+2*g*((1-(c^2+s^2))+(1-(d^2+t^2))) := by ring
    _ = _ := by rw [h1,h2]; ring

theorem centerGap_pos (g c s d t : R) (h1 : c^2+s^2=1)
    (h2 : d^2+t^2=1) (hg : 0<g) (hcd : c≠d) :
    0<centerGap (reflectedLanes g c s d t) := by
  rw [centerGap_factor g c s d t h1 h2]
  exact mul_pos (mul_pos (by norm_num) hg) (sq_pos_of_ne_zero (sub_ne_zero.mpr hcd))

theorem centerGap_readout (g c s d t : R)
    (h1 : c^2+s^2=1) (h2 : d^2+t^2=1) :
    let L := reflectedLanes g c s d t
    g * centerGap L = 2*L.x*L.y := by
  dsimp only
  rw [centerGap_factor g c s d t h1 h2]
  dsimp [reflectedLanes]
  calc
    _ = 2*(g*(1-c*d-s*t))*(g*(1-c*d+s*t)) -
      2*g^2*((1-c^2)*(1-d^2)-s^2*t^2) := by ring
    _ = _ := by rw [show 1-c^2=s^2 by linarith, show 1-d^2=t^2 by linarith]; ring

theorem reflectedSignal_recovery (g c s d t : R) (h1 : c^2+s^2=1)
    (h2 : d^2+t^2=1) (hg : 0<g) (hcd : c≠d) :
    let L := reflectedLanes g c s d t
    g = (2*L.x*L.y)/centerGap L := by
  dsimp only
  exact (eq_div_iff (ne_of_gt (centerGap_pos g c s d t h1 h2 hg hcd))).2
    (centerGap_readout g c s d t h1 h2)

/-- On the physical subquarter interval this recovers the actual δ, not just γ. -/
theorem delta_unique {d e : R} (hd : d<1/4) (he : e<1/4)
    (h : 2*d*(1-d)=2*e*(1-e)) : d=e := by
  have h1 : 0 < 1-d-e := by linarith
  have hh : (d-e)*(1-d-e)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (ne_of_gt h1))

def quad (A B C x : R) : R := A*x^2+B*x+C

/-- Three distinct roots force all coefficients to vanish. Handles the degree drop. -/
theorem quad_three_distinct {A B C x y z : R}
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : quad A B C x=0) (hy : quad A B C y=0) (hz : quad A B C z=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  unfold quad at hx hy hz
  have hfac1 : (x-y)*(A*(x+y)+B)=0 := by
    linarith only [show (x-y)*(A*(x+y)+B) =
      (A*x^2+B*x+C)-(A*y^2+B*y+C) by ring, hx, hy]
  have hfac2 : (x-z)*(A*(x+z)+B)=0 := by
    linarith only [show (x-z)*(A*(x+z)+B) =
      (A*x^2+B*x+C)-(A*z^2+B*z+C) by ring, hx, hz]
  have h1 := (mul_eq_zero.mp hfac1).resolve_left (sub_ne_zero.mpr hxy)
  have h2 := (mul_eq_zero.mp hfac2).resolve_left (sub_ne_zero.mpr hxz)
  have hA : A*(y-z)=0 := by linarith only [show A*(y-z) = (A*(x+y)+B)-(A*(x+z)+B) by ring, h1, h2]
  have hA' := (mul_eq_zero.mp hA).resolve_right (sub_ne_zero.mpr hyz)
  have hB : B=0 := by simpa [hA'] using h1
  exact ⟨hA',hB,by simpa [hA',hB] using hx⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- At fixed positive ratio u/v, the cross condition is literally quadratic in uv. -/
theorem splitCoefficients (a b c d u v r k j m n : R)
    (hu : u^2=r*k) (hv : v^2=j*k) :
    (c+d*k)^2 - (a+b*u^2)*(m+n*v^2) =
    quad (d^2-b*r*n*j) (2*c*d-a*n*j-b*r*m) (c^2-a*m) k := by
  rw [hu,hv]
  unfold quad
  ring

/-- A line through determinant-one real forms has strictly negative leading
determinant if its direction is orthogonal to a real SPD intensity. -/
theorem detDirection_neg (a b c x y z : R) (ha : 0<a)
    (hdet : 0<a*c-b^2) (horth : a*x+2*b*y+c*z=0)
    (hne : y≠0 ∨ z≠0) : x*z-y^2<0 := by
  have h : a^2*(x*z-y^2) =
      -((a*y+b*z)^2+(a*c-b^2)*z^2) := by
    calc
      _ = a*z*(a*x+2*b*y+c*z)-((a*y+b*z)^2+(a*c-b^2)*z^2) := by ring
      _ = _ := by rw [horth]; ring
  have hp : 0 < (a*y+b*z)^2+(a*c-b^2)*z^2 := by
    by_cases hz : z=0
    · have hy := hne.resolve_right (not_not_intro hz)
      simp [hz]
      exact sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt ha) hy)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hz))
  by_contra! hn
  have hnon := mul_nonneg (sq_nonneg a) hn
  linarith

/-- The actual four source overlaps preclude an identically zero scale
polynomial. U and V are the two reflection-pair squared overlaps; z and
w are respectively the sum and positive difference of the cross overlaps. -/
theorem physicalScalePolynomial (U V z w r j : R)
    (hU : 1/4<U) (hU1 : U<1) (hV : 1/4<V) (hV1 : V<1)
    (hw : 0<w) (hz : w+1/2<z)
    (hw2 : w^2=(1-U)*(1-V)) (hr : 0<r) (hj : 0<j) (hrj : r*j=1) :
    let a := 1-4*U^2
    let m := 1-4*V^2
    let b := 4*U^2*(1-U)
    let n := 4*V^2*(1-V)
    let c := 4*w*z
    let d := w*(3*z^2+w^2-4*z)
    ¬ (d^2-b*r*n*j=0 ∧ 2*c*d-a*n*j-b*r*m=0 ∧ c^2-a*m=0) := by
  dsimp only
  let a := 1-4*U^2
  let m := 1-4*V^2
  let b := 4*U^2*(1-U)
  let n := 4*V^2*(1-V)
  let c := 4*w*z
  let d := w*(3*z^2+w^2-4*z)
  change ¬ (d^2-b*r*n*j=0 ∧ 2*c*d-a*n*j-b*r*m=0 ∧ c^2-a*m=0)
  rintro ⟨hq,hl,hc⟩
  have hz0 : 0<z := by linarith
  have hc0 : 0<c := mul_pos (mul_pos (by norm_num) hw) hz0
  have hprod : 0<a*m := by linarith only [hc, sq_pos_of_ne_zero (ne_of_gt hc0)]
  have haform : a = (1-2*U)*(1+2*U) := by dsimp [a]; ring
  have hmform : m = (1-2*V)*(1+2*V) := by dsimp [m]; ring
  have hab : ¬ (0<a ∧ 0<m) := by
    rintro ⟨ha,hm⟩
    have hu : U<1/2 := by
      by_contra! h
      have hf := mul_nonpos_of_nonpos_of_nonneg (show 1-2*U≤0 by linarith)
        (show 0≤1+2*U by linarith)
      linarith
    have hv : V<1/2 := by
      by_contra! h
      have hf := mul_nonpos_of_nonpos_of_nonneg (show 1-2*V≤0 by linarith)
        (show 0≤1+2*V by linarith)
      linarith
    have hs : (1/2:R)*(1/2) < (1-U)*(1-V) := by
      exact mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
    have hwh : 1/2<w := by
      by_contra! h
      have hh := mul_nonneg (show 0≤1/2-w by linarith) (show 0≤1/2+w by linarith)
      nlinarith
    have haz : a < 3/4 := by
      have hh := mul_pos (show 0<U-1/4 by linarith) (show 0<U+1/4 by linarith)
      dsimp [a]; nlinarith only [hh]
    have hmz : m < 3/4 := by
      have hh := mul_pos (show 0<V-1/4 by linarith) (show 0<V+1/4 by linarith)
      dsimp [m]; nlinarith only [hh]
    have hupper := mul_lt_mul'' haz hmz ha.le hm.le
    have hww : (1/2:R)*(1/2)<w*z := mul_lt_mul'' hwh (by linarith) (by norm_num) (by norm_num)
    have hc1 : 1<c := by dsimp [c]; linarith
    have hcl := mul_lt_mul'' hc1 hc1 (by norm_num : (0:R)≤1) (by norm_num : (0:R)≤1)
    nlinarith only [hc,hupper,hcl]
  have ha : a<0 := by
    rcases (mul_pos_iff.mp hprod) with h | h
    · exact (hab h).elim
    · exact h.1
  have hm : m<0 := by
    rcases (mul_pos_iff.mp hprod) with h | h
    · exact (hab h).elim
    · exact h.2
  have hu : 1/2<U := by
    by_contra! h
    have hf := mul_nonneg (show 0≤1-2*U by linarith) (show 0≤1+2*U by linarith)
    linarith
  have hv : 1/2<V := by
    by_contra! h
    have hf := mul_nonneg (show 0≤1-2*V by linarith) (show 0≤1+2*V by linarith)
    linarith
  have hUV : 1/3<U*V := by
    by_contra! h
    have hu2 : U≤2/3 := by
      by_contra! hu2
      have hlt := mul_lt_mul'' hu2 hv (by norm_num : (0:R)≤2/3) (by norm_num : (0:R)≤1/2)
      norm_num at hlt
      linarith
    have hv2 : V≤2/3 := by
      by_contra! hv2
      have hlt := mul_lt_mul'' hu hv2 (by norm_num : (0:R)≤1/2) (by norm_num : (0:R)≤2/3)
      norm_num at hlt
      linarith
    have hW : (1/3:R)*(1/3)≤w^2 := by
      rw [hw2]
      exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hW' : 1/3≤w := by
      by_contra! h'
      have hh := mul_pos (show 0<1/3-w by linarith) (show 0<1/3+w by linarith)
      nlinarith only [hW,hh]
    have hz' : 5/6<z := by linarith
    have hWZ : (1/3:R)*(5/6)<w*z := by
      have hprod1 := mul_pos hw (show 0<z-5/6 by linarith)
      have hprod2 := mul_nonneg (show 0≤w-1/3 by linarith) (show 0≤(5/6:R) by norm_num)
      nlinarith only [hprod1,hprod2]
    have hc' : 10/9<c := by dsimp [c]; linarith
    have hcl := mul_lt_mul'' hc' hc' (by norm_num : (0:R)≤10/9) (by norm_num : (0:R)≤10/9)
    have hA : -a≤7/9 := by
      have hh := mul_nonneg (show 0≤2/3-U by linarith) (show 0≤2/3+U by linarith)
      dsimp [a]; nlinarith only [hh]
    have hM : -m≤7/9 := by
      have hh := mul_nonneg (show 0≤2/3-V by linarith) (show 0≤2/3+V by linarith)
      dsimp [m]; nlinarith only [hh]
    have hAM := mul_le_mul hA hM (by linarith : 0≤ -m) (by norm_num : (0:R)≤7/9)
    nlinarith only [hc,hcl,hAM]
  have hb : 0<b := mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))) (by linarith)
  have hn : 0<n := mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))) (by linarith)
  have hd : d<0 := by
    by_contra! hd
    have h0 := mul_nonneg (show 0≤2*c by linarith) hd
    have h1 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hn) hj
    have h2 := mul_neg_of_pos_of_neg (mul_pos hb hr) hm
    linarith only [hl,h0,h1,h2]
  have hd2 : d^2 = (4*w*U*V)^2 := by
    have h1 : b*r*n*j=b*n*(r*j) := by ring
    have h2 : b*n=(4*w*U*V)^2 := by
      dsimp [b,n]
      calc
        _ = 16*U^2*V^2*((1-U)*(1-V)) := by ring
        _ = _ := by rw [←hw2]; ring
    rw [h1,hrj,mul_one,h2] at hq
    exact sub_eq_zero.mp hq
  have hwUV : 0<4*w*U*V := mul_pos (mul_pos (mul_pos (by norm_num) hw) (by linarith)) (by linarith)
  have hfac : (d-4*w*U*V)*(d+4*w*U*V)=0 := by nlinarith only [hd2]
  have hdeq : d+4*w*U*V=0 :=
    (mul_eq_zero.mp hfac).resolve_left (ne_of_lt (by linarith))
  have hcancel : w*(3*z^2+w^2-4*z+4*U*V)=0 := by
    calc
      _ = d+4*w*U*V := by dsimp [d]; ring
      _ = 0 := hdeq
  have hzero : 3*z^2+w^2-4*z+4*U*V=0 := (mul_eq_zero.mp hcancel).resolve_left (ne_of_gt hw)
  nlinarith only [hzero,hUV,sq_nonneg (z-2/3),sq_nonneg w]


/-- Literal squared-overlap deficit with determinant-one companion metric.
Here `rho` is the inverse product of the two source intensities. -/
def physicalDeficit (s rho : R) : R := 1-4*s^2*(1-(1-s)*rho)

/-- The undivided four-lane observation at a scaled intensity split. -/
def physicalResidual (U V P Q r j k : R) : R :=
  (physicalDeficit Q k - physicalDeficit P k)^2 -
    physicalDeficit U (r*k) * physicalDeficit V (j*k)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem physicalResidual_quad (U V P Q r j k : R) :
    let z := P+Q
    let w := P-Q
    let a := 1-4*U^2
    let m := 1-4*V^2
    let b := 4*U^2*(1-U)
    let n := 4*V^2*(1-V)
    let c := 4*w*z
    let d := w*(3*z^2+w^2-4*z)
    physicalResidual U V P Q r j k =
      quad (d^2-b*r*n*j) (2*c*d-a*n*j-b*r*m) (c^2-a*m) k := by
  dsimp [physicalResidual, physicalDeficit, quad]
  ring

/-- The exact four-lane squared-overlap condition has at most two scales
at any physical positive intensity split, without a genericity exception. -/
theorem physicalResidual_atMostTwo (U V P Q r j k₁ k₂ k₃ : R)
    (hU : 1/4<U) (hU1 : U<1) (hV : 1/4<V) (hV1 : V<1)
    (hQ : 1/4<Q) (hPQ : Q<P)
    (hW : (P-Q)^2=(1-U)*(1-V)) (hr : 0<r) (hj : 0<j) (hrj : r*j=1)
    (h₁ : physicalResidual U V P Q r j k₁=0)
    (h₂ : physicalResidual U V P Q r j k₂=0)
    (h₃ : physicalResidual U V P Q r j k₃=0) :
    k₁=k₂ ∨ k₁=k₃ ∨ k₂=k₃ := by
  by_contra! h
  rw [physicalResidual_quad] at h₁ h₂ h₃
  exact physicalScalePolynomial U V (P+Q) (P-Q) r j hU hU1 hV hV1
    (sub_pos.mpr hPQ) (by linarith) hW hr hj hrj
    (quad_three_distinct h.1 h.2.1 h.2.2 h₁ h₂ h₃)


end


end D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale
