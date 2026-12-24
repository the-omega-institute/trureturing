/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorScaling
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Homogeneous scaling of the fixed-cap subcritical Hessian determinant. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapSubcriticalDeterminant

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorScaling

def scaledMeanEntry (X Y s Z : ℝ) : ℝ :=
  6*X^4*(s^4*Z^2+6*s^2*Z^4+Z^6)
  + X^3*Y*(s^6-22*s^4*Z^2-99*s^2*Z^4-24*Z^6)
  + X^2*Y^2*(18*s^4*Z^2+108*s^2*Z^4+66*Z^6)
  + X*Y^3*(-s^4*Z^2-74*s^2*Z^4-69*Z^6)
  + 24*Y^4*(s^2*Z^4+Z^6)

def scaledMixedEntry (X Y s Z : ℝ) : ℝ :=
  24*X^3*(s^3*Z^2+s*Z^4)
  + X^2*Y*(-s^5-42*s^3*Z^2-53*s*Z^4)
  + X*Y^2*(20*s^3*Z^2+76*s*Z^4)
  - Y^3*(8*s^3*Z^2+40*s*Z^4)

def scaledGapEntry (X Y s Z : ℝ) : ℝ :=
  6*X^2*(s^4+6*s^2*Z^2+Z^4)
  - X*Y*(3*s^4+38*s^2*Z^2+7*Z^4)
  + Y^2*(40*s^2*Z^2+8*Z^4)

private theorem scaleMean (q X Y s Z : ℝ) :
    scaledMeanEntry (q*X) (q*Y) s Z = q^4*scaledMeanEntry X Y s Z := by
  unfold scaledMeanEntry; ring

private theorem scaleMixed (q X Y s Z : ℝ) :
    scaledMixedEntry (q*X) (q*Y) s Z = q^3*scaledMixedEntry X Y s Z := by
  unfold scaledMixedEntry; ring

private theorem scaleGap (q X Y s Z : ℝ) :
    scaledGapEntry (q*X) (q*Y) s Z = q^2*scaledGapEntry X Y s Z := by
  unfold scaledGapEntry; ring

private theorem subcritical_homogeneity (T C s w : ℝ) (hT : T ≠ 0) :
    let c := C/T
    let Z := 1+s
    let a := 1+w
    let Y := a*(1+2*s)
    let X := c*Z
    let L := Y-X
    let k := (1-c)*a^4
    let Q := 8-7*c+6*c^2
    let A := k*scaledMeanEntry X Y s Z-Q*L^3*Z^3
    let D := k*scaledGapEntry X Y s Z-Q*L*Z
    let B := k*scaledMixedEntry X Y s Z
    let U := (T-C)*a^4
    let V := 8*T^2-7*C*T+6*C^2
    let A' := U*scaledMeanEntry (C*Z) (T*Y) s Z-V*(T*L)^3*Z^3
    let D' := U*scaledGapEntry (C*Z) (T*Y) s Z-V*(T*L)*Z
    let B' := U*scaledMixedEntry (C*Z) (T*Y) s Z
    T^8*(A*D-B^2) = A'*D'-B'^2 := by
  intro c Z a Y X L k Q A D B U V A' D' B'
  have hX : C*Z = T*X := by dsimp only [X,c]; field_simp
  have hU : U = T*k := by dsimp only [U,k,c]; field_simp
  have hV : V = T^2*Q := by dsimp only [V,Q,c]; field_simp
  have hA : A' = T^5*A := by
    dsimp only [A',A]
    rw [hX,scaleMean,hU,hV]
    have fact (T k e Q L Z : ℝ) :
        T*k*(T^4*e)-(T^2*Q)*(T*L)^3*Z^3 = T^5*(k*e-Q*L^3*Z^3) := by ring
    exact fact _ _ _ _ _ _
  have hD : D' = T^3*D := by
    dsimp only [D',D]
    rw [hX,scaleGap,hU,hV]
    have fact (T k e Q L Z : ℝ) :
        T*k*(T^2*e)-(T^2*Q)*(T*L)*Z = T^3*(k*e-Q*L*Z) := by ring
    exact fact _ _ _ _ _ _
  have hB : B' = T^4*B := by
    dsimp only [B',B]
    rw [hX,scaleMixed,hU]
    have fact (T k e : ℝ) : T*k*(T^3*e) = T^4*(k*e) := by ring
    exact fact _ _ _
  rw [hA,hD,hB]
  have fact (T A D B : ℝ) : T^8*(A*D-B^2) = (T^5*A)*(T^3*D)-(T^4*B)^2 := by ring
  exact fact _ _ _ _

set_option maxHeartbeats 1600000 in
theorem subcritical_scaled_det {rho c s w : ℝ}
    (hRho : rho ∈ Ioo (82224/100000 : ℝ) (82225/100000))
    (hRoot : 40-76*rho+53*rho^2-24*rho^3 = 0) (hc : 0 < c) (hSub : c < rho)
    (hs : 0 < s) (hw : 0 ≤ w) :
    let Z := 1+s
    let a := 1+w
    let Y := a*(1+2*s)
    let X := c*Z
    let L := Y-X
    let k := (1-c)*a^4
    let Q := 8-7*c+6*c^2
    let A := k*scaledMeanEntry X Y s Z-Q*L^3*Z^3
    let D := k*scaledGapEntry X Y s Z-Q*L*Z
    let B := k*scaledMixedEntry X Y s Z
    0 < A*D-B^2 := by
  let r := c/(rho-c)
  let z := 24*rho
  let T := 24*(1+r)
  let C := z*r
  have hr : 0 ≤ r := div_nonneg hc.le (sub_nonneg.mpr hSub.le)
  have hT : 0 < T := by dsimp [T]; positivity
  have hz : z^3 = 53*z^2 - 1824*z + 23040 := by
    dsimp only [z]
    linear_combination -576*hRoot
  have hlo : 24*(82224/100000) ≤ z :=
    mul_le_mul_of_nonneg_left hRho.1.le (by norm_num)
  have hhi : z ≤ 24*(82225/100000) :=
    mul_le_mul_of_nonneg_left hRho.2.le (by norm_num)
  have hC : C/T = c := by
    apply (div_eq_iff hT.ne').mpr
    dsimp only [C,T,z,r]
    field_simp [sub_ne_zero.mpr hSub.ne']
    ring
  have hCert := FixedCapSubcriticalDeterminant.clearedEntries_pos hz hlo hhi hr hs hw
  let Z := 1+s
  let a := 1+w
  let V := 1+2*s
  let Y := a*V
  let X := c*Z
  let L := Y-X
  let W := (T-C)*a^4
  let Q := 8*T^2-7*C*T+6*C^2
  have hCleared : 0 <
      (W*scaledMeanEntry (C*Z) (T*a*V) s Z-Q*(T*a*V-C*Z)^3*Z^3)*
      (W*scaledGapEntry (C*Z) (T*a*V) s Z-Q*(T*a*V-C*Z)*Z)-
      (W*scaledMixedEntry (C*Z) (T*a*V) s Z)^2 := hCert
  have hY : T*Y = T*a*V := by simp only [Y,mul_assoc]
  have hL : T*L = T*a*V-C*Z := by
    change T*(Y-c*Z) = _
    rw [mul_sub,hY,← mul_assoc,mul_comm T c, (div_eq_iff hT.ne').mp hC]
  have h := subcritical_homogeneity T C s w hT.ne'
  dsimp only at h
  rw [hC] at h
  apply pos_of_mul_pos_right _ (pow_nonneg hT.le 8)
  rw [h]
  change 0 <
      (W*scaledMeanEntry (C*Z) (T*Y) s Z-Q*(T*L)^3*Z^3)*
      (W*scaledGapEntry (C*Z) (T*Y) s Z-Q*(T*L)*Z)-
      (W*scaledMixedEntry (C*Z) (T*Y) s Z)^2
  rwa [hY,hL]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorScaling
