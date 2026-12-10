/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The six address readings bound the distance from a density to a nearest pure state near the reference masses. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability
import D5.S3.Quantum.PureState.TraceDistance
import Mathlib.Tactic

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassLocalStability

namespace SixMassLocalScalar

private theorem share_close (a mass ref refMass δ : ℝ)
    (δ0 : 0 ≤ δ) (low : (1:ℝ)/8 ≤ mass) (refPos : 0 < refMass)
    (share0 : 0 ≤ ref / refMass) (share1 : ref / refMass ≤ 1)
    (closeA : |a-ref| ≤ δ) (closeMass : |mass-refMass| ≤ 2*δ) :
    |a/mass-ref/refMass| ≤ 24*δ := by
  have massPos : 0 < mass := by linarith
  have eq : a/mass-ref/refMass =
      ((a-ref) - (ref/refMass)*(mass-refMass))/mass := by
    field_simp
    ring
  rw [eq, abs_div, abs_of_pos massPos]
  apply (div_le_iff₀ massPos).2
  calc
    |a-ref-ref/refMass*(mass-refMass)| ≤ |a-ref|+ |ref/refMass*(mass-refMass)| :=
      abs_sub _ _
    _ ≤ 3*δ := by
      rw [abs_mul, abs_of_nonneg share0]
      have mul := mul_le_mul_of_nonneg_right share1 (abs_nonneg (mass-refMass))
      linarith
    _ ≤ 24*δ*mass := by
      nlinarith only [mul_nonneg δ0 (sub_nonneg.mpr low)]

private theorem root_close (x y δ : ℝ)
    (δ0 : 0 ≤ δ) (small : δ ≤ 1/1000000)
    (xx : |x-1/4| ≤ 2*δ) (yy : |y-1/4| ≤ 2*δ) :
    |Real.sqrt (x*y)-1/4| ≤ 2*δ := by
  have l0 : (0:ℝ) ≤ 1/4-2*δ := by linarith
  have xx' := abs_le.mp xx
  have yy' := abs_le.mp yy
  have lx : (1:ℝ)/4-2*δ ≤ x := by linarith
  have ly : (1:ℝ)/4-2*δ ≤ y := by linarith
  have ux : x ≤ (1:ℝ)/4+2*δ := by linarith
  have uy : y ≤ (1:ℝ)/4+2*δ := by linarith
  have xmin : (1/4-2*δ)^2 ≤ x*y := by
    simpa [pow_two] using mul_le_mul lx ly l0 (l0.trans lx)
  have xmax : x*y ≤ (1/4+2*δ)^2 := by
    simpa [pow_two] using mul_le_mul ux uy (l0.trans ly) (by linarith : 0 ≤ (1:ℝ)/4+2*δ)
  have lower := Real.sqrt_le_sqrt xmin
  have upper := Real.sqrt_le_sqrt xmax
  rw [Real.sqrt_sq l0] at lower
  rw [Real.sqrt_sq (by linarith : 0 ≤ (1:ℝ)/4+2*δ)] at upper
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit stable local constants for the three measured side masses
and their equal-corner shares around the six-reading reference table. -/
private theorem residual_local_bound (δ x y z u v w : ℝ)
    (δ0 : 0 ≤ δ) (δsmall : δ ≤ 1/1000000)
    (xClose : |x-1/4| ≤ 2*δ) (yClose : |y-1/4| ≤ 2*δ) (zClose : |z-1/2| ≤ 2*δ)
    (uClose : |u-7/48| ≤ δ) (vClose : |v-1/12| ≤ δ) (wClose : |w-5/24| ≤ δ)
    (cUpper : z/(2*Real.sqrt (x*y)) ≤ 1) :
    let c := z/(2*Real.sqrt (x*y))
    let D := v/y-1/4+(1/4)*(u/x-1/4)-c*(w/z-1/4)
    0 ≤ 1-c ∧ 1-c ≤ 24*δ ∧ |D| ≤ 64*δ := by
  dsimp
  have xLow : (1:ℝ)/8 ≤ x := by have h := (abs_le.mp xClose).1; linarith
  have yLow : (1:ℝ)/8 ≤ y := by have h := (abs_le.mp yClose).1; linarith
  have zLow : (1:ℝ)/8 ≤ z := by have h := (abs_le.mp zClose).1; linarith
  have sClose := root_close x y δ δ0 δsmall xClose yClose
  let s := Real.sqrt (x*y)
  let c := z/(2*s)
  have sLow : (1:ℝ)/8 ≤ s := by have h := (abs_le.mp sClose).1; dsimp [s]; linarith
  have spos : 0 < 2*s := by linarith
  have c0 : 0 ≤ c := by exact div_nonneg (by linarith) spos.le
  have cBound : |c-1| ≤ 24*δ := by
    have repr : c-1 = (z-2*s)/(2*s) := by dsimp [c]; field_simp
    rw [repr, abs_div, abs_of_pos spos]
    apply (div_le_iff₀ spos).2
    have zz : |z-2*s| ≤ 6*δ := by
      have eq : z-2*s = (z-1/2) - 2*(s-1/4) := by ring
      rw [eq]
      have h := abs_sub (z-1/2) (2*(s-1/4))
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
      linarith
    exact zz.trans (by nlinarith only [mul_nonneg δ0 (sub_nonneg.mpr sLow)])
  have au : |u/x-7/12| ≤ 24*δ := by
    convert share_close u x (7/48) (1/4) δ δ0 xLow (by norm_num) (by norm_num)
      (by norm_num) uClose xClose using 1; norm_num
  have bv : |v/y-1/3| ≤ 24*δ := by
    convert share_close v y (1/12) (1/4) δ δ0 yLow (by norm_num) (by norm_num)
      (by norm_num) vClose yClose using 1; norm_num
  have gw : |w/z-5/12| ≤ 24*δ := by
    convert share_close w z (5/24) (1/2) δ δ0 zLow (by norm_num) (by norm_num)
      (by norm_num) wClose zClose using 1; norm_num
  have cross : |c*(w/z-1/4)-(1:ℝ)/6| ≤ 28*δ := by
    have eq : c*(w/z-1/4)-(1:ℝ)/6 = c*(w/z-5/12)+(c-1)/6 := by ring
    rw [eq]
    have h := abs_add_le (c*(w/z-5/12)) ((c-1)/6)
    rw [abs_mul, abs_of_nonneg c0, abs_div, abs_of_pos (by norm_num : (0:ℝ)<6)] at h
    have prod := mul_le_mul_of_nonneg_right cUpper (abs_nonneg (w/z-5/12))
    linarith
  change 0 ≤ 1-c ∧ 1-c ≤ 24*δ ∧ _
  refine ⟨sub_nonneg.mpr cUpper,by linarith [(abs_le.mp cBound).1],?_⟩
  change |v/y-1/4+1/4*(u/x-1/4)-c*(w/z-1/4)| ≤ _
  have eq : v/y-1/4+1/4*(u/x-1/4)-c*(w/z-1/4) =
      (v/y-1/3)+1/4*(u/x-7/12)-(c*(w/z-1/4)-1/6) := by ring
  refine abs_le.mpr ⟨?_,?_⟩ <;> rw [eq] <;>
    linarith [(abs_le.mp au).1,(abs_le.mp au).2,(abs_le.mp bv).1,
      (abs_le.mp bv).2,(abs_le.mp cross).1,(abs_le.mp cross).2]


/-- The explicit spectral error parameter stays within a fixed multiple of
the square root of the largest local reading error. -/
private theorem local_spectral_error (δ x y c D : ℝ)
    (δ0 : 0 ≤ δ) (small : δ ≤ 1/1000000)
    (x1 : x ≤ 1) (y1 : y ≤ 1)
    (cClose : 1-c ≤ 24*δ) (Dclose : D ≤ 64*δ) :
    let d := Real.sqrt (2*(1-c))
    let e := 2*(Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)+Real.sqrt y*d
    0 ≤ e ∧ e ≤ 100*Real.sqrt δ ∧ e ≤ 1/10 := by
  let d := Real.sqrt (2*(1-c))
  let e := 2*(Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)+Real.sqrt y*d
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  have dClose : d ≤ 7*Real.sqrt δ := by
    have h := Real.sqrt_le_sqrt (show 2*(1-c) ≤ 49*δ by linarith)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 49)] at h
    have h49 : Real.sqrt (49:ℝ) = 7 := by
      rw [show (49:ℝ) = 7^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h49] at h
    exact h
  have sqrtD := Real.sqrt_le_sqrt Dclose
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 64)] at sqrtD
  have h64 : Real.sqrt (64:ℝ) = 8 := by
    rw [show (64:ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h64] at sqrtD
  have DClose : Real.sqrt D ≤ 8*Real.sqrt δ := sqrtD
  have rootX : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt x1
  have rootY : Real.sqrt y ≤ 1 := by simpa using Real.sqrt_le_sqrt y1
  have total : e ≤ 100*Real.sqrt δ := by
    dsimp [e]
    have first := mul_le_mul_of_nonneg_right
      (show 2*(Real.sqrt x+Real.sqrt y) ≤ 4 by linarith)
      (show 0 ≤ 2*Real.sqrt D+d by positivity)
    have second := mul_le_mul_of_nonneg_right rootY d0
    linarith [Real.sqrt_nonneg δ]
  have rootδ : Real.sqrt δ ≤ 1/1000 := by
    have h := Real.sqrt_le_sqrt small
    have hr : Real.sqrt (1/1000000 : ℝ) = 1/1000 := by
      rw [show (1/1000000 : ℝ)=(1/1000)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hr] at h
    exact h
  change 0 ≤ e ∧ e ≤ 100*Real.sqrt δ ∧ e ≤ 1/10
  exact ⟨by dsimp [e]; positivity,total,by linarith⟩


private theorem local_missing_mass (e leading : ℝ)
    (e0 : 0 ≤ e) (small : e ≤ 1/10)
    (lower : Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e) ≤ leading) :
    1-leading ≤ 6*e := by
  let a := Real.sqrt (1-e^2)
  let b := Real.sqrt 7*e
  have e2 : e^2 ≤ (1/10:ℝ)^2 := by nlinarith [mul_nonneg e0 (sub_nonneg.mpr small)]
  have aLow : (1:ℝ)/2 ≤ a := by
    have h := Real.sqrt_le_sqrt (show (1/2:ℝ)^2 ≤ 1-e^2 by linarith)
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)] at h
  have b0 : 0 ≤ b := by dsimp [b]; positivity
  have bUpper : b ≤ 3*e := by
    apply mul_le_mul_of_nonneg_right _ e0
    have h := Real.sqrt_le_sqrt (show (7:ℝ) ≤ 3^2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ)≤3)] at h
  have pos : 0 < a+b := by linarith
  change a/(a+b) ≤ leading at lower
  have frac : 1-a/(a+b) = b/(a+b) := by field_simp; ring
  calc
    1-leading ≤ 1-a/(a+b) := by linarith
    _ = b/(a+b) := frac
    _ ≤ 6*e := (div_le_iff₀ pos).2
      (by nlinarith [mul_nonneg e0 (show 0 ≤ a+b-1/2 by linarith)])

end SixMassLocalScalar

noncomputable section

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open _root_.Matrix
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability
open scoped ComplexOrder
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)
open D5.S3.Quantum.PureState.TraceDistance (top_projection_minimizes_trace_distance)

private theorem mass_shift (a b r s δ : ℝ) (ha : |a-r| ≤ δ) (hb : |b-s| ≤ δ) :
    |a+b-(r+s)| ≤ 2*δ := by
  rw [show (a+b)-(r+s) = (a-r)+(b-s) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Every density with all six readings within `δ` of the listed reference
admits a nearest pure state at trace distance at most `600 * sqrt δ`. -/
theorem local_trace_distance_bound (ρ : StateMatrix) (pos : ρ.PosSemidef)
    (traceOne : ρ.trace = 1) (δ : ℝ) (small : δ ≤ 1/1000000)
    (nearby : ∀ k : Slot,
      |addressMass ρ k - ![(7/48 : ℝ),5/48,1/12,1/6,5/24,7/24] k| ≤ δ) :
    ∃ P : StateMatrix, P.PosSemidef ∧ P.trace = 1 ∧ P*P=P ∧
      traceNorm (ρ-P)/2 ≤ 600*Real.sqrt δ ∧
      ∀ Q : StateMatrix, Q.PosSemidef → Q.trace = 1 → Q*Q=Q →
        traceNorm (ρ-P)/2 ≤ traceNorm (ρ-Q)/2 := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (nearby 0)
  let x := coarseMass ρ 0
  let y := coarseMass ρ 1
  let z := coarseMass ρ 2
  let c := z/(2*Real.sqrt (x*y))
  let D := addressMass ρ 2/y-1/4+1/4*(addressMass ρ 0/x-1/4)-c*(addressMass ρ 4/z-1/4)
  let d := Real.sqrt (2*(1-c))
  let e := 2*(Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)+Real.sqrt y*d
  have h0 : |addressMass ρ 0-(7/48:ℝ)| ≤ δ := by simpa using nearby 0
  have h1 : |addressMass ρ 1-(5/48:ℝ)| ≤ δ := by simpa using nearby 1
  have h2 : |addressMass ρ 2-(1/12:ℝ)| ≤ δ := by simpa using nearby 2
  have h3 : |addressMass ρ 3-(1/6:ℝ)| ≤ δ := by simpa using nearby 3
  have h4 : |addressMass ρ 4-(5/24:ℝ)| ≤ δ := by simpa using nearby 4
  have h5 : |addressMass ρ 5-(7/24:ℝ)| ≤ δ := by simpa using nearby 5
  obtain ⟨sumX,sumY,sumZ⟩ := coarse_masses_sum_slots ρ
  have xNear : |x-1/4| ≤ 2*δ := by
    dsimp [x]
    rw [sumX, show (1/4:ℝ)=7/48+5/48 by norm_num]
    exact mass_shift _ _ _ _ δ h0 h1
  have yNear : |y-1/4| ≤ 2*δ := by
    dsimp [y]
    rw [sumY, show (1/4:ℝ)=1/12+1/6 by norm_num]
    exact mass_shift _ _ _ _ δ h2 h3
  have zNear : |z-1/2| ≤ 2*δ := by
    dsimp [z]
    rw [sumZ, show (1/2:ℝ)=5/24+7/24 by norm_num]
    exact mass_shift _ _ _ _ δ h4 h5
  have hx : 0 < x := by linarith [(abs_le.mp xNear).1]
  have hy : 0 < y := by linarith [(abs_le.mp yNear).1]
  have hz : 0 < z := by linarith [(abs_le.mp zNear).1]
  have coarse : coarseMass ρ = ![x,y,z] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨x0,y0,z0,mass,cSquare⟩ := (coarse_region_iff x y z).mp ⟨ρ,pos,traceOne,coarse⟩
  have c1 : c ≤ 1 := by
    have rootPos : 0 < Real.sqrt (x*y) := Real.sqrt_pos.mpr (mul_pos hx hy)
    apply (div_le_one (mul_pos (by norm_num : (0:ℝ) < 2) rootPos)).2
    apply (sq_le_sq₀ z0 (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg x0 y0)]
    nlinarith only [cSquare]
  obtain ⟨_,cNear,Dnear⟩ := SixMassLocalScalar.residual_local_bound δ x y z
    (addressMass ρ 0) (addressMass ρ 2) (addressMass ρ 4)
    δ0 small xNear yNear zNear h0 h2 h4 c1
  change |D| ≤ 64*δ at Dnear
  obtain ⟨_,spectral⟩ := largest_eigenvalue_from_six_readings ρ pos traceOne (1/2)
    (by norm_num) (by norm_num) hx hy hz
  have Dform : addressMass ρ 2/y-1/4+(1/2:ℝ)^2*(addressMass ρ 0/x-1/4)-
      2*(1/2:ℝ)*c*(addressMass ρ 4/z-1/4) = D := by
    dsimp [D]
    ring
  change 1-c ≤ 24*δ at cNear
  obtain ⟨e0,eRoot,eSmall⟩ := SixMassLocalScalar.local_spectral_error δ x y c D
    δ0 small (by linarith) (by linarith) cNear ((le_abs_self D).trans Dnear)
  change 0 ≤ e at e0
  change e ≤ 100*Real.sqrt δ at eRoot
  change e ≤ 1/10 at eSmall
  change (let D' := addressMass ρ 2/y-1/4+(1/2:ℝ)^2*(addressMass ρ 0/x-1/4)-
      2*(1/2:ℝ)*c*(addressMass ρ 4/z-1/4)
    let e' := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D'+d)/(1-(1/2:ℝ))+Real.sqrt y*d
    e' < 1 → Real.sqrt (1-e'^2)/(Real.sqrt (1-e'^2)+Real.sqrt 7*e') ≤
      pos.isHermitian.eigenvalues₀ 0) at spectral
  dsimp only at spectral
  rw [Dform] at spectral
  have eForm : (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-(1/2:ℝ))+
      Real.sqrt y*d = e := by
    dsimp [e]
    ring
  rw [eForm] at spectral
  have miss := SixMassLocalScalar.local_missing_mass e (pos.isHermitian.eigenvalues₀ 0)
    e0 eSmall (spectral (by linarith))
  let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Address))) 0
  have ek : pos.isHermitian.eigenvalues k = pos.isHermitian.eigenvalues₀ 0 := by
    unfold Matrix.IsHermitian.eigenvalues
    simp [k]
  have largest (j : Address) : pos.isHermitian.eigenvalues j ≤ pos.isHermitian.eigenvalues k := by
    rw [ek]
    exact pos.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  obtain ⟨⟨P,hP,traceP,projectP,exactDistance⟩,nearest⟩ :=
    top_projection_minimizes_trace_distance ρ pos traceOne k largest
  refine ⟨P,hP,traceP,projectP,?_,?_⟩
  · rw [exactDistance,ek]
    linarith
  · intro Q hQ traceQ projectQ
    rw [exactDistance]
    exact nearest Q hQ traceQ projectQ


/-- Exact coarse saturation makes the smallest pure-state trace distance
linear in the largest deviation among the six readings. -/
theorem local_exact_coarse_trace_distance (ρ : StateMatrix) (pos : ρ.PosSemidef)
    (traceOne : ρ.trace = 1)
    (boundary : coarseMass ρ 2 = 2 * Real.sqrt (coarseMass ρ 0 * coarseMass ρ 1))
    (δ : ℝ) (small : δ ≤ 1/1000000)
    (nearby : ∀ k : Slot,
      |addressMass ρ k - ![(7/48 : ℝ),5/48,1/12,1/6,5/24,7/24] k| ≤ δ) :
    ∃ P : StateMatrix, P.PosSemidef ∧ P.trace = 1 ∧ P*P=P ∧
      traceNorm (ρ-P)/2 ≤ 98304*δ ∧
      ∀ Q : StateMatrix, Q.PosSemidef → Q.trace = 1 → Q*Q=Q →
        traceNorm (ρ-P)/2 ≤ traceNorm (ρ-Q)/2 := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (nearby 0)
  let x := coarseMass ρ 0
  let y := coarseMass ρ 1
  let z := coarseMass ρ 2
  let c := z/(2*Real.sqrt (x*y))
  let D := addressMass ρ 2/y + addressMass ρ 0/x/4 - addressMass ρ 4/z - 1/16
  have h0 : |addressMass ρ 0-(7/48:ℝ)| ≤ δ := by simpa using nearby 0
  have h1 : |addressMass ρ 1-(5/48:ℝ)| ≤ δ := by simpa using nearby 1
  have h2 : |addressMass ρ 2-(1/12:ℝ)| ≤ δ := by simpa using nearby 2
  have h3 : |addressMass ρ 3-(1/6:ℝ)| ≤ δ := by simpa using nearby 3
  have h4 : |addressMass ρ 4-(5/24:ℝ)| ≤ δ := by simpa using nearby 4
  have h5 : |addressMass ρ 5-(7/24:ℝ)| ≤ δ := by simpa using nearby 5
  obtain ⟨sumX,sumY,sumZ⟩ := coarse_masses_sum_slots ρ
  have xNear : |x-1/4| ≤ 2*δ := by
    dsimp [x]
    rw [sumX, show (1/4:ℝ)=7/48+5/48 by norm_num]
    exact mass_shift _ _ _ _ δ h0 h1
  have yNear : |y-1/4| ≤ 2*δ := by
    dsimp [y]
    rw [sumY, show (1/4:ℝ)=1/12+1/6 by norm_num]
    exact mass_shift _ _ _ _ δ h2 h3
  have zNear : |z-1/2| ≤ 2*δ := by
    dsimp [z]
    rw [sumZ, show (1/2:ℝ)=5/24+7/24 by norm_num]
    exact mass_shift _ _ _ _ δ h4 h5
  have hx : 0 < x := by linarith [(abs_le.mp xNear).1]
  have hy : 0 < y := by linarith [(abs_le.mp yNear).1]
  have hz : 0 < z := by linarith [(abs_le.mp zNear).1]

  change z = 2*Real.sqrt (x*y) at boundary
  have cOne : c = 1 := by
    dsimp [c]
    rw [← boundary]
    exact div_self hz.ne'
  obtain ⟨_,_,Dnear⟩ := SixMassLocalScalar.residual_local_bound δ x y z
    (addressMass ρ 0) (addressMass ρ 2) (addressMass ρ 4)
    δ0 small xNear yNear zNear h0 h2 h4 cOne.le
  change |addressMass ρ 2/y-1/4+1/4*(addressMass ρ 0/x-1/4)-c*(addressMass ρ 4/z-1/4)| ≤
    64*δ at Dnear
  rw [cOne,one_mul,show addressMass ρ 2/y-1/4+1/4*(addressMass ρ 0/x-1/4)-
      (addressMass ρ 4/z-1/4) = D by dsimp [D]; ring] at Dnear
  have Dbound : D ≤ 64*δ := (le_abs_self D).trans Dnear
  have Dsmall : D ≤ 1/15625 := by linarith
  have bound := largest_eigenvalue_exact_coarse_boundary ρ pos traceOne hx hy boundary Dsmall
  change 1-pos.isHermitian.eigenvalues₀ 0 ≤ 1536*D at bound
  have estimate : 1-pos.isHermitian.eigenvalues₀ 0 ≤ 98304*δ := by linarith
  let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Address))) 0
  have ek : pos.isHermitian.eigenvalues k = pos.isHermitian.eigenvalues₀ 0 := by
    unfold Matrix.IsHermitian.eigenvalues
    simp [k]
  have largest (j : Address) : pos.isHermitian.eigenvalues j ≤ pos.isHermitian.eigenvalues k := by
    rw [ek]
    exact pos.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  obtain ⟨⟨P,hP,traceP,projectP,exactDistance⟩,nearest⟩ :=
    top_projection_minimizes_trace_distance ρ pos traceOne k largest
  refine ⟨P,hP,traceP,projectP,?_,?_⟩
  · rw [exactDistance,ek]
    linarith
  · intro Q hQ traceQ projectQ
    rw [exactDistance]
    exact nearest Q hQ traceQ projectQ

end


end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassLocalStability
