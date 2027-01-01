import D5.S3.Geometry.Lorentz.QuaternionBlochEinstein
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open scoped Matrix Quaternion
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochCenter (spinFilter xyz)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochEinstein (spinFilter_einstein_coordinates)
open _root_.D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open _root_.D5.S3.Quantum.Information.ActualPureQubitCostInfimum (blochMatrix)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochEinstein

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (ℍ[ℝ]) (fun _ => EuclideanSpace ℝ (Fin 3)) (fun _ => EuclideanSpace ℝ (Fin 3))

private def actual : Realization signature :=
  realize signature (fun _ w x => blochFilter (spinFilter w) x) (fun e => nomatch e)

private def identity : Realization signature :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

private abbrev coordinateArena : Arena where
  signature := signature
  Law O := ∀ (w : ℍ[ℝ]) (x : EuclideanSpace ℝ (Fin 3))
      (_hw : w.re = 0) (_hs : Quaternion.normSq w < 1) (_hx : ‖x‖ ≤ 1),
    let u : Fin 3 → ℝ := fun i => (2 / (1 + Quaternion.normSq w)) * xyz w i
    let d := u 0 * x 0 + u 1 * x 1 + u 2 * x 2
    let H := Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2))
    0 < (Matrix.trace (spinFilter w * blochMatrix 1 x * (spinFilter w)ᴴ)).re ∧
      ∀ i : Fin 3, (O.readout () w x) i =
        (H * x i + (1 + d / (1 + H)) * u i) / (1 + d)

private def witnessParameter : ℍ[ℝ] := ⟨0, 1 / 2, 0, 0⟩

private def firstAxis : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

private theorem witnessStrict : Quaternion.normSq witnessParameter < 1 := by
  norm_num [witnessParameter, Quaternion.normSq_def']

private theorem firstAxisNorm : ‖firstAxis‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ 1 ^ 2
  norm_num

private theorem witnessCoordinates :
    let u : Fin 3 → ℝ := fun i =>
      (2 / (1 + Quaternion.normSq witnessParameter)) * xyz witnessParameter i
    let H := Real.sqrt (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2))
    u 0 = 4 / 5 ∧ u 1 = 0 ∧ u 2 = 0 ∧ H = 3 / 5 := by
  have hs : Quaternion.normSq witnessParameter = 1 / 4 := by
    norm_num [witnessParameter, Quaternion.normSq_def']
  have hH : Real.sqrt (1 - ((4 / 5 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2)) = 3 / 5 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 5 by norm_num)]
    congr 1
    norm_num
  dsimp only
  rw [hs]
  change (2 / (1 + 1 / 4 : ℝ)) * (1 / 2) = 4 / 5 ∧
    (2 / (1 + 1 / 4 : ℝ)) * 0 = 0 ∧ (2 / (1 + 1 / 4 : ℝ)) * 0 = 0 ∧
    Real.sqrt (1 - (((2 / (1 + 1 / 4 : ℝ)) * (1 / 2)) ^ 2 +
      ((2 / (1 + 1 / 4 : ℝ)) * 0) ^ 2 + ((2 / (1 + 1 / 4 : ℝ)) * 0) ^ 2)) = 3 / 5
  have hu : (2 / (1 + 1 / 4 : ℝ)) * (1 / 2) = 4 / 5 := by norm_num
  rw [hu, mul_zero, hH]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem firstCoordinateAtZero (O : Realization signature) (h : coordinateArena.Law O) :
    (O.readout () witnessParameter 0) 0 = 4 / 5 := by
  have value := (h witnessParameter 0 rfl witnessStrict (by simp)).2 0
  obtain ⟨hu₀, hu₁, hu₂, hH⟩ := witnessCoordinates
  dsimp only at hu₀ hu₁ hu₂ hH value
  rw [hH, hu₀, hu₁, hu₂] at value
  simpa using value

private theorem identityRejected : ¬ coordinateArena.Law identity := by
  intro h
  have value := firstCoordinateAtZero identity h
  change (0 : ℝ) = 4 / 5 at value
  norm_num at value

private theorem coordinateDepends : ObservationalDependence signature actual := by
  intro role
  cases role
  have law : coordinateArena.Law actual := @spinFilter_einstein_coordinates
  have hZero := firstCoordinateAtZero actual law
  have hAxis : (actual.readout () witnessParameter firstAxis) 0 = 1 := by
    have value := (law witnessParameter firstAxis rfl witnessStrict firstAxisNorm).2 0
    obtain ⟨hu₀, hu₁, hu₂, hH⟩ := witnessCoordinates
    dsimp only at hu₀ hu₁ hu₂ hH value
    rw [hH, hu₀, hu₁, hu₂] at value
    have x₀ : firstAxis 0 = 1 := rfl
    rw [x₀] at value
    norm_num at value
    exact value
  refine ⟨witnessParameter, 0, firstAxis, ?_⟩
  intro same
  have coordinate := congrArg (fun (x : EuclideanSpace ℝ (Fin 3)) => x 0) same
  change (actual.readout () witnessParameter 0) 0 =
    (actual.readout () witnessParameter firstAxis) 0 at coordinate
  rw [hZero, hAxis] at coordinate
  norm_num at coordinate

def coordinateSource : Registration coordinateArena (type_of% (@spinFilter_einstein_coordinates)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spinFilter_einstein_coordinates, identity, identityRejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    coordinateArena.Law actual identity identityRejected
  dependence := coordinateDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spinFilter_einstein_coordinates) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.QuaternionBlochEinstein.spinFilter_einstein_coordinates.__information_unit
  realizationName := ``coordinateSource
  realizationSource := none
  generated := false
  arena := .source ⟨coordinateArena⟩
  objectArena := .source ⟨coordinateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coordinateArena ⟨coordinateSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ w x => blochFilter (spinFilter w) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochEinstein
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochEinstein

open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochCenter (filterAxis)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochEinstein (axis_bridge)
open _root_.D5.S3.Geometry.Lorentz.QuaternionBoostFactor (filter)
namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochEinstein

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev axisSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (ℍ[ℝ]) (fun _ => ℍ[ℝ]) (fun _ => ℍ[ℝ])

private def axisActual : Realization axisSignature :=
  realize axisSignature (fun _ w q =>
    let p : ℍ[ℝ] := ⟨1, 0, -1, 0⟩
    p * filter filterAxis w q * p⁻¹) (fun e => nomatch e)

private def axisReversed : Realization axisSignature :=
  realize axisSignature (fun _ w q =>
    let p : ℍ[ℝ] := ⟨1, 0, -1, 0⟩
    p⁻¹ * filter filterAxis w q * p) (fun e => nomatch e)

private abbrev axisArena : Arena where
  signature := axisSignature
  Law O := ∀ (w q : ℍ[ℝ]),
    let p : ℍ[ℝ] := ⟨1, 0, -1, 0⟩
    let C := fun a : ℍ[ℝ] => p * a * p⁻¹
    let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    C q = ⟨q.re, -q.imK, q.imJ, q.imI⟩ ∧ C filterAxis = i ∧
      O.readout () w q = filter i (C w) (C q)

private abbrev axisWitness : ℍ[ℝ] := ⟨0, 0, 1 / 2, 0⟩

private theorem axisReversedRejected : ¬ axisArena.Law axisReversed := by
  intro law
  have same := (axis_bridge axisWitness 1).2.2.trans (law axisWitness 1).2.2.symm
  have component := congrArg (fun q : ℍ[ℝ] => q.imK) same
  norm_num [axisReversed, realize, filter, filterAxis, Quaternion.inv_def,
    Quaternion.normSq_def'] at component

private theorem axisDepends : ObservationalDependence axisSignature axisActual := by
  intro role
  cases role
  refine ⟨axisWitness, 0, 1, ?_⟩
  intro same
  have component := congrArg (fun q : ℍ[ℝ] => q.imK) same
  norm_num [axisActual, realize, filter, filterAxis, Quaternion.inv_def,
    Quaternion.normSq_def'] at component

def axisSource : Registration axisArena (type_of% (@axis_bridge)) where
  actual := axisActual
  bridge := Iff.rfl
  variation := ⟨@axis_bridge, axisReversed, axisReversedRejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    axisArena.Law axisActual axisReversed axisReversedRejected
  dependence := axisDepends

def axisRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@axis_bridge) (Realization axisSignature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.QuaternionBlochEinstein.axis_bridge.__information_unit
  realizationName := ``axisSource
  realizationSource := none
  generated := false
  arena := .source ⟨axisArena⟩
  objectArena := .source ⟨axisArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source axisArena ⟨axisSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize axisSignature (fun _ w q =>
    let p : ℍ[ℝ] := ⟨1, 0, -1, 0⟩
    p * filter filterAxis w q * p⁻¹) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochEinstein
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochEinstein

namespace Reg.D5.S3.Geometry.Lorentz.QuaternionBlochEinstein

open scoped InnerProductSpace
open _root_.D5.S3.Geometry.Lorentz.QuaternionBlochEinstein (spinFilter_einstein)

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev vectorArena : Arena where
  signature := signature
  Law O := ∀ (w : ℍ[ℝ]) (x : EuclideanSpace ℝ (Fin 3))
      (_hw : w.re = 0) (_hs : Quaternion.normSq w < 1) (_hx : ‖x‖ ≤ 1),
    let u := (2 / (1 + Quaternion.normSq w) : ℝ) • xyz w
    let H := Real.sqrt (1 - ‖u‖ ^ 2)
    0 < (Matrix.trace (spinFilter w * blochMatrix 1 x * (spinFilter w)ᴴ)).re ∧
      O.readout () w x =
        (1 + ⟪u, x⟫_ℝ)⁻¹ • (H • x + (1 + ⟪u, x⟫_ℝ / (1 + H)) • u)

private theorem vectorIdentityRejected : ¬ vectorArena.Law identity := by
  intro law
  have actualLaw : vectorArena.Law actual := @spinFilter_einstein
  have same := (law witnessParameter 0 rfl witnessStrict (by simp)).2.trans
    (actualLaw witnessParameter 0 rfl witnessStrict (by simp)).2.symm
  have coordinate := congrArg (fun (x : EuclideanSpace ℝ (Fin 3)) => x 0) same
  change (0 : ℝ) = (actual.readout () witnessParameter 0) 0 at coordinate
  rw [firstCoordinateAtZero actual (@spinFilter_einstein_coordinates)] at coordinate
  norm_num at coordinate

def vectorSource : Registration vectorArena (type_of% (@spinFilter_einstein)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spinFilter_einstein, identity, vectorIdentityRejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    vectorArena.Law actual identity vectorIdentityRejected
  dependence := coordinateDepends

def vectorRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spinFilter_einstein) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.QuaternionBlochEinstein.spinFilter_einstein.__information_unit
  realizationName := ``vectorSource
  realizationSource := none
  generated := false
  arena := .source ⟨vectorArena⟩
  objectArena := .source ⟨vectorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source vectorArena ⟨vectorSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ w x => blochFilter (spinFilter w) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.QuaternionBlochEinstein
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.QuaternionBlochEinstein
