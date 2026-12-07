import D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Readouts of the integer central-child recursion and its boundary transport. -/

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
open _root_.D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame (Triangle Vertex root centralChild)
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix
open scoped Quaternion

noncomputable section

private abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

private abbrev depthSignature (Y : Type) := signature Unit (fun _ => ℕ) (fun _ => Y)

private theorem depthDependence {Y : Type} (observe : ℕ → Y)
    (changes : observe 0 ≠ observe 1) :
    ObservationalDependence (depthSignature Y)
      (realize (depthSignature Y) (fun _ _ n => observe n) (fun e => nomatch e)) :=
  fun _ => ⟨(), 0, 1, changes⟩

/-! The child column matrix changes when the parent advances one central step. -/

private abbrev childColumnsSignature := signature Unit (fun _ => Triangle) (fun _ => IntMatrix)

private def childColumnsActual : Realization childColumnsSignature :=
  realize childColumnsSignature (fun _ _ t => columns (centralChild t)) (fun e => nomatch e)

private def childColumnsAtRoot : Realization childColumnsSignature :=
  realize childColumnsSignature (fun _ _ _ => columns (centralChild root)) (fun e => nomatch e)

private abbrev childColumnsArena : Arena where
  signature := childColumnsSignature
  Law R := ∀ t : Triangle,
    R.readout () () t = columns t * centralMatrix

private theorem childColumnsChange :
    columns (centralChild root) ≠ columns (centralChild (centralChild root)) := by
  intro h
  have entry := congrArg (fun m : IntMatrix => m 1 0) h
  exact (by decide : (1 : ℤ) ≠ 2) entry

private theorem childColumnsRejectsRoot : ¬childColumnsArena.Law childColumnsAtRoot := by
  intro law
  exact childColumnsChange ((law (centralChild root)).trans (columns_centralChild _).symm)

def childColumnsEvidence : Registration childColumnsArena (type_of% @columns_centralChild) where
  actual := childColumnsActual
  bridge := Iff.rfl
  variation := ⟨@columns_centralChild, childColumnsAtRoot, childColumnsRejectsRoot⟩
  sensitivity := sensitivity childColumnsArena.Law childColumnsActual childColumnsAtRoot childColumnsRejectsRoot
  dependence := fun _ => ⟨(), root, centralChild root, childColumnsChange⟩

def childColumnsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@columns_centralChild) (Realization childColumnsSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.childColumnsUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.childColumnsEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨childColumnsArena⟩
  objectArena := .source ⟨childColumnsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source childColumnsArena ⟨childColumnsEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize childColumnsSignature (fun _ _ t => columns (centralChild t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The depth-indexed column matrix distinguishes the root from its central child. -/

private abbrev depthColumnsSignature := depthSignature (IntMatrix)

private def depthColumnsActual : Realization depthColumnsSignature :=
  realize depthColumnsSignature (fun _ _ n => columns (centralTriangle n)) (fun e => nomatch e)

private def depthColumnsAtRoot : Realization depthColumnsSignature :=
  realize depthColumnsSignature (fun _ _ _ => columns (centralTriangle 0)) (fun e => nomatch e)

private abbrev depthColumnsArena : Arena where
  signature := depthColumnsSignature
  Law R := ∀ n : ℕ,
    R.readout () () n = centralMatrix ^ n

private theorem depthColumnsChange :
    columns (centralTriangle 0) ≠ columns (centralTriangle 1) := by
  intro h
  have entry := congrArg (fun m : IntMatrix => m 1 0) h
  exact (by decide : (0 : ℤ) ≠ 1) entry

private theorem depthColumnsRejectsRoot : ¬depthColumnsArena.Law depthColumnsAtRoot := by
  intro law
  exact depthColumnsChange ((law 1).trans (columns_centralTriangle 1).symm)

def depthColumnsEvidence : Registration depthColumnsArena (type_of% @columns_centralTriangle) where
  actual := depthColumnsActual
  bridge := Iff.rfl
  variation := ⟨@columns_centralTriangle, depthColumnsAtRoot, depthColumnsRejectsRoot⟩
  sensitivity := sensitivity depthColumnsArena.Law depthColumnsActual depthColumnsAtRoot depthColumnsRejectsRoot
  dependence := depthDependence (fun n => columns (centralTriangle n)) depthColumnsChange

def depthColumnsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@columns_centralTriangle) (Realization depthColumnsSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.depthColumnsUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.depthColumnsEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨depthColumnsArena⟩
  objectArena := .source ⟨depthColumnsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source depthColumnsArena ⟨depthColumnsEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize depthColumnsSignature (fun _ _ n => columns (centralTriangle n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The affine Gram offset records the closed-form scale while the law retains nonnegativity. -/

private abbrev offsetSignature := depthSignature (ℤ)

private def offsetActual : Realization offsetSignature :=
  realize offsetSignature (fun _ _ n => 1 + 3 * gramOffset n) (fun e => nomatch e)

private def offsetAtRoot : Realization offsetSignature :=
  realize offsetSignature (fun _ _ _ => 1 + 3 * gramOffset 0) (fun e => nomatch e)

private abbrev offsetArena : Arena where
  signature := offsetSignature
  Law R := ∀ n : ℕ,
    0 ≤ gramOffset n ∧ R.readout () () n = 4 ^ n

private theorem offsetChange :
    1 + 3 * gramOffset 0 ≠ 1 + 3 * gramOffset 1 := by
  decide

private theorem offsetRejectsRoot : ¬offsetArena.Law offsetAtRoot := by
  intro law
  exact offsetChange ((law 1).2.trans (offset_spec 1).2.symm)

def offsetEvidence : Registration offsetArena (type_of% @offset_spec) where
  actual := offsetActual
  bridge := Iff.rfl
  variation := ⟨@offset_spec, offsetAtRoot, offsetRejectsRoot⟩
  sensitivity := sensitivity offsetArena.Law offsetActual offsetAtRoot offsetRejectsRoot
  dependence := depthDependence (fun n => 1 + 3 * gramOffset n) offsetChange

def offsetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@offset_spec) (Realization offsetSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.offsetUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.offsetEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨offsetArena⟩
  objectArena := .source ⟨offsetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source offsetArena ⟨offsetEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize offsetSignature (fun _ _ n => 1 + 3 * gramOffset n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The column Gram matrix detects the change in the inherited metric. -/

private abbrev gramSignature := depthSignature (IntMatrix)

private def gramActual : Realization gramSignature :=
  realize gramSignature (fun _ _ n => (centralMatrix ^ n)ᵀ * centralMatrix ^ n) (fun e => nomatch e)

private def gramAtRoot : Realization gramSignature :=
  realize gramSignature (fun _ _ _ => (centralMatrix ^ 0)ᵀ * centralMatrix ^ 0) (fun e => nomatch e)

private abbrev gramArena : Arena where
  signature := gramSignature
  Law R := ∀ n : ℕ,
    R.readout () () n = gramMatrix (gramOffset n)

private theorem gramChange :
    (centralMatrix ^ 0)ᵀ * centralMatrix ^ 0 ≠ (centralMatrix ^ 1)ᵀ * centralMatrix ^ 1 := by
  rw [centralMatrix_gram, centralMatrix_gram]
  intro h
  have entry := congrArg (fun m : IntMatrix => m 0 0) h
  exact (by decide : (1 : ℤ) ≠ 2) entry

private theorem gramRejectsRoot : ¬gramArena.Law gramAtRoot := by
  intro law
  exact gramChange ((law 1).trans (centralMatrix_gram 1).symm)

def gramEvidence : Registration gramArena (type_of% @centralMatrix_gram) where
  actual := gramActual
  bridge := Iff.rfl
  variation := ⟨@centralMatrix_gram, gramAtRoot, gramRejectsRoot⟩
  sensitivity := sensitivity gramArena.Law gramActual gramAtRoot gramRejectsRoot
  dependence := depthDependence (fun n => (centralMatrix ^ n)ᵀ * centralMatrix ^ n) gramChange

def gramRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centralMatrix_gram) (Realization gramSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.gramUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.gramEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨gramArena⟩
  objectArena := .source ⟨gramArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gramArena ⟨gramEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gramSignature (fun _ _ n => (centralMatrix ^ n)ᵀ * centralMatrix ^ n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The oriented determinant is the varying volume readout. -/

private abbrev determinantSignature := depthSignature (ℤ)

private def determinantActual : Realization determinantSignature :=
  realize determinantSignature (fun _ _ n => (centralMatrix ^ n).det) (fun e => nomatch e)

private def determinantAtRoot : Realization determinantSignature :=
  realize determinantSignature (fun _ _ _ => (centralMatrix ^ 0).det) (fun e => nomatch e)

private abbrev determinantArena : Arena where
  signature := determinantSignature
  Law R := ∀ n : ℕ,
    R.readout () () n = 2 ^ n

private theorem determinantChange :
    (centralMatrix ^ 0).det ≠ (centralMatrix ^ 1).det := by
  rw [centralMatrix_det, centralMatrix_det]
  decide

private theorem determinantRejectsRoot : ¬determinantArena.Law determinantAtRoot := by
  intro law
  exact determinantChange ((law 1).trans (centralMatrix_det 1).symm)

def determinantEvidence : Registration determinantArena (type_of% @centralMatrix_det) where
  actual := determinantActual
  bridge := Iff.rfl
  variation := ⟨@centralMatrix_det, determinantAtRoot, determinantRejectsRoot⟩
  sensitivity := sensitivity determinantArena.Law determinantActual determinantAtRoot determinantRejectsRoot
  dependence := depthDependence (fun n => (centralMatrix ^ n).det) determinantChange

def determinantRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centralMatrix_det) (Realization determinantSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.determinantUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.determinantEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨determinantArena⟩
  objectArena := .source ⟨determinantArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source determinantArena ⟨determinantEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize determinantSignature (fun _ _ n => (centralMatrix ^ n).det) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The first edge dot records the Gram offset in the full six-equality law. -/

private abbrev dotsSignature := depthSignature ℤ

private def dotsActual : Realization dotsSignature :=
  realize dotsSignature
    (fun _ _ n => ((centralTriangle n).a.dot (centralTriangle n).b : ℤ))
    (fun e => nomatch e)

private def dotsAtRoot : Realization dotsSignature :=
  realize dotsSignature
    (fun _ _ _ => ((centralTriangle 0).a.dot (centralTriangle 0).b : ℤ))
    (fun e => nomatch e)

private abbrev dotsArena : Arena where
  signature := dotsSignature
  Law R := ∀ n : ℕ,
    let t := centralTriangle n
    let h := gramOffset n
    (t.a.sqNorm : ℤ) = 1 + h ∧ (t.b.sqNorm : ℤ) = 1 + h ∧
      (t.c.sqNorm : ℤ) = 1 + h ∧ R.readout () () n = h ∧
      (t.b.dot t.c : ℤ) = h ∧ (t.c.dot t.a : ℤ) = h

private theorem dotsChange :
    ((centralTriangle 0).a.dot (centralTriangle 0).b : ℤ) ≠
      ((centralTriangle 1).a.dot (centralTriangle 1).b : ℤ) := by
  decide

private theorem dotsRejectsRoot : ¬dotsArena.Law dotsAtRoot := by
  intro law
  exact dotsChange ((law 1).2.2.2.1.trans (centralTriangle_dots 1).2.2.2.1.symm)

def dotsEvidence : Registration dotsArena (type_of% @centralTriangle_dots) where
  actual := dotsActual
  bridge := Iff.rfl
  variation := ⟨centralTriangle_dots, dotsAtRoot, dotsRejectsRoot⟩
  sensitivity := sensitivity dotsArena.Law dotsActual dotsAtRoot dotsRejectsRoot
  dependence := depthDependence
    (fun n => ((centralTriangle n).a.dot (centralTriangle n).b : ℤ)) dotsChange

def dotsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centralTriangle_dots) (Realization dotsSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.dotsUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.dotsEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨dotsArena⟩
  objectArena := .source ⟨dotsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source dotsArena ⟨dotsEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dotsSignature
    (fun _ _ n => ((centralTriangle n).a.dot (centralTriangle n).b : ℤ))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The exact integer Hamilton product changes along the central branch. -/

private abbrev boundarySignature := depthSignature (ℍ[ℤ])

private def boundaryActual : Realization boundarySignature :=
  realize boundarySignature (fun _ _ n => integerBoundary n) (fun e => nomatch e)

private def boundaryAtRoot : Realization boundarySignature :=
  realize boundarySignature (fun _ _ _ => integerBoundary 0) (fun e => nomatch e)

private abbrev boundaryArena : Arena where
  signature := boundarySignature
  Law R := ∀ n : ℕ,
    R.readout () () n = (2 * (1 + gramOffset n)) • representative n

private theorem boundaryChange :
    integerBoundary 0 ≠ integerBoundary 1 := by
  intro h
  have scalar := congrArg QuaternionAlgebra.re h
  exact (by decide : (2 : ℤ) ≠ 40) scalar

private theorem boundaryRejectsRoot : ¬boundaryArena.Law boundaryAtRoot := by
  intro law
  exact boundaryChange ((law 1).trans (integerBoundary_eq 1).symm)

def boundaryEvidence : Registration boundaryArena (type_of% @integerBoundary_eq) where
  actual := boundaryActual
  bridge := Iff.rfl
  variation := ⟨@integerBoundary_eq, boundaryAtRoot, boundaryRejectsRoot⟩
  sensitivity := sensitivity boundaryArena.Law boundaryActual boundaryAtRoot boundaryRejectsRoot
  dependence := depthDependence (fun n => integerBoundary n) boundaryChange

def boundaryRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integerBoundary_eq) (Realization boundarySignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.boundaryUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.boundaryEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryArena⟩
  objectArena := .source ⟨boundaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryArena ⟨boundaryEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundarySignature (fun _ _ n => integerBoundary n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The scalar positivity clause stays in the law alongside the observed phase square. -/

private abbrev phaseSignature := depthSignature (ℚ)

private def phaseActual : Realization phaseSignature :=
  realize phaseSignature (fun _ _ n => phaseSq (integerBoundary n)) (fun e => nomatch e)

private def phaseAtRoot : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ => phaseSq (integerBoundary 0)) (fun e => nomatch e)

private abbrev phaseArena : Arena where
  signature := phaseSignature
  Law R := ∀ n : ℕ,
    let h : ℚ := (gramOffset n : ℚ)
    0 < (integerBoundary n).re ∧
      R.readout () () n = 4 ^ n / ((1 + h) * (1 + 4 * h) ^ 2)

private theorem phaseChange :
    phaseSq (integerBoundary 0) ≠ phaseSq (integerBoundary 1) := by
  rw [(phaseSq_integerBoundary 0).2, (phaseSq_integerBoundary 1).2]
  norm_num [gramOffset]

private theorem phaseRejectsRoot : ¬phaseArena.Law phaseAtRoot := by
  intro law
  exact phaseChange ((law 1).2.trans (phaseSq_integerBoundary 1).2.symm)

def phaseEvidence : Registration phaseArena (type_of% @phaseSq_integerBoundary) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@phaseSq_integerBoundary, phaseAtRoot, phaseRejectsRoot⟩
  sensitivity := sensitivity phaseArena.Law phaseActual phaseAtRoot phaseRejectsRoot
  dependence := depthDependence (fun n => phaseSq (integerBoundary n)) phaseChange

def phaseRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phaseSq_integerBoundary) (Realization phaseSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.phaseUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw.phaseEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨phaseEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ _ n => phaseSq (integerBoundary n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
