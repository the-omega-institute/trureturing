import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open private digitAt from D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine

set_option autoImplicit false

noncomputable section

private abbrev zeroCell : Cell := (0, 0, 0)
private abbrev otherCell : Cell := (1, 0, 0)

private abbrev inverseSignature : Signature :=
  signature Unit (fun _ => Arrow) (fun _ => Arrow)

private def inverseActual : Realization inverseSignature :=
  realize inverseSignature (fun _ _ f => Arrow.inv f) (fun e => nomatch e)

private def inverseErased : Realization inverseSignature :=
  realize inverseSignature (fun _ _ _ => Arrow.id zeroCell) (fun e => nomatch e)

private abbrev inverseArena : Arena where
  signature := inverseSignature
  Law O := ∀ f : Arrow,
    Arrow.comp (Arrow.id f.target) f = some f ∧ Arrow.comp f (Arrow.id f.source) = some f ∧
    Arrow.comp (O.readout () () f) f = some (Arrow.id f.source) ∧
    Arrow.comp f (Arrow.inv f) = some (Arrow.id f.target)

private theorem inverse_erasure_rejected : ¬ inverseArena.Law inverseErased := by
  intro bad
  let f : Arrow := ⟨zeroCell, otherCell⟩
  have h := (bad f).2.2.1
  change Arrow.comp (Arrow.id zeroCell) f = some (Arrow.id zeroCell) at h
  exact (by decide +kernel : Arrow.comp (Arrow.id zeroCell) f ≠ some (Arrow.id zeroCell)) h

private theorem inverse_dependence : ObservationalDependence inverseSignature inverseActual := by
  intro role
  cases role
  refine ⟨(), Arrow.id zeroCell, Arrow.id otherCell, ?_⟩
  change Arrow.inv (Arrow.id zeroCell) ≠ Arrow.inv (Arrow.id otherCell)
  decide +kernel

def inverseFamily : Registration inverseArena (type_of% @Arrow.identities_and_inverses) where
  actual := inverseActual
  bridge := Iff.rfl
  variation := ⟨@Arrow.identities_and_inverses, inverseErased, inverse_erasure_rejected⟩
  sensitivity := sensitivity inverseArena.Law inverseActual inverseErased inverse_erasure_rejected
  dependence := inverse_dependence

def inverseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Arrow.identities_and_inverses) (Realization inverseSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Arrow.identities_and_inverses.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations.inverseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨inverseArena⟩
  objectArena := .source ⟨inverseArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source inverseArena ⟨inverseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize inverseSignature (fun _ _ f => Arrow.inv f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev arrowCompSignature : Signature :=
  signature Arrow (fun _ => Arrow) (fun _ => Option Arrow)

private def arrowCompActual : Realization arrowCompSignature :=
  realize arrowCompSignature (fun _ g f => Arrow.comp g f) (fun e => nomatch e)

private def arrowCompErased : Realization arrowCompSignature :=
  realize arrowCompSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arrowAssocArena : Arena where
  signature := arrowCompSignature
  Law O := ∀ h g f : Arrow,
    (Arrow.comp h g).bind (fun j => Arrow.comp j f) = (O.readout () g f).bind (Arrow.comp h)

private theorem arrow_assoc_erasure_rejected : ¬ arrowAssocArena.Law arrowCompErased := by
  intro bad
  let a := Arrow.id zeroCell
  have h := bad a a a
  change some a = (none : Option Arrow) at h
  exact (by decide +kernel : some a ≠ (none : Option Arrow)) h

private theorem arrow_comp_dependence : ObservationalDependence arrowCompSignature arrowCompActual := by
  intro role
  cases role
  refine ⟨Arrow.id zeroCell, Arrow.id zeroCell, Arrow.id otherCell, ?_⟩
  change Arrow.comp (Arrow.id zeroCell) (Arrow.id zeroCell) ≠
    Arrow.comp (Arrow.id zeroCell) (Arrow.id otherCell)
  decide +kernel

def arrowAssocFamily : Registration arrowAssocArena (type_of% @Arrow.comp_assoc) where
  actual := arrowCompActual
  bridge := Iff.rfl
  variation := ⟨@Arrow.comp_assoc, arrowCompErased, arrow_assoc_erasure_rejected⟩
  sensitivity := sensitivity arrowAssocArena.Law arrowCompActual arrowCompErased
    arrow_assoc_erasure_rejected
  dependence := arrow_comp_dependence

def arrowAssocAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Arrow.comp_assoc) (Realization arrowCompSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Arrow.comp_assoc.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations.arrowAssocFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arrowAssocArena⟩
  objectArena := .source ⟨arrowAssocArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arrowAssocArena ⟨arrowAssocFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arrowCompSignature (fun _ g f => Arrow.comp g f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev affineCompSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => Affine)

private def affineCompActual : Realization affineCompSignature :=
  realize affineCompSignature (fun _ g f => comp g f) (fun e => nomatch e)

private def affineCompErased : Realization affineCompSignature :=
  realize affineCompSignature (fun _ _ _ => constant zeroCell) (fun e => nomatch e)

private abbrev affineAssocArena : Arena where
  signature := affineCompSignature
  Law O := ∀ h g f : Affine, comp (comp h g) f = comp h (O.readout () g f)

private theorem affine_assoc_erasure_rejected : ¬ affineAssocArena.Law affineCompErased := by
  intro bad
  have h := bad identity identity identity
  change identity = constant zeroCell at h
  exact (by decide +kernel : identity ≠ constant zeroCell) h

private theorem affine_comp_dependence : ObservationalDependence affineCompSignature affineCompActual := by
  intro role
  cases role
  refine ⟨identity, identity, constant zeroCell, ?_⟩
  change comp identity identity ≠ comp identity (constant zeroCell)
  decide +kernel

def affineAssocFamily : Registration affineAssocArena (type_of% @comp_assoc) where
  actual := affineCompActual
  bridge := Iff.rfl
  variation := ⟨@comp_assoc, affineCompErased, affine_assoc_erasure_rejected⟩
  sensitivity := sensitivity affineAssocArena.Law affineCompActual affineCompErased
    affine_assoc_erasure_rejected
  dependence := affine_comp_dependence

def affineAssocAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@comp_assoc) (Realization affineCompSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.comp_assoc.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations.affineAssocFamily
  realizationSource := none
  generated := false
  arena := .source ⟨affineAssocArena⟩
  objectArena := .source ⟨affineAssocArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source affineAssocArena ⟨affineAssocFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize affineCompSignature (fun _ g f => comp g f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rankSignature : Signature :=
  signature Unit (fun _ => Affine) (fun _ => ℕ)

private def rankActual : Realization rankSignature :=
  realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e)

private def rankErased : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev unitArena : Arena where
  signature := rankSignature
  Law O := ∀ f : Affine, IsUnit f ↔ O.readout () () f = 3

private theorem unit_rank_erasure_rejected : ¬ unitArena.Law rankErased := by
  intro bad
  have hUnit : IsUnit identity := isUnit_one
  have h := (bad identity).1 hUnit
  exact (by decide : (0 : ℕ) ≠ 3) h

private theorem rank_dependence : ObservationalDependence rankSignature rankActual := by
  intro role
  cases role
  refine ⟨(), identity, constant zeroCell, ?_⟩
  change rank identity ≠ rank (constant zeroCell)
  decide +kernel

def unitRankFamily : Registration unitArena (type_of% @isUnit_iff_rank_three) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@isUnit_iff_rank_three, rankErased, unit_rank_erasure_rejected⟩
  sensitivity := sensitivity unitArena.Law rankActual rankErased unit_rank_erasure_rejected
  dependence := rank_dependence

def unitRankAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isUnit_iff_rank_three) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.isUnit_iff_rank_three.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations.unitRankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨unitArena⟩
  objectArena := .source ⟨unitArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source unitArena ⟨unitRankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature (fun _ _ f => rank f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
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

private abbrev squareSignature : Signature :=
  signature Unit (fun _ => Affine) (fun _ => Affine)

private def squareActual : Realization squareSignature :=
  realize squareSignature (fun _ _ f => comp f f) (fun e => nomatch e)

private def squareErased : Realization squareSignature :=
  realize squareSignature (fun _ _ _ => identity) (fun e => nomatch e)

private abbrev idempotentArena : Arena where
  signature := squareSignature
  Law O := ∀ f : Affine, O.readout () () f = f ↔
    ∀ i : Fin 3, digitAt f.scale i = 0 ∨ (digitAt f.scale i = 1 ∧ digitAt f.shift i = 0)

private theorem square_erasure_rejected : ¬ idempotentArena.Law squareErased := by
  intro bad
  let f := constant zeroCell
  have hCoordinates := (idempotent_iff f).1 (by decide +kernel)
  have h := (bad f).2 hCoordinates
  exact (by decide +kernel : identity ≠ f) h

private theorem square_dependence : ObservationalDependence squareSignature squareActual := by
  intro role
  cases role
  refine ⟨(), identity, constant zeroCell, ?_⟩
  change comp identity identity ≠ comp (constant zeroCell) (constant zeroCell)
  decide +kernel

def idempotentFamily : Registration idempotentArena (type_of% @idempotent_iff) where
  actual := squareActual
  bridge := Iff.rfl
  variation := ⟨@idempotent_iff, squareErased, square_erasure_rejected⟩
  sensitivity := sensitivity idempotentArena.Law squareActual squareErased square_erasure_rejected
  dependence := square_dependence

def idempotentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@idempotent_iff) (Realization squareSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.idempotent_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations.idempotentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨idempotentArena⟩
  objectArena := .source ⟨idempotentArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source idempotentArena ⟨idempotentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize squareSignature (fun _ _ f => comp f f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.Operations

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.ActionComposition

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev actionSignature : Signature :=
  signature (Σ _ : Affine, Affine) (fun _ => Cell) (fun _ => Cell)

private def actual : Realization actionSignature :=
  realize actionSignature (fun _ p x => eval (comp p.1 p.2) x) (fun e => nomatch e)

private def erased : Realization actionSignature :=
  realize actionSignature (fun _ _ _ => (0, 0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := actionSignature
  Law O := ∀ (g f : Affine) (x : Cell), O.readout () ⟨g, f⟩ x = eval g (eval f x)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hit := law identity identity (1, 0, 0)
  change (0, 0, 0) = eval identity (eval identity (1, 0, 0)) at hit
  simp only [eval_identity] at hit
  exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.fst hit)

private theorem actual_depends : ObservationalDependence actionSignature actual := by
  intro _
  refine ⟨⟨identity, identity⟩, (0, 0, 0), (1, 0, 0), ?_⟩
  change eval (comp identity identity) (0, 0, 0) ≠ eval (comp identity identity) (1, 0, 0)
  simp only [eval_comp, eval_identity]
  decide

def family : Registration arena (type_of% @eval_comp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eval_comp, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_comp) (Realization actionSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.eval_comp.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.ActionComposition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize actionSignature (fun _ p x => eval (comp p.1 p.2) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.ActionComposition

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixComposition

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell CellMatrix forwardAffine)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev matrixSignature : Signature :=
  signature Affine (fun _ => Affine) (fun _ => CellMatrix)

private def actual : Realization matrixSignature :=
  realize matrixSignature
    (fun _ g f => forwardAffine g.scale g.shift * forwardAffine f.scale f.shift)
    (fun e => nomatch e)

private def erased : Realization matrixSignature :=
  realize matrixSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := matrixSignature
  Law O := ∀ g f : Affine,
    O.readout () g f = forwardAffine (comp g f).scale (comp g f).shift

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hit := law identity identity
  change (0 : CellMatrix) = forwardAffine (comp identity identity).scale
    (comp identity identity).shift at hit
  rw [← forwardAffine_mul, forwardAffine_identity, one_mul] at hit
  exact zero_ne_one hit

private theorem actual_depends : ObservationalDependence matrixSignature actual := by
  intro _
  let origin : Cell := (0, 0, 0)
  let reset := constant (1, 0, 0)
  refine ⟨identity, identity, reset, ?_⟩
  change forwardAffine identity.scale identity.shift * forwardAffine identity.scale identity.shift ≠
    forwardAffine identity.scale identity.shift * forwardAffine reset.scale reset.shift
  simp only [forwardAffine_identity, one_mul]
  intro equal
  exact (by decide +kernel :
    (1 : CellMatrix) origin origin ≠ forwardAffine reset.scale reset.shift origin origin)
    (congrFun (congrFun equal origin) origin)

def family : Registration arena (type_of% @forwardAffine_mul) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@forwardAffine_mul, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@forwardAffine_mul) (Realization matrixSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.forwardAffine_mul.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixComposition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature
    (fun _ g f => forwardAffine g.scale g.shift * forwardAffine f.scale f.shift)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixComposition

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixIdentity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Algebra.AffineWalsh (Cell CellMatrix forwardAffine)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev matrixSignature : Signature :=
  signature Unit (fun _ => Cell) (fun _ => CellMatrix)

private def actual : Realization matrixSignature :=
  realize matrixSignature (fun _ _ b => forwardAffine identity.scale b) (fun e => nomatch e)

private def erased : Realization matrixSignature :=
  realize matrixSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := matrixSignature
  Law O := O.readout () () identity.shift = 1

private theorem erased_fails : ¬ arena.Law erased :=
  zero_ne_one

private theorem actual_depends : ObservationalDependence matrixSignature actual := by
  intro _
  refine ⟨(), (0, 0, 0), (1, 0, 0), ?_⟩
  change forwardAffine identity.scale (0, 0, 0) ≠ forwardAffine identity.scale (1, 0, 0)
  intro equal
  exact (by decide +kernel :
    forwardAffine identity.scale (0, 0, 0) (0, 0, 0) (0, 0, 0) ≠
    forwardAffine identity.scale (1, 0, 0) (0, 0, 0) (0, 0, 0))
    (congrFun (congrFun equal (0, 0, 0)) (0, 0, 0))

def family : Registration arena (type_of% @forwardAffine_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@forwardAffine_identity, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@forwardAffine_identity) (Realization matrixSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.forwardAffine_identity.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixIdentity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matrixSignature (fun _ _ b => forwardAffine identity.scale b)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine.MatrixIdentity
