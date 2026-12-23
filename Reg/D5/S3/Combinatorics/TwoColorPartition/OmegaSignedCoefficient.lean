import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit PowerSeries
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient

namespace Reg.D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℕ) (fun _ => ℤ)

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => weighted n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, r.readout () () (2*n) = signed (2*n)

noncomputable def bad : Realization signature :=
  realize signature (fun _ _ _ => (1 : ℤ)) (fun e => nomatch e)

private theorem bad_not_law : ¬ arena.Law bad := by
  intro h
  have ht := h 0

  change (1 : ℤ) = signed (2*0) at ht
  exact (by decide : ¬ (1 : ℤ) = signed (2*0)) ht

private theorem different : weighted 0 ≠ weighted 2 := by
  change weighted (2*0) ≠ weighted (2*1)
  rw [_root_.D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient.result,
    _root_.D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient.result]
  decide

noncomputable def registration : Registration arena
    (type_of% (@_root_.D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient.result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient.result,
    bad, bad_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_not_law
  dependence := fun _ => ⟨(), 0, 2, different⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient.result)
    (type_of% (realize signature (fun _ _ n => weighted n) (fun e => nomatch e)))
    Unit Unit where
  unitName := `D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => weighted n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[ "body", "fn", "arg" ]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.TwoColorPartition.OmegaSignedCoefficient
