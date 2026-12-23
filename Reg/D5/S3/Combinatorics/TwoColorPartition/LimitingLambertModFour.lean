import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit PowerSeries
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour

namespace Reg.D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℕ) (fun _ => ℤ)

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => contribution n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, (4 : ℤ) ∣ r.readout () () (4*n+1)

noncomputable def bad : Realization signature :=
  realize signature (fun _ _ _ => (1 : ℤ)) (fun e => nomatch e)

private theorem bad_not_law : ¬ arena.Law bad := by
  intro h
  have ht := h 0
  change (4 : ℤ) ∣ 1 at ht
  exact (by decide : ¬ (4 : ℤ) ∣ 1) ht


private theorem different : contribution 0 ≠ contribution 1 := by
  have c : contribution 0 = 1 := by
    let u := fun i : ℕ => invOfUnit (∏ j ∈ Finset.range (i+1), (1+(X:PowerSeries ℤ)^(1+2*j))) 1
    have h : contribution 0 =
        coeff 0 (((∏ j ∈ Finset.range 2, (1+(X:PowerSeries ℤ)^(2+2*j))) *
          invOfUnit (∏ j ∈ Finset.range 2, (1-(X:PowerSeries ℤ)^(1+2*j))) 1 ^ 2) *
          (∑ i ∈ Finset.range 2, X^(i*(i+1)) * (∏ j ∈ Finset.range i, (1+X^(2+2*j))) * (u i)^2)) := rfl
    rw [h,coeff_zero_eq_constantCoeff]
    norm_num [Finset.sum_range_succ,Finset.prod_range_succ,u,constantCoeff_invOfUnit]
  intro e
  have h := _root_.D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour.result 0
  change (4:ℤ) ∣ contribution 1 at h
  rw [← e,c] at h
  exact (by decide : ¬ (4:ℤ) ∣ 1) h

noncomputable def registration : Registration arena
    (type_of% (@_root_.D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour.result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour.result,
    bad, bad_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_not_law
  dependence := fun _ => ⟨(), 0, 1, different⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour.result)
    (type_of% (realize signature (fun _ _ n => contribution n) (fun e => nomatch e)))
    Unit Unit where
  unitName := `D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => contribution n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[ "body", "arg" ]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.TwoColorPartition.LimitingLambertModFour
