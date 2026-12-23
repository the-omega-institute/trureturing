import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TwoColorPartition.OmegaOddModEight
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit PowerSeries
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.TwoColorPartition.OmegaOddModFour

namespace Reg.D5.S3.Combinatorics.TwoColorPartition.OmegaOddModEight

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℕ) (fun _ => ℤ)

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => omegaCoeff n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, (8 : ℤ) ∣ r.readout () () (8*n+6)

noncomputable def bad : Realization signature :=
  realize signature (fun _ _ _ => (1 : ℤ)) (fun e => nomatch e)

private theorem bad_not_law : ¬ arena.Law bad := by
  intro h
  have ht := h 0
  change (8 : ℤ) ∣ 1 at ht
  exact (by decide : ¬ (8 : ℤ) ∣ 1) ht

private theorem different : omegaCoeff 0 ≠ omegaCoeff 1 := by
  let r := _root_.D5.S3.Combinatorics.TwoColorPartition.AndrewsElBachraouiDefs.geom
  let f (i : ℕ) : PowerSeries ℤ := X^(2*i*(i+1)+1) *
      (∏ j ∈ Finset.range (i+1), r (2*j+1))^2
  have form (n : ℕ) : omegaCoeff n =
      ∑ i ∈ Finset.range (n+1), coeff n (f i) :=
    coeff_mk n (fun j => ∑ i ∈ Finset.range (j+1), coeff j (f i))
  have c : constantCoeff (r 1) = 1 := by
    rw [← coeff_zero_eq_constantCoeff]
    change coeff 0 (PowerSeries.mk (fun t => if 1 ∣ t then (1 : ℤ) else 0)) = 1
    simp
  rw [form,form]
  norm_num [Finset.sum_range_succ, f, coeff_X_pow_mul', coeff_zero_eq_constantCoeff,c]

noncomputable def registration : Registration arena
    (type_of% (@_root_.D5.S3.Combinatorics.TwoColorPartition.OmegaOddModEight.result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Combinatorics.TwoColorPartition.OmegaOddModEight.result,
    bad, bad_not_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_not_law
  dependence := fun _ => ⟨(), 0, 1, different⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@_root_.D5.S3.Combinatorics.TwoColorPartition.OmegaOddModEight.result)
    (type_of% (realize signature (fun _ _ n => omegaCoeff n) (fun e => nomatch e)))
    Unit Unit where
  unitName := `D5.S3.Combinatorics.TwoColorPartition.OmegaOddModEight.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TwoColorPartition.OmegaOddModEight.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => omegaCoeff n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TwoColorPartition.OmegaOddModEight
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

end Reg.D5.S3.Combinatorics.TwoColorPartition.OmegaOddModEight
