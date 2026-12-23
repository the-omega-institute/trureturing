import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound reading of the fixed-point difference in Mao's Table 4 row 5. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive

open LeanInformationAudit Equiv
open _root_.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
open _root_.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Perm (Fin (n + 1))) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  decide_cbv

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = fix p 0 - fix (inversionRotation p) 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  have good := table4_row5 (1 : Perm (Fin 1))
  rw [← good] at bad
  change (1 : ℤ) = fix (1 : Perm (Fin 1)) 0 - fix (1 : Perm (Fin 1)) 0 at bad
  omega

def family : Registration arena (type_of% @table4_row5) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table4_row5, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row5) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive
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

end Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoaticRowFive
