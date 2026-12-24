import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The leastness readout on sets of orders admitting a zero-forcing failure. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum

open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum
open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicLogConcavity (whiteCoefficient)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set ℕ) (fun _ => ℕ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ counts => IsLeast counts) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private def failingOrders : Set ℕ :=
  {n | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
    (∀ u, (H.neighborFinset u).card ≤ 3) ∧
      ∃ i : ℕ, whiteCoefficient Hᶜ (i + 1) ^ 2 <
        whiteCoefficient Hᶜ i * whiteCoefficient Hᶜ (i + 2)}

private def arena : Arena where
  signature := signature
  Law R := R.readout () () failingOrders 35

private theorem rejected_law : ¬ arena.Law rejected :=
  fun h => h

def leastOrderFamily : Registration arena (type_of% @order35_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨order35_minimum, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), failingOrders, (∅ : Set ℕ), ?_⟩
    intro h
    have hLeast : IsLeast failingOrders 35 = IsLeast (∅ : Set ℕ) 35 := congrFun h 35
    exact (hLeast.mp order35_minimum).1

def leastOrderAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@order35_minimum) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``order35_minimum "__information_unit"
  realizationName := ``leastOrderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨leastOrderFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ counts => IsLeast counts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum
