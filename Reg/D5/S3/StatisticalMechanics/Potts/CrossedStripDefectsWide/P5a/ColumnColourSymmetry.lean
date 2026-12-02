import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.ColumnColourSymmetry
import D5.S3.ConceptDynamics.InformationEscape.DependentFamily
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.ColumnColourSymmetry

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233178Chromatic (Column)
open _root_.D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.HardinA229538Strip (cost edges)
open _root_.D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.ColumnColourSymmetry
open _root_.D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer (bondDefects)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233178Recurrence (columnEquiv)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature := _root_.Reg.Support.SingleDependentReadout.signature
  (Fin 25 → List (Fin 25)) (fun _ => Fin 25) (fun _ => List (Fin 25))

def actual : Realization signature :=
  realize signature (fun _ classes c => classes c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ classes c => 0 :: classes c) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {next : Column → List Column} {d : ℕ} {label : Column → Fin 25},
    (∀ (e : Equiv.Perm (Fin 3)) (p : Column),
      label (columnEquiv.symm (e ∘ columnEquiv p)) = label p) →
    (∀ p, next p = (List.finRange 243).filter (fun q => decide (cost p q = d))) →
    ∀ (classes : Fin 25 → List (Fin 25)),
    (∀ c : Fin 41, ((next (colorRepresentative c)).map label).Perm
      (classes (label (colorRepresentative c)))) →
    ∀ p : Column, ((next p).map label).Perm (R.readout () classes (label p))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have no_cut (p q : Column) : cost p q ≠ 14 := by
    have bound : cost p q ≤ edges.card := by
      unfold cost bondDefects
      exact Finset.card_filter_le _ _
    have card : edges.card = 13 := by decide +kernel
    omega
  have next_filter (p : Column) :
      ([] : List Column) = (List.finRange 243).filter (fun q => decide (cost p q = 14)) := by
    simp [no_cut]
  have bad := h (next := fun _ => []) (d := 14) (label := fun _ => 0) (fun _ _ => rfl) next_filter (fun _ => []) (fun _ => List.Perm.nil) 0
  change ([] : List (Fin 25)).Perm [0] at bad
  exact Nat.noConfusion bad.length_eq

def family : Registration arena (type_of% @check_representatives) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@check_representatives, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    exact ⟨(fun c => [c]), 0, 1, by decide +kernel⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@check_representatives) (Realization signature) Type Unit where
  unitName := `Reg.AColourSymmetry.auditUnit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ classes c => classes c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.ColumnColourSymmetry
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.ColumnColourSymmetry
