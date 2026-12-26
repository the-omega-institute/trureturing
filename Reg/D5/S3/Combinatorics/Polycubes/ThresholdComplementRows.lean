import D5.S3.Combinatorics.Polycubes.ThresholdComplementRows
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdComplementRows

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdComplementRows
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def empty : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k : ℕ} (w : Fin k → ℕ) {t a b : Fin k},
    (_ : t ≠ a) → (_ : t ≠ b) → (_ : a ≠ b) →
    T.readout () () (∑ i ∈ ({t,a,b} : Finset (Fin k)), w i) (w t + w a + w b)

private theorem rejects_empty : ¬ arena.Law empty := by
  intro law
  exact law (k := 3) (fun _ => 1) (t := 0) (a := 1) (b := 2) (by decide) (by decide) (by decide)

def tripleFamily : Registration arena (type_of% @triple_weight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@triple_weight,empty,rejects_empty⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_empty
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro e
    have impossible : 1 = 0 := Eq.mp (congrFun e 0) rfl
    exact Nat.one_ne_zero impossible

def tripleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@triple_weight) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdComplementRows.triple_weight
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdComplementRows.tripleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨tripleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdComplementRows
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdComplementRows
