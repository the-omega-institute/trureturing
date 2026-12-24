import D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneOrdering
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The block-count observation in the residue law for native partitions. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneCovers

open _root_.Rossi.RemainderOne
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun p => Partition p.2 p.1) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => p.val.separators + 1) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n d : ℕ} (p : Partition d n), n ≡ R.readout () ⟨n, d⟩ p [MOD d]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hbad := law (permPartition 2 (Equiv.refl (Fin 1)))
  have impossible : ¬ (1 ≡ 2 [MOD 2]) := by decide
  exact impossible hbad

def evidence : Registration arena (type_of% (@count_modEq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@count_modEq, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    let topPartition : Partition 2 3 := genuineTop (by decide) (by decide)
    let atom := permPartition 2 (Equiv.refl (Fin 3))
    refine ⟨⟨3, 2⟩, topPartition, atom, ?_⟩
    change (1 : ℕ) ≠ 3
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@count_modEq) (Realization signature) Unit Unit where
  unitName := `Rossi.RemainderOne.count_modEq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneCovers.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p.val.separators + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneCovers
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneCovers
