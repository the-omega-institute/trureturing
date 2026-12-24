import D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneOrdering
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The upper-endpoint rank observation in the grading of the completed poset. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneOrdering

open _root_.Rossi.RemainderOne
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun p => CompletedPoset p.1 (p.2 + 1)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p y => completedRank p.1 y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d k : ℕ}, 0 < d → ∀ {x y : CompletedPoset d (k + 1)},
    x ⋖ y → R.readout () ⟨d, k⟩ y = completedRank d x + 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let p : Partition 2 1 := permPartition 2 (Equiv.refl (Fin 1))
  have hmin : IsMin (p : WithTop (Partition 2 1)) := by
    intro a ha
    cases a with
    | top => exact (WithTop.not_top_le_coe _ ha).elim
    | coe a => exact WithTop.coe_le_coe.mpr (perm_isMin _ (WithTop.coe_le_coe.mp ha))
  have hcover : (⊥ : CompletedPoset 2 1) ⋖ ((p : WithTop (Partition 2 1)) : CompletedPoset 2 1) :=
    WithBot.bot_covBy_coe.mpr hmin
  have h := law (d := 2) (k := 0) (by decide) hcover
  change (0 : ℕ) = 1 at h
  exact Nat.zero_ne_one h

def evidence : Registration arena (type_of% (@completedRank_cover)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@completedRank_cover, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨⟨2, 0⟩, ⊥, ⊤, ?_⟩
    change (0 : ℕ) ≠ 2
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@completedRank_cover) (Realization signature) Unit Unit where
  unitName := `Rossi.RemainderOne.completedRank_cover.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneOrdering.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p y => completedRank p.1 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneOrdering
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneOrdering
