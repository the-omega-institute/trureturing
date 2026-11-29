import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer
import Reg.Support.SingleDependentReadout

/-! # Source-bound readouts for the scalar Seidel transfer -/

namespace Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer

open _root_.D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.SingleDependentReadout (signature sensitivity)

set_option autoImplicit false

noncomputable section

private abbrev transferSignature :=
  signature Unit (fun _ => ℝ) (fun _ => List BlockPair → State → State → Prop)

private abbrev transferArena : Arena where
  signature := transferSignature
  Law R := ∀ {μ : ℝ} {ps qs : List BlockPair} {s z : State},
    R.readout () () μ (ps ++ qs) s z ↔
      ∃ m, R.readout () () μ ps s m ∧ R.readout () () μ qs m z

private def transferActual : Realization transferSignature :=
  realize transferSignature (fun _ _ μ => Transfer μ) (fun e => nomatch e)

private def transferRejected : Realization transferSignature :=
  realize transferSignature (fun _ _ _ ps _ _ => ps.length = 1) (fun e => nomatch e)

private theorem transferRejected_fails : ¬ transferArena.Law transferRejected := by
  intro h
  have bad := (@h 0 [(1, 1)] [(1, 1)] (0, 0) (0, 0)).2
    ⟨(0, 0), rfl, rfl⟩
  change 2 = 1 at bad
  omega

private theorem transferDepends : ObservationalDependence transferSignature transferActual := by
  intro i
  cases i
  refine ⟨(), 0, 1, fun he => ?_⟩
  change Transfer 0 = Transfer 1 at he
  have h : Transfer 0 [(1, 1)] (1, 1) (-1, 3) := by
    apply Transfer.cons _ (.nil _)
    norm_num [Step]
  rw [he] at h
  cases h with
  | cons hs tail =>
    cases tail
    norm_num [Step] at hs

def transferFamily : Registration transferArena (type_of% @transfer_append) where
  actual := transferActual
  bridge := Iff.rfl
  variation := ⟨@transfer_append, transferRejected, transferRejected_fails⟩
  sensitivity :=
    sensitivity transferArena.Law transferActual transferRejected transferRejected_fails
  dependence := transferDepends

private abbrev terminalSignature := signature Unit (fun _ => ℕ) (fun _ => Set ℝ)

private abbrev terminalArena : Arena where
  signature := terminalSignature
  Law R := ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ μ : ℝ, Real.sqrt 2 < μ ∧ μ < Real.sqrt 2 + ε ∧
      μ ∈ R.readout () () k

private def terminalActual : Realization terminalSignature :=
  realize terminalSignature (fun _ _ k => singletonParameters k) (fun e => nomatch e)

private def terminalRejected : Realization terminalSignature :=
  realize terminalSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem terminalRejected_fails : ¬ terminalArena.Law terminalRejected := by
  intro h
  obtain ⟨_, _, μ, _, _, hμ⟩ := h 1 zero_lt_one
  exact (show μ ∈ (∅ : Set ℝ) from hμ).elim

private theorem terminalDepends : ObservationalDependence terminalSignature terminalActual := by
  obtain ⟨k, _, μ, _, _, hμ⟩ := singleton_near_edge 1 zero_lt_one
  intro i
  cases i
  refine ⟨(), 0, k, fun he => ?_⟩
  change singletonParameters 0 = singletonParameters k at he
  rw [← he] at hμ
  obtain ⟨_, ht, hs⟩ := hμ
  cases ht
  norm_num at hs

def terminalFamily : Registration terminalArena (type_of% @singleton_near_edge) where
  actual := terminalActual
  bridge := Iff.rfl
  variation := ⟨singleton_near_edge, terminalRejected, terminalRejected_fails⟩
  sensitivity :=
    sensitivity terminalArena.Law terminalActual terminalRejected terminalRejected_fails
  dependence := terminalDepends

def transferRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transfer_append) (Realization transferSignature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer.transfer_append
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer.transferFamily
  realizationSource := none
  generated := false
  arena := .source ⟨transferArena⟩
  objectArena := .source ⟨transferArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source transferArena ⟨transferFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize transferSignature (fun _ _ μ => Transfer μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def terminalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@singleton_near_edge) (Realization terminalSignature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer.singleton_near_edge
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer.terminalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨terminalArena⟩
  objectArena := .source ⟨terminalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source terminalArena ⟨terminalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize terminalSignature
    (fun _ _ k => singletonParameters k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.CographSeidelTransfer
