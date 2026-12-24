import D5.S3.Combinatorics.Partitions.SaganSundaramShelling.Question66
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The facet-cardinality readout in Question 6.6 and its rank-zero law. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Partitions.SaganSundaramShelling.Question66

open _root_.Rossi.RemainderOne _root_.RecursiveAtomShelling
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

local instance (α : Type*) : DecidableEq α := Classical.decEq α

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ d n => question66Rank d n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rank_sample : question66Rank 2 2 = 1 := by
  decide

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨2, 0, 2, by decide⟩

private abbrev shellingArena : Arena where
  signature := signature
  Law R := ∀ d n : ℕ, 0 < d →
    PureShellableWithEmptyFace (question66Complex d n) (R.readout () d n)

private theorem rejected_shelling : ¬ shellingArena.Law rejected := by
  intro law
  have hs := question66_pure_shellable 2 2 (by decide)
  rw [rank_sample] at hs
  obtain ⟨m, facets, hm, hc, _⟩ := hs
  obtain ⟨_, wrongFacets, _, wrongCards, _⟩ := law 2 2 (by decide)
  let f := facets ⟨0, hm⟩
  have hwrong := wrongCards (wrongFacets.symm f)
  rw [wrongFacets.apply_symm_apply] at hwrong
  have hr : f.val.card = 1 := hc ⟨0, hm⟩
  change f.val.card = 0 at hwrong
  omega

def shellingEvidence : Registration shellingArena (type_of% (@question66_pure_shellable)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨question66_pure_shellable, rejected, rejected_shelling⟩
  sensitivity := sensitivity shellingArena.Law actual rejected rejected_shelling
  dependence := dependence

def terminalRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@question66_pure_shellable) (Realization signature) Unit Unit where
  unitName := `Rossi.RemainderOne.question66_pure_shellable.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.SaganSundaramShelling.Question66.shellingEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨shellingArena⟩
  objectArena := .source ⟨shellingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shellingArena ⟨shellingEvidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d n => question66Rank d n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.SaganSundaramShelling.Question66
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev zeroArena : Arena where
  signature := signature
  Law R := ∀ {d n : ℕ}, 0 < d → R.readout () d n = 0 → (question66Complex d n).faces = ∅

private theorem rejected_zero : ¬ zeroArena.Law rejected := by
  intro law
  have hempty := law (d := 2) (n := 2) (by decide) rfl
  exact no_facet_shelling_of_no_nonempty_faces hempty _
    (question66_nonempty_shelling (by decide) (rank_sample.symm ▸ Nat.zero_lt_one))

def zeroEvidence : Registration zeroArena (type_of% (@question66_rank_zero_faces)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@question66_rank_zero_faces, rejected, rejected_zero⟩
  sensitivity := sensitivity zeroArena.Law actual rejected rejected_zero
  dependence := dependence

def zeroRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@question66_rank_zero_faces) (Realization signature) Unit Unit where
  unitName := `Rossi.RemainderOne.question66_rank_zero_faces.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Partitions.SaganSundaramShelling.Question66.zeroEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨zeroArena⟩
  objectArena := .source ⟨zeroArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source zeroArena ⟨zeroEvidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d n => question66Rank d n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.SaganSundaramShelling.Question66
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Partitions.SaganSundaramShelling.Question66
