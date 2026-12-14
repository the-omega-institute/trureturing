import D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The common-neighbor test as a readout of the complete host's edge labeling. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette

open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph LeanInformationAudit

attribute [local irreducible] commonNeighborCheck

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun pt => TopEdgeLabeling (Fin (pt.1 ^ 2)) (Fin pt.2)) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ _ χ => commonNeighborCheck χ) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (p t : ℕ), p.Prime → 0 < t → 2 * t ≤ p →
    ∃ χ, R.readout () ⟨p, t⟩ χ = true

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hfalse⟩ := h 11 4 (by decide) (by decide) (by decide)
  exact Bool.false_ne_true hfalse

private def mono : TopEdgeLabeling (Fin (11 ^ 2)) (Fin 4) := fun _ => 0

private theorem mono_fails : commonNeighborCheck mono ≠ true := by
  intro h
  have hm : mono.labelGraph 1 = ⊥ := by
    ext x y
    simp [TopEdgeLabeling.labelGraph_adj, EdgeLabeling.get, mono]
  have hcommon : EligibleCommonNeighbors mono := by
    simpa only [commonNeighborCheck, decide_eq_true_eq] using h
  have hedge : (mono.labelGraph 1)ᶜ.Adj 0 1 := by rw [hm]; decide
  obtain ⟨w, hw, _⟩ := hcommon 1 0 1 hedge
  rw [hm] at hw
  exact hw

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨χ, hχ⟩ := exists_affine_labeling 11 4 (by decide) (by decide) (by decide)
  refine ⟨⟨11, 4⟩, χ, mono, ?_⟩
  change commonNeighborCheck χ ≠ commonNeighborCheck mono
  intro he
  exact mono_fails (he ▸ hχ)

def sourceRegistration : Registration arena (type_of% exists_affine_labeling) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_affine_labeling, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    exists_affine_labeling (Realization signature) Unit Unit := {
  unitName := Lean.Name.str ``exists_affine_labeling "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ χ => commonNeighborCheck χ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- The selected Boolean is the left side of the equality under the labeling binder.
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.AffinePalette
