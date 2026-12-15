import D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The certificate edge predicate as a Boolean readout of the chosen color. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates

open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars
open ColoringConstraints
open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit

private abbrev EdgeParams := Σ a : ℕ, Σ _ : Coloring a, Σ _ : Vertices a, Vertices a

private abbrev edgeSignature :=
  signature EdgeParams (fun _ => Fin 3) (fun _ => Bool)

private def edgeActual : Realization edgeSignature :=
  realize edgeSignature (fun _ p c => decide (Edge p.2.1 p.2.2.1 p.2.2.2 c)) (fun e => nomatch e)

private def edgeRejected : Realization edgeSignature :=
  realize edgeSignature (fun _ _ _ => true) (fun e => nomatch e)

private def edgeArena : Arena where
  signature := edgeSignature
  Law R := ∀ {a : ℕ} (χ : Coloring a) (x y : Vertices a) (c : Fin 3),
    R.readout () ⟨a, χ, x, y⟩ c = true ↔ x ≠ y ∧ color χ x y = c

private theorem edgeRejected_fails : ¬ edgeArena.Law edgeRejected := by
  intro h
  exact ((h (a := 0) (fun _ => 0) 0 0 0).mp rfl).1 rfl

private theorem edgeActual_depends : ObservationalDependence edgeSignature edgeActual := by
  intro ⟨⟩
  let mono : Coloring 0 := fun _ => 0
  refine ⟨⟨0, mono, 0, 1⟩, 0, 1, ?_⟩
  intro h
  change (decide (Edge mono 0 1 0)) =
    (decide (Edge mono 0 1 1)) at h
  have he := (edge_color mono 0 1 0).mpr ⟨by decide, rfl⟩
  have he0 : decide (Edge mono 0 1 0) = true := decide_eq_true he
  have he1 : decide (Edge mono 0 1 1) = true := h ▸ he0
  have he' := (edge_color mono 0 1 1).mp (of_decide_eq_true he1)
  exact (by decide : (0 : Fin 3) ≠ 1) he'.2

def edgeFamily : Registration edgeArena (type_of% @edge_color) where
  actual := edgeActual
  bridge := by
    simp only [edgeArena, edgeActual, realize, decide_eq_true_eq]
  variation := ⟨by
    simpa only [edgeArena, edgeActual, realize, decide_eq_true_eq] using @edge_color,
    edgeRejected, edgeRejected_fails⟩
  sensitivity := sensitivity _ _ _ edgeRejected_fails
  dependence := edgeActual_depends

def edgeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edge_color) (Realization edgeSignature) Unit Unit where
  unitName := Lean.Name.str ``edge_color "__information_unit"
  realizationName := ``edgeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨edgeArena⟩
  objectArena := .source ⟨edgeArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source edgeArena ⟨edgeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature
    (fun _ p c => decide (Edge p.2.1 p.2.2.1 p.2.2.2 c)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates
