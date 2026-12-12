import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the actual weighted defect in the universal contact theorem. -/

namespace Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching

open _root_.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u v

private abbrev Params := Σ V : Type u, Σ A : Type v,
  Σ _ : DecidableEq V, Σ dA : DecidableEq A,
    @ContactSystem V A dA

private abbrev State (p : Params.{u, v}) := p.2.1 → ℝ
private abbrev Output (p : Params.{u, v}) := Matrix p.1 p.1 ℝ

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u, v} State Output

private def read (p : Params.{u, v}) (w : State p) : Output p := by
  rcases p with ⟨V, A, dV, dA, S⟩
  letI := dV
  letI := dA
  exact S.defect w

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ => read) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {V : Type u} {A : Type v} [fV : Fintype V] [dV : DecidableEq V]
      [fA : Finite A] [dA : DecidableEq A] (S : ContactSystem V A)
      (_h : ∀ w : A → ℝ, (∀ a, 0 < w a) →
        (S.defect w).PosSemidef ∧
          (R.readout () ⟨V, A, dV, dA, S⟩ w).det = 0)
      (rank : A → ℕ) (_hrank : Function.Injective rank),
    (∃ x y, (S.hierarchyGraph rank).Adj x y) ∧
      (∀ x y z, (S.hierarchyGraph rank).Adj x y →
        (S.hierarchyGraph rank).Adj x z → y = z)

private def sample : ContactSystem (ULift.{u} Unit) (ULift.{v} Unit) where
  missing _ := {⟨()⟩}
  nonempty _ := Finset.singleton_nonempty _
  contacts _ _ := ∅
  loopless _ := rfl
  swap := by intros; simp
  left_mem := by intros; simp_all

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro law
  have hzero (w : ULift.{v} Unit → ℝ) (_hw : ∀ a, 0 < w a) :
      (sample.defect w).PosSemidef ∧
      (rejected.readout () ⟨ULift.{u} Unit, ULift.{v} Unit,
        inferInstance, inferInstance, sample⟩ w).det = 0 := by
    have heq : sample.defect w = diagonal (fun _ => w ⟨()⟩ ^ 2) := by
      ext x y
      have hxy : x = y := Subsingleton.elim _ _
      subst y
      simp [ContactSystem.defect, sample]
    constructor
    · rw [heq]
      exact Matrix.PosSemidef.diagonal (fun _ => sq_nonneg _)
    · exact Matrix.det_zero
  obtain ⟨x, y, a, b, hab, _, _⟩ :=
    (law sample hzero (fun _ => 0) (fun _ _ _ => Subsingleton.elim _ _)).1
  simpa [sample] using hab

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  let p : Params.{u, v} := ⟨ULift.{u} Unit, ULift.{v} Unit,
    inferInstance, inferInstance, sample⟩
  refine ⟨p, (fun _ => 0), (fun _ => 1), ?_⟩
  intro h
  have he := congrFun (congrFun h (ULift.up ())) (ULift.up ())
  norm_num [actual, realize, read, p, ContactSystem.defect, sample] at he

def source_registration : Registration arena.{u, v} (type_of% @dominant_contact_matching.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dominant_contact_matching.{u, v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dominant_contact_matching.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching.dominant_contact_matching.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner :=
      `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain",
        "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ContactHierarchy.DominantMatching
