import D5.S3.Combinatorics.Graph.Polynomials.Mizukai.OpenComparison
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
import Mathlib.Algebra.Field.ULift

open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MizukaiCertificate MizukaiCompose MizukaiNegami

namespace Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.OpenComparison
noncomputable section

universe u

private abbrev Poly := MvPolynomial (Fin 3) ℤ
private abbrev Graph := SimpleGraph MizukaiCompose.Vertex

abbrev comparisonSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Graph) (fun _ => Poly)

abbrev comparisonArena : Arena where
  signature := comparisonSignature
  Law R := ∀ (K : Type u) [Field K],
    R.readout () () (state (sym gExtra) Finset.univ) =
      graphNegami (state (sym hExtra) Finset.univ) ∧
      (¬ ∃ e : NegamiAlgebra K gExtra ≃ₐ[K] NegamiAlgebra K hExtra,
        PreservesBigrading e (paperPiece K gLabels) (paperPiece K hLabels))

def comparisonActual : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ X => graphNegami X) (fun e => nomatch e)

private def comparisonRejected : Realization comparisonSignature :=
  realize comparisonSignature
    (fun _ _ _ => graphNegami (state (sym hExtra) Finset.univ) + 1) (fun e => nomatch e)

private theorem comparisonRejectedLaw : ¬ comparisonArena.{u}.Law comparisonRejected := by
  intro h
  have h' := (h (ULift.{u} ℚ)).1
  change graphNegami (state (sym hExtra) Finset.univ) + 1 =
    graphNegami (state (sym hExtra) Finset.univ) at h'
  exact one_ne_zero (add_left_cancel (h'.trans (add_zero _).symm))

def comparisonFamily : Registration comparisonArena.{u} (type_of% @MizukaiCompose.mizukai_open_comparison.{u}) where
  actual := comparisonActual
  bridge := Iff.rfl
  variation := ⟨MizukaiCompose.mizukai_open_comparison.{u}, comparisonRejected, comparisonRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity comparisonArena.{u}.Law
    comparisonActual comparisonRejected comparisonRejectedLaw
  dependence := by
    intro _
    obtain ⟨G, H, h⟩ := GraphCertificates.graphNegami_varies
    exact ⟨(), G, H, h⟩

def comparisonRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@MizukaiCompose.mizukai_open_comparison.{u}) (Realization comparisonSignature) Unit Unit where
  unitName := `MizukaiCompose.mizukai_open_comparison.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.OpenComparison.comparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena.{u}⟩
  objectArena := .source ⟨comparisonArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena.{u} ⟨comparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature (fun _ _ X => graphNegami X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.Mizukai.OpenComparison
    definition := some {
      owner := `D5.S3.Combinatorics.Graph.Polynomials.Mizukai.OpenComparison
      name := `MizukaiCompose.claim
      path := #[] }
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms comparisonRegistration

end
end Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.OpenComparison
