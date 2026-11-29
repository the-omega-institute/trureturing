import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.HilbertEuclideanLpPinnedCrossings
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The extremal height-two residual depends on the fresh-vertex potential. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.HilbertEuclideanLpPinnedCrossings

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph
open Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def residual (p : ℝ) : ℝ :=
  max |p| (Real.sqrt ((Real.sqrt (1 + 2 * Real.sqrt 2) - p) ^ 2 + (Real.sqrt 2) ^ 2))

private def actual : Realization sig :=
  realize sig (fun _ _ p => residual p) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
    (∀ z t : ℝ, 0 ≤ z → 0 ≤ t → t ≤ Real.sqrt 2 →
      z ^ 2 + t ^ 2 ≤ (1 + Real.sqrt 2) ^ 2 →
      ∃ p : ℝ, max |p| (Real.sqrt ((z - p) ^ 2 + t ^ 2)) ≤ heightTwoValue) ∧
    (∀ p : ℝ, heightTwoValue ≤ R.readout () () p) ∧
    (148939 / 100000 : ℝ) < heightTwoValue

private abbrev arena : Arena := ⟨sig, law⟩

private theorem rejected_law : ¬ law rejected := by
  intro h
  have h₀ : heightTwoValue ≤ 0 := h.2.1 0
  linarith [h.2.2]

private theorem depends_on_potential : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 10, ?_⟩
  change residual 0 ≠ residual 10
  have h₀ : residual 0 ≤ 3 := by
    unfold residual
    apply max_le
    · norm_num
    · simp only [sub_zero]
      apply (Real.sqrt_le_iff).2
      refine ⟨by norm_num, ?_⟩
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
      linarith
  have h₁ : 10 ≤ residual 10 := by
    unfold residual
    simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)] using
      le_max_left |(10 : ℝ)| (Real.sqrt ((Real.sqrt (1 + 2 * Real.sqrt 2) - 10) ^ 2 +
        (Real.sqrt 2) ^ 2))
  intro h
  linarith

def heightTwoFamily :
    Registration arena (type_of% (@height_two_simplex_scalar_minimax)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨height_two_simplex_scalar_minimax, rejected, rejected_law⟩
  sensitivity := sensitivity law actual rejected rejected_law
  dependence := depends_on_potential

def heightTwoRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@height_two_simplex_scalar_minimax) (Realization sig) Type Unit where
  unitName := `SimpleGraph.height_two_simplex_scalar_minimax.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.HilbertEuclideanLpPinnedCrossings.heightTwoFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨heightTwoFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => residual p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.HilbertEuclideanLpPinnedCrossings
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.HilbertEuclideanLpPinnedCrossings
