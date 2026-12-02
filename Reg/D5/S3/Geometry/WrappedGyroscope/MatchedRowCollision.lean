import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.WrappedGyroscope.MatchedRowCollision
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.WrappedGyroscope.MatchedRowCollision
open _root_.D5.S3.Geometry.WrappedGyroscope.MatchedRowCollision
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open Module
open scoped InnerProductSpace

abbrev rowCount := SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def measured : Realization rowCount := realize rowCount (fun _ _ n => n) (fun e => nomatch e)

def erased : Realization rowCount := realize rowCount (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence rowCount measured := by
  intro _
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

abbrev rowArena : Arena where
  signature := rowCount
  Law observer := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (m : ℕ) (a b : E) (A B : Fin m → E)
    (_hab : ‖a‖ = ‖b‖) (_hdim : observer.readout () () m < finrank ℝ E),
    ∃ (R : E ≃ₗᵢ[ℝ] E) (K : Submodule ℝ E), R a = b ∧
      finrank ℝ E ≤ finrank ℝ K + m ∧ (∃ x ∈ K, ‖x‖ = 1) ∧
      ∀ x ∈ K, inner ℝ a x = inner ℝ b (R x) ∧
        ∀ i, inner ℝ (A i) x = inner ℝ (B i) (R x)

private theorem erased_fails : ¬ rowArena.Law erased := by
  intro h
  obtain ⟨R, K, _, _, ⟨x, hx, unit⟩, equal⟩ :=
    h ℝ 1 0 0 (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) rfl (by simp [erased, realize])
  have e := (equal x hx).2 0
  have zero : x = 0 := by simpa [Real.inner_apply] using e
  simp [zero] at unit

def evidence : Registration rowArena (type_of% (@aligned_collision)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@aligned_collision,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity rowArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@aligned_collision) (Realization rowCount) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.MatchedRowCollision.aligned_collision.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.MatchedRowCollision.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨rowArena⟩
  objectArena := .source ⟨rowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowArena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowCount (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of additional rows.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.MatchedRowCollision
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.WrappedGyroscope.MatchedRowCollision
