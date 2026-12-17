import D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo (exists_nonzero_rank_le_two)
open _root_.Reg.Support

noncomputable section

private abbrev Family := (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ

private abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ m n => m ≤ n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (A : Family), (∀ x, (A x)ᵀ = -A x) →
    ∃ x : Fin 4 → ℝ, x ≠ 0 ∧ R.readout () () (A x).rank 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, he⟩ := h 0 (fun x => by simp)
  exact he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
  intro he
  have hbad : (1 : ℕ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  omega

def source : Registration arena (type_of% @exists_nonzero_rank_le_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_nonzero_rank_le_two, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_nonzero_rank_le_two) (Realization signature) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo.exists_nonzero_rank_le_two.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m n => m ≤ n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo
