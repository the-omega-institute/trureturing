import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank

/-! Exact source-bound matrix rank and determinant readouts. -/

noncomputable section

namespace Reg.D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank

namespace Rank

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Matrix Index Index ℂ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ M => M.rank) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := R.readout () () complexMatrix = 66

private theorem rejected_law : ¬ arena.Law rejected := by
  change ¬ (0 : ℕ) = 66
  decide

def family : Registration arena (type_of% @complex_rank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨complex_rank, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : Matrix Index Index ℂ), complexMatrix, ?_⟩
    change (0 : Matrix Index Index ℂ).rank ≠ complexMatrix.rank
    rw [Matrix.rank_zero, complex_rank]
    decide

noncomputable def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@complex_rank) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank.RankUnit
  realizationName := `Reg.D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank.Rank.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ M => M.rank) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rank

namespace Determinant

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Matrix Index Index ℂ) (fun _ => ℂ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ M => M.det) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := R.readout () () complexMatrix ≠ 0

private theorem rejected_law : ¬ arena.Law rejected := by
  change ¬ (0 : ℂ) ≠ 0
  simp

noncomputable def family : Registration arena (type_of% @complex_det_ne_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨complex_det_ne_zero, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : Matrix Index Index ℂ), complexMatrix, ?_⟩
    change (0 : Matrix Index Index ℂ).det ≠ complexMatrix.det
    rw [Matrix.det_zero]
    exact complex_det_ne_zero.symm

noncomputable def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@complex_det_ne_zero) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank.DeterminantUnit
  realizationName := `Reg.D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank.Determinant.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ M => M.det) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Determinant
end Reg.D5.S3.Arith.Lattices.Golay.LeechCubicProbeRank
