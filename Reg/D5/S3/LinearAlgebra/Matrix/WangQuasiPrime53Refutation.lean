import D5.S3.LinearAlgebra.Matrix.WangQuasiPrime53Refutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The rank readout in the order-four orthogonal sum obstruction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.WangQuasiPrime53Refutation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.LinearAlgebra.Matrix.WangQuasiPrime53Refutation
open LeanInformationAudit
open _root_.Matrix
open scoped ComplexOrder

private abbrev Parameters := Σ K : Type, Field K

private abbrev rankSignature : Signature.{1, 0, 0, 0, 0} where
  Params := Parameters
  State p := Mat p.1 4 4
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualRank (_ : Unit) (p : Parameters) (A : Mat p.1 4 4) : ℕ :=
  letI := p.2
  A.rank

private abbrev actual : Realization rankSignature :=
  realize rankSignature actualRank (fun e => nomatch e)

private def raised : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := rankSignature
  Law R := ∀ {K : Type} [inst : Field K] [StarRing K] [PartialOrder K]
    [StarOrderedRing K] [IsProperStar K] {A B : Mat K 4 4},
    Aᴴ * B = 0 → witness K = A + B → R.readout () ⟨K, inst⟩ A ≤ 1

private theorem raised_fails : ¬ arena.Law raised := by
  intro law
  have h := law (K := ℝ) (A := 0) (B := witness ℝ) (by simp) (by simp)
  change (2 : ℕ) ≤ 1 at h
  exact (by decide : ¬ (2 : ℕ) ≤ 1) h

private theorem dependence : ObservationalDependence rankSignature actual := by
  intro role
  refine ⟨⟨ℝ, inferInstance⟩, 0, 1, ?_⟩
  change (0 : Mat ℝ 4 4).rank ≠ (1 : Mat ℝ 4 4).rank
  simp [Matrix.rank_one]

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro role
    refine ⟨raised, ?_, ?_, raised_fails⟩
    · intro other h
      exact (h (Subsingleton.elim other role)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

def rankFamily : Registration arena (type_of% @rank_le_one_of_witness_sum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_le_one_of_witness_sum, raised, raised_fails⟩
  sensitivity := sensitivity
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_le_one_of_witness_sum) (Realization rankSignature) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.WangQuasiPrime53Refutation.rank_le_one_of_witness_sum.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.WangQuasiPrime53Refutation.rankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨rankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature actualRank (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.WangQuasiPrime53Refutation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.LinearAlgebra.Matrix.WangQuasiPrime53Refutation
