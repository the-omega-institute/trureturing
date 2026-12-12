import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin

/-! The interior degree-count threshold as a readout of the hub count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph
open scoped Finset

namespace Reg.D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin

universe u
noncomputable section

private abbrev thresholdSignature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def thresholdActual : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ r => r + 4) (fun e => nomatch e)

private def thresholdZero : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev thresholdArena : Arena where
  signature := thresholdSignature
  Law O := ∀ {V : Type u} {r : ℕ} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (T : SimpleGraph (Fin r)),
    (∃ M : Finset (Sym2 (V ⊕ Fin r)), IsRemovableMatching (completeJoin H T) M (r + 2) r) ↔
      H.Connected ∧ Fintype.card V + 1 ≤ #H.edgeFinset ∧
        O.readout () () r ≤ #(degreeTwoVertices H)

private theorem thresholdZeroFails : ¬ thresholdArena.{u}.Law thresholdZero := by
  classical
  intro h
  let V := ULift.{u} (Fin 4)
  let H : SimpleGraph V := ⊤
  let T : SimpleGraph (Fin 1) := ⊥
  have hV : Fintype.card V = 4 := by simp [V]
  have hH : H.Connected := connected_top
  have hSize : Fintype.card V + 1 ≤ #H.edgeFinset := by
    change Fintype.card V + 1 ≤ #(⊤ : SimpleGraph V).edgeFinset
    rw [card_edgeFinset_top_eq_card_choose_two, hV]
    decide
  have hMatching := (h H T).mpr ⟨hH, hSize, Nat.zero_le _⟩
  have hThreshold := ((exists_removable_matching_completeJoin_iff H T).mp hMatching).2.2
  have hBound := Finset.card_le_univ (degreeTwoVertices H)
  omega

def thresholdFamily : Registration thresholdArena.{u}
    (type_of% @exists_removable_matching_completeJoin_iff.{u}) where
  actual := thresholdActual
  bridge := Iff.rfl
  variation := ⟨exists_removable_matching_completeJoin_iff, thresholdZero, thresholdZeroFails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨thresholdZero, fun other h => (h (Subsingleton.elim other role)).elim, rfl,
        thresholdZeroFails⟩
    · exact fun role => nomatch role
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℕ) + 4 ≠ 1 + 4
    omega

def thresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_removable_matching_completeJoin_iff.{u})
    (Realization thresholdSignature) Unit Unit where
  unitName := .str ``exists_removable_matching_completeJoin_iff "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin.thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨thresholdArena.{u}⟩
  objectArena := .source ⟨thresholdArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source thresholdArena.{u} ⟨thresholdFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ r => r + 4) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin
