import D5.S3.Combinatorics.Graph.FullSpark.BinaryMinimumRank
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound observations of the binary feasible ranks as the graph varies. -/

namespace Reg.D5.S3.Combinatorics.Graph.FullSpark.BinaryMinimumRank

open LeanInformationAudit
open _root_.D5.FullSpark
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

universe u

abbrev signature : Signature where
  Params := Σ V : Type u, Fintype V
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p G => @feasibleRanks _ p.2 G (ZMod 2) inferInstance)
    (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem complete_two_vertices [DecidableEq (ULift.{u} (Fin 2))]
    [DecidableRel (⊤ : SimpleGraph (ULift.{u} (Fin 2))).Adj] :
    binaryMinimumRankFormula (⊤ : SimpleGraph (ULift.{u} (Fin 2))) = 1 := by
  classical
  have hedge : (⊤ : SimpleGraph (ULift.{u} (Fin 2))).Adj ⟨0⟩ ⟨1⟩ := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)
  have hne : (⊤ : SimpleGraph (ULift.{u} (Fin 2))) ≠ ⊥ :=
    SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨_, _, hedge⟩
  simp [binaryMinimumRankFormula, hne]

private theorem dependence : ObservationalDependence signature.{u} actual := by
  classical
  intro _
  let V := ULift.{u} (Fin 2)
  have hbot : IsLeast (feasibleRanks (⊥ : SimpleGraph V) (ZMod 2)) 0 := by
    simpa [binaryMinimumRankFormula] using (binary_minimum_rank_eq (⊥ : SimpleGraph V)).2
  have htop := (binary_minimum_rank_eq (⊤ : SimpleGraph V)).2
  rw [complete_two_vertices] at htop
  refine ⟨⟨V, inferInstance⟩, ⊥, ⊤, ?_⟩
  intro he
  change feasibleRanks (⊥ : SimpleGraph V) (ZMod 2) =
    feasibleRanks (⊤ : SimpleGraph V) (ZMod 2) at he
  rw [he] at hbot
  exact Nat.zero_ne_one (hbot.unique htop)

private theorem sensitivity (L : Realization signature.{u} → Prop) (h : ¬ L rejected) :
    Sensitivity ⟨signature.{u}, L⟩ actual :=
  ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, h⟩,
    fun e => nomatch e⟩

abbrev minimumArena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [fV : Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj],
    minimumRank G (ZMod 2) = binaryMinimumRankFormula G ∧
      IsLeast (R.readout () ⟨V, fV⟩ G) (binaryMinimumRankFormula G)

private theorem minimum_rejected : ¬ minimumArena.{u}.Law rejected := by
  classical
  intro h
  exact (h (⊥ : SimpleGraph (ULift.{u} Unit))).2.1

def minimumEvidence : Registration minimumArena.{u} (type_of% (@binary_minimum_rank_eq.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@binary_minimum_rank_eq.{u}, rejected, minimum_rejected⟩
  sensitivity := sensitivity minimumArena.Law minimum_rejected
  dependence := dependence

def minimumRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@binary_minimum_rank_eq.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.FullSpark.binary_minimum_rank_eq.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.FullSpark.BinaryMinimumRank.minimumEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨minimumArena⟩
  objectArena := .source ⟨minimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimumArena ⟨minimumEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p G => @feasibleRanks _ p.2 G (ZMod 2) inferInstance)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.FullSpark.BinaryMinimumRank
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev corankOneArena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [fV : Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj], 0 < Fintype.card V →
    (Fintype.card V - 1 ∈ R.readout () ⟨V, fV⟩ G ↔
      (G.lapMatrix (ZMod 2)).rank = Fintype.card V - 1)

private theorem corank_one_rejected : ¬ corankOneArena.{u}.Law rejected := by
  classical
  intro h
  let V := ULift.{u} (Fin 2)
  have hn : Fintype.card V = 2 := by simp [V]
  have hp : 0 < Fintype.card V := by rw [hn]; decide
  have hmem := (binary_minimum_rank_eq (⊤ : SimpleGraph V)).2.1
  rw [complete_two_vertices] at hmem
  have hlap := (binary_corank_one_feasible_iff (⊤ : SimpleGraph V) hp).mp
    (by simpa only [hn, Nat.reduceSub] using hmem)
  exact (h (⊤ : SimpleGraph V) hp).mpr hlap

def corankOneEvidence :
    Registration corankOneArena.{u} (type_of% (@binary_corank_one_feasible_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@binary_corank_one_feasible_iff.{u}, rejected, corank_one_rejected⟩
  sensitivity := sensitivity corankOneArena.Law corank_one_rejected
  dependence := dependence

def corankOneRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@binary_corank_one_feasible_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.FullSpark.binary_corank_one_feasible_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.FullSpark.BinaryMinimumRank.corankOneEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨corankOneArena⟩
  objectArena := .source ⟨corankOneArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source corankOneArena ⟨corankOneEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p G => @feasibleRanks _ p.2 G (ZMod 2) inferInstance)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.FullSpark.BinaryMinimumRank
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.FullSpark.BinaryMinimumRank
