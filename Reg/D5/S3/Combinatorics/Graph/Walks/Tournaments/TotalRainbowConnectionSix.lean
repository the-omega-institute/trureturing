import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix

open _root_.D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix
open _root_.D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix.TransitiveReplacement
open _root_.D5.S3.ConceptDynamics.GraphIrregularity.LinkIrregularTournamentExistence (IsTournament)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => FamilyVertex (n - 8) → FamilyVertex (n - 8) → Prop) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ R => strongTotalRainbowConnectionNumber R) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- The full tournament existence statement with its strong minimum exposed as the readout. -/
def arena : Arena where
  signature := signature
  Law family :=
    ∀ (n : ℕ), 8 ≤ n →
      ∃ R : FamilyVertex (n - 8) → FamilyVertex (n - 8) → Prop,
        Fintype.card (FamilyVertex (n - 8)) = n ∧
          IsTournament R ∧
          (∀ x y : FamilyVertex (n - 8), Nonempty (DirectedPath R x y)) ∧
          totalRainbowConnectionNumber R = 6 ∧ family.readout () n R = 6

private theorem rejected_law : ¬ arena.Law rejected := by
  intro hlaw
  obtain ⟨R, _, _, _, _, hstrong⟩ := hlaw 8 (by decide)
  change (0 : ℕ) = 6 at hstrong
  exact (by decide : (0 : ℕ) ≠ 6) hstrong

private abbrev emptyRelation (_ _ : FamilyVertex (8 - 8)) : Prop := False

private theorem empty_strong_number : strongTotalRainbowConnectionNumber emptyRelation = 0 := by
  unfold strongTotalRainbowConnectionNumber
  trans sInf (∅ : Set ℕ)
  · apply congrArg (sInf : Set ℕ → ℕ)
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro k ⟨colouring, hconnected⟩
    obtain ⟨path, _⟩ := hconnected (Sum.inl 0 : FamilyVertex (8 - 8)) (Sum.inl 1 : FamilyVertex (8 - 8))
    cases htail : path.val with
    | nil =>
      have hlast : ((Sum.inl 0 : FamilyVertex (8 - 8)) :: path.val).getLast? = some (Sum.inl 1 : FamilyVertex (8 - 8)) := path.property.2.2
      rw [htail] at hlast
      exact (by decide : some (Sum.inl 0 : FamilyVertex (8 - 8)) ≠ some (Sum.inl 1)) hlast
    | cons next rest =>
      have hchain : List.IsChain emptyRelation ((Sum.inl 0 : FamilyVertex (8 - 8)) :: next :: rest) := by
        rw [← htail]
        exact path.property.1
      exact (List.isChain_cons_cons.mp hchain).1
  · exact Nat.sInf_empty

def evidence : Registration arena (type_of% familyAtOrder) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨familyAtOrder, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    obtain ⟨R, _, _, _, _, hstrong⟩ := familyAtOrder 8 (by decide)
    refine ⟨(8 : ℕ), R, emptyRelation, ?_⟩
    change strongTotalRainbowConnectionNumber R ≠ strongTotalRainbowConnectionNumber emptyRelation
    rw [hstrong, empty_strong_number]
    decide

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@familyAtOrder) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix.TransitiveReplacement.familyAtOrder.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ R => strongTotalRainbowConnectionNumber R) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Two universal bodies, the existential body, then the final conjunct's left side.
      path := #["body", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix
