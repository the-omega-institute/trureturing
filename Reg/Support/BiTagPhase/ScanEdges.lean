import D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.BiTagPhases
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace ScanEdges

def edgeDecision (word : List Complexity.Symbol) : Decidable (soundEdge word) :=
  List.decidableBAll (fun a : Complexity.Symbol => a = b ∨ a = sep) word

abbrev edgeSignature : Signature :=
  signature Unit (fun _ => List Complexity.Symbol) (fun _ => Bool)

private def edgeActual : Realization edgeSignature :=
  realize edgeSignature (fun _ _ word => @decide (soundEdge word) (edgeDecision word)) (fun e => nomatch e)

private def edgeFalse : Realization edgeSignature :=
  realize edgeSignature (fun _ _ _ => false) (fun e => nomatch e)

private theorem edgeDepends : ObservationalDependence edgeSignature edgeActual := by
  intro role
  cases role
  refine ⟨(), [], [g], ?_⟩
  have empty : soundEdge [] := by simp [soundEdge]
  have green : ¬ soundEdge [g] := by
    intro h
    rcases h g (by simp) with hb | hs
    · exact (by decide : g ≠ b) hb
    · exact (by decide : g ≠ sep) hs
  change @decide (soundEdge []) (edgeDecision []) ≠
    @decide (soundEdge [g]) (edgeDecision [g])
  simp [empty, green]

def coveredMembershipDecision (a : Complexity.Symbol) (word : List Complexity.Symbol) :
    Decidable (a ∈ word) :=
  inferInstance

abbrev coveredMembershipSignature : Signature :=
  signature Complexity.Symbol (fun _ => List Complexity.Symbol) (fun _ => Bool)

private def coveredMembershipActual : Realization coveredMembershipSignature :=
  realize coveredMembershipSignature
    (fun _ a word => @decide (a ∈ word) (coveredMembershipDecision a word)) (fun e => nomatch e)

private def coveredMembershipTrue : Realization coveredMembershipSignature :=
  realize coveredMembershipSignature (fun _ _ _ => true) (fun e => nomatch e)

private theorem coveredMembershipDepends :
    ObservationalDependence coveredMembershipSignature coveredMembershipActual := by
  intro role
  cases role
  refine ⟨b, [], [b], ?_⟩
  change @decide (b ∈ ([] : List Complexity.Symbol)) (coveredMembershipDecision b []) ≠
    @decide (b ∈ ([b] : List Complexity.Symbol)) (coveredMembershipDecision b [b])
  simp

namespace SoundEdgeAppend

abbrev arena : Arena where
  signature := edgeSignature
  Law R := ∀ (a z : List Complexity.Symbol) (ha : soundEdge a) (hz : soundEdge z),
    R.readout () () (a ++ z) = true

private theorem replacement_fails : ¬ arena.Law edgeFalse := by
  intro law
  exact (by decide : false ≠ true) (law [] [] (by simp [soundEdge]) (by simp [soundEdge]))

private theorem sourceBridge : (type_of% @soundEdge_append) ↔ arena.Law edgeActual := by
  constructor
  · intro original a z ha hz
    simpa [edgeActual, realize] using original a z ha hz
  · intro original a z ha hz
    simpa [edgeActual, realize] using original a z ha hz

def family : Registration arena (type_of% @soundEdge_append) where
  actual := edgeActual
  bridge := sourceBridge
  variation := ⟨sourceBridge.mp (@soundEdge_append), edgeFalse, replacement_fails⟩
  sensitivity := sensitivity arena.Law edgeActual edgeFalse replacement_fails
  dependence := edgeDepends

end SoundEdgeAppend

namespace SoundEdgeCons

abbrev arena : Arena where
  signature := edgeSignature
  Law R := ∀ (a : Complexity.Symbol) (tail : List Complexity.Symbol)
    (h : a = b ∨ a = sep) (valid : soundEdge tail),
    R.readout () () (a :: tail) = true

private theorem replacement_fails : ¬ arena.Law edgeFalse := by
  intro law
  exact (by decide : false ≠ true) (law b [] (Or.inl rfl) (by simp [soundEdge]))

private theorem sourceBridge : (type_of% @soundEdge_cons) ↔ arena.Law edgeActual := by
  constructor
  · intro original a tail h valid
    simpa [edgeActual, realize] using original a tail h valid
  · intro original a tail h valid
    simpa [edgeActual, realize] using original a tail h valid

def family : Registration arena (type_of% @soundEdge_cons) where
  actual := edgeActual
  bridge := sourceBridge
  variation := ⟨sourceBridge.mp (@soundEdge_cons), edgeFalse, replacement_fails⟩
  sensitivity := sensitivity arena.Law edgeActual edgeFalse replacement_fails
  dependence := edgeDepends

end SoundEdgeCons

namespace SoundEdgeZeros

abbrev arena : Arena where
  signature := edgeSignature
  Law R := ∀ (n : Nat), R.readout () () (List.replicate n b) = true

private theorem replacement_fails : ¬ arena.Law edgeFalse := by
  intro law
  exact (by decide : false ≠ true) (law 0)

private theorem sourceBridge : (type_of% @soundEdge_zeros) ↔ arena.Law edgeActual := by
  constructor
  · intro original n
    simpa [edgeActual, realize] using original n
  · intro original n
    simpa [edgeActual, realize] using original n

def family : Registration arena (type_of% @soundEdge_zeros) where
  actual := edgeActual
  bridge := sourceBridge
  variation := ⟨sourceBridge.mp (@soundEdge_zeros), edgeFalse, replacement_fails⟩
  sensitivity := sensitivity arena.Law edgeActual edgeFalse replacement_fails
  dependence := edgeDepends

end SoundEdgeZeros

namespace SoundEdgePrintedMarks

abbrev arena : Arena where
  signature := edgeSignature
  Law R := ∀ (marks : List Complexity.Symbol), R.readout () () (marks.map printLeftLetter) = true

private theorem replacement_fails : ¬ arena.Law edgeFalse := by
  intro law
  exact (by decide : false ≠ true) (law [])

private theorem sourceBridge : (type_of% @soundEdge_printed_marks) ↔ arena.Law edgeActual := by
  constructor
  · intro original marks
    simpa [edgeActual, realize] using original marks
  · intro original marks
    simpa [edgeActual, realize] using original marks

def family : Registration arena (type_of% @soundEdge_printed_marks) where
  actual := edgeActual
  bridge := sourceBridge
  variation := ⟨sourceBridge.mp (@soundEdge_printed_marks), edgeFalse, replacement_fails⟩
  sensitivity := sensitivity arena.Law edgeActual edgeFalse replacement_fails
  dependence := edgeDepends

end SoundEdgePrintedMarks

namespace CoveredScannable

abbrev arena : Arena where
  signature := coveredMembershipSignature
  Law R := ∀ (used : List Complexity.Symbol) (blocks : List (List Complexity.Symbol))
    (scannable : ∀ a ∈ used, a = g ∨ a = .blank)
    (green : ∀ block ∈ blocks, isGreen block) (a : Complexity.Symbol),
    R.readout () a (covered used blocks) = true → a = g ∨ a = .blank

private theorem replacement_fails : ¬ arena.Law coveredMembershipTrue := by
  intro law
  have impossible : b = g ∨ b = .blank := law [] [] (by simp) (by simp) b rfl
  rcases impossible with hb | hs
  · exact (by decide : b ≠ g) hb
  · exact (by decide : b ≠ .blank) hs

private theorem sourceBridge : (type_of% @covered_scannable) ↔
    arena.Law coveredMembershipActual := by
  constructor
  · intro original used blocks scannable green a occurs
    exact original used blocks scannable green a
      (by simpa [coveredMembershipActual, realize] using occurs)
  · intro original used blocks scannable green a occurs
    exact original used blocks scannable green a
      (by simpa [coveredMembershipActual, realize] using occurs)

def family : Registration arena (type_of% @covered_scannable) where
  actual := coveredMembershipActual
  bridge := sourceBridge
  variation := ⟨sourceBridge.mp (@covered_scannable), coveredMembershipTrue, replacement_fails⟩
  sensitivity := sensitivity arena.Law coveredMembershipActual coveredMembershipTrue replacement_fails
  dependence := coveredMembershipDepends

end CoveredScannable

end ScanEdges

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
