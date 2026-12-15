import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.MutualVisibility.Connectivity
import Reg.Support.DependentFamily

/-! Source-bound audits for the cut and vertex connectivity lemmas. -/

namespace Reg.D5.S3.Combinatorics.Graph.MutualVisibility.Connectivity

open _root_.D5.S3.Combinatorics.Graph.MutualVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

set_option autoImplicit false
universe u

noncomputable section

private theorem unitSensitivity {A : Arena} (actual rejected : Realization A.signature)
    (h : ¬ A.Law rejected) [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor]
    (ha : actual.anchor = rejected.anchor) : Sensitivity A actual := by
  exact ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, ha, h⟩, isEmptyElim⟩

private abbrev connectivitySignature : Signature where
  Params := Σ W : Type u, Σ _ : DecidableEq W, Fintype W
  State p := SimpleGraph p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def connectivityReadout : Realization connectivitySignature.{u} :=
  realize connectivitySignature (fun _ p G => @vertexConnectivity p.1 p.2.2 p.2.1 G)
    (fun e => nomatch e)

private def connectivityRejected : Realization connectivitySignature.{u} :=
  realize connectivitySignature (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev attainedArena : Arena where
  signature := connectivitySignature.{u}
  Law R := ∀ {W : Type u} [DecidableEq W] [Fintype W] (G : SimpleGraph W),
    ∃ C : Finset W, C.card = R.readout () ⟨W, inferInstance, inferInstance⟩ G ∧ Separates G C

private abbrev boundArena : Arena where
  signature := connectivitySignature.{u}
  Law R := ∀ {W : Type u} [DecidableEq W] [Fintype W] (G : SimpleGraph W) {C : Finset W},
    Separates G C → R.readout () ⟨W, inferInstance, inferInstance⟩ G ≤ C.card

private abbrev TwoVertices := ULift.{u} (Fin 2)

private theorem emptyCutSeparates : Separates (⊥ : SimpleGraph TwoVertices.{u}) ∅ := by
  right
  intro h
  let a : {v : TwoVertices.{u} // v ∉ (∅ : Finset TwoVertices.{u})} := ⟨⟨0⟩, by simp⟩
  let b : {v : TwoVertices.{u} // v ∉ (∅ : Finset TwoVertices.{u})} := ⟨⟨1⟩, by simp⟩
  have hab := h a b
  rw [induce_bot, reachable_bot] at hab
  exact (by decide : a ≠ b) hab

private theorem completeConnectivityNeZero :
    vertexConnectivity (⊤ : SimpleGraph TwoVertices.{u}) ≠ 0 := by
  intro h
  obtain ⟨C, hcard, hsep⟩ := connectivity_attained (⊤ : SimpleGraph TwoVertices.{u})
  have hC : C = ∅ := Finset.card_eq_zero.mp (hcard.trans h)
  subst C
  rcases hsep with hsmall | hdisconnected
  · simp [TwoVertices] at hsmall
  · exact hdisconnected (by simpa only [induce_top] using preconnected_top)

private theorem connectivityDepends :
    ObservationalDependence connectivitySignature.{u} connectivityReadout := by
  intro _
  have hbot := Nat.eq_zero_of_le_zero (connectivity_le_cut _ emptyCutSeparates)
  refine ⟨⟨TwoVertices.{u}, inferInstance, inferInstance⟩, ⊤, ⊥, ?_⟩
  change vertexConnectivity (⊤ : SimpleGraph TwoVertices.{u}) ≠
    vertexConnectivity (⊥ : SimpleGraph TwoVertices.{u})
  exact fun heq => completeConnectivityNeZero (heq.trans hbot)

private theorem attainedRejects : ¬ attainedArena.{u}.Law connectivityRejected := by
  intro h
  obtain ⟨C, hcard, _⟩ := h (⊥ : SimpleGraph TwoVertices.{u})
  have hle := C.card_le_univ
  have htwo : Fintype.card TwoVertices.{u} = 2 := by simp [TwoVertices]
  change C.card = 3 at hcard
  omega

private theorem boundRejects : ¬ boundArena.{u}.Law connectivityRejected := by
  intro h
  exact (by decide : ¬ 3 ≤ 0) (h _ emptyCutSeparates)

def attainedFamily :
    Registration attainedArena.{u} (type_of% @connectivity_attained.{u}) where
  actual := connectivityReadout
  bridge := Iff.rfl
  variation := ⟨@connectivity_attained.{u}, connectivityRejected, attainedRejects⟩
  sensitivity := unitSensitivity _ _ attainedRejects rfl
  dependence := connectivityDepends

def boundFamily : Registration boundArena.{u} (type_of% @connectivity_le_cut.{u}) where
  actual := connectivityReadout
  bridge := Iff.rfl
  variation := ⟨@connectivity_le_cut.{u}, connectivityRejected, boundRejects⟩
  sensitivity := unitSensitivity _ _ boundRejects rfl
  dependence := connectivityDepends

def attainedAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@connectivity_attained.{u}) (Realization connectivitySignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.MutualVisibility.Connectivity.attainedUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.MutualVisibility.Connectivity.attainedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨attainedArena.{u}⟩
  objectArena := .source ⟨attainedArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source attainedArena.{u} ⟨attainedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize connectivitySignature
    (fun _ p G => @vertexConnectivity p.1 p.2.2 p.2.1 G)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.MutualVisibility.Connectivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@connectivity_le_cut.{u}) (Realization connectivitySignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.MutualVisibility.Connectivity.boundUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.MutualVisibility.Connectivity.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena.{u}⟩
  objectArena := .source ⟨boundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena.{u} ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize connectivitySignature
    (fun _ p G => @vertexConnectivity p.1 p.2.2 p.2.1 G)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.MutualVisibility.Connectivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.MutualVisibility.Connectivity
