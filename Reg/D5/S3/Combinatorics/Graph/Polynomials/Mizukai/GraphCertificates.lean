import D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.MvPolynomial.Eval
import Batteries.Tactic.OpenPrivate

open private MizukaiNegami.gExtra MizukaiNegami.hExtra
  from D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates

open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MizukaiCompose MizukaiNegami

namespace Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
noncomputable section

private abbrev Poly := MvPolynomial (Fin 3) ℤ
private abbrev Graph := SimpleGraph MizukaiCompose.Vertex

private theorem evaluate_one (G : Graph) :
    MvPolynomial.eval (fun _ : Fin 3 => (1 : ℤ)) (graphNegami G) =
      (2 : ℤ) ^ Nat.card G.edgeSet := by
  classical
  rw [graphNegami]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_X, one_pow, mul_one]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_finset,
    Nat.card_eq_fintype_card, Nat.cast_pow, Nat.cast_ofNat]

/-- The polynomial readout distinguishes the edgeless graph from a one-edge graph. -/
theorem graphNegami_varies :
    ∃ G H : Graph, graphNegami G ≠ graphNegami H := by
  classical
  let H : Graph := SimpleGraph.fromEdgeSet {s((0 : MizukaiCompose.Vertex), 1)}
  have hbot : Nat.card (⊥ : Graph).edgeSet = 0 := by simp
  have hH : H.edgeSet = {s((0 : MizukaiCompose.Vertex), 1)} := by
    ext a
    simp only [H, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · exact And.left
    · rintro rfl
      decide
  have hcard : Nat.card H.edgeSet = 1 := by rw [hH]; simp
  refine ⟨⊥, H, fun h => ?_⟩
  have hvalue := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℤ))) h
  rw [evaluate_one, evaluate_one, hbot, hcard] at hvalue
  norm_num at hvalue

abbrev endpointSignature :=
  Reg.Support.SingleDependentReadout.signature Endpoints (fun _ => MizukaiCompose.Label) (fun _ => Sym2 MizukaiCompose.Vertex)

abbrev endpointArena : Arena where
  signature := endpointSignature
  Law R := ∀ extra i, R.readout () extra i = edges (sym extra) i

def endpointActual : Realization endpointSignature :=
  realize endpointSignature (fun _ extra i => sym (endpoints extra i)) (fun e => nomatch e)

private def endpointRejected : Realization endpointSignature :=
  realize endpointSignature (fun _ _ _ => s((0 : MizukaiCompose.Vertex), 0)) (fun e => nomatch e)

private theorem endpointRejectedLaw : ¬ endpointArena.Law endpointRejected := by
  intro h
  have h' := h gExtra none
  change s((0 : MizukaiCompose.Vertex), 0) = edges (sym gExtra) none at h'
  exact (by decide : s((0 : MizukaiCompose.Vertex), 0) ≠ edges (sym gExtra) none) h'

def endpointFamily : Registration endpointArena (type_of% @MizukaiCompose.endpoints_eq) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨MizukaiCompose.endpoints_eq, endpointRejected, endpointRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity endpointArena.Law
    endpointActual endpointRejected endpointRejectedLaw
  dependence := fun _ => ⟨gExtra, none, some 0, by
    change sym (endpoints gExtra none) ≠ sym (endpoints gExtra (some 0))
    decide⟩

def endpointRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@MizukaiCompose.endpoints_eq) (Realization endpointSignature) Unit Unit where
  unitName := `MizukaiCompose.endpoints_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates.endpointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature (fun _ extra i => sym (endpoints extra i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms endpointRegistration

abbrev rankEmptySignature :=
  Reg.Support.SingleDependentReadout.signature Endpoints (fun _ => Finset MizukaiCompose.Label) (fun _ => ℕ)

abbrev rankEmptyArena : Arena where
  signature := rankEmptySignature
  Law R := ∀ extra, R.readout () extra ∅ = 0

def rankEmptyActual : Realization rankEmptySignature :=
  realize rankEmptySignature (fun _ extra S => graphRank extra S) (fun e => nomatch e)

private def rankEmptyRejected : Realization rankEmptySignature :=
  realize rankEmptySignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rankEmptyRejectedLaw : ¬ rankEmptyArena.Law rankEmptyRejected := by
  intro h
  exact (by decide : (1 : ℕ) ≠ 0) (h gExtra)

def rankEmptyFamily : Registration rankEmptyArena (type_of% @MizukaiCompose.graphRank_empty) where
  actual := rankEmptyActual
  bridge := Iff.rfl
  variation := ⟨MizukaiCompose.graphRank_empty, rankEmptyRejected, rankEmptyRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity rankEmptyArena.Law
    rankEmptyActual rankEmptyRejected rankEmptyRejectedLaw
  dependence := fun _ => ⟨gExtra, ∅, {none}, by
    change graphRank gExtra ∅ ≠ graphRank gExtra {none}
    rw [graphRank_empty, gCertificate.singleton]
    decide⟩

def rankEmptyRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@MizukaiCompose.graphRank_empty) (Realization rankEmptySignature) Unit Unit where
  unitName := `MizukaiCompose.graphRank_empty.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates.rankEmptyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankEmptyArena⟩
  objectArena := .source ⟨rankEmptyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankEmptyArena ⟨rankEmptyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankEmptySignature (fun _ extra S => graphRank extra S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms rankEmptyRegistration

abbrev rankSubaddSignature :=
  Reg.Support.SingleDependentReadout.signature Endpoints (fun _ => Finset MizukaiCompose.Label) (fun _ => ℕ)

abbrev rankSubaddArena : Arena where
  signature := rankSubaddSignature
  Law R := ∀ extra S T, R.readout () extra (S ∪ T) ≤ graphRank extra S + graphRank extra T

def rankSubaddActual : Realization rankSubaddSignature :=
  realize rankSubaddSignature (fun _ extra S => graphRank extra S) (fun e => nomatch e)

private def rankSubaddRejected : Realization rankSubaddSignature :=
  realize rankSubaddSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rankSubaddRejectedLaw : ¬ rankSubaddArena.Law rankSubaddRejected := by
  intro h
  have hs : 1 ≤ graphRank gExtra ∅ + graphRank gExtra ∅ := h gExtra ∅ ∅
  rw [graphRank_empty] at hs
  omega

def rankSubaddFamily : Registration rankSubaddArena (type_of% @MizukaiCompose.graphRank_subadd) where
  actual := rankSubaddActual
  bridge := Iff.rfl
  variation := ⟨MizukaiCompose.graphRank_subadd, rankSubaddRejected, rankSubaddRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity rankSubaddArena.Law
    rankSubaddActual rankSubaddRejected rankSubaddRejectedLaw
  dependence := fun _ => ⟨gExtra, ∅, {none}, by
    change graphRank gExtra ∅ ≠ graphRank gExtra {none}
    rw [graphRank_empty, gCertificate.singleton]
    decide⟩

def rankSubaddRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@MizukaiCompose.graphRank_subadd) (Realization rankSubaddSignature) Unit Unit where
  unitName := `MizukaiCompose.graphRank_subadd.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates.rankSubaddFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankSubaddArena⟩
  objectArena := .source ⟨rankSubaddArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankSubaddArena ⟨rankSubaddFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSubaddSignature (fun _ extra S => graphRank extra S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms rankSubaddRegistration

abbrev gCoverSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset (Finset MizukaiCompose.Label)) (fun _ => ℕ)

abbrev gCoverArena : Arena where
  signature := gCoverSignature
  Law R := R.readout () () gTriangles = 11

def gCoverActual : Realization gCoverSignature :=
  realize gCoverSignature (fun _ _ ts => (covered ts).card) (fun e => nomatch e)

private def gCoverRejected : Realization gCoverSignature :=
  realize gCoverSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem gCoverRejectedLaw : ¬ gCoverArena.Law gCoverRejected := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 11) h

def gCoverFamily : Registration gCoverArena (type_of% @MizukaiCompose.gCovered) where
  actual := gCoverActual
  bridge := Iff.rfl
  variation := ⟨MizukaiCompose.gCovered, gCoverRejected, gCoverRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity gCoverArena.Law
    gCoverActual gCoverRejected gCoverRejectedLaw
  dependence := fun _ => ⟨(), gTriangles, ∅, by
    change (covered gTriangles).card ≠ (covered ∅).card
    rw [gCovered]
    simp [covered]⟩

def gCoverRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@MizukaiCompose.gCovered) (Realization gCoverSignature) Unit Unit where
  unitName := `MizukaiCompose.gCovered.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates.gCoverFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gCoverArena⟩
  objectArena := .source ⟨gCoverArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gCoverArena ⟨gCoverFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gCoverSignature (fun _ _ ts => (covered ts).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms gCoverRegistration

abbrev hCoverSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset (Finset MizukaiCompose.Label)) (fun _ => ℕ)

abbrev hCoverArena : Arena where
  signature := hCoverSignature
  Law R := R.readout () () hTriangles = 12

def hCoverActual : Realization hCoverSignature :=
  realize hCoverSignature (fun _ _ ts => (covered ts).card) (fun e => nomatch e)

private def hCoverRejected : Realization hCoverSignature :=
  realize hCoverSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem hCoverRejectedLaw : ¬ hCoverArena.Law hCoverRejected := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 12) h

def hCoverFamily : Registration hCoverArena (type_of% @MizukaiCompose.hCovered) where
  actual := hCoverActual
  bridge := Iff.rfl
  variation := ⟨MizukaiCompose.hCovered, hCoverRejected, hCoverRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity hCoverArena.Law
    hCoverActual hCoverRejected hCoverRejectedLaw
  dependence := fun _ => ⟨(), hTriangles, ∅, by
    change (covered hTriangles).card ≠ (covered ∅).card
    rw [hCovered]
    simp [covered]⟩

def hCoverRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@MizukaiCompose.hCovered) (Realization hCoverSignature) Unit Unit where
  unitName := `MizukaiCompose.hCovered.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates.hCoverFamily
  realizationSource := none
  generated := false
  arena := .source ⟨hCoverArena⟩
  objectArena := .source ⟨hCoverArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source hCoverArena ⟨hCoverFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize hCoverSignature (fun _ _ ts => (covered ts).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms hCoverRegistration

abbrev gTriangleSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset MizukaiCompose.Label) (fun _ => ℕ)

abbrev gTriangleArena : Arena where
  signature := gTriangleSignature
  Law R := TriangleCertificate (fun S => R.readout () () S) gTriangles

def gTriangleActual : Realization gTriangleSignature :=
  realize gTriangleSignature (fun _ _ S => graphRank gExtra S) (fun e => nomatch e)

private def gTriangleRejected : Realization gTriangleSignature :=
  realize gTriangleSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem gTriangleRejectedLaw : ¬ gTriangleArena.Law gTriangleRejected := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 1) (h.singleton none)

def gTriangleFamily : Registration gTriangleArena (type_of% @MizukaiCompose.gCertificate) where
  actual := gTriangleActual
  bridge := Iff.rfl
  variation := ⟨gCertificate, gTriangleRejected, gTriangleRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity gTriangleArena.Law
    gTriangleActual gTriangleRejected gTriangleRejectedLaw
  dependence := fun _ => ⟨(), ∅, {none}, by
    change graphRank gExtra ∅ ≠ graphRank gExtra {none}
    rw [graphRank_empty, gCertificate.singleton]
    decide⟩

def gTriangleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@MizukaiCompose.gCertificate) (Realization gTriangleSignature) Unit Unit where
  unitName := `MizukaiCompose.gCertificate.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates.gTriangleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gTriangleArena⟩
  objectArena := .source ⟨gTriangleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gTriangleArena ⟨gTriangleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gTriangleSignature (fun _ _ S => graphRank gExtra S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms gTriangleRegistration

abbrev hTriangleSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset MizukaiCompose.Label) (fun _ => ℕ)

abbrev hTriangleArena : Arena where
  signature := hTriangleSignature
  Law R := TriangleCertificate (fun S => R.readout () () S) hTriangles

def hTriangleActual : Realization hTriangleSignature :=
  realize hTriangleSignature (fun _ _ S => graphRank hExtra S) (fun e => nomatch e)

private def hTriangleRejected : Realization hTriangleSignature :=
  realize hTriangleSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem hTriangleRejectedLaw : ¬ hTriangleArena.Law hTriangleRejected := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 1) (h.singleton none)

def hTriangleFamily : Registration hTriangleArena (type_of% @MizukaiCompose.hCertificate) where
  actual := hTriangleActual
  bridge := Iff.rfl
  variation := ⟨hCertificate, hTriangleRejected, hTriangleRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity hTriangleArena.Law
    hTriangleActual hTriangleRejected hTriangleRejectedLaw
  dependence := fun _ => ⟨(), ∅, {none}, by
    change graphRank hExtra ∅ ≠ graphRank hExtra {none}
    rw [graphRank_empty, hCertificate.singleton]
    decide⟩

def hTriangleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@MizukaiCompose.hCertificate) (Realization hTriangleSignature) Unit Unit where
  unitName := `MizukaiCompose.hCertificate.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates.hTriangleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨hTriangleArena⟩
  objectArena := .source ⟨hTriangleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source hTriangleArena ⟨hTriangleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize hTriangleSignature (fun _ _ S => graphRank hExtra S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms hTriangleRegistration

abbrev negamiSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Graph) (fun _ => Poly)

abbrev negamiArena : Arena where
  signature := negamiSignature
  Law R := R.readout () () (state MizukaiNegami.gExtra Finset.univ) = graphNegami (state MizukaiNegami.hExtra Finset.univ)

def negamiActual : Realization negamiSignature :=
  realize negamiSignature (fun _ _ G => graphNegami G) (fun e => nomatch e)

private def negamiRejected : Realization negamiSignature :=
  realize negamiSignature (fun _ _ _ => graphNegami (state MizukaiNegami.hExtra Finset.univ) + 1) (fun e => nomatch e)

private theorem negamiRejectedLaw : ¬ negamiArena.Law negamiRejected := by
  intro h
  change graphNegami (state MizukaiNegami.hExtra Finset.univ) + 1 = graphNegami (state MizukaiNegami.hExtra Finset.univ) at h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))

def negamiFamily : Registration negamiArena (type_of% @MizukaiNegami.graph_negami_eq) where
  actual := negamiActual
  bridge := Iff.rfl
  variation := ⟨MizukaiNegami.graph_negami_eq, negamiRejected, negamiRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity negamiArena.Law
    negamiActual negamiRejected negamiRejectedLaw
  dependence := by
    intro _
    obtain ⟨G, H, h⟩ := graphNegami_varies
    exact ⟨(), G, H, h⟩

def negamiRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@MizukaiNegami.graph_negami_eq) (Realization negamiSignature) Unit Unit where
  unitName := `MizukaiNegami.graph_negami_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates.negamiFamily
  realizationSource := none
  generated := false
  arena := .source ⟨negamiArena⟩
  objectArena := .source ⟨negamiArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source negamiArena ⟨negamiFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize negamiSignature (fun _ _ G => graphNegami G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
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

#print axioms negamiRegistration

end
end Reg.D5.S3.Combinatorics.Graph.Polynomials.Mizukai.GraphCertificates
