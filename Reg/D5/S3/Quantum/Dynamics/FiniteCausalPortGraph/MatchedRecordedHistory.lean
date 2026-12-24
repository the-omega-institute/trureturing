import D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedRecordedHistory
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped Matrix BigOperators
open D5.S3.ConceptDynamics.PartialIdentification.EnabledPathSwapConnectivity
open D5.S3.ConceptDynamics.Fibers.ConfigurationPathTransport
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Quantum.Dynamics.FiniteCausalPortGraph
open D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedRecordedHistory
open D5.S3.Quantum.Dynamics.FiniteCausalScheduleProtocol (Interface CutState)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)

namespace Reg.D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedRecordedHistory

-- Lexical coordinates E, PartialOrder E (captured), A, L, VL, h, J.
private abbrev Params :=
  Σ E : Type, Σ order : PartialOrder E, Σ A : Set E → Interface,
    Σ L : @QuantumPortGraph E order, Σ _ : @Frames E order A L,
      Σ _ : Records L.outcomes, Set E

private abbrev signature : Signature.{1, 0, 0, 0, 0} where
  Params := Params
  State p := CutState (p.2.2.1 p.2.2.2.2.2.2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := State (@QuantumPortGraph.cut p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.2.2)
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ (p : Params) Y =>
    @encode p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2 Y) (fun e => nomatch e)

private def thinned : Realization signature :=
  realize signature (fun _ ⟨_, order, A, L, VL, h, J⟩ Y =>
    (1 / 2 : ℂ) • @encode _ order A L VL h J Y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law model := ∀ {E : Type} [order : PartialOrder E] (A : Set E → Interface)
    (L R : QuantumPortGraph E) (VL : Frames A L) (VR : Frames A R)
    (label : ∀ e, Fin (L.outcomes e) ≃ Fin (R.outcomes e))
    (h : Records L.outcomes) {I J : Set E} (_ : EdgeTests A L R VL VR label h I J)
    (_ : IsLowerSet I) (_ : IsLowerSet J) (_ : J.Finite)
    (_ : I ⊆ J) (X : CutState (A I)),
    let hR : Records R.outcomes := fun d => label d (h d)
    ∃! Y : CutState (A J), ∀ (l : List E) (hl : Exec I l J),
      pathMap (L.readout h) l hl (encode A L VL h I X) =
        model.readout () ⟨E, order, A, L, VL, h, J⟩ Y ∧
      pathMap (R.readout hR) l hl (encode A R VR hR I X) = encode A R VR hR J Y

private abbrev sourceStatement : Prop := type_of% (@common_output_all_schedules)

private theorem actualBridge : sourceStatement ↔ arena.Law actual := Iff.rfl

private abbrev oneCode (_ : Set Unit) : Interface :=
  ⟨Unit, inferInstance, inferInstance⟩

private def sampleKraus (a : Fin 2) : State Unit :=
  fun _ _ => if a = 0 then 3 / 5 else 4 / 5

private theorem sampleNormalized :
    (∑ a, ∑ _ : Fin 1, (sampleKraus a)ᴴ * sampleKraus a) = 1 := by
  ext i j
  rcases i with ⟨⟩
  rcases j with ⟨⟩
  simp [Fin.sum_univ_two, sampleKraus, Matrix.mul_apply, Matrix.conjTranspose_apply]
  norm_num

private abbrev oneGraph : QuantumPortGraph Unit where
  cut := fun _ => Unit
  finiteCut := fun _ => inferInstance
  decidableCut := fun _ => inferInstance
  outcomes := fun _ => 2
  hidden := fun _ => 1
  kraus := fun _ _ a _ => sampleKraus a
  normalized := fun _ _ => sampleNormalized
  square := by
    intro K a b _ _ _ _ hab _ _
    exact (hab.1 (Or.inl (Subsingleton.elim b a))).elim

private def oneFrames : Frames oneCode oneGraph := fun _ _ => 1
private abbrev oneLabel : ∀ e, Fin (oneGraph.outcomes e) ≃ Fin (oneGraph.outcomes e) :=
  fun _ => Equiv.refl _
private abbrev oneRecord : Records oneGraph.outcomes := fun _ => 0

private theorem oneEncode (K : Set Unit) (Y : State Unit) :
    encode oneCode oneGraph oneFrames oneRecord K Y = Y := by
  change (1 : State Unit) * Y * 1ᴴ = Y
  simp

private theorem oneTests (I J : Set Unit) :
    EdgeTests oneCode oneGraph oneGraph oneFrames oneFrames oneLabel oneRecord I J := by
  have identity_isometric : (1 : State Unit)ᴴ * 1 = 1 := by simp
  refine ⟨identity_isometric, ?_⟩
  intro K e enabled _ _ _
  refine ⟨identity_isometric, fun _ => identity_isometric,
    identity_isometric, fun _ => identity_isometric, fun _ => rfl, ?_⟩
  rw [show Fintype.card (oneCode K).carrier = 1 from Fintype.card_unit, Nat.cast_one]
  change (∑ a : Fin 2, (MatrixMap.of_kraus
    (fun _ : Fin 1 => (1 : State Unit)ᴴ * sampleKraus a * 1)
    (fun _ : Fin 1 => (1 : State Unit)ᴴ * sampleKraus a * 1)).choi_matrix.trace) = 1
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    Fin.sum_univ_two, MatrixMap.choi_of_kraus]
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, sampleKraus]
  norm_num

private abbrev terminal : Set Unit := insert () ∅

private theorem oneExec : Exec (∅ : Set Unit) [()] terminal := by
  refine ⟨⟨by simp, ?_⟩, rfl⟩
  intro d h
  exact (lt_irrefl () ((Subsingleton.elim d ()) ▸ h)).elim

private theorem sampleOutput :
    (pathMap (oneGraph.readout oneRecord) [()] oneExec
      (encode oneCode oneGraph oneFrames oneRecord ∅ (1 : State Unit))) () () = 9 / 25 := by
  rw [oneEncode]
  change (branch (fun _ : Fin 1 => sampleKraus 0) (1 : State Unit)) () () = 9 / 25
  simp [branch, sampleKraus, Matrix.mul_apply, Matrix.conjTranspose_apply]
  norm_num

private theorem thinnedFails : ¬ arena.Law thinned := by
  intro law
  have lower (K : Set Unit) : IsLowerSet K := by
    intro a b _ ha
    exact (Subsingleton.elim a b) ▸ ha
  have finite : terminal.Finite := Set.finite_empty.insert ()
  obtain ⟨Y, every, _⟩ := law oneCode oneGraph oneGraph oneFrames oneFrames oneLabel
    oneRecord (oneTests ∅ terminal) (lower _) (lower _) finite (Set.empty_subset _) 1
  obtain ⟨left, right⟩ := every [()] oneExec
  change _ = (1 / 2 : ℂ) • encode oneCode oneGraph oneFrames oneRecord terminal Y at left
  change pathMap (oneGraph.readout oneRecord) [()] oneExec
      (encode oneCode oneGraph oneFrames oneRecord ∅ (1 : State Unit)) =
        encode oneCode oneGraph oneFrames oneRecord terminal Y at right
  rw [oneEncode terminal Y] at left right
  have atRight := congrArg (fun M : State Unit => M () ()) right
  have atLeft := congrArg (fun M : State Unit => M () ()) left
  change _ = (1 / 2 : ℂ) * Y () () at atLeft
  rw [← atRight, sampleOutput] at atLeft
  norm_num at atLeft

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨Unit, inferInstance, oneCode, oneGraph, oneFrames, oneRecord, terminal⟩,
    0, 1, ?_⟩
  change encode oneCode oneGraph oneFrames oneRecord terminal (0 : State Unit) ≠
    encode oneCode oneGraph oneFrames oneRecord terminal (1 : State Unit)
  rw [oneEncode, oneEncode]
  intro equal
  have entry := congrArg (fun M : State Unit => M () ()) equal
  simp at entry

private theorem variation : Variation arena actual :=
  ⟨actualBridge.mp (@common_output_all_schedules), thinned, thinnedFails⟩

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨thinned, ?_, ?_, thinnedFails⟩
    · intro j different
      exact (different (Subsingleton.elim j i)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

def readoutEvidence : Registration arena sourceStatement where
  actual := actual
  bridge := actualBridge
  variation := variation
  sensitivity := sensitivity
  dependence := dependence

def readoutAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@common_output_all_schedules) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``common_output_all_schedules "__information_unit"
  realizationName := ``readoutEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨readoutEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ (p : Params) Y =>
    @encode p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2 Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedRecordedHistory
    definition := none
    coordinates := #[0, 2, 3, 5, 8, 10]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 18
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedRecordedHistory
