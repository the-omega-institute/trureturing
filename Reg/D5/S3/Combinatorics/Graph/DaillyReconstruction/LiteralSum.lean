import D5.S3.Combinatorics.Graph.DaillyReconstruction.LiteralSum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audit of Dailly reconstruction from full composition multisets. -/

namespace Reg.D5.S3.Combinatorics.Graph.DaillyReconstruction.LiteralSum

open _root_.D5.S3.Combinatorics.Graph.DaillyReconstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

universe u

private abbrev Params := Σ _ : Type u, ℕ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u}
    (fun p => Vertex (daillyLengths p.2) → p.1)
    (fun p => Multiset (p.1 → ℕ))

private def arena : Arena where
  signature := signature.{u}
  Law readouts := ∀ {Symbol : Type u} [Fintype Symbol] (m : ℕ),
    Function.Injective (readouts.readout () ⟨Symbol, m⟩)

private def actual : Realization signature.{u} :=
  realize signature
    (fun _ p label => compositionMultiset (spider (daillyLengths p.2)) label)
    (fun anchor => nomatch anchor)

private def constantReadout : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev Binary := ULift.{u} Bool

private theorem constantReadout_rejected : ¬ arena.{u}.Law constantReadout := by
  intro law
  let off : Vertex (daillyLengths 0) → Binary.{u} := fun _ => ⟨false⟩
  let on : Vertex (daillyLengths 0) → Binary.{u} := fun _ => ⟨true⟩
  have equal := law (Symbol := Binary.{u}) 0 (a₁ := off) (a₂ := on) rfl
  exact Bool.false_ne_true (congrArg ULift.down (congrFun equal none))

private theorem binary_multisets_ne :
    compositionMultiset (spider (daillyLengths 0)) (fun _ => (⟨false⟩ : Binary.{u})) ≠
      compositionMultiset (spider (daillyLengths 0)) (fun _ => (⟨true⟩ : Binary.{u})) := by
  classical
  let G := spider (daillyLengths 0)
  let off : Vertex (daillyLengths 0) → Binary.{u} := fun _ => ⟨false⟩
  let on : Vertex (daillyLengths 0) → Binary.{u} := fun _ => ⟨true⟩
  let symbol : Binary.{u} := ⟨true⟩
  have offZero : sumComposition G off 1 symbol = 0 := by
    simp [sumComposition, off, symbol]
  have onPositive : 0 < sumComposition G on 1 symbol := by
    let center : Finset (Vertex (daillyLengths 0)) := {none}
    have centerConnected : (G.induce (center : Set (Vertex (daillyLengths 0)))).Connected := by
      have : Subsingleton (center : Set (Vertex (daillyLengths 0))) := by
        constructor
        intro x y
        apply Subtype.ext
        have hx : x.val = none := by simpa [center] using x.property
        have hy : y.val = none := by simpa [center] using y.property
        exact hx.trans hy.symm
      have : Nonempty (center : Set (Vertex (daillyLengths 0))) := ⟨⟨none, by simp [center]⟩⟩
      exact SimpleGraph.Connected.of_subsingleton
    have centerMem : center ∈ connectedSetsAt G 1 := by
      simp [connectedSetsAt, centerConnected, show center.card = 1 by simp [center]]
    unfold sumComposition
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨center, centerMem, by simp [center, on, symbol]⟩
  intro equal
  have sameCount := sumComposition_eq_of_compositionMultiset_eq G
    (label := off) (other := on) equal 1 symbol
  exact (Nat.ne_of_gt onPositive) (sameCount.symm.trans offZero)

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  intro role
  exact ⟨⟨Binary.{u}, 0⟩, (fun _ => ⟨false⟩), (fun _ => ⟨true⟩), binary_multisets_ne⟩

private def family : Registration arena.{u} (type_of% @dailly_compositionMultiset_injective.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dailly_compositionMultiset_injective.{u}, constantReadout, constantReadout_rejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual constantReadout constantReadout_rejected
  dependence := actual_dependence

/-- The entire composition-multiset map is the readout of the reconstruction law. -/
def daillyCompositionMultisetRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dailly_compositionMultiset_injective.{u}) (Realization signature.{u}) Unit Unit where
  unitName := Lean.Name.str ``dailly_compositionMultiset_injective "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p label => compositionMultiset (spider (daillyLengths p.2)) label)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DaillyReconstruction.LiteralSum
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.DaillyReconstruction.LiteralSum
