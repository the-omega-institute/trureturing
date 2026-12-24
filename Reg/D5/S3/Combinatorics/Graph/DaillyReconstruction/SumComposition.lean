import D5.S3.Combinatorics.Graph.DaillyReconstruction.SumComposition
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audit of Dailly reconstruction from size-indexed sum-compositions. -/

namespace Reg.D5.S3.Combinatorics.Graph.DaillyReconstruction.SumComposition

open _root_.D5.S3.Combinatorics.Graph.DaillyReconstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

universe u

private abbrev Params := Σ _ : ℕ, Type u

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u}
    (fun p => Vertex (daillyLengths p.1) → p.2)
    (fun p => Fin (Fintype.card (Vertex (daillyLengths p.1))) → p.2 → ℕ)

private def arena : Arena where
  signature := signature.{u}
  Law readouts := ∀ (m : ℕ) (Symbol : Type u),
    Function.Injective (readouts.readout () ⟨m, Symbol⟩)

private def actual : Realization signature.{u} :=
  realize signature
    (fun _ p label i => sumComposition (spider (daillyLengths p.1)) label (i.val + 1))
    (fun anchor => nomatch anchor)

private def constantReadout : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev Binary := ULift.{u} Bool

private def off : Vertex (daillyLengths 0) → Binary.{u} := fun _ => ⟨false⟩
private def on : Vertex (daillyLengths 0) → Binary.{u} := fun _ => ⟨true⟩

private theorem constantReadout_rejected : ¬ arena.{u}.Law constantReadout := by
  intro law
  have equal := law 0 Binary.{u} (a₁ := off) (a₂ := on) rfl
  exact Bool.false_ne_true (congrArg ULift.down (congrFun equal none))

private theorem binary_readouts_ne :
    actual.{u}.readout () ⟨0, Binary.{u}⟩ off ≠ actual.{u}.readout () ⟨0, Binary.{u}⟩ on := by
  classical
  let G := spider (daillyLengths 0)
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
  let orderOne : Fin (Fintype.card (Vertex (daillyLengths 0))) :=
    ⟨0, Fintype.card_pos_iff.mpr ⟨none⟩⟩
  intro equal
  have sameCount : sumComposition G off 1 symbol = sumComposition G on 1 symbol :=
    congrFun (congrFun equal orderOne) symbol
  exact (Nat.ne_of_gt onPositive) (sameCount.symm.trans offZero)

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  exact ⟨⟨0, Binary.{u}⟩, off, on, binary_readouts_ne⟩

private def family : Registration arena.{u} (type_of% @dailly_sumComposition_injective.{u}) where
  actual := actual
  bridge := by
    dsimp only [arena, actual, realize, signature, _root_.Reg.Support.UniverseSingleReadout.signature]
    exact Iff.rfl
  variation := by
    refine ⟨?_, constantReadout, constantReadout_rejected⟩
    dsimp only [arena, actual, realize, signature, _root_.Reg.Support.UniverseSingleReadout.signature]
    exact @dailly_sumComposition_injective.{u}
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual constantReadout constantReadout_rejected
  dependence := actual_dependence

/-- The entire size-indexed sum-composition map is the readout of the reconstruction law. -/
def daillySumCompositionRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dailly_sumComposition_injective.{u}) (Realization signature.{u}) Unit Unit where
  unitName := Lean.Name.str ``dailly_sumComposition_injective "__information_unit"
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
    (fun _ p label i => sumComposition (spider (daillyLengths p.1)) label (i.val + 1))
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DaillyReconstruction.SumComposition
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.DaillyReconstruction.SumComposition
