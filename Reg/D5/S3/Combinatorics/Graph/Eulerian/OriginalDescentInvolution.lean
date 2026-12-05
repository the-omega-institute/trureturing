import D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution

open _root_.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev Orders := Σ _ : Type u, ℕ
private abbrev Arcs (V : Type u) := Finset (V × V)
private abbrev Labelings (p : Orders.{u}) := p.1 ≃ Fin p.2

private abbrev signature (output : Orders.{u} → Type u) : Signature where
  Params := Orders.{u}
  State p := Arcs p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := output p
  Anchor := Empty
  finiteAnchor := inferInstance

private theorem oneRoleSensitivity {output : Orders.{u} → Type u}
    (law : Realization (signature output) → Prop)
    (actual bad : Realization (signature output)) (rejects : ¬ law bad) :
    Sensitivity ⟨signature output, law⟩ actual := by
  constructor
  · intro role
    refine ⟨bad, ?_, ?_, rejects⟩
    · intro other different
      exact (different (Subsingleton.elim _ _)).elim
    · funext anchor
      exact nomatch anchor
  · intro anchor
    exact nomatch anchor

private abbrev Reversal (p : Orders.{u}) := Labelings p → Labelings p
private abbrev Length (p : Orders.{u}) := Labelings p → ℕ

private def actualReversal : Realization (signature (Reversal.{u})) :=
  realize (signature Reversal) (fun _ _ E => lastOddPrefixReversal E) (fun anchor => nomatch anchor)

private def actualLength : Realization (signature (Length.{u})) :=
  realize (signature Length) (fun _ _ E => lastOddPrefix E) (fun anchor => nomatch anchor)

private noncomputable def constantReversal : Realization (signature (Reversal.{u})) :=
  realize (signature Reversal) (fun _ _ _ σ => Classical.choice ⟨σ⟩) (fun anchor => nomatch anchor)

private def identityReversal : Realization (signature (Reversal.{u})) :=
  realize (signature Reversal) (fun _ _ _ σ => σ) (fun anchor => nomatch anchor)

private def reverseTwo : Realization (signature (Reversal.{u})) :=
  realize (signature Reversal) (fun _ _ _ σ => reversePrefix 2 σ) (fun anchor => nomatch anchor)

private def constantOne : Realization (signature (Length.{u})) :=
  realize (signature Length) (fun _ _ _ _ => 1) (fun anchor => nomatch anchor)

private abbrev Two := ULift.{u} (Fin 2)
private def forward : Two.{u} ≃ Fin 2 := Equiv.ulift
private def backward : Two.{u} ≃ Fin 2 := reversePrefix 2 forward
private def oneArc : Arcs Two.{u} := {(⟨0⟩, ⟨1⟩)}

private theorem oneArc_orientation : IsOrientation (oneArc.{u}) := by
  intro e he
  simp only [oneArc, Finset.mem_singleton] at he
  subst e
  decide

private theorem empty_orientation {V : Type u} : IsOrientation (∅ : Arcs V) := by
  simp [IsOrientation]

private theorem forward_ne_backward : forward.{u} ≠ backward := by
  intro h
  have hval := congrArg (fun f : Two.{u} ≃ Fin 2 => f ⟨0⟩) h
  exact (by decide : (0 : Fin 2) ≠ 1) hval

private theorem reversal_dependence : ObservationalDependence (signature Reversal.{u})
    actualReversal := by
  intro _
  refine ⟨⟨Two, 2⟩, ∅, oneArc, ?_⟩
  intro h
  exact forward_ne_backward (congrFun h forward)

private theorem length_dependence : ObservationalDependence (signature Length.{u})
    actualLength := by
  intro _
  refine ⟨⟨Two, 2⟩, ∅, oneArc, ?_⟩
  intro h
  exact (by decide : (0 : ℕ) ≠ 2) (congrFun h forward)

private theorem rejects_constant :
    ¬ Function.Involutive (constantReversal.{u}.readout () ⟨Two, 2⟩ ∅) := by
  intro h
  have same : constantReversal.{u}.readout () ⟨Two, 2⟩ ∅ forward =
      constantReversal.{u}.readout () ⟨Two, 2⟩ ∅ backward := by
    change Classical.choice (show Nonempty (Two.{u} ≃ Fin 2) from ⟨forward⟩) =
      Classical.choice (show Nonempty (Two.{u} ≃ Fin 2) from ⟨backward⟩)
    rfl
  exact forward_ne_backward (h.injective same)

private abbrev Endpoint : Arena where
  signature := signature Reversal.{u}
  Law R := ∀ {V : Type u} {n : ℕ} [DecidableEq V] (E : Arcs V), IsOrientation E →
    Function.Involutive (R.readout () ⟨V, n⟩ E) ∧
    (∀ σ : V ≃ Fin n, R.readout () ⟨V, n⟩ E σ = σ ↔ IsEvenSequence E σ.symm) ∧
    (∀ σ : V ≃ Fin n, R.readout () ⟨V, n⟩ E σ ≠ σ →
      (-1 : ℤ) ^ descentCount E σ = -((-1 : ℤ) ^ descentCount E (R.readout () ⟨V, n⟩ E σ)))

private theorem rejects_endpoint : ¬ Endpoint.{u}.Law constantReversal := by
  intro h
  exact rejects_constant (h (∅ : Arcs Two.{u}) empty_orientation).1

def endpointEvidence : Registration Endpoint.{u} (type_of% @problem_6_3.{u}) where
  actual := actualReversal
  bridge := Iff.rfl
  variation := ⟨@problem_6_3, constantReversal, rejects_endpoint⟩
  sensitivity := oneRoleSensitivity Endpoint.Law actualReversal constantReversal rejects_endpoint
  dependence := reversal_dependence

private abbrev InvolutiveLaw : Arena where
  signature := signature Reversal.{u}
  Law R := ∀ {V : Type u} {n : ℕ} (E : Arcs V),
    Function.Involutive (R.readout () ⟨V, n⟩ E)

private theorem rejects_involutive : ¬ InvolutiveLaw.{u}.Law constantReversal := by
  intro h
  exact rejects_constant (h (∅ : Arcs Two.{u}))

def involutiveEvidence : Registration InvolutiveLaw.{u}
    (type_of% @lastOddPrefixReversal_involutive.{u}) where
  actual := actualReversal
  bridge := Iff.rfl
  variation := ⟨@lastOddPrefixReversal_involutive, constantReversal, rejects_involutive⟩
  sensitivity := oneRoleSensitivity InvolutiveLaw.Law actualReversal constantReversal rejects_involutive
  dependence := reversal_dependence

private abbrev FixedLaw : Arena where
  signature := signature Reversal.{u}
  Law R := ∀ {V : Type u} {n : ℕ} [DecidableEq V] (E : Arcs V), IsOrientation E →
    ∀ σ : V ≃ Fin n, R.readout () ⟨V, n⟩ E σ = σ ↔ IsEvenSequence E σ.symm

private theorem rejects_fixed : ¬ FixedLaw.{u}.Law identityReversal := by
  intro h
  have even := (h oneArc.{u} oneArc_orientation forward).mp rfl
  exact forward_ne_backward ((fixed_iff_evenSequence oneArc oneArc_orientation forward).mpr even).symm

def fixedEvidence : Registration FixedLaw.{u} (type_of% @fixed_iff_evenSequence.{u}) where
  actual := actualReversal
  bridge := Iff.rfl
  variation := ⟨@fixed_iff_evenSequence, identityReversal, rejects_fixed⟩
  sensitivity := oneRoleSensitivity FixedLaw.Law actualReversal identityReversal rejects_fixed
  dependence := reversal_dependence

private abbrev SignLaw : Arena where
  signature := signature Reversal.{u}
  Law R := ∀ {V : Type u} {n : ℕ} (E : Arcs V), IsOrientation E →
    ∀ σ : V ≃ Fin n, R.readout () ⟨V, n⟩ E σ ≠ σ →
      (-1 : ℤ) ^ descentCount E σ = -((-1 : ℤ) ^ descentCount E (R.readout () ⟨V, n⟩ E σ))

private theorem rejects_sign : ¬ SignLaw.{u}.Law reverseTwo := by
  intro h
  exact (by decide : (1 : ℤ) ≠ -1) (h (∅ : Arcs Two.{u}) empty_orientation forward
    forward_ne_backward.symm)

def signEvidence : Registration SignLaw.{u} (type_of% @sign_reversing.{u}) where
  actual := actualReversal
  bridge := Iff.rfl
  variation := ⟨@sign_reversing, reverseTwo, rejects_sign⟩
  sensitivity := oneRoleSensitivity SignLaw.Law actualReversal reverseTwo rejects_sign
  dependence := reversal_dependence

private abbrev ParityLaw : Arena where
  signature := signature Reversal.{u}
  Law R := ∀ {V : Type u} {n : ℕ} (E : Arcs V), IsOrientation E →
    ∀ σ : V ≃ Fin n, R.readout () ⟨V, n⟩ E σ ≠ σ →
      descentCount E (R.readout () ⟨V, n⟩ E σ) % 2 = 1 - descentCount E σ % 2

private theorem rejects_parity : ¬ ParityLaw.{u}.Law reverseTwo := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 1) (h (∅ : Arcs Two.{u}) empty_orientation forward
    forward_ne_backward.symm)

def parityEvidence : Registration ParityLaw.{u}
    (type_of% @lastOddPrefixReversal_descent_parity.{u}) where
  actual := actualReversal
  bridge := Iff.rfl
  variation := ⟨@lastOddPrefixReversal_descent_parity, reverseTwo, rejects_parity⟩
  sensitivity := oneRoleSensitivity ParityLaw.Law actualReversal reverseTwo rejects_parity
  dependence := reversal_dependence

private abbrev NoOddLaw : Arena where
  signature := signature Length.{u}
  Law R := ∀ {V : Type u} {n : ℕ} (E : Arcs V) (σ : V ≃ Fin n), oddPrefixes E σ = ∅ →
    R.readout () ⟨V, n⟩ E σ = 0 ∧ lastOddPrefixReversal E σ = σ

private theorem rejects_no_odd : ¬ NoOddLaw.{u}.Law constantOne := by
  intro h
  exact (by decide : (1 : ℕ) ≠ 0) (h (∅ : Arcs Two.{u}) forward (by decide)).1

def noOddEvidence : Registration NoOddLaw.{u} (type_of% @no_odd_prefix.{u}) where
  actual := actualLength
  bridge := Iff.rfl
  variation := ⟨@no_odd_prefix, constantOne, rejects_no_odd⟩
  sensitivity := oneRoleSensitivity NoOddLaw.Law actualLength constantOne rejects_no_odd
  dependence := length_dependence

private abbrev SmallLaw : Arena where
  signature := signature Length.{u}
  Law R := ∀ {V : Type u} {n : ℕ} [DecidableEq V] (E : Arcs V), IsOrientation E →
    ∀ σ : V ≃ Fin n, n ≤ 1 →
    E = ∅ ∧ R.readout () ⟨V, n⟩ E σ = 0 ∧
      lastOddPrefixReversal E σ = σ ∧ IsEvenSequence E σ.symm

private theorem rejects_small : ¬ SmallLaw.{u}.Law constantOne := by
  intro h
  exact (by decide : (1 : ℕ) ≠ 0)
    (h (∅ : Arcs (ULift.{u} (Fin 1))) empty_orientation Equiv.ulift (by decide)).2.1

def smallEvidence : Registration SmallLaw.{u} (type_of% @order_at_most_one.{u}) where
  actual := actualLength
  bridge := Iff.rfl
  variation := ⟨@order_at_most_one, constantOne, rejects_small⟩
  sensitivity := oneRoleSensitivity SmallLaw.Law actualLength constantOne rejects_small
  dependence := length_dependence

private abbrev FullLaw : Arena where
  signature := signature Length.{u}
  Law R := ∀ {V : Type u} {n : ℕ} (E : Arcs V) (σ : V ≃ Fin n), E.card % 2 = 1 →
    R.readout () ⟨V, n⟩ E σ = n ∧
      ∀ v : V, (lastOddPrefixReversal E σ v).val = n - 1 - (σ v).val

private theorem rejects_full : ¬ FullLaw.{u}.Law constantOne := by
  intro h
  exact (by decide : (1 : ℕ) ≠ 2) (h oneArc.{u} forward (by decide)).1

def fullEvidence : Registration FullLaw.{u} (type_of% @full_reversal.{u}) where
  actual := actualLength
  bridge := Iff.rfl
  variation := ⟨@full_reversal, constantOne, rejects_full⟩
  sensitivity := oneRoleSensitivity FullLaw.Law actualLength constantOne rejects_full
  dependence := length_dependence

private abbrev StableLengthLaw : Arena where
  signature := signature Length.{u}
  Law R := ∀ {V : Type u} {n : ℕ} (E : Arcs V) (σ : V ≃ Fin n),
    R.readout () ⟨V, n⟩ E (reversePrefix (lastOddPrefix E σ) σ) = lastOddPrefix E σ

private theorem rejects_unstable : ¬ StableLengthLaw.{u}.Law constantOne := by
  intro h
  exact (by decide : (1 : ℕ) ≠ 0) (h (∅ : Arcs Two.{u}) forward)

def stableLengthEvidence : Registration StableLengthLaw.{u} (type_of% @lastOddPrefix_reverse.{u}) where
  actual := actualLength
  bridge := Iff.rfl
  variation := ⟨@lastOddPrefix_reverse, constantOne, rejects_unstable⟩
  sensitivity := oneRoleSensitivity StableLengthLaw.Law actualLength constantOne rejects_unstable
  dependence := length_dependence

private abbrev Prefix (p : Orders.{u}) := Labelings p → ℕ → Arcs p.1

private def actualPrefix : Realization (signature Prefix.{u}) :=
  realize (signature Prefix) (fun _ _ E => prefixArcs E) (fun anchor => nomatch anchor)

private def emptyPrefix : Realization (signature Prefix.{u}) :=
  realize (signature Prefix) (fun _ _ _ _ _ => ∅) (fun anchor => nomatch anchor)

private abbrev EdgeCountLaw : Arena where
  signature := signature Prefix.{u}
  Law R := ∀ {V : Type u} {n : ℕ} [DecidableEq V] (E : Arcs V), IsOrientation E →
    ∀ (σ : V ≃ Fin n) (k : ℕ), (inducedEdges E σ.symm k).card = (R.readout () ⟨V, n⟩ E σ k).card

private theorem rejects_empty_prefix : ¬ EdgeCountLaw.{u}.Law emptyPrefix := by
  intro h
  have wrong := h oneArc.{u} oneArc_orientation forward 2
  rw [inducedEdges_card _ oneArc_orientation] at wrong
  exact (by decide : (1 : ℕ) ≠ 0) wrong

def edgeCountEvidence : Registration EdgeCountLaw.{u} (type_of% @inducedEdges_card.{u}) where
  actual := actualPrefix
  bridge := Iff.rfl
  variation := ⟨@inducedEdges_card, emptyPrefix, rejects_empty_prefix⟩
  sensitivity := oneRoleSensitivity EdgeCountLaw.Law actualPrefix emptyPrefix rejects_empty_prefix
  dependence := by
    intro _
    refine ⟨⟨Two, 2⟩, ∅, oneArc, ?_⟩
    intro h
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Finset.card (congrFun (congrFun h forward) 2))

private abbrev Choices (p : Orders.{u}) := Labelings p → Finset ℕ

private def actualChoices : Realization (signature Choices.{u}) :=
  realize (signature Choices) (fun _ _ E => oddPrefixes E) (fun anchor => nomatch anchor)

private def emptyChoices : Realization (signature Choices.{u}) :=
  realize (signature Choices) (fun _ _ _ _ => ∅) (fun anchor => nomatch anchor)

private abbrev OddChoiceLaw : Arena where
  signature := signature Choices.{u}
  Law R := ∀ {V : Type u} {n : ℕ} [DecidableEq V] (E : Arcs V), IsOrientation E →
    ∀ (σ : V ≃ Fin n) (k : ℕ),
      k ∈ R.readout () ⟨V, n⟩ E σ ↔ 1 ≤ k ∧ k ≤ n ∧ Odd (inducedEdges E σ.symm k).card

private theorem rejects_empty_choices : ¬ OddChoiceLaw.{u}.Law emptyChoices := by
  intro h
  have includeTwo : 2 ∈ oddPrefixes oneArc.{u} forward := by decide
  exact Finset.notMem_empty 2
    ((h oneArc oneArc_orientation forward 2).mpr ((mem_oddPrefixes _ oneArc_orientation _ _).mp includeTwo))

def choicesEvidence : Registration OddChoiceLaw.{u} (type_of% @mem_oddPrefixes.{u}) where
  actual := actualChoices
  bridge := Iff.rfl
  variation := ⟨@mem_oddPrefixes, emptyChoices, rejects_empty_choices⟩
  sensitivity := oneRoleSensitivity OddChoiceLaw.Law actualChoices emptyChoices rejects_empty_choices
  dependence := by
    intro _
    refine ⟨⟨Two, 2⟩, ∅, oneArc, ?_⟩
    intro h
    have absent : 2 ∉ oddPrefixes (∅ : Arcs Two.{u}) forward := by decide
    have same := congrFun h forward
    change oddPrefixes (∅ : Arcs Two.{u}) forward = oddPrefixes oneArc forward at same
    apply absent
    rw [same]
    decide

private def actualDescents : Realization (signature Length.{u}) :=
  realize (signature Length) (fun _ _ E => descentCount E) (fun anchor => nomatch anchor)

private def zeroDescents : Realization (signature Length.{u}) :=
  realize (signature Length) (fun _ _ _ _ => 0) (fun anchor => nomatch anchor)

private theorem descent_dependence : ObservationalDependence (signature Length.{u}) actualDescents := by
  intro _
  refine ⟨⟨Two, 2⟩, ∅, oneArc, ?_⟩
  intro h
  exact (by decide : (0 : ℕ) ≠ 1) (congrFun h backward)

private abbrev DescentSumLaw : Arena where
  signature := signature Length.{u}
  Law R := ∀ {V : Type u} {n : ℕ} (E : Arcs V), IsOrientation E →
    ∀ (σ : V ≃ Fin n) (k : ℕ), k ≤ n →
      R.readout () ⟨V, n⟩ E (reversePrefix k σ) + descentCount E σ =
        (prefixArcs E σ k).card +
        2 * ((E.filter fun e => ¬ ((σ e.1).val < k ∧ (σ e.2).val < k)).filter
          fun e => σ e.2 < σ e.1).card

private theorem rejects_constant_one_sum : ¬ DescentSumLaw.{u}.Law constantOne := by
  intro h
  exact (by decide : (1 : ℕ) ≠ 0) (h (∅ : Arcs Two.{u}) empty_orientation forward 0 (by decide))

def descentSumEvidence : Registration DescentSumLaw.{u} (type_of% @descentCount_reverse_sum.{u}) where
  actual := actualDescents
  bridge := Iff.rfl
  variation := ⟨@descentCount_reverse_sum, constantOne, rejects_constant_one_sum⟩
  sensitivity := oneRoleSensitivity DescentSumLaw.Law actualDescents constantOne rejects_constant_one_sum
  dependence := descent_dependence

private abbrev OddReversalParityLaw : Arena where
  signature := signature Length.{u}
  Law R := ∀ {V : Type u} {n : ℕ} (E : Arcs V), IsOrientation E →
    ∀ (σ : V ≃ Fin n) (k : ℕ), k ≤ n → (prefixArcs E σ k).card % 2 = 1 →
      R.readout () ⟨V, n⟩ E (reversePrefix k σ) % 2 = 1 - descentCount E σ % 2

private theorem rejects_zero_parity : ¬ OddReversalParityLaw.{u}.Law zeroDescents := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 1) (h oneArc.{u} oneArc_orientation forward 2 (by decide) (by decide))

def oddReversalParityEvidence :
    Registration OddReversalParityLaw.{u} (type_of% @descentCount_reverse_parity.{u}) where
  actual := actualDescents
  bridge := Iff.rfl
  variation := ⟨@descentCount_reverse_parity, zeroDescents, rejects_zero_parity⟩
  sensitivity := oneRoleSensitivity OddReversalParityLaw.Law actualDescents zeroDescents rejects_zero_parity
  dependence := descent_dependence

private abbrev indexSignature := _root_.Reg.Support.SingleDependentReadout.signature
  ℕ (fun _ => ℕ) (fun n => Fin n → Fin n)

private def actualIndex : Realization indexSignature :=
  realize indexSignature (fun _ _ k => reverseIndex k) (fun anchor => nomatch anchor)

private def identityIndex : Realization indexSignature :=
  realize indexSignature (fun _ _ _ i => i) (fun anchor => nomatch anchor)

private abbrev InverseLaw : Arena where
  signature := indexSignature
  Law R := ∀ {V : Type u} {n : ℕ} (k : ℕ) (σ : V ≃ Fin n) (i : Fin n),
    (reversePrefix k σ).symm i = σ.symm (R.readout () n k i)

private theorem rejects_identity_index : ¬ InverseLaw.{u}.Law identityIndex := by
  intro h
  have wrong := h 2 forward.{u} 0
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg ULift.down wrong)

def inverseEvidence : Registration InverseLaw.{u} (type_of% @reversePrefix_symm_apply.{u}) where
  actual := actualIndex
  bridge := Iff.rfl
  variation := ⟨@reversePrefix_symm_apply, identityIndex, rejects_identity_index⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    InverseLaw.Law actualIndex identityIndex rejects_identity_index
  dependence := by
    intro _
    refine ⟨2, 0, 2, ?_⟩
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrFun h 0)

def endpointRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@problem_6_3.{u}) (Realization (signature Reversal.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.problem_6_3.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.endpointEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨Endpoint⟩
  objectArena := .source ⟨Endpoint⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Endpoint ⟨endpointEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Reversal.{u}) (fun _ _ state => lastOddPrefixReversal state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def involutiveRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@lastOddPrefixReversal_involutive.{u}) (Realization (signature Reversal.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.lastOddPrefixReversal_involutive.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.involutiveEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨InvolutiveLaw⟩
  objectArena := .source ⟨InvolutiveLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source InvolutiveLaw ⟨involutiveEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Reversal.{u}) (fun _ _ state => lastOddPrefixReversal state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body",
        "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def fixedRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@fixed_iff_evenSequence.{u}) (Realization (signature Reversal.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.fixed_iff_evenSequence.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.fixedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨FixedLaw⟩
  objectArena := .source ⟨FixedLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FixedLaw ⟨fixedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Reversal.{u}) (fun _ _ state => lastOddPrefixReversal state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def signRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sign_reversing.{u}) (Realization (signature Reversal.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.sign_reversing.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.signEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨SignLaw⟩
  objectArena := .source ⟨SignLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source SignLaw ⟨signEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Reversal.{u}) (fun _ _ state => lastOddPrefixReversal state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def parityRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@lastOddPrefixReversal_descent_parity.{u}) (Realization (signature Reversal.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.lastOddPrefixReversal_descent_parity.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.parityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨ParityLaw⟩
  objectArena := .source ⟨ParityLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ParityLaw ⟨parityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Reversal.{u}) (fun _ _ state => lastOddPrefixReversal state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def noOddRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@no_odd_prefix.{u}) (Realization (signature Length.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.no_odd_prefix.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.noOddEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨NoOddLaw⟩
  objectArena := .source ⟨NoOddLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source NoOddLaw ⟨noOddEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Length.{u}) (fun _ _ state => lastOddPrefix state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def smallRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@order_at_most_one.{u}) (Realization (signature Length.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.order_at_most_one.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.smallEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨SmallLaw⟩
  objectArena := .source ⟨SmallLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source SmallLaw ⟨smallEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Length.{u}) (fun _ _ state => lastOddPrefix state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def fullRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@full_reversal.{u}) (Realization (signature Length.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.full_reversal.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.fullEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨FullLaw⟩
  objectArena := .source ⟨FullLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FullLaw ⟨fullEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Length.{u}) (fun _ _ state => lastOddPrefix state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def stableLengthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@lastOddPrefix_reverse.{u}) (Realization (signature Length.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.lastOddPrefix_reverse.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.stableLengthEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨StableLengthLaw⟩
  objectArena := .source ⟨StableLengthLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source StableLengthLaw ⟨stableLengthEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Length.{u}) (fun _ _ state => lastOddPrefix state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "fn", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def edgeCountRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@inducedEdges_card.{u}) (Realization (signature Prefix.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.inducedEdges_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.edgeCountEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨EdgeCountLaw⟩
  objectArena := .source ⟨EdgeCountLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source EdgeCountLaw ⟨edgeCountEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Prefix.{u}) (fun _ _ state => prefixArcs state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "fn", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def choicesRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_oddPrefixes.{u}) (Realization (signature Choices.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.mem_oddPrefixes.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.choicesEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨OddChoiceLaw⟩
  objectArena := .source ⟨OddChoiceLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source OddChoiceLaw ⟨choicesEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Choices.{u}) (fun _ _ state => oddPrefixes state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def descentSumRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@descentCount_reverse_sum.{u}) (Realization (signature Length.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.descentCount_reverse_sum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.descentSumEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨DescentSumLaw⟩
  objectArena := .source ⟨DescentSumLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source DescentSumLaw ⟨descentSumEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Length.{u}) (fun _ _ state => descentCount state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def oddReversalParityRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@descentCount_reverse_parity.{u}) (Realization (signature Length.{u})) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.descentCount_reverse_parity.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.oddReversalParityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨OddReversalParityLaw⟩
  objectArena := .source ⟨OddReversalParityLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source OddReversalParityLaw ⟨oddReversalParityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Length.{u}) (fun _ _ state => descentCount state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def inverseRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reversePrefix_symm_apply.{u}) (Realization indexSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.reversePrefix_symm_apply.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution.inverseEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨InverseLaw⟩
  objectArena := .source ⟨InverseLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source InverseLaw ⟨inverseEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize indexSignature (fun _ _ state => reverseIndex state)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "arg", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Eulerian.OriginalDescentInvolution
