import D5.S3.Combinatorics.Partitions.OddBlocks.PartitionInvolution
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Partitions.OddBlocks.PartitionInvolution

open _root_.D5.S3.Combinatorics.Partitions.OddBlocks.Cuts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev Parameters := Σ _ : ℕ, ℕ
private abbrev Pair (p : Parameters) := PartitionPairs p.1 p.2
private abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature Parameters Pair Pair

private def emptyWord : Word 1 0 :=
  ⟨fun _ => [], by simp [weight]⟩

private def oneLetter : Word 1 1 :=
  ⟨fun _ => [0], by simp [weight]⟩

private noncomputable def evenPair : Pair ⟨1, 1⟩ :=
  ⟨0, partitionEquiv 1 0 emptyWord, partitionEquiv 1 1 oneLetter⟩

private noncomputable def oddPair : Pair ⟨1, 1⟩ :=
  ⟨1, partitionEquiv 1 1 oneLetter, partitionEquiv 1 0 emptyWord⟩

private theorem pairs_differ : evenPair ≠ oddPair := by
  intro same
  exact (by decide : (0 : ℕ) ≠ 1) (congrArg (fun p : Pair ⟨1, 1⟩ => p.1.val) same)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ p => partitionInvolute p) (fun a => nomatch a)

private def identityFamily : Realization signature :=
  realize signature (fun _ _ p => p) (fun a => nomatch a)

private noncomputable def collapseFamily : Realization signature :=
  realize signature (fun _ params p =>
    if h : params = ⟨1, 1⟩ then h.symm ▸ evenPair else p) (fun a => nomatch a)

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  exact ⟨⟨1, 1⟩, evenPair, oddPair, fun h =>
    pairs_differ (partitionInvolute_involutive 1 1 |>.injective h)⟩

private abbrev InvolutiveLaw : Arena where
  signature := signature
  Law R := ∀ r m : ℕ, Function.Involutive (R.readout () ⟨r, m⟩)

private theorem rejects_collapse : ¬ InvolutiveLaw.Law collapseFamily := by
  intro law
  apply pairs_differ ((law 1 1).injective _)
  simp [collapseFamily, realize]

noncomputable def involutiveEvidence :
    Registration InvolutiveLaw (type_of% @partitionInvolute_involutive) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨partitionInvolute_involutive, collapseFamily, rejects_collapse⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    InvolutiveLaw.Law actual collapseFamily rejects_collapse
  dependence := actual_depends

private abbrev FixedSignLaw : Arena where
  signature := signature
  Law R := ∀ {r m : ℕ} (p : Pair ⟨r, m⟩),
    R.readout () ⟨r, m⟩ p = p → (-1 : ℤ) ^ p.1.val = 1

private theorem rejects_identity : ¬ FixedSignLaw.Law identityFamily := by
  intro law
  exact (by decide : (-1 : ℤ) ≠ 1) (law oddPair rfl)

noncomputable def fixedSignEvidence :
    Registration FixedSignLaw (type_of% @partitionInvolute_fixed_sign) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@partitionInvolute_fixed_sign, identityFamily, rejects_identity⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    FixedSignLaw.Law actual identityFamily rejects_identity
  dependence := actual_depends

private abbrev signSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters Pair (fun _ => ℤ)

private noncomputable def actualSign : Realization signSignature :=
  realize signSignature (fun _ _ p => (-1 : ℤ) ^ (partitionInvolute p).1.val)
    (fun a => nomatch a)

private def unchangedSign : Realization signSignature :=
  realize signSignature (fun _ _ p => (-1 : ℤ) ^ p.1.val) (fun a => nomatch a)

private abbrev SignFlipLaw : Arena where
  signature := signSignature
  Law R := ∀ {r m : ℕ} (p : Pair ⟨r, m⟩), partitionInvolute p ≠ p →
    R.readout () ⟨r, m⟩ p = -((-1 : ℤ) ^ p.1.val)

private theorem rejects_unchanged_sign : ¬ SignFlipLaw.Law unchangedSign := by
  intro law
  have moved : partitionInvolute oddPair ≠ oddPair := fun fixed =>
    (by decide : (-1 : ℤ) ≠ 1) (partitionInvolute_fixed_sign oddPair fixed)
  exact (by decide : (-1 : ℤ) ≠ 1) (law oddPair moved)

noncomputable def signFlipEvidence :
    Registration SignFlipLaw (type_of% @partitionInvolute_sign_flip) where
  actual := actualSign
  bridge := Iff.rfl
  variation := ⟨@partitionInvolute_sign_flip, unchangedSign, rejects_unchanged_sign⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    SignFlipLaw.Law actualSign unchangedSign rejects_unchanged_sign
  dependence := by
    intro _
    refine ⟨⟨1, 1⟩, partitionInvolute evenPair, partitionInvolute oddPair, ?_⟩
    intro same
    change (-1 : ℤ) ^ (partitionInvolute (partitionInvolute evenPair)).1.val =
      (-1 : ℤ) ^ (partitionInvolute (partitionInvolute oddPair)).1.val at same
    rw [partitionInvolute_involutive 1 1 evenPair, partitionInvolute_involutive 1 1 oddPair] at same
    exact (by decide : (1 : ℤ) ≠ -1) same

noncomputable def involutiveRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@partitionInvolute_involutive) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Partitions.OddBlocks.Cuts.partitionInvolute_involutive.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Partitions.OddBlocks.PartitionInvolution.involutiveEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨InvolutiveLaw⟩
  objectArena := .source ⟨InvolutiveLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source InvolutiveLaw ⟨involutiveEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => partitionInvolute p) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.OddBlocks.PartitionInvolution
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

noncomputable def fixedSignRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@partitionInvolute_fixed_sign) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Partitions.OddBlocks.Cuts.partitionInvolute_fixed_sign.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Partitions.OddBlocks.PartitionInvolution.fixedSignEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨FixedSignLaw⟩
  objectArena := .source ⟨FixedSignLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FixedSignLaw ⟨fixedSignEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => partitionInvolute p) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.OddBlocks.PartitionInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

noncomputable def signFlipRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@partitionInvolute_sign_flip) (Realization signSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Partitions.OddBlocks.Cuts.partitionInvolute_sign_flip.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Partitions.OddBlocks.PartitionInvolution.signFlipEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨SignFlipLaw⟩
  objectArena := .source ⟨SignFlipLaw⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source SignFlipLaw ⟨signFlipEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signSignature (fun _ _ p => (-1 : ℤ) ^ (partitionInvolute p).1.val) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Partitions.OddBlocks.PartitionInvolution
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Partitions.OddBlocks.PartitionInvolution
