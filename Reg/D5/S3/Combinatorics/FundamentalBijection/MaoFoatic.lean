import D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound readings of the fixed-point difference in Mao's two identities. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic

open LeanInformationAudit Equiv
open _root_.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Perm (Fin (n + 1))) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ n p => fix p 0 - fix p (Fin.last n)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  decide_cbv

namespace Row1

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))), f.readout () n p = fix p 0 - fix (complementComplement p) 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  have good := table4_row1 (1 : Perm (Fin 1))
  rw [← good] at bad
  change (1 : ℤ) = fix (1 : Perm (Fin 1)) 0 - fix (1 : Perm (Fin 1)) 0 at bad
  omega

def family : Registration arena (type_of% @table4_row1) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table4_row1, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row1) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.Row1.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.Row1.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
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

end Row1

namespace Row2

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))), f.readout () n p = -fix p (Fin.last n) - (-fix (reversalReversal p) (Fin.last n))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  have good := table4_row2 (1 : Perm (Fin 1))
  rw [← good] at bad
  change (1 : ℤ) = fix (1 : Perm (Fin 1)) 0 - fix (1 : Perm (Fin 1)) 0 at bad
  omega

def family : Registration arena (type_of% @table4_row2) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@table4_row2, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@table4_row2) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.Row2.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.Row2.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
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

end Row2

private abbrev wordSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Perm (Fin (n + 1))) (fun _ => List ℕ)

private def emptyWord : Realization wordSignature :=
  realize wordSignature (fun _ _ _ => []) (fun e => nomatch e)

namespace ForwardWord

private def actual : Realization wordSignature :=
  realize wordSignature (fun _ _ p => oneLine (foataForward p)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := wordSignature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = (canonicalCycles p).flatten.map label

private theorem rejected_law : ¬ arena.Law emptyWord := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  rw [← oneLine_foataForward (1 : Perm (Fin 1))] at bad
  have impossible : [] ≠ oneLine (foataForward (1 : Perm (Fin 1))) := by
    simp [oneLine]
  exact impossible bad

def family : Registration arena (type_of% @oneLine_foataForward) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@oneLine_foataForward, emptyWord, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual emptyWord rejected_law
  dependence := by
    intro _
    refine ⟨1, 1, Equiv.swap 0 1, ?_⟩
    decide_cbv

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneLine_foataForward) (Realization wordSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.ForwardWord.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.ForwardWord.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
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

end ForwardWord

namespace ComplementWord

private def actual : Realization wordSignature :=
  realize wordSignature (fun _ _ p => oneLine (complement p)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := wordSignature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = (oneLine p).map (fun a => (n + 2) - a)

private theorem rejected_law : ¬ arena.Law emptyWord := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  rw [← oneLine_complement (1 : Perm (Fin 1))] at bad
  have impossible : [] ≠ oneLine (complement (1 : Perm (Fin 1))) := by
    simp [oneLine]
  exact impossible bad

def family : Registration arena (type_of% @oneLine_complement) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@oneLine_complement, emptyWord, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual emptyWord rejected_law
  dependence := by
    intro _
    refine ⟨1, 1, Equiv.swap 0 1, ?_⟩
    decide_cbv

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneLine_complement) (Realization wordSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.ComplementWord.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.ComplementWord.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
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

end ComplementWord

namespace ReversedWord

private def actual : Realization wordSignature :=
  realize wordSignature (fun _ _ p => oneLine (reversal p)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := wordSignature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))),
    f.readout () n p = (oneLine p).reverse

private theorem rejected_law : ¬ arena.Law emptyWord := by
  intro h
  have bad := h (1 : Perm (Fin 1))
  rw [← oneLine_reversal (1 : Perm (Fin 1))] at bad
  have impossible : [] ≠ oneLine (reversal (1 : Perm (Fin 1))) := by
    simp [oneLine]
  exact impossible bad

def family : Registration arena (type_of% @oneLine_reversal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@oneLine_reversal, emptyWord, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual emptyWord rejected_law
  dependence := by
    intro _
    refine ⟨1, 1, Equiv.swap 0 1, ?_⟩
    decide_cbv

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@oneLine_reversal) (Realization wordSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.ReversedWord.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.ReversedWord.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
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

end ReversedWord

private abbrev permutationSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Perm (Fin (n + 1))) (fun n => Perm (Fin (n + 1)))

private def identityPermutation : Realization permutationSignature :=
  realize permutationSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev inverseArena : Arena where
  signature := permutationSignature
  Law f := ∀ {n : ℕ} (p : Perm (Fin (n + 1))), f.readout () n p = p

private theorem identityPermutation_rejected : ¬ inverseArena.Law identityPermutation := by
  intro law
  have impossible := congrArg (fun p : Perm (Fin 2) => p 0) (law (Equiv.swap 0 1))
  change (0 : Fin 2) = Equiv.swap 0 1 0 at impossible
  simp at impossible

namespace InverseAfterForward

private def actual : Realization permutationSignature :=
  realize permutationSignature (fun _ _ p => foataInverse (foataForward p)) (fun e => nomatch e)

def family : Registration inverseArena (type_of% @foataInverse_foataForward) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@foataInverse_foataForward, identityPermutation, identityPermutation_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    inverseArena.Law actual identityPermutation identityPermutation_rejected
  dependence := by
    intro _
    refine ⟨1, 1, Equiv.swap 0 1, ?_⟩
    change foataInverse (foataForward (1 : Perm (Fin 2))) ≠
      foataInverse (foataForward (Equiv.swap (0 : Fin 2) 1))
    rw [foataInverse_foataForward, foataInverse_foataForward]
    intro h
    have impossible := congrArg (fun p : Perm (Fin 2) => p 0) h
    change (0 : Fin 2) = Equiv.swap 0 1 0 at impossible
    simp at impossible

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@foataInverse_foataForward) (Realization permutationSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.InverseAfterForward.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.InverseAfterForward.family
  realizationSource := none
  generated := false
  arena := .source ⟨inverseArena⟩
  objectArena := .source ⟨inverseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inverseArena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize permutationSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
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

end InverseAfterForward

namespace ForwardAfterInverse

private def actual : Realization permutationSignature :=
  realize permutationSignature (fun _ _ p => foataForward (foataInverse p)) (fun e => nomatch e)

def family : Registration inverseArena (type_of% @foataForward_foataInverse) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@foataForward_foataInverse, identityPermutation, identityPermutation_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    inverseArena.Law actual identityPermutation identityPermutation_rejected
  dependence := by
    intro _
    refine ⟨1, 1, Equiv.swap 0 1, ?_⟩
    change foataForward (foataInverse (1 : Perm (Fin 2))) ≠
      foataForward (foataInverse (Equiv.swap (0 : Fin 2) 1))
    rw [foataForward_foataInverse, foataForward_foataInverse]
    intro h
    have impossible := congrArg (fun p : Perm (Fin 2) => p 0) h
    change (0 : Fin 2) = Equiv.swap 0 1 0 at impossible
    simp at impossible

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@foataForward_foataInverse) (Realization permutationSignature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.ForwardAfterInverse.unit
  realizationName := `Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic.ForwardAfterInverse.family
  realizationSource := none
  generated := false
  arena := .source ⟨inverseArena⟩
  objectArena := .source ⟨inverseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inverseArena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize permutationSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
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

end ForwardAfterInverse

end Reg.D5.S3.Combinatorics.FundamentalBijection.MaoFoatic
