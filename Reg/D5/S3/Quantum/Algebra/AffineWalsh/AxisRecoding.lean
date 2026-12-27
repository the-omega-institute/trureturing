import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature where
  Params := Fin 6
  State := fun _ => Fin 4
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Option (Word × Word)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ q s => some (lookup q s)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ q s, r.readout () q s = recodeWords (referenceWords q s)

abbrev sourceScope := type_of% (@lookup_correct)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible := h 0 0
  change (none : Option (Word × Word)) = recodeWords (referenceWords 0 0) at impossible
  have expected : recodeWords (referenceWords 0 0) = some (0, 67) := by decide +kernel
  rw [expected] at impossible
  cases impossible

private theorem reference_observes_symbol :
    recodeWords (referenceWords 0 0) ≠ recodeWords (referenceWords 0 1) := by
  decide +kernel

private theorem lookup_observes_symbol : some (lookup 0 0) ≠ some (lookup 0 1) :=
  fun same => reference_observes_symbol
    ((lookup_correct 0 0).symm.trans (same.trans (lookup_correct 0 1)))

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  exact ⟨(0 : Fin 6), (0 : Fin 4), (1 : Fin 4), lookup_observes_symbol⟩

def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨lookup_correct, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@lookup_correct) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding.lookup_correct.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ q s => some (lookup q s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Decoder

abbrev signature : Signature where
  Params := Fin 16
  State := fun _ => Word
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Option (Fin 16)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ w => decode w) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ w n, r.readout () n w = some n ↔ encode n = w

abbrev sourceScope := type_of% (@decode_eq_some_iff)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : (none : Option (Fin 16)) = some 0 := (h (encode 0) 0).2 rfl
  cases impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨decode_eq_some_iff, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(0 : Fin 16), encode 0, encode 1, ?_⟩
    change decode (encode 0) ≠ decode (encode 1)
    decide +kernel

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@decode_eq_some_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding.decode_eq_some_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding.Decoder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => decode w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Decoder

namespace Converters

abbrev signature : Signature where
  Params := Unit
  State := fun _ => Fin 16
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Word
  Anchor := Empty
  finiteAnchor := inferInstance

def encodeReadout (n : Fin 16) : Word :=
  FiniteAffine.affineCode (encodeCircuit (FiniteAffine.affineCode.symm (raw n)))

def actual : Realization signature :=
  realize signature (fun _ _ n => encodeReadout n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ n, r.readout () () n = encode n ∧
    FiniteAffine.affineCode (decodeCircuit (FiniteAffine.affineCode.symm (encode n))) = raw n

abbrev sourceScope := type_of% (@codec_circuits)

theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible : (0 : Word) = encode 1 := (h 1).1
  exact (by decide +kernel : (0 : Word) ≠ encode 1) impossible

def family : Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨codec_circuits, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (0 : Fin 16), (1 : Fin 16), ?_⟩
    change encodeReadout 0 ≠ encodeReadout 1
    have h₀ : encodeReadout 0 = encode 0 := (codec_circuits 0).1
    have h₁ : encodeReadout 1 = encode 1 := (codec_circuits 1).1
    rw [h₀, h₁]
    decide +kernel

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@codec_circuits) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding.codec_circuits.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding.Converters.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => encodeReadout n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Converters

namespace Exchange

abbrev signature := Reg.Support.SingleDependentReadout.signature
  (AxisTermLocality.WordTerm Unit) (fun _ => Fin 16) (fun _ => FiniteAffine.Affine)

def actual : Realization signature :=
  realize signature (fun _ t n => t.eval (fun _ => FiniteAffine.affineCode.symm (raw n)))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ n => FiniteAffine.affineCode.symm (encode n)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ t,
    (¬ ∀ n : Fin 16, r.readout () t n = FiniteAffine.affineCode.symm (encode n)) ∧
    (¬ ∀ n : Fin 16,
      t.eval (fun _ => FiniteAffine.affineCode.symm (encode n)) = FiniteAffine.affineCode.symm (raw n))

abbrev sourceScope := type_of% (@codec_requires_exchange)

private theorem bridge : sourceScope ↔ arena.Law actual := by
  constructor
  · intro law
    simpa only [arena, actual, realize] using law
  · intro law
    simpa only [arena, actual, realize] using law

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  exact (law (.variable ())).1 (fun _ => rfl)

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(.variable () : AxisTermLocality.WordTerm Unit), (0 : Fin 16), (1 : Fin 16), ?_⟩
  intro same
  have sameWords : FiniteAffine.affineCode.symm (raw 0) =
      FiniteAffine.affineCode.symm (raw 1) := by
    simpa only [actual, realize, AxisTermLocality.WordTerm.eval] using same
  have distinct : raw 0 ≠ raw 1 := by decide +kernel
  exact distinct (FiniteAffine.affineCode.symm.injective sameWords)

def family : Registration arena sourceScope where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp codec_requires_exchange, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@codec_requires_exchange) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding.codec_requires_exchange.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding.Exchange.family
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
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Exchange

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding
