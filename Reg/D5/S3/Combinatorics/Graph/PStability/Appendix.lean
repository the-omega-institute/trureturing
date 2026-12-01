import D5.S3.Combinatorics.Graph.PStability.Appendix
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound observations for the fixed-label perturbation proofs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PStability.Appendix

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

open PStableJoin PStableAppendix

universe u

abbrev baseSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun L => L → ℤ) (fun _ => ℕ)

def baseActual : Realization baseSignature.{u} :=
  realize baseSignature (fun _ _ d => Nat.card (Base d)) (fun e => nomatch e)

private def baseRejected : Realization baseSignature.{u} :=
  realize baseSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev baseArena : Arena where
  signature := baseSignature.{u}
  Law R := ∀ {L : Type u} [Fintype L] (d : L → ℕ),
    R.readout () L (fun v => (d v : ℤ)) = realizationCount d

private theorem graphicZero : Graphic (fun _ : ULift.{u} Unit => 0) :=
  ⟨⟨⊥, fun v => by simp [vertexDegree]⟩⟩

private theorem baseRejectedFails : ¬ baseArena.{u}.Law baseRejected.{u} := by
  intro h
  have hz : 0 = realizationCount (fun _ : ULift.{u} Unit => 0) := h _
  exact (ne_of_gt ((realizationCount_pos_iff _).2 graphicZero)) hz.symm

def baseFamily : Registration baseArena.{u} (type_of% @base_count_eq.{u}) where
  actual := baseActual
  bridge := Iff.rfl
  variation := ⟨@base_count_eq.{u}, baseRejected, baseRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    baseArena.Law baseActual baseRejected baseRejectedFails
  dependence := by
    intro role
    let L := ULift.{u} Unit
    refine ⟨L, fun _ => 0, fun _ => -1, ?_⟩
    change Nat.card (Base (fun _ : L => 0)) ≠ Nat.card (Base (fun _ : L => -1))
    have hzero : Nat.card (Base (fun _ : L => -1)) = 0 := by
      let empty : IsEmpty (Base (fun _ : L => -1)) := ⟨fun G => by
        have h := G.property (ULift.up ())
        change (Nat.card (G.val.neighborSet (ULift.up ())) : ℤ) = -1 at h
        omega⟩
      exact Nat.card_eq_zero.mpr (Or.inl empty)
    rw [hzero]
    have hp : 0 < Nat.card (Base (fun _ : L => 0)) := by
      rw [show (fun _ : L => (0 : ℤ)) = (fun _ : L => ((0 : ℕ) : ℤ)) from rfl, base_count_eq]
      exact (realizationCount_pos_iff _).2 graphicZero
    exact ne_of_gt hp

open scoped BigOperators

abbrev SignedParameters := Σ L : Type u, DecidableEq L

abbrev signedSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature SignedParameters.{u}
    (fun p => p.1 → ℤ) (fun _ => ℕ)

private abbrev Two := ULift.{u} (Fin 2)
private def leftLabel : Two.{u} := ULift.up 0
private def rightLabel : Two.{u} := ULift.up 1

private def witnessDegree (a b : ℤ) (v : Two.{u}) :=
  -(a * mark leftLabel v) - b * mark rightLabel v

private theorem signedCountPositive (a b : ℤ) :
    0 < Nat.card (Perturbed (witnessDegree.{u} a b) a b) := by
  have distinct : leftLabel.{u} ≠ rightLabel.{u} := by decide
  refine Finite.card_pos_iff.mpr ⟨⟨⊥, leftLabel, rightLabel, distinct, fun v => ?_⟩⟩
  have hbot : zdeg (⊥ : SimpleGraph Two.{u}) v = 0 := by
    simp [zdeg]
  rw [hbot]
  unfold witnessDegree
  ring

private theorem signedCountZero (a b : ℤ) (ha : a ≤ 1) :
    Nat.card (Perturbed (fun _ : Two.{u} => -3) a b) = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun G => ?_⟩
  obtain ⟨i, j, hij, degree⟩ := G.property
  have h := degree i
  simp [mark, hij] at h
  have hn : 0 ≤ zdeg G.val i := by unfold zdeg; positivity
  omega

private theorem emptySignedCount {a b : ℤ} (d : ULift.{u} (Fin 0) → ℤ) :
    Nat.card (Perturbed d a b) = 0 := by
  apply Nat.card_eq_zero.mpr
  exact Or.inl ⟨fun G => by
    obtain ⟨i, _⟩ := G.property
    exact Fin.elim0 i.down⟩

private def signedRejected : Realization signedSignature.{u} :=
  realize signedSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev upSignature := signedSignature.{u}

def upActual : Realization upSignature.{u} :=
  realize upSignature (fun _ p d => Nat.card (@Up p.1 p.2 d)) (fun e => nomatch e)

abbrev upArena : Arena where
  signature := upSignature.{u}
  Law R := ∀ {L : Type u} [Fintype L] [e : DecidableEq L] (d : L → ℕ),
    R.readout () ⟨L, e⟩ (fun v => (d v : ℤ)) = upwardSum d

private theorem upRejectedFails : ¬ upArena.{u}.Law signedRejected.{u} := by
  intro h
  let d : ULift.{u} (Fin 0) → ℕ := fun _ => 0
  have hbad := h d
  rw [← up_count_eq d, emptySignedCount] at hbad
  exact Nat.one_ne_zero hbad

def upFamily : Registration upArena.{u} (type_of% @up_count_eq.{u}) where
  actual := upActual
  bridge := Iff.rfl
  variation := ⟨@up_count_eq.{u}, signedRejected, upRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    upArena.Law upActual signedRejected upRejectedFails
  dependence := by
    intro role
    refine ⟨⟨Two.{u}, inferInstance⟩, witnessDegree 1 1, fun _ => -3, ?_⟩
    change Nat.card (Up (witnessDegree 1 1)) ≠ Nat.card (Up (fun _ : Two.{u} => -3))
    rw [signedCountZero 1 1 (by decide)]
    exact ne_of_gt (signedCountPositive 1 1)

abbrev downSignature := signedSignature.{u}

def downActual : Realization downSignature.{u} :=
  realize downSignature (fun _ p d => Nat.card (@Down p.1 p.2 d)) (fun e => nomatch e)

abbrev downArena : Arena where
  signature := downSignature.{u}
  Law R := ∀ {L : Type u} [Fintype L] [e : DecidableEq L] (d : L → ℤ),
    R.readout () ⟨L, e⟩ d = ∑ p ∈ vertexPairs L, Nat.card (Base (signedPair d (-1) p))

private theorem downRejectedFails : ¬ downArena.{u}.Law signedRejected.{u} := by
  intro h
  let d : ULift.{u} (Fin 0) → ℤ := fun _ => 0
  have hbad := h d
  rw [← down_count_eq d, emptySignedCount] at hbad
  exact Nat.one_ne_zero hbad

def downFamily : Registration downArena.{u} (type_of% @down_count_eq.{u}) where
  actual := downActual
  bridge := Iff.rfl
  variation := ⟨@down_count_eq.{u}, signedRejected, downRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    downArena.Law downActual signedRejected downRejectedFails
  dependence := by
    intro role
    refine ⟨⟨Two.{u}, inferInstance⟩, witnessDegree (-1) (-1), fun _ => -3, ?_⟩
    change Nat.card (Down (witnessDegree (-1) (-1))) ≠ Nat.card (Down (fun _ : Two.{u} => -3))
    rw [signedCountZero (-1) (-1) (by decide)]
    exact ne_of_gt (signedCountPositive (-1) (-1))

abbrev mixedSignature := signedSignature.{u}

def mixedActual : Realization mixedSignature.{u} :=
  realize mixedSignature (fun _ p d => Nat.card (@Mixed p.1 p.2 d)) (fun e => nomatch e)

abbrev mixedArena : Arena where
  signature := mixedSignature.{u}
  Law R := ∀ {L : Type u} [Fintype L] [e : DecidableEq L] (d : L → ℤ),
    R.readout () ⟨L, e⟩ d = ∑ p : OrderedPair L, Nat.card (Base (signedMixed d p))

private theorem mixedRejectedFails : ¬ mixedArena.{u}.Law signedRejected.{u} := by
  intro h
  let d : ULift.{u} (Fin 0) → ℤ := fun _ => 0
  have hbad := h d
  rw [← mixed_count_eq d, emptySignedCount] at hbad
  exact Nat.one_ne_zero hbad

def mixedFamily : Registration mixedArena.{u} (type_of% @mixed_count_eq.{u}) where
  actual := mixedActual
  bridge := Iff.rfl
  variation := ⟨@mixed_count_eq.{u}, signedRejected, mixedRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    mixedArena.Law mixedActual signedRejected mixedRejectedFails
  dependence := by
    intro role
    refine ⟨⟨Two.{u}, inferInstance⟩, witnessDegree (-1) 1, fun _ => -3, ?_⟩
    change Nat.card (Mixed (witnessDegree (-1) 1)) ≠ Nat.card (Mixed (fun _ : Two.{u} => -3))
    rw [signedCountZero (-1) 1 (by decide)]
    exact ne_of_gt (signedCountPositive (-1) 1)

def baseRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@base_count_eq.{u}) (Realization baseSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "base_count_eq")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.baseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨baseArena.{u}⟩
  objectArena := .source ⟨baseArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source baseArena.{u} ⟨baseFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize baseSignature.{u}
    (fun _ _ d => Nat.card (Base d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def upRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@up_count_eq.{u}) (Realization upSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "up_count_eq")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.upFamily
  realizationSource := none
  generated := false
  arena := .source ⟨upArena.{u}⟩
  objectArena := .source ⟨upArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source upArena.{u} ⟨upFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize upSignature.{u}
    (fun _ p d => Nat.card (@Up p.1 p.2 d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def downRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@down_count_eq.{u}) (Realization downSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "down_count_eq")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.downFamily
  realizationSource := none
  generated := false
  arena := .source ⟨downArena.{u}⟩
  objectArena := .source ⟨downArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source downArena.{u} ⟨downFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize downSignature.{u}
    (fun _ p d => Nat.card (@Down p.1 p.2 d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def mixedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mixed_count_eq.{u}) (Realization mixedSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "mixed_count_eq")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.mixedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨mixedArena.{u}⟩
  objectArena := .source ⟨mixedArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mixedArena.{u} ⟨mixedFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mixedSignature.{u}
    (fun _ p d => Nat.card (@Mixed p.1 p.2 d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev upBoundArena : Arena where
  signature := upSignature.{u}
  Law R := ∀ {L : Type u} [Fintype L] [e : DecidableEq L]
    (d : L → ℤ) (_ : Nonempty (Base d)),
    R.readout () ⟨L, e⟩ d ≤ (Fintype.card L)^2 * (Nat.card (Mixed d) + Nat.card (Base d))

private theorem upBoundRejectedFails : ¬ upBoundArena.{u}.Law signedRejected.{u} := by
  intro h
  let d : ULift.{u} (Fin 0) → ℤ := fun _ => 0
  have hd : Nonempty (Base d) := ⟨⟨⊥, fun v => Fin.elim0 v.down⟩⟩
  have bad := h d hd
  change 1 ≤ _ at bad
  simp at bad

def upBoundFamily : Registration upBoundArena.{u} (type_of% @up_count_le.{u}) where
  actual := upActual
  bridge := Iff.rfl
  variation := ⟨@up_count_le.{u}, signedRejected, upBoundRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    upBoundArena.Law upActual signedRejected upBoundRejectedFails
  dependence := upFamily.dependence

def upBoundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@up_count_le.{u}) (Realization upSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "up_count_le")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.upBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨upBoundArena.{u}⟩
  objectArena := .source ⟨upBoundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source upBoundArena.{u} ⟨upBoundFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize upSignature.{u}
    (fun _ p d => Nat.card (@Up p.1 p.2 d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev downBoundArena : Arena where
  signature := downSignature.{u}
  Law R := ∀ {L : Type u} [Fintype L] [e : DecidableEq L]
    (d : L → ℤ) (_ : Nonempty (Base d)),
    R.readout () ⟨L, e⟩ d ≤ (Fintype.card L)^2 * (Nat.card (Mixed d) + Nat.card (Base d))

private theorem downBoundRejectedFails : ¬ downBoundArena.{u}.Law signedRejected.{u} := by
  intro h
  let d : ULift.{u} (Fin 0) → ℤ := fun _ => 0
  have hd : Nonempty (Base d) := ⟨⟨⊥, fun v => Fin.elim0 v.down⟩⟩
  have bad := h d hd
  change 1 ≤ _ at bad
  simp at bad

def downBoundFamily : Registration downBoundArena.{u} (type_of% @down_count_le.{u}) where
  actual := downActual
  bridge := Iff.rfl
  variation := ⟨@down_count_le.{u}, signedRejected, downBoundRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    downBoundArena.Law downActual signedRejected downBoundRejectedFails
  dependence := downFamily.dependence

def downBoundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@down_count_le.{u}) (Realization downSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "down_count_le")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.downBoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨downBoundArena.{u}⟩
  objectArena := .source ⟨downBoundArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source downBoundArena.{u} ⟨downBoundFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize downSignature.{u}
    (fun _ p d => Nat.card (@Down p.1 p.2 d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev mixedUpArena : Arena where
  signature := mixedSignature.{u}
  Law R := ∀ {L : Type u} [Fintype L] [e : DecidableEq L]
    (d : L → ℤ) (_ : Nonempty (Base d)),
    R.readout () ⟨L, e⟩ d ≤ ((Fintype.card L)^4 + (Fintype.card L)^2) * Nat.card (Up d)

private theorem mixedUpRejectedFails : ¬ mixedUpArena.{u}.Law signedRejected.{u} := by
  intro h
  let d : ULift.{u} (Fin 0) → ℤ := fun _ => 0
  have hd : Nonempty (Base d) := ⟨⟨⊥, fun v => Fin.elim0 v.down⟩⟩
  have bad := h d hd
  change 1 ≤ _ at bad
  simp at bad

def mixedUpFamily : Registration mixedUpArena.{u} (type_of% @mixed_count_le_up.{u}) where
  actual := mixedActual
  bridge := Iff.rfl
  variation := ⟨@mixed_count_le_up.{u}, signedRejected, mixedUpRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    mixedUpArena.Law mixedActual signedRejected mixedUpRejectedFails
  dependence := mixedFamily.dependence

def mixedUpRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mixed_count_le_up.{u}) (Realization mixedSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "mixed_count_le_up")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.mixedUpFamily
  realizationSource := none
  generated := false
  arena := .source ⟨mixedUpArena.{u}⟩
  objectArena := .source ⟨mixedUpArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mixedUpArena.{u} ⟨mixedUpFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mixedSignature.{u}
    (fun _ p d => Nat.card (@Mixed p.1 p.2 d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev mixedDownArena : Arena where
  signature := mixedSignature.{u}
  Law R := ∀ {L : Type u} [Fintype L] [e : DecidableEq L]
    (d : L → ℤ) (_ : Nonempty (Base d)),
    R.readout () ⟨L, e⟩ d ≤ ((Fintype.card L)^4 + (Fintype.card L)^2) * Nat.card (Down d)

private theorem mixedDownRejectedFails : ¬ mixedDownArena.{u}.Law signedRejected.{u} := by
  intro h
  let d : ULift.{u} (Fin 0) → ℤ := fun _ => 0
  have hd : Nonempty (Base d) := ⟨⟨⊥, fun v => Fin.elim0 v.down⟩⟩
  have bad := h d hd
  change 1 ≤ _ at bad
  simp at bad

def mixedDownFamily : Registration mixedDownArena.{u} (type_of% @mixed_count_le_down.{u}) where
  actual := mixedActual
  bridge := Iff.rfl
  variation := ⟨@mixed_count_le_down.{u}, signedRejected, mixedDownRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    mixedDownArena.Law mixedActual signedRejected mixedDownRejectedFails
  dependence := mixedFamily.dependence

def mixedDownRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mixed_count_le_down.{u}) (Realization mixedSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "mixed_count_le_down")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.mixedDownFamily
  realizationSource := none
  generated := false
  arena := .source ⟨mixedDownArena.{u}⟩
  objectArena := .source ⟨mixedDownArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mixedDownArena.{u} ⟨mixedDownFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mixedSignature.{u}
    (fun _ p d => Nat.card (@Mixed p.1 p.2 d)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev RatioParameters := Σ L : Type u, Σ _ : Fintype L, DecidableEq L

abbrev ratioSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature RatioParameters.{u}
    (fun p => p.1 → ℕ) (fun _ => ℝ)

private theorem zeroVectorGraphic {L : Type u} [Fintype L] :
    Graphic (fun _ : L => 0) :=
  ⟨⟨⊥, fun v => by simp [vertexDegree]⟩⟩

private theorem completeDegree {L : Type u} [Fintype L]
    (hc : Fintype.card L = 2) (v : L) :
    vertexDegree (⊤ : SimpleGraph L) v = 1 := by
  unfold vertexDegree
  have h := (@SimpleGraph.degree_eq_card_sub_one L ⊤ _
    (fun a b => Classical.propDecidable ((⊤ : SimpleGraph L).Adj a b)) v).mpr
    (fun _ hne => (SimpleGraph.top_adj _ _).2 hne)
  simpa only [hc] using h

private theorem twoLabels {L : Type u} [Fintype L] (hc : Fintype.card L = 2) :
    ∃ i j : L, i ≠ j ∧ ∀ v : L, v = i ∨ v = j := by
  classical
  have h : 1 < Fintype.card L := by rw [hc]; decide
  let nontrivial : Nontrivial L := Fintype.one_lt_card_iff_nontrivial.mp h
  obtain ⟨i, j, hij⟩ := exists_pair_ne L
  refine ⟨i, j, hij, fun v => ?_⟩
  have univ : ({i,j} : Finset L) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem, hc, hij]
  simpa using (show v ∈ ({i,j} : Finset L) by rw [univ]; simp)

theorem zeroVectorDownRatio {L : Type u} [Fintype L] [DecidableEq L] :
    downRatio (fun _ : L => 0) = 0 := by
  have countZero : Nat.card (Down (fun _ : L => 0)) = 0 := by
    apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun G => ?_⟩
    obtain ⟨i, j, hij, degree⟩ := G.property
    have h := degree i
    simp [mark, hij] at h
    have hn : 0 ≤ zdeg G.val i := by unfold zdeg; positivity
    omega
  change (Nat.card (Down (fun _ : L => 0)) : ℝ) / _ = 0
  rw [countZero, Nat.cast_zero, zero_div]

theorem oneVectorDownRatioPositive {L : Type u} [Fintype L] [DecidableEq L]
    (hc : Fintype.card L = 2) : 0 < downRatio (fun _ : L => 1) := by
  have graphic : Graphic (fun _ : L => 1) := ⟨⟨⊤, completeDegree hc⟩⟩
  obtain ⟨i, j, hij, labels⟩ := twoLabels hc
  have hnum : 0 < Nat.card (Down (fun _ : L => 1)) := by
    refine Finite.card_pos_iff.mpr ⟨⟨⊥, i, j, hij, ?_⟩⟩
    intro v
    rcases labels v with rfl | rfl
    · simp [zdeg, mark, hij]
    · simp [zdeg, mark, Ne.symm hij]
  change 0 < (Nat.card (Down (fun _ : L => 1)) : ℝ) / _
  exact div_pos (by exact_mod_cast hnum)
    (by exact_mod_cast (realizationCount_pos_iff _).2 graphic)

private theorem zeroVectorUpRatioPositive {L : Type u} [Fintype L] [DecidableEq L]
    (hc : Fintype.card L = 2) : 0 < upRatio (fun _ : L => 0) := by
  obtain ⟨i, j, hij, labels⟩ := twoLabels hc
  have hnum : 0 < Nat.card (Up (fun _ : L => 0)) := by
    refine Finite.card_pos_iff.mpr ⟨⟨⊤, i, j, hij, ?_⟩⟩
    intro v
    have hdegree : zdeg (⊤ : SimpleGraph L) v = 1 := by
      have h := completeDegree hc v
      unfold vertexDegree at h
      simp_rw [← SimpleGraph.ncard_neighborSet] at h
      change (↑((⊤ : SimpleGraph L).neighborSet v).ncard : ℤ) = 1
      exact_mod_cast h
    rw [hdegree]
    rcases labels v with rfl | rfl
    · simp [mark, hij]
    · simp [mark, Ne.symm hij]
  rw [upRatio_eq]
  change 0 < (Nat.card (Up (fun _ : L => 0)) : ℝ) / _
  exact div_pos (by exact_mod_cast hnum)
    (by exact_mod_cast (realizationCount_pos_iff _).2 zeroVectorGraphic)

private theorem oversizedUpRatioZero :
    upRatio (fun _ : Two.{u} => Fintype.card Two.{u}) = 0 := by
  have countZero : realizationCount (fun _ : Two.{u} => Fintype.card Two.{u}) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨G⟩ := (realizationCount_pos_iff _).1 h
    have hlt := vertexDegree_lt_card G.val leftLabel
    rw [G.property] at hlt
    exact Nat.lt_irrefl _ hlt
  rw [upRatio_eq, countZero, Nat.cast_zero, div_zero]

def upwardActual : Realization ratioSignature.{u} :=
  realize ratioSignature (fun _ p d => @upRatio p.1 p.2.1 p.2.2 d) (fun e => nomatch e)

private def upwardRejected : Realization ratioSignature.{u} :=
  realize ratioSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev upwardArena : Arena where
  signature := ratioSignature.{u}
  Law R := ∀ {L : Type u} [f : Fintype L] [e : DecidableEq L] (d : L → ℕ),
    R.readout () ⟨L, f, e⟩ d = (Nat.card (Up (fun v => (d v : ℤ))) : ℝ) / realizationCount d

private theorem upwardRejectedFails : ¬ upwardArena.{u}.Law upwardRejected.{u} := by
  intro h
  let d : ULift.{u} (Fin 0) → ℕ := fun _ => 0
  have bad := h d
  change (1 : ℝ) = (Nat.card (Up (fun v => (d v : ℤ))) : ℝ) / realizationCount d at bad
  rw [emptySignedCount, Nat.cast_zero, zero_div] at bad
  exact one_ne_zero bad

def upwardFamily : Registration upwardArena.{u} (type_of% @upRatio_eq.{u}) where
  actual := upwardActual
  bridge := Iff.rfl
  variation := ⟨@upRatio_eq.{u}, upwardRejected, upwardRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    upwardArena.Law upwardActual upwardRejected upwardRejectedFails
  dependence := by
    intro role
    refine ⟨⟨Two.{u}, inferInstance, inferInstance⟩, fun _ => 0,
      fun _ => Fintype.card Two.{u}, ?_⟩
    change upRatio (fun _ : Two.{u} => 0) ≠ upRatio (fun _ : Two.{u} => Fintype.card Two.{u})
    rw [oversizedUpRatioZero]
    exact ne_of_gt (zeroVectorUpRatioPositive (by simp [Two]))

def downwardActual : Realization ratioSignature.{u} :=
  realize ratioSignature (fun _ p d => @downRatio p.1 p.2.1 p.2.2 d) (fun e => nomatch e)

private def downwardRejected : Realization ratioSignature.{u} :=
  realize ratioSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev appendixArena : Arena where
  signature := ratioSignature.{u}
  Law R := ∀ {L : Type u} [f : Fintype L] [e : DecidableEq L] (d : L → ℕ)
    (_ : Graphic d), PStablePaddingScale.AppendixBounds (Fintype.card L : ℝ)
      (upRatio d) (R.readout () ⟨L, f, e⟩ d) (mixedRatio d)

private theorem appendixRejectedFails : ¬ appendixArena.{u}.Law downwardRejected.{u} := by
  intro h
  let d : ULift.{u} Unit → ℕ := fun _ => 0
  have bad := (h d zeroVectorGraphic).down_nonneg
  change (0 : ℝ) ≤ -1 at bad
  norm_num at bad

def appendixFamily : Registration appendixArena.{u} (type_of% @appendixBounds.{u}) where
  actual := downwardActual
  bridge := Iff.rfl
  variation := ⟨@appendixBounds.{u}, downwardRejected, appendixRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    appendixArena.Law downwardActual downwardRejected appendixRejectedFails
  dependence := by
    intro role
    refine ⟨⟨Two.{u}, inferInstance, inferInstance⟩, fun _ => 0, fun _ => 1, ?_⟩
    change downRatio (fun _ : Two.{u} => 0) ≠ downRatio (fun _ : Two.{u} => 1)
    rw [zeroVectorDownRatio]
    exact ne_of_lt (oneVectorDownRatioPositive (by simp [Two]))

abbrev normalizedArena : Arena where
  signature := ratioSignature.{u}
  Law R := ∀ {L : Type u} [f : Fintype L] [e : DecidableEq L] (d : L → ℕ)
    (_ : Graphic d) (_ : 1 ≤ Fintype.card L),
    upRatio d ≤ (Fintype.card L : ℝ)^6 * (2 * R.readout () ⟨L, f, e⟩ d + 1) ∧
    downRatio d ≤ (Fintype.card L : ℝ)^6 * (2 * upRatio d + 1)

private theorem normalizedRejectedFails : ¬ normalizedArena.{u}.Law downwardRejected.{u} := by
  intro h
  let d : ULift.{u} Unit → ℕ := fun _ => 0
  have hn : Fintype.card (ULift.{u} Unit) = 1 := by simp
  have bad := (h d zeroVectorGraphic (by rw [hn])).1
  change upRatio d ≤ (Fintype.card (ULift.{u} Unit) : ℝ)^6 * (2 * (-1) + 1) at bad
  rw [hn] at bad
  norm_num at bad
  linarith [(appendixBounds d zeroVectorGraphic).up_nonneg]

def normalizedFamily : Registration normalizedArena.{u} (type_of% @normalized_comparison.{u}) where
  actual := downwardActual
  bridge := Iff.rfl
  variation := ⟨@normalized_comparison.{u}, downwardRejected, normalizedRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    normalizedArena.Law downwardActual downwardRejected normalizedRejectedFails
  dependence := appendixFamily.dependence

def upwardRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@upRatio_eq.{u}) (Realization ratioSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "upRatio_eq")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.upwardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨upwardArena.{u}⟩
  objectArena := .source ⟨upwardArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source upwardArena.{u} ⟨upwardFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ratioSignature.{u}
    (fun _ p d => @upRatio p.1 p.2.1 p.2.2 d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def appendixRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@appendixBounds.{u}) (Realization ratioSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "appendixBounds")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.appendixFamily
  realizationSource := none
  generated := false
  arena := .source ⟨appendixArena.{u}⟩
  objectArena := .source ⟨appendixArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source appendixArena.{u} ⟨appendixFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ratioSignature.{u}
    (fun _ p d => @downRatio p.1 p.2.1 p.2.2 d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def normalizedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalized_comparison.{u}) (Realization ratioSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Appendix "normalized_comparison")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Appendix.normalizedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨normalizedArena.{u}⟩
  objectArena := .source ⟨normalizedArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normalizedArena.{u} ⟨normalizedFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ratioSignature.{u}
    (fun _ p d => @downRatio p.1 p.2.1 p.2.2 d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Appendix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.PStability.Appendix
