import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Field.Rat

/-! Source-bound registrations. Each public theorem is reconstructed from one observed
operation of the braided exchange algebra, with the abstracted operand as the state. The
rejected readouts are refuted in `ULift ℚ` at `s = t = 1`, where `P = 1` and all axes vanish. -/

namespace Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord

open LeanInformationAudit
open _root_.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)

noncomputable section
universe u

/-- `Invertible (2 : A)` for an explicitly supplied ring structure. -/
abbrev InvTwo (A : Type u) [Ring A] : Type u := Invertible (2 : A)

/-- `Invertible (3 : A)` for an explicitly supplied ring structure. -/
abbrev InvThree (A : Type u) [Ring A] : Type u := Invertible (3 : A)

/-- Ring, both exchanges and the inverse of three. -/
abbrev PairParams := Σ A : Type u, Σ i : Ring A, Σ _ : A, Σ _ : A, @InvThree A i

/-- Ring, the first exchange and the inverses of two and three. -/
abbrev RecordParams := Σ A : Type u, Σ i : Ring A, Σ _ : A, Σ _ : @InvTwo A i, @InvThree A i

abbrev pairSig := signature PairParams.{u} (fun p => p.1) (fun p => p.1)
abbrev recordSig := signature RecordParams.{u} (fun p => p.1) (fun p => p.1)

/-- Left multiplication by the symmetrizer. -/
def symObs (A : Type u) [Ring A] [Invertible (3 : A)] (s t x : A) : A := sym s t * x

/-- Adding a state to the sum of the first two axes. -/
def axesObs (A : Type u) [Ring A] [Invertible (3 : A)] (s t x : A) : A :=
  axisX s t + axisY s t + x

/-- Adding a state to `k x`. -/
def chirObs (A : Type u) [Ring A] [Invertible (3 : A)] (s t x : A) : A :=
  chir s t * axisX s t + x

/-- The constant readout `c`. -/
def constOf (A : Type u) [Ring A] (c : ℕ) (_ : A) : A := c

def symActual : Realization pairSig.{u} := realize pairSig
  (fun _ p x => @symObs p.1 p.2.1 p.2.2.2.2 p.2.2.1 p.2.2.2.1 x) (fun e => nomatch e)
def axesActual : Realization pairSig.{u} := realize pairSig
  (fun _ p x => @axesObs p.1 p.2.1 p.2.2.2.2 p.2.2.1 p.2.2.2.1 x) (fun e => nomatch e)
def chirActual : Realization pairSig.{u} := realize pairSig
  (fun _ p x => @chirObs p.1 p.2.1 p.2.2.2.2 p.2.2.1 p.2.2.2.1 x) (fun e => nomatch e)
def recordActual : Realization recordSig.{u} := realize recordSig
  (fun _ p x => @pinch p.1 p.2.1 p.2.2.2.1 p.2.2.1 x) (fun e => nomatch e)

def pairStuck (c : ℕ) : Realization pairSig.{u} := realize pairSig
  (fun _ p x => @constOf p.1 p.2.1 c x) (fun e => nomatch e)
def recordStuck (c : ℕ) : Realization recordSig.{u} := realize recordSig
  (fun _ p x => @constOf p.1 p.2.1 c x) (fun e => nomatch e)

/-! ### The probe -/

private abbrev Q := ULift.{u} ℚ

private theorem q_ne (n : ℕ) (hn : n ≠ 0) : ((n : ℕ) : Q.{u}) ≠ 0 := by
  intro h
  have h' : ((n : ℕ) : ℚ) = 0 := congrArg ULift.down h
  exact hn (by exact_mod_cast h')

private instance invThreeQ : Invertible (3 : Q.{u}) :=
  invertibleOfNonzero (by exact_mod_cast q_ne 3 (by norm_num))
private instance invTwoQ : Invertible (2 : Q.{u}) :=
  invertibleOfNonzero (by exact_mod_cast q_ne 2 (by norm_num))

private theorem probe_pair : IsSymmetricPair (1 : Q.{u}) 1 :=
  ⟨mul_one 1, mul_one 1, rfl, by noncomm_ring⟩

private theorem probe_sym : @sym Q.{u} _ invThreeQ 1 1 = 1 := by
  unfold sym
  rw [show (1 + 1 + 1 * 1 * 1 : Q.{u}) = 3 by norm_num]
  exact invOf_mul_self (3 : Q.{u})

private theorem probe_axisX : @axisX Q.{u} _ invThreeQ 1 1 = 0 := by
  unfold axisX
  rw [probe_sym, sub_self]

private theorem probe_one_ne_zero : (1 : Q.{u}) ≠ 0 := by
  have := q_ne.{u} 1 one_ne_zero
  simpa using this

/-! ### Absorbing symmetrizer -/

abbrev symArena : Arena where
  signature := pairSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] {s t : A}, IsSymmetricPair s t →
    ∀ [inst_1 : Invertible (3 : A)],
      r.readout () ⟨A, inst, s, t, inst_1⟩ (sym s t) = sym s t ∧
      sym s t * s = sym s t ∧ s * sym s t = sym s t ∧
      sym s t * t = sym s t ∧ t * sym s t = sym s t ∧
      sym s t * (s * t * s) = sym s t ∧ s * t * s * sym s t = sym s t

private theorem sym_stuck : ¬ symArena.{u}.Law (pairStuck 0) := by
  intro law
  have h := (@law Q.{u} _ 1 1 probe_pair invThreeQ).1
  change ((0 : ℕ) : Q.{u}) = _ at h
  rw [probe_sym, Nat.cast_zero] at h
  exact probe_one_ne_zero h.symm

def symRegistration : Registration symArena.{u} (type_of% (@sym_absorbing.{u})) where
  actual := symActual
  bridge := Iff.rfl
  variation := ⟨@sym_absorbing.{u}, pairStuck 0, sym_stuck⟩
  sensitivity := sensitivity _ symActual (pairStuck 0) sym_stuck
  dependence := by
    intro _
    refine ⟨⟨Q.{u}, inferInstance, 1, 1, invThreeQ⟩, 0, 1, ?_⟩
    change @sym Q.{u} _ invThreeQ 1 1 * 0 ≠ @sym Q.{u} _ invThreeQ 1 1 * 1
    rw [probe_sym, mul_zero, mul_one]
    exact probe_one_ne_zero.symm

def sym_absorbing_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@sym_absorbing.{u}) (Realization pairSig.{u}) Type Unit where
  unitName := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.sym_absorbing.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.symRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨symArena.{u}⟩
  objectArena := .source ⟨symArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source symArena.{u} ⟨symRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSig.{u} symActual.readout symActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Three axes -/

abbrev axesArena : Arena where
  signature := pairSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] {s t : A}, IsSymmetricPair s t →
    ∀ [inst_1 : Invertible (3 : A)],
      r.readout () ⟨A, inst, s, t, inst_1⟩ (axisZ s t) = 0 ∧
      axisX s t * axisX s t = 1 - sym s t ∧
      axisY s t * axisY s t = 1 - sym s t ∧
      axisZ s t * axisZ s t = 1 - sym s t ∧
      axisX s t * axisY s t + axisY s t * axisX s t = -(1 - sym s t) ∧
      axisY s t * axisZ s t + axisZ s t * axisY s t = -(1 - sym s t) ∧
      axisZ s t * axisX s t + axisX s t * axisZ s t = -(1 - sym s t)

private theorem axes_stuck : ¬ axesArena.{u}.Law (pairStuck 1) := by
  intro law
  have h := (@law Q.{u} _ 1 1 probe_pair invThreeQ).1
  change ((1 : ℕ) : Q.{u}) = 0 at h
  exact probe_one_ne_zero (by exact_mod_cast h)

def axesRegistration : Registration axesArena.{u} (type_of% (@axes_relations.{u})) where
  actual := axesActual
  bridge := Iff.rfl
  variation := ⟨@axes_relations.{u}, pairStuck 1, axes_stuck⟩
  sensitivity := sensitivity _ axesActual (pairStuck 1) axes_stuck
  dependence := by
    intro _
    refine ⟨⟨Q.{u}, inferInstance, 1, 1, invThreeQ⟩, 0, 1, ?_⟩
    intro h
    exact zero_ne_one (add_left_cancel h)

def axes_relations_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@axes_relations.{u}) (Realization pairSig.{u}) Type Unit where
  unitName := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.axes_relations.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.axesRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨axesArena.{u}⟩
  objectArena := .source ⟨axesArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source axesArena.{u} ⟨axesRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSig.{u} axesActual.readout axesActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Chirality -/

abbrev chirArena : Arena where
  signature := pairSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] {s t : A}, IsSymmetricPair s t →
    ∀ [inst_1 : Invertible (3 : A)],
      chir s t = s * t - t * s ∧
      chir s t * chir s t = -(3 * (1 - sym s t)) ∧
      r.readout () ⟨A, inst, s, t, inst_1⟩ (axisX s t * chir s t) = 0 ∧
      chir s t * axisY s t + axisY s t * chir s t = 0 ∧
      chir s t * axisZ s t + axisZ s t * chir s t = 0

private theorem chir_stuck : ¬ chirArena.{u}.Law (pairStuck 1) := by
  intro law
  have h := (@law Q.{u} _ 1 1 probe_pair invThreeQ).2.2.1
  change ((1 : ℕ) : Q.{u}) = 0 at h
  exact probe_one_ne_zero (by exact_mod_cast h)

def chirRegistration : Registration chirArena.{u} (type_of% (@chir_relations.{u})) where
  actual := chirActual
  bridge := Iff.rfl
  variation := ⟨@chir_relations.{u}, pairStuck 1, chir_stuck⟩
  sensitivity := sensitivity _ chirActual (pairStuck 1) chir_stuck
  dependence := by
    intro _
    refine ⟨⟨Q.{u}, inferInstance, 1, 1, invThreeQ⟩, 0, 1, ?_⟩
    intro h
    exact zero_ne_one (add_left_cancel h)

def chir_relations_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@chir_relations.{u}) (Realization pairSig.{u}) Type Unit where
  unitName := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.chir_relations.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.chirRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨chirArena.{u}⟩
  objectArena := .source ⟨chirArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chirArena.{u} ⟨chirRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSig.{u} chirActual.readout chirActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Pair record -/

abbrev recordArena : Arena where
  signature := recordSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] {s t : A}, IsSymmetricPair s t →
    ∀ [inst_1 : Invertible (2 : A)] [inst_2 : Invertible (3 : A)],
      r.readout () ⟨A, inst, s, inst_1, inst_2⟩ (axisX s t) = axisX s t ∧
      pinch s (axisY s t) = -(⅟(2 : A) * axisX s t) ∧
      pinch s (axisZ s t) = -(⅟(2 : A) * axisX s t) ∧
      pinch s (chir s t) = 0 ∧
      pinch s (sym s t) = sym s t

private theorem record_stuck : ¬ recordArena.{u}.Law (recordStuck 1) := by
  intro law
  have h := (@law Q.{u} _ 1 1 probe_pair invTwoQ invThreeQ).1
  change ((1 : ℕ) : Q.{u}) = _ at h
  rw [probe_axisX] at h
  exact probe_one_ne_zero (by exact_mod_cast h)

private theorem probe_pinch (x : Q.{u}) : @pinch Q.{u} _ invTwoQ 1 x = x := by
  have h2 : (⅟(2 : Q.{u}) * (1 + 1) : Q.{u}) = 1 := by
    rw [one_add_one_eq_two]; exact invOf_mul_self (2 : Q.{u})
  unfold pinch
  rw [h2, sub_self, mul_zero, zero_mul, mul_zero, add_zero, one_mul, mul_one]

def recordRegistration : Registration recordArena.{u} (type_of% (@pinch_relations.{u})) where
  actual := recordActual
  bridge := Iff.rfl
  variation := ⟨@pinch_relations.{u}, recordStuck 1, record_stuck⟩
  sensitivity := sensitivity _ recordActual (recordStuck 1) record_stuck
  dependence := by
    intro _
    refine ⟨⟨Q.{u}, inferInstance, 1, invTwoQ, invThreeQ⟩, 0, 1, ?_⟩
    change @pinch Q.{u} _ invTwoQ 1 0 ≠ @pinch Q.{u} _ invTwoQ 1 1
    rw [probe_pinch, probe_pinch]
    exact zero_ne_one

def pinch_relations_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@pinch_relations.{u}) (Realization recordSig.{u}) Type Unit where
  unitName := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.pinch_relations.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.recordRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨recordArena.{u}⟩
  objectArena := .source ⟨recordArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recordArena.{u} ⟨recordRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recordSig.{u} recordActual.readout recordActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
