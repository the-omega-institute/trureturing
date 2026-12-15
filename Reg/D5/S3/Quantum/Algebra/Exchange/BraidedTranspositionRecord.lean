import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Field.Rat

/-! Source-bound registrations. Each public theorem is reconstructed from one observed
operation of the braided exchange algebra, with the abstracted operand as the state. The
rejected readouts are refuted in `ULift ℚ` at `s = t = 1`. There all three relations and
the antisymmetry hold, `P = B/3 = 1`, and all axes and the chirality vanish. -/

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

/-- Ring, the inverse of three and both exchanges, in binder order. -/
abbrev PairParams := Σ A : Type u, Σ i : Ring A, Σ _ : @InvThree A i, Σ _ : A, A

/-- Ring, the inverses of two and three and the first exchange, in binder order. -/
abbrev RecordParams := Σ A : Type u, Σ i : Ring A, Σ _ : @InvTwo A i, Σ _ : @InvThree A i, A

abbrev pairSig := signature PairParams.{u} (fun p => p.1) (fun p => p.1)
abbrev recordSig := signature RecordParams.{u} (fun p => p.1) (fun p => p.1)

/-- Adding a state to the sum of the first two axes. -/
def axesObs (A : Type u) [Ring A] [Invertible (3 : A)] (s t x : A) : A :=
  axisX s t + axisY s t + x

/-- The symmetrizer of `s` with a state in the second slot. -/
def antiObs (A : Type u) [Ring A] [Invertible (3 : A)] (s x : A) : A := sym s x

/-- Left multiplication by the symmetrizer. -/
def symObs (A : Type u) [Ring A] [Invertible (3 : A)] (s t x : A) : A := sym s t * x

/-- The complement `1 - x`. -/
def complObs (A : Type u) [Ring A] (x : A) : A := 1 - x

/-- Adding a state to `k x`. -/
def chirObs (A : Type u) [Ring A] [Invertible (3 : A)] (s t x : A) : A :=
  chir s t * axisX s t + x

/-- The negation `-x`. -/
def negObs (A : Type u) [Ring A] (x : A) : A := -x

/-- The constant readout `c`. -/
def constOf (A : Type u) [Ring A] (c : ℕ) (_ : A) : A := c

def axesActual : Realization pairSig.{u} := realize pairSig
  (fun _ p x => @axesObs p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 x) (fun e => nomatch e)
def antiActual : Realization pairSig.{u} := realize pairSig
  (fun _ p x => @antiObs p.1 p.2.1 p.2.2.1 p.2.2.2.1 x) (fun e => nomatch e)
def symActual : Realization pairSig.{u} := realize pairSig
  (fun _ p x => @symObs p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 x) (fun e => nomatch e)
def complActual : Realization pairSig.{u} := realize pairSig
  (fun _ p x => @complObs p.1 p.2.1 x) (fun e => nomatch e)
def chirActual : Realization pairSig.{u} := realize pairSig
  (fun _ p x => @chirObs p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 x) (fun e => nomatch e)
def negActual : Realization pairSig.{u} := realize pairSig
  (fun _ p x => @negObs p.1 p.2.1 x) (fun e => nomatch e)
def recordActual : Realization recordSig.{u} := realize recordSig
  (fun _ p x => @pinch p.1 p.2.1 p.2.2.1 p.2.2.2.2 x) (fun e => nomatch e)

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

private theorem probe_pair : IsBraidedPair (1 : Q.{u}) 1 :=
  ⟨mul_one 1, mul_one 1, rfl⟩

private theorem probe_sym : @sym Q.{u} _ invThreeQ 1 1 = 1 := by
  unfold sym
  rw [show (1 + 1 + 1 * 1 * 1 : Q.{u}) = 3 by norm_num]
  exact invOf_mul_self (3 : Q.{u})

private theorem probe_symB : @symB Q.{u} _ invThreeQ 1 1 = 1 := by
  unfold symB
  rw [show (1 + 1 * 1 + 1 * 1 : Q.{u}) = 3 by norm_num]
  exact invOf_mul_self (3 : Q.{u})

private theorem probe_axisX : @axisX Q.{u} _ invThreeQ 1 1 = 0 := by
  unfold axisX
  rw [probe_sym, sub_self]

private theorem probe_axisY : @axisY Q.{u} _ invThreeQ 1 1 = 0 := by
  unfold axisY
  rw [probe_sym, sub_self]

private theorem probe_chir : @chir Q.{u} _ invThreeQ 1 1 = 0 := by
  unfold chir
  rw [probe_axisX, probe_axisY, mul_zero, sub_self]

private theorem probe_one_ne_zero : (1 : Q.{u}) ≠ 0 := by
  simp

private abbrev probeParams : PairParams.{u} := ⟨Q.{u}, inferInstance, invThreeQ, 1, 1⟩

/-! ### Sum of the axes -/

abbrev axesArena : Arena where
  signature := pairSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] [inst_1 : Invertible (3 : A)] (s t : A),
    r.readout () ⟨A, inst, inst_1, s, t⟩ (axisZ s t) = 0

private theorem axes_stuck : ¬ axesArena.{u}.Law (pairStuck 1) := by
  intro law
  have h := @law Q.{u} _ invThreeQ 1 1
  change ((1 : ℕ) : Q.{u}) = 0 at h
  exact probe_one_ne_zero (by exact_mod_cast h)

def axesRegistration : Registration axesArena.{u} (type_of% (@axes_sum.{u})) where
  actual := axesActual
  bridge := Iff.rfl
  variation := ⟨@axes_sum.{u}, pairStuck 1, axes_stuck⟩
  sensitivity := sensitivity _ axesActual (pairStuck 1) axes_stuck
  dependence := by
    intro _
    refine ⟨probeParams, 0, 1, ?_⟩
    intro h
    exact zero_ne_one (add_left_cancel h)

def axes_sum_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@axes_sum.{u}) (Realization pairSig.{u}) Type Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.axes_sum.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.axesRegistration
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
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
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
  Law r := ∀ {A : Type u} [inst : Ring A] [inst_1 : Invertible (2 : A)]
    [inst_2 : Invertible (3 : A)] {s : A} (t : A), s * s = 1 →
      r.readout () ⟨A, inst, inst_1, inst_2, s⟩ (axisX s t) = axisX s t ∧
      pinch s (axisY s t) = -(⅟(2 : A) * axisX s t) ∧
      pinch s (axisZ s t) = -(⅟(2 : A) * axisX s t) ∧
      pinch s (chir s t) = 0 ∧
      pinch s (sym s t) = sym s t

private theorem record_stuck : ¬ recordArena.{u}.Law (recordStuck 1) := by
  intro law
  have h := (@law Q.{u} _ invTwoQ invThreeQ 1 1 (mul_one 1)).1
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
    refine ⟨⟨Q.{u}, inferInstance, invTwoQ, invThreeQ, 1⟩, 0, 1, ?_⟩
    change @pinch Q.{u} _ invTwoQ 1 0 ≠ @pinch Q.{u} _ invTwoQ 1 1
    rw [probe_pinch, probe_pinch]
    exact zero_ne_one

def pinch_relations_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@pinch_relations.{u}) (Realization recordSig.{u}) Type Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.pinch_relations.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.recordRegistration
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
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Antisymmetry test -/

abbrev antiArena : Arena where
  signature := pairSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] [inst_1 : Invertible (3 : A)] (s t : A),
    symB s t = r.readout () ⟨A, inst, inst_1, s, t⟩ t ↔
      1 + s * t + t * s = s + t + s * t * s

private theorem anti_stuck : ¬ antiArena.{u}.Law (pairStuck 0) := by
  intro law
  have h := (@law Q.{u} _ invThreeQ 1 1).2 (by noncomm_ring)
  change _ = ((0 : ℕ) : Q.{u}) at h
  rw [probe_symB, Nat.cast_zero] at h
  exact probe_one_ne_zero h

def antiRegistration : Registration antiArena.{u} (type_of% (@symB_eq_sym_iff.{u})) where
  actual := antiActual
  bridge := Iff.rfl
  variation := ⟨@symB_eq_sym_iff.{u}, pairStuck 0, anti_stuck⟩
  sensitivity := sensitivity _ antiActual (pairStuck 0) anti_stuck
  dependence := by
    intro _
    refine ⟨probeParams, 0, 1, ?_⟩
    change @sym Q.{u} _ invThreeQ 1 0 ≠ @sym Q.{u} _ invThreeQ 1 1
    rw [probe_sym]
    unfold sym
    rw [show (1 + 0 + 1 * 0 * 1 : Q.{u}) = 1 by norm_num, mul_one]
    intro h
    have h3 := invOf_mul_self (3 : Q.{u})
    rw [h, one_mul] at h3
    have e : (3 : Q.{u}) = 1 + ((2 : ℕ) : Q.{u}) := by push_cast; norm_num
    rw [e] at h3
    exact q_ne.{u} 2 (by norm_num) (add_eq_left.mp h3)

def symB_eq_sym_iff_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@symB_eq_sym_iff.{u}) (Realization pairSig.{u}) Type Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.symB_eq_sym_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.antiRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨antiArena.{u}⟩
  objectArena := .source ⟨antiArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source antiArena.{u} ⟨antiRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSig.{u} antiActual.readout antiActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Absorption by the first exchange -/

abbrev symSArena : Arena where
  signature := pairSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] [inst_1 : Invertible (3 : A)] {s t : A},
    s * s = 1 →
      r.readout () ⟨A, inst, inst_1, s, t⟩ s = symB s t ∧ s * sym s t = symB s t

private theorem symS_stuck : ¬ symSArena.{u}.Law (pairStuck 0) := by
  intro law
  have h := (@law Q.{u} _ invThreeQ 1 1 (mul_one 1)).1
  change ((0 : ℕ) : Q.{u}) = _ at h
  rw [probe_symB, Nat.cast_zero] at h
  exact probe_one_ne_zero h.symm

def symSRegistration : Registration symSArena.{u} (type_of% (@sym_mul_s.{u})) where
  actual := symActual
  bridge := Iff.rfl
  variation := ⟨@sym_mul_s.{u}, pairStuck 0, symS_stuck⟩
  sensitivity := sensitivity _ symActual (pairStuck 0) symS_stuck
  dependence := by
    intro _
    refine ⟨probeParams, 0, 1, ?_⟩
    change @sym Q.{u} _ invThreeQ 1 1 * 0 ≠ @sym Q.{u} _ invThreeQ 1 1 * 1
    rw [probe_sym, mul_zero, mul_one]
    exact probe_one_ne_zero.symm

def sym_mul_s_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@sym_mul_s.{u}) (Realization pairSig.{u}) Type Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.sym_mul_s.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.symSRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨symSArena.{u}⟩
  objectArena := .source ⟨symSArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source symSArena.{u} ⟨symSRegistration.{u}⟩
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
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Absorption by the second exchange -/

abbrev symTArena : Arena where
  signature := pairSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] [inst_1 : Invertible (3 : A)] {s t : A},
    t * t = 1 → s * t * s = t * s * t →
      r.readout () ⟨A, inst, inst_1, s, t⟩ t = symB s t ∧ t * sym s t = symB s t

private theorem symT_stuck : ¬ symTArena.{u}.Law (pairStuck 0) := by
  intro law
  have h := (@law Q.{u} _ invThreeQ 1 1 (mul_one 1) rfl).1
  change ((0 : ℕ) : Q.{u}) = _ at h
  rw [probe_symB, Nat.cast_zero] at h
  exact probe_one_ne_zero h.symm

def symTRegistration : Registration symTArena.{u} (type_of% (@sym_mul_t.{u})) where
  actual := symActual
  bridge := Iff.rfl
  variation := ⟨@sym_mul_t.{u}, pairStuck 0, symT_stuck⟩
  sensitivity := sensitivity _ symActual (pairStuck 0) symT_stuck
  dependence := by
    intro _
    refine ⟨probeParams, 0, 1, ?_⟩
    change @sym Q.{u} _ invThreeQ 1 1 * 0 ≠ @sym Q.{u} _ invThreeQ 1 1 * 1
    rw [probe_sym, mul_zero, mul_one]
    exact probe_one_ne_zero.symm

def sym_mul_t_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@sym_mul_t.{u}) (Realization pairSig.{u}) Type Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.sym_mul_t.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.symTRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨symTArena.{u}⟩
  objectArena := .source ⟨symTArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source symTArena.{u} ⟨symTRegistration.{u}⟩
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
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Absorption by the third exchange and idempotence -/

abbrev symRArena : Arena where
  signature := pairSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] [inst_1 : Invertible (3 : A)] {s t : A},
    IsBraidedPair s t →
      r.readout () ⟨A, inst, inst_1, s, t⟩ (s * t * s) = symB s t ∧
        s * t * s * sym s t = symB s t ∧ sym s t * sym s t = symB s t

private theorem symR_stuck : ¬ symRArena.{u}.Law (pairStuck 0) := by
  intro law
  have h := (@law Q.{u} _ invThreeQ 1 1 probe_pair).1
  change ((0 : ℕ) : Q.{u}) = _ at h
  rw [probe_symB, Nat.cast_zero] at h
  exact probe_one_ne_zero h.symm

def symRRegistration : Registration symRArena.{u} (type_of% (@sym_mul_braided.{u})) where
  actual := symActual
  bridge := Iff.rfl
  variation := ⟨@sym_mul_braided.{u}, pairStuck 0, symR_stuck⟩
  sensitivity := sensitivity _ symActual (pairStuck 0) symR_stuck
  dependence := by
    intro _
    refine ⟨probeParams, 0, 1, ?_⟩
    change @sym Q.{u} _ invThreeQ 1 1 * 0 ≠ @sym Q.{u} _ invThreeQ 1 1 * 1
    rw [probe_sym, mul_zero, mul_one]
    exact probe_one_ne_zero.symm

def sym_mul_braided_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@sym_mul_braided.{u}) (Realization pairSig.{u}) Type Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.sym_mul_braided.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.symRRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨symRArena.{u}⟩
  objectArena := .source ⟨symRArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source symRArena.{u} ⟨symRRegistration.{u}⟩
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
    coordinates := #[0, 3, 4]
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

abbrev complArena : Arena where
  signature := pairSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] [inst_1 : Invertible (3 : A)] {s t : A},
    IsBraidedPair s t →
      axisX s t * axisX s t = r.readout () ⟨A, inst, inst_1, s, t⟩ (symB s t) ∧
      axisY s t * axisY s t = 1 - symB s t ∧
      axisZ s t * axisZ s t = 1 - symB s t ∧
      axisX s t * axisY s t + axisY s t * axisX s t = -(1 - symB s t) ∧
      axisY s t * axisZ s t + axisZ s t * axisY s t = -(1 - symB s t) ∧
      axisZ s t * axisX s t + axisX s t * axisZ s t = -(1 - symB s t)

private theorem compl_stuck : ¬ complArena.{u}.Law (pairStuck 1) := by
  intro law
  have h := (@law Q.{u} _ invThreeQ 1 1 probe_pair).1
  change _ = ((1 : ℕ) : Q.{u}) at h
  rw [probe_axisX, mul_zero, Nat.cast_one] at h
  exact probe_one_ne_zero h.symm

def complRegistration : Registration complArena.{u} (type_of% (@axes_mul.{u})) where
  actual := complActual
  bridge := Iff.rfl
  variation := ⟨@axes_mul.{u}, pairStuck 1, compl_stuck⟩
  sensitivity := sensitivity _ complActual (pairStuck 1) compl_stuck
  dependence := by
    intro _
    refine ⟨probeParams, 0, 1, ?_⟩
    change (1 : Q.{u}) - 0 ≠ 1 - 1
    rw [sub_zero, sub_self]
    exact probe_one_ne_zero

def axes_mul_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@axes_mul.{u}) (Realization pairSig.{u}) Type Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.axes_mul.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.complRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨complArena.{u}⟩
  objectArena := .source ⟨complArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source complArena.{u} ⟨complRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSig.{u} complActual.readout complActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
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
  Law r := ∀ {A : Type u} [inst : Ring A] [inst_1 : Invertible (3 : A)] {s t : A},
    s * t * s = t * s * t → s * s = 1 ∨ t * t = 1 →
      chir s t = s * t - t * s ∧
      r.readout () ⟨A, inst, inst_1, s, t⟩ (axisX s t * chir s t) = 0 ∧
      chir s t * axisY s t + axisY s t * chir s t = 0 ∧
      chir s t * axisZ s t + axisZ s t * chir s t = 0

private theorem chir_stuck : ¬ chirArena.{u}.Law (pairStuck 1) := by
  intro law
  have h := (@law Q.{u} _ invThreeQ 1 1 rfl (Or.inl (mul_one 1))).2.1
  change ((1 : ℕ) : Q.{u}) = 0 at h
  exact probe_one_ne_zero (by exact_mod_cast h)

def chirRegistration : Registration chirArena.{u} (type_of% (@chir_relations.{u})) where
  actual := chirActual
  bridge := Iff.rfl
  variation := ⟨@chir_relations.{u}, pairStuck 1, chir_stuck⟩
  sensitivity := sensitivity _ chirActual (pairStuck 1) chir_stuck
  dependence := by
    intro _
    refine ⟨probeParams, 0, 1, ?_⟩
    intro h
    exact zero_ne_one (add_left_cancel h)

def chir_relations_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@chir_relations.{u}) (Realization pairSig.{u}) Type Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.chir_relations.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.chirRegistration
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
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### Square of the chirality -/

abbrev negArena : Arena where
  signature := pairSig.{u}
  Law r := ∀ {A : Type u} [inst : Ring A] [inst_1 : Invertible (3 : A)] {s t : A},
    IsBraidedPair s t →
      chir s t * chir s t = r.readout () ⟨A, inst, inst_1, s, t⟩ (3 * (1 - symB s t))

private theorem neg_stuck : ¬ negArena.{u}.Law (pairStuck 1) := by
  intro law
  have h := @law Q.{u} _ invThreeQ 1 1 probe_pair
  change _ = ((1 : ℕ) : Q.{u}) at h
  rw [probe_chir, mul_zero, Nat.cast_one] at h
  exact probe_one_ne_zero h.symm

def negRegistration : Registration negArena.{u} (type_of% (@chir_mul_self.{u})) where
  actual := negActual
  bridge := Iff.rfl
  variation := ⟨@chir_mul_self.{u}, pairStuck 1, neg_stuck⟩
  sensitivity := sensitivity _ negActual (pairStuck 1) neg_stuck
  dependence := by
    intro _
    refine ⟨probeParams, 0, 1, ?_⟩
    change -(0 : Q.{u}) ≠ -1
    rw [neg_zero]
    exact fun h => probe_one_ne_zero (neg_eq_zero.mp h.symm)

def chir_mul_self_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@chir_mul_self.{u}) (Realization pairSig.{u}) Type Unit where
  unitName :=
    `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.chir_mul_self.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord.negRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨negArena.{u}⟩
  objectArena := .source ⟨negArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source negArena.{u} ⟨negRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSig.{u} negActual.readout negActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end

end Reg.D5.S3.Quantum.Algebra.Exchange.BraidedTranspositionRecord
