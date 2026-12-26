import D5.S3.ObserverMemory.FeistelCells.Indistinguishability
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Group.ULift
import Reg.Support.UniverseSingleReadout

/-! Observations of the finite-word behaviour of a Feistel cell, of the codes of the ring cell and
of its gates along a code orbit. -/

namespace Reg.D5.S3.ObserverMemory.FeistelCells.Indistinguishability

open _root_.D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open _root_.D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality
open _root_.D5.S3.ObserverMemory.Algorithms.ControlledDistinguishingDepth
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u v

private abbrev Two := ULift.{u} (ZMod 2)

-- The two universes of the cell occur only together in the type of its parameters.
set_option linter.checkUnivs false in
/-- A Feistel cell: the group of public words, the private words, the group structure, the round
function and the private update. -/
private abbrev CellParams :=
  Σ V : Type u, Σ U : Type v, Σ _ : AddCommGroup V, Σ _ : U → V → V, U → U

/-- The cell with one public bit, no private information, zero round function. -/
private abbrev bitCell : CellParams.{u, v} :=
  ⟨Two.{u}, PUnit.{v + 1}, inferInstance, fun _ _ => 0, id⟩

/-! ### The behaviour of a state -/

private abbrev behaviourSignature := signature CellParams.{u, v} (fun p => p.1 × p.1 × p.2.1)
  (fun p => List p.1 → p.1 × p.1)

private def behaviourActual : Realization behaviourSignature.{u, v} :=
  realize behaviourSignature (fun _ p s => @controlledBehavior p.1 (p.1 × p.1 × p.2.1)
    (p.1 × p.1) (@tick p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (@output p.1 p.2.1) s)
    (fun e => nomatch e)

private def behaviourZero : Realization behaviourSignature.{u, v} :=
  realize behaviourSignature (fun _ p _ _ => letI := p.2.2.1; ((0 : p.1), (0 : p.1)))
    (fun e => nomatch e)

private abbrev behaviourArena : Arena where
  signature := behaviourSignature.{u, v}
  Law R := ∀ {V : Type u} {U : Type v} [inst : AddCommGroup V] (f : U → V → V) (r : U → U)
    (s s' : V × V × U),
    R.readout () ⟨V, U, inst, f, r⟩ s = controlledBehavior (tick f r) output s' ↔
      output s = output s' ∧ f s.2.2 s.2.1 = f s'.2.2 s'.2.1 ∧
        ∀ t : ℕ, 1 ≤ t → f (r^[t] s.2.2) = f (r^[t] s'.2.2)

private theorem behaviour_rejected : ¬ behaviourArena.{u, v}.Law behaviourZero := by
  intro h
  have h1 := congrFun ((h (V := Two.{u}) (U := PUnit.{v + 1}) (fun _ _ => 0) id
    (1, 0, PUnit.unit) (1, 0, PUnit.unit)).2 ⟨rfl, rfl, fun _ _ => rfl⟩) []
  change ((0 : Two.{u}), (0 : Two.{u})) = ((1 : Two.{u}), 0) at h1
  exact absurd (congrArg (fun x => x.1.down) h1) (by decide)

private theorem behaviour_dependence :
    ObservationalDependence behaviourSignature.{u, v} behaviourActual := by
  intro _
  refine ⟨bitCell, (0, 0, PUnit.unit), (1, 0, PUnit.unit), fun h => ?_⟩
  have h1 := congrFun h []
  change ((0 : Two.{u}), (0 : Two.{u})) = ((1 : Two.{u}), 0) at h1
  exact absurd (congrArg (fun x => x.1.down) h1) (by decide)

def behaviourSource :
    Registration behaviourArena.{u, v} (type_of% @controlledBehavior_eq_iff.{u, v}) where
  actual := behaviourActual
  bridge := Iff.rfl
  variation := ⟨controlledBehavior_eq_iff, behaviourZero, behaviour_rejected⟩
  sensitivity := sensitivity behaviourArena.Law behaviourActual behaviourZero behaviour_rejected
  dependence := behaviour_dependence

def behaviourAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@controlledBehavior_eq_iff.{u, v}) (Realization behaviourSignature.{u, v}) Unit Unit where
  unitName := .str ``controlledBehavior_eq_iff "audit"
  realizationName := ``behaviourSource
  realizationSource := none
  generated := false
  arena := .source ⟨behaviourArena⟩
  objectArena := .source ⟨behaviourArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source behaviourArena ⟨behaviourSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize behaviourSignature (fun _ p s => @controlledBehavior p.1
    (p.1 × p.1 × p.2.1) (p.1 × p.1) (@tick p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (@output p.1 p.2.1) s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.Indistinguishability
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The behaviour map of a readout -/

-- The two universes of the cell occur only together in the states of this observation.
set_option linter.checkUnivs false in
private abbrev behaviourMapSignature := signature CellParams.{u, v}
  (fun p => p.1 × p.1 × p.2.1 → p.1 × p.1) (fun p => p.1 × p.1 × p.2.1 → List p.1 → p.1 × p.1)

private def behaviourMapActual : Realization behaviourMapSignature.{u, v} :=
  realize behaviourMapSignature (fun _ p ρ => @controlledBehavior p.1 (p.1 × p.1 × p.2.1)
    (p.1 × p.1) (@tick p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ρ) (fun e => nomatch e)

private def behaviourMapZero : Realization behaviourMapSignature.{u, v} :=
  realize behaviourMapSignature (fun _ p _ _ _ => letI := p.2.2.1; ((0 : p.1), (0 : p.1)))
    (fun e => nomatch e)

-- The two universes of the cell occur only together in the states of this observation.
set_option linter.checkUnivs false in
private abbrev injectiveArena : Arena where
  signature := behaviourMapSignature.{u, v}
  Law R := ∀ {V : Type u} {U : Type v} [inst : AddCommGroup V] (f : U → V → V) (r : U → U)
    (_ : Function.Injective r),
    Function.Injective (R.readout () ⟨V, U, inst, f, r⟩ output) ↔
      Function.Injective fun (u : U) (t : ℕ) => f (r^[t] u)

private theorem injective_rejected : ¬ injectiveArena.{u, v}.Law behaviourMapZero := by
  intro h
  have h1 := (h (V := Two.{u}) (U := PUnit.{v + 1}) (fun _ _ => 0) id Function.injective_id).2
    (fun a b _ => Subsingleton.elim a b) (a₁ := (0, 0, PUnit.unit)) (a₂ := (1, 0, PUnit.unit))
    rfl
  exact absurd (congrArg (fun x => x.1.down) h1) (by decide)

private theorem behaviourMap_dependence :
    ObservationalDependence behaviourMapSignature.{u, v} behaviourMapActual := by
  intro _
  refine ⟨bitCell, output, fun _ => (0, 0), fun h => ?_⟩
  have h1 := congrFun (congrFun h (1, 0, PUnit.unit)) []
  change ((1 : Two.{u}), (0 : Two.{u})) = (0, 0) at h1
  exact absurd (congrArg (fun x => x.1.down) h1) (by decide)

def injectiveSource :
    Registration injectiveArena.{u, v} (type_of% @injective_controlledBehavior_iff.{u, v}) where
  actual := behaviourMapActual
  bridge := Iff.rfl
  variation := ⟨injective_controlledBehavior_iff, behaviourMapZero, injective_rejected⟩
  sensitivity := sensitivity injectiveArena.Law behaviourMapActual behaviourMapZero
    injective_rejected
  dependence := behaviourMap_dependence

def injectiveAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@injective_controlledBehavior_iff.{u, v}) (Realization behaviourMapSignature.{u, v}) Unit
    Unit where
  unitName := .str ``injective_controlledBehavior_iff "audit"
  realizationName := ``injectiveSource
  realizationSource := none
  generated := false
  arena := .source ⟨injectiveArena⟩
  objectArena := .source ⟨injectiveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source injectiveArena ⟨injectiveSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize behaviourMapSignature (fun _ p ρ => @controlledBehavior p.1
    (p.1 × p.1 × p.2.1) (p.1 × p.1) (@tick p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ρ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.Indistinguishability
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The behaviour map of the ring cell -/

private abbrev ringSignature := signature ℕ (fun d => State d → Bits d × Bits d)
  (fun d => State d → List (Bits d) → Bits d × Bits d)

private def ringActual : Realization ringSignature :=
  realize ringSignature (fun _ d ρ => @controlledBehavior (Bits d) (State d) (Bits d × Bits d)
    (@ringTick d) ρ) (fun e => nomatch e)

private def ringZero : Realization ringSignature :=
  realize ringSignature (fun _ _ _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev ringArena : Arena where
  signature := ringSignature
  Law R := ∀ {d : ℕ},
    (∀ s s' : State d, s ≠ s' →
      ∃ depth ≤ 2, distinguishesAtDepth (ringTick (d := d)) output (s, s') depth) ∧
    Function.Injective (R.readout () d output) ∧
    ∀ α : State d → State d, (∀ s, output (α s) = output s) →
      (∀ E s, α (ringTick E s) = ringTick E (α s)) → α = id

private theorem ring_rejected : ¬ ringArena.Law ringZero := by
  intro h
  have h1 := (h (d := 1)).2.1 (a₁ := (0, 0, 0)) (a₂ := (1, 0, 0)) rfl
  exact absurd (congrFun (congrArg Prod.fst h1) 0) (by decide)

private theorem ring_dependence : ObservationalDependence ringSignature ringActual := by
  intro _
  refine ⟨1, output, fun _ => (0, 0), fun h => ?_⟩
  have h1 := congrFun (congrFun h ((1 : Bits 1), 0, 0)) []
  change ((1 : Bits 1), (0 : Bits 1)) = (0, 0) at h1
  exact absurd (congrFun (congrArg Prod.fst h1) 0) (by decide)

def ringSource : Registration ringArena (type_of% @ringCell_observable) where
  actual := ringActual
  bridge := Iff.rfl
  variation := ⟨ringCell_observable, ringZero, ring_rejected⟩
  sensitivity := sensitivity ringArena.Law ringActual ringZero ring_rejected
  dependence := ring_dependence

def ringAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ringCell_observable) (Realization ringSignature) Unit Unit where
  unitName := .str ``ringCell_observable "audit"
  realizationName := ``ringSource
  realizationSource := none
  generated := false
  arena := .source ⟨ringArena⟩
  objectArena := .source ⟨ringArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ringArena ⟨ringSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ringSignature (fun _ d ρ => @controlledBehavior (Bits d) (State d)
    (Bits d × Bits d) (@ringTick d) ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.Indistinguishability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The starting codes of the cyclic orbit -/

private abbrev codeSignature := signature Unit (fun _ => ZMod 3) (fun _ => Fin 4)

private def codeActual : Realization codeSignature :=
  realize codeSignature (fun _ _ a => cyc a) (fun e => nomatch e)

private def codeFixed : Realization codeSignature :=
  realize codeSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev codeArena : Arena where
  signature := codeSignature
  Law R := (∀ t : ℕ, rot^[t] 2 = 2) ∧ (∀ (a : ZMod 3) (t : ℕ), rot^[t] (cyc a) = cyc (a - t)) ∧
    (∀ m : Fin 4, m = 2 ∨ ∃ a, m = cyc a) ∧ (∀ a : ZMod 3, R.readout () () a ≠ 2) ∧
    ∀ (d : ℕ) (E : Bits d) (s : State d) (t : ℕ) (k : ZMod d),
      ((ringTick E)^[t] s).2.2 k = rot^[t] (s.2.2 k)

private theorem code_rejected : ¬ codeArena.Law codeFixed := fun h => h.2.2.2.1 0 rfl

def codeSource : Registration codeArena (type_of% @code_orbits) where
  actual := codeActual
  bridge := Iff.rfl
  variation := ⟨code_orbits, codeFixed, code_rejected⟩
  sensitivity := sensitivity codeArena.Law codeActual codeFixed code_rejected
  dependence := fun i => by
    cases i
    exact ⟨(), 0, 1, by decide⟩

def codeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@code_orbits) (Realization codeSignature) Unit Unit where
  unitName := .str ``code_orbits "audit"
  realizationName := ``codeSource
  realizationSource := none
  generated := false
  arena := .source ⟨codeArena⟩
  objectArena := .source ⟨codeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source codeArena ⟨codeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize codeSignature (fun _ _ a => cyc a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.Indistinguishability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The gate of a code along its orbit -/

/-- The two bit sequences read by the gate and the code at time `0`. -/
private abbrev GateParams := Σ _ : ℕ → ZMod 2, Σ _ : ℕ → ZMod 2, Fin 4

private abbrev gateSignature := signature GateParams (fun _ => ℕ) (fun _ => ZMod 2)

private def gateActual : Realization gateSignature :=
  realize gateSignature (fun _ p t => gate (rot^[t] p.2.2) (p.1 t) (p.2.1 t)) (fun e => nomatch e)

private def gateZero : Realization gateSignature :=
  realize gateSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev waveArena : Arena where
  signature := gateSignature
  Law R := ∀ {W : Set ℕ} (_ : ∀ i : ℕ, i < 3 → i ∈ W) (y z : ℕ → ZMod 2) {m m' : Fin 4}
    (_ : m ≠ m'),
    (∀ t ∈ W, R.readout () ⟨y, z, m⟩ t = gate (rot^[t] m') (y t) (z t)) ↔
      ∃ a : ZMod 3, (∀ t ∈ W, y t = wave a t) ∧ (∀ t ∈ W, (t : ZMod 3) = a - 1 → z t = 0) ∧
        (m = 2 ∧ m' = cyc a ∨ m = cyc a ∧ m' = 2)

private theorem wave_rejected : ¬ waveArena.Law gateZero := by
  intro h
  obtain ⟨a, hy, -, -⟩ := (h (W := Set.univ) (fun _ _ => trivial) 0 0 (m := 0) (m' := 2)
    (by decide)).1 fun t _ => by
      change 0 = gate (rot^[t] 2) 0 0
      rw [code_orbits.1 t]
      rfl
  have h0 := hy 0 trivial
  have h1 := hy 1 trivial
  clear hy
  revert h0 h1
  revert a
  decide

def waveSource : Registration waveArena (type_of% @two_wave_iff) where
  actual := gateActual
  bridge := Iff.rfl
  variation := ⟨two_wave_iff, gateZero, wave_rejected⟩
  sensitivity := sensitivity waveArena.Law gateActual gateZero wave_rejected
  dependence := fun i => by
    cases i
    exact ⟨⟨0, 0, 0⟩, 0, 1, by decide⟩

def waveAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_wave_iff) (Realization gateSignature) Unit Unit where
  unitName := .str ``two_wave_iff "audit"
  realizationName := ``waveSource
  realizationSource := none
  generated := false
  arena := .source ⟨waveArena⟩
  objectArena := .source ⟨waveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source waveArena ⟨waveSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gateSignature (fun _ p t => gate (rot^[t] p.2.2) (p.1 t) (p.2.1 t))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.Indistinguishability
    definition := none
    coordinates := #[2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ObserverMemory.FeistelCells.Indistinguishability
