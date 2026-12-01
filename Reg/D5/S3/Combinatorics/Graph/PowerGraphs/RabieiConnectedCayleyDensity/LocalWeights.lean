import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights

/-! Source-bound observations of the divisibility filtration, annihilating
scalar, and exact cardinalities in the local power-graph calculation. -/

namespace Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights

open _root_.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

namespace divisible_antitone

abbrev Parameters.{u} := Σ A : Type u, Σ _ : AddCommGroup A, ℕ

abbrev signature.{u} : Signature where
  Params := Parameters.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ t := @AddSubgroup t.1 t.2.1.toAddGroup
  Anchor := Empty
  finiteAnchor := inferInstance

def readout.{u} (_ : Unit) (t : Parameters.{u}) (h : ℕ) :
    @AddSubgroup t.1 t.2.1.toAddGroup :=
  @divisible t.2.2 h t.1 t.2.1

def actual.{u} : Realization signature.{u} :=
  realize signature readout (fun e => nomatch e)

def bad.{u} : Realization signature.{u} :=
  realize signature (fun _ t h =>
    letI : AddCommGroup t.1 := t.2.1
    if h = 0 then ⊥ else ⊤) (fun e => nomatch e)

abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} [g : AddCommGroup A] (p : ℕ),
    Antitone (fun h => R.readout () ⟨A, g, p⟩ h)

private theorem bad_fails.{u} : ¬ arena.{u}.Law bad.{u} := by
  intro law
  let A := ULift.{u} ℤ
  have badInclusion := (law (A := A) 2) (show (0 : ℕ) ≤ 1 by decide)
  change (⊤ : AddSubgroup A) ≤ ⊥ at badInclusion
  have mem : (ULift.up (1 : ℤ) : A) ∈ (⊥ : AddSubgroup A) :=
    badInclusion (by simp)
  exact one_ne_zero (congrArg ULift.down (AddSubgroup.mem_bot.mp mem))

def family.{u} : Registration arena.{u} (type_of% @divisible_antitone.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@divisible_antitone, bad, bad_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨bad, fun j hj => (hj (Subsingleton.elim j role)).elim, rfl, bad_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro role
    let A := ULift.{u} ℤ
    refine ⟨⟨A, inferInstance, 2⟩, 0, 1, ?_⟩
    change divisible 2 0 A ≠ divisible 2 1 A
    intro same
    have mem : (ULift.up (1 : ℤ) : A) ∈ divisible 2 0 A :=
      ⟨ULift.up 1, by simp⟩
    obtain ⟨y, hy⟩ := same ▸ mem
    have hy' : 2 • y.down = (1 : ℤ) := congrArg ULift.down hy
    rw [two_nsmul] at hy'
    omega

def registration.{u} :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, 0, 0, u, 0, 0}
      (@divisible_antitone.{u}) (Realization signature.{u}) Type Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.divisible_antitone.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.divisible_antitone.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end divisible_antitone

namespace primary_killed

abbrev Parameters := ℕ

abbrev signature := Reg.Support.SingleDependentReadout.signature Parameters
  (fun _ => ℕ) (fun _ => ℕ)

def readout (_ : Unit) (t : Parameters) (x : ℕ) : ℕ :=
  t ^ x

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

def bad : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p u v : ℕ} [Fact p.Prime], u ≤ v → ∀ x : Primary p u v,
    (R.readout () p v) • x = 0

private theorem bad_fails : ¬ arena.Law bad := by
  intro law
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := law (p := 2) (u := 1) (v := 1) (by decide) (0, 1)
  have hs : (1 : ZMod (2 ^ 1)) = 0 := by simpa [bad, realize] using congrArg Prod.snd h
  exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) hs

def family : Registration arena (type_of% @primary_killed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@primary_killed, bad, bad_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual bad bad_fails
  dependence := by
    intro role
    cases role
    exact ⟨2, 1, 2, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@primary_killed) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.primary_killed.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.primary_killed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end primary_killed

namespace cyclic_killed

abbrev Parameters := ℕ

abbrev signature := Reg.Support.SingleDependentReadout.signature Parameters
  (fun _ => ℕ) (fun _ => ℕ)

def readout (_ : Unit) (t : Parameters) (x : ℕ) : ℕ :=
  t ^ x

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

def bad : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p v : ℕ} [Fact p.Prime] (x : ZMod (p ^ v)),
    (R.readout () p v) • x = 0

private theorem bad_fails : ¬ arena.Law bad := by
  intro law
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := law (p := 2) (v := 1) 1
  simp [bad, realize] at h

def family : Registration arena (type_of% @cyclic_killed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cyclic_killed, bad, bad_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual bad bad_fails
  dependence := by
    intro role
    cases role
    exact ⟨2, 1, 2, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@cyclic_killed) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.cyclic_killed.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.cyclic_killed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end cyclic_killed

namespace card_order_height

abbrev Parameters := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

abbrev signature := Reg.Support.SingleDependentReadout.signature Parameters
  (fun _ => ℕ) (fun _ => ℕ)

def readout (_ : Unit) (t : Parameters) (x : ℕ) : ℕ :=
  multiplicity t.1 t.2.1 t.2.2.1 t.2.2.2 x

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

def bad : Realization signature :=
  realize signature (fun i t x => readout i t x + 1) (fun e => nomatch e)

open Classical in
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p u v r h : ℕ} [Fact p.Prime], 1 ≤ r → u ≤ v →
    ((Finset.univ : Finset (Primary p u v)).filter
      (fun x => addOrderOf x = p ^ r ∧ x ∈ divisible p h (Primary p u v) ∧
        x ∉ divisible p (h + 1) (Primary p u v))).card = R.readout () ⟨p, u, v, r⟩ h

private theorem bad_fails : ¬ arena.Law bad := by
  intro law
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := law (p := 2) (u := 1) (v := 1) (r := 1) (h := 0) (by decide) (by decide)
  rw [card_order_height (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)] at h
  change multiplicity 2 1 1 1 0 = multiplicity 2 1 1 1 0 + 1 at h
  omega

def family : Registration arena (type_of% @card_order_height) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_order_height, bad, bad_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual bad bad_fails
  dependence := by
    intro role
    cases role
    exact ⟨⟨2, 1, 1, 1⟩, 0, 1, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@card_order_height) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.card_order_height.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.card_order_height.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end card_order_height

namespace card_cyclic_order

abbrev Parameters := ℕ

abbrev signature := Reg.Support.SingleDependentReadout.signature Parameters
  (fun _ => ℕ) (fun _ => ℕ)

def readout (_ : Unit) (t : Parameters) (x : ℕ) : ℕ :=
  cyclicMultiplicity t x

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

def bad : Realization signature :=
  realize signature (fun i t x => readout i t x + 1) (fun e => nomatch e)

open Classical in
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p v r : ℕ} [Fact p.Prime], r ≤ v →
    ((Finset.univ : Finset (ZMod (p ^ v))).filter
      (fun x => addOrderOf x = p ^ r)).card = R.readout () p r

private theorem bad_fails : ¬ arena.Law bad := by
  intro law
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := law (p := 3) (v := 1) (r := 0) (by decide)
  rw [card_cyclic_order (by decide : 0 ≤ 1)] at h
  change cyclicMultiplicity 3 0 = cyclicMultiplicity 3 0 + 1 at h
  omega

def family : Registration arena (type_of% @card_cyclic_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_cyclic_order, bad, bad_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual bad bad_fails
  dependence := by
    intro role
    cases role
    exact ⟨3, 0, 1, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@card_cyclic_order) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.card_cyclic_order.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.card_cyclic_order.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end card_cyclic_order

namespace weight_pure_cyclic

abbrev Parameters := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

abbrev signature := Reg.Support.SingleDependentReadout.signature Parameters
  (fun _ => ℕ) (fun _ => ℕ)

def readout (_ : Unit) (t : Parameters) (x : ℕ) : ℕ :=
  groupSize t.1 t.2.1 t.2.2.1 t.2.2.2 x

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

def bad : Realization signature :=
  realize signature (fun i t x => readout i t x + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p q u v a : ℕ} [Fact p.Prime] [Fact q.Prime],
    p ≠ q → u ≤ v → ∀ y : ZMod (q ^ a),
      weight ((0, y) : Group p q u v a) = R.readout () ⟨p, q, u, v⟩ a

private theorem bad_fails : ¬ arena.Law bad := by
  intro law
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := law (p := 2) (q := 3) (u := 1) (v := 2) (a := 1) (by decide) (by decide) 0
  rw [weight_pure_cyclic (by decide : 2 ≠ 3) (by decide : 1 ≤ 2)] at h
  change groupSize 2 3 1 2 1 = groupSize 2 3 1 2 1 + 1 at h
  omega

def family : Registration arena (type_of% @weight_pure_cyclic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weight_pure_cyclic, bad, bad_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual bad bad_fails
  dependence := by
    intro role
    cases role
    exact ⟨⟨2, 3, 1, 2⟩, 0, 1, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@weight_pure_cyclic) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.weight_pure_cyclic.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.weight_pure_cyclic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end weight_pure_cyclic

namespace weight_layer

abbrev Parameters := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

abbrev signature := Reg.Support.SingleDependentReadout.signature Parameters
  (fun _ => ℕ) (fun _ => ℕ)

def readout (_ : Unit) (t : Parameters) (x : ℕ) : ℕ :=
  layerWeight t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 x

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

def bad : Realization signature :=
  realize signature (fun i t x => readout i t x + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p q u v a : ℕ} [Fact p.Prime] [Fact q.Prime],
    p ≠ q → u ≤ v → ∀ {r h b : ℕ} {z : Primary p u v} {y : ZMod (q ^ a)},
      0 < r → addOrderOf z = p ^ r → z ∈ divisible p h (Primary p u v) →
      z ∉ divisible p (h + 1) (Primary p u v) → addOrderOf y = q ^ b →
      weight (z, y) = R.readout () ⟨p, q, u, v, a, r, h⟩ b

private theorem bad_fails : ¬ arena.Law bad := by
  intro law
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let z : Primary 2 1 2 := (1, 0)
  have hz : addOrderOf z = 2 ^ 1 := by simp [z, Prod.addOrderOf_mk, ZMod.addOrderOf_one]
  have hh : z ∈ divisible 2 0 (Primary 2 1 2) := ⟨z, by simp⟩
  have hnot : z ∉ divisible 2 (0 + 1) (Primary 2 1 2) := by
    rintro ⟨x, hx⟩
    have hf : (2 ^ 1 : ℕ) • x.1 = (1 : ZMod (2 ^ 1)) := congrArg Prod.fst hx
    rw [cyclic_killed (p := 2) (v := 1) x.1] at hf
    exact (by decide : (0 : ZMod (2 ^ 1)) ≠ 1) hf
  have hy : addOrderOf (0 : ZMod (3 ^ 1)) = 3 ^ 0 := by simp
  have h := law (p := 2) (q := 3) (u := 1) (v := 2) (a := 1)
    (by decide) (by decide) (z := z) (y := 0) (by decide) hz hh hnot hy
  rw [weight_layer (by decide : 2 ≠ 3) (by decide : 1 ≤ 2)
    (by decide : 0 < 1) hz hh hnot hy] at h
  change layerWeight 2 3 1 2 1 1 0 0 = layerWeight 2 3 1 2 1 1 0 0 + 1 at h
  omega

def family : Registration arena (type_of% @weight_layer) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weight_layer, bad, bad_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual bad bad_fails
  dependence := by
    intro role
    cases role
    exact ⟨⟨2, 3, 1, 2, 1, 1, 0⟩, 0, 1, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@weight_layer) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.weight_layer.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights.weight_layer.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 9, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end weight_layer

end

end Reg.D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights
