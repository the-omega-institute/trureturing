import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.ShorLowBitsFiberTies
import Reg.Support.DependentFamily

/-! Source-bound audit for the two conditional orbit observations. -/

namespace Reg.D5.S3.Quantum.ShorLowBitsFiberTies
open QuantumShorOrderFindingCore _root_.ShorLowBitsFiberTies
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
noncomputable section

abbrev Coordinates := Sigma (fun _ : Parameters => Sigma (fun _ : ℕ => ℕ))

abbrev signature : Signature where
  Params := Coordinates
  State p := Fin (2 ^ p.2.1) × Fin p.1.period
  Role := Fin 2
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p => pooledOrbitProbability p.1 p.2.1 p.2.2) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (c : Parameters) (b t residue : ℕ) (bound : residue < 2 ^ b) (a z : Fin c.period),
    0 < (2 ^ (b+t))/c.period →
    a.val < (2 ^ (b+t)) % c.period →
    (2 ^ (b+t)) % c.period ≤ z.val →
    let m := (2 ^ (b+t))/c.period
    let d := (2 ^ t)/((2 ^ t).gcd c.period)
    let D := (2 ^ b)/((2 ^ b).gcd (c.period/((2 ^ t).gcd c.period)))
    let gap (s : ℕ) (sBound : s < 2 ^ b) :=
      R.readout 0 ⟨c, b, t⟩ (⟨s, sBound⟩, a) - R.readout 1 ⟨c, b, t⟩ (⟨s, sBound⟩, z)
    |gap residue bound| ≤ gap 0 (Nat.zero_lt_of_lt bound) ∧
      (|gap residue bound| = gap 0 (Nat.zero_lt_of_lt bound) ↔
        m/d = 0 ∨ residue % D = 0 ∨ m/d = 1 ∧ residue % D = D/2)

private def sample : Parameters := ⟨7, by norm_num, 2, by decide, 3, by norm_num⟩

private theorem samplePeriod : sample.period = 3 := by
  change orderOf (2 : ZMod 7) = 3
  have one : (2 : ZMod 7)^3 = 1 := by decide
  have notOne : (2 : ZMod 7) ≠ 1 := by decide
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one one) with eq | eq
  · exact (notOne (orderOf_eq_one_iff.mp eq)).elim
  · exact eq

private def longOrbit : Fin sample.period := ⟨0, by simp [samplePeriod]⟩
private def shortOrbit : Fin sample.period := ⟨2, by simp [samplePeriod]⟩

private def zeroGap : ℝ :=
  pooledOrbitProbability sample 2 1 (0, longOrbit) - pooledOrbitProbability sample 2 1 (0, shortOrbit)

private def intervention (i : Fin 2) : Realization signature :=
  realize signature
    (fun j p x => pooledOrbitProbability p.1 p.2.1 p.2.2 x +
      if j = i then (if i = 0 then -(zeroGap + 1) else zeroGap + 1) else 0)
    (fun e => nomatch e)

private theorem intervention_rejected (i : Fin 2) : ¬ arena.Law (intervention i) := by
  intro law
  have test := law sample 2 1 0 (by decide) longOrbit shortOrbit
    (by norm_num [samplePeriod]) (by norm_num [samplePeriod, longOrbit])
    (by norm_num [samplePeriod, shortOrbit])
  have nonnegative := (abs_nonneg _).trans test.1
  have index : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
  have choices : i = 0 ∨ i = 1 := index.imp Fin.ext Fin.ext
  rcases choices with rfl | rfl <;>
    dsimp [intervention, realize] at nonnegative <;>
    norm_num [zeroGap] at nonnegative <;> linarith

private theorem role_sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨intervention i, ?_, ?_, intervention_rejected i⟩
    · change ∀ j : Fin 2, j ≠ i → actual.readout j = (intervention i).readout j
      intro j different
      funext p x
      dsimp [intervention, actual, realize]
      rw [ite_eq_right different, add_zero]
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨sample, 2, 1⟩, (0, longOrbit), (0, shortOrbit), ?_⟩
  have result := shor_lowBits_adjacentFiber_absoluteTie sample 2 1 1 (by decide) longOrbit shortOrbit
    (by norm_num [samplePeriod]) (by norm_num [samplePeriod, longOrbit])
    (by norm_num [samplePeriod, shortOrbit])
  dsimp only at result
  have strict := lt_of_le_of_ne result.1 (by
    intro eq
    have bad := result.2.mp eq
    norm_num [samplePeriod] at bad)
  change pooledOrbitProbability sample 2 1 (0, longOrbit) ≠
    pooledOrbitProbability sample 2 1 (0, shortOrbit)
  exact sub_pos.mp ((abs_nonneg _).trans_lt strict) |>.ne'

def source_registration : Registration arena
    (type_of% @shor_lowBits_adjacentFiber_absoluteTie) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shor_lowBits_adjacentFiber_absoluteTie, intervention 0, intervention_rejected 0⟩
  sensitivity := role_sensitivity
  dependence := dependence


def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shor_lowBits_adjacentFiber_absoluteTie) (Realization signature) Unit Unit := {
  unitName := `ShorLowBitsFiberTies.shor_lowBits_adjacentFiber_absoluteTie.__information_unit
  realizationName := `Reg.D5.S3.Quantum.ShorLowBitsFiberTies.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p => pooledOrbitProbability p.1 p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.ShorLowBitsFiberTies
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value", "body", "body", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value", "body", "body", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }
end
end Reg.D5.S3.Quantum.ShorLowBitsFiberTies
