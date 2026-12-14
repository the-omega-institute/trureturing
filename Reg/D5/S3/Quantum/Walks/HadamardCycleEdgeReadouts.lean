import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for the exact Hadamard cycle edge laws. -/

namespace Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts

open _root_.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
open _root_.D5.S3.Quantum.Walks.SymmetricCoinMaximalWalkEntanglement
open _root_.D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality
open _root_.D5.S3.Quantum.Recovery.FiniteLocalLatitudeGeometry (UnitSpinor)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators ComplexConjugate

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev Coin := Fin 2 → ℂ

private def basisCoin : Coin := ![1, 0]
private def oppositeCoin : Coin := ![0, 1]
private def inPhaseCoin : Coin := ![1, 1]

private lemma basis_coordinates : coinZX basisCoin = (1, 0) := by
  norm_num [coinZX, basisCoin]

private lemma opposite_coordinates : coinZX oppositeCoin = (-1, 0) := by
  norm_num [coinZX, oppositeCoin]

private lemma inPhase_coordinates : coinZX inPhaseCoin = (0, 2) := by
  norm_num [coinZX, inPhaseCoin]

private lemma zero_coordinates : coinZX (0 : Coin) = (0, 0) := by
  simp [coinZX]

private lemma cStar_unit : UnitSpinor cStar := by
  have hs : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  norm_num [_root_.D5.S3.Quantum.Recovery.FiniteLocalLatitudeGeometry.UnitSpinor,
    Fin.sum_univ_two, cStar, hs]

private lemma coordinate_pair_dependence :
    coinZX basisCoin ≠ coinZX oppositeCoin := by
  rw [basis_coordinates, opposite_coordinates]
  intro h
  have hz := congrArg Prod.fst h
  norm_num at hz

private lemma entanglement_predicate_dependence :
    (fun upper : ℝ => 0 = upper) ≠ (fun upper : ℝ => 1 = upper) := by
  intro h
  exact one_ne_zero ((congrFun h 0).mp rfl)

namespace BeforeInverse

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Coin) (fun _ => ℝ × ℝ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p n : ℕ) [NeZero p] (_hn : 3 ≤ n)
    (_hd : n ≤ collisionPeriod p) (c : Fin 2 → ℂ),
      let q := (2 : ℝ) ^ n
      let X := q * mirrorDifference p n c (edgePosition p n 0) / 2
      let Z := (q * mirrorDifference p n c (edgePosition p n 1) -
        2 * ((n : ℝ) - 1) * ((n : ℝ) - 3) * X) / (4 * ((n : ℝ) - 2))
      r.readout () () c = (Z, X)

private lemma rejected_law : ¬ arena.Law rejected := by
  intro h
  have hexact := coinZX_from_edges_before_collision 5 3 (by decide) (by decide) basisCoin
  have hz := congrArg Prod.fst (hexact.trans (h 5 3 (by decide) (by decide) basisCoin).symm)
  change (coinZX basisCoin).1 = 0 at hz
  rw [basis_coordinates] at hz
  exact one_ne_zero hz

def sourceRegistration : Registration arena (type_of% @coinZX_from_edges_before_collision) where
  actual := realize signature (fun _ _ c => coinZX c) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨coinZX_from_edges_before_collision, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ rejected rejected_law
  dependence := by
    intro _
    exact ⟨(), basisCoin, oppositeCoin, coordinate_pair_dependence⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@coinZX_from_edges_before_collision) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.BeforeInverse.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.BeforeInverse.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => coinZX c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BeforeInverse

namespace AtInverse

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Coin) (fun _ => ℝ × ℝ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p : ℕ) [NeZero p] (_hd : 3 ≤ collisionPeriod p)
    (c : Fin 2 → ℂ),
      let d := collisionPeriod p
      let n := d + 1
      let q := (2 : ℝ) ^ n
      let s := (-1 : ℝ) ^ (d - 1)
      let Z := s * (q * mirrorDifference p n c (edgePosition p n 0)) / 4
      let X := (q * mirrorDifference p n c (edgePosition p n 1) -
        4 * ((d : ℝ) - 1) * Z) / (2 * d * ((d : ℝ) - 2))
      r.readout () () c = (Z, X)

private lemma rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := congrArg Prod.fst ((coinZX_from_edges_at_collision 3 (by decide) basisCoin).trans
    (h 3 (by decide) basisCoin).symm)
  change (coinZX basisCoin).1 = 0 at hz
  rw [basis_coordinates] at hz
  exact one_ne_zero hz

def sourceRegistration : Registration arena (type_of% @coinZX_from_edges_at_collision) where
  actual := realize signature (fun _ _ c => coinZX c) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨coinZX_from_edges_at_collision, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ rejected rejected_law
  dependence := by
    intro _
    exact ⟨(), basisCoin, oppositeCoin, coordinate_pair_dependence⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@coinZX_from_edges_at_collision) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.AtInverse.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.AtInverse.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => coinZX c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AtInverse

namespace BeforeEquality

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def rejected : Realization signature :=
  realize signature (fun _ _ lower upper => lower < upper) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p n : ℕ) [NeZero p] (_hn : 3 ≤ n)
    (_hd : n ≤ collisionPeriod p) (c : Fin 2 → ℂ) (_hc : UnitSpinor c),
      (r.readout () () (geometricEntanglement (walkState p n c))
        (geometricEntanglement (walkState p n cStar)) ↔
        c 1 = Complex.I * c 0 ∨ c 1 = -Complex.I * c 0) ∧
      (geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
        mirrorDifference p n c (edgePosition p n 0) = 0 ∧
        mirrorDifference p n c (edgePosition p n 1) = 0)

private lemma rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 5 3 (by decide) (by decide) cStar cStar_unit).1.mpr
    ((equality_before_collision 5 3 (by decide) (by decide) cStar cStar_unit).1.mp rfl)
  exact (lt_irrefl _) hbad

def sourceRegistration : Registration arena (type_of% @equality_before_collision) where
  actual := realize signature (fun _ _ lower upper => lower = upper) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨equality_before_collision, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ rejected rejected_law
  dependence := by
    intro _
    exact ⟨(), 0, 1, entanglement_predicate_dependence⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@equality_before_collision) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.BeforeEquality.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.BeforeEquality.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ lower upper => lower = upper) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BeforeEquality

namespace AtEquality

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def rejected : Realization signature :=
  realize signature (fun _ _ lower upper => lower < upper) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p : ℕ) [NeZero p] (_hd : 3 ≤ collisionPeriod p)
    (c : Fin 2 → ℂ) (_hc : UnitSpinor c),
      let n := collisionPeriod p + 1
      (r.readout () () (geometricEntanglement (walkState p n c))
        (geometricEntanglement (walkState p n cStar)) ↔
        c 1 = Complex.I * c 0 ∨ c 1 = -Complex.I * c 0) ∧
      (geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
        mirrorDifference p n c (edgePosition p n 0) = 0 ∧
        mirrorDifference p n c (edgePosition p n 1) = 0)

private lemma rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 3 (by decide) cStar cStar_unit).1.mpr
    ((equality_at_collision 3 (by decide) cStar cStar_unit).1.mp rfl)
  exact (lt_irrefl _) hbad

def sourceRegistration : Registration arena (type_of% @equality_at_collision) where
  actual := realize signature (fun _ _ lower upper => lower = upper) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨equality_at_collision, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ rejected rejected_law
  dependence := by
    intro _
    exact ⟨(), 0, 1, entanglement_predicate_dependence⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@equality_at_collision) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.AtEquality.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.AtEquality.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ lower upper => lower = upper) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AtEquality

namespace FourSiteFailure

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Coin) (fun _ => ℝ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (c : Fin 2 → ℂ) (_hc : UnitSpinor c),
      (∀ x y : ZMod 4, (responseRow 4 3 x).1 * (responseRow 4 3 y).2 -
        (responseRow 4 3 x).2 * (responseRow 4 3 y).1 = 0) ∧
      (∃ x : ZMod 4, responseRow 4 3 x ≠ (0, 0)) ∧
      (geometricEntanglement (walkState 4 3 c) = geometricEntanglement (walkState 4 3 cStar) ↔
        r.readout () () c = 0)

private lemma rejected_law : ¬ arena.Law rejected := by
  intro h
  exact one_ne_zero ((h cStar cStar_unit).2.2.mp rfl)

def sourceRegistration : Registration arena (type_of% @four_cycle_three_step_failure) where
  actual := realize signature (fun _ _ c => (coinZX c).1) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨four_cycle_three_step_failure, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), basisCoin, oppositeCoin, ?_⟩
    change (coinZX basisCoin).1 ≠ (coinZX oppositeCoin).1
    norm_num [basis_coordinates, opposite_coordinates]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@four_cycle_three_step_failure) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.FourSiteFailure.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.FourSiteFailure.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => (coinZX c).1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FourSiteFailure

namespace RealCoinWitness

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def rejected : Realization signature :=
  realize signature (fun _ _ lower upper => lower < upper) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := let c : Fin 2 → ℂ := ![↑((Real.sqrt 2)⁻¹), ↑((Real.sqrt 2)⁻¹)]
      UnitSpinor c ∧
      r.readout () () (geometricEntanglement (walkState 4 3 c))
        (geometricEntanglement (walkState 4 3 cStar)) ∧
      ¬ (c 1 = Complex.I * c 0 ∨ c 1 = -Complex.I * c 0)

private lemma rejected_law : ¬ arena.Law rejected := by
  intro h
  let c : Coin := ![↑((Real.sqrt 2)⁻¹), ↑((Real.sqrt 2)⁻¹)]
  have he := four_cycle_real_coin_maximizes.2.1
  have hl := h.2.1
  change geometricEntanglement (walkState 4 3 c) =
    geometricEntanglement (walkState 4 3 cStar) at he
  change geometricEntanglement (walkState 4 3 c) <
    geometricEntanglement (walkState 4 3 cStar) at hl
  exact (ne_of_lt hl) he

def sourceRegistration : Registration arena (type_of% @four_cycle_real_coin_maximizes) where
  actual := realize signature (fun _ _ lower upper => lower = upper) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨four_cycle_real_coin_maximizes, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ rejected rejected_law
  dependence := by
    intro _
    exact ⟨(), 0, 1, entanglement_predicate_dependence⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@four_cycle_real_coin_maximizes) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.RealCoinWitness.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.RealCoinWitness.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ lower upper => lower = upper) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RealCoinWitness

namespace BeforeRows

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun pn => ZMod pn.1) (fun _ => ℝ × ℝ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p n : ℕ) [NeZero p] (_hn : 2 ≤ n)
    (_hd : n ≤ collisionPeriod p),
      let t := (Real.sqrt 2)⁻¹ ^ n
      r.readout () ⟨p, n⟩ (edgePosition p n 0) = (t, t) ∧
      amplitudeRow p n (edgePosition p n 1) = (t * ((n : ℝ) - 1), t * ((n : ℝ) - 3))

private lemma rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := congrArg Prod.fst (h 5 3 (by decide) (by decide)).1
  change (0 : ℝ) = (Real.sqrt 2)⁻¹ ^ 3 at hz
  exact (by positivity : 0 < (Real.sqrt 2)⁻¹ ^ 3).ne hz

def sourceRegistration : Registration arena (type_of% @amplitude_rows_before_collision) where
  actual := realize signature (fun _ pn x => amplitudeRow pn.1 pn.2 x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨amplitude_rows_before_collision, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨⟨5, 3⟩, edgePosition 5 3 0, edgePosition 5 3 1, ?_⟩
    change amplitudeRow 5 3 (edgePosition 5 3 0) ≠
      amplitudeRow 5 3 (edgePosition 5 3 1)
    obtain ⟨h0, h1⟩ := amplitude_rows_before_collision 5 3 (by decide) (by decide)
    intro h
    have hz := congrArg Prod.snd (h0.symm.trans (h.trans h1))
    dsimp at hz
    norm_num at hz

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@amplitude_rows_before_collision) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.BeforeRows.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.BeforeRows.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ pn x => amplitudeRow pn.1 pn.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BeforeRows

namespace AtRows

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun p => ZMod p) (fun _ => ℝ × ℝ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p : ℕ) [NeZero p] (_hd : 2 ≤ collisionPeriod p),
      let d := collisionPeriod p
      let n := d + 1
      let t := (Real.sqrt 2)⁻¹ ^ n
      let s := (-1 : ℝ) ^ (d - 1)
      r.readout () p (edgePosition p n 0) = (t * (1 + s), t * (1 - s)) ∧
      amplitudeRow p n (edgePosition p n 1) = (t * d, t * ((d : ℝ) - 2))

private lemma rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := congrArg Prod.fst (h 3 (by decide)).1
  change (0 : ℝ) = (Real.sqrt 2)⁻¹ ^ 4 * (1 + (-1 : ℝ) ^ 2) at hz
  exact (by positivity : 0 < (Real.sqrt 2)⁻¹ ^ 4 * (1 + (-1 : ℝ) ^ 2)).ne hz

def sourceRegistration : Registration arena (type_of% @amplitude_rows_at_collision) where
  actual := realize signature (fun _ p x => amplitudeRow p (collisionPeriod p + 1) x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨amplitude_rows_at_collision, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨3, edgePosition 3 4 0, edgePosition 3 4 1, ?_⟩
    change amplitudeRow 3 4 (edgePosition 3 4 0) ≠
      amplitudeRow 3 4 (edgePosition 3 4 1)
    obtain ⟨h0, h1⟩ := amplitude_rows_at_collision 3 (by decide)
    intro h
    have hz := congrArg Prod.snd (h0.symm.trans (h.trans h1))
    change (Real.sqrt 2)⁻¹ ^ 4 * (1 - (-1 : ℝ) ^ 2) =
      (Real.sqrt 2)⁻¹ ^ 4 * ((3 : ℝ) - 2) at hz
    norm_num at hz
    exact (by positivity : 0 < (Real.sqrt 2) ^ 4).ne hz

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@amplitude_rows_at_collision) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.AtRows.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.AtRows.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => amplitudeRow p (collisionPeriod p + 1) x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AtRows

namespace BeforeMirror

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => Coin) (fun _ => ℝ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p n : ℕ) [NeZero p] (_hn : 2 ≤ n)
    (_hd : n ≤ collisionPeriod p) (c : Fin 2 → ℂ),
      let q := (2 : ℝ) ^ n
      let Z := (coinZX c).1
      let X := (coinZX c).2
      q * r.readout () ⟨p, n⟩ c = 2 * X ∧
      q * mirrorDifference p n c (edgePosition p n 1) =
        4 * ((n : ℝ) - 2) * Z + 2 * ((n : ℝ) - 1) * ((n : ℝ) - 3) * X

private lemma rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := (h 5 3 (by decide) (by decide) (0 : Coin)).1
  change (2 : ℝ) ^ 3 * 1 = 2 * (coinZX (0 : Coin)).2 at hz
  norm_num [zero_coordinates] at hz

def sourceRegistration : Registration arena (type_of% @mirror_equations_before_collision) where
  actual := realize signature (fun _ pn c => mirrorDifference pn.1 pn.2 c (edgePosition pn.1 pn.2 0)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨mirror_equations_before_collision, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨⟨5, 3⟩, (0 : Coin), inPhaseCoin, ?_⟩
    change mirrorDifference 5 3 0 (edgePosition 5 3 0) ≠
      mirrorDifference 5 3 inPhaseCoin (edgePosition 5 3 0)
    have ⟨h0, _⟩ := mirror_equations_before_collision 5 3 (by decide) (by decide) (0 : Coin)
    have ⟨h1, _⟩ := mirror_equations_before_collision 5 3 (by decide) (by decide) inPhaseCoin
    intro h
    rw [h] at h0
    have hx := h0.symm.trans h1
    norm_num [zero_coordinates, inPhase_coordinates] at hx

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@mirror_equations_before_collision) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.BeforeMirror.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.BeforeMirror.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ pn c => mirrorDifference pn.1 pn.2 c (edgePosition pn.1 pn.2 0)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BeforeMirror

namespace AtMirror

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => Coin) (fun _ => ℝ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (p : ℕ) [NeZero p] (_hd : 2 ≤ collisionPeriod p)
    (c : Fin 2 → ℂ),
      let d := collisionPeriod p
      let n := d + 1
      let q := (2 : ℝ) ^ n
      let s := (-1 : ℝ) ^ (d - 1)
      let Z := (coinZX c).1
      let X := (coinZX c).2
      q * r.readout () p c = 4 * s * Z ∧
      q * mirrorDifference p n c (edgePosition p n 1) =
        4 * ((d : ℝ) - 1) * Z + 2 * d * ((d : ℝ) - 2) * X

private lemma rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := (h 3 (by decide) (0 : Coin)).1
  change (2 : ℝ) ^ 4 * 1 = 4 * (-1 : ℝ) ^ 2 * (coinZX (0 : Coin)).1 at hz
  norm_num [zero_coordinates] at hz

def sourceRegistration : Registration arena (type_of% @mirror_equations_at_collision) where
  actual := realize signature (fun _ p c =>
    mirrorDifference p (collisionPeriod p + 1) c (edgePosition p (collisionPeriod p + 1) 0)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨mirror_equations_at_collision, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ rejected rejected_law
  dependence := by
    intro _
    refine ⟨3, (0 : Coin), basisCoin, ?_⟩
    change mirrorDifference 3 4 0 (edgePosition 3 4 0) ≠
      mirrorDifference 3 4 basisCoin (edgePosition 3 4 0)
    have h0 := (mirror_equations_at_collision 3 (by decide) (0 : Coin)).1
    have h1 := (mirror_equations_at_collision 3 (by decide) basisCoin).1
    intro h
    change (2 : ℝ) ^ 4 * mirrorDifference 3 4 0 (edgePosition 3 4 0) =
      4 * (-1 : ℝ) ^ 2 * (coinZX (0 : Coin)).1 at h0
    rw [h] at h0
    have hx : 4 * (-1 : ℝ) ^ 2 * (coinZX (0 : Coin)).1 =
      4 * (-1 : ℝ) ^ 2 * (coinZX basisCoin).1 := h0.symm.trans h1
    norm_num [zero_coordinates, basis_coordinates] at hx

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@mirror_equations_at_collision) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.AtMirror.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts.AtMirror.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c =>
    mirrorDifference p (collisionPeriod p + 1) c (edgePosition p (collisionPeriod p + 1) 0)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AtMirror
end
end Reg.D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
