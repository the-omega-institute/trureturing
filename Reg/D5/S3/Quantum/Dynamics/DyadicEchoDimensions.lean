import D5.S3.Quantum.Dynamics.DyadicEchoDimensions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.LinearAlgebra.Matrix.Notation

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Quantum.Dynamics.OddPrimeRationalEcho
open D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion D5.S3.Quantum.Dynamics.DyadicEchoDimensions
open Matrix LeanInformationAudit
open scoped Matrix

namespace Reg.D5.S3.Quantum.Dynamics.DyadicEchoDimensions

abbrev Settings := Σ d : ℕ, Σ _ : ℤ, Σ _ : ℤ, Σ _ : ℕ, Σ _ : ℤ, Vec d

abbrev signature : Signature where
  Params := Settings
  State q := List (Step q.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable section

def actual : Realization signature :=
  realize signature (fun _ q w => overlap q.2.1 (2^q.2.2.2.1*q.2.2.1) (q.2.2.2.2.1 • q.2.2.2.2.2) w) (fun e => nomatch e)

/-- A detector that samples the inner product at time zero and ignores the gates. -/
def initialPairing : Realization signature := realize signature
  (fun _ q _ => (q.2.2.2.2.1 • q.2.2.2.2.2) ⬝ᵥ (q.2.2.2.2.1 • q.2.2.2.2.2)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law readout := ∀ {d : ℕ} (a m : ℤ) (r : ℕ), IsCoprime m 2 → IsCoprime (2^r*m) a →
    ∀ (c : ℤ), c ≠ 0 → ∀ (u : Vec d), (∃ h : Vec d, h ⬝ᵥ u = 1) →
      ((∃ w : List (Step d), readout.readout () ⟨d,a,m,r,c,u⟩ w=0) ↔
        m^2 ∣ (u ⬝ᵥ u) ∧ (5≤d ∨ r≤offset d))

private def seed : Vec 4 := ![1,1,1,1]
private def dual : Vec 4 := ![1,0,0,0]
private def fixture : Settings := ⟨4,1,1,1,1,seed⟩

private theorem initial_contradiction {S : Type} (h : ∃ _ : S,
    ((1:ℤ) • seed) ⬝ᵥ ((1:ℤ) • seed)=0) : False := by
  obtain ⟨_,bad⟩ := h
  exact (by decide : ((1:ℤ) • seed) ⬝ᵥ ((1:ℤ) • seed) ≠ 0) bad

private theorem oddFixture : IsCoprime (1:ℤ) 2 := ⟨1,0,by decide⟩
private theorem copFixture : IsCoprime ((2:ℤ)^1*1) 1 := ⟨0,1,by decide⟩

private theorem initial_fails : ¬ arena.Law initialPairing := by
  intro law
  exact initial_contradiction ((law 1 1 1 oddFixture copFixture 1 (by decide) seed
    ⟨dual,by decide⟩).mpr (by decide))

private theorem word_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨fixture, [], [rankOneGate (-1) dual], ?_⟩
  change overlap 1 2 ((1:ℤ) • seed) [] ≠ overlap 1 2 ((1:ℤ) • seed) [rankOneGate (-1) dual]
  decide

def evidence : Registration arena (type_of% @zero_overlap_dimension_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨zero_overlap_dimension_iff,initialPairing,initial_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual initialPairing initial_fails
  dependence := word_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@zero_overlap_dimension_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Dynamics.DyadicEchoDimensions.unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.DyadicEchoDimensions.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ q w => overlap q.2.1 (2^q.2.2.2.1*q.2.2.1) (q.2.2.2.2.1 • q.2.2.2.2.2) w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.DyadicEchoDimensions
    definition := none
    coordinates := #[0,1,2,3,6,8]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","fn","arg","arg","body","fn","arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace one
abbrev signature := Reg.Support.SingleDependentReadout.signature Settings
  (fun q => Step q.1) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ q w => overlap q.2.1 (2^q.2.2.2.1*q.2.2.1) (q.2.2.2.2.1 • q.2.2.2.2.2) [w]) (fun e => nomatch e)

/-- A detector that samples the inner product at time zero and ignores the gates. -/
def initialPairing : Realization signature := realize signature
  (fun _ q _ => (q.2.2.2.2.1 • q.2.2.2.2.2) ⬝ᵥ (q.2.2.2.2.1 • q.2.2.2.2.2)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law readout := ∀ {d : ℕ} (a m : ℤ) (r : ℕ), IsCoprime m 2 → IsCoprime (2^r*m) a →
    ∀ (c : ℤ), c ≠ 0 → ∀ (u : Vec d), (∃ h : Vec d, h ⬝ᵥ u = 1) →
      ((∃ w : Step d, readout.readout () ⟨d,a,m,r,c,u⟩ w=0) ↔
        m^2 ∣ (u ⬝ᵥ u) ∧ (5≤d ∨ r≤offset d))

private theorem initial_fails : ¬ arena.Law initialPairing := by
  intro law
  exact initial_contradiction ((law 1 1 1 oddFixture copFixture 1 (by decide) seed
    ⟨dual,by decide⟩).mpr (by decide))

private theorem word_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨fixture,rankOneGate 0 dual,rankOneGate (-1) dual,?_⟩
  change overlap 1 2 ((1:ℤ) • seed) [rankOneGate 0 dual] ≠ overlap 1 2 ((1:ℤ) • seed) [rankOneGate (-1) dual]
  decide

def evidence : Registration arena (type_of% @one_gate_dimension_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨one_gate_dimension_iff,initialPairing,initial_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual initialPairing initial_fails
  dependence := word_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@one_gate_dimension_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Dynamics.DyadicEchoDimensions.one.unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.DyadicEchoDimensions.one.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ q w => overlap q.2.1 (2^q.2.2.2.1*q.2.2.1) (q.2.2.2.2.1 • q.2.2.2.2.2) [w]) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.DyadicEchoDimensions
    definition := none
    coordinates := #[0,1,2,3,6,8]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","fn","arg","arg","body","fn","arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end one
end
end Reg.D5.S3.Quantum.Dynamics.DyadicEchoDimensions
