import D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.LinearAlgebra.Matrix.Notation

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Quantum.Dynamics.OddPrimeRationalEcho
open D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion
open Matrix LeanInformationAudit
open scoped Matrix

namespace Reg.D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion

abbrev Settings := Σ d : ℕ, Σ _ : ℤ, Σ _ : ℤ, Σ _ : ℤ, Vec d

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
  realize signature (fun _ q w => overlap q.2.1 q.2.2.1 (q.2.2.2.1 • q.2.2.2.2) w) (fun e => nomatch e)

/-- A detector that samples the inner product at time zero and ignores the gates. -/
def initialPairing : Realization signature := realize signature
  (fun _ q _ => (q.2.2.2.1 • q.2.2.2.2) ⬝ᵥ (q.2.2.2.1 • q.2.2.2.2)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law r := ∀ {d : ℕ} (a b : ℤ), IsCoprime b a → IsCoprime b 2 →
    ∀ (c : ℤ), c ≠ 0 → ∀ (u : Vec d), (∃ h : Vec d, h ⬝ᵥ u = 1) →
      ((∃ w : List (Step d), r.readout () ⟨d,a,b,c,u⟩ w = 0) ↔ b^2 ∣ (u ⬝ᵥ u))

private def seed : Vec 3 := ![1,2,2]
private def dual : Vec 3 := ![1,0,0]
private def fixture : Settings := ⟨3,1,3,1,seed⟩

private theorem initial_fails : ¬ arena.Law initialPairing := by
  intro law
  have cop : IsCoprime (3:ℤ) 1 := ⟨0,1,by decide⟩
  have odd : IsCoprime (3:ℤ) 2 := ⟨1,-1,by decide⟩
  have h := (law 1 3 cop odd 1 (by decide) seed ⟨dual,by decide⟩).mpr (by decide)
  obtain ⟨w,hw⟩ := h
  change ((1:ℤ) • seed) ⬝ᵥ ((1:ℤ) • seed) = 0 at hw
  exact (by decide : ((1:ℤ) • seed) ⬝ᵥ ((1:ℤ) • seed) ≠ 0) hw

private theorem word_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨fixture, [], [rankOneGate (-1) dual], ?_⟩
  change overlap 1 3 ((1:ℤ) • seed) [] ≠ overlap 1 3 ((1:ℤ) • seed) [rankOneGate (-1) dual]
  decide

def evidence : Registration arena (type_of% @zero_overlap_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨zero_overlap_iff,initialPairing,initial_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual initialPairing initial_fails
  dependence := word_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@zero_overlap_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion.unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion.evidence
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
    (fun _ q w => overlap q.2.1 q.2.2.1 (q.2.2.2.1 • q.2.2.2.2) w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion
    definition := none
    coordinates := #[0,1,2,5,7]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","arg","arg","body","fn","arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev ControlParam := Σ d : ℕ, Step d
abbrev controlSig := Reg.Support.SingleDependentReadout.signature ControlParam
  (fun q => Vec q.1) (fun q => Vec q.1)

def controlled : Realization controlSig :=
  realize controlSig (fun _ q x => q.2.control *ᵥ x) (fun e => nomatch e)
def disconnected : Realization controlSig :=
  realize controlSig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev controlArena : Arena where
  signature := controlSig
  Law R := ∀ {d : ℕ} (g : Step d) (x y : Vec d),
    R.readout () ⟨d,g⟩ x ⬝ᵥ (g.control *ᵥ y) = (2:ℤ)^g.shift * (x ⬝ᵥ y)

private theorem disconnected_fails : ¬controlArena.Law disconnected := by
  intro law
  have test := law (rankOneGate 0 dual) dual dual
  change ((0 : Vec 3) ⬝ᵥ ((1 : Mat 3) *ᵥ dual)) = (2:ℤ)^0 * (dual ⬝ᵥ dual) at test
  exact (by decide : ¬ ((0 : Vec 3) ⬝ᵥ ((1 : Mat 3) *ᵥ dual)) = (2:ℤ)^0 * (dual ⬝ᵥ dual)) test

private theorem depends : ObservationalDependence controlSig controlled := by
  intro _
  refine ⟨⟨3,rankOneGate 0 dual⟩,0,dual,?_⟩
  change ((1 : Mat 3) *ᵥ 0) ≠ (1 : Mat 3) *ᵥ dual
  decide

def controlEvidence : Registration controlArena (type_of% @control_pairing) where
  actual := controlled
  bridge := Iff.rfl
  variation := ⟨control_pairing,disconnected,disconnected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity controlArena.Law controlled disconnected disconnected_fails
  dependence := depends

def gainAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@control_pairing) (Realization controlSig) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion.controlUnit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion.controlEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨controlArena⟩
  objectArena := .source ⟨controlArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source controlArena ⟨controlEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize controlSig (fun _ q x => q.2.control *ᵥ x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion
