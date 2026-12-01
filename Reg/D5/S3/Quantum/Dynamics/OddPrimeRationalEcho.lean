import D5.S3.Quantum.Dynamics.OddPrimeRationalEcho
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.LinearAlgebra.Matrix.Notation

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Quantum.Dynamics.OddPrimeRationalEcho
open Matrix LeanInformationAudit
open scoped BigOperators Matrix

namespace Reg.D5.S3.Quantum.Dynamics.OddPrimeRationalEcho

private def rawControl : Mat 4 := !![1,-1,-1,1; -1,1,-1,1; 1,1,-1,-1; 1,1,1,1]
private def phaseAxis : Mat 4 := !![0,-1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,1,0]
private def input : Vec 4 := ![1,1,-1,1]
private def gate : Step 4 := ⟨rawControl, phaseAxis, 2, by decide⟩
private def straight : Step 4 := ⟨1, phaseAxis, 0, by decide⟩

private theorem direct_return : (paths 4 3 input [gate, gate]).1 = ![0,0,0,8] := by decide
private theorem broken_return : (paths 4 3 input [gate, gate]).2 = ![-648,1152,-1152,2048] := by decide

/-- With a unit denominator the two returns form a quarter turn. -/
private theorem unit_height : (paths 1 1 input [straight,straight]).1 ⬝ᵥ
    (paths 1 1 input [straight,straight]).2 = 0 := by decide

abbrev settings := Σ d : ℕ, Σ _ : ℤ, Σ _ : ℤ, Vec d

abbrev signature : Signature where
  Params := settings
  State q := List (Step q.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def fullOverlap (q : settings) (w : List (Step q.1)) : ℤ :=
  let r := paths q.2.1 q.2.2.1 q.2.2.2 w
  r.1 ⬝ᵥ r.2

/-- A detector that omits the final coordinate of the terminal overlap. -/
def truncatedOverlap (q : settings) (w : List (Step q.1)) : ℤ :=
  let r := paths q.2.1 q.2.2.1 q.2.2.2 w
  ∑ i : Fin q.1, if i.val + 1 < q.1 then r.1 i * r.2 i else 0

noncomputable section

def actual : Realization signature :=
  realize signature (fun _ q w => fullOverlap q w) (fun e => nomatch e)

def truncated : Realization signature :=
  realize signature (fun _ q w => truncatedOverlap q w) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law r := ∀ {d : ℕ} (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (a b : ℤ), ¬ (p : ℤ) ∣ a → (p : ℤ) ∣ b →
    ∀ (v : Vec d) (s : ℕ), v ⬝ᵥ v = (2 : ℤ)^s →
    ∀ (w : List (Step d)), r.readout () ⟨d,a,b,v⟩ w ≠ 0

private theorem two_word_overlap : fullOverlap ⟨4,4,3,input⟩ [gate,gate] = 16384 := by decide

private theorem truncated_fails : ¬ arena.Law truncated := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact h 3 (by decide) 4 3 (by decide) (by decide) input 2 (by decide) [gate,gate] (by decide)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨4,4,3,input⟩, [], [gate,gate], ?_⟩
  change fullOverlap ⟨4,4,3,input⟩ [] ≠ fullOverlap ⟨4,4,3,input⟩ [gate,gate]
  rw [two_word_overlap]
  decide

def evidence : Registration arena (type_of% @odd_prime_overlap_ne_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨odd_prime_overlap_ne_zero, truncated, truncated_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual truncated truncated_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@odd_prime_overlap_ne_zero) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Dynamics.OddPrimeRationalEcho.unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.OddPrimeRationalEcho.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ q w => fullOverlap q w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OddPrimeRationalEcho
    definition := none
    coordinates := #[0, 4, 5, 8]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","fn","arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Dynamics.OddPrimeRationalEcho
