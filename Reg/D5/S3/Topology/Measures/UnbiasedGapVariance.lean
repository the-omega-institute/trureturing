import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Topology.Measures.UnbiasedGapVariance

noncomputable section
open Finset
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Measures.UnbiasedGapVariance

namespace Reg.D5.S3.Topology.Measures.UnbiasedGapVariance



abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : Finset ℝ, ℝ → ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ q x => squaredError q.1 q.2 x) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (G : Finset ℝ) (p : ℝ → ℝ) (x a b : ℝ)
    (_hab : a < b) (_ha : a ∈ G) (_hb : b ∈ G) (_hgap : ∀ y ∈ G, y ≤ a ∨ b ≤ y)
    (_hax : a ≤ x) (_hxb : x ≤ b) (_hp : ∀ y ∈ G, 0 ≤ p y)
    (_hm : ∑ y ∈ G, p y = 1) (_hx : ∑ y ∈ G, p y*y = x),
    R.readout () ⟨G,p⟩ x = (x-a)*(b-x) + ∑ y ∈ G, p y*((y-a)*(y-b)) ∧
    (x-a)*(b-x) ≤ squaredError G p x ∧
    (squaredError G p x = (x-a)*(b-x) ↔ ∀ y ∈ G, p y = adjacent a b x y) ∧
    sharedSquare x - ∑ y ∈ G, p y*sharedSquare y = 8/9*squaredError G p x ∧
    (∀ y, 0 ≤ adjacent a b x y) ∧
    (∑ y ∈ G, adjacent a b x y) = 1 ∧ (∑ y ∈ G, adjacent a b x y*y) = x ∧
    squaredError G (adjacent a b x) x = (x-a)*(b-x)

private theorem erased_fails : ¬ arena.Law erased := by
  classical
  intro h
  let G : Finset ℝ := {0,1}
  let p : ℝ → ℝ := fun _ => 1/2
  have bad := (h G p (1/2) 0 1 (by norm_num) (by simp [G]) (by simp [G])
    (by intro y hy; simp [G] at hy; rcases hy with rfl | rfl <;> norm_num)
    (by norm_num) (by norm_num) (by intros; norm_num [p])
    (by norm_num [G,p]) (by norm_num [G,p])).1
  change (0:ℝ) = _ at bad
  norm_num [G,p] at bad

private theorem dependence : ObservationalDependence signature actual := by
  classical
  intro role
  refine ⟨⟨{0}, fun _ => 1⟩, (0:ℝ), 1, ?_⟩
  change squaredError {0} (fun _ => 1) 0 ≠ squaredError {0} (fun _ => 1) 1
  norm_num [squaredError]

def source : Registration arena (type_of% (@optimal_unbiased_gap)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@optimal_unbiased_gap, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@optimal_unbiased_gap) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Topology.Measures.UnbiasedGapVariance.unit
  realizationName := `Reg.D5.S3.Topology.Measures.UnbiasedGapVariance.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ q x => squaredError q.1 q.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.UnbiasedGapVariance
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Topology.Measures.UnbiasedGapVariance
