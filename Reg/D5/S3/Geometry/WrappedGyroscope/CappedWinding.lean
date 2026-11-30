import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.WrappedGyroscope.CappedWinding

/-! The selected lower sector is the integer part of half the cap. Setting it to zero
breaks feasibility for cap four, independently of any cost comparison. -/

noncomputable section
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.WrappedGyroscope.CappedWinding

namespace Reg.D5.S3.Geometry.WrappedGyroscope.CappedWinding

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ _ y => ⌊y⌋) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (A : ℝ), 0 < A → ∀ (cost : ℝ → ℝ), AntitoneOn cost (Set.Ioi 0) →
    let k := R.readout () () (A/2)
    let r : ℝ := A/2-k
    let b : ℝ := A-min (4*r/3) (4*(1-r))
    (r ≤ 3/4 → Admissible A A b k) ∧
    (3/4 ≤ r → Admissible A b A (k+1)) ∧
    ∀ (x y : ℝ) (m : ℤ), Admissible A x y m → cost A + cost b ≤ cost x + cost y

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have wrong := (law 4 (by norm_num) (fun _ => 0)
    (by intro a ha b hb hab; exact le_rfl)).2.1
  norm_num [erased, Admissible, realize, Reg.Support.SingleDependentReadout.signature] at wrong

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change ⌊(0:ℝ)⌋ ≠ ⌊(1:ℝ)⌋
  simp

def source : Registration arena (type_of% (@capped_winding_optimum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@capped_winding_optimum, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@capped_winding_optimum) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.WrappedGyroscope.CappedWinding.unit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.CappedWinding.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => ⌊y⌋) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.CappedWinding
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.WrappedGyroscope.CappedWinding
