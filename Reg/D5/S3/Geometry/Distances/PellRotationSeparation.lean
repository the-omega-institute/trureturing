import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.Distances.PellRotationSeparation

/-! The cap readout squares the denominator in the attaining family. Erasing its output breaks the exact distance already at the initial Gaussian spinor. -/

noncomputable section
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Distances.PellRotationSeparation

namespace Reg.D5.S3.Geometry.Distances.PellRotationSeparation

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ y => y^2) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ D m n c : ℕ, m ≤ D → n ≤ D → Odd (m*n) → c^2 ≤ 2*(m*n) →
      4/(D:ℚ)^2 ≤ 4/((m*n:ℕ):ℚ) ∧ 4/((m*n:ℕ):ℚ) ≤ gap m n c ∧
        (gap m n c = 4/(D:ℚ)^2 ↔ m=D ∧ n=D ∧ c^2+1=2*D^2)) ∧
    (∀ j : ℕ, let (a,b) := pair j
     let d := a^2+b^2
     let c := a^2+2*a*b-b^2
     (j:ℤ)+1 ≤ d ∧ Odd d ∧ (a^2-2*a*b-b^2)^2=1 ∧ c^2+1=2*d^2 ∧
       frobeniusSq (turn a b) (turn (a+b) (a-b)) = 4/(R.readout () () (d:ℚ)))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h.2 0).2.2.2.2
  change frobeniusSq (turn 1 0) (turn (1+0) (1-0)) = (4:ℚ)/0 at bad
  norm_num [frobeniusSq, turn] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change (0:ℚ)^2 ≠ 1^2
  norm_num

def source : Registration arena (type_of% (@sharp_odd_cap)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_odd_cap, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_odd_cap) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Distances.PellRotationSeparation.unit
  realizationName := `Reg.D5.S3.Geometry.Distances.PellRotationSeparation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => y^2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Distances.PellRotationSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn","arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Distances.PellRotationSeparation
