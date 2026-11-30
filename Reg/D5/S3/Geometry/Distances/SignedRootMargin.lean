import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.Distances.SignedRootMargin

/-! Squared coordinate energy is observed on the full real state space. Replacing every
coordinate energy by zero breaks even the one-dimensional bound at the unit vector. -/

noncomputable section
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Distances.SignedRootMargin

namespace Reg.D5.S3.Geometry.Distances.SignedRootMargin

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ y => y^2) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (x : Fin (n+1) → ℝ) {g : ℝ}, 0 ≤ g → HasMargin x g →
    (∃ σ : Equiv.Perm (Fin (n+1)), Monotone (fun i => |x (σ i)|) ∧
      ∑ i, ((|x (σ i)| - (i.val : ℝ)*g)^2 + ((i.val : ℝ)*g)^2) ≤
        ∑ i, R.readout () () (x i)) ∧
    HasMargin (fun i : Fin (n+1) => (i.val : ℝ)*g) g

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have gap : HasMargin (fun _ : Fin 1 => (1:ℝ)) 0 := by
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  obtain ⟨⟨σ, _, impossible⟩, _⟩ := @h 0 (fun _ => 1) 0 le_rfl gap
  change (∑ i : Fin 1, ((|(1:ℝ)|-(i.val:ℝ)*0)^2 + ((i.val:ℝ)*0)^2)) ≤
    ∑ _ : Fin 1, (0:ℝ) at impossible
  norm_num at impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change (0:ℝ)^2 ≠ 1^2
  norm_num

def source : Registration arena (type_of% (@margin_stability)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@margin_stability, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@margin_stability) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Distances.SignedRootMargin.unit
  realizationName := `Reg.D5.S3.Geometry.Distances.SignedRootMargin.source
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
    owner := `D5.S3.Geometry.Distances.SignedRootMargin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","arg","body","arg","arg","arg","body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn","arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Distances.SignedRootMargin
