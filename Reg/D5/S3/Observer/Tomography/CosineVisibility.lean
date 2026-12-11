import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Observer.Tomography.CosineVisibility

namespace Reg.D5.S3.Observer.Tomography.CosineVisibility

open _root_.D5.S3.Observer.Tomography.CosineVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature where
  Params := Σ _ : ℕ, ℝ
  State p := Fin (4*p.1) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p obs => visibilityEstimate p.2 obs) Empty.elim

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) Empty.elim

def arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (θ w : Fin m → ℝ) (_normalized : ∑ l, w l = 1)
    (u ε : ℝ) (_hu : u ∈ Set.Icc (-1) 1) (obs : Fin (4*m) → ℝ)
    (_hobs : ∀ i, |obs i - cosineReading θ w u (i.val+1)| ≤ ε),
      |R.readout () ⟨m, ε⟩ obs - u| ≤ min (4 * (m : ℝ) * ε) 1

private theorem unit_observation_fits (u : ℝ) (i : Fin (4*1)) :
    |u - cosineReading (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) u (i.val+1)| ≤ 0 := by
  simp [cosineReading]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1) (by simp)
    1 0 ⟨by norm_num, by norm_num⟩ (fun _ => 1) (unit_observation_fits 1)
  norm_num [rejected, realize] at bad

private theorem estimate_exact_on_unit_phase (u : ℝ) (hu : u ∈ Set.Icc (-1) 1) :
    visibilityEstimate (m := 1) 0 (fun _ => u) = u := by
  have h := visibilityEstimate_error (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)
    (by simp) u 0 hu (fun _ => u) (unit_observation_fits u)
  have zero : |visibilityEstimate (m := 1) 0 (fun _ => u) - u| ≤ 0 := by simpa using h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm zero (abs_nonneg _)))

def family : Registration arena (type_of% (@visibilityEstimate_error)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@visibilityEstimate_error, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨1, 0⟩, (fun _ => -1), (fun _ => 1), ?_⟩
    change visibilityEstimate (m := 1) 0 (fun _ => -1) ≠ visibilityEstimate (m := 1) 0 (fun _ => 1)
    rw [estimate_exact_on_unit_phase (-1) ⟨by norm_num, by norm_num⟩,
      estimate_exact_on_unit_phase 1 ⟨by norm_num, by norm_num⟩]
    norm_num

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@visibilityEstimate_error) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Observer.Tomography.CosineVisibility.visibilityEstimate_error.__information_unit
  realizationName := `Reg.D5.S3.Observer.Tomography.CosineVisibility.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p obs => visibilityEstimate p.2 obs) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Tomography.CosineVisibility
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms family
#print axioms registration

end
end CosineVisibility
