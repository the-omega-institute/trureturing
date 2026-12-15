import LeanInformationAuditInterface.Contract.Registration
import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Tomography.MUB.HallNicoaraIsolatedDefect
import Reg.Support.SingleDependentReadout

/-! Observe dephasedness at the matrix operand of the full existence claim. -/

namespace Reg.D5.S3.Quantum.Tomography.MUB.HallNicoaraIsolatedDefect

open _root_.HallNicoaraIsolatedDefect
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open private IsDephased HasPositiveDefect IsIsolated from
  D5.S3.Quantum.Tomography.MUB.HallNicoaraIsolatedDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Fin (n + 1) → Fin (n + 1) → ℂ) (fun _ => Bool)

def actual : Realization signature :=
  realize signature (fun _ _ H => @decide (IsDephased H) (Classical.propDecidable _))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∃ (n : ℕ) (H : Fin (n + 1) → Fin (n + 1) → ℂ),
    R.readout () n H = true ∧ HasPositiveDefect H ∧ IsIsolated H

theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨n, H, h, _⟩
  exact Bool.noConfusion h

theorem dependence : ObservationalDependence signature actual := by
  intro i
  let ones : Fin (0 + 1) → Fin (0 + 1) → ℂ := fun _ _ => 1
  let zeros : Fin (0 + 1) → Fin (0 + 1) → ℂ := fun _ _ => 0
  have h₁ : IsDephased ones := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ones]
    · intro i j
      have hij : i = j := by
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        omega
      simp [ones, hij]
    · simp [ones]
    · simp [ones]
  have h₀ : ¬ IsDephased zeros := by
    intro h
    have hz := h.1 0 0
    norm_num [zeros] at hz
  refine ⟨0, ones, zeros, ?_⟩
  simp [actual, realize, h₀, h₁]

private theorem law_equiv : arena.Law actual ↔ claim := by
  simp [actual, realize, claim]

def source_registration : Registration arena claim where
  actual := actual
  bridge := law_equiv.symm
  variation := ⟨law_equiv.mpr result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.HallNicoaraIsolatedDefect.result)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Tomography.MUB.HallNicoaraIsolatedDefect.unit
  realizationName := `Reg.D5.S3.Quantum.Tomography.MUB.HallNicoaraIsolatedDefect.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ H => @decide (IsDephased H) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Tomography.MUB.HallNicoaraIsolatedDefect
    definition := some {
      owner := `D5.S3.Quantum.Tomography.MUB.HallNicoaraIsolatedDefect
      name := `HallNicoaraIsolatedDefect.claim
      path := #[] }
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Quantum.Tomography.MUB.HallNicoaraIsolatedDefect
