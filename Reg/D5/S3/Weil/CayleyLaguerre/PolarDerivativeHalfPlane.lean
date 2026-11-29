import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane

open Polynomial
open _root_.D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ[X] × ℝ[X] × ℂ) (fun _ => ℂ × ℂ)

def actual : Realization signature :=
  realize signature (fun _ _ v =>
    ((v.1.map (algebraMap ℝ ℂ)).eval v.2.2,
      (polarCompanion v.1 v.2.1).eval v.2.2)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0, 1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ p q : ℝ[X],
    (∀ z : ℂ, (R.readout () () (p, q, z)).2 = 0 → 0 ≤ z.im) →
      ∀ z : ℂ, (R.readout () () (p, q, z)).1 = 0 → z.im = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (0 : ℝ[X]) (0 : ℝ[X]) (by
    intro z hz
    change (1 : ℂ) = 0 at hz
    norm_num at hz) Complex.I rfl
  norm_num at he

def family : Registration arena (type_of% polar_companion_hyperbolic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨polar_companion_hyperbolic, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0, 0, 0), (1, 0, 0), ?_⟩
    simp [actual, realize, polarCompanion]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@polar_companion_hyperbolic) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane.polar_companion_hyperbolic.__information_unit
  realizationName := `Reg.D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end
end Reg.D5.S3.Weil.CayleyLaguerre.PolarDerivativeHalfPlane
