import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
open _root_.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
open _root_.D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity (Route pageMass)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev noiseSignature := SingleDependentReadout.signature Experiment (fun e => Fin e.length) (fun _ => ℝ)
def actual : Realization noiseSignature :=
  realize noiseSignature (fun _ e i => measured e i) (fun e => nomatch e)

def erased : Realization noiseSignature :=
  realize noiseSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def w (s : Route 2) : ℝ := if 0∈s then 0 else 1/2
private def input : Experiment := ⟨2,w⟩

private theorem weights (i : Fin 2) : measured input i = if i=0 then 0 else 1 := by
  classical
  have routes : (Finset.univ : Finset (Route 2))={∅,{0},{1},{0,1}} := by decide
  have sum (f : Route 2 → ℝ) : (∑ s, f s) = f ∅ + f {0} + f {1} + f {0,1} := by
    rw [routes]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    ring
  change deletionTV w i = _
  fin_cases i <;> norm_num [deletionTV,w,pageMass,sum]

private theorem depends : ObservationalDependence noiseSignature actual := by
  intro _
  refine ⟨input,(0:Fin 2),(1:Fin 2),?_⟩
  change measured input (0:Fin 2)≠measured input (1:Fin 2)
  rw [weights,weights]
  norm_num

abbrev noiseArena : Arena where
  signature := noiseSignature
  Law observer := ∀ e, noiseLaw e (observer.readout () e)

private theorem erased_fails : ¬noiseArena.Law erased := by
  intro H
  have h := (H input).1 (1:Fin 2)
  change (0:ℝ)=measured input (1:Fin 2) at h
  rw [weights] at h
  norm_num at h

def registrationEvidence : Registration noiseArena (type_of% (@noisy_punctured_parity)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@noisy_punctured_parity, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity noiseArena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@noisy_punctured_parity) (Realization noiseSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.noisy_punctured_parity.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨noiseArena⟩
  objectArena := .source ⟨noiseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source noiseArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize noiseSignature (fun _ e i => measured e i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The state selects which exposure is omitted in the observed deletion law.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace CoareaReadout

open DiscreteCoarea
universe u

abbrev signature := SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => Bool)

def upperRead : Realization signature :=
  realize signature (fun _ t y => decide (t < y)) (fun e => nomatch e)

def lowerRead : Realization signature :=
  realize signature (fun _ t y => decide (y < t)) (fun e => nomatch e)

def erasedPredicate : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private theorem upperDepends : ObservationalDependence signature upperRead := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  norm_num [upperRead, realize]

private theorem lowerDepends : ObservationalDependence signature lowerRead := by
  intro _
  refine ⟨0, 0, -1, ?_⟩
  norm_num [lowerRead, realize]

abbrev UpperArena : Arena where
  signature := signature
  Law q := ∀ {X : Type u} [Fintype X] {f : X → ℝ} {t : ℝ} {x : X},
    x ∈ strictUpper f t ↔ q.readout () t (f x) = true

private theorem zeroUpperFails : ¬UpperArena.{u}.Law erasedPredicate := by
  intro law
  have h := @law (ULift.{u} Unit) _ (fun _ => (1 : ℝ)) 0 ⟨()⟩
  have positive : (⟨()⟩ : ULift.{u} Unit) ∈ strictUpper (fun _ => (1 : ℝ)) 0 := by
    rw [mem_strictUpper]
    norm_num
  have impossible := h.mp positive
  simp [erasedPredicate, realize] at impossible

def UpperEvidence : Registration UpperArena.{u} (type_of% (@mem_strictUpper.{u})) where
  actual := upperRead
  bridge := by simp [upperRead, realize]
  variation := ⟨by simp [upperRead, realize], erasedPredicate, zeroUpperFails⟩
  sensitivity := SingleDependentReadout.sensitivity UpperArena.{u}.Law upperRead erasedPredicate zeroUpperFails
  dependence := upperDepends

def UpperAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_strictUpper.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.DiscreteCoarea.mem_strictUpper.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.CoareaReadout.UpperEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨UpperArena.{u}⟩
  objectArena := .source ⟨UpperArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source UpperArena.{u} ⟨UpperEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ t y => decide (t < y)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev LowerArena : Arena where
  signature := signature
  Law q := ∀ {X : Type u} [Fintype X] {f : X → ℝ} {t : ℝ} {x : X},
    x ∈ strictLower f t ↔ q.readout () t (f x) = true

private theorem zeroLowerFails : ¬LowerArena.{u}.Law erasedPredicate := by
  intro law
  have h := @law (ULift.{u} Unit) _ (fun _ => (-1 : ℝ)) 0 ⟨()⟩
  have positive : (⟨()⟩ : ULift.{u} Unit) ∈ strictLower (fun _ => (-1 : ℝ)) 0 := by
    rw [mem_strictLower]
    norm_num
  have impossible := h.mp positive
  simp [erasedPredicate, realize] at impossible

def LowerEvidence : Registration LowerArena.{u} (type_of% (@mem_strictLower.{u})) where
  actual := lowerRead
  bridge := by simp [lowerRead, realize]
  variation := ⟨by simp [lowerRead, realize], erasedPredicate, zeroLowerFails⟩
  sensitivity := SingleDependentReadout.sensitivity LowerArena.{u}.Law lowerRead erasedPredicate zeroLowerFails
  dependence := lowerDepends

def LowerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_strictLower.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.DiscreteCoarea.mem_strictLower.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.CoareaReadout.LowerEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨LowerArena.{u}⟩
  objectArena := .source ⟨LowerArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LowerArena.{u} ⟨LowerEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ t y => decide (y < t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev NonnegArena : Arena where
  signature := signature
  Law q := ∀ {X : Type u} [Fintype X] {f : X → ℝ} {t : ℝ} {x : X},
    x ∈ nonnegLevel f t ↔ 0 ≤ t ∧ q.readout () t (f x) = true

private theorem zeroNonnegFails : ¬NonnegArena.{u}.Law erasedPredicate := by
  intro law
  have h := @law (ULift.{u} Unit) _ (fun _ => (1 : ℝ)) 0 ⟨()⟩
  have positive : (⟨()⟩ : ULift.{u} Unit) ∈ nonnegLevel (fun _ => (1 : ℝ)) 0 := by
    rw [mem_nonnegLevel]
    norm_num
  have impossible := h.mp positive
  simp [erasedPredicate, realize] at impossible

def NonnegEvidence : Registration NonnegArena.{u} (type_of% (@mem_nonnegLevel.{u})) where
  actual := upperRead
  bridge := by simp [upperRead, realize]
  variation := ⟨by simp [upperRead, realize], erasedPredicate, zeroNonnegFails⟩
  sensitivity := SingleDependentReadout.sensitivity NonnegArena.{u}.Law upperRead erasedPredicate zeroNonnegFails
  dependence := upperDepends

def NonnegAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_nonnegLevel.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.DiscreteCoarea.mem_nonnegLevel.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.CoareaReadout.NonnegEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨NonnegArena.{u}⟩
  objectArena := .source ⟨NonnegArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source NonnegArena.{u} ⟨NonnegEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ t y => decide (t < y)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoareaReadout

end Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
