import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.CornerTransport
import Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution

/-! Source-bound readouts for the Bell-diagonal CHSH corner slices. -/

namespace Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.CornerTransport

open _root_.D5.S3.Quantum.Entanglement.BellDiagonalCHSH
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open MeasureTheory
open _root_.D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (concurrence)

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution (signature actual zeroReadout source_registration)

abbrev intrinsicArena : Arena where
  signature := signature
  Law R := ∀ c r : ℝ,
    R.readout () c r = volume.real (intrinsic c '' (slice c ∩ {p | score c p ≤ r})) /
      volume.real (intrinsic c '' slice c)

private theorem zero_intrinsic_fails : ¬ intrinsicArena.Law zeroReadout := by
  intro h
  obtain ⟨c, r, s, hrs⟩ := source_registration.dependence ()
  have hzero (t : ℝ) : cdf c t = 0 := (cdf_eq_intrinsic c t).trans (h c t).symm
  exact hrs ((hzero r).trans (hzero s).symm)

def intrinsicSource : Registration intrinsicArena (type_of% cdf_eq_intrinsic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cdf_eq_intrinsic, zeroReadout, zero_intrinsic_fails⟩
  sensitivity := sensitivity intrinsicArena.Law actual zeroReadout zero_intrinsic_fails
  dependence := source_registration.dependence

def intrinsicAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cdf_eq_intrinsic) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.CornerTransport.intrinsicUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.CornerTransport.intrinsicSource
  realizationSource := none
  generated := false
  arena := .source ⟨intrinsicArena⟩
  objectArena := .source ⟨intrinsicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source intrinsicArena ⟨intrinsicSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c r => cdf c r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.CornerTransport
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev concurrenceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 4 → ℝ) (fun _ => ℝ)

def actualConcurrence : Realization concurrenceSignature :=
  realize concurrenceSignature (fun _ _ w => concurrence w) (fun e => nomatch e)

private def zeroConcurrence : Realization concurrenceSignature :=
  realize concurrenceSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev signedArena : Arena where
  signature := concurrenceSignature
  Law R := ∀ (j : Fin 4) {c x y z : ℝ}, 0 < c →
    let w := weights ((sign j).1*x) ((sign j).2.1*y) ((sign j).2.2*z)
    ((∀ i, 0 ≤ w i) ∧ R.readout () () w = c ∧
      w j = Finset.univ.sup' Finset.univ_nonempty w) ↔
    c ≤ x ∧ c ≤ y ∧ c ≤ z ∧ x+y+z = 1+2*c

private theorem zero_concurrence_fails : ¬ signedArena.Law zeroConcurrence := by
  intro h
  have hz := (h 0 (c := 1/2) (x := 1) (y := 1/2) (z := 1/2) (by norm_num)).mpr
    (by norm_num)
  have hc : (0 : ℝ) = 1/2 := hz.2.1
  norm_num at hc

private theorem concurrenceDependence :
    ObservationalDependence concurrenceSignature actualConcurrence := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  let w (t : ℝ) := weights ((sign 0).1*1) ((sign 0).2.1*t) ((sign 0).2.2*t)
  refine ⟨(), w (1/2), w (1/4), ?_⟩
  change concurrence (w (1/2)) ≠ concurrence (w (1/4))
  have h₁ : concurrence (w (1/2)) = 1/2 :=
    ((signed_slice_iff 0 (c := 1/2) (x := 1) (y := 1/2) (z := 1/2)
      (by norm_num)).mpr (by norm_num)).2.1
  have h₂ : concurrence (w (1/4)) = 1/4 :=
    ((signed_slice_iff 0 (c := 1/4) (x := 1) (y := 1/4) (z := 1/4)
      (by norm_num)).mpr (by norm_num)).2.1
  rw [h₁, h₂]
  norm_num

def signedSource : Registration signedArena (type_of% @signed_slice_iff) where
  actual := actualConcurrence
  bridge := Iff.rfl
  variation := ⟨signed_slice_iff, zeroConcurrence, zero_concurrence_fails⟩
  sensitivity := sensitivity signedArena.Law actualConcurrence zeroConcurrence
    zero_concurrence_fails
  dependence := concurrenceDependence

def signedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_slice_iff) (Realization concurrenceSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.CornerTransport.signedUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.CornerTransport.signedSource
  realizationSource := none
  generated := false
  arena := .source ⟨signedArena⟩
  objectArena := .source ⟨signedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signedArena ⟨signedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize concurrenceSignature (fun _ _ w => concurrence w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.CornerTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.CornerTransport
