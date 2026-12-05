import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.HalfTurnParityAntichains
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.HalfTurnParityAntichains
open _root_.D5.S3.Observer.Conditioning.HalfTurnParityAntichains
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit


abbrev cubeSignature := SingleDependentReadout.signature Unit (fun _ => Preparation) (fun _ => ℕ)
def measured : Realization cubeSignature :=
  realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e)
def erased : Realization cubeSignature :=
  realize cubeSignature (fun _ _ _ => 36) (fun e => nomatch e)

private theorem depends : ObservationalDependence cubeSignature measured := by
  intro _
  let a := thirdFit 0 0
  let b := thirdFit (1/16) 0
  have aEnough := ((half_turn_noise_threshold a).1 (by norm_num [a,thirdFit])
    (by norm_num [a,thirdFit])).2 (by norm_num [a,thirdFit])
  have bNeeds := ((half_turn_noise_threshold b).1 (by norm_num [b,thirdFit])
    (by norm_num [b,thirdFit])).1
  refine ⟨(), a, b, ?_⟩
  change observed a ≠ observed b
  intro eq
  have yes : 36 ≤ observed b := by rw [← eq]; exact aEnough
  have bad := bNeeds yes
  norm_num [b,thirdFit] at bad

abbrev cubeArena : Arena where
  signature := cubeSignature
  Law observer := ∀ p, thresholdLaw (observer.readout () ()) p

private theorem erased_fails : ¬cubeArena.Law erased := by
  intro law
  let b := thirdFit (1/16) 0
  have wrong := ((law b).1 (by norm_num [b,thirdFit]) (by norm_num [b,thirdFit])).1 (by decide)
  norm_num [b,thirdFit] at wrong

def registrationEvidence : Registration cubeArena (type_of% (@half_turn_noise_threshold)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@half_turn_noise_threshold, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity cubeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@half_turn_noise_threshold) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains.half_turn_noise_threshold.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.HalfTurnParityAntichains.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cubeArena⟩
  objectArena := .source ⟨cubeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of measured circle residuals in the supplied closed angular window.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open _root_.D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits (Word)

abbrev splitSignature :=
  SingleDependentReadout.signature Unit (fun _ => Finset (Word 6)) (fun _ => ℕ)

private def familyCount : Realization splitSignature :=
  realize splitSignature (fun _ _ family => family.card) (fun e => nomatch e)

private def constantCount : Realization splitSignature :=
  realize splitSignature (fun _ _ _ => 36) (fun e => nomatch e)

abbrev splitArena : Arena where
  signature := splitSignature
  Law observer := ∀ family : Finset (Word 6),
    (∀ x ∈ family, ∀ y ∈ family, x ⊆ y → x.card % 2 = y.card % 2 → y.card - x.card < 6 → x=y) →
      observer.readout () () family ≤ 35

private theorem splitErasedFails : ¬splitArena.Law constantCount := by
  intro law
  have h := law ∅ (by simp)
  exact (by decide : ¬36 ≤ 35) h

private theorem splitDepends : ObservationalDependence splitSignature familyCount := by
  intro _
  refine ⟨(), ∅, {∅}, ?_⟩
  change (∅ : Finset (Word 6)).card ≠ ({∅} : Finset (Word 6)).card
  simp

def splitRegistration : Registration splitArena (type_of% (@split_size)) where
  actual := familyCount
  bridge := Iff.rfl
  variation := ⟨@split_size,constantCount,splitErasedFails⟩
  sensitivity := SingleDependentReadout.sensitivity splitArena.Law familyCount constantCount splitErasedFails
  dependence := splitDepends

def splitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@split_size) (Realization splitSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains.split_size.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.HalfTurnParityAntichains.splitRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨splitArena⟩
  objectArena := .source ⟨splitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source splitArena ⟨splitRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize splitSignature (fun _ _ family => family.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The selected readout counts the members of the six-bit family.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open _root_.D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits (Phase)
open scoped symmDiff

abbrev signedStepArena : Arena where
  signature := cubeSignature
  Law observer := ∀ p : Preparation, Fintype.card (Word 6) < 2 * observer.readout () () p →
    ∀ i, ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ‖p.increments i - s • (p.x : Phase)‖ ≤ 2*p.radius

private theorem signedStepErasedFails : ¬signedStepArena.Law erased := by
  intro h
  let p : Preparation := ⟨0,0,0,fun _ => ((1/2:ℝ):Phase)⟩
  have many : Fintype.card (Word 6) < 2 * erased.readout () () p := by
    change Fintype.card (Word 6) < 2 * 36
    decide
  obtain ⟨s,_,bound⟩ := h p many 0
  have dist : ‖((1/2:ℝ):Phase)‖=1/2 := by
    rw [(AddCircle.norm_coe_eq_abs_iff (p:=(1:ℝ)) (by norm_num)).2 (by norm_num)]
    norm_num
  change ‖((1/2:ℝ):Phase) - s • ((0:ℝ):Phase)‖ ≤ 2*(0:ℝ) at bound
  simp only [AddCircle.coe_zero,zsmul_zero,sub_zero,dist,mul_zero] at bound
  norm_num at bound

abbrev weightSignature :=
  SingleDependentReadout.signature Unit (fun _ => Word 6) (fun _ => ℕ)
private def weightRead : Realization weightSignature :=
  realize weightSignature (fun _ _ w => w.card) (fun e => nomatch e)
private def zeroWeight : Realization weightSignature :=
  realize weightSignature (fun _ _ _ => 0) (fun e => nomatch e)
abbrev parityArena : Arena where
  signature := weightSignature
  Law observer := ∀ s x : Word 6, (x ∆ s).card % 2 = (s.card + observer.readout () () x) % 2
private theorem parityErasedFails : ¬parityArena.Law zeroWeight := by
  intro law
  have bad := law ∅ ({0} : Word 6)
  change (({0} : Word 6) ∆ ∅).card % 2 = ((∅ : Word 6).card+0)%2 at bad
  exact (by decide : ¬ (({0} : Word 6) ∆ ∅).card % 2 = ((∅ : Word 6).card + 0) % 2) bad
private theorem weightDepends : ObservationalDependence weightSignature weightRead := by
  intro _
  refine ⟨(),∅,{0},?_⟩
  change (∅ : Word 6).card ≠ ({0} : Word 6).card
  simp

private def zeroHits : Realization cubeSignature :=
  realize cubeSignature (fun _ _ _ => 0) (fun e => nomatch e)
abbrev thirdArena : Arena where
  signature := cubeSignature
  Law observer := ∀ d r : ℝ, ‖((d/3:ℝ):Phase)‖≤r → 36≤observer.readout () () (thirdFit d r)
private theorem thirdErasedFails : ¬thirdArena.Law zeroHits := by
  intro law
  have n := law 0 0 (by simp)
  exact (by decide : ¬36 ≤ 0) n


def signedStepRegistration : Registration signedStepArena (type_of% (@sign_steps)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@sign_steps,erased,signedStepErasedFails⟩
  sensitivity := SingleDependentReadout.sensitivity signedStepArena.Law measured erased signedStepErasedFails
  dependence := depends

def signedStepAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sign_steps) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains.sign_steps.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.HalfTurnParityAntichains.signedStepRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨signedStepArena⟩
  objectArena := .source ⟨signedStepArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signedStepArena ⟨signedStepRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","domain","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def weightParityRegistration : Registration parityArena (type_of% (@orient_parity)) where
  actual := weightRead
  bridge := Iff.rfl
  variation := ⟨@orient_parity,zeroWeight,parityErasedFails⟩
  sensitivity := SingleDependentReadout.sensitivity parityArena.Law weightRead zeroWeight parityErasedFails
  dependence := weightDepends

def weightParityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orient_parity) (Realization weightSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains.orient_parity.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.HalfTurnParityAntichains.weightParityRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨parityArena⟩
  objectArena := .source ⟨parityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source parityArena ⟨weightParityRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize weightSignature (fun _ _ w => w.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg","fn","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def thirdStepRegistration : Registration thirdArena (type_of% (@reaches)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@reaches,zeroHits,thirdErasedFails⟩
  sensitivity := SingleDependentReadout.sensitivity thirdArena.Law measured zeroHits thirdErasedFails
  dependence := depends

def thirdStepAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reaches) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains.reaches.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.HalfTurnParityAntichains.thirdStepRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨thirdArena⟩
  objectArena := .source ⟨thirdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source thirdArena ⟨thirdStepRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.HalfTurnParityAntichains
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.HalfTurnParityAntichains
