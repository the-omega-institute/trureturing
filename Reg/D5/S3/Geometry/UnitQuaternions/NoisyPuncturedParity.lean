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


namespace WalshReadout
open _root_.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.Walsh (character character_sq character_tau character_compl)
open _root_.D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity (toggle)

abbrev signature := SingleDependentReadout.signature ℕ (fun m => Route m) (fun m => Route m → ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ A => character A) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, ∅, {0}, ?_⟩
  intro eq
  have distinct := congrFun eq ({0} : Route 1)
  change character (∅ : Route 1) {0} = character ({0} : Route 1) {0} at distinct
  norm_num [character] at distinct

namespace Square

abbrev arena : Arena where
  signature := signature
  Law q := ∀ {m : ℕ} (A x : Route m), q.readout () m A x ^ 2 = 1

private theorem erasedFails : ¬arena.Law erased := by
  intro law
  have eq := law (∅ : Route 0) ∅
  change (0 : ℝ)^2=1 at eq
  norm_num at eq

def evidence : Registration arena (type_of% (@character_sq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@character_sq, erased, erasedFails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erasedFails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@character_sq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.Walsh.character_sq.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.WalshReadout.Square.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => character A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn","arg","fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Square

namespace Flip

abbrev arena : Arena where
  signature := signature
  Law q := ∀ {m : ℕ} (A x : Route m) (i : Fin m),
    q.readout () m A (toggle i x) = if i ∈ A then -character A x else character A x

private theorem erasedFails : ¬arena.Law erased := by
  intro law
  have eq := law (∅ : Route 1) ∅ (0 : Fin 1)
  change (0 : ℝ) = if (0 : Fin 1) ∈ (∅ : Route 1) then -character (∅ : Route 1) ∅ else character (∅ : Route 1) ∅ at eq
  norm_num [character] at eq

def evidence : Registration arena (type_of% (@character_tau)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@character_tau, erased, erasedFails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erasedFails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@character_tau) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.Walsh.character_tau.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.WalshReadout.Flip.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => character A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Flip

namespace Complement

abbrev arena : Arena where
  signature := signature
  Law q := ∀ {m : ℕ} (A x : Route m), q.readout () m A xᶜ = (-1 : ℝ)^A.card * character A x

private theorem erasedFails : ¬arena.Law erased := by
  intro law
  have eq := law (∅ : Route 0) ∅
  change (0 : ℝ) = (-1 : ℝ)^(∅ : Route 0).card * character (∅ : Route 0) ∅ at eq
  norm_num [character] at eq


def evidence : Registration arena (type_of% (@character_compl)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@character_compl, erased, erasedFails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erasedFails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@character_compl) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.Walsh.character_compl.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.WalshReadout.Complement.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => character A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Complement

end WalshReadout

namespace CutSpectrum

abbrev signature := SingleDependentReadout.signature ℕ (fun m => Finset (Route m)) (fun m => Route m → ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ A => cutCoefficient A) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law q := ∀ {m : ℕ} (A : Finset (Route m)), cutSpectrumLaw A (q.readout () m A)

private theorem depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, (∅ : Finset (Route 0)), ({∅} : Finset (Route 0)), ?_⟩
  intro eq
  have values := congrFun eq (∅ : Route 0)
  change cutCoefficient (∅ : Finset (Route 0)) ∅ = cutCoefficient ({∅} : Finset (Route 0)) ∅ at values
  rw [(cut_walsh_spectrum (∅ : Finset (Route 0))).2.2.1,
    (cut_walsh_spectrum ({∅} : Finset (Route 0))).2.2.1] at values
  norm_num at values

private theorem erasedFails : ¬arena.Law erased := by
  intro law
  have constantMode := (law (∅ : Finset (Route 0))).2.2.1
  change (0:ℝ) = 2*((∅ : Finset (Route 0)).card:ℝ)-(2:ℝ)^0 at constantMode
  norm_num at constantMode

def evidence : Registration arena (type_of% (@cut_walsh_spectrum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cut_walsh_spectrum, erased, erasedFails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erasedFails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cut_walsh_spectrum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.cut_walsh_spectrum.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.CutSpectrum.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => cutCoefficient A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CutSpectrum


namespace TranslationReadout

abbrev translationArena : Arena where
  signature := noiseSignature
  Law observer := ∀ e, translationLaw e (observer.readout () e)

private theorem erased_fails : ¬translationArena.Law erased := by
  intro H
  have realEdge := (twist_translation_readout input).2.2.1 (1 : Fin 2)
  have zeroEdge := (H input).2.2.1 (1 : Fin 2)
  change _ = 4 * (0 : ℝ) at zeroEdge
  have impossible := realEdge.symm.trans zeroEdge
  rw [weights] at impossible
  norm_num at impossible

def registrationEvidence : Registration translationArena (type_of% (@twist_translation_readout)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@twist_translation_readout, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity translationArena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twist_translation_readout) (Realization noiseSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.twist_translation_readout.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.TranslationReadout.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨translationArena⟩
  objectArena := .source ⟨translationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source translationArena ⟨registrationEvidence⟩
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

end TranslationReadout

end Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
