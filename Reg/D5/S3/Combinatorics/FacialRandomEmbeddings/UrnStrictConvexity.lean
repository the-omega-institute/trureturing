import D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization signature :=
  realize signature (fun _ _ n => knotAmbient n) (fun e => nomatch e)
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, n ≤ R.readout () () n
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have e := h 1
  change (1 : ℕ) ≤ 0 at e
  exact Nat.not_succ_le_zero _ e
private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change knotAmbient 0 ≠ knotAmbient 1
  norm_num [knotAmbient, pellKnot]
def ambientFamily : Registration arena (type_of% @knotAmbient_ge) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨knotAmbient_ge, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def ambientRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@knotAmbient_ge) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity.ambientUnit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity.ambientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨ambientFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => knotAmbient n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "arg"], stateBinder := 0
        functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev growSig : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def growActual : Realization growSig :=
  realize growSig (fun _ _ n => knotAmbient n) (fun e => nomatch e)
private def growRejected : Realization growSig :=
  realize growSig (fun _ _ _ => knotAmbient 1) (fun e => nomatch e)
private abbrev growArena : Arena where
  signature := growSig
  Law R := ∀ n : ℕ, R.readout () () n < knotAmbient (n+1)
private theorem growRejectedLaw : ¬ growArena.Law growRejected := by
  intro h
  have e := h 0
  change knotAmbient 1 < knotAmbient 1 at e
  exact (lt_irrefl _) e
private theorem growDependence : ObservationalDependence growSig growActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change knotAmbient 0 ≠ knotAmbient 1
  norm_num [knotAmbient, pellKnot]
def growthFamily : Registration growArena (type_of% @knotAmbient_grows) where
  actual := growActual
  bridge := Iff.rfl
  variation := ⟨knotAmbient_grows, growRejected, growRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity growArena.Law growActual growRejected growRejectedLaw
  dependence := growDependence

def growthRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@knotAmbient_grows) (Realization growSig) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity.growthUnit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity.growthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨growArena⟩
  objectArena := .source ⟨growArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source growArena ⟨growthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize growSig (fun _ _ n => knotAmbient n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity
    definition := none
    coordinates := #[]
    readouts := #[
      { path :=  #["body", "fn", "arg"], stateBinder := 0
        functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnStrictConvexity
