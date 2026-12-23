import D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The selected real-part observation retains the whole large-prime telescope. -/

noncomputable section
open _root_.D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)
def actual : Realization signature :=
  realize signature (fun _ _ z => z.re) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ} (hp : p.Prime) (hlarge : 5000000 ≤ p),
    (23 / 50 : ℝ) * p ≤ R.readout () ()
      (_root_.D5.S3.Arith.PrimitiveRoot.CharacterSieve.smoothedCharacterSum p 1)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (p := 5000011) (by norm_num) (by norm_num)
  change (23 / 50 : ℝ) * 5000011 ≤ -1 at he
  norm_num at he
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by norm_num [actual, realize]⟩
def family :
    Registration arena (type_of% @principal_smoothedCharacterSum_large) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@principal_smoothedCharacterSum_large, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected (rejected_law)
  dependence := dependence
def audit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@principal_smoothedCharacterSum_large) (Realization signature) Unit Unit where
  unitName := ((`D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower).str
    "principal_smoothedCharacterSum_large").str "__information_unit"
  realizationName := `Reg.D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => z.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
end Reg.D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower

/-! The real-part readout retains the exact principal-character identity. -/

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.Triangular.Principal
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower

namespace PrincipalEquality

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)
def actual : Realization signature :=
  realize signature (fun _ _ z => z.re) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by norm_num [actual, realize]⟩
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ} (hp : p.Prime),
    R.readout () ()
      (_root_.D5.S3.Arith.PrimitiveRoot.CharacterSieve.smoothedCharacterSum p 1) =
        smoothedMangoldt p
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h Nat.prime_two
  change (-1 : ℝ) = smoothedMangoldt 2 at he
  norm_num [smoothedMangoldt, Finset.sum_range_succ] at he

def family : Registration arena (type_of% @principal_smoothedCharacterSum_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@principal_smoothedCharacterSum_eq, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@principal_smoothedCharacterSum_eq) (Realization signature) Unit Unit where
  unitName := ((`D5.S3.Weil.Mertens.IntegratedExplicit.Triangular.Principal).str
    "principal_smoothedCharacterSum_eq").str "__information_unit"
  realizationName :=
    `Reg.D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower.PrincipalEquality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => z.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end PrincipalEquality

end Reg.D5.S3.Arith.PrimitiveRoot.PrincipalTriangleLower
