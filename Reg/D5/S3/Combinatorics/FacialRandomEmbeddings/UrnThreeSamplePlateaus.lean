import D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus

open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℕ) (fun _ => Count3 → Prop)
private def actual : Realization signature :=
  realize signature (fun _ _ n => UrnHull n) (fun e => nomatch e)
private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ bound : ℕ,
    ∃ n x, bound≤n ∧ R.readout () () n x ∧ UrnHull (n-1) x ∧
      (∀ y, UrnHull n y → tv target x≤tv target y) ∧
      (∀ y, UrnHull (n-1) y → tv target x≤tv target y)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨n,x,_,hf,_⟩ := h 0
  exact hf
private def oneCount : Count3 := ⟨0,1,0,0⟩
private theorem hull3one : UrnHull 3 oneCount := by
  have h := UrnHull.row (n := 3) 1 (by decide)
  have eq : scaled ((3 : ℕ) : ℚ) ((1 : ℕ) : ℚ) = oneCount := by
    apply Count3.ext' <;> norm_num [scaled, raw, c₂, c₃, oneCount]
  simpa only [eq] using h
private theorem hull4cap {x : Count3} (h : UrnHull 4 x) : x.p₁ ≤ (3:ℚ)/4 := by
  induction h with
  | row j hj => interval_cases j <;> norm_num [scaled, raw, c₂, c₃]
  | mix w x y hw hw' hx hy ihx ihy =>
    change w*x.p₁ + (1-w)*y.p₁ ≤ (3:ℚ)/4
    have a := mul_nonneg hw (sub_nonneg.mpr ihx)
    have b := mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr ihy)
    nlinarith only [a,b]
private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),3,4,?_⟩
  intro h
  have h' : UrnHull 3 oneCount = UrnHull 4 oneCount := congrFun h oneCount
  have bad := hull4cap (h' ▸ hull3one)
  norm_num [oneCount] at bad
def family : Registration arena (type_of% @unbounded_exact_tv_plateaus) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨unbounded_exact_tv_plateaus, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@unbounded_exact_tv_plateaus) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus.unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => UrnHull n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev uniqueArena : Arena where
  signature := signature
  Law R := ∀ bound : ℕ,
    ∃ n x, bound≤n ∧ R.readout () () n x ∧ UrnHull (n-1) x ∧
      (∀ y, UrnHull n y → tv target x≤tv target y) ∧
      (∀ y, UrnHull (n-1) y → tv target x≤tv target y) ∧
      (∀ y, UrnHull n y → tv target y≤tv target x → y=x) ∧
      (∀ y, UrnHull (n-1) y → tv target y≤tv target x → y=x)
private theorem uniqueRejectedLaw : ¬ uniqueArena.Law rejected := by
  intro h
  obtain ⟨n,x,_,hf,_⟩ := h 0
  exact hf
def uniqueFamily : Registration uniqueArena (type_of% @unbounded_unique_tv_plateaus) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨unbounded_unique_tv_plateaus, rejected, uniqueRejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    uniqueArena.Law actual rejected uniqueRejectedLaw
  dependence := dependence

def uniqueRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@unbounded_unique_tv_plateaus) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus.uniqueUnit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus.uniqueFamily
  realizationSource := none
  generated := false
  arena := .source ⟨uniqueArena⟩
  objectArena := .source ⟨uniqueArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniqueArena ⟨uniqueFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => UrnHull n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus
