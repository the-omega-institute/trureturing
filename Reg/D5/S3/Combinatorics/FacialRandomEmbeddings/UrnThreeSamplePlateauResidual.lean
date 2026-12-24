import D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.DeletionProbe
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus (Count3 scaled blend raw c₂ c₃)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ → Count3)
private def actual : Realization sig :=
  realize sig (fun _ _ n => scaled n) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => ⟨0,0,0,0⟩) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (n k : ℚ) (_hn : 3<n),
    V.readout () () n k = blend (k/n) (scaled (n-1) (k-1)) (scaled (n-1) k)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := congrArg Count3.p₀ (h 4 1 (by norm_num))
  norm_num [rejected,realize,scaled,blend,raw,c₂,c₃] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(),4,5,?_⟩
  intro h
  have he := congrArg Count3.p₀ (congrFun h 1)
  change (scaled 4 1).p₀=(scaled 5 1).p₀ at he
  norm_num [scaled,raw,c₂,c₃] at he

def family : Registration arena (type_of% @_root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.delete_uniform) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.delete_uniform,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.delete_uniform) (Realization sig) Unit Unit where
  unitName := `D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.delete_uniform.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.DeletionProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => scaled n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.DeletionProbe

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.ChordGapProbe
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus (Count3 eval tv mass target)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev Params := Σ _ : ℚ, ℚ
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => Count3) (fun _ => ℚ)
private def actual : Realization sig :=
  realize sig (fun _ p x => eval p.1 p.2 x) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (S B : ℚ) (x y : Count3)
    (_hx : mass x=1) (_hy : mass y=1)
    (_x₀ : x.p₀=target.p₀) (_y₀ : y.p₀=target.p₀)
    (_x₁ : x.p₁=target.p₁) (_y₁ : y.p₁=target.p₁)
    (_x₃ : 0≤x.p₃) (_y₃ : 0≤y.p₃) (_hs : 1<S) (_hz : eval S B y=0),
    tv target x-tv target y = -V.readout () ⟨S,B⟩ x
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 2 (5/14) target target (by norm_num [mass,target]) (by norm_num [mass,target])
    rfl rfl rfl rfl (by norm_num [target]) (by norm_num [target]) (by norm_num) (by norm_num [eval,target])
  norm_num [rejected,realize,tv] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨⟨2,1⟩,⟨0,0,0,0⟩,⟨0,0,1,0⟩,?_⟩
  change eval 2 1 ⟨0,0,0,0⟩ ≠ eval 2 1 ⟨0,0,1,0⟩
  norm_num [eval]

def family : Registration arena (type_of% @_root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.exact_chord_tv_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.exact_chord_tv_gap,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.exact_chord_tv_gap) (Realization sig) Unit Unit where
  unitName := `D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.exact_chord_tv_gap.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.ChordGapProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x => eval p.1 p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.ChordGapProbe


namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.InterveningProbe
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual
open _root_.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus (Count3 UrnHull tv target scaled raw c₂ c₃ literal_scaled)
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
  Law R := ∀ n ∈ ([54707,769285,8255227] : List ℕ),
    ∃ x, R.readout () () n x ∧ UrnHull (n-1) x ∧
      (∀ y, UrnHull n y → tv target x≤tv target y) ∧
      (∀ y, UrnHull (n-1) y → tv target x≤tv target y)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨x,hf,_⟩ := h 54707 (by simp)
  exact hf
private def oneCount : Count3 := ⟨0,1,0,0⟩
private theorem hull3one : UrnHull 3 oneCount := by
  have h : UrnHull 3 (scaled ((3 : ℕ) : ℚ) ((1 : ℕ) : ℚ)) := by
    simpa only [literal_scaled 3 1 (by decide)] using (UrnHull.row (n := 3) 1 (by decide))
  have eq : scaled ((3 : ℕ) : ℚ) ((1 : ℕ) : ℚ) = oneCount := by
    apply Count3.ext' <;> norm_num [scaled, raw, c₂, c₃, oneCount]
  simpa only [eq] using h
private theorem hull4cap {x : Count3} (h : UrnHull 4 x) : x.p₁ ≤ (3:ℚ)/4 := by
  induction h with
  | row j hj =>
    have hscaled : (scaled ((4 : ℕ) : ℚ) ((j : ℕ) : ℚ)).p₁ ≤ (3:ℚ)/4 := by
      interval_cases j <;> norm_num [scaled, raw, c₂, c₃]
    simpa only [literal_scaled 4 j hj] using hscaled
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
def family : Registration arena (type_of% @three_intervening_plateaus) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨three_intervening_plateaus, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@three_intervening_plateaus) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.three_intervening_plateaus.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.InterveningProbe.family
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
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg","body","fn","arg","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateauResidual.InterveningProbe
