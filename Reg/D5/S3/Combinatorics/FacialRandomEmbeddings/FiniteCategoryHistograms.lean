import D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.CategorySize
open LiteralCategoryHistograms
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open ActualDiamondDecoder
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 5) (fun _ => ℕ)
private def actual : Realization sig :=
  realize sig (fun _ _ j => sizes j) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (j : Fin 5), Fintype.card {w : Fin 64 // category w=j}=V.readout () () j
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 0
  change Fintype.card {w : Fin 64 // category w=(0:Fin 5)}=0 at hh
  rw [category_card] at hh
  norm_num [sizes] at hh
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change sizes 0 ≠ sizes 1
  decide
def family : Registration arena (type_of% @_root_.LiteralCategoryHistograms.category_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.LiteralCategoryHistograms.category_card,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.LiteralCategoryHistograms.category_card) (Realization sig) Unit Unit where
  unitName := `LiteralCategoryHistograms.category_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.CategorySize.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ j => sizes j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.CategorySize

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.CapCoefficient
open LiteralCategoryHistograms
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open ActualDiamondDecoder
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization sig :=
  realize sig (fun _ _ d => if d=0 then 18 else 0) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (d : ℕ), (Finset.univ.filter (fun w : Fin 64 => returnType w=2 ∧ flagExcess w=d)).card=V.readout () () d
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 0
  change (Finset.univ.filter (fun w : Fin 64 => returnType w=2 ∧ flagExcess w=0)).card=0 at hh
  rw [cap_coeff] at hh
  norm_num at hh
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (if (0:ℕ)=0 then (18:ℕ) else 0) ≠ (if (1:ℕ)=0 then 18 else 0)
  decide
def family : Registration arena (type_of% @_root_.LiteralCategoryHistograms.cap_coeff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.LiteralCategoryHistograms.cap_coeff,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.LiteralCategoryHistograms.cap_coeff) (Realization sig) Unit Unit where
  unitName := `LiteralCategoryHistograms.cap_coeff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.CapCoefficient.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ d => if d=0 then 18 else 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.CapCoefficient

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.NoncapCoefficient
open LiteralCategoryHistograms
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open ActualDiamondDecoder
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization sig :=
  realize sig (fun _ _ d => (if d=0 then 14 else 0)+(if d=1 then 8 else 0)+(if d=2 then 16 else 0)+(if d=5 then 8 else 0)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (d : ℕ), (Finset.univ.filter (fun w : Fin 64 => returnType w≠2 ∧ flagExcess w=d)).card=V.readout () () d
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 0
  change (Finset.univ.filter (fun w : Fin 64 => returnType w≠2 ∧ flagExcess w=0)).card=0 at hh
  rw [noncap_coeff] at hh
  norm_num at hh
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (if (0:ℕ)=0 then (14:ℕ) else 0)+(if (0:ℕ)=1 then 8 else 0)+(if (0:ℕ)=2 then 16 else 0)+(if (0:ℕ)=5 then 8 else 0) ≠
    (if (1:ℕ)=0 then (14:ℕ) else 0)+(if (1:ℕ)=1 then 8 else 0)+(if (1:ℕ)=2 then 16 else 0)+(if (1:ℕ)=5 then 8 else 0)
  decide
def family : Registration arena (type_of% @_root_.LiteralCategoryHistograms.noncap_coeff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.LiteralCategoryHistograms.noncap_coeff,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.LiteralCategoryHistograms.noncap_coeff) (Realization sig) Unit Unit where
  unitName := `LiteralCategoryHistograms.noncap_coeff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.NoncapCoefficient.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ d => (if d=0 then 14 else 0)+(if d=1 then 8 else 0)+(if d=2 then 16 else 0)+(if d=5 then 8 else 0)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.NoncapCoefficient

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.LiteralCardinal
open LiteralCategoryHistograms
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open ActualDiamondDecoder
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 5 → ℕ) (fun _ => ℕ)
private def actual : Realization sig :=
  realize sig (fun _ _ c => (c 0+17).choose (c 0) * (c 1+13).choose (c 1) * (c 2+7).choose (c 2) * (c 3+15).choose (c 3) * (c 4+7).choose (c 4)) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (c : Fin 5 → ℕ), Fintype.card (FiniteCategoryHistograms.Histogram category c)=V.readout () () c
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h (fun _ => 0)
  change Fintype.card (FiniteCategoryHistograms.Histogram category (fun _ => 0))=0 at hh
  rw [literal_cardinal] at hh
  norm_num [Nat.choose] at hh
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(),(fun _=>0),(fun _=>1),?_⟩
  change (17:ℕ).choose 0 * (13:ℕ).choose 0 * (7:ℕ).choose 0 * (15:ℕ).choose 0 * (7:ℕ).choose 0 ≠ (18:ℕ).choose 1 * (14:ℕ).choose 1 * (8:ℕ).choose 1 * (16:ℕ).choose 1 * (8:ℕ).choose 1
  decide
def family : Registration arena (type_of% @_root_.LiteralCategoryHistograms.literal_cardinal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.LiteralCategoryHistograms.literal_cardinal,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.LiteralCategoryHistograms.literal_cardinal) (Realization sig) Unit Unit where
  unitName := `LiteralCategoryHistograms.literal_cardinal.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.LiteralCardinal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ c => (c 0+17).choose (c 0) * (c 1+13).choose (c 1) * (c 2+7).choose (c 2) * (c 3+15).choose (c 3) * (c 4+7).choose (c 4)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms.LiteralCardinal
