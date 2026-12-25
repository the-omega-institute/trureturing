import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial.MarkPositive
open _root_.ActualDiamondDecoder
open _root_.DiamondCapLabelledDeficit
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 64) (fun _ => ℕ)
private def actual : Realization sig :=
  realize sig (fun _ _ w => mark w) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ w : Fin 64, 1 ≤ V.readout () () w
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 0
  change 1 ≤ (0:ℕ) at hh
  omega
private theorem mark_table (t : Kind) (d : Fin 7) :
    (Finset.univ.filter fun w : Fin 64=>returnType w=t ∧ mark w=d.val).card =
      if t=2 then (if d.val=1 then 18 else 0)
      else if d.val=1 then 7 else if d.val=2 then 4 else if d.val=3 then 8 else if d.val=6 then 4 else 0 := by
  have h := DiamondLiteralMarkTable.inventory_of_exterior t 2 [] d
  dsimp only at h
  have hk : encoded (caps ([(2 : Fin 64)].map returnType))
      (swaps ([(2 : Fin 64)].map returnType))=2 := by decide
  have hr (w : Fin 64) : ownedMarkCount w (rawConsWord 2 [])=mark w := by
    simpa only [hk,mark] using ownedMarkCountExact w 2 []
  simp only [hr,hk] at h
  rw [h]
  fin_cases t <;> fin_cases d <;> decide

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  classical
  have h1 := mark_table 2 1
  have h2 := mark_table 0 2
  norm_num at h1 h2
  have hn1 : (Finset.univ.filter (fun w : Fin 64 => returnType w=2 ∧ mark w=1)).Nonempty := Finset.card_pos.mp (by omega)
  have hn2 : (Finset.univ.filter (fun w : Fin 64 => returnType w=0 ∧ mark w=2)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hn1
  obtain ⟨b,hb⟩ := hn2
  exact ⟨(),a,b,by change mark a ≠ mark b; rw [(Finset.mem_filter.mp ha).2.2,(Finset.mem_filter.mp hb).2.2]; decide⟩
def family : Registration arena (type_of% @_root_.ActualDiamondDecoder.mark_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.ActualDiamondDecoder.mark_pos,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.ActualDiamondDecoder.mark_pos) (Realization sig) Unit Unit where
  unitName := `ActualDiamondDecoder.mark_pos.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial.MarkPositive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ w => mark w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial.MarkPositive

namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial.CollisionRatioPositive
open _root_.ActualDiamondDecoder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev Params := ℕ × ℕ × ℕ × ℕ
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℕ) (fun _ => ℚ)
private def actual : Realization sig :=
  realize sig (fun _ p l => collision_ratio l p.1 p.2.1 p.2.2.1 p.2.2.2) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (l c b a δ : ℕ) (_h : c+b+a≤δ) (_hd : δ≤l),
    0 < V.readout () (c,b,a,δ) l
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 1 0 0 0 1 (by decide) (by decide)
  change (0:ℚ)<0 at hh
  exact (lt_irrefl _ hh)
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(0,0,0,1),1,2,?_⟩
  change collision_ratio 1 0 0 0 1 ≠ collision_ratio 2 0 0 0 1
  norm_num [collision_ratio,multinomial3,Nat.choose]
def family : Registration arena (type_of% @_root_.ActualDiamondDecoder.collision_ratio_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.ActualDiamondDecoder.collision_ratio_pos,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.ActualDiamondDecoder.collision_ratio_pos) (Realization sig) Unit Unit where
  unitName := `ActualDiamondDecoder.collision_ratio_pos.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial.CollisionRatioPositive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p l => collision_ratio l p.1 p.2.1 p.2.2.1 p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial
    definition := none
    coordinates := #[1,2,3,4]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn","fn","fn","fn","arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial.CollisionRatioPositive
