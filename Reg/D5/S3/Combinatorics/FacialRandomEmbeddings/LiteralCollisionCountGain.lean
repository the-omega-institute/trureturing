import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCollisionCountGain
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCollisionCountGain.CapMark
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
  Law V := ∀ w : Fin 64, returnType w=2 → V.readout () () w=1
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

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  classical
  have h1 := mark_table 2 1
  norm_num at h1
  have hn1 : (Finset.univ.filter (fun w : Fin 64 => returnType w=2 ∧ mark w=1)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hn1
  have hh := h a (Finset.mem_filter.mp ha).2.1
  change (0:ℕ)=1 at hh
  omega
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
def family : Registration arena (type_of% @_root_.ActualDiamondDecoder.cap_mark_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.ActualDiamondDecoder.cap_mark_one,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.ActualDiamondDecoder.cap_mark_one) (Realization sig) Unit Unit where
  unitName := `ActualDiamondDecoder.cap_mark_one.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCollisionCountGain.CapMark.family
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
    owner := `D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCollisionCountGain
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCollisionCountGain.CapMark
