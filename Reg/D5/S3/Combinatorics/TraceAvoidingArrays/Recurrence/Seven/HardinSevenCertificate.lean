import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinLargeTransferCertificates
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

open scoped BigOperators
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinSevenCertificate
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinHeightSevenPrefixPowers (quotientTransfer asPowerTable c7QuotientRows)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinTransferCertificates (code columnSuccessors wordSuccessors)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (proper)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinLargeTransferCertificates (wordSevenCoefficients)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

open private columnClasses columnRows wordClasses wordRows powerTable coefficients from
  D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate
open private c7ClassCodes r7ClassCodes r7QuotientRows r7Powers from
  D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinLargeTransferCertificates

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

private theorem cons_ne_self {K : ℕ} (x : Fin K) (row : Multiset (Fin K)) :
    x ::ₘ row ≠ row := by
  intro h
  have hc := congrArg Multiset.card h
  rw [Multiset.card_cons] at hc
  omega

namespace Column

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Vector (Fin 50) 2187)
    (fun _ => Fin 2187) (fun _ => Multiset (Fin 50))

private def observe (labels : Vector (Fin 50) 2187) (a : Fin 2187) : Multiset (Fin 50) :=
  (columnSuccessors 6 a).val.map (fun q => labels[q.val])

def actual : Realization signature :=
  realize signature (fun _ labels a => observe labels a) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ labels a => 0 ::ₘ observe labels a) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (classes : Vector (Fin 50) 2187) (rows : Vector (List (Fin 50)) 50),
    classes.toArray.map Fin.val = columnClasses →
    rows.toArray.map (List.map Fin.val) = columnRows →
    ∀ (a : Fin 2187), 
      R.readout () classes a = (rows[classes[a.val].val] : Multiset (Fin 50))

private theorem classes_match : c7ClassCodes.toArray.map Fin.val = columnClasses := by
  rw [← Array.toList_inj, Array.toList_map]
  rfl

private theorem rows_match : c7QuotientRows.toArray.map (List.map Fin.val) = columnRows := by
  rw [← Array.toList_inj, Array.toList_map]
  rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h c7ClassCodes c7QuotientRows classes_match rows_match 0
  change 0 ::ₘ observe c7ClassCodes 0 = _ at bad
  have good : observe c7ClassCodes 0 = _ :=
    column_bag c7ClassCodes c7QuotientRows classes_match rows_match 0
  exact cons_ne_self 0 _ (bad.trans good.symm)

private theorem depends_on_state : ObservationalDependence signature actual := by
  intro i
  refine ⟨c7ClassCodes, 0, 1, ?_⟩
  intro h
  change observe c7ClassCodes 0 = observe c7ClassCodes 1 at h
  have ha : observe c7ClassCodes 0 = _ :=
    column_bag c7ClassCodes c7QuotientRows classes_match rows_match 0
  have hb : observe c7ClassCodes 1 = _ :=
    column_bag c7ClassCodes c7QuotientRows classes_match rows_match 1
  rw [ha, hb] at h
  have hcard := congrArg Multiset.card h
  change 128 = 32 at hcard
  omega

def family : Registration arena (type_of% @column_bag) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@column_bag, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := depends_on_state

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@column_bag) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate.Column.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate.Column.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ labels a => observe labels a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "fn", "arg"]
        stateBinder := 4
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Column

namespace Word

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Vector (Fin 20) 2187)
    (fun _ => Fin 2187) (fun _ => Multiset (Fin 20))

private def observe (labels : Vector (Fin 20) 2187) (a : Fin 2187) : Multiset (Fin 20) :=
  (wordSuccessors true 6 a).val.map (fun q => labels[q.val])

def actual : Realization signature :=
  realize signature (fun _ labels a => observe labels a) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ labels a => 0 ::ₘ observe labels a) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (classes : Vector (Fin 20) 2187) (rows : Vector (List (Fin 20)) 20),
    classes.toArray.map Fin.val = wordClasses →
    rows.toArray.map (List.map Fin.val) = wordRows →
    ∀ (a : Fin 2187), proper ((code 7).symm a) → 
      R.readout () classes a = (rows[classes[a.val].val] : Multiset (Fin 20))

private theorem classes_match : r7ClassCodes.toArray.map Fin.val = wordClasses := by
  rw [← Array.toList_inj, Array.toList_map]
  rfl

private theorem rows_match : r7QuotientRows.toArray.map (List.map Fin.val) = wordRows := by
  rw [← Array.toList_inj, Array.toList_map]
  rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h r7ClassCodes r7QuotientRows classes_match rows_match 273 (by decide +kernel : proper ((code 7).symm 273))
  change 0 ::ₘ observe r7ClassCodes 273 = _ at bad
  have good : observe r7ClassCodes 273 = _ :=
    word_bag r7ClassCodes r7QuotientRows classes_match rows_match 273 (by decide +kernel : proper ((code 7).symm 273))
  exact cons_ne_self 0 _ (bad.trans good.symm)

private theorem depends_on_state : ObservationalDependence signature actual := by
  intro i
  refine ⟨r7ClassCodes, 273, 275, ?_⟩
  intro h
  change observe r7ClassCodes 273 = observe r7ClassCodes 275 at h
  have ha : observe r7ClassCodes 273 = _ :=
    word_bag r7ClassCodes r7QuotientRows classes_match rows_match 273 (by decide +kernel : proper ((code 7).symm 273))
  have hb : observe r7ClassCodes 275 = _ :=
    word_bag r7ClassCodes r7QuotientRows classes_match rows_match 275 (by decide +kernel : proper ((code 7).symm 275))
  rw [ha, hb] at h
  have hcard := congrArg Multiset.card h
  change 34 = 26 at hcard
  omega

def family : Registration arena (type_of% @word_bag) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@word_bag, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := depends_on_state

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@word_bag) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate.Word.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate.Word.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ labels a => observe labels a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
        stateBinder := 4
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Word

namespace WordPower

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Vector (Vector ℤ 20) 21)
    (fun _ => Fin 21) (fun _ => Fin 20 → ℤ)

def actual : Realization signature :=
  realize signature (fun _ powers i => asPowerTable powers i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ powers i j => asPowerTable powers i j + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (rows : Vector (List (Fin 20)) 20)
      (_ : rows.toArray.map (List.map Fin.val) = wordRows)
      (powers : Vector (Vector ℤ 20) 21)
      (_ : powers.toArray.map Vector.toArray = powerTable)
      (c : Fin 20 → ℤ) (_ : coefficients = (Vector.ofFn c).toArray),
    R.readout () powers 0 = 1 ∧
      (∀ i : Fin 20, asPowerTable powers i.succ =
        (quotientTransfer rows).mulVec (asPowerTable powers i.castSucc)) ∧
      asPowerTable powers (Fin.last 20) =
        ∑ j : Fin 20, c j • asPowerTable powers ⟨20 - (j.val + 1), by omega⟩

private theorem rows_match : r7QuotientRows.toArray.map (List.map Fin.val) = wordRows := by
  rw [← Array.toList_inj, Array.toList_map]
  rfl

private theorem powers_match : r7Powers.toArray.map Vector.toArray = powerTable := by
  rw [← Array.toList_inj, Array.toList_map]
  rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := (h r7QuotientRows rows_match r7Powers powers_match wordSevenCoefficients rfl).1
  have b := congrFun bad 0
  change (1 : ℤ) + 1 = 1 at b
  omega

private theorem depends_on_state : ObservationalDependence signature actual := by
  intro i
  refine ⟨r7Powers, 0, 1, ?_⟩
  intro h
  have b := congrFun h 0
  change (1 : ℤ) = 34 at b
  omega

def family : Registration arena (type_of% @word_power_table) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@word_power_table, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := depends_on_state

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@word_power_table) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate.WordPower.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate.WordPower.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ powers i => asPowerTable powers i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate
    definition := none
    coordinates := #[2]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordPower

end
end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.Seven.HardinSevenCertificate
