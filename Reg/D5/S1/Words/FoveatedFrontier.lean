import D5.S1.Words.FoveatedFrontier
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S1.Words.FoveatedFrontier

open _root_.D5.S1.Words.FoveatedFrontier (Frontier frontierProjection projection_focus_iff)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Parameters := Σ q : Nat, Σ k : Nat, Fin k → Fin (q + 1)

private abbrev frontierSignature : Signature :=
  signature Parameters (fun p => Fin p.2.1 → Fin (p.1 + 1)) (fun p => Frontier p.2.2)

private def actual : Realization frontierSignature :=
  realize frontierSignature (fun _ p word => frontierProjection p.2.2 word) (fun e => nomatch e)

private def erased : Realization frontierSignature :=
  realize frontierSignature (fun _ _ _ => .inr ()) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := frontierSignature
  Law R := ∀ {q k : Nat} (focus word : Fin k → Fin (q + 1)),
    R.readout () ⟨q, k, focus⟩ word = .inr () ↔ word = focus

private def zeroFocus : Fin 1 → Fin 2 := fun _ => 0

private def differentWord : Fin 1 → Fin 2 := fun _ => 1

private theorem different_ne_focus : differentWord ≠ zeroFocus := by
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) (congrFun h (0 : Fin 1))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact different_ne_focus ((h zeroFocus differentWord).mp rfl)

private theorem actual_dependence : ObservationalDependence frontierSignature actual := by
  intro role
  refine ⟨⟨1, 1, zeroFocus⟩, differentWord, zeroFocus, ?_⟩
  intro h
  change frontierProjection zeroFocus differentWord = frontierProjection zeroFocus zeroFocus at h
  have focal := (projection_focus_iff zeroFocus zeroFocus).mpr rfl
  exact different_ne_focus ((projection_focus_iff zeroFocus differentWord).mp (h.trans focal))

def family : Registration arena (type_of% @projection_focus_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projection_focus_iff, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projection_focus_iff) (Realization frontierSignature) Unit Unit where
  unitName := `D5.S1.Words.FoveatedFrontier.projection_focus_iff.__information_unit
  realizationName := `Reg.D5.S1.Words.FoveatedFrontier.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frontierSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.FoveatedFrontier
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Words.FoveatedFrontier

namespace Reg.D5.S1.Words.FoveatedFrontier.RangeCard

open _root_.D5.S1.Words.FoveatedFrontier
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Classical in
private abbrev arena : Arena where
  signature := frontierSignature
  Law R := ∀ {q k : Nat} (focus : Fin k → Fin (q + 1)),
    Fintype.card (Set.range (R.readout () ⟨q, k, focus⟩)) = q * k + 1

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law zeroFocus
  let range : Set (Frontier zeroFocus) :=
    Set.range (erased.readout () ⟨1, 1, zeroFocus⟩)
  let e : range ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨.inr (), ⟨zeroFocus, rfl⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        obtain ⟨word, hw⟩ := x.property
        exact hw
      right_inv := fun _ => rfl }
  change Fintype.card range = 2 at h
  rw [Fintype.card_congr e, Fintype.card_unit] at h
  exact (by decide : (1 : Nat) ≠ 2) h

def family : Registration arena (type_of% @projection_range_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projection_range_card, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projection_range_card) (Realization frontierSignature) Unit Unit where
  unitName := `D5.S1.Words.FoveatedFrontier.projection_range_card.__information_unit
  realizationName := `Reg.D5.S1.Words.FoveatedFrontier.RangeCard.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frontierSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.FoveatedFrontier
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Words.FoveatedFrontier.RangeCard

namespace Reg.D5.S1.Words.FoveatedFrontier.Surjectivity

open _root_.D5.S1.Words.FoveatedFrontier
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev arena : Arena where
  signature := frontierSignature
  Law R := ∀ {q k : Nat} (focus : Fin k → Fin (q + 1)),
    Function.Surjective (R.readout () ⟨q, k, focus⟩)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨word, eq⟩ := law zeroFocus (.inl ⟨0, ⟨1, by decide⟩⟩)
  cases eq

def family : Registration arena (type_of% @projection_surjective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projection_surjective, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projection_surjective) (Realization frontierSignature) Unit Unit where
  unitName := `D5.S1.Words.FoveatedFrontier.projection_surjective.__information_unit
  realizationName := `Reg.D5.S1.Words.FoveatedFrontier.Surjectivity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frontierSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.FoveatedFrontier
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Words.FoveatedFrontier.Surjectivity

namespace Reg.D5.S1.Words.FoveatedFrontier.FocusFiber

open _root_.D5.S1.Words.FoveatedFrontier
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev arena : Arena where
  signature := frontierSignature
  Law R := ∀ {q k : Nat} (focus : Fin k → Fin (q + 1)),
    Fintype.card {word : Fin k → Fin (q + 1) // R.readout () ⟨q, k, focus⟩ word = .inr ()} = 1

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law zeroFocus
  let e : {word : Fin 1 → Fin 2 // erased.readout () ⟨1, 1, zeroFocus⟩ word = .inr ()} ≃
      (Fin 1 → Fin 2) :=
    { toFun := Subtype.val
      invFun := fun word => ⟨word, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact (by decide : 2 ^ 1 ≠ (1 : Nat)) h

def family : Registration arena (type_of% @focus_fiber_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@focus_fiber_card, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@focus_fiber_card) (Realization frontierSignature) Unit Unit where
  unitName := `D5.S1.Words.FoveatedFrontier.focus_fiber_card.__information_unit
  realizationName := `Reg.D5.S1.Words.FoveatedFrontier.FocusFiber.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frontierSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.FoveatedFrontier
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Words.FoveatedFrontier.FocusFiber

namespace Reg.D5.S1.Words.FoveatedFrontier.PeripheralFiber

open _root_.D5.S1.Words.FoveatedFrontier
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev arena : Arena where
  signature := frontierSignature
  Law R := ∀ {q k : Nat} (focus : Fin k → Fin (q + 1))
    (d : Fin k) (c : Fin (q + 1)) (hc : c ≠ focus d),
    Fintype.card {word : Fin k → Fin (q + 1) // R.readout () ⟨q, k, focus⟩ word = .inl ⟨d, ⟨c, hc⟩⟩} =
      (q + 1) ^ (k - (d.val + 1))

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law zeroFocus 0 1 (by decide)
  let p := (Sum.inl ⟨(0 : Fin 1), ⟨(1 : Fin 2), (by decide : (1 : Fin 2) ≠ zeroFocus 0)⟩⟩ :
    Frontier zeroFocus)
  let : IsEmpty {word : Fin 1 → Fin 2 // erased.readout () ⟨1, 1, zeroFocus⟩ word = p} :=
    ⟨fun word => by
      have h := word.property
      change Sum.inr () = Sum.inl _ at h
      cases h⟩
  change Fintype.card {word : Fin 1 → Fin 2 // erased.readout () ⟨1, 1, zeroFocus⟩ word = p} = 1 at h
  rw [Fintype.card_eq_zero] at h
  exact Nat.zero_ne_one h

def family : Registration arena (type_of% @peripheral_fiber_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@peripheral_fiber_card, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@peripheral_fiber_card) (Realization frontierSignature) Unit Unit where
  unitName := `D5.S1.Words.FoveatedFrontier.peripheral_fiber_card.__information_unit
  realizationName := `Reg.D5.S1.Words.FoveatedFrontier.PeripheralFiber.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frontierSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.FoveatedFrontier
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Words.FoveatedFrontier.PeripheralFiber

namespace Reg.D5.S1.Words.FoveatedFrontier.PeripheralCharacterization

open _root_.D5.S1.Words.FoveatedFrontier
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev arena : Arena where
  signature := frontierSignature
  Law R := ∀ {q k : Nat} (focus word : Fin k → Fin (q + 1))
    (d : Fin k) (c : Fin (q + 1)) (hc : c ≠ focus d),
    R.readout () ⟨q, k, focus⟩ word = .inl ⟨d, ⟨c, hc⟩⟩ ↔
      word d = c ∧ ∀ i < d, word i = focus i

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law zeroFocus differentWord 0 1 (by decide)).mpr
    ⟨rfl, fun i hi => (Fin.not_lt_zero i hi).elim⟩
  cases h

def family : Registration arena (type_of% @projection_peripheral_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projection_peripheral_iff, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projection_peripheral_iff) (Realization frontierSignature) Unit Unit where
  unitName := `D5.S1.Words.FoveatedFrontier.projection_peripheral_iff.__information_unit
  realizationName := `Reg.D5.S1.Words.FoveatedFrontier.PeripheralCharacterization.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frontierSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.FoveatedFrontier
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Words.FoveatedFrontier.PeripheralCharacterization

namespace Reg.D5.S1.Words.FoveatedFrontier.Recenter

open _root_.D5.S1.Words.FoveatedFrontier (recenter recenter_focus)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev parameters := Σ n : Nat, Σ _source : BitVec n, BitVec n

private abbrev shiftSignature : Signature :=
  signature parameters (fun p => BitVec p.1) (fun p => BitVec p.1)

private def recentered : Realization shiftSignature :=
  realize shiftSignature (fun _ p word => recenter p.2.1 p.2.2 word)
    (fun e => nomatch e)

private def erasedShift : Realization shiftSignature :=
  realize shiftSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := shiftSignature
  Law R := ∀ {n : Nat} (source aperture : BitVec n),
    R.readout () ⟨n, source, aperture⟩ source = aperture

private theorem erased_fails : ¬ arena.Law erasedShift := by
  intro law
  exact (by decide : (0 : BitVec 1) ≠ 1) (law (0 : BitVec 1) 1)

private theorem shift_depends : ObservationalDependence shiftSignature recentered := by
  intro _
  refine ⟨⟨1, 0, 1⟩, 0, 1, ?_⟩
  exact fun eq => (by decide : (0 : BitVec 1) ≠ 1) ((recenter 0 1).injective eq)

def family : Registration arena (type_of% @recenter_focus) where
  actual := recentered
  bridge := Iff.rfl
  variation := ⟨@recenter_focus, erasedShift, erased_fails⟩
  sensitivity := sensitivity arena.Law recentered erasedShift erased_fails
  dependence := shift_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recenter_focus) (Realization shiftSignature) Unit Unit where
  unitName := `D5.S1.Words.FoveatedFrontier.recenter_focus.__information_unit
  realizationName := `Reg.D5.S1.Words.FoveatedFrontier.Recenter.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shiftSignature recentered.readout recentered.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.FoveatedFrontier
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Words.FoveatedFrontier.Recenter

namespace Reg.D5.S1.Words.FoveatedFrontier.FrontierCard

open _root_.D5.S1.Words.FoveatedFrontier (Frontier frontier_card)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev countSignature : Signature :=
  signature Nat (fun _ => Nat) (fun _ => Nat)

private def count : Realization countSignature :=
  realize countSignature (fun _ k q => q * k + 1) (fun e => nomatch e)

private def erasedCount : Realization countSignature :=
  realize countSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := countSignature
  Law R := ∀ {q k : Nat} (focus : Fin k → Fin (q + 1)),
    Fintype.card (Frontier focus) = R.readout () k q ∧
      Fintype.card (Fin k → Fin (q + 1)) = (q + 1) ^ k

private theorem erased_fails : ¬ arena.Law erasedCount := by
  intro law
  have h := (law zeroFocus).1
  change Fintype.card (Frontier zeroFocus) = 0 at h
  rw [(frontier_card zeroFocus).1] at h
  exact (by decide : (1 * 1 + 1 : Nat) ≠ 0) h

private theorem count_depends : ObservationalDependence countSignature count := by
  intro role
  cases role
  exact ⟨1, 0, 1, by decide +kernel⟩

def family : Registration arena (type_of% @frontier_card) where
  actual := count
  bridge := Iff.rfl
  variation := ⟨@frontier_card, erasedCount, erased_fails⟩
  sensitivity := sensitivity arena.Law count erasedCount erased_fails
  dependence := count_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frontier_card) (Realization countSignature) Unit Unit where
  unitName := `D5.S1.Words.FoveatedFrontier.frontier_card.__information_unit
  realizationName := `Reg.D5.S1.Words.FoveatedFrontier.FrontierCard.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature count.readout count.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.FoveatedFrontier
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Words.FoveatedFrontier.FrontierCard
