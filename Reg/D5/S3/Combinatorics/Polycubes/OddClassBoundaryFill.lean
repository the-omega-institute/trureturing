import D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source readout evidence for the odd-radius readout. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => h) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by simp [actual, signature, realize]⟩

private abbrev boundaryArena : Arena where
  signature := signature
  Law T := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D h : ℕ)
    (e : Fin k ≃ Axis L R) (A B : Finset (Fin k)) (_ : ¬ A ⊆ B)
    (_ : (A \ B).card ≤ (B \ A).card)
    (_ : ∀ S, 2 * (D : ℤ) - baseCapacity L R ≤
        2 * (∑ i ∈ S, marginGap L R (e i)) - ∑ i, marginGap L R (e i) ↔
      A ⊆ S ∨ B ⊆ S),
    let r : ℤ := 2 * (T.readout () () h : ℤ) + 1
    let q : ℤ := (B \ A).card
    let common := (A ∩ B).card * r - (univ \ (A ∪ B)).card
    let M := common - min (q - 1) |q - r|
    let isCutoff (a : ℤ) (t : Axis L R → Fin (2*h+1+1)) :=
      ∀ i, alignedCoordinate t (e i) = if a ≤ marginGap L R (e i) then r else 1
    (bilateralAxes L R).card < D ∧
    ∃ hS : (signFamily L R D).Nonempty,
      (A \ B).card = 1 ∧
      gridLevel (signFamily L R D) hS (2*h+1) =
        common - max (q-r) ((q-1) % 2) ∧
      (∀ a t, isCutoff a t → probeMin (signFamily L R D) hS t ≤ M) ∧
      (∃ a t, isCutoff a t ∧ probeMin (signFamily L R D) hS t = M) ∧
      (M = gridLevel (signFamily L R D) hS (2*h+1) ↔
        q ≤ 2 ∨ r ≤ q + ((q-1) % 2))

private def left : Fin 5 → ℕ := fun _ => 1
private def right : Fin 5 → ℕ := ![2, 2, 2, 4, 5]

private def axes : Fin 5 ≃ Axis left right where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private def first : Finset (Fin 5) := {3, 4}
private def second : Finset (Fin 5) := {0, 1, 2, 4}

private theorem threshold :
    ∀ S : Finset (Fin 5), 2 * (12 : ℤ) - baseCapacity left right ≤
        2 * (∑ i ∈ S, marginGap left right (axes i)) - ∑ i, marginGap left right (axes i) ↔
      first ⊆ S ∨ second ⊆ S := by
  decide

private theorem boundary_rejected : ¬ boundaryArena.Law zero := by
  intro h
  obtain ⟨_, hS, _, signed, _, _, _⟩ := odd_rectangle_cutoffs left right 12 1 axes
    first second (by decide) (by decide) threshold
  obtain ⟨_, hS', _, altered, _, _, _⟩ := h left right 12 1 axes
    first second (by decide) (by decide) threshold
  have hc : (first ∩ second).card = 1 := by decide
  have he : (univ \ (first ∪ second)).card = 0 := by decide
  have hq : (second \ first).card = 3 := by decide
  norm_num [hc, he, hq, zero, signature, realize] at signed altered
  have contradiction : (3 : ℤ) = -1 := signed.symm.trans altered
  exact (by decide : (3 : ℤ) ≠ -1) contradiction

def boundaryFamily : Registration boundaryArena (type_of% @odd_rectangle_cutoffs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_rectangle_cutoffs, zero, boundary_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ boundary_rejected
  dependence := depends

def boundaryRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@odd_rectangle_cutoffs) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.odd_rectangle_cutoffs.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.boundaryFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundaryArena⟩
  objectArena := .source ⟨boundaryArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundaryArena ⟨boundaryFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "value", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u

private abbrev thresholdSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def thresholdActual : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ r => r) (fun e => nomatch e)

private def thresholdZero : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem thresholdDepends : ObservationalDependence thresholdSignature thresholdActual := by
  intro i
  exact ⟨(), 0, 1, by simp [thresholdActual, thresholdSignature, realize]⟩

private abbrev thresholdArena : Arena where
  signature := thresholdSignature
  Law T := ∀ {k : ℕ} (w : Fin k → ℤ) (q : ℤ) (S : Finset (Fin k)),
    coalSign S ∈ thresholdSigns w q ↔
      T.readout () () q ≤ 2 * (∑ i ∈ S, w i) - ∑ i, w i

private theorem thresholdZeroFails : ¬ thresholdArena.Law thresholdZero := by
  intro h
  have hb := (h (k := 1) (fun _ => 0) 1 ∅).mpr (by
    simp [thresholdZero, thresholdSignature, realize])
  have hwt := (coalSign_threshold (fun _ : Fin 1 => 0) 1 ∅).mp hb
  norm_num at hwt

def thresholdFamily : Registration thresholdArena (type_of% @coalSign_threshold) where
  actual := thresholdActual
  bridge := Iff.rfl
  variation := ⟨@coalSign_threshold, thresholdZero, thresholdZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ thresholdZeroFails
  dependence := thresholdDepends

def thresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coalSign_threshold) (Realization thresholdSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.coalSign_threshold.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨thresholdArena⟩
  objectArena := .source ⟨thresholdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source thresholdArena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev representativeSignature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun k => Fin k → ℤ) (fun k => Fin k → ℤ)

private def representativeActual : Realization representativeSignature :=
  realize representativeSignature (fun _ _ s => s) (fun e => nomatch e)

private def representativeZero : Realization representativeSignature :=
  realize representativeSignature (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

private theorem representativeDepends : ObservationalDependence representativeSignature representativeActual := by
  intro i
  refine ⟨1, (fun _ => 0), (fun _ => 1), ?_⟩
  intro he
  have h := congrFun he (0 : Fin 1)
  norm_num [representativeActual, representativeSignature, realize] at h

private abbrev representativeArena : Arena where
  signature := representativeSignature
  Law T := ∀ {k : ℕ} (w : Fin k → ℤ) (q : ℤ) {s : Fin k → ℤ}
      (_ : s ∈ thresholdSigns w q),
    ∃ S, coalSign S = T.readout () k s

private theorem representativeZeroFails : ¬ representativeArena.Law representativeZero := by
  intro h
  have hm : (fun _ : Fin 1 => (1 : ℤ)) ∈ thresholdSigns (fun _ => 0) 0 :=
    (mem_thresholdSigns _ _ _).mpr ⟨fun _ => Or.inl rfl, by simp [weighted]⟩
  obtain ⟨S, hs⟩ := h (fun _ => 0) 0 hm
  have he := congrFun hs (0 : Fin 1)
  by_cases hS : (0 : Fin 1) ∈ S <;>
    simp [representativeZero, representativeSignature, realize, coalSign, hS] at he

def representativeFamily : Registration representativeArena (type_of% @every_coalSign) where
  actual := representativeActual
  bridge := Iff.rfl
  variation := ⟨@every_coalSign, representativeZero, representativeZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ representativeZeroFails
  dependence := representativeDepends

def representativeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@every_coalSign) (Realization representativeSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.every_coalSign.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.representativeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨representativeArena⟩
  objectArena := .source ⟨representativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source representativeArena ⟨representativeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize representativeSignature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev exchangeSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def exchangeActual : Realization exchangeSignature :=
  realize exchangeSignature (fun _ _ v => v) (fun e => nomatch e)

private def exchangeZero : Realization exchangeSignature :=
  realize exchangeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem exchangeDepends : ObservationalDependence exchangeSignature exchangeActual := by
  intro i
  exact ⟨(), 0, 1, by simp [exchangeActual, exchangeSignature, realize]⟩

private abbrev exchangeArena : Arena where
  signature := exchangeSignature
  Law T := ∀ {ι : Type u} [DecidableEq ι] (w : ι → ℤ) (q : ℤ)
      (S : Finset ι) {i j : ι} (_ : i ∈ S) (_ : j ∉ S)
      (_ : T.readout () () q ≤ ∑ x ∈ S, w x) (_ : (∑ x ∈ insert j (S.erase i), w x) < q),
    w j < w i

private theorem exchangeZeroFails : ¬ exchangeArena.{u}.Law exchangeZero := by
  intro h
  let i : ULift.{u} Bool := ⟨false⟩
  let j : ULift.{u} Bool := ⟨true⟩
  let w (_ : ULift.{u} Bool) : ℤ := 0
  have hwin : exchangeZero.readout () () 1 ≤ ∑ a ∈ ({i} : Finset (ULift Bool)), w a := by
    simp [exchangeZero, exchangeSignature, realize, w]
  have hlose : (∑ a ∈ insert j (({i} : Finset (ULift Bool)).erase i), w a) < 1 := by
    simp [w]
  have he := h w 1 {i} (show i ∈ {i} by simp) (show j ∉ {i} by decide) hwin hlose
  simp [w] at he

def exchangeFamily : Registration exchangeArena.{u} (type_of% @exchange_weight.{u}) where
  actual := exchangeActual
  bridge := Iff.rfl
  variation := ⟨@exchange_weight.{u}, exchangeZero, exchangeZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ exchangeZeroFails
  dependence := exchangeDepends

def exchangeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exchange_weight.{u}) (Realization exchangeSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.exchange_weight.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.exchangeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exchangeArena.{u}⟩
  objectArena := .source ⟨exchangeArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exchangeArena.{u} ⟨exchangeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exchangeSignature (fun _ _ v => v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
