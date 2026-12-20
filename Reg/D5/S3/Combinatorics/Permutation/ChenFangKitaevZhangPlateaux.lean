import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.ChenFangKitaevZhangPlateaux

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.ChenFangKitaevZhangPlateaux

open _root_.D5.S3.Combinatorics.Permutation.ChenFangKitaevZhangPlateaux
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev rowSignature :=
  Reg.Support.SingleDependentReadout.signature ℕ Row
    (fun n => (i j : Fin n) → i ≠ j → Row n)

private def rowActual : Realization rowSignature :=
  realize rowSignature (fun _ _ ρ => swapRow ρ) (fun e => nomatch e)

private def rowUnchanged : Realization rowSignature :=
  realize rowSignature (fun _ _ ρ _ _ _ => ρ) (fun e => nomatch e)

private abbrev rowSpecArena : Arena where
  signature := rowSignature
  Law R := ∀ (n : ℕ) (i j : Fin n) (h : i ≠ j) (ρ : Row n),
    RowReflectionSpec ρ i j (R.readout () n ρ i j h)

private abbrev rowInvolutionArena : Arena where
  signature := rowSignature
  Law R := ∀ (n : ℕ) (i j : Fin n) (h : i ≠ j) (ρ : Row n),
    swapRow (R.readout () n ρ i j h) i j h = ρ

private def firstColumn : Fin 3 := 0
private def secondColumn : Fin 3 := 1
private theorem columns_ne : firstColumn ≠ secondColumn := by decide

private theorem rowSpec_rejected : ¬ rowSpecArena.Law rowUnchanged := by
  intro law
  have h := (law 3 firstColumn secondColumn columns_ne (Equiv.refl _)).high_eq
  change (1 : ℕ) = 2 at h
  omega

private theorem rowInvolution_rejected : ¬ rowInvolutionArena.Law rowUnchanged := by
  intro law
  have h := law 3 firstColumn secondColumn columns_ne (Equiv.refl _)
  have hv := congrArg (fun ρ : Row 3 => (ρ secondColumn).val) h
  change (2 : ℕ) = 1 at hv
  omega

private theorem row_dependence : ObservationalDependence rowSignature rowActual := by
  intro role
  refine ⟨3, Equiv.refl _,
    Equiv.swap secondColumn (2 : Fin 3), ?_⟩
  intro h
  have h₁ := congrFun (congrFun h firstColumn) secondColumn
  have hv := congrArg (fun ρ : Row 3 => (ρ secondColumn).val) (congrFun h₁ columns_ne)
  change (2 : ℕ) = 1 at hv
  omega

def rowSpecFamily : Registration rowSpecArena (type_of% @swapRow_spec) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@swapRow_spec, rowUnchanged, rowSpec_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rowSpec_rejected
  dependence := row_dependence

def rowInvolutionFamily : Registration rowInvolutionArena (type_of% @swapRow_involution) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@swapRow_involution, rowUnchanged, rowInvolution_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rowInvolution_rejected
  dependence := row_dependence

private abbrev markedSignature :=
  Reg.Support.SingleDependentReadout.signature ℕ MarkedRows MarkedRows

private def markedActual : Realization markedSignature :=
  realize markedSignature (fun _ _ p => swapMarked p) (fun e => nomatch e)

private def markedUnchanged : Realization markedSignature :=
  realize markedSignature (fun _ _ p => p) (fun e => nomatch e)

private abbrev markedArena : Arena where
  signature := markedSignature
  Law R := ∀ (n : ℕ) (p : MarkedRows n), MaxPlateau p ↔ SumPlateau (R.readout () n p)

private def exampleRows : MarkedRows 3 :=
  (⟨0, by decide⟩, (Equiv.swap 1 2, Equiv.swap 0 2))

private theorem marked_rejected : ¬ markedArena.Law markedUnchanged := by
  intro law
  have hmax : MaxPlateau exampleRows := rfl
  have hs := (law 3 exampleRows).mp hmax
  change (2 : ℕ) = 3 at hs
  omega

private theorem marked_dependence : ObservationalDependence markedSignature markedActual := by
  intro role
  refine ⟨3, exampleRows, (⟨1, by decide⟩, exampleRows.2), ?_⟩
  intro h
  have hm := congrArg (fun p : MarkedRows 3 => p.1.val.val) h
  change (0 : ℕ) = 1 at hm
  omega

def markedFamily : Registration markedArena (type_of% @result) where
  actual := markedActual
  bridge := Iff.rfl
  variation := ⟨@result, markedUnchanged, marked_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ marked_rejected
  dependence := marked_dependence

def rowSpecRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@swapRow_spec) (Realization rowSignature) Unit Unit where
  unitName := .str ``swapRow_spec "__information_unit"
  realizationName := ``rowSpecFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rowSpecArena⟩
  objectArena := .source ⟨rowSpecArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowSpecArena ⟨rowSpecFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ _ ρ => swapRow ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.ChenFangKitaevZhangPlateaux
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "fn", "fn"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rowInvolutionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@swapRow_involution) (Realization rowSignature) Unit Unit where
  unitName := .str ``swapRow_involution "__information_unit"
  realizationName := ``rowInvolutionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rowInvolutionArena⟩
  objectArena := .source ⟨rowInvolutionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rowInvolutionArena ⟨rowInvolutionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ _ ρ => swapRow ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.ChenFangKitaevZhangPlateaux
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def markedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization markedSignature) Unit Unit where
  unitName := .str ``result "__information_unit"
  realizationName := ``markedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨markedArena⟩
  objectArena := .source ⟨markedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source markedArena ⟨markedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize markedSignature (fun _ _ p => swapMarked p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.ChenFangKitaevZhangPlateaux
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Permutation.ChenFangKitaevZhangPlateaux
