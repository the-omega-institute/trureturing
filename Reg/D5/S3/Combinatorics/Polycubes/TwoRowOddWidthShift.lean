import D5.S3.Combinatorics.Polycubes.TwoRowOddWidthShift
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The odd-shift equivalence observes the least full tick at the shifted width. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.TwoRowOddWidthShift

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.TwoRowOddWidthShift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature (ℕ → ℕ) (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ F b => F b) (fun e => nomatch e)

private def incremented : Realization signature :=
  realize signature (fun _ F b => F b + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law reader := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R)
    (S T : Finset (Fin k)) (_ha : ¬ S ⊆ T)
    (_hsize : (S \ T).card ≤ (T \ S).card)
    (_hcover : ∀ U, 2 * (D : ℤ) - baseCapacity L R ≤
        2 * (∑ i ∈ U, marginGap L R (e i)) - ∑ i, marginGap L R (e i) ↔
      S ⊆ U ∨ T ⊆ U)
    (F : ℕ → ℕ) (_hF : ∀ b > 0, AttainableBy L R b D (F b) ∧
      ∀ tick, AttainableBy L R b D tick → F b ≤ tick)
    (q K : ℕ) (g : ℤ) (_hq : Odd q) (_hK : 0 < K),
    let m := (T \ S).card
    let n := (univ \ (S ∪ T)).card
    let slope := 2 * (D : ℤ) - (bilateralAxes L R).card + (S ∩ T).card
    (∀ b ≥ K, (reader.readout () F (b + q) : ℤ) = F b + g) ↔
      n = 0 ∧ Odd m ∧ m ≤ K ∧ 2 * g = slope * q

private def L : Fin 3 → ℕ := fun _ => 1
private def R : Fin 3 → ℕ := ![3, 2, 2]
private def numbering : Fin 3 ≃ Axis L R where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
private def S : Finset (Fin 3) := {0, 1}
private def T : Finset (Fin 3) := {0, 2}

private theorem rejects_incremented : ¬ arena.Law incremented := by
  intro h
  let σ : Fin 3 → Bool := fun _ => true
  have hne : (feasibleVectors L R 6).Nonempty :=
    ⟨signVector L R σ, σ, by unfold _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity.feasible; decide, rfl⟩
  obtain ⟨_, _, _, _, F, hF, _⟩ := optimal_fill_rate L R 6 (by decide) hne
  have hmin (b : ℕ) (hb : 0 < b) :=
    And.intro (hF b hb).1 (hF b hb).2.1
  have altered := h L R 6 numbering S T (by decide) (by decide) (by decide)
    F hmin 1 1 5 (by decide) (by decide)
  have unchanged := two_row_odd_width_shift_iff L R 6 numbering S T
    (by decide) (by decide) (by decide) F hmin 1 1 5 (by decide) (by decide)
  have ha := altered.mpr (by decide) 1 (by decide)
  have hu := unchanged.mpr (by decide) 1 (by decide)
  change ((F 2 + 1 : ℕ) : ℤ) = F 1 + 5 at ha
  change (F 2 : ℤ) = F 1 + 5 at hu
  omega

def oddShiftFamily : Registration arena (type_of% @two_row_odd_width_shift_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_row_odd_width_shift_iff, incremented, rejects_incremented⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_incremented
  dependence := fun _ => ⟨id, 0, 1, by simp [actual, signature, realize]⟩

def oddShiftRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_row_odd_width_shift_iff) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.TwoRowOddWidthShift.two_row_odd_width_shift_iff "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.TwoRowOddWidthShift.oddShiftFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨oddShiftFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ F b => F b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.TwoRowOddWidthShift
    definition := none
    coordinates := #[11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.TwoRowOddWidthShift
