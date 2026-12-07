import D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound readouts for cube adjacency and the odd-independent witness size. -/

open _root_.D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace adjacency

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ n : ℕ, Word n)
    (fun p => Word p.1) (fun _ => Bool)

/-- Decide the defining Hamming distance comparison by its natural-number constructors. -/
private def decideEqOne (k : ℕ) : Decidable (k = Nat.succ Nat.zero) :=
  match k with
  | Nat.zero => .isFalse ((Nat.succ_ne_zero Nat.zero).symm)
  | Nat.succ Nat.zero => .isTrue rfl
  | Nat.succ (Nat.succ k) => .isFalse fun h => Nat.succ_ne_zero k (Nat.succ.inj h)

private def actual : Realization signature :=
  realize signature
    (fun _ p y => @decide ((cube p.1).Adj p.2 y) (decideEqOne (hammingDist p.2 y)))
    (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {x y : Word n},
    R.readout () ⟨n, x⟩ y = true ↔
      ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j

private theorem oneCoordinate :
    ∃ i : Fin 1, (0 : Word 1) i ≠ (fun _ : Fin 1 => (1 : Bit)) i ∧
      ∀ j : Fin 1, j ≠ i → (0 : Word 1) j = 1 := by
  refine ⟨0, by decide, fun j hj => ?_⟩
  exact (hj (Subsingleton.elim j 0)).elim

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  have h := (law (n := 1) (x := 0) (y := fun _ => 1)).mpr oneCoordinate
  exact Bool.noConfusion h

private theorem readout_eq_true {n : ℕ} {x y : Word n} :
    actual.readout () ⟨n, x⟩ y = true ↔ (cube n).Adj x y :=
  Iff.of_eq (@decide_eq_true_eq ((cube n).Adj x y) (decideEqOne (hammingDist x y)))

private theorem sourceBridge :
    (type_of% @adj_iff_one_coordinate) ↔ arena.Law actual := by
  constructor
  · intro h n x y
    exact readout_eq_true.trans (h (n := n) (x := x) (y := y))
  · intro h n x y
    exact readout_eq_true.symm.trans (h (n := n) (x := x) (y := y))

def family : Registration arena (type_of% @adj_iff_one_coordinate) where
  actual := actual
  bridge := sourceBridge
  variation := ⟨sourceBridge.mp @adj_iff_one_coordinate, rejected, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejectedLaw
  dependence := by
    intro _
    refine ⟨⟨1, 0⟩, 0, fun _ => 1, ?_⟩
    have hFlip : (cube 1).Adj 0 (fun _ => 1) := adj_iff_one_coordinate.mpr oneCoordinate
    have hSame : ¬ (cube 1).Adj 0 0 := (cube 1).irrefl
    intro h
    exact hSame (readout_eq_true.mp (h.trans (readout_eq_true.mpr hFlip)))

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adj_iff_one_coordinate) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome.adjacency.unit
  realizationName := `Reg.D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome.adjacency.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end adjacency

namespace witnessCard

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Finset (Word n)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ B => B.card) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n r : ℕ}, Even n → 0 < r → 2 ^ r ≤ n →
    ∃ B : Finset (Word n), IsOddIndependent (cube n) (B : Set _) ∧
      2 ^ (r + 1) * R.readout () n B = (2 ^ r - 1) * 2 ^ n

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  obtain ⟨B, _, hCard⟩ := law (n := 2) (r := 1) ⟨1, rfl⟩ (by decide) (by decide)
  exact (show (2 : ℕ) ^ (1 + 1) * 0 ≠ (2 ^ 1 - 1) * 2 ^ 2 by decide) hCard

def family : Registration arena (type_of% @exists_oddIndependent) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_oddIndependent, rejected, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejectedLaw
  dependence := by
    intro _
    classical
    refine ⟨2, ∅, {0}, ?_⟩
    change (∅ : Finset (Word 2)).card ≠ ({0} : Finset (Word 2)).card
    simp

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_oddIndependent) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome.witnessCard.unit
  realizationName := `Reg.D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome.witnessCard.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body",
        "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end witnessCard
end
end Reg.D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome
