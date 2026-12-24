import D5.S3.Combinatorics.Polycubes.ComplementaryFillShift
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.Polycubes.ComplementaryFillShift

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.ComplementaryFillShift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev certificateArena : Arena where
  signature := signature
  Law T := ∀ {d : ℕ} (left right : Fin d → ℕ) (D : ℕ),
    (bilateralAxes left right).card ≤ D →
    (∃ σ : Fin d → Bool, feasible left right D σ ∧
      feasible left right D (fun i => !(σ i))) →
    let A := signFamily left right D
    ∃ hA : A.Nonempty, ∃ N : ℕ → ℕ, ∃ R p : ℕ,
      (∀ w, 0 < w → AttainableBy left right w (T.readout () () D) (N w) ∧
        ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
      (∀ r : ℕ, 2 * (N (r + 1) : ℤ) =
        2 * (r + 1) * D - ((bilateralAxes left right).card : ℤ) * r + gridLevel A hA r) ∧
      (∀ r, Even r → gridLevel A hA r = 0) ∧
      Odd R ∧ (p = 1 ∨ p = 2) ∧
      (∀ r, Odd r → gridLevel A hA r ≤ gridLevel A hA R ∧
        (gridLevel A hA r = gridLevel A hA R ↔ R ≤ r)) ∧
      (p = 1 ↔ ∃ y : Axis left right → ℤ, (∀ i, Odd (y i)) ∧ ∀ σ ∈ A, 0 ≤ ∑ i, σ i * y i) ∧
      ∀ r B a : ℕ, 0 < r → 0 < B →
        ((∀ b ≥ B, N (b+r) = N b+a) ↔
          p ∣ r ∧ R ≤ B ∧ 2*a = (2*D-(bilateralAxes left right).card)*r)

private theorem certificate_rejected : ¬ certificateArena.Law one := by
  intro h
  let L : Fin 0 → ℕ := Fin.elim0
  let σ : Fin 0 → Bool := Fin.elim0
  have hk : (bilateralAxes L L).card = 0 := by decide
  obtain ⟨_, N, _, _, hN, _⟩ := h L L 0 (by rw [hk]) ⟨σ, Nat.zero_le _, Nat.zero_le _⟩
  have hbad : AttainableBy L L 1 1 (N 1) := (hN 1 Nat.one_pos).1
  obtain ⟨_, _, ⟨_, s, _, hs⟩, _⟩ := hbad
  simp [coarseDist, Finset.univ_eq_empty] at hs

def certificateFamily : Registration certificateArena (type_of% @complementary_fill_shift_classifier) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@complementary_fill_shift_classifier,one,certificate_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ certificate_rejected
  dependence := depends

def certificateRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@complementary_fill_shift_classifier) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.ComplementaryFillShift.complementary_fill_shift_classifier.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ComplementaryFillShift.certificateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨certificateArena⟩
  objectArena := .source ⟨certificateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source certificateArena ⟨certificateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ComplementaryFillShift
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "fn", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ComplementaryFillShift
