import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlatParameters
import Reg.Support.SingleDependentReadout

/-! Source-bound readouts for direction dimensions and the two-flat triple spectrum. -/

namespace Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlatParameters

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.AdditiveTripleSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open Module (finrank)
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev Space (n : ℕ) := Fin n → ZMod 3
private abbrev Direction (n : ℕ) := Submodule (ZMod 3) (Space n)

namespace Dimensions

private abbrev dimensionSignature :=
  signature ℕ Direction (fun _ => ℕ)

private def actual : Realization dimensionSignature :=
  realize dimensionSignature (fun _ _ U => finrank (ZMod 3) U) (fun e => nomatch e)

private def rejected : Realization dimensionSignature :=
  realize dimensionSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := dimensionSignature
  Law R := ∀ (n dU dW dI : ℕ),
    (∃ (U W : Direction n) (b : Space n),
      b ∉ U ⊔ W ∧ R.readout () n U = dU ∧ finrank (ZMod 3) W = dW ∧
        finrank (ZMod 3) ↥(U ⊓ W) = dI) ↔
    dI ≤ min dU dW ∧ dU + dW - dI < n

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_, _, _, _, h, _, _⟩ := (law 1 0 0 0).mpr (by decide)
  exact Nat.one_ne_zero h

private theorem dependence : ObservationalDependence dimensionSignature actual := by
  intro _
  refine ⟨1, ⊥, ⊤, ?_⟩
  change finrank (ZMod 3) (⊥ : Direction 1) ≠ finrank (ZMod 3) (⊤ : Direction 1)
  rw [finrank_bot, finrank_top, Module.finrank_fin_fun]
  exact Nat.zero_ne_one

def family : Registration arena (type_of% @twoFlat_dimensions_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨twoFlat_dimensions_iff, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoFlat_dimensions_iff) (Realization dimensionSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoFlat_dimensions_iff.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimensionSignature (fun _ _ U => finrank (ZMod 3) U)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlatParameters
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dimensions

namespace TripleCount

private abbrev Parameters := Σ n : ℕ, Finset (Space n)

private abbrev countSignature :=
  signature Parameters (fun p => Finset (Space p.1)) (fun _ => ℕ)

private def actual : Realization countSignature :=
  realize countSignature (fun _ p B => tripleCount p.2 B) (fun e => nomatch e)

private def rejected : Realization countSignature :=
  realize countSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := countSignature
  Law R := ∀ (n s t k : ℕ),
    (∃ (d c : Space n) (U W : Direction n) (A : Finset (Space n)),
      Disjoint (twoFlatCoset d U) (twoFlatCoset c W) ∧
      (twoFlatCoset d U ∪ twoFlatCoset c W).card = t ∧ A.card = s ∧
      R.readout () ⟨n, A⟩ (twoFlatCoset d U ∪ twoFlatCoset c W) = k) ↔
    ∃ dU dW dI : ℕ, dI ≤ min dU dW ∧ dU + dW - dI < n ∧
      let p := 3 ^ dU
      let q := 3 ^ dW
      let r := 3 ^ dI
      let h := 3 ^ (dU + dW - dI)
      p + q = t ∧
      ∃ m : Fin 5 → ℕ,
        (∀ i, m i ≤
          (![r, p - r, q - r, 2 * h, 3 ^ n - (p + q - r + 2 * h)] : Fin 5 → ℕ) i) ∧
        (∑ i, m i) = s ∧ (∑ i, m i * (![p + q, p, q, r, 0] : Fin 5 → ℕ) i) = k

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  let c : Space 1 := fun _ => 1
  have hc : c ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hd := (twoFlatCoset_disjoint_iff 0 c ⊥ ⊥).mpr (by simpa using hc)
  let t := (twoFlatCoset 0 (⊥ : Direction 1) ∪ twoFlatCoset c ⊥).card
  have hright := (twoAffineFlats_tripleCount_iff 1 0 t 0).mp
    ⟨0, c, ⊥, ⊥, ∅, hd, rfl, Finset.card_empty, by simp [tripleCount]⟩
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := (law 1 0 t 0).mpr hright
  exact Nat.one_ne_zero h

private theorem dependence : ObservationalDependence countSignature actual := by
  intro _
  refine ⟨⟨1, {0}⟩, ∅, {0}, ?_⟩
  change tripleCount ({0} : Finset (Space 1)) ∅ ≠ tripleCount {0} {0}
  simp only [tripleCount, Finset.product_empty, Finset.filter_empty, Finset.card_empty,
    Finset.singleton_product_singleton, Finset.filter_singleton, zero_add, ite_true,
    Finset.card_singleton]
  exact Nat.zero_ne_one

def family : Registration arena (type_of% @twoAffineFlats_tripleCount_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨twoAffineFlats_tripleCount_iff, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoAffineFlats_tripleCount_iff) (Realization countSignature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.AdditiveTripleSpectrum.twoAffineFlats_tripleCount_iff.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ p B => tripleCount p.2 B)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlatParameters
    definition := none
    coordinates := #[0, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TripleCount

end

end Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlatParameters
