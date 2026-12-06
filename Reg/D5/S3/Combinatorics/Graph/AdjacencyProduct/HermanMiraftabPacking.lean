import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking

/-! The observed threshold is the product of the constant and the square root of the order. -/

namespace Reg.D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking

set_option autoImplicit false

universe u

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Type u) (fun _ => ℝ) (fun _ => ℝ)

noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ G c => c * Real.sqrt (Nat.card G : ℝ)) (fun e => nomatch e)

def zeroThreshold : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ c : ℝ,
    (0 < c ∧
      ∀ (G : Type u) [Group G] [Finite G] (a b : ℕ), 0 < a → 0 < b →
        (a : ℝ) * b ≤ R.readout () G c →
        ∃ S T : Set G, S.ncard = a ∧ T.ncard = b ∧
          ∀ z : G, {p : G × G | p ∈ S ×ˢ T ∧ p.1 * p.2 = z}.ncard ≤ 1) ↔
      0 < c ∧ c < 2

abbrev boundedArena : Arena where
  signature := signature.{u}
  Law R := ∀ c : ℝ,
    (0 < c ∧
      ∀ (G : Type u) [Group G] [Finite G] (a b : ℕ), 0 < a → 0 < b →
        a ≤ Nat.card G → b ≤ Nat.card G →
        (a : ℝ) * b ≤ R.readout () G c →
        ∃ S T : Set G, S.ncard = a ∧ T.ncard = b ∧
          ∀ z : G, {p : G × G | p ∈ S ×ˢ T ∧ p.1 * p.2 = z}.ncard ≤ 1) ↔
      0 < c ∧ c < 4 / Real.sqrt 3

private theorem zeroThreshold_impossible {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ¬ (a : ℝ) * b ≤ 0 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  exact not_le_of_gt (mul_pos ha' hb')

private theorem zeroThreshold_fails : ¬ arena.{u}.Law zeroThreshold := by
  intro h
  have hcut := (h 2).mp ⟨by norm_num, by
    intro G _ _ a b ha hb hsize
    exact (zeroThreshold_impossible ha hb hsize).elim⟩
  exact (lt_irrefl _) hcut.2

private theorem zeroThreshold_fails_bounded : ¬ boundedArena.{u}.Law zeroThreshold := by
  intro h
  have hcut := (h (4 / Real.sqrt 3)).mp ⟨by positivity, by
    intro G _ _ a b ha hb _ _ hsize
    exact (zeroThreshold_impossible ha hb hsize).elim⟩
  exact (lt_irrefl _) hcut.2

private theorem threshold_depends : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨ULift.{u} (Multiplicative (ZMod 1)), 0, 1, ?_⟩
  change (0 : ℝ) * Real.sqrt (Nat.card (ULift.{u} (Multiplicative (ZMod 1))) : ℝ) ≠
    1 * Real.sqrt (Nat.card (ULift.{u} (Multiplicative (ZMod 1))) : ℝ)
  simp [Nat.card_eq_fintype_card]

noncomputable def family : Registration arena.{u} (type_of% @admissible_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@admissible_iff.{u}, zeroThreshold, zeroThreshold_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual zeroThreshold zeroThreshold_fails
  dependence := threshold_depends

noncomputable def boundedFamily :
    Registration boundedArena.{u} (type_of% @admissibleBounded_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@admissibleBounded_iff.{u}, zeroThreshold, zeroThreshold_fails_bounded⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    boundedArena.Law actual zeroThreshold zeroThreshold_fails_bounded
  dependence := threshold_depends

noncomputable def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@admissible_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking.admissible_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ G c => c * Real.sqrt (Nat.card G : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "body", "body", "body", "body",
        "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

noncomputable def boundedRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@admissibleBounded_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking.admissibleBounded_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking.boundedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundedArena⟩
  objectArena := .source ⟨boundedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundedArena ⟨boundedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ G c => c * Real.sqrt (Nat.card G : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking
