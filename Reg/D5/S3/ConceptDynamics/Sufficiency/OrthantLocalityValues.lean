import D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues

open _root_.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues
open _root_.D5.S3.ConceptDynamics.Sufficiency.OrthantLocality (localityRadius)
open _root_.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signatureN := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actualN : Realization signatureN :=
  realize signatureN (fun _ _ x => x) (fun e => nomatch e)

private theorem dependsN : ObservationalDependence signatureN actualN := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private def one : Realization signatureN :=
  realize signatureN (fun _ _ _ => 1) (fun e => nomatch e)

private def succ : Realization signatureN :=
  realize signatureN (fun _ _ x => x + 1) (fun e => nomatch e)

private def two : Realization signatureN :=
  realize signatureN (fun _ _ _ => 2) (fun e => nomatch e)

/-- Width one leaves no odd vector in the box, so the sign game is `0`. -/
private theorem delta_one_three : delta 1 3 = 0 := by
  have hE : IsEmpty (oddBox 1 3) := ⟨fun ⟨s, hs⟩ => by
    simp only [oddBox, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs 0
    have h0 : s 0 = 0 := by push_cast at h1 h2; omega
    rw [h0] at h3
    exact absurd h3 (by decide)⟩
  have hA : ∀ A : Fin 3 → Fin 3 → ℤˣ, ⨅ s : oddBox 1 3, rowMax A s = 0 := fun A => by
    show sInf (Set.range _) = 0
    rw [Set.range_eq_empty, Int.csInf_empty]
  unfold delta
  simp only [hA, ciSup_const]

namespace SignBounds

private abbrev arena : Arena where
  signature := signatureN
  Law R := ∀ {n d : ℕ}, 2 ≤ n → 0 < d →
    (∀ j : ℕ, 2 ^ j ≤ d → j % 2 = d % 2 → (R.readout () () j : ℤ) ≤ delta n d) ∧
      (Odd d → 7 ≤ d → 3 ≤ delta n d) ∧ (Even d → 12 ≤ d → 4 ≤ delta n d) ∧
      delta n d ≤ delta 2 d ∧
      ∀ ρ : ℕ, d * ∑ j ∈ Finset.range (ρ + 1), d.choose j < 2 ^ d →
        delta n d ≤ (d : ℤ) - 2 * ρ - 2

private theorem succ_fails : ¬ arena.Law succ := by
  intro h
  have h1 := (h (n := 2) (d := 2) le_rfl two_pos).1 0 (by norm_num) (by norm_num)
  change ((0 + 1 : ℕ) : ℤ) ≤ delta 2 2 at h1
  rw [(delta_values (n := 2) le_rfl).1] at h1
  exact absurd h1 (by decide)

def family : Registration arena (type_of% @delta_bounds) where
  actual := actualN
  bridge := Iff.rfl
  variation := ⟨@delta_bounds, succ, succ_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ succ_fails
  dependence := dependsN

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@delta_bounds) (Realization signatureN) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues.delta_bounds.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues.SignBounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signatureN (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SignBounds

namespace SignValues

private abbrev arena : Arena where
  signature := signatureN
  Law R := ∀ {n : ℕ}, 2 ≤ n →
    delta n 2 = 0 ∧ delta (R.readout () () n) 3 = 1 ∧ delta n 4 = 2 ∧ delta n 5 = 1 ∧
      delta n 6 = 2 ∧ delta n 7 = 3 ∧ delta n 8 = 2 ∧ delta n 9 = 3 ∧ delta n 12 = 4

/-- The values do not depend on the width for `n ≥ 2`, so only a readout below `2` can break the
law; the constant readout `1` does so through the empty box of width one. -/
private theorem one_fails : ¬ arena.Law one := by
  intro h
  have h1 := (h (n := 2) le_rfl).2.1
  change delta 1 3 = 1 at h1
  rw [delta_one_three] at h1
  exact absurd h1 (by decide)

def family : Registration arena (type_of% @delta_values) where
  actual := actualN
  bridge := Iff.rfl
  variation := ⟨@delta_values, one, one_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ one_fails
  dependence := dependsN

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@delta_values) (Realization signatureN) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues.delta_values.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues.SignValues.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signatureN (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SignValues

namespace EvenValues

private abbrev arena : Arena where
  signature := signatureN
  Law R := ∀ {n : ℕ}, Even n → 0 < n →
    localityRadius n 2 = 2 * R.readout () () n - 1 ∧ 2 * localityRadius n 3 = 5 * n - 2 ∧
      localityRadius n 4 = 3 * n - 1 ∧ 2 * localityRadius n 5 = 7 * n - 4 ∧
      localityRadius n 6 = 4 * n - 2 ∧ 2 * localityRadius n 7 = 9 * n - 4 ∧
      localityRadius n 8 = 5 * n - 3 ∧ 2 * localityRadius n 9 = 11 * n - 6 ∧
      localityRadius n 12 = 7 * n - 4

private theorem succ_fails : ¬ arena.Law succ := by
  intro h
  have h1 := (h (n := 2) even_two two_pos).1
  have h2 := (localityRadius_even_values (n := 2) even_two two_pos).1
  change localityRadius 2 2 = 2 * (2 + 1) - 1 at h1
  omega

def family : Registration arena (type_of% @localityRadius_even_values) where
  actual := actualN
  bridge := Iff.rfl
  variation := ⟨@localityRadius_even_values, succ, succ_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ succ_fails
  dependence := dependsN

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@localityRadius_even_values) (Realization signatureN) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues.localityRadius_even_values.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues.EvenValues.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signatureN (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenValues

namespace PairsSuffice

private abbrev arena : Arena where
  signature := signatureN
  Law R := ∀ {n d : ℕ}, 0 < n → 2 ≤ d →
    (localityRadius n d = pairBound n d ↔ Odd n ∨ R.readout () () d = 2 ∨ d = 3 ∨ d = 5)

private theorem two_fails : ¬ arena.Law two := by
  intro h
  have h1 := (h (n := 2) (d := 4) two_pos (by norm_num)).mpr (Or.inr (Or.inl rfl))
  have h2 := (localityRadius_eq_pairBound_iff (n := 2) (d := 4) two_pos (by norm_num)).mp h1
  rcases h2 with h3 | h3 | h3 | h3
  · exact absurd h3 (by decide)
  all_goals omega

def family : Registration arena (type_of% @localityRadius_eq_pairBound_iff) where
  actual := actualN
  bridge := Iff.rfl
  variation := ⟨@localityRadius_eq_pairBound_iff, two, two_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ two_fails
  dependence := dependsN

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@localityRadius_eq_pairBound_iff) (Realization signatureN) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues.localityRadius_eq_pairBound_iff.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues.PairsSuffice.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signatureN (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairsSuffice

namespace Excess

private abbrev arena : Arena where
  signature := signatureN
  Law R := ∀ {n d : ℕ}, Even n → 0 < n →
    (∀ j : ℕ, 2 ^ j ≤ d → j % 2 = d % 2 →
      (j : ℤ) - ((d % 2 : ℕ) : ℤ) ≤ 2 * ((localityRadius n d : ℤ) - pairBound n d)) ∧
    (∀ B : ℕ, 2 * 4 ^ B ≤ d → pairBound n d + R.readout () () B ≤ localityRadius n d)

private theorem two_fails : ¬ arena.Law two := by
  intro h
  have h1 := (h (n := 2) (d := 4) even_two two_pos).2 0 (by norm_num)
  change pairBound 2 4 + 2 ≤ localityRadius 2 4 at h1
  rw [(localityRadius_even_values (n := 2) even_two two_pos).2.2.1] at h1
  exact absurd h1 (by decide)

def family : Registration arena (type_of% @localityRadius_sub_pairBound) where
  actual := actualN
  bridge := Iff.rfl
  variation := ⟨@localityRadius_sub_pairBound, two, two_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ two_fails
  dependence := dependsN

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@localityRadius_sub_pairBound) (Realization signatureN) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues.localityRadius_sub_pairBound.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues.Excess.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signatureN (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Excess

end
end Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues
