import D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds

open _root_.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
open _root_.D5.S3.ConceptDynamics.Sufficiency.OrthantLocality (localityRadius)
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

private abbrev signatureZ := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def actualZ : Realization signatureZ :=
  realize signatureZ (fun _ _ x => x) (fun e => nomatch e)

private theorem dependsZ : ObservationalDependence signatureZ actualZ := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℤ) ≠ 1
  decide

private def low : Realization signatureZ :=
  realize signatureZ (fun _ _ _ => -1000) (fun e => nomatch e)

private def addTwo : Realization signatureN :=
  realize signatureN (fun _ _ x => x + 2) (fun e => nomatch e)

private def one : Realization signatureN :=
  realize signatureN (fun _ _ _ => 1) (fun e => nomatch e)

private def succ : Realization signatureN :=
  realize signatureN (fun _ _ x => x + 1) (fun e => nomatch e)

namespace DeltaGame

private abbrev arena : Arena where
  signature := signatureZ
  Law R := ∀ {n d : ℕ}, 2 ≤ n → 0 < d →
    IsGreatest {k : ℤ | ∃ A : Fin d → Fin d → ℤˣ, ∀ s : Fin d → ℤ,
      (∀ j, Odd (s j) ∧ |s j| ≤ (n : ℤ) - 1) →
        ∃ i, R.readout () () k ≤ ∑ j, (A i j : ℤ) * s j} (delta n d)

private theorem low_fails : ¬ arena.Law low := by
  intro h
  have hg := h (n := 2) (d := 1) le_rfl one_pos
  have := @hg.2 (delta 2 1 + 1) (by
    rw [Set.mem_ofPred_eq]
    refine ⟨fun _ _ => 1, fun s hs => ⟨0, ?_⟩⟩
    change (-1000 : ℤ) ≤ _
    have h0 := (hs 0).2
    rw [abs_le] at h0
    simp only [Fin.sum_univ_one, Units.val_one, one_mul]
    push_cast at h0
    linarith)
  omega

def family : Registration arena (type_of% @delta_isGreatest) where
  actual := actualZ
  bridge := Iff.rfl
  variation := ⟨@delta_isGreatest, low, low_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ low_fails
  dependence := dependsZ

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@delta_isGreatest) (Realization signatureZ) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds.delta_isGreatest.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds.DeltaGame.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signatureZ (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DeltaGame

namespace EpsGame

private abbrev arena : Arena where
  signature := signatureZ
  Law R := ∀ {d : ℕ}, 0 < d →
    IsGreatest {k : ℤ | ∃ (A : Fin d → Fin d → ℤˣ) (σ : Fin d → ℤˣ), ∀ s : Fin d → ℤ,
      (∀ j, s j = 1 ∨ s j = -1) →
        (∃ i, k ≤ ∑ j, (A i j : ℤ) * s j) ∨
          R.readout () () k ≤ ∑ j, (σ j : ℤ) * s j - 4} (eps d)

private theorem low_fails : ¬ arena.Law low := by
  intro h
  have hg := h (d := 1) one_pos
  have := @hg.2 (eps 1 + 1) (by
    rw [Set.mem_ofPred_eq]
    refine ⟨fun _ _ => 1, fun _ => 1, fun s hs => Or.inr ?_⟩
    change (-1000 : ℤ) ≤ _
    simp only [Fin.sum_univ_one, Units.val_one, one_mul]
    rcases hs 0 with h0 | h0 <;> rw [h0] <;> norm_num)
  omega

def family : Registration arena (type_of% @eps_isGreatest) where
  actual := actualZ
  bridge := Iff.rfl
  variation := ⟨@eps_isGreatest, low, low_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ low_fails
  dependence := dependsZ

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eps_isGreatest) (Realization signatureZ) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds.eps_isGreatest.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds.EpsGame.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signatureZ (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EpsGame

namespace PairBound

private abbrev arena : Arena where
  signature := signatureN
  Law R := ∀ {n d : ℕ}, 0 < n → 2 ≤ d →
    pairBound (R.readout () () n) d ≤ localityRadius n d ∧
      (Odd n → localityRadius n d = pairBound n d)

private theorem addTwo_fails : ¬ arena.Law addTwo := by
  intro h
  obtain ⟨h1, h2⟩ := h (n := 1) (d := 2) one_pos le_rfl
  change pairBound 3 2 ≤ localityRadius 1 2 at h1
  rw [h2 odd_one] at h1
  exact absurd h1 (by decide)

def family : Registration arena (type_of% @pairBound_le_localityRadius) where
  actual := actualN
  bridge := Iff.rfl
  variation := ⟨@pairBound_le_localityRadius, addTwo, addTwo_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ addTwo_fails
  dependence := dependsN

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairBound_le_localityRadius) (Realization signatureN) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds.pairBound_le_localityRadius.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds.PairBound.family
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
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PairBound

namespace EvenBounds

private abbrev arena : Arena where
  signature := signatureN
  Law R := ∀ {n d : ℕ}, Even n → 0 < n → 0 < d →
    ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + delta n d ≤
        2 * (localityRadius (R.readout () () n) d : ℤ) ∧
      2 * (localityRadius n d : ℤ) ≤
        ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + max (delta 2 d) ((d : ℤ) - 2 * n) ∧
      ((d : ℤ) ≤ 2 * n + delta 2 d → delta n d = delta 2 d →
        2 * (localityRadius n d : ℤ) = ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + delta n d)

private theorem one_fails : ¬ arena.Law one := by
  intro h
  have h1 := (h (n := 2) (d := 2) even_two two_pos two_pos).1
  change (((2 : ℕ) : ℤ) + 2) * (((2 : ℕ) : ℤ) - 1) + 2 + delta 2 2 ≤
    2 * ((localityRadius 1 2 : ℕ) : ℤ) at h1
  have hl : localityRadius 1 2 = 1 := by
    rw [(pairBound_le_localityRadius one_pos le_rfl).2 odd_one]
    decide
  have hδ : (-3 : ℤ) ≤ delta 2 2 := (delta_isGreatest le_rfl two_pos).2 (by
    rw [Set.mem_ofPred_eq]
    refine ⟨fun _ _ => 1, fun s hs => ⟨0, ?_⟩⟩
    have h0 := (hs 0).2
    have h1 := (hs 1).2
    rw [abs_le] at h0 h1
    simp only [Fin.sum_univ_two, Units.val_one, one_mul]
    push_cast at h0 h1
    linarith)
  rw [hl] at h1
  push_cast at h1
  linarith

def family : Registration arena (type_of% @localityRadius_even_bounds) where
  actual := actualN
  bridge := Iff.rfl
  variation := ⟨@localityRadius_even_bounds, one, one_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ one_fails
  dependence := dependsN

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@localityRadius_even_bounds) (Realization signatureN) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds.localityRadius_even_bounds.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds.EvenBounds.family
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
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EvenBounds

namespace WidthTwo

private abbrev arena : Arena where
  signature := signatureN
  Law R := ∀ {d : ℕ}, 0 < d →
    2 * (localityRadius 2 d : ℤ) = (R.readout () () d : ℤ) + 4 + eps d

private theorem succ_fails : ¬ arena.Law succ := by
  intro h
  have h1 := h (d := 1) one_pos
  have h2 := localityRadius_two (d := 1) one_pos
  change 2 * ((localityRadius 2 1 : ℕ) : ℤ) = ((1 + 1 : ℕ) : ℤ) + 4 + eps 1 at h1
  push_cast at h1 h2
  linarith

def family : Registration arena (type_of% @localityRadius_two) where
  actual := actualN
  bridge := Iff.rfl
  variation := ⟨@localityRadius_two, succ, succ_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ succ_fails
  dependence := dependsN

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@localityRadius_two) (Realization signatureN) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds.localityRadius_two.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds.WidthTwo.family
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
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WidthTwo

end
end Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
