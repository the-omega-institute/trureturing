import D5.S3.Arith.FiniteFields.ProjectiveSidon
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Reg.Support.UniverseSingleReadout

/-! Source-bound registrations for the generic projective 2-Sidon laws. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon

open _root_.D5.S3.Arith.FiniteFields.ProjectiveSidon
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

universe u

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev Sample := ULift.{u} (ZMod 7)

namespace EquationComm

private abbrev Params := Σ F : Type u, Σ _ : Field F, Σ _ : F, Σ _ : F, Σ _ : F, F

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => p.1) (fun p => p.1)

private def observe (p : Params.{u}) (v : p.1) : p.1 :=
  @equation p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 v

private def actual : Realization signature.{u} :=
  realize signature (fun _ => observe) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ =>
    letI : Field p.1 := p.2.1
    0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {F : Type u} [field : Field F] (a b c u v : F),
    R.readout () ⟨F, field, a, b, c, u⟩ v = equation a b c v u

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  have hEq := h (F := Sample.{u}) 0 1 0 0 1
  change (0 : Sample.{u}) = equation 0 1 0 1 0 at hEq
  exact (zero_ne_one : (0 : Sample.{u}) ≠ 1) (by simpa [equation] using hEq)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨Sample.{u}, inferInstance, 0, 1, 0, 0⟩, 0, 1, ?_⟩
  change equation 0 1 0 0 (0 : Sample.{u}) ≠ equation 0 1 0 0 1
  simpa [equation] using (zero_ne_one : (0 : Sample.{u}) ≠ 1)

def family : Registration arena.{u} (type_of% @equation_comm.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equation_comm.{u}, rejected, rejectedLaw⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equation_comm.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.FiniteFields.ProjectiveSidon.equation_comm.audit
  realizationName := `Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon.EquationComm.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.FiniteFields.ProjectiveSidon
    definition := none
    coordinates := #[0, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EquationComm

namespace MemSolutionPairs

private abbrev Params := Σ F : Type u, Σ _ : DecidableEq F, F

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => p.1) (fun p => Finset p.1)

private def observe (p : Params.{u}) (v : p.1) : Finset p.1 :=
  letI : DecidableEq p.1 := p.2.1
  {p.2.2, v}

private def actual : Realization signature.{u} :=
  realize signature (fun _ => observe) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {F : Type u} [Field F] [decEq : DecidableEq F]
    {s t : Finset F} {a b c : F},
    t ∈ solutionPairs s a b c ↔
      ∃ u v : F, u ∈ s ∧ v ∈ s ∧ u ≠ v ∧
        t = R.readout () ⟨F, decEq, u⟩ v ∧ equation a b c u v = 0

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  let t : Finset Sample.{u} := {0, 1}
  have ht : t ∈ solutionPairs t 0 0 0 :=
    mem_solutionPairs.mpr ⟨0, 1, by simp [t], by simp [t], zero_ne_one, rfl, by simp [equation]⟩
  have h' := h (F := Sample.{u}) (s := t) (t := t) (a := 0) (b := 0) (c := 0)
  obtain ⟨_, _, _, _, _, hempty, _⟩ := h'.mp ht
  change t = ∅ at hempty
  have h0 : (0 : Sample.{u}) ∈ t := by simp [t]
  simpa [hempty] using h0

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨Sample.{u}, inferInstance, 0⟩, 0, 1, ?_⟩
  change ({0, 0} : Finset Sample.{u}) ≠ {0, 1}
  intro h
  have h1 : (1 : Sample.{u}) ∈ ({0, 1} : Finset Sample.{u}) := by simp
  rw [← h] at h1
  exact (one_ne_zero : (1 : Sample.{u}) ≠ 0) (by simpa [Finset.mem_insert] using h1)

def family : Registration arena.{u} (type_of% @mem_solutionPairs.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_solutionPairs.{u}, rejected, rejectedLaw⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_solutionPairs.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.FiniteFields.ProjectiveSidon.mem_solutionPairs.audit
  realizationName := `Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon.MemSolutionPairs.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.FiniteFields.ProjectiveSidon
    definition := none
    coordinates := #[0, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MemSolutionPairs

private def sampleRemaining : List Sample.{u} :=
  (((Finset.univ : Finset Sample.{u}).erase 0).erase 1).toList

private theorem sampleRemaining_univ :
    (sampleRemaining.{u} : Multiset Sample.{u}) =
      (((Finset.univ : Finset Sample.{u}).erase 0).erase 1).val :=
  Finset.coe_toList _

namespace CardLeOfCertificate

private abbrev signature : Signature :=
  UniverseSingleReadout.signature (Type u) Finset (fun _ => ℕ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ s => s.card) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => sampleRemaining.{u}.length + 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {F : Type u} [Field F] [DecidableEq F] [Fintype F]
    (remaining : List F) (n : ℕ)
    (_remaining_univ : (remaining : Multiset F) = (((Finset.univ : Finset F).erase 0).erase 1).val)
    (_certificate_valid : ((remaining.sublistsLen n).all fun l => rejects (0 :: 1 :: l)) = true)
    (s : Finset F) (_hs : IsProjectiveTwoSidon s), R.readout () F s ≤ n + 1

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  let remaining := sampleRemaining.{u}
  have hv : ((remaining.sublistsLen (remaining.length + 1)).all
      fun l => rejects (0 :: 1 :: l)) = true := by
    simp only [List.sublistsLen_of_length_lt (Nat.lt_succ_self remaining.length), List.all_nil]
  have hsidon : IsProjectiveTwoSidon (∅ : Finset Sample.{u}) := by
    intro a b c _
    change (solutionPairs (∅ : Finset Sample.{u}) a b c).card ≤ 2
    have hEmpty : solutionPairs (∅ : Finset Sample.{u}) a b c = ∅ := by
      apply Finset.ext
      intro t
      simp [mem_solutionPairs]
    simp [hEmpty]
  have hle := h remaining (remaining.length + 1) sampleRemaining_univ hv ∅ hsidon
  change remaining.length + 3 ≤ (remaining.length + 1) + 1 at hle
  omega

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨Sample.{u}, ∅, {(0 : Sample.{u})}, ?_⟩
  change (∅ : Finset Sample.{u}).card ≠ ({0} : Finset Sample.{u}).card
  simp

def family : Registration arena.{u} (type_of% @card_le_of_certificate.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_le_of_certificate.{u}, rejected, rejectedLaw⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_le_of_certificate.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.FiniteFields.ProjectiveSidon.card_le_of_certificate.audit
  realizationName := `Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon.CardLeOfCertificate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.FiniteFields.ProjectiveSidon
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CardLeOfCertificate

namespace CheckGoodSound

private abbrev Params := Σ F : Type u, Σ _ : Field F, Σ _ : DecidableEq F, List F

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => List p.1) (fun _ => Bool)

private def observe (p : Params.{u}) (s : List p.1) : Bool :=
  @checkGood p.1 p.2.1 p.2.2.1 p.2.2.2 s

private def actual : Realization signature.{u} :=
  realize signature (fun _ => observe) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {F : Type u} [field : Field F] [decEq : DecidableEq F] [Fintype F]
    (remaining : List F)
    (_remaining_univ : (remaining : Multiset F) = (((Finset.univ : Finset F).erase 0).erase 1).val)
    (s : List F) (_h : R.readout () ⟨F, field, decEq, remaining⟩ s = true),
    IsProjectiveTwoSidon s.toFinset

private def badList : List Sample.{u} := [0, 1, 2, 3, 4, 5]

private theorem badList_not_sidon : ¬ IsProjectiveTwoSidon badList.{u}.toFinset := by
  intro h
  have hdisc : (1 : Sample.{u}) ^ 2 - 0 * 2 ≠ 0 := by simp
  have hle := h 0 1 2 hdisc
  change (solutionPairs badList.{u}.toFinset 0 1 2).card ≤ 2 at hle
  let pairs : Finset (Finset Sample.{u}) := {{0, 5}, {1, 4}, {2, 3}}
  have hpairs : pairs ⊆ solutionPairs badList.{u}.toFinset 0 1 2 := by
    intro t ht
    simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact mem_solutionPairs.mpr ⟨0, 5, by decide, by decide, by decide, rfl, by decide⟩
    · exact mem_solutionPairs.mpr ⟨1, 4, by decide, by decide, by decide, rfl, by decide⟩
    · exact mem_solutionPairs.mpr ⟨2, 3, by decide, by decide, by decide, rfl, by decide⟩
  have hcard : pairs.card = 3 := by decide
  have hle' := (Finset.card_le_card hpairs).trans hle
  rw [hcard] at hle'
  omega

private theorem empty_checks_true (remaining : List Sample.{u}) :
    checkGood remaining [] = true := by
  unfold checkGood
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro c _
    change (decide ((1 : Sample.{u}) ^ 2 - 0 * c = 0) || true) = true
    simp
  · intro b _
    apply List.all_eq_true.mpr
    intro c _
    change (decide (b ^ 2 - 1 * c = 0) || true) = true
    simp

private theorem rejectedLaw : ¬ arena.{u}.Law rejected := by
  intro h
  exact badList_not_sidon (h sampleRemaining.{u} sampleRemaining_univ badList.{u} rfl)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨Sample.{u}, inferInstance, inferInstance, sampleRemaining.{u}⟩, [], badList.{u}, ?_⟩
  change checkGood sampleRemaining.{u} [] ≠ checkGood sampleRemaining.{u} badList.{u}
  rw [empty_checks_true]
  intro h
  exact badList_not_sidon
    (checkGood_sound sampleRemaining.{u} sampleRemaining_univ badList.{u} h.symm)

def family : Registration arena.{u} (type_of% @checkGood_sound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@checkGood_sound.{u}, rejected, rejectedLaw⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@checkGood_sound.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.FiniteFields.ProjectiveSidon.checkGood_sound.audit
  realizationName := `Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon.CheckGoodSound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.FiniteFields.ProjectiveSidon
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CheckGoodSound

end
end Reg.D5.S3.Arith.FiniteFields.ProjectiveSidon
