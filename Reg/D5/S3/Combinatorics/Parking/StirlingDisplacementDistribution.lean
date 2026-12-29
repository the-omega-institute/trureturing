import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Parking.StirlingDisplacementDistribution

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Parking.StirlingDisplacementDistribution

open _root_.D5.S3.Combinatorics.Parking.StirlingDisplacementDistribution
open _root_.D5.S3.Combinatorics.Parking.StirlingLuckyCount (Word)
open _root_.D5.S3.Combinatorics.Parking.StirlingLuckyCount.CountTransfer (stirlingWordsFintype)
open _root_.D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum (IsStirling dis)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

attribute [local instance] stirlingWordsFintype

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Nat Word (fun _ => List Nat)

private def actual : Realization signature :=
  realize signature (fun _ n (w : Word n) => dis w.val) (fun e => nomatch e)

private def emptyReadout : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : Nat,
    displacementSupport n = Finset.univ.image (fun w : Word n => R.readout () n w) ∧
      ∀ d : List Nat, displacementWeight n d =
        (Finset.univ.filter (fun w : Word n => R.readout () n w = d)).card

private theorem isStirling_pairBlocks (a b : Nat)
    (h : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) : IsStirling 2 [a, a, b, b] := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine ⟨rfl, ?_, ?_⟩
    · intro v
      by_cases h₁ : 1 = v
      · subst v
        decide
      by_cases h₂ : 2 = v
      · subst v
        decide
      have hv : ¬ (1 ≤ v ∧ v ≤ 2) := by omega
      simp [hv, h₁, h₂]
    · intro v u _ hsub
      have hv := hsub.subset (by simp : v ∈ [v, u, v])
      have hu := hsub.subset (by simp : u ∈ [v, u, v])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hu
      have hv' : v = 1 ∨ v = 2 := by tauto
      have hu' : u = 1 ∨ u = 2 := by tauto
      rcases hv' with rfl | rfl <;> rcases hu' with rfl | rfl <;> revert hsub <;> decide

private def word1122 : Word 2 :=
  ⟨[1, 1, 2, 2], isStirling_pairBlocks 1 2 (Or.inl ⟨rfl, rfl⟩)⟩

private def word2211 : Word 2 :=
  ⟨[2, 2, 1, 1], isStirling_pairBlocks 2 1 (Or.inr ⟨rfl, rfl⟩)⟩

private theorem dis_word1122 : dis word1122.val = [0, 1, 1, 2] := rfl

private theorem dis_word2211 : dis word2211.val = [0, 1, 0, 3] := rfl

private theorem empty_rejected : ¬ arena.Law emptyReadout := by
  intro h
  have hmem : dis word1122.val ∈ displacementSupport 2 := by
    rw [(result 2).1]
    exact Finset.mem_image.mpr ⟨word1122, Finset.mem_univ _, rfl⟩
  rw [(h 2).1] at hmem
  obtain ⟨_, _, hdis⟩ := Finset.mem_image.mp hmem
  change [] = dis word1122.val at hdis
  rw [dis_word1122] at hdis
  cases hdis

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨2, word1122, word2211, ?_⟩
  change dis word1122.val ≠ dis word2211.val
  rw [dis_word1122, dis_word2211]
  decide

def displacementFamily : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, emptyReadout, empty_rejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual emptyReadout empty_rejected
  dependence := dependence

def displacementAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := .str ``result "__information_unit"
  realizationName := ``displacementFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨displacementFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n (w : Word n) => dis w.val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Parking.StirlingDisplacementDistribution
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "fn", "arg", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Parking.StirlingDisplacementDistribution
