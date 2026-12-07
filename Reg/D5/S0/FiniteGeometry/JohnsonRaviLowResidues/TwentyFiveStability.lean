import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveStability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveStability

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset Module

noncomputable section

abbrev Params := Σ n : ℕ, Fin 4 → Ambient n

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  Params (fun p => Finset (Ambient p.1)) (fun p => Finset (Ambient p.1))

def actual : Realization signature :=
  realize signature (fun _ p B => majorityRound (Submodule.span F (Set.range p.2)) B)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => {0}) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {f : Fin 4 → Ambient n} {a : Ambient n}
      (B : Finset (Ambient n)) (_hf : LinearIndependent F f)
      (_hcap : ∀ i, B.card - shiftCount B (f i) ≤ 24)
      (_htrans : B.card - shiftCount B a ≤ 24),
    ∀ x, a + x ∈ R.readout () ⟨n, f⟩ B ↔
      x ∈ majorityRound (Submodule.span F (Set.range f)) B

private abbrev basis : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let a : Ambient 4 := fun _ => 1
  have hbad := @h 4 basis a ∅ (Pi.basisFun F (Fin 4)).linearIndependent (by simp) (by simp) (-a)
  simp [rejected, realize, majorityRound] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨4, basis⟩, ∅, univ, ?_⟩
  change majorityRound (Submodule.span F (Set.range basis)) ∅ ≠
    majorityRound (Submodule.span F (Set.range basis)) univ
  rw [(Pi.basisFun F (Fin 4)).span_eq]
  have hmem : (0 : Ambient 4) ∈ majorityRound (⊤ : Submodule F (Ambient 4)) univ := by
    simp [majorityRound]
  intro heq
  rw [← heq] at hmem
  simp [majorityRound] at hmem

def family : Registration arena (type_of% (@majority_stable_of_cap24)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@majority_stable_of_cap24, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@majority_stable_of_cap24) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25.majority_stable_of_cap24.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveStability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p B => majorityRound (Submodule.span F (Set.range p.2)) B)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveStability
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveStability
