import Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning
import D5.S3.Quantum.PureState.TrineEqualPairFrontier

/-! Source-bound audits for trine success with two equal probabilities. -/

namespace Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.TrineHeraldedCloning
open _root_.D5.S3.Quantum.PureState.TrineEqualPairFrontier
open TrineHeraldedCloning (GramMatrix meanResidualSignature actualMeanResidual zeroMeanResidual
  meanSuccessBoundEvidence primitivePhase primitivePhase_root soleRoleSensitivity)
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false

noncomputable section

def feasibleLaw (M : Realization meanResidualSignature) : Prop :=
  ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (σ : Fin 3 ≃ Fin 3) (p q : ℝ),
    (∃ S : GramMatrix, S.PosSemidef ∧
      (M.readout () ω S).PosSemidef ∧
      S (σ 0) (σ 0) = (p : ℂ) ∧ S (σ 1) (σ 1) = (q : ℂ) ∧ S (σ 2) (σ 2) = (q : ℂ)) ↔
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 6 / 7 ∧
      let b := min q (6 - 8 * q)
      2 ≤ Real.sqrt (p * (q + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b))

def maximumLaw (M : Realization meanResidualSignature) : Prop :=
  ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (σ : Fin 3 ≃ Fin 3) (p : ℝ),
    let feasible : Set ℝ := {q : ℝ | ∃ S : GramMatrix, S.PosSemidef ∧
      (M.readout () ω S).PosSemidef ∧
      S (σ 0) (σ 0) = (p : ℂ) ∧ S (σ 1) (σ 1) = (q : ℂ) ∧ S (σ 2) (σ 2) = (q : ℂ)}
    (feasible.Nonempty ↔ 0 ≤ p ∧ p ≤ 14 / 15) ∧
      (0 ≤ p ∧ p ≤ 14 / 15 → ∃ Q : ℝ, IsGreatest feasible Q ∧
        (if p ≤ 9 / 16 then Q = 6 / 7
         else if p ≤ 338 / 363 then
           Q ∈ Set.Icc (2 / 3) (6 / 7) ∧
             Real.sqrt (p * (6 - 7 * Q) / 2) + 8 * Real.sqrt ((1 - p) * (1 - Q)) = 2 ∧
             ∀ q ∈ Set.Icc (2 / 3) (6 / 7),
               Real.sqrt (p * (6 - 7 * q) / 2) + 8 * Real.sqrt ((1 - p) * (1 - q)) = 2 → q = Q
         else Q = ((2 * p + Real.sqrt (72 * p * (1 - p) * (14 - 15 * p))) /
           (28 - 27 * p)) ^ 2 / p))

abbrev feasibleArena : Arena where
  signature := meanResidualSignature
  Law := feasibleLaw

abbrev maximumArena : Arena where
  signature := meanResidualSignature
  Law := maximumLaw

private theorem zeroResidualWitness (ω : ℂ) :
    ∃ S : GramMatrix, S.PosSemidef ∧ (zeroMeanResidual.readout () ω S).PosSemidef ∧
      S 0 0 = (1 : ℂ) ∧ S 1 1 = (1 : ℂ) ∧ S 2 2 = (1 : ℂ) := by
  refine ⟨1, Matrix.PosSemidef.one, Matrix.PosSemidef.zero, ?_, ?_, ?_⟩ <;> simp

private theorem feasibleLawRejectsZero : ¬ feasibleLaw zeroMeanResidual := by
  intro h
  have hq := ((h primitivePhase primitivePhase_root (Equiv.refl (Fin 3)) 1 1).mp
    (zeroResidualWitness primitivePhase)).2.2.2.1
  norm_num at hq

private theorem maximumLawRejectsZero : ¬ maximumLaw zeroMeanResidual := by
  intro h
  have hp := ((h primitivePhase primitivePhase_root (Equiv.refl (Fin 3)) 1).1.mp
    ⟨1, zeroResidualWitness primitivePhase⟩).2
  norm_num at hp

def feasibleEvidence : Registration feasibleArena (type_of% (@equal_pair_success_feasible_iff)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation := ⟨@equal_pair_success_feasible_iff, zeroMeanResidual, feasibleLawRejectsZero⟩
  sensitivity := soleRoleSensitivity (A := feasibleArena) actualMeanResidual zeroMeanResidual
    rfl feasibleLawRejectsZero
  dependence := meanSuccessBoundEvidence.dependence

def maximumEvidence : Registration maximumArena (type_of% (@equal_pair_success_maximum_iff)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation := ⟨@equal_pair_success_maximum_iff, zeroMeanResidual, maximumLawRejectsZero⟩
  sensitivity := soleRoleSensitivity (A := maximumArena) actualMeanResidual zeroMeanResidual
    rfl maximumLawRejectsZero
  dependence := meanSuccessBoundEvidence.dependence

def feasibleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@equal_pair_success_feasible_iff) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.equal_pair_success_feasible_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.feasibleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨feasibleArena⟩
  objectArena := .source ⟨feasibleArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source feasibleArena ⟨feasibleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def maximumRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@equal_pair_success_maximum_iff) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.equal_pair_success_maximum_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.maximumEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨maximumArena⟩
  objectArena := .source ⟨maximumArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source maximumArena ⟨maximumEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "arg", "body", "arg", "body",
        "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier

namespace Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.TrineEqualPairFrontier
open LeanInformationAudit
open _root_.Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning (soleRoleSensitivity)

noncomputable section

abbrev junctionSignature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualJunction : Realization junctionSignature :=
  realize junctionSignature (fun _ _ p => upperScore p (2 / 3)) (fun e => nomatch e)

private def zeroJunction : Realization junctionSignature :=
  realize junctionSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev junctionArena : Arena where
  signature := junctionSignature
  Law M := ∀ {p : ℝ} (_hp : 0 ≤ p) (_hp₁ : p ≤ 1),
    (2 ≤ M.readout () () p ↔ p ≤ 338 / 363) ∧
      (M.readout () () p = 2 ↔ p = 338 / 363)

private theorem junctionLawRejectsZero : ¬ junctionArena.Law zeroJunction := by
  intro h
  have hzero : (2 : ℝ) ≤ 0 :=
    (h (p := 0) le_rfl (by norm_num)).1.mpr (by norm_num)
  norm_num at hzero

def junctionEvidence : Registration junctionArena (type_of% (@junction_threshold)) where
  actual := actualJunction
  bridge := Iff.rfl
  variation := ⟨@junction_threshold, zeroJunction, junctionLawRejectsZero⟩
  sensitivity := soleRoleSensitivity (A := junctionArena) actualJunction zeroJunction
    rfl junctionLawRejectsZero
  dependence := by
    intro i
    refine ⟨(), 338 / 363, 1, ?_⟩
    change upperScore (338 / 363) (2 / 3) ≠ upperScore 1 (2 / 3)
    have hcritical : upperScore (338 / 363) (2 / 3) = 2 :=
      (junction_threshold (p := 338 / 363) (by norm_num) (by norm_num)).2.mpr rfl
    intro h
    have hone := (junction_threshold (p := 1) (by norm_num) le_rfl).2.mp (h.symm.trans hcritical)
    norm_num at hone

def junctionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@junction_threshold) (Realization junctionSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.junction_threshold.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.junctionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨junctionArena⟩
  objectArena := .source ⟨junctionArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source junctionArena ⟨junctionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize junctionSignature (fun _ _ p => upperScore p (2 / 3)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier

namespace Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.TrineEqualPairFrontier
open _root_.Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning (soleRoleSensitivity)
open LeanInformationAudit Matrix
open scoped ComplexOrder

noncomputable section

local notation "CompressionGram" => Matrix (Fin 3) (Fin 3) ℂ

abbrev compressionSignature (OutputType : Type) : Signature where
  Params := Unit
  State _ := CompressionGram
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := OutputType
  Anchor := Empty
  finiteAnchor := inferInstance

private def oddFormLaw (R : Realization (compressionSignature ℂ)) : Prop :=
  ∀ {A : CompressionGram} (_hA : A.PosSemidef)
    {d : ℝ} (_h₁ : A 1 1 = ↑d) (_h₂ : A 2 2 = ↑d),
    R.readout () () A = ↑(2 * (d - (A 1 2).re) : ℝ)

abbrev oddFormArena : Arena where
  signature := compressionSignature ℂ
  Law := oddFormLaw

private def oddFormActual : Realization (compressionSignature ℂ) :=
  realize (compressionSignature ℂ) (fun _ _ A => (star (![0, 1, -1] : Fin 3 → ℂ) ⬝ᵥ (A *ᵥ ![0, 1, -1]))) (fun e => nomatch e)

private def oddFormIntervention : Realization (compressionSignature ℂ) :=
  realize (compressionSignature ℂ) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem oddFormRejectsIntervention : ¬ oddFormLaw oddFormIntervention := by
  intro h
  have hbad := h (A := (1 : CompressionGram)) Matrix.PosSemidef.one
    (d := 1) (by simp) (by simp)
  norm_num [oddFormIntervention, realize, compressionSignature] at hbad

def oddFormEvidence : Registration oddFormArena (type_of% (@odd_form)) where
  actual := oddFormActual
  bridge := Iff.rfl
  variation := ⟨@odd_form, oddFormIntervention, oddFormRejectsIntervention⟩
  sensitivity := soleRoleSensitivity (A := oddFormArena) oddFormActual oddFormIntervention
    rfl oddFormRejectsIntervention
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (star (![0, 1, -1] : Fin 3 → ℂ) ⬝ᵥ
      ((0 : CompressionGram) *ᵥ ![0, 1, -1])) ≠
      (star (![0, 1, -1] : Fin 3 → ℂ) ⬝ᵥ
      ((1 : CompressionGram) *ᵥ ![0, 1, -1]))
    norm_num [dotProduct, Fin.sum_univ_succ, Pi.star_apply]

def oddFormRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@odd_form) (Realization (compressionSignature ℂ)) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.odd_form.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.oddFormEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨oddFormArena⟩
  objectArena := .source ⟨oddFormArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source oddFormArena ⟨oddFormEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (compressionSignature ℂ)
    (fun _ _ A => (star (![0, 1, -1] : Fin 3 → ℂ) ⬝ᵥ (A *ᵥ ![0, 1, -1]))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def oddBoundLaw (R : Realization (compressionSignature ℝ)) : Prop :=
  ∀ {A : CompressionGram} (_hA : A.PosSemidef)
    {d : ℝ} (_h₁ : A 1 1 = ↑d) (_h₂ : A 2 2 = ↑d),
    R.readout () () A ≤ d

abbrev oddBoundArena : Arena where
  signature := compressionSignature ℝ
  Law := oddBoundLaw

private def oddBoundActual : Realization (compressionSignature ℝ) :=
  realize (compressionSignature ℝ) (fun _ _ A => (A 1 2).re) (fun e => nomatch e)

private def oddBoundIntervention : Realization (compressionSignature ℝ) :=
  realize (compressionSignature ℝ) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem oddBoundRejectsIntervention : ¬ oddBoundLaw oddBoundIntervention := by
  intro h
  have hbad := h (A := (0 : CompressionGram)) Matrix.PosSemidef.zero
    (d := 0) (by simp) (by simp)
  norm_num [oddBoundIntervention, realize, compressionSignature] at hbad

def oddBoundEvidence : Registration oddBoundArena (type_of% (@odd_bound)) where
  actual := oddBoundActual
  bridge := Iff.rfl
  variation := ⟨@odd_bound, oddBoundIntervention, oddBoundRejectsIntervention⟩
  sensitivity := soleRoleSensitivity (A := oddBoundArena) oddBoundActual oddBoundIntervention
    rfl oddBoundRejectsIntervention
  dependence := by
    intro i
    refine ⟨(), 0, fun _ _ => 1, ?_⟩
    change ((0 : CompressionGram) 1 2).re ≠ (1 : ℂ).re
    norm_num

def oddBoundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@odd_bound) (Realization (compressionSignature ℝ)) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.odd_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.oddBoundEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨oddBoundArena⟩
  objectArena := .source ⟨oddBoundArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source oddBoundArena ⟨oddBoundEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (compressionSignature ℝ)
    (fun _ _ A => (A 1 2).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def evenBoundLaw (R : Realization (compressionSignature ℝ)) : Prop :=
  ∀ {A : CompressionGram} (_hA : A.PosSemidef)
    {a d : ℝ} (_h₀ : A 0 0 = ↑a) (_h₁ : A 1 1 = ↑d) (_h₂ : A 2 2 = ↑d),
    R.readout () () A ^ 2 ≤ a * (d + (A 1 2).re) / 2

abbrev evenBoundArena : Arena where
  signature := compressionSignature ℝ
  Law := evenBoundLaw

private def evenBoundActual : Realization (compressionSignature ℝ) :=
  realize (compressionSignature ℝ) (fun _ _ A => ‖(A 0 1 + A 0 2) / 2‖) (fun e => nomatch e)

private def evenBoundIntervention : Realization (compressionSignature ℝ) :=
  realize (compressionSignature ℝ) (fun _ _ _ => 1) (fun e => nomatch e)

private theorem evenBoundRejectsIntervention : ¬ evenBoundLaw evenBoundIntervention := by
  intro h
  have hbad := h (A := (0 : CompressionGram)) Matrix.PosSemidef.zero
    (a := 0) (d := 0) (by simp) (by simp) (by simp)
  norm_num [evenBoundIntervention, realize, compressionSignature] at hbad

def evenBoundEvidence : Registration evenBoundArena (type_of% (@even_bound)) where
  actual := evenBoundActual
  bridge := Iff.rfl
  variation := ⟨@even_bound, evenBoundIntervention, evenBoundRejectsIntervention⟩
  sensitivity := soleRoleSensitivity (A := evenBoundArena) evenBoundActual evenBoundIntervention
    rfl evenBoundRejectsIntervention
  dependence := by
    intro i
    refine ⟨(), 0, fun _ _ => 1, ?_⟩
    change ‖((0 : CompressionGram) 0 1 + (0 : CompressionGram) 0 2) / 2‖ ≠
      ‖((1 : ℂ) + 1) / 2‖
    have hone : ((1 : ℂ) + 1) / 2 = 1 := by norm_num
    rw [hone]
    simp

def evenBoundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@even_bound) (Realization (compressionSignature ℝ)) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.even_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.evenBoundEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨evenBoundArena⟩
  objectArena := .source ⟨evenBoundArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source evenBoundArena ⟨evenBoundEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (compressionSignature ℝ)
    (fun _ _ A => ‖(A 0 1 + A 0 2) / 2‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier

namespace Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.TrineEqualPairFrontier
open _root_.Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning (soleRoleSensitivity)
open LeanInformationAudit

noncomputable section

abbrev sharedScoreSignature (Parameters : Type) : Signature where
  Params := Parameters
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def zeroSharedScore (Parameters : Type) : Realization (sharedScoreSignature Parameters) :=
  realize (sharedScoreSignature Parameters) (fun _ _ _ => 0) (fun e => nomatch e)

private theorem upperScoreEndpoints :
    upperScore 0 (6 / 7) < upperScore 0 (2 / 3) := by
  exact (upper_strictAnti (p := 0) le_rfl (by norm_num))
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)

abbrev scoreUpperArena : Arena where
  signature := sharedScoreSignature ℝ
  Law M := ∀ (p : ℝ) {q : ℝ} (_hq : 2 / 3 ≤ q),
    score p q = M.readout () p q

private theorem scoreUpperRejectsZero :
    ¬ scoreUpperArena.Law
      (zeroSharedScore ℝ) := by
  intro h
  have heq : score 0 (6 / 7) = 0 := h 0 (q := 6 / 7) (by norm_num)
  have hpositive : 2 ≤ upperScore 0 (6 / 7) :=
    (plateau_threshold 0).mpr (by norm_num)
  rw [← score_upper 0 (q := 6 / 7) (by norm_num), heq] at hpositive
  norm_num at hpositive

private def scoreUpperActual : Realization (sharedScoreSignature ℝ) :=
  realize (sharedScoreSignature ℝ) (fun _ p q => upperScore p q) (fun e => nomatch e)

def scoreUpperEvidence : Registration scoreUpperArena (type_of% (@score_upper)) where
  actual := scoreUpperActual
  bridge := Iff.rfl
  variation := ⟨@score_upper, zeroSharedScore ℝ, scoreUpperRejectsZero⟩
  sensitivity := soleRoleSensitivity (A := scoreUpperArena) scoreUpperActual
    (zeroSharedScore ℝ) (funext fun e => nomatch e) scoreUpperRejectsZero
  dependence := by
    intro i
    exact ⟨0, 6 / 7, 2 / 3, upperScoreEndpoints.ne⟩

def scoreUpperRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@score_upper) (Realization (sharedScoreSignature ℝ)) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.score_upper.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.scoreUpperEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨scoreUpperArena⟩
  objectArena := .source ⟨scoreUpperArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source scoreUpperArena ⟨scoreUpperEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (sharedScoreSignature ℝ)
    (fun _ p q => upperScore p q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev upperStrictAntiArena : Arena where
  signature := sharedScoreSignature ℝ
  Law M := ∀ {p : ℝ} (_hp : 0 ≤ p) (_hp₁ : p < 1),
    StrictAntiOn (M.readout () p) (Set.Icc (2 / 3) (6 / 7))

private theorem upperStrictAntiRejectsZero :
    ¬ upperStrictAntiArena.Law
      (zeroSharedScore ℝ) := by
  intro h
  have hlt : (0 : ℝ) < 0 := h (p := 0) le_rfl (by norm_num)
    (a := 2 / 3) (b := 6 / 7)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  exact (lt_irrefl 0) hlt

private def upperStrictAntiActual : Realization (sharedScoreSignature ℝ) :=
  realize (sharedScoreSignature ℝ) (fun _ p => upperScore p) (fun e => nomatch e)

def upperStrictAntiEvidence : Registration upperStrictAntiArena (type_of% (@upper_strictAnti)) where
  actual := upperStrictAntiActual
  bridge := Iff.rfl
  variation := ⟨@upper_strictAnti, zeroSharedScore ℝ, upperStrictAntiRejectsZero⟩
  sensitivity := soleRoleSensitivity (A := upperStrictAntiArena) upperStrictAntiActual
    (zeroSharedScore ℝ) (funext fun e => nomatch e) upperStrictAntiRejectsZero
  dependence := by
    intro i
    exact ⟨0, 6 / 7, 2 / 3, upperScoreEndpoints.ne⟩

def upperStrictAntiRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@upper_strictAnti) (Realization (sharedScoreSignature ℝ)) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.upper_strictAnti.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.upperStrictAntiEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨upperStrictAntiArena⟩
  objectArena := .source ⟨upperStrictAntiArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source upperStrictAntiArena ⟨upperStrictAntiEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (sharedScoreSignature ℝ)
    (fun _ p => upperScore p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev plateauThresholdArena : Arena where
  signature := sharedScoreSignature Unit
  Law M := ∀ (p : ℝ), 2 ≤ M.readout () () p ↔ p ≤ 9 / 16

private theorem plateauThresholdRejectsZero :
    ¬ plateauThresholdArena.Law
      (zeroSharedScore Unit) := by
  intro h
  have hzero : (2 : ℝ) ≤ 0 := (h 0).mpr (by norm_num)
  norm_num at hzero

private def plateauThresholdActual : Realization (sharedScoreSignature Unit) :=
  realize (sharedScoreSignature Unit) (fun _ _ p => upperScore p (6 / 7)) (fun e => nomatch e)

def plateauThresholdEvidence : Registration plateauThresholdArena (type_of% (@plateau_threshold)) where
  actual := plateauThresholdActual
  bridge := Iff.rfl
  variation := ⟨@plateau_threshold, zeroSharedScore Unit, plateauThresholdRejectsZero⟩
  sensitivity := soleRoleSensitivity (A := plateauThresholdArena) plateauThresholdActual
    (zeroSharedScore Unit) (funext fun e => nomatch e) plateauThresholdRejectsZero
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change upperScore 0 (6 / 7) ≠ upperScore 1 (6 / 7)
    intro heq
    have hzero := (plateau_threshold 0).mpr (by norm_num)
    have hone := (plateau_threshold 1).mp (heq ▸ hzero)
    norm_num at hone

def plateauThresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@plateau_threshold) (Realization (sharedScoreSignature Unit)) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.plateau_threshold.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.plateauThresholdEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨plateauThresholdArena⟩
  objectArena := .source ⟨plateauThresholdArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source plateauThresholdArena ⟨plateauThresholdEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (sharedScoreSignature Unit)
    (fun _ _ p => upperScore p (6 / 7)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier
