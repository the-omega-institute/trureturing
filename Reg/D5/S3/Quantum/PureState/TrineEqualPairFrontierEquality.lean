import Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning
import D5.S3.Quantum.PureState.TrineEqualPairFrontierEquality

/-! Source-bound audits of the complex Gram equalities and exact ranks. -/

namespace Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontierEquality

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.TrineHeraldedCloning
open _root_.D5.S3.Quantum.PureState.TrinePairedSuccess (gauge)
open _root_.D5.S3.Quantum.PureState.TrineEqualPairFrontier
open TrineHeraldedCloning (GramMatrix primitivePhase primitivePhase_root)
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false

noncomputable section

local notation "Fits" => fun (ω : ℂ) (σ : Fin 3 ≃ Fin 3) (p q : ℝ) (S : GramMatrix) =>
  PosSemidef S ∧ PosSemidef (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) ∧
    S (σ 0) (σ 0) = (p : ℂ) ∧ S (σ 1) (σ 1) = (q : ℂ) ∧ S (σ 2) (σ 2) = (q : ℂ)

local notation "Feasible" => fun (ω : ℂ) (σ : Fin 3 ≃ Fin 3) (p : ℝ) =>
  Set.ofPred (fun q : ℝ => ∃ S, Fits ω σ p q S)

private abbrev frontierSignature (Params Output : Type) : Signature where
  Params := Params
  State _ := GramMatrix
  Role := Fin 2
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Output
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev rigiditySignature := frontierSignature (Σ _ : ℂ, Fin 3 ≃ Fin 3) GramMatrix
abbrev ranksSignature := frontierSignature Unit ℕ

/-- Role 0 gauges the success Gram. Role 1 gauges the residual Gram in the same frame. -/
private def rigidityReadout (_ : Fin 2) (param : Σ _ : ℂ, Fin 3 ≃ Fin 3)
    (S : GramMatrix) : GramMatrix :=
  gauge (fun i => param.1 ^ (param.2 i).val) param.2 S

private abbrev actualRigidity : Realization rigiditySignature :=
  realize rigiditySignature rigidityReadout (fun e => nomatch e)

private abbrev actualRanks : Realization ranksSignature :=
  realize ranksSignature (fun _ _ S => S.rank) (fun e => nomatch e)

/-- The source phase let is retained for reconstruction. The readout computes it from the same parameters. -/
def rigidityLaw (M : Realization rigiditySignature) : Prop :=
  ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (σ : Fin 3 ≃ Fin 3) (p q : ℝ)
    (_hQ : IsGreatest (Feasible ω σ p) q),
    let _d := fun i => ω ^ (σ i).val
    let b := min q (6 - 8 * q)
    let a := Real.sqrt (p * (q + b) / 2)
    (∃! S, Fits ω σ p q S) ∧
    ∀ S, Fits ω σ p q S →
      M.readout 0 ⟨ω, σ⟩ S = !![↑p, ↑(-a), ↑(-a); ↑(-a), ↑q, ↑b; ↑(-a), ↑b, ↑q] ∧
      (8 : ℂ) • M.readout 1 ⟨ω, σ⟩ (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) =
        !![↑(8 * (1 - p)), ↑(2 - a), ↑(2 - a);
           ↑(2 - a), ↑(8 * (1 - q)), ↑(2 + b);
           ↑(2 - a), ↑(2 + b), ↑(8 * (1 - q))]

/-- Each rank observation takes its original Gram operand, including the source let-bound residual. -/
def ranksLaw (M : Realization ranksSignature) : Prop :=
  ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (σ : Fin 3 ≃ Fin 3) (p q : ℝ)
    (_hQ : IsGreatest (Feasible ω σ p) q) (S : GramMatrix) (_hS : Fits ω σ p q S),
    let R := gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1
    (M.readout 0 () S, M.readout 1 () R) =
      if p = 0 then (1, 2)
      else if p < 9 / 16 then (2, 2)
      else if p < 338 / 363 then (2, 1)
      else if p = 338 / 363 then (1, 1)
      else (1, 2)

abbrev rigidityArena : Arena where
  signature := rigiditySignature
  Law := rigidityLaw

abbrev ranksArena : Arena where
  signature := ranksSignature
  Law := ranksLaw

private def replaceReadout {P O : Type} (M : Realization (frontierSignature P O))
    (i : Fin 2) (replacement : O) : Realization (frontierSignature P O) where
  readout j p S := if j = i then replacement else M.readout j p S
  anchor := M.anchor

private theorem replacementSensitivity {P O : Type}
    (M : Realization (frontierSignature P O)) (replacement : O)
    (law : Realization (frontierSignature P O) → Prop)
    (reject : ∀ i, ¬ law (replaceReadout M i replacement)) :
    Sensitivity (⟨frontierSignature P O, law⟩ : Arena) M := by
  constructor
  · intro i
    refine ⟨replaceReadout M i replacement, ?_, rfl, reject i⟩
    intro j hj
    funext p S
    simp [replaceReadout, hj]
  · intro anchor
    exact Empty.elim anchor

private abbrev phasePermutation := Equiv.refl (Fin 3)

private theorem frontierWitness (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 14 / 15) :
    ∃ q, IsGreatest (Feasible primitivePhase phasePermutation p) q := by
  obtain ⟨q, hq, _⟩ :=
    (equal_pair_success_maximum_iff primitivePhase primitivePhase_root phasePermutation p).2 hp
  exact ⟨q, hq⟩

private theorem rigidityRejects (i : Fin 2) :
    ¬ rigidityLaw (replaceReadout actualRigidity i 0) := by
  intro law
  obtain ⟨q, hq, hbranch⟩ :=
    (equal_pair_success_maximum_iff primitivePhase primitivePhase_root phasePermutation 0).2 (by norm_num)
  obtain ⟨S, hS⟩ := hq.1
  have entries := (law primitivePhase primitivePhase_root phasePermutation 0 q hq).2 S hS
  fin_cases i
  · have hqvalue : q = 6 / 7 := by
      norm_num at hbranch
      exact hbranch
    have h := congrArg (fun X : GramMatrix => (X 1 1).re) entries.1
    norm_num [replaceReadout, hqvalue] at h
  · have h := congrArg (fun X : GramMatrix => (X 0 0).re) entries.2
    norm_num [replaceReadout, Matrix.smul_apply] at h
    change (0 : ℂ).re = 8 at h
    norm_num at h

private theorem ranksRejects (i : Fin 2) : ¬ ranksLaw (replaceReadout actualRanks i 0) := by
  intro law
  obtain ⟨q, hq⟩ := frontierWitness 0 (by norm_num)
  obtain ⟨S, hS⟩ := hq.1
  have ranks := law primitivePhase primitivePhase_root phasePermutation 0 q hq S hS
  fin_cases i
  · have h := congrArg Prod.fst ranks
    norm_num [replaceReadout] at h
  · have h := congrArg Prod.snd ranks
    norm_num [replaceReadout] at h

private theorem rigidityDependence : ObservationalDependence rigiditySignature actualRigidity := by
  intro i
  let d := fun i => primitivePhase ^ (phasePermutation i).val
  let params : Σ _ : ℂ, Fin 3 ≃ Fin 3 := ⟨primitivePhase, phasePermutation⟩
  obtain ⟨q₀, hq₀⟩ := frontierWitness 0 (by norm_num)
  obtain ⟨q₁, hq₁⟩ := frontierWitness (1 / 4) (by norm_num)
  obtain ⟨S₀, hS₀⟩ := hq₀.1
  obtain ⟨S₁, hS₁⟩ := hq₁.1
  have h₀ := (equal_pair_success_maximum_rigidity primitivePhase primitivePhase_root
    phasePermutation 0 q₀ hq₀).2 S₀ hS₀
  have h₁ := (equal_pair_success_maximum_rigidity primitivePhase primitivePhase_root
    phasePermutation (1 / 4) q₁ hq₁).2 S₁ hS₁
  fin_cases i
  · refine ⟨params, S₀, S₁, ?_⟩
    intro he
    have h := congrArg (fun X : GramMatrix => (X 0 0).re) he
    change (gauge d phasePermutation S₀ 0 0).re = (gauge d phasePermutation S₁ 0 0).re at h
    rw [h₀.1, h₁.1] at h
    norm_num at h
  · let R := fun S => gramResidual (twoCopyGram primitivePhase) (threeCopyGram primitivePhase) S 1
    refine ⟨params, R S₀, R S₁, ?_⟩
    intro he
    change gauge d phasePermutation (R S₀) = gauge d phasePermutation (R S₁) at he
    have scaled := congrArg (fun X : GramMatrix => (8 : ℂ) • X) he
    rw [h₀.2, h₁.2] at scaled
    have hres := congrArg (fun X : GramMatrix => (X 0 0).re) scaled
    norm_num at hres

private theorem ranksDependence : ObservationalDependence ranksSignature actualRanks := by
  intro i
  obtain ⟨q₀, hq₀⟩ := frontierWitness 0 (by norm_num)
  obtain ⟨S₀, hS₀⟩ := hq₀.1
  have ranks₀ := equal_pair_success_maximum_ranks primitivePhase primitivePhase_root
    phasePermutation 0 q₀ hq₀ S₀ hS₀
  fin_cases i
  · obtain ⟨q, hq⟩ := frontierWitness (1 / 4) (by norm_num)
    obtain ⟨S, hS⟩ := hq.1
    have ranks := equal_pair_success_maximum_ranks primitivePhase primitivePhase_root
      phasePermutation (1 / 4) q hq S hS
    refine ⟨(), S₀, S, ?_⟩
    change S₀.rank ≠ S.rank
    have h₀ := congrArg Prod.fst ranks₀
    have h := congrArg Prod.fst ranks
    norm_num at h₀ h
    rw [h₀, h]
    decide
  · obtain ⟨q, hq⟩ := frontierWitness (338 / 363) (by norm_num)
    obtain ⟨S, hS⟩ := hq.1
    have ranks := equal_pair_success_maximum_ranks primitivePhase primitivePhase_root
      phasePermutation (338 / 363) q hq S hS
    let R := fun X => gramResidual (twoCopyGram primitivePhase) (threeCopyGram primitivePhase) X 1
    refine ⟨(), R S₀, R S, ?_⟩
    change (R S₀).rank ≠ (R S).rank
    have h₀ := congrArg Prod.snd ranks₀
    have h := congrArg Prod.snd ranks
    norm_num at h₀ h
    dsimp [R]
    rw [h₀, h]
    decide

def rigidityEvidence : Registration rigidityArena (type_of% (@equal_pair_success_maximum_rigidity)) where
  actual := actualRigidity
  bridge := Iff.rfl
  variation := ⟨@equal_pair_success_maximum_rigidity, replaceReadout actualRigidity 0 0, rigidityRejects 0⟩
  sensitivity := replacementSensitivity actualRigidity 0 rigidityLaw rigidityRejects
  dependence := rigidityDependence

def ranksEvidence : Registration ranksArena (type_of% (@equal_pair_success_maximum_ranks)) where
  actual := actualRanks
  bridge := Iff.rfl
  variation := ⟨@equal_pair_success_maximum_ranks, replaceReadout actualRanks 0 0, ranksRejects 0⟩
  sensitivity := replacementSensitivity actualRanks 0 ranksLaw ranksRejects
  dependence := ranksDependence

def rigidityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
    (@equal_pair_success_maximum_rigidity) (Realization rigiditySignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.equal_pair_success_maximum_rigidity.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontierEquality.rigidityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨rigidityArena⟩
  objectArena := .source ⟨rigidityArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rigidityArena ⟨rigidityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rigiditySignature rigidityReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontierEquality
    definition := none
    coordinates := #[0, 2]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
          "arg", "body", "body", "fn", "arg", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
          "arg", "body", "body", "arg", "fn", "arg", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def ranksRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
    (@equal_pair_success_maximum_ranks) (Realization ranksSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.equal_pair_success_maximum_ranks.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontierEquality.ranksEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨ranksArena⟩
  objectArena := .source ⟨ranksArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source ranksArena ⟨ranksEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ranksSignature (fun _ _ S => S.rank) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontierEquality
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "fn", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "arg"]
        stateBinder := 0
        functionOperand := false
        stateOperand := some #["arg"]
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontierEquality
