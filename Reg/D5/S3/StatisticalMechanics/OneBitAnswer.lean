import D5.S3.StatisticalMechanics.OneBitAnswer
import D5.S3.StatisticalMechanics.OneBitImprovement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Read the product budget in the original finite-time question. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S3.StatisticalMechanics.OneBitAnswer.PositiveAnswer

open _root_.D5.S3.StatisticalMechanics.OneBitAnswer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators Matrix.Norms.Operator

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ s => s) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := by
    classical
    exact
      ∀ (alphabetSize p q : ℕ), 2 ≤ alphabetSize → 0 < p → 0 < q →
        let m := q * p
        let Letter := Fin alphabetSize
        let Block := Fin m → Letter
        let PBlock := Fin p → Letter
        let readPBlock (b : Block) (i : Fin q) : PBlock := fun j =>
          b ⟨i.val * p + j.val, by
            calc
              i.val * p + j.val < i.val * p + p := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * p := (Nat.succ_mul i.val p).symm
              _ ≤ q * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt i.isLt)⟩
        let entropy (J : ℕ) (input : Fin J → Block) : ℝ :=
          -(∑ a : PBlock,
            let mass : ℝ := (∑ i : Fin J, ∑ j : Fin q,
              if readPBlock (input i) j = a then (1 : ℝ) else 0) / ((J : ℝ) * (q : ℝ))
            mass * Real.log mass)
        let shtarkovSum : ℝ :=
          ∑ b : Block, Real.exp (-(q : ℝ) * entropy 1 (fun _ => b))
        ∃ (s L : ℕ) (memorySize : Fin L → ℕ),
          0 < s ∧ 0 < L ∧ (∀ r, 0 < memorySize r) ∧
          (∏ r : Fin L, memorySize r) ≤ R.readout () () s ∧
          let Memory := (r : Fin L) → Fin (memorySize r)
          let LocalState (r : Fin L) := Block × Fin (memorySize r)
          let State := Block × Memory
          ∃ (energy : (r : Fin L) → LocalState r → ℝ)
            (rates : (r : Fin L) → Matrix (LocalState r) (LocalState r) ℝ)
            (time : Fin L → ℝ) (initial : Memory → ℝ),
            (∀ (r : Fin L) (z z' : LocalState r), z ≠ z' → 0 ≤ rates r z z') ∧
            (∀ (r : Fin L) (z : LocalState r), (∑ z' : LocalState r, rates r z z') = 0) ∧
            (∀ (r : Fin L) (z z' : LocalState r), rates r z z' * Real.exp (-energy r z) =
              rates r z' z * Real.exp (-energy r z')) ∧
            (∀ r, 0 ≤ time r) ∧ (∀ u, 0 ≤ initial u) ∧ (∑ u : Memory, initial u) = 1 ∧
            let localKernel (r : Fin L) : Matrix (LocalState r) (LocalState r) ℝ :=
              NormedSpace.exp (time r • rates r)
            let activeState (r : Fin L) (z : State) : LocalState r := (z.1, z.2 r)
            let kernel (r : Fin L) (z z' : State) : ℝ :=
              if ∀ t : Fin L, t ≠ r → z.2 t = z'.2 t then
                localKernel r (activeState r z) (activeState r z')
              else 0
            let stageStep (acc : (State → ℝ) × ℝ) (r : Fin L) : (State → ℝ) × ℝ :=
              (fun z' => ∑ z : State, acc.1 z * kernel r z z',
               acc.2 + ∑ z : State, ∑ z' : State, acc.1 z * kernel r z z' *
                 (energy r (activeState r z') - energy r (activeState r z)))
            let segmentStep (acc : (Memory → ℝ) × ℝ) (b : Block) : (Memory → ℝ) × ℝ :=
              let loaded : State → ℝ := fun z => if z.1 = b then acc.1 z.2 else 0
              let result := (List.ofFn (fun r : Fin L => r)).foldl stageStep (loaded, acc.2)
              (fun u => ∑ b' : Block, result.1 (b', u), result.2)
            let meanWork (J : ℕ) (input : Fin J → Block) : ℝ :=
              ((List.ofFn input).foldl segmentStep (initial, (0 : ℝ))).2
            ∃ margin : ℝ, 0 < margin ∧
              ∀ (J : ℕ), 0 < J → ∀ input : Fin J → Block,
                Real.log (alphabetSize : ℝ) - entropy J input / (p : ℝ) -
                  meanWork J input / ((m : ℝ) * (J : ℝ)) ≤
                Real.log shtarkovSum / (m : ℝ) - margin

private theorem erased_fails : ¬ arena.Law erased := by
  classical
  intro h
  obtain ⟨s, L, a, _, hL, ha, hcap, hengine⟩ :=
    h 2 1 1 (by decide) (by decide) (by decide)
  apply _root_.D5.S3.StatisticalMechanics.OneBitImprovement.no_singleton
    2 1 1 (by decide) (by decide) (by decide)
  exact ⟨L, a, hL, ha, hcap, hengine⟩

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℕ) ≠ 2
  decide

def sourceRegistration :
    Registration arena (type_of% @positive_answer) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@positive_answer, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.StatisticalMechanics.OneBitAnswer.positive_answer)
      (Realization signature) Unit Unit where
  unitName := .str ``positive_answer "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none

  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitAnswer
    definition := some {
      owner := `D5.S3.StatisticalMechanics.OneBitAnswer
      name := `D5.S3.StatisticalMechanics.OneBitAnswer.wishpool_target_prop
      path := #[] }
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitAnswer.PositiveAnswer
end
