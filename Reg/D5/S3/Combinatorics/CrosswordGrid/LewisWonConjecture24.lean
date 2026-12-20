import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The all-white extremal count readout in the full resolution law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
open _root_.D5.S3.Combinatorics.CrosswordRookCounts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter Asymptotics LeanInformationAudit
open scoped Nat Topology

namespace Reg.D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => M n 0) (fun e => nomatch e)

private def zeroCount : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def law (r : Realization signature) : Prop :=
    (∀ n : ℕ, r.readout () () n = n !) ∧
    (∀ n k : ℕ, 4096 * k ≤ n →
      -4 * quadraticScale n k - 159 * cubicScale n k ≤ Real.log (centeredRatio n k) ∧
        Real.log (centeredRatio n k) ≤ Real.log (maxRatio n k) ∧
        Real.log (maxRatio n k) ≤ -4 * quadraticScale n k + 904 * cubicScale n k) ∧
    (∀ K : ℕ → ℕ, (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ)) →
      (∀ᶠ n in atTop, ∀ W : Finset (Cell n), blackCount W = K n →
        (rookCount W : ℝ) ≤ centeredScale n (K n)) ∧
      (Tendsto (fun n => maxRatio n (K n)) atTop (𝓝 1) ↔
        (fun n => (K n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ))) ∧
      ((fun n => (K n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ)) →
        Tendsto (fun n => centeredRatio n (K n)) atTop (𝓝 1)) ∧
      (∀ q : ℝ, Tendsto (fun n => quadraticScale n (K n)) atTop (𝓝 q) →
        Tendsto (fun n => maxRatio n (K n)) atTop (𝓝 (Real.exp (-4 * q))) ∧
          Tendsto (fun n => centeredRatio n (K n)) atTop (𝓝 (Real.exp (-4 * q))))) ∧
    (Tendsto (fun n => maxRatio n (Nat.sqrt n)) atTop (𝓝 (Real.exp (-4))) ∧
      Tendsto (fun n => centeredRatio n (Nat.sqrt n)) atTop (𝓝 (Real.exp (-4)))) ∧
    (∃ (K : ℕ → ℕ) (G : (n : ℕ) → Finset (Cell n)),
      Tendsto K atTop atTop ∧
      (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ)) ∧
      (fun n => (K n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ)) ∧
      (∀ n, blackCount (G n) = K n) ∧
      Tendsto (fun n => (rookCount (G n) : ℝ) / centeredScale n (K n)) atTop (𝓝 1))

private noncomputable def arena : Arena := ⟨signature, law⟩

private theorem rejectsZeroCount : ¬ law zeroCount := by
  intro h
  have impossible := h.1 0
  change (0 : ℕ) = 0 ! at impossible
  norm_num at impossible

private theorem countDependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 1, 2, ?_⟩
  change M 1 0 ≠ M 2 0
  rw [result.1 1, result.1 2]
  decide

noncomputable def source : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, zeroCount, rejectsZeroCount⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroCount rejectsZeroCount
  dependence := countDependence

noncomputable def countRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.result.audit
  realizationName := `Reg.D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => M n 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
