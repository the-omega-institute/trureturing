import Reg.Support.DependentFamily
import Reg.D5.S3.Quantum.Recovery.Repetition.OddRound
import D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw

/-! Source-bound readouts for the adjacent-check syndrome law. -/

noncomputable section
open scoped Matrix BigOperators
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.Repetition
open OddRound InverseCompatibility
open OddSyndromeLaw
open Reg.D5.S3.Quantum.Recovery.Repetition.OddRound

namespace Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw

private def fair (r : ℕ) : Syndrome r → ℝ := fun _ => (2 : ℝ)⁻¹ ^ (2 * r)

private theorem fair_ne_zero (r : ℕ) : fair r ≠ fun _ => 0 := by
  intro h
  have he := congrFun h (fun _ => false)
  change (2 : ℝ)⁻¹ ^ (2 * r) = 0 at he
  exact (by positivity : 0 < (2 : ℝ)⁻¹ ^ (2 * r)).ne' he

abbrev lawSignature := readoutSignature ℕ (fun r => Syndrome r → ℝ)
  (fun r => Syndrome r → ℝ)

def actualLaw : Realization lawSignature :=
  realize lawSignature (fun _ _ x => x) (fun e _ => nomatch e)

def zeroLaw : Realization lawSignature :=
  realize lawSignature (fun _ _ _ _ => 0) (fun e _ => nomatch e)

private theorem lawDependence : ObservationalDependence lawSignature actualLaw :=
  fun _ => ⟨1, fair 1, (fun _ => 0), fair_ne_zero 1⟩

namespace ExactLaw

abbrev signature := lawSignature

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} (μ : Syndrome r → ℝ) (x : Fin (2 * r + 1) → ℝ),
    R.readout () r μ = syndromeLaw x ↔
      (∀ i j, i ≠ j → pairMoment μ i j = x i * x j) ∧ CharacterIdentities μ

private theorem rejected_law : ¬ arena.Law zeroLaw := by
  intro h
  have h' := (h (fair 1) (fun _ => 0)).2
    ((syndrome_law_iff _ _).1 (uniform_syndrome (r := 1)).symm)
  rw [uniform_syndrome] at h'
  exact fair_ne_zero 1 h'.symm

def source : Registration arena (type_of% (@syndrome_law_iff)) where
  actual := actualLaw
  bridge := Iff.rfl
  variation := ⟨(@syndrome_law_iff), zeroLaw, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actualLaw zeroLaw rejected_law
  dependence := lawDependence

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.syndrome_law_iff)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.ExactLaw.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.ExactLaw.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end ExactLaw

namespace PairPath

abbrev signature := lawSignature

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} (μ : Syndrome r → ℝ) {i j : Fin (2 * r + 1)} (_ : i ≠ j),
    pairMoment (R.readout () r μ) i j = ∑ s, μ s * pathSign s i j

private theorem rejected_law : ¬ arena.Law zeroLaw := by
  intro h
  let x : Fin (2 * 1 + 1) → ℝ := fun _ => 1
  let μ := syndromeLaw x
  have hij : (0 : Fin (2 * 1 + 1)) ≠ 1 := by decide
  have h' := h μ hij
  rw [← pair_moment_path μ hij] at h'
  have hp := ((syndrome_law_iff μ x).1 rfl).1 0 1 hij
  rw [hp] at h'
  norm_num [zeroLaw, realize, pairMoment, moment, x] at h'

def source : Registration arena (type_of% (@pair_moment_path)) where
  actual := actualLaw
  bridge := Iff.rfl
  variation := ⟨(@pair_moment_path), zeroLaw, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actualLaw zeroLaw rejected_law
  dependence := lawDependence

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.pair_moment_path)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.PairPath.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.PairPath.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end PairPath

namespace Endpoints

abbrev signature := readoutSignature ℕ (fun r => Word r) (fun r => Word r)

def actual : Realization signature :=
  realize signature (fun _ _ E => E) (fun e _ => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e _ => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ} (θ : Fin (2 * r + 1) → ℝ),
    (∀ E : Representative r,
      syndromeLaw (fun j => Real.cos (θ j)) (checks E.val) = syndromeWeight θ E) ∧
    ∀ T : Word r, Even T.card →
      moment (syndromeLaw (fun j => Real.cos (θ j))) (R.readout () r T) =
        ∏ j ∈ T, Real.cos (θ j)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let θ : Fin (2 * 1 + 1) → ℝ := fun _ => Real.pi / 2
  let T : Word 1 := {0, 1}
  have hT : Even T.card := by decide
  have h' := (h θ).2 T hT
  change moment (syndromeLaw (fun j => Real.cos (θ j))) ∅ = _ at h'
  rw [(syndrome_law_moments θ).2 ∅ (by simp)] at h'
  norm_num [T, θ] at h'

def source : Registration arena (type_of% (@syndrome_law_moments)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨(@syndrome_law_moments), rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := (fun _ => ⟨1, ∅, {0}, by simp [actual, realize]⟩)

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.syndrome_law_moments)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.Endpoints.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.Endpoints.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end Endpoints

namespace UniformLaw

abbrev signature := readoutSignature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ r => r) (fun e _ => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e _ => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r : ℕ},
    syndromeLaw (fun _ : Fin (2 * r + 1) => 0) =
      fun _ => (2 : ℝ)⁻¹ ^ (2 * R.readout () () r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := congrFun (h (r := 1)) (fun _ => false)
  rw [uniform_syndrome] at he
  norm_num [rejected, realize] at he

def source : Registration arena (type_of% (@uniform_syndrome)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨(@uniform_syndrome), rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := (fun _ => ⟨(), 0, 1, by simp [actual, realize]⟩)

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.uniform_syndrome)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.UniformLaw.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.UniformLaw.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end UniformLaw

namespace Perturbation

abbrev signature := readoutSignature ℕ Syndrome (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p s => perturbedLaw p s) (fun e _ => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e _ => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r : ℕ) (_ : 2 ≤ r),
    (∀ s, 0 < R.readout () r s) ∧
    (∑ s, perturbedLaw r s) = 1 ∧
    (∀ i j, i ≠ j → pairMoment (perturbedLaw r) i j = 0) ∧
    ¬ CharacterIdentities (perturbedLaw r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl 0) ((h 2 (by decide)).1 (fun _ => false))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, (fun _ => false), (fun j => decide (j = 0)), ?_⟩
  change (2 : ℝ)⁻¹ ^ (2 * 2) * (1 + 1 * 1 / 2) ≠
    (2 : ℝ)⁻¹ ^ (2 * 2) * (1 + (-1) * 1 / 2)
  norm_num

def source : Registration arena (type_of% perturbed_law_counterexample) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨perturbed_law_counterexample, rejected, rejected_law⟩
  sensitivity := oneRoleSensitivity (law := arena.Law) actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.perturbed_law_counterexample)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.Perturbation.unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw.Perturbation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p s => perturbedLaw p s) (fun e _ => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end Perturbation

end Reg.D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw
