import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.SingleCopyNormalizedSquare
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Typed readouts for the two-slot calibration and half-strength obstruction. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.SingleCopyNormalizedSquare

open LeanInformationAudit Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.SingleCopyNormalizedSquare
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

noncomputable section

universe u

private abbrev SuccessParams :=
  Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, Σ _ : MatrixMap ι ι ℂ, ι

private abbrev SuccessSignature :=
  signature SuccessParams (fun p => Matrix p.1 p.1 ℂ) (fun _ => ℝ)

private def successReadout (p : SuccessParams) (A : Matrix p.1 p.1 ℂ) : ℝ := by
  letI := p.2.1
  exact population (p.2.2.2.1 A) p.2.2.2.2

private def successActual : Realization SuccessSignature :=
  realize SuccessSignature (fun _ => successReadout) (fun e => nomatch e)

private def successRejected : Realization SuccessSignature :=
  realize SuccessSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev successArena : Arena where
  signature := SuccessSignature
  Law R := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (Φ : MatrixMap ι ι ℂ) (_hpos : Φ.IsPositive)
    (x y : ι) (_hxy : x ≠ y) (s₀ s₁ b p z : ℝ)
    (_hs₀ : 0 < s₀) (_hs₁ : 0 < s₁)
    (_hx : Φ (single x x 1) = s₀ • single x x 1)
    (_hy : Φ (single y y 1) = s₁ • single y y 1)
    (_hbalanced : population (Φ (twoSlot x y (1 / 2) (1 / 2) (b : ℂ))) x = 1 / 2),
    R.readout () ⟨ι, inferInstance, inferInstance, Φ, x⟩
      (twoSlot x y (p : ℂ) ((1 - p : ℝ) : ℂ) (z : ℂ)) = p

private abbrev Witness := ULift.{u} (Fin 2)
private abbrev first : Witness.{u} := ULift.up 0
private abbrev second : Witness.{u} := ULift.up 1
private abbrev identityMap : MatrixMap Witness.{u} Witness.{u} ℂ := LinearMap.id

private theorem distinct : first.{u} ≠ second.{u} := by decide

private theorem identityPositive : identityMap.{u}.IsPositive := fun {_} h => h

private theorem identityCP : identityMap.{u}.IsCompletelyPositive := by
  let K : Unit → Matrix Witness.{u} Witness.{u} ℂ := fun _ => 1
  have hi : MatrixMap.of_kraus K K = identityMap.{u} := by
    ext A i j
    simp [MatrixMap.of_kraus, K]
  rw [← hi]
  exact MatrixMap.of_kraus_isCompletelyPositive K

private theorem identityPopulation (p q z : ℂ) :
    population (identityMap.{u} (twoSlot first second p q z)) first =
      p.re / (p + q).re := by
  simp only [LinearMap.id_apply, population, twoSlot, Matrix.trace_add,
    Matrix.trace_single_eq_same, Matrix.trace_single_eq_of_ne _ _ _ distinct.{u},
    Matrix.trace_single_eq_of_ne _ _ _ distinct.{u}.symm, add_zero]
  simp [Matrix.single, distinct.{u}.symm]

private theorem identityBalanced :
    population (identityMap.{u} (twoSlot first second (1 / 2) (1 / 2) (0 : ℂ))) first =
      1 / 2 := by
  rw [identityPopulation]
  norm_num

private theorem identitySeed :
    population (identityMap.{u} (twoSlot first second (4 / 5) (1 / 5) (0 : ℂ))) first =
      4 / 5 := by
  rw [identityPopulation]
  norm_num

private theorem successRejectedFails : ¬ successArena.{u}.Law successRejected := by
  intro h
  have hf := h identityMap identityPositive first second distinct 1 1 0 1 0
    (by norm_num) (by norm_num) (by simp) (by simp) identityBalanced
  change (0 : ℝ) = 1 at hf
  exact zero_ne_one hf

private theorem successDependence : ObservationalDependence SuccessSignature.{u} successActual := by
  intro _
  let params : SuccessParams.{u} :=
    ⟨Witness, inferInstance, inferInstance, identityMap, first⟩
  let A := twoSlot first second (1 / 2) (1 / 2) (0 : ℂ)
  let B := twoSlot first second (4 / 5) (1 / 5) (0 : ℂ)
  refine ⟨params, A, B, ?_⟩
  change population (identityMap A) first ≠ population (identityMap B) first
  rw [identityBalanced, identitySeed]
  norm_num

private def successEvidence : Registration successArena
    (type_of% @population_of_balanced_success.{u}) where
  actual := successActual
  bridge := Iff.rfl
  variation := ⟨@population_of_balanced_success, successRejected, successRejectedFails⟩
  sensitivity := sensitivity successArena.Law successActual successRejected successRejectedFails
  dependence := successDependence

private abbrev SquareParams := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, ι

private abbrev SquareSignature := signature SquareParams (fun p => p.1) (fun _ => ℝ)

private def squareReadout (p : SquareParams) (y : p.1) : ℝ := by
  letI := p.2.1
  letI := p.2.2.1
  let x := p.2.2.2
  exact nextMatrix (1 / 2) (twoSlot x y (4 / 5) (1 / 5) (2 / 5)) x x

private def squareActual : Realization SquareSignature :=
  realize SquareSignature (fun _ => squareReadout) (fun e => nomatch e)

private def squareRejected : Realization SquareSignature :=
  realize SquareSignature (fun _ _ _ => 4 / 5) (fun e => nomatch e)

private abbrev squareArena : Arena where
  signature := SquareSignature
  Law R := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (x y : ι) (_hxy : x ≠ y),
    R.readout () ⟨ι, inferInstance, inferInstance, x⟩ y = 17 / 19

private abbrev obstructionArena
    (positive : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], MatrixMap ι ι ℂ → Prop) :
    Arena where
  signature := SquareSignature
  Law R := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (Φ : MatrixMap ι ι ℂ) (_hpos : positive Φ)
    (x y : ι) (_hxy : x ≠ y) (s₀ s₁ b z : ℝ)
    (_hs₀ : 0 < s₀) (_hs₁ : 0 < s₁)
    (_hx : Φ (single x x 1) = s₀ • single x x 1)
    (_hy : Φ (single y y 1) = s₁ • single y y 1)
    (_hbalanced : population (Φ (twoSlot x y (1 / 2) (1 / 2) (b : ℂ))) x = 1 / 2),
    population (Φ (twoSlot x y (4 / 5) (1 / 5) (z : ℂ))) x ≠
      R.readout () ⟨ι, inferInstance, inferInstance, x⟩ y

private abbrev positiveArena := obstructionArena (fun Φ => Φ.IsPositive)
private abbrev cpArena := obstructionArena (fun Φ => Φ.IsCompletelyPositive)

private theorem squareRejectedFails : ¬ squareArena.{u}.Law squareRejected := by
  intro h
  have hf := h (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) (ULift.up 1) (by decide)
  change (4 / 5 : ℝ) = 17 / 19 at hf
  norm_num at hf

private theorem squareDependence : ObservationalDependence SquareSignature.{u} squareActual := by
  intro _
  let x : ULift.{u} (Fin 2) := ULift.up 0
  let y : ULift.{u} (Fin 2) := ULift.up 1
  have hxy : x ≠ y := by decide
  refine ⟨⟨Witness.{u}, inferInstance, inferInstance, x⟩, x, y, ?_⟩
  change squareReadout ⟨Witness.{u}, inferInstance, inferInstance, x⟩ x ≠
    nextMatrix (1 / 2) (twoSlot x y (4 / 5) (1 / 5) (2 / 5)) x x
  rw [half_square_population x y hxy]
  simp only [squareReadout, twoSlot, ← Matrix.single_add]
  have hr : retainMatrix (1 / 2)
      (single x x (4 / 5 + 1 / 5 + (2 / 5 + 2 / 5))) =
      single x x (4 / 5 + 1 / 5 + (2 / 5 + 2 / 5)) := by
    ext i j
    rw [retainMatrix_apply]
    by_cases hi : x = i <;> by_cases hj : x = j <;> simp_all [Matrix.single]
  unfold nextMatrix
  rw [hr, Matrix.single_mul_single_same, Matrix.trace_single_eq_same, Matrix.smul_apply]
  norm_num [Matrix.single]

private def squareEvidence : Registration squareArena (type_of% @half_square_population.{u}) where
  actual := squareActual
  bridge := Iff.rfl
  variation := ⟨@half_square_population, squareRejected, squareRejectedFails⟩
  sensitivity := sensitivity squareArena.Law squareActual squareRejected squareRejectedFails
  dependence := squareDependence

private theorem obstructionRejectedFails
    (positive : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], MatrixMap ι ι ℂ → Prop)
    (hidentity : positive identityMap.{u}) :
    ¬ (obstructionArena positive).Law squareRejected := by
  intro h
  have hf := h identityMap hidentity first second distinct 1 1 0 0
    (by norm_num) (by norm_num) (by simp) (by simp) identityBalanced
  exact hf identitySeed

private def positiveEvidence : Registration positiveArena
    (type_of% @normalized_square_half_impossible.{u}) where
  actual := squareActual
  bridge := Iff.rfl
  variation := ⟨@normalized_square_half_impossible, squareRejected,
    obstructionRejectedFails _ identityPositive⟩
  sensitivity := sensitivity positiveArena.Law squareActual squareRejected
    (obstructionRejectedFails _ identityPositive)
  dependence := squareDependence

private def cpEvidence : Registration cpArena
    (type_of% @normalized_square_half_impossible_of_cp.{u}) where
  actual := squareActual
  bridge := Iff.rfl
  variation := ⟨@normalized_square_half_impossible_of_cp, squareRejected,
    obstructionRejectedFails _ identityCP⟩
  sensitivity := sensitivity cpArena.Law squareActual squareRejected
    (obstructionRejectedFails _ identityCP)
  dependence := squareDependence

def successAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@population_of_balanced_success.{u}) (Realization SuccessSignature.{u}) Unit Unit where
  unitName := .str ``population_of_balanced_success "audit"
  realizationName := ``successEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨successArena⟩
  objectArena := .source ⟨successArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source successArena ⟨successEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SuccessSignature (fun _ => successReadout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.SingleCopyNormalizedSquare
    definition := none
    coordinates := #[0, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def squareAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@half_square_population.{u}) (Realization SquareSignature.{u}) Unit Unit where
  unitName := .str ``half_square_population "audit"
  realizationName := ``squareEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨squareArena⟩
  objectArena := .source ⟨squareArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source squareArena ⟨squareEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SquareSignature (fun _ => squareReadout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.SingleCopyNormalizedSquare
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def positiveAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalized_square_half_impossible.{u}) (Realization SquareSignature.{u}) Unit Unit where
  unitName := .str ``normalized_square_half_impossible "audit"
  realizationName := ``positiveEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨positiveArena⟩
  objectArena := .source ⟨positiveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source positiveArena ⟨positiveEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SquareSignature (fun _ => squareReadout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.SingleCopyNormalizedSquare
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def cpAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalized_square_half_impossible_of_cp.{u})
      (Realization SquareSignature.{u}) Unit Unit where
  unitName := .str ``normalized_square_half_impossible_of_cp "audit"
  realizationName := ``cpEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cpArena⟩
  objectArena := .source ⟨cpArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cpArena ⟨cpEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SquareSignature (fun _ => squareReadout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.SingleCopyNormalizedSquare
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms successAudit
#print axioms squareAudit
#print axioms positiveAudit
#print axioms cpAudit

end

end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.SingleCopyNormalizedSquare
