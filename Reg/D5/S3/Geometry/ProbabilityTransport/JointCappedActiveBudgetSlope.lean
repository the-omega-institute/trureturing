import D5.S3.Geometry.ProbabilityTransport.JointCappedActiveBudgetSlope
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audits of the active-budget slope laws. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedActiveBudgetSlope

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.JointCappedActiveBudgetSlope
open _root_.CostTransport.JointCappedFullCapSlope (fixedSlopeMaximum)
open _root_.CostTransport.JointCappedTwoAtom (chordGap feasibleMeans)
open LeanInformationAudit Set

set_option autoImplicit false

noncomputable section

private abbrev RealReadout (P : Type) : Signature :=
  signature P (fun _ => ℝ) (fun _ => ℝ)

private abbrev ResidualParameters := Σ _ : ℝ → ℝ, ℝ

namespace EndpointChord

private def actual : Realization (RealReadout ResidualParameters) :=
  realize (RealReadout ResidualParameters)
    (fun _ p t => endpointChord (affineResidual p.1 p.2) t) (fun e => nomatch e)

private def rejected : Realization (RealReadout ResidualParameters) :=
  realize (RealReadout ResidualParameters) (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := RealReadout ResidualParameters
  Law O := ∀ {F : ℝ → ℝ} {b L U q : ℝ} (_ : q ∈ Icc L U),
    IsMinOn (O.readout () ⟨F, b⟩) (Icc L U) q ↔
      (q = L ∨ F 1 - F 0 ≤ b) ∧ (q = U ∨ b ≤ F 1 - F 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (F := id) (b := 0) (L := 0) (U := 1) (q := 1) (by norm_num)).mp
    (isMinOn_iff.mpr fun _ _ => le_rfl)
  have hbad := h.1
  norm_num at hbad

private theorem dependence : ObservationalDependence (RealReadout ResidualParameters) actual := by
  intro i
  refine ⟨⟨id, 0⟩, 0, 1, ?_⟩
  change endpointChord (affineResidual id 0) 0 ≠ endpointChord (affineResidual id 0) 1
  norm_num [endpointChord, affineResidual]

def family : Registration arena (type_of% @endpoint_chord_min_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_chord_min_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_chord_min_iff) (Realization (RealReadout ResidualParameters)) Unit Unit where
  unitName := `CostTransport.JointCappedActiveBudgetSlope.endpoint_chord_min_iff.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedActiveBudgetSlope.EndpointChord.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (RealReadout ResidualParameters)
    (fun _ p t => endpointChord (affineResidual p.1 p.2) t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedActiveBudgetSlope
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EndpointChord

namespace Minimizer

private def actual : Realization (RealReadout ResidualParameters) :=
  realize (RealReadout ResidualParameters)
    (fun _ p t => affineResidual p.1 p.2 t) (fun e => nomatch e)

private def rejected : Realization (RealReadout ResidualParameters) :=
  realize (RealReadout ResidualParameters) (fun _ _ t => t) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := RealReadout ResidualParameters
  Law O := ∀ {F : ℝ → ℝ} (_ : ContinuousOn F (Icc 0 1)) (_ : ConcaveOn ℝ (Icc 0 1) F)
    {A E B q b : ℝ} (_ : 0 < A) (_ : 0 < E) (_ : 0 < B)
    (_ : q ∈ feasibleMeans A E (min B (A + E)))
    (_ : IsMaxOn (chordGap F) (feasibleMeans A E (min B (A + E))) q),
    IsMinOn (fixedSlopeMaximum F A E B) univ b ↔
      IsMaxOn (O.readout () ⟨F, b⟩) (Icc 0 1) q ∧
        IsMinOn (endpointChord (affineResidual F b)) (feasibleMeans A E (min B (A + E))) q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hF : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) := continuousOn_const
  have hConc : ConcaveOn ℝ (Icc 0 1) (fun _ : ℝ => (0 : ℝ)) :=
    concaveOn_const 0 (convex_Icc _ _)
  have hq : (0 : ℝ) ∈ feasibleMeans 1 1 (min 1 (1 + 1)) := by
    norm_num [feasibleMeans]
  have hMax : IsMaxOn (chordGap (fun _ => 0)) (feasibleMeans 1 1 (min 1 (1 + 1))) 0 :=
    isMaxOn_iff.mpr (by simp [chordGap])
  have hmin := (minimizer_iff (b := 0) hF hConc (by norm_num) (by norm_num) (by norm_num)
    hq hMax).mpr ⟨isMaxOn_iff.mpr (by simp [affineResidual]),
      isMinOn_iff.mpr (by simp [endpointChord, affineResidual])⟩
  have h := ((law (b := 0) hF hConc (by norm_num) (by norm_num) (by norm_num) hq hMax).mp hmin).1
  have hbad : (1 : ℝ) ≤ 0 := isMaxOn_iff.mp h 1 (by norm_num)
  norm_num at hbad

private theorem dependence : ObservationalDependence (RealReadout ResidualParameters) actual := by
  intro i
  refine ⟨⟨Real.sqrt, 1⟩, 0, 1 / 4, ?_⟩
  change affineResidual Real.sqrt 1 0 ≠ affineResidual Real.sqrt 1 (1 / 4)
  rw [affineResidual, affineResidual, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

def family : Registration arena (type_of% @minimizer_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minimizer_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minimizer_iff) (Realization (RealReadout ResidualParameters)) Unit Unit where
  unitName := `CostTransport.JointCappedActiveBudgetSlope.minimizer_iff.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedActiveBudgetSlope.Minimizer.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (RealReadout ResidualParameters)
    (fun _ p t => affineResidual p.1 p.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedActiveBudgetSlope
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Minimizer

namespace SqrtOptimum

private abbrev Capacities := Σ _ : ℝ, ℝ

private def optimumValue (A E B : ℝ) : ℝ :=
  let m := min B (A + E)
  let q := max (max 0 (1 - A / m)) (min (min 1 (E / m)) (1 / 4))
  m * (Real.sqrt q - q)

private def actual : Realization (RealReadout Capacities) :=
  realize (RealReadout Capacities) (fun _ p B => optimumValue p.1 p.2 B) (fun e => nomatch e)

private def rejected : Realization (RealReadout Capacities) :=
  realize (RealReadout Capacities) (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := RealReadout Capacities
  Law O := ∀ {A E B : ℝ} (_ : 0 < A) (_ : 0 < E) (_ : 0 < B),
    let m := min B (A + E)
    let q := max (max 0 (1 - A / m)) (min (min 1 (E / m)) (1 / 4))
    (∀ b, IsMinOn (fixedSlopeMaximum Real.sqrt A E B) univ b ↔ b = 1 / (2 * Real.sqrt q)) ∧
      fixedSlopeMaximum Real.sqrt A E B (1 / (2 * Real.sqrt q)) = O.readout () ⟨A, E⟩ B

private theorem evaluate {A E B m r : ℝ} (hA : 0 < A) (hE : 0 < E) (hB : 0 < B)
    (hm : min B (A + E) = m) (hr : 0 ≤ r)
    (hq : max (max 0 (1 - A / m)) (min (min 1 (E / m)) (1 / 4)) = r ^ 2) :
    (∀ b, IsMinOn (fixedSlopeMaximum Real.sqrt A E B) univ b ↔ b = 1 / (2 * r)) ∧
      fixedSlopeMaximum Real.sqrt A E B (1 / (2 * r)) = m * (r - r ^ 2) := by
  have h := sqrt_optimum hA hE hB
  dsimp only at h
  rwa [hm, hq, Real.sqrt_sq hr] at h

private theorem full_cap_sample :
    (∀ b, IsMinOn (fixedSlopeMaximum Real.sqrt 3 1 5) univ b ↔ b = 1) ∧
      fixedSlopeMaximum Real.sqrt 3 1 5 1 = 1 := by
  have h := evaluate (A := 3) (E := 1) (B := 5) (m := 4) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [min_def]) (by norm_num)
    (by norm_num [min_def, max_def])
  norm_num at h
  exact h

private theorem sqrt_quarter : Real.sqrt (1 / 4) = (1 / 2 : ℝ) := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (A := 3) (E := 1) (B := 5) (by norm_num) (by norm_num) (by norm_num)).2
  change fixedSlopeMaximum Real.sqrt 3 1 5 _ = 0 at h
  have hm : min (5 : ℝ) (3 + 1) = 4 := by norm_num [min_def]
  have hq : max (max 0 (1 - (3 : ℝ) / 4)) (min (min 1 (1 / 4)) (1 / 4)) = 1 / 4 := by
    norm_num [min_def, max_def]
  rw [hm, hq, sqrt_quarter] at h
  norm_num at h
  exact one_ne_zero (full_cap_sample.2.symm.trans h)

private theorem dependence : ObservationalDependence (RealReadout Capacities) actual := by
  intro i
  refine ⟨⟨3, 1⟩, 1, 5, ?_⟩
  change optimumValue 3 1 1 ≠ optimumValue 3 1 5
  norm_num [optimumValue, min_def, max_def]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

def family : Registration arena (type_of% @sqrt_optimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sqrt_optimum, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sqrt_optimum) (Realization (RealReadout Capacities)) Unit Unit where
  unitName := `CostTransport.JointCappedActiveBudgetSlope.sqrt_optimum.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedActiveBudgetSlope.SqrtOptimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (RealReadout Capacities)
    (fun _ p B => optimumValue p.1 p.2 B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedActiveBudgetSlope
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SqrtOptimum

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedActiveBudgetSlope
