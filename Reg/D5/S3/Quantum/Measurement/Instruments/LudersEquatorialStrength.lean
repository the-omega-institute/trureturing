import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength

/-! Source-bound audits for the calibrated Lüders strength fiber. -/

namespace Reg.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.FiniteDimensional (QubitMatrix qubitZ bornProbability)
open _root_.D5.S3.Quantum.Information.ActualPureQubitCostInfimum (blochMatrix)
open _root_.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
open LeanInformationAudit
open scoped ComplexOrder MatrixOrder

set_option autoImplicit false

noncomputable section

private theorem soleRoleSensitivity {A : Arena} (actual rejected : Realization A.signature)
    (role : Subsingleton A.signature.Role) (anchor : IsEmpty A.signature.Anchor)
    (sameAnchors : actual.anchor = rejected.anchor) (negative : ¬ A.Law rejected) :
    Sensitivity A actual := by
  constructor
  · intro i
    exact ⟨rejected, fun j hj => (hj (role.elim j i)).elim, sameAnchors, negative⟩
  · intro i
    exact (anchor.false i).elim

abbrev rootSignature : Signature where
  Params := ℝ
  State _ := Bool
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := QubitMatrix
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actualRoot : Realization rootSignature :=
  realize rootSignature (fun _ η b => root η b) (fun e => nomatch e)

private def zeroRoot : Realization rootSignature :=
  realize rootSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rootDependence : ObservationalDependence rootSignature actualRoot := by
  intro role
  refine ⟨1, false, true, ?_⟩
  intro heq
  have h := congrArg (fun M : QubitMatrix => M 0 0) heq
  norm_num [actualRoot, realize, root, sign] at h

abbrev rootEffectArena : Arena where
  signature := rootSignature
  Law R := ∀ (η : ℝ) (_hη : η ∈ Set.Icc (0 : ℝ) 1) (b : Bool),
    (root η b).PosSemidef ∧
      star (root η b) * R.readout () η b =
        (1 / 2 : ℂ) • (1 + ((sign b * η : ℝ) : ℂ) • qubitZ)

private theorem rootEffectFails : ¬ rootEffectArena.Law zeroRoot := by
  intro h
  have hentry := congrArg (fun M : QubitMatrix => M 0 0) (h 1 (by norm_num) true).2
  norm_num [zeroRoot, realize, sign, qubitZ, Matrix.one_apply] at hentry

abbrev equatorialBranchArena : Arena where
  signature := rootSignature
  Law R := ∀ (η : ℝ) (_hη : η ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) (b : Bool),
    R.readout () η b * state x y 0 * star (root η b) =
      (1 / 2 : ℂ) • state (Real.sqrt (1 - η ^ 2) * x)
        (Real.sqrt (1 - η ^ 2) * y) (sign b * η)

private theorem equatorialBranchFails : ¬ equatorialBranchArena.Law zeroRoot := by
  intro h
  have hentry := congrArg (fun M : QubitMatrix => M 0 0) (h 1 (by norm_num) 0 0 true)
  norm_num [zeroRoot, realize, state, blochMatrix, sign] at hentry

abbrev jointSignature : Signature where
  Params := QubitMatrix
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := QubitUnitary → ℝ → ℝ → ℝ → Bool → Bool → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actualJoint : Realization jointSignature :=
  realize jointSignature (fun _ P η => joint P η) (fun e => nomatch e)

private def largeJoint : Realization jointSignature :=
  realize jointSignature (fun _ _ _ _ _ _ _ _ _ => 2) (fun e => nomatch e)

private def zProjector : QubitMatrix := Matrix.diagonal ![1, 0]

private theorem zProjectorRank : RankOneReadout zProjector := by
  refine ⟨Matrix.isHermitian_diagonal_iff.mpr ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · rw [zProjector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp
  · norm_num [zProjector, Matrix.trace_fin_two]

abbrev equatorialJointArena : Arena where
  signature := jointSignature
  Law R := ∀ (P : QubitMatrix) (_hP : RankOneReadout P)
    (η : ℝ) (_hη : η ∈ Set.Icc (0 : ℝ) 1) (U : QubitUnitary),
    ∃ n : Axis, ‖n‖ = 1 ∧ star (U : QubitMatrix) * P * (U : QubitMatrix) = blochMatrix 1 n ∧
      ∀ (x y : ℝ), x ^ 2 + y ^ 2 ≤ 1 → ∀ b c,
        R.readout () P η U x y 0 b c =
          (1 + sign c * (Real.sqrt (1 - η ^ 2) * n 0 * x +
            Real.sqrt (1 - η ^ 2) * n 1 * y + sign b * (η * n 2))) / 4

private theorem equatorialJointFails : ¬ equatorialJointArena.Law largeJoint := by
  intro h
  obtain ⟨n, _, _, h⟩ := h zProjector zProjectorRank 0 (by norm_num) 1
  have hbad := h 0 0 (by norm_num) true true
  norm_num [largeJoint, realize] at hbad

abbrev discriminationArena : Arena where
  signature := jointSignature
  Law R := ∀ (P : QubitMatrix) (_hP : RankOneReadout P)
    (η ξ : ℝ) (_hη : η ∈ Set.Icc (0 : ℝ) 1) (_hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    (U V : QubitUnitary) (_h : table P η U = table P ξ V),
    ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → ∀ b c,
      joint P η U x y 0 b c = R.readout () P ξ V x y 0 b c

private theorem discriminationFails : ¬ discriminationArena.Law largeJoint := by
  intro h
  have hbad := h zProjector zProjectorRank 0 0 (by norm_num) (by norm_num) 1 1 rfl
    0 0 (by norm_num) true true
  obtain ⟨n, _, _, hlaw⟩ := equatorial_joint_law zProjector zProjectorRank 0 (by norm_num) 1
  rw [hlaw 0 0 (by norm_num)] at hbad
  norm_num [largeJoint, realize] at hbad

abbrev positiveZArena : Arena where
  signature := jointSignature
  Law R := ∀ (P : QubitMatrix) (η : ℝ) (_hη : η ∈ Set.Icc (0 : ℝ) 1) (U : QubitUnitary),
    joint P η U 0 0 1 true false + R.readout () P η U 0 0 1 true true = (1 + η) / 2

private theorem positiveZFails : ¬ positiveZArena.Law largeJoint := by
  intro h
  have hbad := h 0 0 (by norm_num) 1
  have hactual := positive_z_marginal 0 0 (by norm_num) 1
  have hz : joint 0 0 1 0 0 1 true true = 0 := by
    simp [joint, readout, bornProbability]
  rw [hz, add_zero] at hactual
  change joint 0 0 1 0 0 1 true false + 2 = (1 + 0) / 2 at hbad
  linarith

abbrev tableSignature : Signature where
  Params := QubitMatrix
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := QubitUnitary → Bool → Bool → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actualTable : Realization tableSignature :=
  realize tableSignature (fun _ P η => table P η) (fun e => nomatch e)

private def unequalGaps (probe b : Bool) : ℝ := if probe && b then 1 else 0

private def inconsistentTable : Realization tableSignature :=
  realize tableSignature (fun _ _ _ _ => unequalGaps) (fun e => nomatch e)

private theorem unequalGapsProof : gap unequalGaps false ≠ gap unequalGaps true := by
  norm_num [gap, unequalGaps]

private theorem tableDependence : ObservationalDependence tableSignature actualTable := by
  intro role
  refine ⟨zProjector, 0, 1, ?_⟩
  intro h
  change table zProjector 0 = table zProjector 1 at h
  let m : Bool → Bool → ℝ := fun _ b => sign b
  obtain ⟨U, hU⟩ := (table_strength_iff zProjector zProjectorRank m 1 (by norm_num)).mpr
    (by refine ⟨rfl, ?_, true, ?_⟩ <;> norm_num [m, mean, gap, sign, radius, squaredStrength])
  have hfit : table zProjector 0 U = m := by rw [h, hU]
  obtain ⟨_, _, b, hb⟩ :=
    (table_strength_iff zProjector zProjectorRank m 0 (by norm_num)).mp ⟨U, hfit⟩
  cases b <;> norm_num [m, mean, gap, sign, radius, squaredStrength] at hb

private theorem jointDependence : ObservationalDependence jointSignature actualJoint := by
  intro role
  obtain ⟨P, η, ξ, htable⟩ := tableDependence ()
  refine ⟨P, η, ξ, ?_⟩
  intro h
  change joint P η = joint P ξ at h
  apply htable
  change table P η = table P ξ
  funext U probe b
  unfold table
  rw [h]

abbrev tableStrengthArena : Arena where
  signature := tableSignature
  Law R := ∀ (P : QubitMatrix) (_hP : RankOneReadout P)
    (m : Bool → Bool → ℝ) (η : ℝ) (_hη : η ∈ Set.Icc (0 : ℝ) 1),
    (∃ U : QubitUnitary, R.readout () P η U = m) ↔
    gap m false = gap m true ∧
      radius (mean m false) (mean m true) + |gap m false| ≤ 1 ∧
      ∃ b, η ^ 2 = squaredStrength (radius (mean m false) (mean m true)) |gap m false| b

private theorem tableStrengthFails : ¬ tableStrengthArena.Law inconsistentTable := by
  intro h
  exact unequalGapsProof ((h zProjector zProjectorRank unequalGaps 0 (by norm_num)).mp ⟨1, rfl⟩).1

abbrev admissibleTableArena : Arena where
  signature := tableSignature
  Law R := ∀ (P : QubitMatrix) (_hP : RankOneReadout P) (m : Bool → Bool → ℝ),
    let r := radius (mean m false) (mean m true)
    let s := |gap m false|
    ((∃ η ∈ Set.Icc (0 : ℝ) 1, ∃ U : QubitUnitary, R.readout () P η U = m) ↔
      gap m false = gap m true ∧ r + s ≤ 1) ∧
    (gap m false = gap m true → r + s ≤ 1 →
      {η | η ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ U : QubitUnitary, table P η U = m} =
          Set.range (fun b => Real.sqrt (squaredStrength r s b)) ∧
      (Real.sqrt (squaredStrength r s false) = Real.sqrt (squaredStrength r s true) ↔
        r + s = 1) ∧
      (r + s = 1 → ∀ b, Real.sqrt (squaredStrength r s b) = Real.sqrt s))

private theorem admissibleTableFails : ¬ admissibleTableArena.Law inconsistentTable := by
  intro h
  exact unequalGapsProof ((h zProjector zProjectorRank unequalGaps).1.mp
    ⟨0, by norm_num, 1, rfl⟩).1

def rootEffectEvidence :
    Registration rootEffectArena (type_of% (@root_effect)) where
  actual := actualRoot
  bridge := Iff.rfl
  variation := ⟨@root_effect, zeroRoot, rootEffectFails⟩
  sensitivity := soleRoleSensitivity (A := rootEffectArena)
    actualRoot zeroRoot inferInstance inferInstance rfl rootEffectFails
  dependence := rootDependence

def rootEffectRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@root_effect) (Realization rootSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.root_effect.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.rootEffectEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨rootEffectArena⟩
  objectArena := .source ⟨rootEffectArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rootEffectArena ⟨rootEffectEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rootSignature (fun _ η b => root η b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def equatorialBranchEvidence :
    Registration equatorialBranchArena (type_of% (@equatorial_branch)) where
  actual := actualRoot
  bridge := Iff.rfl
  variation := ⟨@equatorial_branch, zeroRoot, equatorialBranchFails⟩
  sensitivity := soleRoleSensitivity (A := equatorialBranchArena)
    actualRoot zeroRoot inferInstance inferInstance rfl equatorialBranchFails
  dependence := rootDependence

def equatorialBranchRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@equatorial_branch) (Realization rootSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.equatorial_branch.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.equatorialBranchEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨equatorialBranchArena⟩
  objectArena := .source ⟨equatorialBranchArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source equatorialBranchArena ⟨equatorialBranchEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rootSignature (fun _ η b => root η b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def equatorialJointEvidence :
    Registration equatorialJointArena (type_of% (@equatorial_joint_law)) where
  actual := actualJoint
  bridge := Iff.rfl
  variation := ⟨@equatorial_joint_law, largeJoint, equatorialJointFails⟩
  sensitivity := soleRoleSensitivity (A := equatorialJointArena)
    actualJoint largeJoint inferInstance inferInstance rfl equatorialJointFails
  dependence := jointDependence

def equatorialJointRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@equatorial_joint_law) (Realization jointSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.equatorial_joint_law.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.equatorialJointEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨equatorialJointArena⟩
  objectArena := .source ⟨equatorialJointArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source equatorialJointArena ⟨equatorialJointEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize jointSignature (fun _ P η => joint P η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "fn", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tableStrengthEvidence :
    Registration tableStrengthArena (type_of% (@table_strength_iff)) where
  actual := actualTable
  bridge := Iff.rfl
  variation := ⟨@table_strength_iff, inconsistentTable, tableStrengthFails⟩
  sensitivity := soleRoleSensitivity (A := tableStrengthArena)
    actualTable inconsistentTable inferInstance inferInstance rfl tableStrengthFails
  dependence := tableDependence

def tableStrengthRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@table_strength_iff) (Realization tableSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.table_strength_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.tableStrengthEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨tableStrengthArena⟩
  objectArena := .source ⟨tableStrengthArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source tableStrengthArena ⟨tableStrengthEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tableSignature (fun _ P η => table P η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def discriminationEvidence :
    Registration discriminationArena (type_of% (@no_extra_equatorial_discrimination)) where
  actual := actualJoint
  bridge := Iff.rfl
  variation := ⟨@no_extra_equatorial_discrimination, largeJoint, discriminationFails⟩
  sensitivity := soleRoleSensitivity (A := discriminationArena)
    actualJoint largeJoint inferInstance inferInstance rfl discriminationFails
  dependence := jointDependence

def discriminationRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@no_extra_equatorial_discrimination) (Realization jointSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.no_extra_equatorial_discrimination.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.discriminationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨discriminationArena⟩
  objectArena := .source ⟨discriminationArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source discriminationArena ⟨discriminationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize jointSignature (fun _ P η => joint P η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "fn", "fn", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def admissibleTableEvidence :
    Registration admissibleTableArena (type_of% (@admissible_table_strengths)) where
  actual := actualTable
  bridge := Iff.rfl
  variation := ⟨@admissible_table_strengths, inconsistentTable, admissibleTableFails⟩
  sensitivity := soleRoleSensitivity (A := admissibleTableArena)
    actualTable inconsistentTable inferInstance inferInstance rfl admissibleTableFails
  dependence := tableDependence

def admissibleTableRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@admissible_table_strengths) (Realization tableSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.admissible_table_strengths.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.admissibleTableEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨admissibleTableArena⟩
  objectArena := .source ⟨admissibleTableArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source admissibleTableArena ⟨admissibleTableEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tableSignature (fun _ P η => table P η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "body",
        "arg", "arg", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def positiveZEvidence :
    Registration positiveZArena (type_of% (@positive_z_marginal)) where
  actual := actualJoint
  bridge := Iff.rfl
  variation := ⟨@positive_z_marginal, largeJoint, positiveZFails⟩
  sensitivity := soleRoleSensitivity (A := positiveZArena)
    actualJoint largeJoint inferInstance inferInstance rfl positiveZFails
  dependence := jointDependence

def positiveZRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@positive_z_marginal) (Realization jointSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.positive_z_marginal.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.positiveZEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨positiveZArena⟩
  objectArena := .source ⟨positiveZArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source positiveZArena ⟨positiveZEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize jointSignature (fun _ P η => joint P η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "fn", "fn", "fn", "fn",
        "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev axisSignature : Signature where
  Params := Unit
  State _ := Axis
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualAxis : Realization axisSignature :=
  realize axisSignature (fun _ _ n => ‖n‖) (fun e => nomatch e)

private def zeroAxis : Realization axisSignature :=
  realize axisSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev axisArena : Arena where
  signature := axisSignature
  Law R := ∀ n : Axis, R.readout () () n = 1 ↔ n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1

private theorem zeroAxisFails : ¬ axisArena.Law zeroAxis := by
  intro h
  have hunit : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Axis)‖ = 1 := by simp
  have hs := (axis_norm _).mp hunit
  have impossible := (h (EuclideanSpace.single 0 1)).mpr hs
  exact zero_ne_one impossible

def axisNormEvidence : Registration axisArena (type_of% axis_norm) where
  actual := actualAxis
  bridge := Iff.rfl
  variation := ⟨axis_norm, zeroAxis, zeroAxisFails⟩
  sensitivity := soleRoleSensitivity (A := axisArena)
    actualAxis zeroAxis inferInstance inferInstance rfl zeroAxisFails
  dependence := by
    intro _
    refine ⟨(), 0, EuclideanSpace.single 0 1, ?_⟩
    change ‖(0 : Axis)‖ ≠ ‖(EuclideanSpace.single 0 1 : Axis)‖
    simp

def axisNormRegistration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@axis_norm) (Realization axisSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.axis_norm.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength.axisNormEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨axisArena⟩
  objectArena := .source ⟨axisArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source axisArena ⟨axisNormEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize axisSignature (fun _ _ n => ‖n‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength
