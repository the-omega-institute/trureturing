import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
  (nextMatrix retainMatrix)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
open _root_.Reg.Support
open _root_.Matrix
open scoped BigOperators Kronecker

noncomputable section
universe u

namespace SectorPurity

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => Frame p.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    zReadout (nextMatrix p.2.2.2 A)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [fi : Fintype ι] [Nonempty ι] [de : DecidableEq ι]
    (c : ℝ) {A : Frame ι} (_hA : A.PosSemidef)
    {a U : ℝ} (_ha : 0 < a) (_hdiag : ∀ i, A i i = a)
    (_hcap : ∀ b, (sector A b * sector A b).trace ≤ U),
    let baseEnergy := (Fintype.card ι : ℝ) * a ^ 2
    let radius := c ^ 2 * (U - baseEnergy) / (2 * baseEnergy + c ^ 2 * (U - baseEnergy))
    let readout := model.readout () ⟨ι, fi, de, c⟩ A
    |readout| ≤ radius ∧
      ((sector A 0 * sector A 0).trace = U →
        sector A 1 = a • (1 : Matrix ι ι ℝ) →
        (∀ i j, A (0, i) (1, j) = 0) → readout = radius)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} Unit
  have hdiag : ∀ i, (1 : Frame ι) i i = 1 := fun i => Matrix.one_apply_eq i
  have hcap (b : Fin 2) : (sector (1 : Frame ι) b * sector (1 : Frame ι) b).trace ≤ 1 := by
    have hs : sector (1 : Frame ι) b = 1 := by
      ext i j
      simp [sector, Matrix.one_apply]
    simp [hs]
  have hr := (h (ι := ι) 0 (A := 1) (a := 1) (U := 1) Matrix.PosSemidef.one one_pos hdiag hcap).1
  norm_num [rejected, realize] at hr

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} Unit
  let B : Frame ι := Matrix.diagonal fun i => if i.1 = 0 then 1 else 0
  refine ⟨⟨ι, inferInstance, inferInstance, 0⟩, 0, B, ?_⟩
  simp [actual, realize, zReadout, nextMatrix, retainMatrix, B, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

def source : Registration arena.{u} (type_of% @next_z_bounded_by_sector_purity.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@next_z_bounded_by_sector_purity.{u}, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@next_z_bounded_by_sector_purity.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.next_z_bounded_by_sector_purity.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.SectorPurity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    zReadout (nextMatrix p.2.2.2 A)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SectorPurity

namespace Disk

private abbrev Params := Σ α : Type u, Σ _ : α → ℝ, α → ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => p.1) (fun _ => ℝ × ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p a => (p.2.1 a, p.2.2 a)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => (1, 0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {α : Type u} (domain : Set α) (x z : α → ℝ)
    (rotate : ℝ → ℝ → α → α) {R : ℝ} (_hR : 0 ≤ R)
    (_rotation_law : ∀ s t a, s^2+t^2=1 → a ∈ domain →
      let b := rotate s t a
      b ∈ domain ∧ x b = (s^2-t^2) * x a + (2*s*t) * z a ∧
        z b = (s^2-t^2) * z a - (2*s*t) * x a)
    (_vertical_cap : ∀ a ∈ domain, |z a| ≤ R)
    (_vertical_attainment : ∀ r ∈ Set.Icc 0 R,
      ∃ a ∈ domain, x a = 0 ∧ z a = r)
    (u v : ℝ),
    let readout := fun a => model.readout () ⟨α, x, z⟩ a
    (∃ a ∈ domain, (readout a).1 = u ∧ (readout a).2 = v) ↔ u^2+v^2 ≤ R^2

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let α := ULift.{u} Unit
  have hz : ∀ a ∈ (Set.univ : Set α), |(0 : ℝ)| ≤ 0 := by simp
  have hattain : ∀ r ∈ Set.Icc (0 : ℝ) 0, ∃ a ∈ (Set.univ : Set α), (0 : ℝ) = 0 ∧ 0 = r := by
    intro r hr
    exact ⟨⟨()⟩, Set.mem_univ _, rfl, le_antisymm hr.1 hr.2⟩
  obtain ⟨a, _, hx, _⟩ :=
    (h (α := α) Set.univ (fun _ => 0) (fun _ => 0) (fun _ _ a => a) (R := 0)
      (by norm_num) (by simp) hz hattain 0 0).mpr (by norm_num)
  norm_num [rejected, realize] at hx

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let α := ULift.{u} Bool
  let x : α → ℝ := fun a => if a.down then 1 else 0
  refine ⟨⟨α, x, fun _ => 0⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  intro h
  have hfirst := congrArg Prod.fst h
  norm_num [actual, realize, x] at hfirst

def source : Registration arena.{u} (type_of% @reaches_iff_disk.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reaches_iff_disk.{u}, rejected, rejected_law⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reaches_iff_disk.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.reaches_iff_disk.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.Disk.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p a => (p.2.1 a, p.2.2 a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Disk

namespace LiftTranspose

private abbrev Params := Σ ι : Type u, DecidableEq ι

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun _ => Matrix (Fin 2) (Fin 2) ℝ) (fun p => Frame p.1)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p O =>
    letI := p.2
    localLift (ι := p.1) O) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [de : DecidableEq ι] (O : Matrix (Fin 2) (Fin 2) ℝ),
    let lifted := model.readout () ⟨ι, de⟩ O
    liftedᵀ = localLift Oᵀ

private theorem rejects : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} Unit
  have hz := h (ι := ι) 1
  have he := congrFun (congrFun hz (0, (⟨()⟩ : ι))) (0, ⟨()⟩)
  norm_num [rejected, realize, localLift, Matrix.kronecker_apply, Matrix.one_apply] at he
  change (0 : ℝ) = 1 at he
  norm_num at he

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} Unit
  refine ⟨⟨ι, inferInstance⟩, 0, 1, ?_⟩
  intro h
  have he := congrFun (congrFun h (0, (⟨()⟩ : ι))) (0, ⟨()⟩)
  norm_num [actual, realize, localLift, Matrix.kronecker_apply, Matrix.one_apply] at he
  change (0 : ℝ) = 1 at he
  norm_num at he

def source : Registration arena.{u} (type_of% @localLift_transpose.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@localLift_transpose.{u}, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@localLift_transpose.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.localLift_transpose.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.LiftTranspose.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p O =>
    letI := p.2
    localLift (ι := p.1) O) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LiftTranspose

namespace LiftOrthogonality

private abbrev Params := Σ ι : Type u, DecidableEq ι

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun _ => Matrix (Fin 2) (Fin 2) ℝ) (fun p => Frame p.1)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p O =>
    letI := p.2
    localLift (ι := p.1) O) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [Fintype ι] [de : DecidableEq ι]
    (O : Matrix (Fin 2) (Fin 2) ℝ) (_hO : O * Oᵀ = 1),
    let lifted := model.readout () ⟨ι, de⟩ O
    lifted * liftedᵀ = 1

private theorem rejects : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} Unit
  have hz := h (ι := ι) 1 (by simp)
  have he := congrFun (congrFun hz (0, (⟨()⟩ : ι))) (0, ⟨()⟩)
  norm_num [rejected, realize] at he
  change (0 : ℝ) = 1 at he
  norm_num at he

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} Unit
  refine ⟨⟨ι, inferInstance⟩, 0, 1, ?_⟩
  intro h
  have he := congrFun (congrFun h (0, (⟨()⟩ : ι))) (0, ⟨()⟩)
  norm_num [actual, realize, localLift, Matrix.kronecker_apply, Matrix.one_apply] at he
  change (0 : ℝ) = 1 at he
  norm_num at he

def source : Registration arena.{u} (type_of% @localLift_mul_transpose.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@localLift_mul_transpose.{u}, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@localLift_mul_transpose.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.localLift_mul_transpose.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.LiftOrthogonality.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p O =>
    letI := p.2
    localLift (ι := p.1) O) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LiftOrthogonality

namespace Covariance

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, Σ _ : ℝ, Matrix (Fin 2) (Fin 2) ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => Frame p.1) (fun _ => Matrix (Fin 2) (Fin 2) ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    let L := localLift p.2.2.2.2
    contract (nextMatrix p.2.2.2.1 (L * A * Lᵀ))) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [fi : Fintype ι] [de : DecidableEq ι]
    (c : ℝ) {A : Frame ι} (O : Matrix (Fin 2) (Fin 2) ℝ) (_hO : O * Oᵀ = 1)
    {a : ℝ} (_hA : ∀ i, A i i = a)
    (_hrot : ∀ i : Fin 2 × ι, ((localLift O * A * (localLift O)ᵀ : Frame ι) i i = a)),
    let readout := fun A => model.readout () ⟨ι, fi, de, c, O⟩ A
    readout A = O * contract (nextMatrix c A) * Oᵀ

private theorem rejects : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} Unit
  have hl : localLift (ι := ι) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    exact Matrix.one_kronecker_one
  have he := h (ι := ι) 1 (A := 1) 1 (by simp) (a := 1)
    (fun i => Matrix.one_apply_eq i) (by simp [hl])
  have hv := congrFun (congrFun he (0 : Fin 2)) (0 : Fin 2)
  norm_num [rejected, realize, contract, nextMatrix, retainMatrix, Matrix.trace,
    Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hv
  change (0 : ℝ) = 1/2 at hv
  norm_num at hv

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} Unit
  have hl : localLift (ι := ι) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    exact Matrix.one_kronecker_one
  refine ⟨⟨ι, inferInstance, inferInstance, 1, 1⟩, 0, 1, ?_⟩
  intro h
  have hv := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  norm_num [actual, realize, hl, contract, nextMatrix, retainMatrix, Matrix.trace,
    Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hv

def source : Registration arena.{u} (type_of% @contract_nextFrame_local_conj.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@contract_nextFrame_local_conj.{u}, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@contract_nextFrame_local_conj.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.contract_nextFrame_local_conj.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.Covariance.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    let L := localLift p.2.2.2.2
    contract (nextMatrix p.2.2.2.1 (L * A * Lᵀ))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[0, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Covariance

namespace Rotation

private abbrev Params := ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params (fun _ => ℝ) (fun _ => Matrix (Fin 2) (Fin 2) ℝ)

private def actual : Realization signature :=
  realize signature (fun _ s t => rotation s t) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law model := ∀ (s t : ℝ) (_hn : s^2+t^2=1),
    let R := model.readout () s t
    R * Rᵀ = 1

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  have hz := h 0 1 (by norm_num)
  have he := congrFun (congrFun hz (0 : Fin 2)) (0 : Fin 2)
  norm_num [rejected, realize] at he
  change (0 : ℝ) = 1 at he
  norm_num at he

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨0, 0, 1, ?_⟩
  intro h
  have he := congrFun (congrFun h (1 : Fin 2)) (0 : Fin 2)
  norm_num [actual, realize, rotation] at he

def source : Registration arena (type_of% @rotation_orthogonal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rotation_orthogonal, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rotation_orthogonal) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.rotation_orthogonal.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.Rotation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s t => rotation s t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rotation

namespace RotateX

private abbrev Params := Σ _ : ℝ, ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params (fun _ => Matrix (Fin 2) (Fin 2) ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p A => xComponent (rotation p.1 p.2 * A * (rotation p.1 p.2)ᵀ)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law model := ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ),
    let readout := fun A => model.readout () ⟨s,t⟩ A
    readout M = (s^2-t^2) * xComponent M + (2*s*t) * zComponent M

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  have hz := h !![0, 1; 1, 0] 1 0
  norm_num [rejected, realize, xComponent] at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  have hR : rotation 1 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotation, Matrix.one_apply]
  refine ⟨⟨1, 0⟩, 0, !![0, 1; 1, 0], ?_⟩
  norm_num [actual, realize, hR, xComponent]

def source : Registration arena (type_of% @rotate_x) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rotate_x, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rotate_x) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.rotate_x.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.RotateX.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => xComponent (rotation p.1 p.2 * A * (rotation p.1 p.2)ᵀ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RotateX

namespace RotateZ

private abbrev Params := Σ _ : ℝ, ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params (fun _ => Matrix (Fin 2) (Fin 2) ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p A => zComponent (rotation p.1 p.2 * A * (rotation p.1 p.2)ᵀ)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law model := ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (s t : ℝ),
    let readout := fun A => model.readout () ⟨s,t⟩ A
    readout M = (s^2-t^2) * zComponent M - (2*s*t) * xComponent M

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  have hz := h !![1, 0; 0, -1] 1 0
  norm_num [rejected, realize, zComponent] at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  have hR : rotation 1 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotation, Matrix.one_apply]
  refine ⟨⟨1, 0⟩, 0, !![1, 0; 0, -1], ?_⟩
  norm_num [actual, realize, hR, zComponent]

def source : Registration arena (type_of% @rotate_z) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rotate_z, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rotate_z) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.rotate_z.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.RotateZ.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => zComponent (rotation p.1 p.2 * A * (rotation p.1 p.2)ᵀ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RotateZ

namespace Mix

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, Σ _ : ℝ, Σ _ : ℝ, ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => Frame p.1) (fun p => Frame p.1)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    nextMatrix p.2.2.2.1 (mix p.2.2.2.2.1 p.2.2.2.2.2 A)) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [fi : Fintype ι] [de : DecidableEq ι]
    (c t a : ℝ) {A : Frame ι} (_ha : ∀ i, A i i = a),
    let readout := model.readout () ⟨ι,fi,de,c,t,a⟩ A
    readout = nextMatrix (c*t) A

private theorem rejects : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} Unit
  have he := h (ι := ι) 1 1 1 (A := 1) (fun i => Matrix.one_apply_eq i)
  have hv := congrFun (congrFun he (0, (⟨()⟩ : ι))) (0, ⟨()⟩)
  norm_num [rejected, realize, nextMatrix, retainMatrix, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at hv
  change (0 : ℝ) = 1/2 at hv
  norm_num at hv

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} Unit
  refine ⟨⟨ι, inferInstance, inferInstance, 1, 1, 0⟩, 0, 1, ?_⟩
  intro h
  have hv := congrFun (congrFun h (0, (⟨()⟩ : ι))) (0, ⟨()⟩)
  norm_num [actual, realize, mix, nextMatrix, retainMatrix, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two] at hv
  change (1 : ℝ) + 1 = 0 ∨ (1 : ℝ) = 0 at hv
  norm_num at hv

def source : Registration arena.{u} (type_of% @next_mix.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@next_mix.{u}, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@next_mix.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.next_mix.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.Mix.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    nextMatrix p.2.2.2.1 (mix p.2.2.2.2.1 p.2.2.2.2.2 A)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[0, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "value"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Mix

namespace ZeroX

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, Σ _ : DecidableEq ι, ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun p => Frame p.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    xComponent (contract (nextMatrix p.2.2.2 A))) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [fi : Fintype ι] [de : DecidableEq ι]
    (c : ℝ) {A : Frame ι} (_h : ∀ i j : Fin 2 × ι, i.1 ≠ j.1 → A i j = 0),
    let readout := model.readout () ⟨ι,fi,de,c⟩ A
    readout = 0

private theorem rejects : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} Unit
  have hz := h (ι := ι) 0 (A := 0) (by simp)
  norm_num [rejected, realize] at hz

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} Unit
  let B : Frame ι := fun _ _ => 1
  refine ⟨⟨ι, inferInstance, inferInstance, 1⟩, 0, B, ?_⟩
  change xComponent (contract (nextMatrix 1 (0 : Frame ι))) ≠
    xComponent (contract (nextMatrix 1 B))
  have hzero : nextMatrix 1 (0 : Frame ι) = 0 := by simp [nextMatrix, retainMatrix]
  have hx : xComponent (contract (0 : Frame ι)) = 0 := by simp [contract, xComponent]
  have hretain : retainMatrix 1 B = B := by simp [retainMatrix]
  have hsq : B * B = fun _ _ => 2 := by
    ext i j
    change (∑ k : Fin 2 × ι, (1 : ℝ) * 1) = 2
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hzero, hx]
  unfold nextMatrix
  rw [hretain]
  dsimp only
  rw [hsq]
  norm_num [xComponent, contract, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  change (0 : ℝ) ≠ (2+2)⁻¹*2 + (2+2)⁻¹*2
  norm_num

def source : Registration arena.{u} (type_of% @next_x_eq_zero.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@next_x_eq_zero.{u}, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@next_x_eq_zero.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.next_x_eq_zero.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.ZeroX.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.1
    xComponent (contract (nextMatrix p.2.2.2 A))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ZeroX

namespace Interpolation

private abbrev Params := Σ _ : ℝ, Σ _ : ℝ, ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p t => (p.1*t)^2 * p.2.2 / (p.2.1 + (p.1*t)^2 * p.2.2)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law model := ∀ (c d cap : ℝ) (_hd : 0 < d) (_hcap : 0 ≤ cap)
    (r : ℝ) (_hr : r ∈ Set.Icc 0 (c^2 * cap / (d + c^2 * cap))),
    let readout := fun t => model.readout () ⟨c,d,cap⟩ t
    ∃ t ∈ Set.Icc (0 : ℝ) 1, readout t = r

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  obtain ⟨t, _, ht⟩ := h 1 1 1 (by norm_num) (by norm_num) (1/2)
    (by norm_num [Set.mem_Icc])
  norm_num [rejected, realize] at ht

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1, 1, 1⟩, 0, 1, ?_⟩
  norm_num [actual, realize]

def source : Registration arena (type_of% @interpolated_ratio) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@interpolated_ratio, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@interpolated_ratio) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.interpolated_ratio.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl.Interpolation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => (p.1*t)^2 * p.2.2 / (p.2.1 + (p.1*t)^2 * p.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Interpolation

end
end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.TwoLevelNormalizedSquareControl
