import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
import Reg.Support.SingleDependentReadout

noncomputable section

namespace Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry
open WeightedParallelPathGram Matrix LeanInformationAudit
open scoped ComplexOrder MatrixOrder

-- Use the constants from the source theorem's statement, including its private data.
local macro "sourcePrivate%" name:ident : term => do
  let owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
  return Lean.mkIdent (Lean.Name.num (`_private ++ owner) 0 ++ owner ++ name.getId)

private abbrev uniform := sourcePrivate% uniform
private abbrev adverse := sourcePrivate% adverse
private abbrev adversePhase := sourcePrivate% adversePhase
private abbrev pairInclusion := sourcePrivate% pairInclusion
private abbrev cubePhases : Fin 3 → ℂ := ![1, sourcePrivate% omegaPhase, star (sourcePrivate% omegaPhase)]
private abbrev allOnes : Fin 3 → ℂ := fun _ => 1

private theorem cube_unit : ∀ j, ‖cubePhases j‖ = 1 :=
  uniform_complex_rank_three_no_real_signs.1

private theorem cube_psd : (uniform.gramMatrix cubePhases).PosSemidef :=
  uniform_complex_rank_three_no_real_signs.2.1

private theorem cube_rank : (uniform.gramMatrix cubePhases).rank = 3 :=
  uniform_complex_rank_three_no_real_signs.2.2.1

private theorem signs_fail : ¬ (uniform.gramMatrix allOnes).PosSemidef :=
  uniform_complex_rank_three_no_real_signs.2.2.2 _ (fun _ => Or.inl rfl)

private theorem uniform_interior (j : Fin 3) :
    (interior (uniform.b j)).PosDef := Matrix.PosDef.one

private theorem uniform_three : (∑ j, (uniform.m j + 1)) = 3 := by
  rw [Fin.sum_univ_three]
  rfl

private theorem uniform_gaps : uniform.leftGap = 0 ∧ uniform.rightGap = 0 :=
  (uniform.rank_cases cubePhases cube_unit cube_psd).2.2.mp (uniform_three.symm ▸ cube_rank)

private theorem normSq_ne : ‖uniform.resultant cubePhases‖ ^ 2 ≠
    ‖uniform.resultant allOnes‖ ^ 2 := by
  intro h
  obtain ⟨hB, hs, ht, hq⟩ := (uniform.feasible_iff cubePhases cube_unit).mp cube_psd
  exact signs_fail ((uniform.feasible_iff allOnes (fun _ => norm_one)).mpr
    ⟨hB, hs, ht, h ▸ hq⟩)

private theorem resultant_ne : uniform.resultant cubePhases ≠ uniform.resultant allOnes :=
  fun h => normSq_ne (congrArg (fun w : ℂ => ‖w‖ ^ 2) h)

private theorem radius_ne : ‖uniform.resultant cubePhases‖ ≠ ‖uniform.resultant allOnes‖ :=
  fun h => normSq_ne (congrArg (fun r : ℝ => r ^ 2) h)

private abbrev PathParameters := Σ n : ℕ, Paths n
private abbrev Phases (p : PathParameters) := Fin p.1 → ℂ
private abbrev phaseSignature (Y : Type) : Signature :=
  Reg.Support.SingleDependentReadout.signature PathParameters Phases (fun _ => Y)
private abbrev scalarSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature PathParameters (fun _ => ℝ) (fun _ => ℝ)

private def normSquared : Realization (phaseSignature ℝ) :=
  realize (phaseSignature ℝ) (fun _ p z => ‖p.2.resultant z‖ ^ 2) (fun e => nomatch e)

private def normSquaredBad : Realization (phaseSignature ℝ) :=
  realize (phaseSignature ℝ) (fun _ p _ => p.2.leftGap * p.2.rightGap + 1)
    (fun e => nomatch e)

private def resultReadout : Realization (phaseSignature ℂ) :=
  realize (phaseSignature ℂ) (fun _ p z => p.2.resultant z) (fun e => nomatch e)

private def badResult : Realization (phaseSignature ℂ) :=
  realize (phaseSignature ℂ) (fun _ _ _ => 1) (fun e => nomatch e)

private def radiusReadout : Realization (phaseSignature ℝ) :=
  realize (phaseSignature ℝ) (fun _ p z => ‖p.2.resultant z‖) (fun e => nomatch e)

private def negativeRadius : Realization (phaseSignature ℝ) :=
  realize (phaseSignature ℝ) (fun _ _ _ => -1) (fun e => nomatch e)

private def feasibilityArena : Arena where
  signature := phaseSignature ℝ
  Law F := ∀ {n : ℕ} (P : Paths n) (z : Fin n → ℂ), (∀ j, ‖z j‖ = 1) →
    ((P.gramMatrix z).PosSemidef ↔ (∀ j, (interior (P.b j)).PosDef) ∧
      0 ≤ P.leftGap ∧ 0 ≤ P.rightGap ∧
      F.readout () ⟨n, P⟩ z ≤ P.leftGap * P.rightGap)

def feasibilityEvidence : Registration feasibilityArena (type_of% @Paths.feasible_iff) where
  actual := normSquared
  bridge := Iff.rfl
  variation := ⟨@Paths.feasible_iff, normSquaredBad, by
    intro h
    have hb := ((h uniform cubePhases cube_unit).mp cube_psd).2.2.2
    change uniform.leftGap * uniform.rightGap + 1 ≤ _ at hb
    linarith⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity feasibilityArena.Law normSquared
    normSquaredBad (by
      intro h
      have hb := ((h uniform cubePhases cube_unit).mp cube_psd).2.2.2
      change uniform.leftGap * uniform.rightGap + 1 ≤ _ at hb
      linarith)
  dependence _ := ⟨⟨3, uniform⟩, cubePhases, allOnes, normSq_ne⟩

private def rankArena : Arena where
  signature := phaseSignature ℂ
  Law F := ∀ {n : ℕ} (P : Paths n) (z : Fin n → ℂ), (∀ j, ‖z j‖ = 1) →
    (∀ j, (interior (P.b j)).PosDef) →
    (P.gramMatrix z).rank = (∑ j, (P.m j + 1)) +
      (FourStateCycleGram.residual P.leftGap P.rightGap (F.readout () ⟨n, P⟩ z)).rank

private theorem badRankLaw : ¬ rankArena.Law badResult := by
  intro h
  have he := h uniform cubePhases cube_unit uniform_interior
  change (uniform.gramMatrix cubePhases).rank = _ +
    (FourStateCycleGram.residual uniform.leftGap uniform.rightGap 1).rank at he
  have hr : (FourStateCycleGram.residual 0 0 1).rank = 2 := by
    rw [Matrix.rank_of_det_ne_zero (by norm_num [FourStateCycleGram.residual, Matrix.det_fin_two])]
    simp
  rw [cube_rank, uniform_three, uniform_gaps.1, uniform_gaps.2, hr] at he
  omega

def rankEvidence : Registration rankArena (type_of% @Paths.rank_eq_add_residual) where
  actual := resultReadout
  bridge := Iff.rfl
  variation := ⟨@Paths.rank_eq_add_residual, badResult, badRankLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity rankArena.Law _ _ badRankLaw
  dependence _ := ⟨⟨3, uniform⟩, cubePhases, allOnes, resultant_ne⟩

private def casesArena : Arena where
  signature := phaseSignature ℝ
  Law F := ∀ {n : ℕ} (P : Paths n) (z : Fin n → ℂ), (∀ j, ‖z j‖ = 1) →
    (P.gramMatrix z).PosSemidef →
    let M := ∑ j, (P.m j + 1)
    let r := F.readout () ⟨n, P⟩ z
    let h := Real.sqrt (P.leftGap * P.rightGap)
    ((P.gramMatrix z).rank = M + 2 ↔ r < h) ∧
    ((P.gramMatrix z).rank = M + 1 ↔ r = h ∧ 0 < P.leftGap + P.rightGap) ∧
    ((P.gramMatrix z).rank = M ↔ P.leftGap = 0 ∧ P.rightGap = 0)

private theorem badCasesLaw : ¬ casesArena.Law negativeRadius := by
  intro h
  have he := (h uniform cubePhases cube_unit cube_psd).1.mpr
    (show (-1 : ℝ) < Real.sqrt (uniform.leftGap * uniform.rightGap) from
      (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _))
  rw [cube_rank, uniform_three] at he
  omega

def casesEvidence : Registration casesArena (type_of% @Paths.rank_cases) where
  actual := radiusReadout
  bridge := Iff.rfl
  variation := ⟨@Paths.rank_cases, negativeRadius, badCasesLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity casesArena.Law _ _ badCasesLaw
  dependence _ := ⟨⟨3, uniform⟩, cubePhases, allOnes, radius_ne⟩

private def attainableArena : Arena where
  signature := phaseSignature ℝ
  Law F := ∀ {n : ℕ} (P : Paths n), (∀ j, (interior (P.b j)).PosDef) → ∀ r : ℝ,
    (∃ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) ∧ F.readout () ⟨n, P⟩ z = r) ↔
      0 ≤ r ∧ r ≤ P.total ∧
        ∀ j, 2 * Paths.coupling (P.b j) (P.a j) (P.c j) ≤ P.total + r

private theorem badAttainableLaw : ¬ attainableArena.Law negativeRadius := by
  intro h
  have hb := ((h uniform uniform_interior (-1)).mp ⟨cubePhases, cube_unit, rfl⟩).1
  norm_num at hb

def attainableEvidence : Registration attainableArena (type_of% @Paths.attainable_radius_iff) where
  actual := radiusReadout
  bridge := Iff.rfl
  variation := ⟨@Paths.attainable_radius_iff, negativeRadius, badAttainableLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity attainableArena.Law _ _ badAttainableLaw
  dependence _ := ⟨⟨3, uniform⟩, cubePhases, allOnes, radius_ne⟩

private def realizationArena : Arena where
  signature := phaseSignature ℝ
  Law F := ∀ {n : ℕ} (P : Paths n) (z : Fin n → ℂ), (∀ j, ‖z j‖ = 1) → ∀ d : ℕ,
    (∃ v : P.Vertex → EuclideanSpace ℂ (Fin d),
      (∀ i, ‖v i‖ = 1) ∧ gram ℂ v = P.gramMatrix z) ↔
    (∀ j, (interior (P.b j)).PosDef) ∧ 0 ≤ P.leftGap ∧ 0 ≤ P.rightGap ∧
      F.readout () ⟨n, P⟩ z ≤ P.leftGap * P.rightGap ∧
      (∑ j, (P.m j + 1)) +
        (FourStateCycleGram.residual P.leftGap P.rightGap (P.resultant z)).rank ≤ d

private theorem cube_realized :
    ∃ v : uniform.Vertex → EuclideanSpace ℂ (Fin 3),
      (∀ i, ‖v i‖ = 1) ∧ gram ℂ v = uniform.gramMatrix cubePhases := by
  exact (sourcePrivate% Paths.normal_realization_iff) uniform cubePhases 3 |>.mpr
    ⟨cube_psd, cube_rank.le⟩

private theorem badRealizationLaw : ¬ realizationArena.Law normSquaredBad := by
  intro h
  have hb := ((h uniform cubePhases cube_unit 3).mp cube_realized).2.2.2.1
  change uniform.leftGap * uniform.rightGap + 1 ≤ _ at hb
  linarith

def realizationEvidence : Registration realizationArena (type_of% @Paths.realization_iff) where
  actual := normSquared
  bridge := Iff.rfl
  variation := ⟨@Paths.realization_iff, normSquaredBad, badRealizationLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity realizationArena.Law _ _ badRealizationLaw
  dependence _ := ⟨⟨3, uniform⟩, cubePhases, allOnes, normSq_ne⟩

private def capacityReadout : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x => Real.sqrt x) (fun e => nomatch e)

private def negativeCapacity : Realization scalarSignature :=
  realize scalarSignature (fun _ p _ => -(p.2.total + 1)) (fun e => nomatch e)

private theorem capacityDepends : ObservationalDependence scalarSignature capacityReadout := by
  intro _
  refine ⟨⟨3, uniform⟩, 0, 1, ?_⟩
  change Real.sqrt 0 ≠ Real.sqrt 1
  norm_num

private theorem coupling_nonneg :
    0 ≤ Paths.coupling (uniform.b 0) (uniform.a 0) (uniform.c 0) :=
  ((sourcePrivate% Paths.coupling_pos) (uniform.b_pos 0) (uniform.a_pos 0)
    (uniform.c_pos 0) (uniform_interior 0)).le

private def freeFeasibilityArena : Arena where
  signature := scalarSignature
  Law F := ∀ {n : ℕ} (P : Paths n),
    (∃ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) ∧ (P.gramMatrix z).PosSemidef) ↔
      (∀ j, (interior (P.b j)).PosDef) ∧ 0 ≤ P.leftGap ∧ 0 ≤ P.rightGap ∧
      ∀ j, 2 * Paths.coupling (P.b j) (P.a j) (P.c j) ≤
        P.total + F.readout () ⟨n, P⟩ (P.leftGap * P.rightGap)

private theorem badFreeFeasibilityLaw : ¬ freeFeasibilityArena.Law negativeCapacity := by
  intro h
  have hb := ((h uniform).mp ⟨cubePhases, cube_unit, cube_psd⟩).2.2.2 0
  change 2 * Paths.coupling (uniform.b 0) (uniform.a 0) (uniform.c 0) ≤
    uniform.total + -(uniform.total + 1) at hb
  linarith [coupling_nonneg]

def freeFeasibilityEvidence : Registration freeFeasibilityArena
    (type_of% @Paths.free_feasible_iff) where
  actual := capacityReadout
  bridge := Iff.rfl
  variation := ⟨@Paths.free_feasible_iff, negativeCapacity, badFreeFeasibilityLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity freeFeasibilityArena.Law _ _
    badFreeFeasibilityLaw
  dependence := capacityDepends

private def freeRealizationArena : Arena where
  signature := scalarSignature
  Law F := ∀ {n : ℕ} (P : Paths n) (d : ℕ),
    (∃ z : Fin n → ℂ, (∀ j, ‖z j‖ = 1) ∧
      ∃ v : P.Vertex → EuclideanSpace ℂ (Fin d),
        (∀ i, ‖v i‖ = 1) ∧ gram ℂ v = P.gramMatrix z) ↔
    (∀ j, (interior (P.b j)).PosDef) ∧ 0 ≤ P.leftGap ∧ 0 ≤ P.rightGap ∧
    (∀ j, 2 * Paths.coupling (P.b j) (P.a j) (P.c j) ≤
      P.total + F.readout () ⟨n, P⟩ (P.leftGap * P.rightGap)) ∧
    (∑ j, (P.m j + 1)) +
      (if P.leftGap = 0 ∧ P.rightGap = 0 then 0
       else if Real.sqrt (P.leftGap * P.rightGap) ≤ P.total then 1 else 2) ≤ d

private theorem badFreeRealizationLaw : ¬ freeRealizationArena.Law negativeCapacity := by
  intro h
  have hb := ((h uniform 3).mp ⟨cubePhases, cube_unit, cube_realized⟩).2.2.2.1 0
  change 2 * Paths.coupling (uniform.b 0) (uniform.a 0) (uniform.c 0) ≤
    uniform.total + -(uniform.total + 1) at hb
  linarith [coupling_nonneg]

def freeRealizationEvidence : Registration freeRealizationArena
    (type_of% @Paths.free_realization_iff) where
  actual := capacityReadout
  bridge := Iff.rfl
  variation := ⟨@Paths.free_realization_iff, negativeCapacity, badFreeRealizationLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity freeRealizationArena.Law _ _
    badFreeRealizationLaw
  dependence := capacityDepends

private abbrev MatrixSignature := phaseSignature (Matrix (Fin 2) (Fin 2) ℂ)

private def attachmentSum : Realization MatrixSignature :=
  realize MatrixSignature (fun _ p z =>
    ∑ j, (attachment (m := p.2.m j) (p.2.a j) (p.2.c j) (z j))ᴴ *
      (interior (p.2.b j))⁻¹ * attachment (p.2.a j) (p.2.c j) (z j))
    (fun e => nomatch e)

private def zeroAttachment : Realization MatrixSignature :=
  realize MatrixSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def stackedArena : Arena where
  signature := MatrixSignature
  Law F := ∀ {n : ℕ} (P : Paths n) (z : Fin n → ℂ), (∀ j, IsUnit (interior (P.b j))) →
    let B := fun j => interior (P.b j)
    let E := fun j => attachment (m := P.m j) (P.a j) (P.c j) (z j)
    let A := (sourcePrivate% Paths.stack) P E
    Aᴴ * (blockDiagonal' B)⁻¹ * A = F.readout () ⟨n, P⟩ z

private def singleton : Paths 1 := (sourcePrivate% twoEdge) (fun _ => 1) (fun _ => 1)
  (fun _ => zero_lt_one) (fun _ => zero_lt_one)

private theorem singletonEntry (w : ℂ) :
    attachmentSum.readout () ⟨1, singleton⟩ (fun _ => w) 0 1 = w := by
  change ((∑ _j : Fin 1, (attachment (m := 0) 1 1 w)ᴴ *
    (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ * attachment (m := 0) 1 1 w) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = w
  simp [attachment, Matrix.mul_apply]

private theorem attachmentDepends : ObservationalDependence MatrixSignature attachmentSum := by
  intro _
  refine ⟨⟨1, singleton⟩, (fun _ => 1), (fun _ => 0), ?_⟩
  intro h
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  change attachmentSum.readout () ⟨1, singleton⟩ (fun _ => 1) 0 1 =
    attachmentSum.readout () ⟨1, singleton⟩ (fun _ => 0) 0 1 at hentry
  rw [singletonEntry, singletonEntry] at hentry
  exact one_ne_zero hentry

private theorem badStackedLaw : ¬ stackedArena.Law zeroAttachment := by
  intro h
  have hB (j : Fin 1) : IsUnit (interior (singleton.b j)) := isUnit_one
  have he := (singleton.stacked_schur (fun _ => 1) hB).symm.trans (h singleton (fun _ => 1) hB)
  have hv := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) he
  change attachmentSum.readout () ⟨1, singleton⟩ (fun _ => 1) 0 1 = 0 at hv
  rw [singletonEntry] at hv
  exact one_ne_zero hv

def stackedEvidence : Registration stackedArena (type_of% @Paths.stacked_schur) where
  actual := attachmentSum
  bridge := Iff.rfl
  variation := ⟨@Paths.stacked_schur, zeroAttachment, badStackedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity stackedArena.Law _ _ badStackedLaw
  dependence := attachmentDepends

private abbrev exampleSignature (Y : Type) : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 3 → ℂ) (fun _ => Y)

private def adverseReadout : Realization (exampleSignature ℝ) :=
  realize (exampleSignature ℝ) (fun _ _ z => ‖adverse.resultant z‖) (fun e => nomatch e)

private def adverseBad : Realization (exampleSignature ℝ) :=
  realize (exampleSignature ℝ) (fun _ _ _ => 0) (fun e => nomatch e)

private def adverseArena : Arena where
  signature := exampleSignature ℝ
  Law F :=
    let P := adverse
    (∀ i j, i < j → ((P.gramMatrix adversePhase).submatrix
      (pairInclusion i j) (pairInclusion i j)).PosDef) ∧
    P.leftGap = 17/192 ∧ P.rightGap = 17/192 ∧
    ‖P.resultant adversePhase‖ = 7/48 ∧
    ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) →
      7/48 ≤ F.readout () () z ∧ ¬ (P.gramMatrix z).PosSemidef

private theorem badAdverseLaw : ¬ adverseArena.Law adverseBad := by
  intro h
  have hb := (h.2.2.2.2 allOnes (fun _ => norm_one)).1
  change (7/48 : ℝ) ≤ 0 at hb
  norm_num at hb

private theorem adverseDepends : ObservationalDependence (exampleSignature ℝ) adverseReadout := by
  intro _
  refine ⟨(), adversePhase, (fun _ => 0), ?_⟩
  change ‖adverse.resultant adversePhase‖ ≠ ‖adverse.resultant (fun _ => 0)‖
  rw [pairwise_positive_global_impossible.2.2.2.1]
  simp [Paths.resultant]

def adverseEvidence : Registration adverseArena
    (type_of% @pairwise_positive_global_impossible) where
  actual := adverseReadout
  bridge := Iff.rfl
  variation := ⟨pairwise_positive_global_impossible, adverseBad, badAdverseLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity adverseArena.Law _ _ badAdverseLaw
  dependence := adverseDepends

private abbrev UniformMatrix := Matrix uniform.Vertex uniform.Vertex ℂ

private def uniformReadout : Realization (exampleSignature UniformMatrix) :=
  realize (exampleSignature UniformMatrix) (fun _ _ w => uniform.gramMatrix w) (fun e => nomatch e)

private def uniformBad : Realization (exampleSignature UniformMatrix) :=
  realize (exampleSignature UniformMatrix) (fun _ _ _ => uniform.gramMatrix cubePhases)
    (fun e => nomatch e)

private def uniformArena : Arena where
  signature := exampleSignature UniformMatrix
  Law F :=
    let z := cubePhases
    (∀ j, ‖z j‖ = 1) ∧ (uniform.gramMatrix z).PosSemidef ∧
    (uniform.gramMatrix z).rank = 3 ∧
    ∀ w : Fin 3 → ℂ, (∀ j, w j = 1 ∨ w j = -1) → ¬ (F.readout () () w).PosSemidef

private theorem badUniformLaw : ¬ uniformArena.Law uniformBad := by
  intro h
  exact h.2.2.2 allOnes (fun _ => Or.inl rfl) cube_psd

def uniformEvidence : Registration uniformArena
    (type_of% @uniform_complex_rank_three_no_real_signs) where
  actual := uniformReadout
  bridge := Iff.rfl
  variation := ⟨uniform_complex_rank_three_no_real_signs, uniformBad, badUniformLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity uniformArena.Law _ _ badUniformLaw
  dependence _ := ⟨(), cubePhases, allOnes, fun he => by
    change uniform.gramMatrix cubePhases = uniform.gramMatrix allOnes at he
    exact signs_fail (show (uniform.gramMatrix allOnes).PosSemidef from he ▸ cube_psd)⟩

def stackedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Paths.stacked_schur) (Realization stackedArena.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.stackedUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.stackedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨stackedArena⟩
  objectArena := .source ⟨stackedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source stackedArena ⟨stackedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MatrixSignature (fun _ p z =>
      ∑ j, (attachment (m := p.2.m j) (p.2.a j) (p.2.c j) (z j))ᴴ *
        (interior (p.2.b j))⁻¹ * attachment (p.2.a j) (p.2.c j) (z j))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def feasibilityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Paths.feasible_iff) (Realization feasibilityArena.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.feasibilityUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.feasibilityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨feasibilityArena⟩
  objectArena := .source ⟨feasibilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source feasibilityArena ⟨feasibilityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (phaseSignature ℝ) (fun _ p z => ‖p.2.resultant z‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rankRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Paths.rank_eq_add_residual) (Realization rankArena.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.rankUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.rankEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨rankArena⟩
  objectArena := .source ⟨rankArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankArena ⟨rankEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (phaseSignature ℂ) (fun _ p z => p.2.resultant z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def realizationRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Paths.realization_iff) (Realization realizationArena.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.realizationUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.realizationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨realizationArena⟩
  objectArena := .source ⟨realizationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source realizationArena ⟨realizationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (phaseSignature ℝ) (fun _ p z => ‖p.2.resultant z‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def casesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Paths.rank_cases) (Realization casesArena.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.casesUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.casesEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨casesArena⟩
  objectArena := .source ⟨casesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source casesArena ⟨casesEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (phaseSignature ℝ) (fun _ p z => ‖p.2.resultant z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def attainableRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Paths.attainable_radius_iff) (Realization attainableArena.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.attainableUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.attainableEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨attainableArena⟩
  objectArena := .source ⟨attainableArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source attainableArena ⟨attainableEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (phaseSignature ℝ) (fun _ p z => ‖p.2.resultant z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def freeFeasibilityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Paths.free_feasible_iff) (Realization freeFeasibilityArena.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.freeFeasibilityUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.freeFeasibilityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨freeFeasibilityArena⟩
  objectArena := .source ⟨freeFeasibilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source freeFeasibilityArena ⟨freeFeasibilityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x => Real.sqrt x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def freeRealizationRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Paths.free_realization_iff) (Realization freeRealizationArena.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.freeRealizationUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.freeRealizationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨freeRealizationArena⟩
  objectArena := .source ⟨freeRealizationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source freeRealizationArena ⟨freeRealizationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x => Real.sqrt x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def adverseRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairwise_positive_global_impossible) (Realization adverseArena.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.adverseUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.adverseEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨adverseArena⟩
  objectArena := .source ⟨adverseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source adverseArena ⟨adverseEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (exampleSignature ℝ) (fun _ _ z => ‖adverse.resultant z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def uniformRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_complex_rank_three_no_real_signs) (Realization uniformArena.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.uniformUnit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram.uniformEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨uniformArena⟩
  objectArena := .source ⟨uniformArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniformArena ⟨uniformEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (exampleSignature UniformMatrix) (fun _ _ w => uniform.gramMatrix w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Information.GramGeometry.WeightedParallelPathGram
