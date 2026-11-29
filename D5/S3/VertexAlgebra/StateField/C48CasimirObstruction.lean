/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirObstruction
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weight-twelve Casimir residual obstructs a conformal 12-design. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirTrace
import D5.S3.VertexAlgebra.StateField.C48Character

/-! The grade-three trace obstruction and generation of its weight-twelve state. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirObstruction

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary)
open BorcherdsPermutations (modesOfStateField)
open C48VacuumWard (descendant descendantLevel vacuumWord wardFactor)
open C48CasimirTrace
open LinearMap (BilinForm)
open UpperHalfPlane ModularForm
open scoped BigOperators MatrixGroups

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (dim : Fintype.card ι = 42987519)
    (translate : F.translation = modesOfStateField F.stateField 0 ω)
    (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
      form x (modesOfStateField F.stateField (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (2 * 3 - 2 - j) (iP p) y))

local notation "K₁₂" => casimirResidualTwelve F ω b hs iP

variable (finite : ∀ n, 4 ≤ n → n < 12 → FiniteDimensional ℂ (G.grade n))
    (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP finite
  nondegenerate in
/-- The explicit primary residual has the stated full grade-three zero-mode trace. -/
theorem casimirResidualTwelve_trace_of_trace_design
    (design : GradeThreeConformalTraceDesign G ω 11) :
    G.zeroModeTrace 12 K₁₂ = -46764556031250 / 230351 := by
  obtain ⟨_, _, highest, square, _⟩ := casimirResidualTwelve_primary_of_trace_design vir grades
    gradeOne iP hi primaryRange b hs dim translate weightThree pairing virAdj adjP finite
    nondegenerate design
  rw [casimirResidualTwelve_square_eq_neg_trace vir grades gradeOne iP hi primaryRange b hs dim
    translate weightThree pairing virAdj adjP highest] at square
  linear_combination -square

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP finite
  nondegenerate in
/-- The ordinary one-point series of the weight-twelve Casimir residual, indexed by the
actual grade. The modular form is the regularization by the square of the discriminant. -/
theorem casimirResidualTwelve_ordinary_trace_series
    (design : GradeThreeConformalTraceDesign G ω 11)
    (f : ModularForm 𝒮ℒ 36)
    (regularized : qExpansion 1 f = (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 *
      PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 12 K₁₂)) :
    ∃ grade : K₁₂ ∈ G.grade 12,
      PowerSeries.mk (fun n : ℕ =>
        LinearMap.trace ℂ (G.grade (n : ℤ)) (G.modeBlock grade (n : ℤ) (n : ℤ))) =
      (-46764556031250 / 230351 : ℂ) •
        (PowerSeries.X ^ 2 * qExpansion 1 ModularForm.discriminant) := by
  obtain ⟨grade, _, highest, _, _⟩ := casimirResidualTwelve_primary_of_trace_design vir grades
    gradeOne iP hi primaryRange b hs dim translate weightThree pairing virAdj adjP finite
    nondegenerate design
  have lower := C48Character.primary_ordinary_trace_zero_below_three grade (by decide)
    grades.vacuum_span gradeOne grades.conformal_span highest
  refine ⟨grade, ?_⟩
  simp only [← G.zeroModeTraceAt_eq _ grade]
  rw [C48Character.ordinary_trace_series_twelve_of_modular f regularized lower,
    casimirResidualTwelve_trace_of_trace_design vir grades gradeOne iP hi primaryRange b hs dim
      translate weightThree pairing virAdj adjP finite nondegenerate design]

include virAdj in
private theorem vacuumLevel_pair_primary {h : ℤ} (hh : 0 < h) {v : V}
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω v = 0) :
    ∀ w ∈ descendantLevel F ω F.vacuum h, form w v = 0 := by
  change descendantLevel F ω F.vacuum h ≤ LinearMap.ker (form.flip v)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨rs, hp, hw, rfl⟩
  change form (descendant F ω F.vacuum rs) v = 0
  cases rs with
  | nil => simp at hw; omega
  | cons r rs => rw [descendant, virAdj, highest r (hp r (by simp)), map_zero]

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP finite
  nondegenerate b hs in
/-- A compatible conformal 12-design is impossible. Even without a grade-twelve
nondegeneracy assumption, its projected residual is primary and has zero trace
by the Casimir pairing and vacuum orthogonality. -/
theorem no_gradeThree_conformalTraceDesign_twelve :
    ¬ Nonempty (GradeThreeConformalTraceDesign G ω 12) := by
  rintro ⟨design⟩
  let lower : GradeThreeConformalTraceDesign G ω 11 := {
    projection := design.projection
    map_grade := design.map_grade
    vacuum_image := design.vacuum_image
    fix_vacuum := design.fix_vacuum
    idempotent := design.idempotent
    commute_positive := design.commute_positive
    trace_eq := fun hv h0 ht => design.trace_eq hv h0 (by omega) }
  obtain ⟨grade, _, highest, _, _⟩ := casimirResidualTwelve_primary_of_trace_design vir grades
    gradeOne iP hi primaryRange b hs dim translate weightThree pairing virAdj adjP finite
    nondegenerate lower
  let projected := design.projection K₁₂
  have projectedGrade : projected ∈ G.grade 12 := design.map_grade grade
  have projectedHighest (m : ℤ) (hm : 0 < m) : μ (m + 1) ω projected = 0 := by
    dsimp only [projected]
    rw [design.commute_positive m hm, highest m hm, map_zero]
  have projection := casimirTwelve_vacuumProjection vir grades gradeOne iP primaryRange b hs
    dim translate weightThree pairing virAdj adjP
  rw [← descendantLevel_twelve_eq_word_span vir] at projection
  have residualPair : form K₁₂ projected = 0 := by
    rw [grades.symmetric.eq]
    exact projection.2 _ (design.vacuum_image grade)
  have vacuumPair : form (vacuumProjectionTwelve F ω) projected = 0 :=
    vacuumLevel_pair_primary virAdj (by decide) projectedHighest _ projection.1
  have casimirPair : form (casimir F 12 iP b hs) projected = 0 := by
    rw [show casimir F 12 iP b hs = K₁₂ + vacuumProjectionTwelve F ω by
      rw [casimirResidualTwelve, sub_add_cancel], map_add, LinearMap.add_apply,
      residualPair, vacuumPair, add_zero]
  have tracePair := casimirTwelve_pair_eq_neg_trace vir grades gradeOne iP hi primaryRange b hs
    pairing translate virAdj adjP projectedGrade projectedHighest
  rw [casimirPair, eq_comm, neg_eq_zero, ← G.zeroModeTrace_eq projectedGrade] at tracePair
  have traceIdentity := design.trace_eq grade (by decide) (by decide)
  rw [← G.zeroModeTrace_eq grade, ← G.zeroModeTrace_eq projectedGrade, tracePair,
    casimirResidualTwelve_trace_of_trace_design vir grades gradeOne iP hi primaryRange b hs dim
      translate weightThree pairing virAdj adjP finite nondegenerate lower] at traceIdentity
  norm_num at traceIdentity

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- At weight two the Casimir recovers the conformal vector with a nonzero coefficient. -/
theorem casimirTwo_eq_conformal : casimir F 2 iP b hs = (-42987519 / 8 : ℂ) • ω := by
  have mem := casimir_mem_grade iP primaryRange b hs 2
  rw [grades.conformal_span, Submodule.mem_span_singleton] at mem
  obtain ⟨c, hc⟩ := mem
  have ward := vacuumWord_pair_casimir vir grades gradeOne iP primaryRange b hs translate
    weightThree pairing virAdj adjP [2] (by simp)
  change form (μ (-1) ω F.vacuum) (casimir F 2 iP b hs) = -(Fintype.card ι : ℂ) * 3 at ward
  rw [show μ (-1) ω F.vacuum = ω from F.creation ω, ← hc, map_smul, smul_eq_mul,
    grades.conformal_norm, dim] at ward
  rw [← hc, show c = (-42987519 / 8 : ℂ) by linear_combination ward / 24]

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- Every mode-closed complex subspace containing the grade-three primaries
contains the explicit residual. Both the vacuum and the conformal vector are
recovered from primary Casimirs inside the subspace. -/
theorem casimirResidualTwelve_mem_modeClosed (U : Submodule ℂ V)
    (containsPrimaries : ∀ p : P, iP p ∈ U)
    (closed : ∀ (j : ℤ) {x y : V}, x ∈ U → y ∈ U → μ j x y ∈ U) :
    K₁₂ ∈ U := by
  have casimirMem (n : ℤ) : casimir F n iP b hs ∈ U := by
    unfold casimir
    exact Submodule.sum_mem U fun i _ => closed _ (containsPrimaries _) (containsPrimaries _)
  have vacuumMem : F.vacuum ∈ U := by
    have h := casimirMem 0
    rw [casimir_zero grades iP primaryRange b hs pairing adjP, dim] at h
    norm_num only [Nat.cast_ofNat] at h
    have scaled := U.smul_mem (-(42987519 : ℂ))⁻¹ h
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : -(42987519 : ℂ) ≠ 0), one_smul]
      using scaled
  have conformalMem : ω ∈ U := by
    have h := casimirMem 2
    rw [casimirTwo_eq_conformal vir grades gradeOne iP primaryRange b hs dim translate weightThree
      pairing virAdj adjP] at h
    have scaled := U.smul_mem (-42987519 / 8 : ℂ)⁻¹ h
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (-42987519 / 8 : ℂ) ≠ 0), one_smul]
      using scaled
  have wordMem (rs : List ℤ) : vacuumWord F ω rs ∈ U := by
    induction rs with
    | nil => exact vacuumMem
    | cons r rs ih => exact closed (1 - r) conformalMem ih
  unfold casimirResidualTwelve vacuumProjectionTwelve
  exact U.sub_mem (casimirMem 12) (Submodule.sum_mem U fun i _ => U.smul_mem _ (wordMem _))

#print axioms casimirResidualTwelve_trace_of_trace_design
#print axioms casimirResidualTwelve_ordinary_trace_series
#print axioms no_gradeThree_conformalTraceDesign_twelve
#print axioms casimirTwo_eq_conformal
#print axioms casimirResidualTwelve_mem_modeClosed

run_cmd do
  for name in [``casimirResidualTwelve_trace_of_trace_design, ``casimirResidualTwelve_ordinary_trace_series,
      ``no_gradeThree_conformalTraceDesign_twelve,
      ``casimirTwo_eq_conformal, ``casimirResidualTwelve_mem_modeClosed] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48CasimirObstruction
