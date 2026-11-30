/- GID: D5/S3/VertexAlgebra/StateField/C48WeightTenPrimaryTrace
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48WeightTenPrimaryTrace
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Weight-ten primary pairings of the fourth mode of the residual Casimir. -/

import D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryTrace
import Batteries.Tactic.OpenPrivate

/-! The ordinary grade-three zero-mode commutator determines the mixed
weight-twelve trace and the weight-ten primary pairings of the residual Casimir. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48WeightTenPrimaryTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary)
open C48CasimirTrace (GradeThreeConformalTraceDesign primary_mem_grade_three splitOfRange)
open C48CasimirVacuumProjection (casimirResidualTwelve weightTwelve_trace_sub_vacuum)
open LinearMap (BilinForm)
open scoped BigOperators

open private finite_borcherds_commutator from
  D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
open private mixed_projection_zero design_projection_orthogonal from
  D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryTrace

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}

local notation "μ" => modesOfStateField F.stateField

private theorem insertion_mem {u x : V} (hu : u ∈ G.grade 3) (hx : x ∈ G.grade 10)
    (j : ℤ) : μ j u x ∈ G.grade (12 - j) := by
  simpa only [show (3 : ℤ) + 10 - j - 1 = 12 - j by omega] using G.mode_mem hu hx j

private theorem ordinary_commutator_trace [FiniteDimensional ℂ (G.grade 3)] {u x : V}
    (hu : u ∈ G.grade 3) (hx : x ∈ G.grade 10) :
    G.zeroModeTrace 12 (μ 0 u x) + 2 * G.zeroModeTrace 11 (μ 1 u x) +
      G.zeroModeTrace 10 (μ 2 u x) = 0 := by
  let tr := LinearMap.trace ℂ (G.grade 3)
  have cyclic : tr (G.modeProduct hu hx 3 3) = tr (G.modeProduct hx hu 3 3) :=
    LinearMap.trace_comp_comm' _ _
  have expansion := finite_borcherds_commutator G (h := 3) (k := 10) hu hx 3 0
  rw [show ((3 : ℕ) : ℤ) - 1 + 0 = ((2 : ℕ) : ℤ) by decide] at expansion
  simp only [add_zero, sub_zero, integerBinomial, Ring.choose_natCast, Int.cast_natCast]
    at expansion
  rw [← Finset.sum_subset (Finset.range_mono (show 3 ≤ 3 + 10 by decide))
    (fun j _ hj => by
      have ht : 2 < j := by
        simp only [Finset.mem_range] at hj
        omega
      rw [Nat.choose_eq_zero_of_lt ht, Nat.cast_zero, zero_smul])] at expansion
  have expandedTrace := congrArg tr expansion
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, cyclic, sub_self] at expandedTrace
  have iterate (j : ℕ) :
      tr (G.iterateBlock hu hx (j + 1) 3) = G.zeroModeTrace (12 - j) (μ j u x) := by
    simpa only [tr, Grading.iterateBlock, Nat.cast_add, Nat.cast_one,
      show (3 : ℤ) + 10 - ((j : ℤ) + 1) = 12 - j by omega, add_sub_cancel_right] using
      (G.zeroModeTrace_eq (insertion_mem hu hx (j : ℤ))).symm
  norm_num [Finset.sum_range_succ, iterate, Nat.choose] at expandedTrace
  exact expandedTrace.symm

variable {P : Type*} [AddCommGroup P] [Module ℂ P]
  {form : BilinForm ℂ V} {B : BilinForm ℂ P} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
  (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V)
  (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)
  (b : Module.Basis ι ℂ P) (hB : B.Nondegenerate) (dim : Fintype.card ι = 42987519)
  (hi : Function.Injective iP) (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
  (pairing : ∀ x y : P, form (iP x) (iP y) = B x y)
  (virAdj : ∀ (m : ℤ) (x y : V),
    form (modesOfStateField F.stateField (1 - m) ω x) y =
      form x (modesOfStateField F.stateField (m + 1) ω y))
  (adjP : ∀ (p : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (4 - j) (iP p) y))
  (design : GradeThreeConformalTraceDesign G ω 11)

include vir grades gradeOne primaryRange translate weightThree virAdj design in
omit [Fintype ι] [DecidableEq ι] in
private theorem weightTwelve_trace_and_projection_zero [FiniteDimensional ℂ (G.grade 3)]
    (a : P) {x : V} (hx : x ∈ G.grade 10)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0) :
    G.zeroModeTrace 12 (μ 0 (iP a) x) = 0 ∧ design.projection (μ 0 (iP a) x) = 0 := by
  have ha := primary_mem_grade_three iP primaryRange a
  have projection (j : ℤ) (nonneg : 0 ≤ 12 - j) (bound : 12 - j ≤ 12) :
      design.projection (μ j (iP a) x) = 0 :=
    mixed_projection_zero vir grades gradeOne iP primaryRange translate weightThree virAdj
      design (k := 10) (by decide) a hx highest j (by omega) (by omega)
  have lower_trace (j : ℤ) (hj : 0 ≤ 12 - j) (bound : 12 - j ≤ 11) :
      G.zeroModeTrace (12 - j) (μ j (iP a) x) = 0 := by
    have mem := insertion_mem ha hx j
    have hp := projection j hj (by omega)
    rw [G.zeroModeTrace_eq mem, design.trace_eq mem hj bound,
      ← G.zeroModeTrace_eq (design.map_grade mem), hp, map_zero]
  have traceEleven : G.zeroModeTrace 11 (μ 1 (iP a) x) = 0 :=
    lower_trace 1 (by decide) (by decide)
  have traceTen : G.zeroModeTrace 10 (μ 2 (iP a) x) = 0 :=
    lower_trace 2 (by decide) (by decide)
  refine ⟨?_, projection 0 (by decide) (by decide)⟩
  have comm := ordinary_commutator_trace ha hx
  rw [traceEleven, traceTen, mul_zero, add_zero, add_zero] at comm
  exact comm

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP design in
/-- The fourth mode of a weight-three primary on the residual Casimir pairs
to zero with every weight-ten primary. -/
theorem casimir_mode_four_pair_primary_eq_zero
    (a : P) {x : V} (hx : x ∈ G.grade 10)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0) :
    form (μ 4 (iP a) (casimirResidualTwelve F ω b hB iP)) x = 0 := by
  let _ := b.finiteDimensional_of_finite
  let e := (splitOfRange vir grades iP hi primaryRange).val
  let _ : FiniteDimensional ℂ (G.grade 3) :=
    FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have ⟨traceZero, projectionZero⟩ := weightTwelve_trace_and_projection_zero vir grades
    gradeOne iP primaryRange translate weightThree virAdj design a hx highest
  have ha := primary_mem_grade_three iP primaryRange a
  have mem : μ 0 (iP a) x ∈ G.grade 12 := insertion_mem ha hx 0
  have defect := weightTwelve_trace_sub_vacuum vir grades gradeOne iP primaryRange
    b hB dim hi translate weightThree pairing virAdj adjP mem (design.vacuum_image mem)
    (design_projection_orthogonal grades virAdj design mem)
  have adjoint := adjP a 4 (casimirResidualTwelve F ω b hB iP) x
  rw [sub_self] at adjoint
  rw [traceZero, projectionZero, map_zero, sub_zero] at defect
  exact Eq.trans adjoint defect.symm

#print axioms casimir_mode_four_pair_primary_eq_zero

run_cmd do
  let name := ``casimir_mode_four_pair_primary_eq_zero
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48WeightTenPrimaryTrace
