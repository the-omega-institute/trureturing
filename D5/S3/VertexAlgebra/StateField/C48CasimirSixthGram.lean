/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirSixthGram
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48CasimirSixthGram
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The sixth ordinary Casimir moment on grade-three primaries at central charge 48. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirOrdinaryGram

/-! The sixth ordinary Borcherds moment on external primaries of grade three. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirSixthGram

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open GradeThreeTraceReduction.Grading (finsum_range)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary)
open C48CasimirTrace (GradeThreeConformalTraceDesign casimir primary_highest primary_mem_grade_three
  zeroModeTrace_eq_card_mul_of_primary_scalar)
open C48CasimirVacuumProjection (casimirResidualTwelve casimirResidualTwelve_primary_of_trace_design
  casimir_mem_vacuum_below_twelve casimirTwelve_vacuumProjection vacuumLevel_twelve_nondegenerate
  vacuumProjectionTwelve weightTwelve_trace_sub_vacuum)
open C48CasimirOrdinaryGram (sixth_vacuum_moment_pair_three)
open C48VacuumWard (descendant descendantLevel)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField

variable (grades : LowerGrades G ω form) (iP : P →ₗ[ℂ] V)
  (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)
  (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
  (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
  (adjP : ∀ (p : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (4 - j) (iP p) y))

include grades primaryRange adjP in
private theorem sixth_iterate_on_grade_three (a d : P) {x : V} (hx : x ∈ G.grade 3) :
    (∑ j ∈ Finset.range 7, (Nat.choose 6 j : ℂ) •
      μ (11 - (j : ℤ)) (μ (-7 + (j : ℤ)) (iP a) (iP d)) x) =
      (-form x (iP d)) • iP a := by
  have mode_mem (p : P) (j : ℤ) :
      μ j (iP p) x ∈ G.grade (5 - j) := by
    simpa only [show (3 : ℤ) + 3 - j - 1 = 5 - j by omega] using
      G.mode_mem (primary_mem_grade_three iP primaryRange p) hx j
  have off (p : P) (j : ℤ) (hj : 5 < j) : μ j (iP p) x = 0 := by
    have mem := mode_mem p j
    rwa [G.negative _ (by omega), Submodule.mem_bot] at mem
  have vacuum : μ 5 (iP d) x = (-form x (iP d)) • F.vacuum := by
    have mem := mode_mem d 5
    rw [show (5 - 5 : ℤ) = 0 by decide, grades.vacuum_span] at mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
    have created : μ (4 - 5) (iP d) F.vacuum = iP d := F.creation (iP d)
    have modePair : form (μ 5 (iP d) x) F.vacuum = -form x (iP d) :=
      (adjP d 5 x F.vacuum).trans (congrArg (fun v : V => -form x v) created)
    have scalar : c = -form x (iP d) := by
      calc
        c = form (c • F.vacuum) F.vacuum := by
          rw [form.map_smul₂, smul_eq_mul, grades.vacuum_norm, mul_one]
        _ = _ := hc ▸ modePair
    rw [← scalar, hc]
  let left (j : ℕ) : V := (Nat.choose 6 j : ℂ) •
    μ (11 - (j : ℤ)) (μ (-7 + (j : ℤ)) (iP a) (iP d)) x
  let right (j : ℕ) : V := ((-1 : ℂ) ^ j * integerBinomial (-7) j) •
    (μ (-1 - (j : ℤ)) (iP a) (μ (5 + (j : ℤ)) (iP d) x) -
      epsilon (-7) • μ (-2 - (j : ℤ)) (iP d) (μ (6 + (j : ℤ)) (iP a) x))
  have chooseSix (j : ℕ) : integerBinomial 6 j = (Nat.choose 6 j : ℂ) := by
    rw [integerBinomial, show (6 : ℤ) = ((6 : ℕ) : ℤ) by decide,
      Ring.choose_natCast, Int.cast_natCast]
  have identity : (∑ᶠ j, left j) = ∑ᶠ j, right j := by
    have raw := (F.borcherds (iP a) (iP d) x 6 5 (-7)).2.2.2
    change (∑ᶠ j : ℕ, integerBinomial 6 j •
        μ (6 + 5 - (j : ℤ)) (μ (-7 + (j : ℤ)) (iP a) (iP d)) x) =
      ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial (-7) j) •
        (μ (6 + (-7) - (j : ℤ)) (iP a) (μ (5 + (j : ℤ)) (iP d) x) -
          epsilon (-7) • μ (5 + (-7) - (j : ℤ)) (iP d) (μ (6 + (j : ℤ)) (iP a) x)) at raw
    simpa only [left, right, chooseSix, show (6 + 5 : ℤ) = 11 by decide,
      show (6 + (-7) : ℤ) = -1 by decide, show (5 + (-7) : ℤ) = -2 by decide] using raw
  have leftTail (j : ℕ) (hj : 7 ≤ j) : left j = 0 := by
    simp [left, Nat.choose_eq_zero_of_lt (show 6 < j by omega)]
  have rightTail (j : ℕ) (hj : 1 ≤ j) : right j = 0 := by
    simp only [right, off d (5 + j) (by omega), off a (6 + j) (by omega),
      map_zero, smul_zero, sub_zero]
  rw [finsum_range leftTail, finsum_range rightTail, Finset.sum_range_one] at identity
  rw [identity]
  have creation : μ (-1) (iP a) F.vacuum = iP a := F.creation _
  simp only [right, Nat.cast_zero, Int.cast_one, sub_zero, add_zero, off a 6 (by decide),
    map_zero, smul_zero, pow_zero, integerBinomial, Ring.choose_zero_right, mul_one, one_smul,
    vacuum, map_smul, creation]

include grades primaryRange pairing adjP in
/-- At the sixth ordinary moment on grade-three primaries, the only
intermediate grade is zero. The normalized vacuum gives minus the identity. -/
theorem sixth_moment_on_primaries (x : P) :
    (∑ j ∈ Finset.range 7, (Nat.choose 6 j : ℂ) •
      μ (11 - (j : ℤ)) (casimir F (12 - (j : ℤ)) iP b hs) (iP x)) = -iP x := by
  have symm : s.IsSymm := ⟨fun a d => by rw [← pairing, ← pairing, grades.symmetric.eq]⟩
  have coordinate (a : ι) : s x (s.dualBasis hs b a) = b.repr x a := by
    rw [← BilinForm.dualBasis_repr_apply hs, BilinForm.dualBasis_dualBasis hs symm]
  calc
    _ = ∑ a, ∑ j ∈ Finset.range 7, (Nat.choose 6 j : ℂ) •
        μ (11 - (j : ℤ)) (μ (-7 + (j : ℤ)) (iP (b a)) (iP (s.dualBasis hs b a))) (iP x) := by
      simp only [casimir, map_sum, LinearMap.sum_apply, Finset.smul_sum,
        show ∀ j : ℕ, 5 - (12 - (j : ℤ)) = -7 + (j : ℤ) by intro; omega]
      exact Finset.sum_comm
    _ = -iP x := by
      simp_rw [sixth_iterate_on_grade_three grades iP primaryRange adjP _ _
        (primary_mem_grade_three iP primaryRange x), pairing, coordinate, neg_smul,
        Finset.sum_neg_distrib, ← map_smul, ← map_sum, b.sum_repr]

variable (vir : VirasoroRelations F ω) (gradeOne : G.grade 1 = ⊥)
  (dim : Fintype.card ι = 42987519)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
  (virAdj : ∀ (r : ℤ) (x y : V),
    form (modesOfStateField F.stateField (1 - r) ω x) y =
      form x (modesOfStateField F.stateField (r + 1) ω y))

local notation "W" => descendantLevel F ω F.vacuum
local notation "K" => casimirResidualTwelve F ω b hs iP

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The sixth moment minus its vacuum part gives the scalar compression
of the genuine weight-twelve residual on the grade-three primaries. -/
theorem casimirResidualTwelve_pair_on_primaries
    (eleven : casimir F 11 iP b hs ∈ W 11) (x y : P) :
    form (μ 11 K (iP x)) (iP y) =
      (-392718750 / 83156711 : ℂ) * form (iP x) (iP y) := by
  have moment :
      (∑ j ∈ Finset.range 7, (Nat.choose 6 j : ℂ) *
        form (μ (11 - (j : ℤ)) (casimir F (12 - (j : ℤ)) iP b hs) (iP x)) (iP y)) =
        -form (iP x) (iP y) := by
    have h := congrArg (form.flip (iP y))
      (sixth_moment_on_primaries grades iP primaryRange b hs pairing adjP x)
    rw [map_sum, map_neg] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  rw [Finset.sum_range_succ' _ 6] at moment
  have vacuum := sixth_vacuum_moment_pair_three vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP eleven (weightThree x)
    (primary_highest vir grades gradeOne iP primaryRange x)
    (primary_highest vir grades gradeOne iP primaryRange y)
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero, Nat.cast_add,
    Int.natCast_succ, sub_add_eq_sub_sub,
    show ∀ j : ℕ, (11 : ℤ) - (j : ℤ) - 1 = 10 - (j : ℤ) by intro; omega,
    show ∀ j : ℕ, (12 : ℤ) - (j : ℤ) - 1 = 11 - (j : ℤ) by intro; omega] at moment
  rw [casimirResidualTwelve, map_sub, LinearMap.sub_apply, form.map_sub₂]
  linear_combination moment - vacuum

variable (hi : Function.Injective iP)
  (finite : ∀ n, 4 ≤ n → n < 12 → FiniteDimensional ℂ (G.grade n))
  (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)
  (design : GradeThreeConformalTraceDesign G ω 11)

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP hi
  finite nondegenerate design in
/-- The invariant bilinear square of the genuine weight-twelve primary
Casimir residual under the grade-three conformal 11-design hypotheses. -/
theorem casimirResidualTwelve_square_of_trace_design :
    form K K = (46764556031250 / 230351 : ℂ) := by
  have eleven := casimir_mem_vacuum_below_twelve vir grades gradeOne iP primaryRange
    b hs hi translate weightThree pairing virAdj adjP finite nondegenerate design 11
    (by decide) (by decide)
  have grade := (casimirResidualTwelve_primary_of_trace_design vir grades gradeOne iP primaryRange
    b hs dim hi translate weightThree pairing virAdj adjP finite nondegenerate design).1
  have orthogonal := (casimirTwelve_vacuumProjection vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP).2
  have trace := zeroModeTrace_eq_card_mul_of_primary_scalar vir grades gradeOne iP hi primaryRange
    b hs pairing translate virAdj grade (by decide) orthogonal (-392718750 / 83156711)
    (casimirResidualTwelve_pair_on_primaries grades iP primaryRange b hs pairing adjP
      vir gradeOne dim translate weightThree virAdj eleven)
  have defect := weightTwelve_trace_sub_vacuum vir grades gradeOne iP primaryRange
    b hs dim hi translate weightThree pairing virAdj adjP grade (Submodule.zero_mem (W 12))
    (by simpa only [sub_zero] using orthogonal)
  rw [map_zero, sub_zero, trace, dim] at defect
  linear_combination defect

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP hi
  finite nondegenerate design in
/-- The residual survives as a nonzero primary under the conformal
11-design hypotheses. -/
theorem casimirResidualTwelve_ne_zero_of_trace_design : K ≠ 0 := by
  intro zero
  have square := casimirResidualTwelve_square_of_trace_design grades iP primaryRange b hs
    pairing adjP vir gradeOne dim translate weightThree virAdj hi finite nondegenerate design
  simp only [zero, form.map_zero₂] at square
  norm_num at square

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP hi
  finite nondegenerate b hs in
/-- Under the graded hypotheses, a conformal 12-design would induce a
conformal 11-design and force the nonzero residual square to vanish. -/
theorem gradeThree_not_conformal_twelve_design :
    ¬ Nonempty (GradeThreeConformalTraceDesign G ω 12) := by
  rintro ⟨designTwelve⟩
  let designEleven : GradeThreeConformalTraceDesign G ω 11 :=
    { projection := designTwelve.projection
      map_grade := designTwelve.map_grade
      vacuum_image := designTwelve.vacuum_image
      fix_vacuum := designTwelve.fix_vacuum
      idempotent := designTwelve.idempotent
      commute_positive := designTwelve.commute_positive
      trace_eq := fun hv h0 h11 => designTwelve.trace_eq hv h0 (by omega) }
  obtain ⟨grade, _, highest⟩ := casimirResidualTwelve_primary_of_trace_design vir grades
    gradeOne iP primaryRange b hs dim hi translate weightThree pairing virAdj adjP
    finite nondegenerate designEleven
  have wall : ∀ w ∈ W 12, form w (designTwelve.projection K) = 0 := by
    change W 12 ≤ LinearMap.ker (form.flip (designTwelve.projection K))
    apply Submodule.span_le.mpr
    rintro _ ⟨rs, positive, level, rfl⟩
    cases rs with
    | nil => norm_num at level
    | cons r rs =>
      have hr := positive r (List.mem_cons_self)
      have kill : μ (r + 1) ω (designTwelve.projection K) = 0 :=
        (designTwelve.commute_positive r hr K).trans (by rw [highest r hr, map_zero])
      change form (μ (1 - r) ω (descendant F ω F.vacuum rs))
        (designTwelve.projection K) = 0
      rw [virAdj r, kill, map_zero]
  have projectionZero : designTwelve.projection K = 0 := by
    let v : W 12 := ⟨designTwelve.projection K, designTwelve.vacuum_image grade⟩
    have zero : v = 0 :=
      (vacuumLevel_twelve_nondegenerate vir grades virAdj).2 v (fun w => wall w w.property)
    exact congrArg Subtype.val zero
  have traceZero : G.zeroModeTrace 12 K = 0 := by
    rw [G.zeroModeTrace_eq grade, designTwelve.trace_eq grade (by decide) (by decide),
      ← G.zeroModeTrace_eq (designTwelve.map_grade grade), projectionZero, map_zero]
  have orthogonal := (casimirTwelve_vacuumProjection vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP).2
  have defect := weightTwelve_trace_sub_vacuum vir grades gradeOne iP primaryRange b hs dim
    hi translate weightThree pairing virAdj adjP grade (Submodule.zero_mem (W 12))
    (by simpa only [sub_zero] using orthogonal)
  rw [traceZero, map_zero, sub_self, zero_eq_neg] at defect
  rw [casimirResidualTwelve_square_of_trace_design grades iP primaryRange b hs pairing adjP
    vir gradeOne dim translate weightThree virAdj hi finite nondegenerate designEleven] at defect
  norm_num at defect

#print axioms sixth_moment_on_primaries
#print axioms casimirResidualTwelve_pair_on_primaries
#print axioms casimirResidualTwelve_square_of_trace_design
#print axioms casimirResidualTwelve_ne_zero_of_trace_design
#print axioms gradeThree_not_conformal_twelve_design

run_cmd do
  for name in [``sixth_moment_on_primaries, ``casimirResidualTwelve_pair_on_primaries,
      ``casimirResidualTwelve_square_of_trace_design, ``casimirResidualTwelve_ne_zero_of_trace_design,
      ``gradeThree_not_conformal_twelve_design] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48CasimirSixthGram
