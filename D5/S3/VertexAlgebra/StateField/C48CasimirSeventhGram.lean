/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirSeventhGram
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Weight-twelve primary self-coupling and the polarized weight-nine product at c=48. -/

import D5.S3.VertexAlgebra.StateField.C48PrimaryExchange

/-! The seventh ordinary Borcherds moment pairs Casimir zero modes of weights
seven through fourteen on external weight-twelve primaries. The conformal
11-design places the Casimirs through weight eleven in the vacuum module.
At weight twelve the vacuum projection is the checked Gram projection.
The higher Casimir decompositions and the weighted evaluations are inputs to
the self-coupling theorem. The sixth ordinary moment then determines the
polarized contraction of the projected weight-nine mode products. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirSeventhGram

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open GradeThreeTraceReduction.Grading (finsum_range)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary)
open C48CasimirTrace (GradeThreeConformalTraceDesign casimir primary_mem_grade_three)
open C48CasimirVacuumProjection (casimirResidualTwelve casimirResidualTwelve_primary_of_trace_design
  translation_mode_of_conformal vacuumProjectionTwelve)
open C48CasimirOrdinaryGram (ordinary_crossing_gram)
open C48CrossingCoefficients (crossingDropWeight)
open C48PrimaryExchange (primaryTwelve)
open C48VacuumWard (borcherds_iterate_zero descendantLevel)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (epsilon integerBinomial)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V} {ω : V} {form : BilinForm ℂ V}

local notation "μ" => modesOfStateField F.stateField

variable (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (virAdj : ∀ (r : ℤ) (x y : V),
    form (modesOfStateField F.stateField (1 - r) ω x) y =
      form x (modesOfStateField F.stateField (r + 1) ω y))

include translate in
private theorem translation_zero_mode_pairs (u x y : V) :
    form (μ 12 (μ 0 ω u) x) y = (-12 : ℂ) * form (μ 11 u x) y ∧
    form (μ 13 (μ 0 ω (μ 0 ω u)) x) y = (156 : ℂ) * form (μ 11 u x) y := by
  have once (v : V) (j : ℤ) : μ j (μ 0 ω v) x = -(j : ℂ) • μ (j - 1) v x := by
    have h := translation_mode_of_conformal (F := F) translate j v x
    simpa only [translate] using h
  constructor
  · rw [once, form.map_smul₂, smul_eq_mul]
    norm_num
  · rw [once, show (13 - 1 : ℤ) = 12 by decide, once, smul_smul, form.map_smul₂,
      smul_eq_mul]
    norm_num

include translate virAdj in
private theorem level_two_zero_mode_pair (u : V) {x y : V}
    (weight : μ 1 ω x = (12 : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) :
    form (μ 13 (μ (-1) ω u) x) y = (24 : ℂ) * form (μ 11 u x) y := by
  let coefficient (i : ℕ) := (-1 : ℂ)^i * integerBinomial (-1) i
  let term (i : ℕ) := coefficient i •
    (μ (-1 - (i : ℤ)) ω (μ (13 + (i : ℤ)) u x) -
      epsilon (-1) • μ (12 - (i : ℤ)) u (μ (i : ℤ) ω x))
  have iterate : μ 13 (μ (-1) ω u) x = ∑ᶠ i : ℕ, term i := by
    simpa only [term, coefficient, show (13 : ℤ) + -1 = 12 by decide] using
      borcherds_iterate_zero ω u x 13 (-1)
  have finite : Function.HasFiniteSupport term := by
    have raw := F.borcherds ω u x 0 13 (-1)
    have support := raw.2.1.sub raw.2.2.1
    change Function.HasFiniteSupport (fun i : ℕ =>
      coefficient i • μ (0 + (-1) - (i : ℤ)) ω (μ (13 + (i : ℤ)) u x) -
      coefficient i • (epsilon (-1) • μ (13 + (-1) - (i : ℤ)) u (μ (0 + (i : ℤ)) ω x)))
      at support
    simpa only [term, smul_sub, zero_add, show (13 : ℤ) + -1 = 12 by decide] using support
  have left_zero (i : ℕ) :
      form (μ (-1 - (i : ℤ)) ω (μ (13 + (i : ℤ)) u x)) y = 0 := by
    rw [show -1 - (i : ℤ) = 1 - (2 + (i : ℤ)) by omega, virAdj (2 + (i : ℤ)),
      hy (2 + (i : ℤ)) (by omega), map_zero]
  have term_pair (i : ℕ) :
      form (term i) y = coefficient i * form (μ (12 - (i : ℤ)) u (μ (i : ℤ) ω x)) y := by
    simp only [term, form.map_smul₂, form.map_sub₂, left_zero, smul_eq_mul,
      show epsilon (-1) = -1 by norm_num [epsilon], neg_one_mul, sub_neg_eq_add, zero_add]
  have tail (i : ℕ) (hi : 2 ≤ i) : (form.flip y) (term i) = 0 := by
    change form (term i) y = 0
    rw [term_pair, show (i : ℤ) = ((i : ℤ) - 1) + 1 by omega,
      hx _ (by omega), map_zero, map_zero, LinearMap.zero_apply, mul_zero]
  have translated_zero : form (F.translation (μ 12 u x)) y = 0 := by
    rw [translate, ← show (1 - 1 : ℤ) = 0 by decide, virAdj 1, hy 1 (by decide), map_zero]
  have move_translation : form (μ 12 u (μ 0 ω x)) y = (12 : ℂ) * form (μ 11 u x) y := by
    have cov := congrArg (fun t : Module.End ℂ V => form (t x) y) (F.covariance u 12)
    change form (F.translation (μ 12 u x) - μ 12 u (F.translation x)) y =
      form ((-((12 : ℤ) : ℂ)) • μ 11 u x) y at cov
    rw [form.map_sub₂, translated_zero, zero_sub, translate, form.map_smul₂, smul_eq_mul,
      neg_mul] at cov
    exact neg_injective cov
  have paired := congrArg (form.flip y) iterate
  rw [map_finsum _ finite, finsum_range tail, Finset.sum_range_succ, Finset.sum_range_one] at paired
  change form (μ 13 (μ (-1) ω u) x) y = form (term 0) y + form (term 1) y at paired
  rw [paired, term_pair, term_pair]
  norm_num [coefficient, integerBinomial, Ring.choose_one_right, weight, move_translation,
    map_smul, smul_eq_mul]
  ring

variable {P : Type*} [AddCommGroup P] [Module ℂ P]
variable {G : Grading F} {s : BilinForm ℂ P} {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
  (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V)
  (primaryRange : iP.range = (primary G ω form).map (G.grade 3).subtype)
  (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (dim : Fintype.card ι = 42987519)
  (hi : Function.Injective iP)
  (weightThree : ∀ a : P, modesOfStateField F.stateField 1 ω (iP a) = (3 : ℂ) • iP a)
  (pairing : ∀ a d : P, form (iP a) (iP d) = s a d)
  (adjP : ∀ (a : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP a) x) y =
      -form x (modesOfStateField F.stateField (4 - j) (iP a) y))
  (finite : ∀ n, 4 ≤ n → n < 12 → FiniteDimensional ℂ (G.grade n))
  (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)
  (design : GradeThreeConformalTraceDesign G ω 11)

local notation "C[" n "]" => casimir F n iP b hs
local notation "R" => casimirResidualTwelve F ω b hs iP
local notation "K" => (-casimirResidualTwelve F ω b hs iP)
local notation "W" => descendantLevel F ω F.vacuum

private theorem casimir_twelve_zero_mode_pair (x y : V) :
    form (μ 11 C[12] x) y =
      form (μ 11 (vacuumProjectionTwelve F ω) x) y + form (μ 11 R x) y := by
  have twelve : C[12] = vacuumProjectionTwelve F ω + R := by
    rw [casimirResidualTwelve, add_sub_cancel]
  rw [twelve, map_add, LinearMap.add_apply, form.map_add₂]

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  finite nondegenerate design in
/-- Given the weight-thirteen and weight-fourteen Casimir decompositions and
the weighted lower and vacuum pairings, the seventh ordinary crossing moment
fixes the self-coupling of `K = -casimirResidualTwelve` against every weight-twelve
primary. In the decomposition, `μ 0 ω` is `L₋₁` and `μ (-1) ω` is `L₋₂`.
The ordinary zero-mode indices of the weight-twelve, weight-thirteen and
weight-fourteen states are 11, 12 and 13, respectively. The vacuum sum uses
the actual Casimirs of weights seven through eleven at indices 6 through 10. -/
theorem casimir_primary_twelve_self_coupling
    (v₁₃ : W 13) (v₁₄ : W 14)
    (thirteen : C[13] = (v₁₃ : V) + (1 / 2 : ℂ) • μ 0 ω R)
    (fourteen : C[14] = (v₁₄ : V) +
      ((1 / 12 : ℂ) • μ (-1) ω R + (1 / 8 : ℂ) • μ 0 ω (μ 0 ω R)))
    (y : primaryTwelve G ω)
    (lowerReadout :
      (∑ k ∈ Finset.Ico 3 9, crossingDropWeight 7 (12 - k) *
        ∑ a, form (μ (14 - (k : ℤ)) (iP (s.dualBasis hs b a)) K)
          (μ (14 - (k : ℤ)) (iP (b a)) (y : V))) =
        (334114116825 / 7559701 : ℂ) * form K y)
    (vacuumReadout :
      form (μ 13 (v₁₄ : V) K) y + 7 * form (μ 12 (v₁₃ : V) K) y +
        21 * form (μ 11 (vacuumProjectionTwelve F ω) K) y +
        (∑ j ∈ Finset.range 5, (Nat.choose 7 (j + 3) : ℂ) *
          form (μ (10 - (j : ℤ)) C[11 - (j : ℤ)] K) y) =
        (-18183069177 / 7559701 : ℂ) * form K y) :
    form (μ 11 K K) y = (631862095296 / 7559701 : ℂ) * form K y := by
  obtain ⟨grade, weight, highest⟩ := casimirResidualTwelve_primary_of_trace_design vir grades
    gradeOne iP primaryRange b hs dim hi translate weightThree pairing virAdj adjP
    finite nondegenerate design
  have kGrade : K ∈ G.grade 12 := (G.grade 12).neg_mem grade
  have kWeight : μ 1 ω K = (12 : ℂ) • K := by rw [map_neg, weight, smul_neg]
  have kHighest (r : ℤ) (hr : 0 < r) : μ (r + 1) ω K = 0 := by
    rw [map_neg, highest r hr, neg_zero]
  have crossing := ordinary_crossing_gram vir grades gradeOne iP primaryRange b hs
    translate weightThree pairing adjP 12 7 (by decide) (by decide) kGrade kHighest (y := (y : V))
  change (∑ k ∈ Finset.Ico 3 9, crossingDropWeight 7 (12 - k) *
      ∑ a, form (μ (14 - (k : ℤ)) (iP (s.dualBasis hs b a)) K)
        (μ (14 - (k : ℤ)) (iP (b a)) (y : V))) =
    -(∑ j ∈ Finset.range 8, (Nat.choose 7 j : ℂ) *
      form (μ (13 - (j : ℤ)) C[14 - (j : ℤ)] K) y) at crossing
  obtain ⟨first, second⟩ := translation_zero_mode_pairs translate R K (y : V) (form := form)
  have levelTwo := level_two_zero_mode_pair translate virAdj R kWeight kHighest y.property.2
  have row₁₃ : form (μ 12 C[13] K) y =
      form (μ 12 (v₁₃ : V) K) y - 6 * form (μ 11 R K) y := by
    rw [thirteen, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, form.map_add₂,
      form.map_smul₂, smul_eq_mul, first]
    ring
  have row₁₄ : form (μ 13 C[14] K) y =
      form (μ 13 (v₁₄ : V) K) y + (43 / 2 : ℂ) * form (μ 11 R K) y := by
    rw [fourteen]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, second, levelTwo]
    ring
  rw [lowerReadout, Finset.sum_range_succ' _ 7, Finset.sum_range_succ' _ 6,
    Finset.sum_range_succ' _ 5] at crossing
  simp only [show ∀ j : ℕ, j + 1 + 1 + 1 = j + 3 by omega,
    show ∀ j : ℕ, (13 : ℤ) - ((j + 3 : ℕ) : ℤ) = 10 - (j : ℤ) by omega,
    show ∀ j : ℕ, (14 : ℤ) - ((j + 3 : ℕ) : ℤ) = 11 - (j : ℤ) by omega] at crossing
  simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero,
    show (Nat.choose 7 1 : ℂ) = 7 by norm_num,
    show (Nat.choose 7 (1 + 1) : ℂ) = 21 by norm_num [Nat.choose],
    show (13 - ((1 + 1 : ℕ) : ℤ) : ℤ) = 11 by decide,
    show (14 - ((1 + 1 : ℕ) : ℤ) : ℤ) = 12 by decide,
    show (13 - 1 : ℤ) = 12 by decide,
    show (14 - 1 : ℤ) = 13 by decide] at crossing
  rw [row₁₄, row₁₃, show form (μ 11 C[12] K) y = _ from
    casimir_twelve_zero_mode_pair iP b hs K (y : V)] at crossing
  have sign : form (μ 11 K K) y = -form (μ 11 R K) y := by
    exact map_neg ((form.flip (y : V)).comp ((μ 11).flip K)) R
  linear_combination sign - 2 * crossing + 2 * vacuumReadout

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  finite nondegenerate design in
/-- The sixth ordinary crossing moment at external weight twelve fixes the
dual-basis contraction of the primary parts of `a₅ K` and `a₅ y`. The
projection is supplied by its primary image and the orthogonality of its
remainder `ε` on grade nine. `lowerReadout` evaluates the weighted grades
three through eight together with the grade-nine descendant product of the
two remainders. `vacuumReadout` evaluates the vacuum part of the sixth
moment. The weight-thirteen and weight-fourteen decompositions and the two
seventh-moment readouts supply the self-coupling used in the weight-twelve row. -/
theorem polarized_weight_nine_mode_contraction
    (v₁₃ : W 13) (v₁₄ : W 14)
    (thirteen : C[13] = (v₁₃ : V) + (1 / 2 : ℂ) • μ 0 ω R)
    (fourteen : C[14] = (v₁₄ : V) +
      ((1 / 12 : ℂ) • μ (-1) ω R + (1 / 8 : ℂ) • μ 0 ω (μ 0 ω R)))
    (y : primaryTwelve G ω)
    (seventhLowerReadout :
      (∑ k ∈ Finset.Ico 3 9, crossingDropWeight 7 (12 - k) *
        ∑ a, form (μ (14 - (k : ℤ)) (iP (s.dualBasis hs b a)) K)
          (μ (14 - (k : ℤ)) (iP (b a)) (y : V))) =
        (334114116825 / 7559701 : ℂ) * form K y)
    (seventhVacuumReadout :
      form (μ 13 (v₁₄ : V) K) y + 7 * form (μ 12 (v₁₃ : V) K) y +
        21 * form (μ 11 (vacuumProjectionTwelve F ω) K) y +
        (∑ j ∈ Finset.range 5, (Nat.choose 7 (j + 3) : ℂ) *
          form (μ (10 - (j : ℤ)) C[11 - (j : ℤ)] K) y) =
        (-18183069177 / 7559701 : ℂ) * form K y)
    (π₉ : V →ₗ[ℂ] V)
    (primaryPart : ∀ v ∈ G.grade 9, π₉ v ∈ G.grade 9 ∧
      ∀ r > (0 : ℤ), μ (r + 1) ω (π₉ v) = 0)
    (orthogonalRemainder : ∀ v ∈ G.grade 9, ∀ q ∈ G.grade 9,
      (∀ r > (0 : ℤ), μ (r + 1) ω q = 0) → form (v - π₉ v) q = 0)
    (lowerReadout :
      let ε (v : V) := v - π₉ v
      (∑ k ∈ Finset.Ico 3 9, crossingDropWeight 6 (12 - k) *
        ∑ a, form (μ (14 - (k : ℤ)) (iP (s.dualBasis hs b a)) K)
          (μ (14 - (k : ℤ)) (iP (b a)) (y : V))) +
      (∑ a, form (ε (μ 5 (iP (s.dualBasis hs b a)) K))
        (ε (μ 5 (iP (b a)) (y : V)))) =
        (852748489261095075 / 16265029328344 : ℂ) * form K y)
    (vacuumReadout :
      form (μ 11 (vacuumProjectionTwelve F ω) K) y +
        (∑ j ∈ Finset.range 6, (Nat.choose 6 (j + 1) : ℂ) *
          form (μ (10 - (j : ℤ)) C[11 - (j : ℤ)] K) y) =
        (-327512902967 / 7559701 : ℂ) * form K y) :
    (∑ a, form (π₉ (μ 5 (iP (s.dualBasis hs b a)) K))
      (π₉ (μ 5 (iP (b a)) (y : V)))) = (160242982097 / 2151544 : ℂ) * form K y := by
  obtain ⟨grade, _, highest⟩ := casimirResidualTwelve_primary_of_trace_design vir grades
    gradeOne iP primaryRange b hs dim hi translate weightThree pairing virAdj adjP
    finite nondegenerate design
  have kGrade : K ∈ G.grade 12 := (G.grade 12).neg_mem grade
  have kHighest (r : ℤ) (hr : 0 < r) : μ (r + 1) ω K = 0 := by
    rw [map_neg, highest r hr, neg_zero]
  have coupling := casimir_primary_twelve_self_coupling translate virAdj vir grades gradeOne iP
    primaryRange b hs dim hi weightThree pairing adjP finite nondegenerate design v₁₃ v₁₄
    thirteen fourteen y seventhLowerReadout seventhVacuumReadout
  have modeFiveGrade (a : P) {x : V} (hx : x ∈ G.grade 12) : μ 5 (iP a) x ∈ G.grade 9 :=
    G.mode_mem (primary_mem_grade_three iP primaryRange a) hx 5
  have splitPair (u v : V) (hu : u ∈ G.grade 9) (hv : v ∈ G.grade 9) :
      form u v = form (π₉ u) (π₉ v) + form (u - π₉ u) (v - π₉ v) := by
    obtain ⟨puGrade, puHighest⟩ := primaryPart u hu
    obtain ⟨pvGrade, pvHighest⟩ := primaryPart v hv
    have left := orthogonalRemainder u hu (π₉ v) pvGrade pvHighest
    have right := orthogonalRemainder v hv (π₉ u) puGrade puHighest
    rw [form.map_sub₂] at left right
    rw [grades.symmetric.eq v (π₉ u), grades.symmetric.eq (π₉ v) (π₉ u)] at right
    simp only [map_sub, LinearMap.sub_apply]
    linear_combination left + right
  have gradeNineRow :
      (∑ a, form (μ 5 (iP (s.dualBasis hs b a)) K) (μ 5 (iP (b a)) (y : V))) =
        (∑ a, form (π₉ (μ 5 (iP (s.dualBasis hs b a)) K))
          (π₉ (μ 5 (iP (b a)) (y : V)))) +
        (∑ a, form (μ 5 (iP (s.dualBasis hs b a)) K - π₉ (μ 5 (iP (s.dualBasis hs b a)) K))
          (μ 5 (iP (b a)) (y : V) - π₉ (μ 5 (iP (b a)) (y : V)))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ =>
      splitPair _ _ (modeFiveGrade _ kGrade) (modeFiveGrade _ y.property.1)
  have crossing := ordinary_crossing_gram vir grades gradeOne iP primaryRange b hs
    translate weightThree pairing adjP 12 6 (by decide) (by decide) kGrade kHighest (y := (y : V))
  change (∑ k ∈ Finset.Ico 3 10, crossingDropWeight 6 (12 - k) *
      ∑ a, form (μ (14 - (k : ℤ)) (iP (s.dualBasis hs b a)) K)
        (μ (14 - (k : ℤ)) (iP (b a)) (y : V))) =
    -(∑ j ∈ Finset.range 7, (Nat.choose 6 j : ℂ) *
      form (μ (11 - (j : ℤ)) C[12 - (j : ℤ)] K) y) at crossing
  rw [Finset.sum_Ico_succ_top (show 3 ≤ 9 by decide), Finset.sum_range_succ' _ 6] at crossing
  simp only [show crossingDropWeight 6 (12 - 9) = 1 by norm_num [crossingDropWeight, Nat.choose],
    show (14 - ((9 : ℕ) : ℤ) : ℤ) = 5 by decide, one_mul, Nat.choose_zero_right,
    Nat.cast_one, Nat.cast_zero, sub_zero,
    show ∀ j : ℕ, (11 : ℤ) - ((j + 1 : ℕ) : ℤ) = 10 - (j : ℤ) by omega,
    show ∀ j : ℕ, (12 : ℤ) - ((j + 1 : ℕ) : ℤ) = 11 - (j : ℤ) by omega] at crossing
  rw [gradeNineRow, show form (μ 11 C[12] K) y = _ from
    casimir_twelve_zero_mode_pair iP b hs K (y : V)] at crossing
  have sign : form (μ 11 K K) y = -form (μ 11 R K) y := by
    exact map_neg ((form.flip (y : V)).comp ((μ 11).flip K)) R
  dsimp only at lowerReadout
  linear_combination crossing - lowerReadout - vacuumReadout - sign + coupling

#print axioms casimir_primary_twelve_self_coupling
#print axioms polarized_weight_nine_mode_contraction

run_cmd do
  for decl in [``casimir_primary_twelve_self_coupling, ``polarized_weight_nine_mode_contraction] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {decl}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48CasimirSeventhGram
