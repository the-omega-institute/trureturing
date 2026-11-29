/- GID: D5/S3/VertexAlgebra/StateField/C48TripleTraceReduction
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Grade-three mixed and weight-four cubic traces, with the weight-twelve Casimir defect. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirTrace
import D5.S3.VertexAlgebra.StateField.C48QuadraticContact

/-! The right-nested Zhu summands are evaluated against the vacuum trace dual.
At weight twelve the trace also detects the residual ordinary Casimir. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48TripleTraceReduction

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary mem_primary_iff splitOfRange)
open C48CasimirTrace
open C48VacuumWard (descendant descendantLevel descendant_vacuum_eq_word positiveWord vacuumWord
  vacuumWord_mem_grade vacuumGram vacuumGram_eq_pairing primaryEigenvalue
  primaryDual words word vacuumWord_trace_grade_three zero_mode_vacuum_coordinate)
open C48PrimaryTripleTrace (tripleWardFactor rightNested_vacuum_ward weightFour_triple_trace
  rightNestedWardFactor rightNested_vacuum_ward_of_weight mixed_triple_pair
  weightFour_weightFour_triple_trace weightFour_zhu_gradeThree oddOuterWardFactor
  odd_outer_vacuum_ward)
open C48PrimaryGradeThree (mode_three_descendant)
open C48MixedPrimaryTrace (translation_mode_of_conformal)
open C48QuadraticContact (trace_vacuum trace_grade_one trace_conformal_vacuum
  trace_conformal_weight_two)
open C48MixedPrimaryCovariance.WardData (grade_two_zero_mode_coordinate)
open StateFieldResidueReconstruction (epsilon integerBinomial)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

private def weight (k : Fin 9) : ℤ := (k.val : ℤ) + 4

private def elevenWords : List (List ℤ) :=
  [[11], [9, 2], [8, 3], [7, 4], [7, 2, 2], [6, 5], [6, 3, 2], [5, 4, 2],
    [5, 3, 3], [5, 2, 2, 2], [4, 4, 3], [4, 3, 2, 2], [3, 3, 3, 2], [3, 2, 2, 2, 2]]

private def elevenDual : List ℚ :=
  [-34565143 / 8253603648, -1206907 / 1547550684, -678817 / 1375600608,
    -159631 / 458533536, -327071 / 4126801824, -159661 / 515850228,
    -27263 / 257925114, -44033 / 515850228, -41603 / 1031700456,
    -19607 / 3095101368, -9789 / 305689024, -6539 / 458533536,
    -13873 / 3095101368, -12859 / 24760810944]

private def basisWords (k : Fin 9) : List (List ℤ) :=
  if h : k.val < 7 then words ⟨k.val, h⟩
  else if k.val = 7 then elevenWords else List.ofFn vacuumWordTwelve

private def primaryRows (k : Fin 9) : List (ℚ × List ℤ) :=
  if h : k.val < 7 then
    let b : Fin 7 := ⟨k.val, h⟩
    List.ofFn fun i : Fin (words b).length => (42987519 * primaryDual b i, word b i)
  else if k.val = 7 then
    (elevenDual.zip elevenWords).map fun (d, rs) => (42987519 * d, rs)
  else List.ofFn fun i : Fin 21 => (-vacuumCoeffTwelve i, vacuumWordTwelve i)

private def diagonalRows (w : ℤ) : List (ℚ × List ℤ) :=
  let sign : ℚ := if w % 2 = 0 then 1 else -1
  [(sign * (1 - w : ℤ) / 96, [w - 3, 3]), (sign * w / 24, [w - 2, 2])]

private def traceRows (k : Fin 9) : List (ℚ × List ℤ) :=
  diagonalRows (weight k) ++ primaryRows k

private theorem basisRows_valid (k : Fin 9) :
    (basisWords k).all (fun rs => decide (rs.sum = weight k) &&
      rs.all (fun r => decide (1 < r))) = true := by
  revert k
  decide +kernel

private theorem traceRows_valid (k : Fin 9) :
    (traceRows k).all (fun row => decide (row.2.sum = weight k) &&
      row.2.all (fun r => decide (0 < r))) = true := by
  revert k
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
-- Check the rational dual against every Gram column through level twelve.
private theorem primaryRows_certificate (k : Fin 9) :
    ∀ j : Fin (basisWords k).length,
      ((primaryRows k).map (fun (d, rs) => d * (vacuumGram rs ((basisWords k).get j) : ℚ))).sum =
        42987519 * (primaryEigenvalue ((basisWords k).get j) : ℚ) := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
-- Check the enumeration of ordered words against the bounded compositions.
private theorem orderedWords_covered (k : Fin 9) :
    (C48VacuumWard.vacuumCompositions 6 (weight k).toNat).all
      (fun rs => !decide (rs.Pairwise (· ≥ ·)) || (basisWords k).contains rs) = true := by
  fin_cases k <;> decide +kernel

private def insertionBlock (i j : Fin 5) : Fin 9 := ⟨8 - i.val - j.val, by omega⟩

private theorem insertionWeight (i j : Fin 5) :
    weight (insertionBlock i j) = 12 - (i.val : ℤ) - (j.val : ℤ) := by
  have hi := i.isLt
  have hj := j.isLt
  change ((8 - i.val - j.val : ℕ) : ℤ) + 4 = _
  omega

private def insertionScalar (i j : Fin 5) : ℚ :=
  ((traceRows (insertionBlock i j)).map (fun (d, rs) =>
    d * (tripleWardFactor ((i.val : ℤ) - 1) ((j.val : ℤ) - 1) rs : ℚ))).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Evaluate the rational Ward factors on all twenty-five Zhu summands.
private theorem scalar_certificate :
    (∑ j : Fin 5, ∑ i : Fin 5,
      ((4 : ℕ).choose i.val : ℚ) * ((4 : ℕ).choose j.val : ℚ) * insertionScalar i j) =
      14341475563 / 997880532 := by
  decide +kernel

private def mixedTraceRows (levelLoss : ℕ) : List (ℚ × List ℤ) :=
  if levelLoss = 8 then [(-42987520 / 16, [3])]
  else traceRows ⟨7 - levelLoss, by omega⟩

private theorem mixedWeight (loss : ℕ) (h : loss < 8) :
    weight ⟨7 - loss, by omega⟩ = 11 - (loss : ℤ) := by
  change (↑(7 - loss : ℕ) : ℤ) + 4 = 11 - (loss : ℤ)
  omega

private theorem mixedTraceRows_valid (levelLoss : ℕ) (h : levelLoss ≤ 8) :
    (mixedTraceRows levelLoss).all (fun row => decide (row.2.sum = 11 - (levelLoss : ℤ)) &&
      row.2.all (fun r => decide (0 < r))) = true := by
  by_cases top : levelLoss = 8
  · subst levelLoss
    decide
  · rw [mixedTraceRows, ite_eq_right top, ← mixedWeight levelLoss (by omega)]
    exact traceRows_valid _

private def mixedInsertionScalar (i j : Fin 5) : ℚ :=
  ((mixedTraceRows (i.val + j.val)).map (fun (d, rs) =>
    d * (rightNestedWardFactor 3 ((i.val : ℤ) - 1) ((j.val : ℤ) - 1) rs : ℚ))).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Reduce the exact rational sum over all 25 Zhu summands in the kernel.
private theorem mixed_scalar_certificate :
    (∑ j : Fin 5, ∑ i : Fin 5,
      ((4 : ℕ).choose i.val : ℚ) * ((4 : ℕ).choose j.val : ℚ) * mixedInsertionScalar i j) = 59 := by
  decide +kernel

private def oddTripleWeight (i j : ℕ) : ℤ := 10 - (i : ℤ) - (j : ℤ)

private def oddTripleBlock (i : Fin 5) (j : Fin 3) : Fin 9 := ⟨6 - i.val - j.val, by omega⟩

private theorem oddTripleBlock_weight (i : Fin 5) (j : Fin 3) :
    weight (oddTripleBlock i j) = oddTripleWeight i j := by
  change ((6 - i.val - j.val : ℕ) : ℤ) + 4 = 10 - (i.val : ℤ) - (j.val : ℤ)
  omega

private def lowerTraceRows (n : ℕ) (w : ℤ) : List (ℚ × List ℤ) :=
  if n = 1 then []
  else if w = 0 then [(1, [])]
  else if n = 0 ∨ w = 1 then []
  else if w = 2 then [(1 / 12, [2])]
  else [((if w % 2 = 0 then 1 else -1) / 24, [w - 2, 2])]

private theorem lowerTraceRows_valid (n : ℕ) (w : ℤ) (hw : 0 ≤ w) :
    (lowerTraceRows n w).all (fun row => decide (row.2.sum = w) &&
      row.2.all (fun r => decide (0 < r))) = true := by
  unfold lowerTraceRows
  split_ifs <;> simp_all <;> omega

private def oddTripleScalar (rows : List (ℚ × List ℤ)) (i j : ℕ) : ℚ :=
  (rows.map (fun (d, rs) => d * (oddOuterWardFactor ((j : ℤ) - 1) ((i : ℤ) - 1) rs : ℚ))).sum

private def oddTorusCoefficient (m j : ℕ) : ℚ :=
  ((Ring.choose (2 + (m + 1 : ℕ) : ℤ) j : ℤ) : ℚ) -
    ((Ring.choose (2 - (m + 1 : ℕ) : ℤ) j : ℤ) : ℚ)

private def oddTorusScalar (i : Fin 5) : ℚ :=
  (∑ j : Fin 3, ((2 : ℕ).choose j.val : ℚ) * oddTripleScalar (traceRows (oddTripleBlock i j)) i j) -
    ∑ m ∈ Finset.range 3, ∑ d ∈ Finset.range (3 / (m + 1)), ∑ j ∈ Finset.range (3 + (7 - i.val)),
      oddTorusCoefficient m j *
        oddTripleScalar (lowerTraceRows (3 - (d + 1) * (m + 1)) (oddTripleWeight i (j + 1)))
          i (j + 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Reduce the finite Zhu and torus sums over rational coefficients in the kernel.
private theorem odd_scalar_certificate :
    (∑ i : Fin 5, ((4 : ℕ).choose i.val : ℚ) * oddTorusScalar i) = 1429 / 6 := by
  decide +kernel

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField
local notation "W" => descendantLevel F ω F.vacuum

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)
    (translate : F.translation = modesOfStateField F.stateField 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
      form x (modesOfStateField F.stateField (r + 1) ω y))

include vir in
private theorem vacuumWords_span (k : Fin 9) :
    W (weight k) = Submodule.span ℂ
      (Set.range fun j : Fin (basisWords k).length => vacuumWord F ω ((basisWords k).get j)) := by
  have valid (j : Fin (basisWords k).length) := List.all_eq_true.mp (basisRows_valid k) _
    (List.get_mem (basisWords k) j)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at valid
  apply C48VacuumWard.descendantLevel_eq_span_word_family vir
    (fun j => (basisWords k).get j) (fun j => (valid j).2) (fun j => (valid j).1)
  intro rs pos ordered total
  have bound : (weight k).toNat ≤ 6 * 2 := by unfold weight; omega
  have mem := C48VacuumWard.mem_vacuumCompositions_of_sum 6 rs pos (by omega)
  rw [total] at mem
  have row := List.all_eq_true.mp (orderedWords_covered k) _ mem
  simp only [ordered, decide_true, Bool.not_true, Bool.false_or, List.contains_iff_mem] at row
  exact List.get_of_mem row

private def wardRead (rows : List (ℚ × List ℤ)) : V →ₗ[ℂ] ℂ :=
  (rows.map fun (d, rs) => (d : ℂ) • (form F.vacuum).comp (positiveWord F ω rs)).sum

private theorem wardRead_apply (rows : List (ℚ × List ℤ)) (x : V) :
    wardRead (F := F) (ω := ω) (form := form) rows x =
      (rows.map (fun (d, rs) => (d : ℂ) * form F.vacuum (positiveWord F ω rs x))).sum := by
  let ev : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ := LinearMap.applyₗ x
  change ev _ = _
  rw [show ev (wardRead rows) = _ from map_list_sum ev _]
  simp only [List.map_map]
  rfl

private theorem diagonalRows_apply (w : ℤ) (x : V) :
    wardRead (F := F) (ω := ω) (form := form) (diagonalRows w) x =
      epsilon w * (-(w - 1 : ℤ) : ℂ) * form F.vacuum (μ 4 ω (μ (w - 2) ω x)) / 96 +
      epsilon w * (w : ℂ) * form F.vacuum (μ 3 ω (μ (w - 1) ω x)) / 24 := by
  have eps : epsilon w = (if w % 2 = 0 then 1 else -1 : ℂ) := by
    simp [epsilon, neg_one_zpow_eq_ite, Int.even_iff]
  simp only [wardRead_apply, diagonalRows, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, positiveWord, LinearMap.comp_apply, LinearMap.id_apply,
    show w - 3 + 1 = w - 2 by omega, show w - 2 + 1 = w - 1 by omega, eps]
  split_ifs <;> push_cast <;> ring

include vir grades gradeOne hi primaryRange translate virAdj in
private theorem traceRows_on_vacuum [FiniteDimensional ℂ P]
    (dim : Module.finrank ℂ P = 42987519)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    (k : Fin 9) {x : V} (hx : x ∈ W (weight k)) :
    G.zeroModeTrace (weight k) x = wardRead (F := F) (ω := ω) (form := form) (traceRows k) x := by
  rw [vacuumWords_span vir] at hx
  change x ∈ _ at hx
  suffices span : Submodule.span ℂ
      (Set.range fun j : Fin (basisWords k).length => vacuumWord F ω ((basisWords k).get j)) ≤
      LinearMap.ker (G.zeroModeTrace (weight k) - wardRead (traceRows k)) by
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using span hx
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  let rs := (basisWords k).get j
  have row := List.all_eq_true.mp (basisRows_valid k) _ (List.get_mem (basisWords k) j)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at row
  change rs.sum = weight k ∧ (∀ r ∈ rs, 1 < r) at row
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have hvac : F.vacuum ∈ G.grade 0 := grades.vacuum_span ▸ Submodule.mem_span_singleton_self _
  have mem := vacuumWord_mem_grade G homega hvac rs
  have hw : 4 ≤ rs.sum := by rw [row.1]; unfold weight; omega
  let split := (splitOfRange vir grades iP hi primaryRange).val
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have highest (p : P) (r : ℤ) (hr : 0 < r) : μ (r + 1) ω (iP p) = 0 := by
    obtain ⟨y, hy, hval⟩ := Submodule.mem_map.mp (primaryRange ▸ LinearMap.mem_range_self iP p)
    rw [← hval]
    exact (mem_primary_iff vir grades gradeOne y).mp hy r hr
  have adj (r : ℤ) (y : V) :
      form F.vacuum (μ (1 - r) ω y) = form (μ (r + 1) ω F.vacuum) y := by
    rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq y]
  have primaryEval := congrArg (fun z : ℚ => (z : ℂ)) (primaryRows_certificate k j)
  push_cast at primaryEval
  have primaryRead :
      wardRead (F := F) (ω := ω) (form := form) (primaryRows k) (vacuumWord F ω rs) =
        42987519 * (primaryEigenvalue rs : ℂ) := by
    rw [wardRead_apply]
    simp_rw [vacuumGram_eq_pairing grades.vacuum_norm adj vir _ _ row.2]
    simpa only [List.map_map, Function.comp_def, Rat.cast_mul, Rat.cast_intCast, rs]
      using primaryEval
  change G.zeroModeTrace (weight k) (vacuumWord F ω rs) = _
  rw [← row.1, G.zeroModeTrace_eq mem,
    vacuumWord_trace_grade_three iP split coords vir translate highest weightThree rs row.2 mem, dim,
    zero_mode_vacuum_coordinate iP split coords (fun p => highest p 3 (by decide)) homega mem hw
      gradeOne grades.vacuum_span translate vir (form F.vacuum) grades.vacuum_norm,
    ← diagonalRows_apply, row.1]
  simp only [wardRead, traceRows, List.map_append, List.sum_append, LinearMap.add_apply] at primaryRead ⊢
  rw [primaryRead]
  rfl

include vir grades hi primaryRange translate in
private theorem traceRowThree_on_vacuum [FiniteDimensional ℂ P] [FiniteDimensional ℂ (G.grade 3)]
    (dim : Module.finrank ℂ P = 42987519)
    (weightThree : ∀ p : P, μ 1 ω (iP p) = (3 : ℂ) • iP p)
    {x : V} (hx : x ∈ W 3) :
    G.zeroModeTrace 3 x =
      wardRead (F := F) (ω := ω) (form := form) (mixedTraceRows 8) x := by
  let d := μ (-2) ω F.vacuum
  have span : W 3 = Submodule.span ℂ (Set.range fun _ : Fin 1 => d) := by
    change W 3 = Submodule.span ℂ (Set.range fun _ : Fin 1 => vacuumWord F ω [3])
    apply C48VacuumWard.descendantLevel_eq_span_word_family vir (fun _ : Fin 1 => [3])
    · simp
    · intro _
      decide
    · intro rs pos _ total
      have mem := C48VacuumWard.mem_vacuumCompositions_of_sum 1 rs pos
        (by rw [total]; decide)
      rw [total] at mem
      change rs ∈ C48VacuumWard.vacuumCompositions 1 3 at mem
      have singleton : C48VacuumWard.vacuumCompositions 1 3 = [[3]] := by decide
      rw [singleton, List.mem_singleton] at mem
      exact ⟨0, mem.symm⟩
  rw [span] at hx
  suffices hspan : Submodule.span ℂ (Set.range fun _ : Fin 1 => d) ≤
      LinearMap.ker (G.zeroModeTrace 3 - wardRead (mixedTraceRows 8)) by
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hspan hx
  apply Submodule.span_le.mpr
  rintro _ ⟨_, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  have hd : d ∈ G.grade 3 := (C48PrimaryGradeThree.vacuumDescendant grades).property
  let split := (splitOfRange vir grades iP hi primaryRange).val
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have rank : Module.finrank ℂ (G.grade 3) = 42987520 := by
    rw [← split.finrank_eq, Module.finrank_prod, dim, Module.finrank_self]
  have translated : d = F.translation ω := by
    simpa [d, modesOfStateField, Module.End.one_apply] using SkewSymmetry.creation_coeff F ω 1
  have vacWeight : μ 1 ω d = (3 : ℂ) • d := by
    have h := vir 0 (-3) F.vacuum
    have zero : μ 1 ω F.vacuum = 0 := F.creativity ω 1 (by decide)
    simpa [d, C48VacuumWard.central, zero] using h
  have block : G.modeBlock hd 3 3 = (-6 : ℂ) • LinearMap.id := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change μ 2 d y = (-6 : ℂ) • (y : V)
    have hy : (y : V) = iP (split.symm y).1 + (split.symm y).2 • d := by
      have h := coords (split.symm y)
      change (split (split.symm y) : V) = _ at h
      rwa [LinearEquiv.apply_symm_apply] at h
    rw [translated, translation_mode_of_conformal translate, show (2 : ℤ) - 1 = 1 by decide]
    rw [hy, map_add, map_smul, weightThree, vacWeight]
    module
  rw [G.zeroModeTrace_eq hd, block, map_smul, LinearMap.trace_id, rank, wardRead_apply]
  norm_num [mixedTraceRows, positiveWord, d, mode_three_descendant vir, grades.vacuum_norm,
    smul_eq_mul]

variable (design : GradeThreeConformalTraceDesign G ω 11)

include grades design in
private theorem projected_word_read {h : ℤ} {x : V} (hx : x ∈ G.grade h)
    (rs : List ℤ) (positive : ∀ r ∈ rs, 0 < r) (total : rs.sum = h) :
    form F.vacuum (positiveWord F ω rs (design.projection x)) =
      form F.vacuum (positiveWord F ω rs x) := by
  induction rs generalizing h x with
  | nil =>
    have hz : (0 : ℤ) = h := by simpa using total
    subst h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (grades.vacuum_span ▸ hx)
    rw [← hc, map_smul, design.fix_vacuum]
  | cons r rs ih =>
    have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
    simp only [positiveWord, LinearMap.comp_apply]
    rw [design.commute_positive r (positive r (by simp))]
    have mem : μ (r + 1) ω x ∈ G.grade (h - r) := by
      simpa only [show 2 + h - (r + 1) - 1 = h - r by omega] using G.mode_mem homega hx (r + 1)
    exact ih mem (fun t ht => positive t (List.mem_cons_of_mem _ ht)) (by
      rw [List.sum_cons] at total
      omega)

include virAdj in
private theorem vacuumWord_pair (rs : List ℤ) (x : V) :
    form (vacuumWord F ω rs) x = form F.vacuum (positiveWord F ω rs x) := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih => rw [vacuumWord, virAdj, ih, positiveWord, LinearMap.comp_apply]

include grades virAdj design in
private theorem projection_orthogonal {h : ℤ} {x : V} (hx : x ∈ G.grade h) :
    ∀ v ∈ W h, form v (x - design.projection x) = 0 := by
  change W h ≤ LinearMap.ker (form.flip (x - design.projection x))
  apply Submodule.span_le.mpr
  rintro _ ⟨rs, pos, total, rfl⟩
  change form (descendant F ω F.vacuum rs) (x - design.projection x) = 0
  rw [descendant_vacuum_eq_word, map_sub, vacuumWord_pair virAdj, vacuumWord_pair virAdj,
    projected_word_read grades design hx rs pos total, sub_self]

include grades design in
private theorem traceRows_project (k : Fin 9) {x : V} (hx : x ∈ G.grade (weight k)) :
    wardRead (F := F) (ω := ω) (form := form) (traceRows k) (design.projection x) =
      wardRead (F := F) (ω := ω) (form := form) (traceRows k) x := by
  simp only [wardRead_apply]
  congr 1
  apply List.map_congr_left
  rintro ⟨d, rs⟩ hrow
  have row := List.all_eq_true.mp (traceRows_valid k) _ hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at row
  rw [projected_word_read grades design hx rs row.2 row.1]

variable (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (dim : Fintype.card ι = 42987519)
    (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (modesOfStateField F.stateField j (iP p) x) y =
        -form x (modesOfStateField F.stateField (4 - j) (iP p) y))

local notation "K₁₂" => casimirResidualTwelve F ω b hs iP

include vir grades gradeOne hi primaryRange translate virAdj design dim weightThree pairing adjP in
private theorem traceRows_with_defect (k : Fin 9) {x : V} (hx : x ∈ G.grade (weight k)) :
    G.zeroModeTrace (weight k) x =
      wardRead (F := F) (ω := ω) (form := form) (traceRows k) x -
        if k = 8 then form K₁₂ x else 0 := by
  let _ := b.finiteDimensional_of_finite
  have fd : Module.finrank ℂ P = 42987519 := (Module.finrank_eq_card_basis b).trans dim
  have project := traceRows_on_vacuum vir grades gradeOne iP hi primaryRange
    translate virAdj fd weightThree k (design.vacuum_image hx)
  rw [traceRows_project grades design k hx] at project
  rw [← project]
  by_cases top : k = 8
  · subst k
    rw [ite_eq_left rfl]
    have defect := weightTwelve_trace_sub_vacuum vir grades gradeOne iP hi primaryRange b hs dim
      translate weightThree pairing virAdj adjP hx (design.vacuum_image hx)
      (projection_orthogonal grades virAdj design hx)
    exact eq_sub_of_add_eq (by
      change G.zeroModeTrace 12 x + form K₁₂ x = G.zeroModeTrace 12 (design.projection x)
      linear_combination defect)
  · rw [ite_eq_right top, sub_zero, G.zeroModeTrace_eq hx, G.zeroModeTrace_eq (design.map_grade hx),
      design.trace_eq hx (by unfold weight; omega) (by
        have hval : k.val ≠ 8 := fun h => top (Fin.ext h)
        have := k.isLt
        unfold weight
        omega)]

include vir grades gradeOne hi primaryRange translate virAdj design dim weightThree pairing adjP in
/-- The grade-three trace of the ordered triple of weight-four primary zero
modes equals the exact vacuum contribution minus the weight-twelve Casimir
matrix element. The design degree eleven controls the lower insertions. -/
theorem weightFour_triple_trace_eq [FiniteDimensional ℂ (G.grade 3)]
    {e f g : V} (he : e ∈ G.grade 4) (hf : f ∈ G.grade 4) (hg : g ∈ G.grade 4)
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (j : ℤ) (x y : V), form (μ j e x) y = form x (μ (6 - j) e y))
    (weightF : μ 1 ω f = (4 : ℂ) • f) (highestF : ∀ r > (0 : ℤ), μ (r + 1) ω f = 0)
    (adjF : ∀ (j : ℤ) (x y : V), form (μ j f x) y = form x (μ (6 - j) f y))
    (highestG : ∀ r > (0 : ℤ), μ (r + 1) ω g = 0) :
    LinearMap.trace ℂ (G.grade 3) ((G.modeBlock he 3 3).comp (G.modeProduct hf hg 3 3)) =
      (14341475563 / 997880532 : ℂ) * form (μ 3 e f) g - form g (μ 7 f (μ 7 e K₁₂)) := by
  let x (i j : Fin 5) := μ ((i.val : ℤ) - 1) e (μ ((j.val : ℤ) - 1) f g)
  let C := form (μ 3 e f) g
  have grade (i j : Fin 5) : x i j ∈ G.grade (weight (insertionBlock i j)) := by
    rw [insertionWeight]
    have inner := G.mode_mem hf hg ((j.val : ℤ) - 1)
    simpa only [x, show (4 : ℤ) + (4 + 4 - ((j.val : ℤ) - 1) - 1) -
      ((i.val : ℤ) - 1) - 1 = 12 - (i.val : ℤ) - (j.val : ℤ) by omega] using
      G.mode_mem he inner ((i.val : ℤ) - 1)
  have read (i j : Fin 5) :
      wardRead (F := F) (ω := ω) (form := form) (traceRows (insertionBlock i j)) (x i j) =
        (insertionScalar i j : ℂ) * C := by
    rw [wardRead_apply, insertionScalar, Rat.cast_list_sum, ← List.sum_map_mul_right]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨d, rs⟩ hrow
    have row := List.all_eq_true.mp (traceRows_valid (insertionBlock i j)) _ hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at row
    have total : rs.sum + ((i.val : ℤ) - 1) + ((j.val : ℤ) - 1) = 10 := by
      rw [row.1, insertionWeight]
      ring
    have hq : -1 ≤ (j.val : ℤ) - 1 := by omega
    change (d : ℂ) * form F.vacuum (positiveWord F ω rs (x i j)) =
      ((d * (tripleWardFactor ((i.val : ℤ) - 1) ((j.val : ℤ) - 1) rs : ℚ) : ℚ) : ℂ) * C
    rw [show x i j = _ from rfl, rightNested_vacuum_ward translate virAdj weightE highestE
      weightF highestF highestG adjE adjF grades.symmetric rs row.2 _ _ hq total]
    push_cast
    ring
  have trace (i j : Fin 5) :
      G.zeroModeTrace (12 - (i.val : ℤ) - (j.val : ℤ)) (x i j) =
        (insertionScalar i j : ℂ) * C - if i = 0 ∧ j = 0 then form K₁₂ (x i j) else 0 := by
    rw [← insertionWeight, traceRows_with_defect vir grades gradeOne iP hi primaryRange
      translate virAdj design b hs dim weightThree pairing adjP _ (grade i j), read]
    have top : insertionBlock i j = 8 ↔ i = 0 ∧ j = 0 := by
      constructor
      · intro hh
        have hw := insertionWeight i j
        rw [hh] at hw
        change (12 : ℤ) = _ at hw
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · rintro ⟨rfl, rfl⟩
        decide
    simp only [top]
  have weighted (i j : Fin 5) : ((4 : ℕ).choose i.val : ℂ) * ((4 : ℕ).choose j.val : ℂ) *
      G.zeroModeTrace (12 - (i.val : ℤ) - (j.val : ℤ)) (x i j) =
      (((4 : ℕ).choose i.val : ℂ) * ((4 : ℕ).choose j.val : ℂ) * (insertionScalar i j : ℂ)) * C -
        if i = 0 ∧ j = 0 then form K₁₂ (x 0 0) else 0 := by
    rw [trace, mul_sub, ← mul_assoc]
    split_ifs with hij
    · obtain ⟨rfl, rfl⟩ := hij
      norm_num
    · rw [mul_zero]
  rw [weightFour_triple_trace G he hf hg grades gradeOne translate weightE highestE adjE
    weightF highestF adjF, ← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin 5, ∑ i : Fin 5, ((4 : ℕ).choose i.val : ℂ) *
    ((4 : ℕ).choose j.val : ℂ) * G.zeroModeTrace (12 - (i.val : ℤ) - (j.val : ℤ)) (x i j)) = _
  simp_rw [weighted, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have scalar : (∑ j : Fin 5, ∑ i : Fin 5,
      ((4 : ℕ).choose i.val : ℂ) * ((4 : ℕ).choose j.val : ℂ) * (insertionScalar i j : ℂ)) =
      (14341475563 / 997880532 : ℂ) := by
    have cast := congrArg (fun a : ℚ => (a : ℂ)) scalar_certificate
    push_cast at cast
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] using cast
  have defect : (∑ j : Fin 5, ∑ i : Fin 5,
      if i = 0 ∧ j = 0 then form K₁₂ (x 0 0) else 0) = form g (μ 7 f (μ 7 e K₁₂)) := by
    simp only [and_comm, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_const_zero]
    change form K₁₂ (μ (-1) e (μ (-1) f g)) = _
    rw [grades.symmetric.eq K₁₂, adjE, adjF]
    rfl
  rw [scalar, defect]

include vir grades gradeOne hi primaryRange translate virAdj design weightThree in
private theorem mixedTraceRows_trace [FiniteDimensional ℂ P] [FiniteDimensional ℂ (G.grade 3)]
    (dim : Module.finrank ℂ P = 42987519) (loss : ℕ) (hloss : loss ≤ 8)
    {x : V} (hx : x ∈ G.grade (11 - (loss : ℤ))) :
    G.zeroModeTrace (11 - (loss : ℤ)) x =
      wardRead (F := F) (ω := ω) (form := form) (mixedTraceRows loss) x := by
  have project : G.zeroModeTrace (11 - (loss : ℤ)) x =
      G.zeroModeTrace (11 - (loss : ℤ)) (design.projection x) := by
    rw [G.zeroModeTrace_eq hx, G.zeroModeTrace_eq (design.map_grade hx),
      design.trace_eq hx (by omega) (by omega)]
  rw [project]
  have image := design.vacuum_image hx
  have read : G.zeroModeTrace (11 - (loss : ℤ)) (design.projection x) =
      wardRead (F := F) (ω := ω) (form := form) (mixedTraceRows loss) (design.projection x) := by
    by_cases top : loss = 8
    · subst loss
      exact traceRowThree_on_vacuum vir grades iP hi primaryRange translate dim weightThree image
    · have hw := mixedWeight loss (by omega)
      rw [mixedTraceRows, ite_eq_right top, ← hw]
      exact traceRows_on_vacuum vir grades gradeOne iP hi primaryRange
        translate virAdj dim weightThree _ (hw.symm ▸ image)
  rw [read]
  simp only [wardRead_apply]
  congr 1
  apply List.map_congr_left
  rintro ⟨d, rs⟩ hrow
  have row := List.all_eq_true.mp (mixedTraceRows_valid loss hloss) _ hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at row
  rw [projected_word_read grades design hx rs row.2 row.1]

include vir grades gradeOne hi primaryRange translate virAdj design weightThree in
/-- The actual ordered `(4,4,3)` zero-mode trace on grade three. The highest
Zhu summand has weight eleven, so the conformal design evaluates every term. -/
theorem mixed_triple_trace_gradeThree [FiniteDimensional ℂ P] [FiniteDimensional ℂ (G.grade 3)]
    (dim : Module.finrank ℂ P = 42987519)
    {e f a : V} (he : e ∈ G.grade 4) (hf : f ∈ G.grade 4) (ha : a ∈ G.grade 3)
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (j : ℤ) (x y : V), form (μ j e x) y = form x (μ (6 - j) e y))
    (weightF : μ 1 ω f = (4 : ℂ) • f) (highestF : ∀ r > (0 : ℤ), μ (r + 1) ω f = 0)
    (adjF : ∀ (j : ℤ) (x y : V), form (μ j f x) y = form x (μ (6 - j) f y))
    (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    (adjA : ∀ (j : ℤ) (x y : V), form (μ j a x) y = -form x (μ (4 - j) a y)) :
    LinearMap.trace ℂ (G.grade 3) ((G.modeBlock he 3 3).comp (G.modeProduct hf ha 3 3)) =
      59 * form (μ 2 a e) f := by
  let x (i j : Fin 5) := μ ((i.val : ℤ) - 1) e (μ ((j.val : ℤ) - 1) f a)
  let C := form (μ 2 a e) f
  have grade (i j : Fin 5) : x i j ∈ G.grade (11 - (↑(i.val + j.val) : ℤ)) := by
    have inner := G.mode_mem hf ha ((j.val : ℤ) - 1)
    simpa only [x, show (4 : ℤ) + (4 + 3 - ((j.val : ℤ) - 1) - 1) -
      ((i.val : ℤ) - 1) - 1 = 11 - (↑(i.val + j.val) : ℤ) by omega] using
      G.mode_mem he inner ((i.val : ℤ) - 1)
  have trace (i j : Fin 5) :
      G.zeroModeTrace (11 - (i.val : ℤ) - (j.val : ℤ)) (x i j) =
        (mixedInsertionScalar i j : ℂ) * C := by
    have loss : i.val + j.val ≤ 8 := by omega
    rw [show (11 : ℤ) - (i.val : ℤ) - (j.val : ℤ) = 11 - (↑(i.val + j.val) : ℤ) by omega,
      mixedTraceRows_trace vir grades gradeOne iP hi primaryRange translate virAdj design
        weightThree dim _ loss (grade i j), wardRead_apply, mixedInsertionScalar,
      Rat.cast_list_sum, ← List.sum_map_mul_right]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨d, rs⟩ hrow
    have row := List.all_eq_true.mp (mixedTraceRows_valid _ loss) _ hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at row
    have total : rs.sum + ((i.val : ℤ) - 1) + ((j.val : ℤ) - 1) = 6 + 3 := by
      rw [row.1]
      omega
    have hq : -1 ≤ (j.val : ℤ) - 1 := by omega
    change (d : ℂ) * form F.vacuum (positiveWord F ω rs (x i j)) =
      ((d * (rightNestedWardFactor 3 ((i.val : ℤ) - 1) ((j.val : ℤ) - 1) rs : ℚ) : ℚ) : ℂ) * C
    rw [show x i j = _ from rfl, rightNested_vacuum_ward_of_weight translate virAdj
      weightE highestE weightF highestF highestA adjE grades.symmetric (Or.inl rfl) rs row.2
      _ _ hq total, show (3 : ℤ) - 1 = 2 by decide,
      mixed_triple_pair translate virAdj grades.symmetric highestE adjA]
    push_cast
    change _ = _ * form (μ 2 a e) f
    ring
  rw [weightFour_weightFour_triple_trace G he hf ha grades gradeOne translate weightE highestE adjE
    weightF highestF adjF, ← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin 5, ∑ i : Fin 5, ((4 : ℕ).choose i.val : ℂ) *
    ((4 : ℕ).choose j.val : ℂ) * G.zeroModeTrace (11 - (i.val : ℤ) - (j.val : ℤ)) (x i j)) = _
  simp_rw [trace, ← mul_assoc, ← Finset.sum_mul]
  have scalar := congrArg (fun u : ℚ => (u : ℂ)) mixed_scalar_certificate
  push_cast at scalar
  rw [scalar]

local notation "split₃" => Subtype.val (splitOfRange vir grades iP hi primaryRange)
local notation "d₃" => μ (-2) ω F.vacuum

include vir grades gradeOne hi primaryRange virAdj in
private theorem gradeThree_vacuum_coordinate (z : P × ℂ) :
    form (split₃ z : V) d₃ = z.2 * 96 := by
  have ortho : form (iP z.1) d₃ = 0 := by
    obtain ⟨y, hy, hval⟩ := Submodule.mem_map.mp
      (primaryRange ▸ LinearMap.mem_range_self iP z.1)
    have highest := (mem_primary_iff vir grades gradeOne y).mp hy 3 (by decide)
    rw [grades.symmetric.eq, ← hval]
    change form (μ (1 - 3) ω F.vacuum) (y : V) = 0
    rw [virAdj, highest, map_zero]
  have norm : form d₃ d₃ = 96 := by
    change form (μ (1 - 3) ω F.vacuum) d₃ = 96
    rw [virAdj, show (3 : ℤ) + 1 = 4 by decide, mode_three_descendant vir, map_smul,
      grades.vacuum_norm, smul_eq_mul, mul_one]
  rw [(splitOfRange vir grades iP hi primaryRange).property, form.map_add₂,
    form.map_smul₂, ortho, norm, zero_add, smul_eq_mul]

include vir grades gradeOne hi primaryRange translate virAdj in
private theorem even_zeroMode_block {v : V} (hv : v ∈ G.grade 4)
    (weightV : μ 1 ω v = (4 : ℂ) • v) (highestV : ∀ r > (0 : ℤ), μ (r + 1) ω v = 0)
    (adjV : ∀ x y : V, form (μ 3 v x) y = form x (μ 3 v y)) (z : P × ℂ) :
    (split₃).symm (G.modeBlock hv 3 3 (split₃ z)) = (projectedZeroModeAt split₃ hv z.1, 0) := by
  have comm := C48MixedPrimaryTrace.primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω v = F.translation v by rw [translate]) (h := 4)
    (by simpa using weightV) highestV
  have kill : μ 3 v d₃ = 0 := by
    simpa only [show (-3 : ℤ) + 1 = -2 by decide] using
      C48EvenPrimaryTrace.kills_vacuum_descendant (F := F) (ω := ω) (a := v)
        (fun m j => comm m j F.vacuum) (-3) 3 (by decide) (by decide)
  let T := (split₃).symm.conj (G.modeBlock hv 3 3)
  have eval (x : P × ℂ) : (split₃ (T x) : V) = μ 3 v (iP x.1) := by
    change (split₃ ((split₃).symm (G.modeBlock hv 3 3 (split₃ x))) : V) = _
    rw [(split₃).apply_symm_apply]
    change μ 3 v (split₃ x : V) = _
    rw [(splitOfRange vir grades iP hi primaryRange).property, map_add, map_smul, kill,
      smul_zero, add_zero]
  change T z = _
  apply Prod.ext
  · change (T z).1 = (T (z.1, 0)).1
    exact congrArg Prod.fst ((split₃).injective (Subtype.ext ((eval z).trans (eval (z.1, 0)).symm)))
  · have pair := adjV (iP z.1) d₃
    rw [kill, map_zero, ← eval z, gradeThree_vacuum_coordinate vir grades gradeOne iP hi
      primaryRange virAdj] at pair
    exact (mul_eq_zero.mp pair).resolve_right (by norm_num)

private theorem trace_gradeThree_blocks [FiniteDimensional ℂ P] [FiniteDimensional ℂ (G.grade 3)]
    (E : (P × ℂ) ≃ₗ[ℂ] G.grade 3) (T : Module.End ℂ (G.grade 3)) (A : Module.End ℂ P)
    (pp : ∀ p : P, (E.symm (T (E (p, 0)))).1 = A p) :
    LinearMap.trace ℂ (G.grade 3) T = LinearMap.trace ℂ P A + (E.symm (T (E (0, 1)))).2 := by
  let C := E.symm.conj T
  have primaryBlock :
      (LinearMap.fst ℂ P ℂ).comp (C.comp (LinearMap.inl ℂ P ℂ)) = A :=
    LinearMap.ext pp
  have vacuumBlock :
      (LinearMap.snd ℂ P ℂ).comp (C.comp (LinearMap.inr ℂ P ℂ)) =
        (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (C (0, 1)).2 := by
    apply LinearMap.ext
    intro c
    change (C (0, c)).2 = c • (C (0, 1)).2
    calc
      (C (0, c)).2 = (C (c • (0, 1))).2 := by simp
      _ = _ := by rw [map_smul]; rfl
  change _ = _ + (C (0, 1)).2
  rw [← LinearMap.trace_conj' T E.symm, C48MixedPrimaryTrace.trace_prod_diagonal,
    primaryBlock, vacuumBlock, LinearMap.trace_smulRight, LinearMap.id_apply]

include vir grades gradeOne hi primaryRange translate virAdj design weightThree in
/-- The same mixed trace on the primary summand. Both even modes preserve
that summand and annihilate the grade-three vacuum descendant. -/
theorem mixed_triple_trace_primary [FiniteDimensional ℂ P] [FiniteDimensional ℂ (G.grade 3)]
    (dim : Module.finrank ℂ P = 42987519)
    {e f a : V} (he : e ∈ G.grade 4) (hf : f ∈ G.grade 4) (ha : a ∈ G.grade 3)
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (j : ℤ) (x y : V), form (μ j e x) y = form x (μ (6 - j) e y))
    (weightF : μ 1 ω f = (4 : ℂ) • f) (highestF : ∀ r > (0 : ℤ), μ (r + 1) ω f = 0)
    (adjF : ∀ (j : ℤ) (x y : V), form (μ j f x) y = form x (μ (6 - j) f y))
    (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    (adjA : ∀ (j : ℤ) (x y : V), form (μ j a x) y = -form x (μ (4 - j) a y)) :
    let split := (splitOfRange vir grades iP hi primaryRange).val
    LinearMap.trace ℂ P ((projectedZeroModeAt split he).comp
      ((projectedZeroModeAt split hf).comp (projectedZeroModeAt split ha))) =
      59 * form (μ 2 a e) f := by
  let full := (G.modeBlock he 3 3).comp (G.modeProduct hf ha 3 3)
  let compressed := (projectedZeroModeAt split₃ he).comp
    ((projectedZeroModeAt split₃ hf).comp (projectedZeroModeAt split₃ ha))
  have eval (z : P × ℂ) :
      (split₃).symm (full (split₃ z)) =
        (projectedZeroModeAt split₃ he (projectedZeroModeAt split₃ hf
          ((split₃).symm (G.modeBlock ha 3 3 (split₃ z))).1), 0) := by
    let y := G.modeBlock ha 3 3 (split₃ z)
    let x := G.modeBlock hf 3 3 y
    have left := even_zeroMode_block vir grades gradeOne iP hi primaryRange translate virAdj
      he weightE highestE (adjE 3) ((split₃).symm x)
    have middle := even_zeroMode_block vir grades gradeOne iP hi primaryRange translate virAdj
      hf weightF highestF (adjF 3) ((split₃).symm y)
    simp only [(split₃).apply_symm_apply] at left middle
    change (split₃).symm (G.modeBlock he 3 3 x) = _
    rw [left]
    change (projectedZeroModeAt split₃ he ((split₃).symm (G.modeBlock hf 3 3 y)).1, 0) = _
    rw [middle]
  have pp (p : P) : ((split₃).symm (full (split₃ (p, 0)))).1 = compressed p := by
    have h := congrArg (fun z : P × ℂ => z.1) (eval (p, 0))
    exact h
  have blocks := trace_gradeThree_blocks split₃ full compressed pp
  rw [congrArg Prod.snd (eval (0, 1)), add_zero] at blocks
  change LinearMap.trace ℂ P compressed = _
  rw [← blocks]
  exact mixed_triple_trace_gradeThree vir grades gradeOne iP hi primaryRange translate virAdj
    design weightThree dim he hf ha weightE highestE adjE weightF highestF adjF highestA adjA

include grades gradeOne vir virAdj in
private theorem lowerTraceRows_trace (n : ℕ) (hn : n < 3) {w : ℤ} {x : V}
    (hw : 0 ≤ w) (hx : x ∈ G.grade w) :
    G.zeroModeTraceAt n w x =
      wardRead (F := F) (ω := ω) (form := form) (lowerTraceRows n w) x := by
  interval_cases n <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  · rw [trace_vacuum grades hx hw]
    by_cases h : w = 0 <;> simp [h, lowerTraceRows, wardRead_apply, positiveWord]
  · simp [lowerTraceRows, wardRead_apply, trace_grade_one gradeOne hx]
  · by_cases h0 : w = 0
    · subst w
      rw [trace_conformal_vacuum grades hx]
      simp [lowerTraceRows, wardRead_apply, positiveWord]
    by_cases h1 : w = 1
    · have hz : x = 0 := by simpa [h1, gradeOne] using hx
      simp [h1, hz, lowerTraceRows, wardRead_apply]
    by_cases h2 : w = 2
    · subst w
      rw [trace_conformal_weight_two grades vir hx]
      norm_num [lowerTraceRows, wardRead_apply, positiveWord]
      ring
    rw [G.zeroModeTraceAt_eq _ hx, grade_two_zero_mode_coordinate hx grades gradeOne virAdj,
      neg_one_zpow_eq_ite]
    simp only [Int.even_iff, lowerTraceRows, show (2 : ℕ) ≠ 1 by decide, h0,
      show (2 : ℕ) ≠ 0 by decide, h1, h2, false_or, ite_false, wardRead_apply,
      List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, positiveWord, LinearMap.comp_apply, LinearMap.id_apply,
      show w - 2 + 1 = w - 1 by omega, show (2 : ℤ) + 1 = 3 by decide]
    split_ifs <;> push_cast <;> ring

set_option maxHeartbeats 1500000 in
-- The torus relation combines three nested finite sums of homogeneous traces.
include vir grades gradeOne hi primaryRange translate virAdj design weightThree in
/-- The ordered weight-three, weight-four, weight-three zero-mode trace on
grade three. Zhu removes the inner product of zero modes, and the torus
relation evaluates the resulting two-point traces. -/
theorem odd_outer_triple_trace_gradeThree [FiniteDimensional ℂ P]
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (dim : Module.finrank ℂ P = 42987519)
    {a e b : V} (ha : a ∈ G.grade 3) (he : e ∈ G.grade 4) (hb : b ∈ G.grade 3)
    (weightA : μ 1 ω a = (3 : ℂ) • a) (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    (adjA : ∀ (j : ℤ) (x y : V), form (μ j a x) y = -form x (μ (4 - j) a y))
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (j : ℤ) (x y : V), form (μ j e x) y = form x (μ (6 - j) e y))
    (highestB : ∀ r > (0 : ℤ), μ (r + 1) ω b = 0) :
    LinearMap.trace ℂ (G.grade 3) ((G.modeBlock ha 3 3).comp (G.modeProduct he hb 3 3)) =
      -(1429 / 6 : ℂ) * form a (μ 3 e b) := by
  let inner (i : ℕ) := μ ((i : ℤ) - 1) e b
  let x (i j : ℕ) := μ ((j : ℤ) - 1) a (inner i)
  let C := -form a (μ 3 e b)
  have innerMem (i : Fin 5) : inner i ∈ G.grade (↑(7 - i.val : ℕ) : ℤ) := by
    simpa only [inner, show (4 : ℤ) + 3 - ((i.val : ℤ) - 1) - 1 = ↑(7 - i.val : ℕ) by omega]
      using G.mode_mem he hb ((i.val : ℤ) - 1)
  have mem (i : Fin 5) (j : ℕ) : x i j ∈ G.grade (oddTripleWeight i j) := by
    simpa only [x, show (3 : ℤ) + ↑(7 - i.val : ℕ) - ((j : ℤ) - 1) - 1 =
      oddTripleWeight i j by unfold oddTripleWeight; omega] using
      G.mode_mem ha (innerMem i) ((j : ℤ) - 1)
  have ward (i j : ℕ) (rows : List (ℚ × List ℤ))
      (valid : rows.all (fun row => decide (row.2.sum = oddTripleWeight i j) &&
        row.2.all (fun r => decide (0 < r))) = true) :
      wardRead (F := F) (ω := ω) (form := form) rows (x i j) =
        (oddTripleScalar rows i j : ℂ) * C := by
    rw [wardRead_apply, oddTripleScalar, Rat.cast_list_sum, ← List.sum_map_mul_right]
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨d, rs⟩ hrow
    have row := List.all_eq_true.mp valid _ hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at row
    have total : rs.sum + ((j : ℤ) - 1) + ((i : ℤ) - 1) = 8 := by
      rw [row.1, oddTripleWeight]
      omega
    change (d : ℂ) * form F.vacuum (positiveWord F ω rs (x i j)) =
      ((d * (oddOuterWardFactor ((j : ℤ) - 1) ((i : ℤ) - 1) rs : ℚ) : ℚ) : ℂ) * C
    rw [show x i j = _ from rfl, odd_outer_vacuum_ward translate virAdj weightE highestE
      highestB grades.symmetric weightA highestA adjA rs row.2 _ _ (by omega) total]
    push_cast
    exact (mul_assoc _ _ _).symm
  have upper (i : Fin 5) (j : Fin 3) :
      G.iterateTraceAt ha (innerMem i) j 3 =
        (oddTripleScalar (traceRows (oddTripleBlock i j)) i j : ℂ) * C := by
    change G.zeroModeTrace (3 + ↑(7 - i.val : ℕ) - j.val) (x i j) = _
    have hw : 3 + (↑(7 - i.val : ℕ) : ℤ) - j.val = oddTripleWeight i j := by
      unfold oddTripleWeight
      omega
    have hx : x i j ∈ G.grade (weight (oddTripleBlock i j)) :=
      (oddTripleBlock_weight i j).symm ▸ mem i j
    have project : G.zeroModeTrace (weight (oddTripleBlock i j)) (x i j) =
        G.zeroModeTrace (weight (oddTripleBlock i j)) (design.projection (x i j)) := by
      rw [G.zeroModeTrace_eq hx, G.zeroModeTrace_eq (design.map_grade hx)]
      exact design.trace_eq hx
        (by rw [oddTripleBlock_weight, oddTripleWeight]; omega)
        (by rw [oddTripleBlock_weight, oddTripleWeight]; omega)
    rw [hw, ← oddTripleBlock_weight i j, project,
      traceRows_on_vacuum vir grades gradeOne iP hi primaryRange translate virAdj
        dim weightThree (oddTripleBlock i j) (design.vacuum_image hx),
      traceRows_project grades design _ hx]
    exact ward i j _ (by
      simpa only [oddTripleBlock_weight] using traceRows_valid (oddTripleBlock i j))
  have lower (i : Fin 5) (j n : ℕ) (hj : j < 3 + (7 - i.val)) (hn : n < 3) :
      G.iterateTraceAt ha (innerMem i) (j + 1) n =
        (oddTripleScalar (lowerTraceRows n (oddTripleWeight i (j + 1))) i (j + 1) : ℂ) * C := by
    change G.zeroModeTraceAt n (3 + ↑(7 - i.val : ℕ) - ↑(j + 1 : ℕ)) (x i (j + 1)) = _
    have hw : 3 + (↑(7 - i.val : ℕ) : ℤ) - ↑(j + 1 : ℕ) = oddTripleWeight i (j + 1) := by
      unfold oddTripleWeight
      omega
    have hnonneg : 0 ≤ oddTripleWeight i (j + 1) := by unfold oddTripleWeight; omega
    rw [hw, lowerTraceRows_trace vir grades gradeOne virAdj n hn hnonneg (mem i (j + 1))]
    exact ward i (j + 1) _ (lowerTraceRows_valid _ _ hnonneg)
  have torus (i : Fin 5) :
      LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha (innerMem i) 3 3) =
        (oddTorusScalar i : ℂ) * C := by
    have reduction : LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha (innerMem i) 3 3) =
        G.twoZeroModeTraceRead ha (innerMem i) 3 :=
      (G.twoZeroModeTraceRead_eq (h := 3) (by decide) ha (innerMem i) 3).symm
    rw [reduction]
    unfold Grading.twoZeroModeTraceRead oddTorusScalar
    push_cast
    conv_rhs => rw [sub_mul]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      change ((2 : ℕ).choose j.val : ℂ) * G.iterateTraceAt ha (innerMem i) j 3 = _
      rw [upper i j, mul_assoc]
    · simp_rw [Finset.sum_mul, mul_assoc]
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro d hd
      have hpos : 0 < (d + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
      apply Finset.sum_congr rfl
      intro j hj
      rw [lower i j _ (Finset.mem_range.mp hj) (by omega)]
      simp [oddTorusCoefficient, integerBinomial, Nat.cast_add]
  have block (i : Fin 5) : (G.modeBlock ha 3 3).comp (G.iterateBlock he hb i 3) =
      G.modeProduct ha (innerMem i) 3 3 := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change μ (3 + 3 - 3 - 1) a (μ (4 + 3 - i.val + 3 - 3 - 1) (inner i) y) =
      μ (3 + 3 - 3 - 1) a (μ (↑(7 - i.val : ℕ) + 3 - 3 - 1) (inner i) y)
    rw [show (4 : ℤ) + 3 - i.val = ↑(7 - i.val : ℕ) by omega]
  rw [← weightFour_zhu_gradeThree G he hb grades gradeOne translate weightE highestE adjE,
    ← Fin.sum_univ_eq_sum_range]
  change LinearMap.trace ℂ (G.grade 3)
    ((LinearMap.llcomp ℂ (G.grade 3) (G.grade 3) (G.grade 3) (G.modeBlock ha 3 3))
      (∑ i : Fin 5, ((4 : ℕ).choose i.val : ℂ) • G.iterateBlock he hb i 3)) = _
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.llcomp_apply', block,
    torus, ← mul_assoc, ← Finset.sum_mul]
  have scalar := congrArg (fun u : ℚ => (u : ℂ)) odd_scalar_certificate
  push_cast at scalar
  rw [scalar]
  simp only [C, mul_neg, neg_mul]

include translate in
private theorem odd_zeroMode_on_vacuum {a : V}
    (weightA : μ 1 ω a = (3 : ℂ) • a) (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0) :
    μ 2 a d₃ = (6 : ℂ) • a := by
  have comm := C48MixedPrimaryTrace.primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω a = F.translation a by rw [translate]) (h := 3)
    (by simpa using weightA) highestA (-3) 2 F.vacuum
  norm_num at comm
  rw [show μ 2 a F.vacuum = 0 from F.creativity a 2 (by decide),
    show μ (-1) a F.vacuum = a from F.creation a, map_zero, zero_sub] at comm
  exact neg_injective comm

include vir grades gradeOne hi primaryRange translate virAdj in
private theorem odd_zeroMode_vacuum_coordinate {a : V} (ha : a ∈ G.grade 3)
    (weightA : μ 1 ω a = (3 : ℂ) • a) (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    (adjA : ∀ (j : ℤ) (x y : V), form (μ j a x) y = -form x (μ (4 - j) a y))
    (x : G.grade 3) :
    ((split₃).symm (G.modeBlock ha 3 3 x)).2 = -(1 / 16 : ℂ) * form a x := by
  have pair := gradeThree_vacuum_coordinate vir grades gradeOne iP hi primaryRange virAdj
    ((split₃).symm (G.modeBlock ha 3 3 x))
  rw [(split₃).apply_symm_apply] at pair
  change form (μ 2 a x) d₃ = _ at pair
  rw [adjA 2, show (4 : ℤ) - 2 = 2 by decide, odd_zeroMode_on_vacuum translate weightA highestA,
    map_smul, smul_eq_mul, grades.symmetric.eq (x : V) a] at pair
  linear_combination -(1 / 96 : ℂ) * pair

include vir grades gradeOne hi primaryRange translate virAdj design weightThree in
/-- The ordered weight-three, weight-four, weight-three trace on the primary
summand. The only discarded diagonal term is the two odd transfers through
the vacuum line, with the even mode acting on the primary summand between them. -/
theorem odd_outer_triple_trace_primary [FiniteDimensional ℂ P]
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (dim : Module.finrank ℂ P = 42987519)
    {a e b : V} (ha : a ∈ G.grade 3) (he : e ∈ G.grade 4) (hb : b ∈ G.grade 3)
    (weightA : μ 1 ω a = (3 : ℂ) • a) (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    (adjA : ∀ (j : ℤ) (x y : V), form (μ j a x) y = -form x (μ (4 - j) a y))
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (j : ℤ) (x y : V), form (μ j e x) y = form x (μ (6 - j) e y))
    (weightB : μ 1 ω b = (3 : ℂ) • b) (highestB : ∀ r > (0 : ℤ), μ (r + 1) ω b = 0) :
    LinearMap.trace ℂ P ((projectedZeroModeAt split₃ ha).comp
      ((projectedZeroModeAt split₃ he).comp (projectedZeroModeAt split₃ hb))) =
      -(5707 / 24 : ℂ) * form a (μ 3 e b) := by
  let full := (G.modeBlock ha 3 3).comp (G.modeProduct he hb 3 3)
  let compressed := (projectedZeroModeAt split₃ ha).comp
    ((projectedZeroModeAt split₃ he).comp (projectedZeroModeAt split₃ hb))
  have pp (p : P) : ((split₃).symm (full (split₃ (p, 0)))).1 = compressed p := by
    let y := G.modeBlock hb 3 3 (split₃ (p, 0))
    have middle := even_zeroMode_block vir grades gradeOne iP hi primaryRange translate virAdj
      he weightE highestE (adjE 3) ((split₃).symm y)
    rw [(split₃).apply_symm_apply] at middle
    change ((split₃).symm (G.modeBlock ha 3 3 (G.modeBlock he 3 3 y))).1 = _
    rw [← (split₃).apply_symm_apply (G.modeBlock he 3 3 y), middle]
    rfl
  have vacuum : ((split₃).symm (full (split₃ (0, 1)))).2 =
      -(3 / 8 : ℂ) * form a (μ 3 e b) := by
    change ((split₃).symm (G.modeBlock ha 3 3 (G.modeProduct he hb 3 3 (split₃ (0, 1))))).2 = _
    rw [odd_zeroMode_vacuum_coordinate vir grades gradeOne iP hi primaryRange translate virAdj
      ha weightA highestA adjA]
    change -(1 / 16 : ℂ) * form a (μ 3 e (μ 2 b (split₃ (0, 1) : V))) = _
    rw [(splitOfRange vir grades iP hi primaryRange).property, map_zero, one_smul, zero_add,
      odd_zeroMode_on_vacuum translate weightB highestB, map_smul, map_smul, smul_eq_mul]
    ring
  have trace := odd_outer_triple_trace_gradeThree vir grades gradeOne iP hi primaryRange
    translate virAdj design weightThree dim ha he hb weightA highestA adjA
    weightE highestE adjE highestB
  change LinearMap.trace ℂ (G.grade 3) full = _ at trace
  rw [trace_gradeThree_blocks split₃ full compressed pp, vacuum] at trace
  change LinearMap.trace ℂ P compressed = _
  linear_combination trace

include vir grades gradeOne hi primaryRange virAdj in
private theorem projected_mode_pair {h : ℤ} {v : V} (hv : v ∈ G.grade h) (p q : P) :
    form (iP (projectedZeroModeAt split₃ hv p)) (iP q) = form (μ (h - 1) v (iP p)) (iP q) := by
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have ortho : form d₃ (iP q) = 0 := by
    rw [grades.symmetric.eq d₃]
    simpa only [coords, zero_smul, add_zero, zero_mul] using
      gradeThree_vacuum_coordinate vir grades gradeOne iP hi primaryRange virAdj (q, 0)
  let x := G.modeBlock hv 3 3 (split₃ (p, 0))
  let z := (split₃).symm x
  have split := congrArg Subtype.val ((split₃).apply_symm_apply x)
  change (split₃ z : V) = μ (h + 3 - 3 - 1) v (split₃ (p, 0) : V) at split
  rw [coords z, coords (p, 0), zero_smul, add_zero, add_sub_cancel_right] at split
  change form (iP z.1) (iP q) = _
  rw [← split, form.map_add₂, form.map_smul₂, ortho, smul_zero, add_zero]

include vir grades gradeOne hi primaryRange translate virAdj design weightThree in
/-- Each compressed weight-four primary zero mode lies in the `5707/24`
eigenspace of the odd-mode sandwich operator in bilinear orthonormal coordinates.
The alternating metric contraction exchanges the sandwich entry with the
negative ordered cubic trace. -/
theorem weightFour_projectedZeroMode_sandwich [FiniteDimensional ℂ P]
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (dim : Module.finrank ℂ P = 42987519)
    (basis : Module.Basis ι ℂ P)
    (orth : ∀ i j, form (iP (basis i)) (iP (basis j)) = (1 : Matrix ι ι ℂ) i j)
    (gradeP : ∀ p : P, iP p ∈ G.grade 3)
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (4 - j) (iP p) y))
    (alternating : ∀ p q r : P, form (μ 2 (iP p) (iP q)) (iP r) =
      -form (μ 2 (iP q) (iP p)) (iP r))
    {e : V} (he : e ∈ G.grade 4)
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (j : ℤ) (x y : V), form (μ j e x) y = form x (μ (6 - j) e y)) :
    let B (i : ι) := LinearMap.toMatrix basis basis (projectedZeroModeAt split₃ (gradeP (basis i)))
    let Z := LinearMap.toMatrix basis basis (projectedZeroModeAt split₃ he)
    (∑ r, B r * Z * (B r).transpose) = (5707 / 24 : ℂ) • Z := by
  let B (i : ι) := LinearMap.toMatrix basis basis (projectedZeroModeAt split₃ (gradeP (basis i)))
  let Z := LinearMap.toMatrix basis basis (projectedZeroModeAt split₃ he)
  have highestP (p : P) (r : ℤ) (hr : 0 < r) : μ (r + 1) ω (iP p) = 0 := by
    obtain ⟨y, hy, hval⟩ := Submodule.mem_map.mp (primaryRange ▸ LinearMap.mem_range_self iP p)
    rw [← hval]
    exact (mem_primary_iff vir grades gradeOne y).mp hy r hr
  have coord (p : P) (i : ι) : basis.repr p i = form (iP p) (iP (basis i)) := by
    calc
      basis.repr p i = ∑ j, basis.repr p j * (1 : Matrix ι ι ℂ) j i := by
        simp [Matrix.one_apply, mul_ite]
      _ = form (iP (∑ j, basis.repr p j • basis j)) (iP (basis i)) := by
        rw [map_sum, form.map_sum₂]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, form.map_smul₂, smul_eq_mul, orth]
      _ = _ := by rw [basis.sum_repr]
  have entry {h : ℤ} {v : V} (hv : v ∈ G.grade h) (i j : ι) :
      LinearMap.toMatrix basis basis (projectedZeroModeAt split₃ hv) i j =
        form (μ (h - 1) v (iP (basis j))) (iP (basis i)) := by
    rw [LinearMap.toMatrix_apply, coord, projected_mode_pair vir grades gradeOne iP hi
      primaryRange virAdj]
  have swapInput (a i j : ι) : B a i j = -B j i a := by
    change LinearMap.toMatrix basis basis (projectedZeroModeAt split₃ (gradeP (basis a))) i j = _
    rw [entry, show B j i a = _ from entry (gradeP (basis j)) i a]
    exact alternating (basis a) (basis j) (basis i)
  have swapPair (a i j : ι) : B a i j = -B a j i := by
    change LinearMap.toMatrix basis basis (projectedZeroModeAt split₃ (gradeP (basis a))) i j = _
    rw [entry, show B a j i = _ from entry (gradeP (basis a)) j i]
    change form (μ 2 (iP (basis a)) (iP (basis j))) (iP (basis i)) =
      -form (μ 2 (iP (basis a)) (iP (basis i))) (iP (basis j))
    rw [adjP (basis a) 2, show (4 : ℤ) - 2 = 2 by decide, grades.symmetric.eq (iP (basis j))]
  have swapMode (r i k : ι) : B r i k = -B i r k := by
    rw [swapInput r i k, swapPair k i r, swapInput k r i, neg_neg]
  have contract (i j : ι) :
      (∑ r, B r * Z * (B r).transpose) i j = -Matrix.trace (B i * Z * B j) := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [swapMode r i k, swapMode r j l, swapPair j r l, neg_neg]
    ring
  change (∑ r, B r * Z * (B r).transpose) = (5707 / 24 : ℂ) • Z
  ext i j
  rw [contract, Matrix.smul_apply, smul_eq_mul]
  have trace := odd_outer_triple_trace_primary vir grades gradeOne iP hi primaryRange translate
    virAdj design weightThree dim (gradeP (basis i)) he (gradeP (basis j))
    (weightThree (basis i)) (highestP (basis i)) (adjP (basis i))
    weightE highestE adjE (weightThree (basis j)) (highestP (basis j))
  rw [LinearMap.trace_eq_matrix_trace ℂ basis, LinearMap.toMatrix_comp basis basis basis,
    LinearMap.toMatrix_comp basis basis basis] at trace
  change Matrix.trace (B i * (Z * B j)) = _ at trace
  rw [Matrix.mul_assoc, trace, show Z i j = _ from entry he i j,
    show (4 : ℤ) - 1 = 3 by decide, grades.symmetric.eq (iP (basis i)), neg_mul, neg_neg]

#print axioms weightFour_projectedZeroMode_sandwich

#print axioms odd_outer_triple_trace_primary

#print axioms odd_outer_triple_trace_gradeThree

#print axioms mixed_triple_trace_primary

#print axioms mixed_triple_trace_gradeThree

#print axioms weightFour_triple_trace_eq

end

end D5.S3.VertexAlgebra.StateField.C48TripleTraceReduction
