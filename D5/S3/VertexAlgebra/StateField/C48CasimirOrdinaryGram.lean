/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48CasimirOrdinaryGram
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Ordinary Casimir crossing and lower-product Gram identities at central charge 48. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirVacuumProjection
import D5.S3.VertexAlgebra.StateField.C48CrossingCoefficients

/-! The Casimir vacuum pairings through weight eight give the ordinary Gram
identity and detect primaries by lower products. The crossing and Gram proofs
are due to lexa-ms, C48CasimirTrace.lean at
`9799aa3c151cac0b3bf51e28dd852ad643a09bce`. The extension of the vacuum
calculation and paired moments is from the same author at
`7f6ae0509112399e778a4d31e90b106e2aa3162d` and `cca48b01454`. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirOrdinaryGram

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open GradeThreeTraceReduction.Grading (finsum_range)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations mode_two_conformal primary)
open C48CasimirTrace (casimir casimir_mem_grade primary_highest primary_mem_grade_three)
open C48CasimirVacuumProjection (primary_commutator translation_mode_of_conformal
  virasoro_casimir vacuumWord_pair_casimir lowerVacuumWords lowerVacuumWord lower_word_valid
  lower_word_weight descendantLevel_lower_eq_word_span vacuumWord_pair_word
  vacuumLevel_nondegenerate_below_twelve vacuum_mode_mem_descendantLevel
  vacuumProjectionTwelve vacuumCoeffTwelve vacuumWordTwelve word_twelve_valid word_twelve_weight)
open C48VacuumWard (descendantLevel wardFactor vacuumGram vacuumWord
  vacuum_mode_apply primaryEigenvalueAt vacuumWord_zero_mode_on_primary_at)
open BorcherdsPermutations (modesOfStateField)
open C48CrossingCoefficients (crossingDropWeight signed_choose_negative)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
  (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V)
  (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)

private def crossingVacuumWords (j : Fin 12) : List (ℚ × List ℤ) :=
  match j.val with
  | 0 => [(-42987519, [])]
  | 1 => []
  | 2 => [(-42987519 / 8, [2])]
  | 3 => [(-42987519 / 16, [3])]
  | 4 => [(-22642281 / 16, [4]), (-328149, [2, 2])]
  | 5 => [(-7547427 / 8, [5]), (-328149, [3, 2])]
  | 6 => [(-615771, [6]), (-346617 / 2, [4, 2]), (-2625363 / 32, [3, 3]),
      (-52383 / 4, [2, 2, 2])]
  | 7 => [(-1847313 / 4, [7]), (-924255 / 8, [5, 2]), (-1386639 / 16, [4, 3]),
      (-157149 / 8, [3, 2, 2])]
  | 8 => [(-1381327 / 4, [8]), (-453509 / 6, [6, 2]), (-5546231 / 96, [5, 3]),
      (-183057 / 8, [4, 4]), (-249551 / 24, [4, 2, 2]), (-29468 / 3, [3, 3, 2]),
      (-27737 / 72, [2, 2, 2, 2])]
  | 9 => [(-272721, [9]), (-170060 / 3, [7, 2]), (-113389 / 3, [6, 3]),
      (-61019 / 2, [5, 4]), (-41585 / 6, [5, 2, 2]), (-31199 / 3, [4, 3, 2]),
      (-78595 / 48, [3, 3, 3]), (-27737 / 36, [3, 2, 2, 2])]
  | 10 => [(-865093 / 4, [10]), (-2036441 / 48, [8, 2]), (-907043 / 32, [7, 3]),
      (-159643 / 8, [6, 4]), (-36345 / 8, [6, 2, 2]), (-30511 / 3, [5, 5]),
      (-166369 / 24, [5, 3, 2]), (-88073 / 32, [4, 4, 2]), (-41609 / 16, [4, 3, 3]),
      (-19613 / 48, [4, 2, 2, 2]), (-6935 / 12, [3, 3, 2, 2]),
      (-12859 / 1440, [2, 2, 2, 2, 2])]
  | _ => [(-34565143 / 192, [11]), (-1206907 / 36, [9, 2]), (-678817 / 32, [8, 3]),
      (-478893 / 32, [7, 4]), (-327071 / 96, [7, 2, 2]), (-159661 / 12, [6, 5]),
      (-27263 / 6, [6, 3, 2]), (-44033 / 12, [5, 4, 2]), (-41603 / 24, [5, 3, 3]),
      (-19607 / 72, [5, 2, 2, 2]), (-88101 / 64, [4, 4, 3]), (-19617 / 32, [4, 3, 2, 2]),
      (-13873 / 72, [3, 3, 3, 2]), (-12859 / 576, [3, 2, 2, 2, 2])]

private theorem crossing_vacuum_rows (j : Fin 12) (q : Fin (lowerVacuumWords
    j).length) :
    ((crossingVacuumWords j).map (fun term =>
      term.1 * (vacuumGram (lowerVacuumWord j q) term.2 : ℚ))).sum =
        -42987519 * (wardFactor 3 (5 - (j.val : ℤ))
          (lowerVacuumWord j q) : ℚ) := by
  revert j q
  decide +kernel

private theorem crossing_vacuum_word_spec (j : Fin 12) (term : ℚ × List ℤ)
    (hm : term ∈ crossingVacuumWords j) :
    term.2.sum = (j.val : ℤ) ∧ ∀ r ∈ term.2, 1 < r := by
  have checked : ∀ j : Fin 12, ((crossingVacuumWords j).map Prod.snd).all
      (fun rs => decide (rs.sum = (j.val : ℤ)) && rs.all (fun r => decide (1 < r))) =
        true := by decide +kernel
  have h := List.all_eq_true.mp (checked j) _ (List.mem_map_of_mem hm)
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
    fun r hr => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r hr)⟩

private def crossingVacuumProjection (F : StateFieldVertexAlgebra V) (ω : V) (j : Fin 12) : V :=
  ((crossingVacuumWords j).map (fun term => (term.1 : ℂ) • vacuumWord F ω term.2)).sum

variable (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
  (dim : Fintype.card ι = 42987519)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ a : P, modesOfStateField F.stateField 1 ω (iP a) = (3 : ℂ) • iP a)
  (pairing : ∀ a d : P, form (iP a) (iP d) = s a d)
  (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
    form x (modesOfStateField F.stateField (r + 1) ω y))
  (adjP : ∀ (a : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP a) x) y =
      -form x (modesOfStateField F.stateField (4 - j) (iP a) y))

include vir grades gradeOne primaryRange translate weightThree in
private theorem crossing_casimirs_vacuum
    (top : ℕ) (htop : casimir F top iP b hs ∈ descendantLevel F ω F.vacuum top)
    (j : ℕ) (hj : j ≤ top) : casimir F j iP b hs ∈ descendantLevel F ω F.vacuum j := by
  have down (n : ℤ) (hn : 2 ≤ n)
      (mem : casimir F n iP b hs ∈ descendantLevel F ω F.vacuum n) :
      casimir F (n - 1) iP b hs ∈ descendantLevel F ω F.vacuum (n - 1) := by
    have step := vacuum_mode_mem_descendantLevel vir 1 n mem
    rw [virasoro_casimir vir grades gradeOne iP primaryRange b hs translate weightThree
      n 1 (by decide), show n + 2 * 1 - 3 = n - 1 by omega] at step
    have nonzero : ((n - 1 : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (show n - 1 ≠ 0 by omega)
    simpa only [smul_smul, inv_mul_cancel₀ nonzero, one_smul] using Submodule.smul_mem
      (descendantLevel F ω F.vacuum (n - 1)) ((n - 1 : ℤ) : ℂ)⁻¹ step
  have vac0 := casimir_mem_grade iP primaryRange b hs 0
  rw [grades.vacuum_span] at vac0
  have vac0' : casimir F 0 iP b hs ∈ descendantLevel F ω F.vacuum 0 :=
    (Submodule.span_le.mpr (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact Submodule.subset_span ⟨[], by simp, rfl, rfl⟩)) vac0
  have lower (d : ℕ) (hd : d < top) :
      casimir F ((top : ℤ) - (d : ℤ)) iP b hs ∈
        descendantLevel F ω F.vacuum ((top : ℤ) - (d : ℤ)) := by
    induction d with
    | zero => simpa only [Nat.cast_zero, sub_zero] using htop
    | succ d ih =>
      have step := down ((top : ℤ) - (d : ℤ)) (by omega) (ih (by omega))
      rwa [show (top : ℤ) - (d : ℤ) - 1 = (top : ℤ) - (d.succ : ℤ) by omega] at step
  by_cases j0 : j = 0
  · simpa only [j0, Nat.cast_zero] using vac0'
  · have step := lower (top - j) (by omega)
    rwa [show (top : ℤ) - ((top - j : ℕ) : ℤ) = (j : ℤ) by omega] at step

set_option maxHeartbeats 800000 in
-- Comparing a dependent row of the vacuum Gram certificate requires extra elaboration.
include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
private theorem crossing_casimir_projection (j : Fin 12)
    (mem : casimir F j.val iP b hs ∈ descendantLevel F ω F.vacuum j.val) :
    casimir F j.val iP b hs = crossingVacuumProjection F ω j := by
  let W := descendantLevel F ω F.vacuum j.val
  let d := casimir F j.val iP b hs - crossingVacuumProjection F ω j
  have pv : crossingVacuumProjection F ω j ∈ W := by
    apply list_sum_mem
    intro x hx
    obtain ⟨term, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨sum, valid⟩ := crossing_vacuum_word_spec j term hm
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨term.2, fun r hr => lt_trans (by decide) (valid r hr), sum,
        C48VacuumWard.descendant_vacuum_eq_word ω term.2⟩)
  have hd : d ∈ W := Submodule.sub_mem _ mem pv
  let r := j
  have orth : W ≤ LinearMap.ker (form.flip d) := by
    change descendantLevel F ω F.vacuum (r.val : ℤ) ≤ _
    rw [descendantLevel_lower_eq_word_span vir r]
    apply Submodule.span_le.mpr
    rintro v ⟨q, rfl⟩
    apply LinearMap.mem_ker.mpr
    change form (vacuumWord F ω (lowerVacuumWord r q)) d = 0
    have valid : ∀ t ∈ lowerVacuumWord r q, 0 < t :=
      fun t ht => lt_trans (by decide) (lower_word_valid r q t ht)
    have actual := vacuumWord_pair_casimir vir grades gradeOne iP primaryRange b hs translate
      weightThree pairing virAdj adjP (lowerVacuumWord r q) valid
    rw [lower_word_weight r q, dim] at actual
    change form (vacuumWord F ω (lowerVacuumWord r q)) (casimir F j.val iP b hs) =
      -(42987519 : ℂ) * (wardFactor 3 (5 - (j.val : ℤ)) (lowerVacuumWord r q) : ℂ) at actual
    change form (vacuumWord F ω (lowerVacuumWord r q))
      (casimir F j.val iP b hs - crossingVacuumProjection F ω j) = 0
    rw [map_sub, actual, sub_eq_zero]
    unfold crossingVacuumProjection
    rw [map_list_sum, List.map_map]
    have read (term : ℚ × List ℤ) (hm : term ∈ crossingVacuumWords j) :
        form (vacuumWord F ω (lowerVacuumWord r q)) ((term.1 : ℂ) • vacuumWord F ω term.2) =
          ((term.1 * (vacuumGram (lowerVacuumWord r q) term.2 : ℚ) : ℚ) : ℂ) := by
      rw [map_smul, smul_eq_mul, vacuumWord_pair_word vir grades virAdj _ _
        (crossing_vacuum_word_spec j term hm).2, Rat.cast_mul, Rat.cast_intCast]
    have cert := congrArg (fun t : ℚ => (t : ℂ)) (crossing_vacuum_rows j q)
    symm
    calc
      _ = ((crossingVacuumWords j).map (fun term =>
          ((term.1 * (vacuumGram (lowerVacuumWord r q) term.2 : ℚ) : ℚ) : ℂ))).sum :=
        congrArg List.sum (List.map_congr_left read)
      _ = _ := by
        simp only [Rat.cast_list_sum, List.map_map, Rat.cast_neg, Rat.cast_ofNat,
          Rat.cast_mul, Rat.cast_intCast] at cert
        exact cert
  have ndeg := vacuumLevel_nondegenerate_below_twelve vir grades virAdj (j.val : ℤ)
    (by omega) (by have := j.isLt; omega)
  have zero : (⟨d, hd⟩ : W) = 0 := ndeg.2 _ (fun y => LinearMap.mem_ker.mp (orth y.property))
  exact sub_eq_zero.mp (congrArg Subtype.val zero)

include vir translate in
private theorem crossing_vacuum_word_pair (p : ℂ) {x y : V}
    (weight : μ 1 ω x = p • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (rs : List ℤ) (valid : ∀ r ∈ rs, 1 < r) :
    form (μ (rs.sum - 1) (vacuumWord F ω rs) x) y =
      primaryEigenvalueAt p rs * form x y := by
  rw [vacuumWord_zero_mode_on_primary_at vir translate hx weight rs valid,
    form.map_smul₂, smul_eq_mul]

/-- Scalar by which the ordinary weight-`j` vacuum Casimir pairs on
primaries of external weight `p`, for `0 ≤ j ≤ 8`. -/
def crossingVacuumScalar (p : ℂ) (j : Fin 9) : ℂ :=
  ![-42987519, 0, -42987519 * p / 8, 42987519 * p / 8,
    -328149 * p * (16 * p + 239) / 16,
    328149 * p * (4 * p + 27) / 2,
    -57 * p * (3676 * p ^ 2 + 260118 * p + 1129121) / 16,
    171 * p * (1838 * p ^ 2 + 53299 * p + 172125) / 8,
    -p * (55474 * p ^ 3 + 10815462 * p ^ 2 + 187847498 * p + 488105067) / 144] j

/-- The ordinary vacuum Casimir scalars through weight ten. -/
def crossingVacuumScalarThroughTen (p : ℂ) (j : Fin 11) : ℂ :=
  if hj : j.val < 9 then crossingVacuumScalar p ⟨j.val, hj⟩
  else if j.val = 9 then
    p * (55474 * p ^ 3 + 4215204 * p ^ 2 + 51579821 * p + 113162601) / 36
  else
    -p * (12859 * p ^ 4 + 5351150 * p ^ 3 + 234062525 * p ^ 2 +
      2206850590 * p + 4222038426) / 1440

private def crossingVacuumScalarBelowTwelve (p : ℂ) (j : Fin 12) : ℂ :=
  if hj : j.val < 11 then crossingVacuumScalarThroughTen p ⟨j.val, hj⟩
  else p * (12859 * p ^ 4 + 2022710 * p ^ 3 + 60353381 * p ^ 2 +
    463752718 * p + 791602332) / 288

private theorem crossing_vacuum_scalar (p : ℂ) (j : Fin 12) :
    ((crossingVacuumWords j).map (fun (a, rs) =>
      (a : ℂ) * primaryEigenvalueAt p rs)).sum = crossingVacuumScalarBelowTwelve p j := by
  fin_cases j <;>
    norm_num [crossingVacuumWords, crossingVacuumScalarBelowTwelve, crossingVacuumScalarThroughTen,
      crossingVacuumScalar, primaryEigenvalueAt] <;> ring

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
private theorem crossing_vacuum_casimir_pair_of_mem (j : Fin 12)
    (mem : casimir F j.val iP b hs ∈ descendantLevel F ω F.vacuum j.val)
    (p : ℂ) {x y : V} (weight : μ 1 ω x = p • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0) :
    form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
      crossingVacuumScalarBelowTwelve p j * form x y := by
  rw [crossing_casimir_projection vir grades gradeOne iP primaryRange b hs dim translate
    weightThree pairing virAdj adjP j mem, ← crossing_vacuum_scalar, crossingVacuumProjection]
  let eval := (form.flip y).comp ((μ ((j.val : ℤ) - 1)).flip x)
  change eval _ = _
  rw [map_list_sum, List.map_map, ← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term hm
  obtain ⟨sum, valid⟩ := crossing_vacuum_word_spec j term hm
  change form (μ ((j.val : ℤ) - 1) ((term.1 : ℂ) • vacuumWord F ω term.2) x) y = _
  rw [map_smul, LinearMap.smul_apply, form.map_smul₂, ← sum,
    crossing_vacuum_word_pair vir translate p weight hx _ valid]
  exact (mul_assoc _ _ _).symm

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
private theorem crossing_vacuum_casimir_pair_of_eight (j : Fin 9)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8)
    (p : ℂ) {x y : V} (weight : μ 1 ω x = p • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0) :
    form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
      crossingVacuumScalar p j * form x y := by
  have mem := crossing_casimirs_vacuum vir grades gradeOne iP primaryRange b hs translate
    weightThree 8 eight j.val (by have := j.isLt; omega)
  have read := crossing_vacuum_casimir_pair_of_mem vir grades gradeOne iP primaryRange b hs dim
    translate weightThree pairing virAdj adjP ⟨j.val, by have := j.isLt; omega⟩ mem p
    (y := y) weight hx
  simpa only [crossingVacuumScalarBelowTwelve, dite_eq_left (show j.val < 11 by omega),
    crossingVacuumScalarThroughTen, dite_eq_left j.isLt, Fin.eta] using read

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The weight-eight vacuum membership determines all nine ordinary Casimir
matrix elements on highest-weight vectors through its lower Ward descendants. -/
theorem crossing_vacuum_casimir_pair (j : Fin 9)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8)
    (p : ℂ) {x y : V} (weight : μ 1 ω x = p • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) :
    form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
      crossingVacuumScalar p j * form x y :=
  crossing_vacuum_casimir_pair_of_eight vir grades gradeOne iP primaryRange b hs dim
    translate weightThree pairing virAdj adjP j eight p weight hx

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- Weight-ten vacuum membership determines the ordinary Casimir pairings
through weight ten on highest-weight vectors. -/
theorem crossing_vacuum_casimir_pair_through_ten (j : Fin 11)
    (ten : casimir F 10 iP b hs ∈ descendantLevel F ω F.vacuum 10)
    (p : ℂ) {x y : V} (weight : μ 1 ω x = p • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) :
    form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
      crossingVacuumScalarThroughTen p j * form x y := by
  have read := crossing_vacuum_casimir_pair_of_mem vir grades gradeOne iP primaryRange b hs dim
    translate weightThree pairing virAdj adjP ⟨j.val, by omega⟩
    (crossing_casimirs_vacuum vir grades gradeOne iP primaryRange b hs translate
      weightThree 10 ten j.val (by have := j.isLt; omega)) p (y := y) weight hx
  simpa only [crossingVacuumScalarBelowTwelve, dite_eq_left j.isLt, Fin.eta] using read

set_option maxHeartbeats 800000 in
include vir translate in
private theorem crossing_vacuum_projection_twelve_pair_three {x y : V}
    (weight : μ 1 ω x = (3 : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0) :
    form (μ 11 (vacuumProjectionTwelve F ω) x) y =
      (-40843492945609445 / 1330507376 : ℂ) * form x y := by
  have coordinate :
      (∑ i : Fin 21, (vacuumCoeffTwelve i : ℂ) * primaryEigenvalueAt 3 (vacuumWordTwelve i)) =
        (-40843492945609445 / 1330507376 : ℂ) := by
    norm_num [Fin.sum_univ_succ, vacuumCoeffTwelve, vacuumWordTwelve, primaryEigenvalueAt]
  rw [vacuumProjectionTwelve, ← coordinate]
  let eval := (form.flip y).comp ((μ 11).flip x)
  change eval _ = _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change form (μ 11 ((vacuumCoeffTwelve i : ℂ) • vacuumWord F ω (vacuumWordTwelve i)) x) y = _
  rw [map_smul, LinearMap.smul_apply, form.map_smul₂, smul_eq_mul,
    show (11 : ℤ) = (vacuumWordTwelve i).sum - 1 by rw [word_twelve_weight]; decide,
    crossing_vacuum_word_pair vir translate 3 weight hx _ (word_twelve_valid i), mul_assoc]

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- At external weight three, the vacuum projection and the six lower
Casimirs give the vacuum part of the sixth ordinary Borcherds moment. -/
theorem sixth_vacuum_moment_pair_three
    (eleven : casimir F 11 iP b hs ∈ descendantLevel F ω F.vacuum 11)
    {x y : V} (weight : μ 1 ω x = (3 : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) :
    form (μ 11 (vacuumProjectionTwelve F ω) x) y +
      (∑ j ∈ Finset.range 6, (Nat.choose 6 (j + 1) : ℂ) *
        form (μ (10 - (j : ℤ)) (casimir F (11 - (j : ℤ)) iP b hs) x) y) =
      (309562039 / 83156711 : ℂ) * form x y := by
  have row (j : Fin 12) := crossing_vacuum_casimir_pair_of_mem vir grades gradeOne
    iP primaryRange b hs dim translate weightThree pairing virAdj adjP j
    (crossing_casimirs_vacuum vir grades gradeOne iP primaryRange b hs translate
      weightThree 11 eleven j.val (by omega)) 3 (y := y) weight hx
  have r6 := row 6
  have r7 := row 7
  have r8 := row 8
  have r9 := row 9
  have r10 := row 10
  have r11 := row 11
  norm_num [Finset.sum_range_succ, Nat.choose] at r6 r7 r8 r9 r10 r11 ⊢
  rw [r6, r7, r8, r9, r10, r11,
    crossing_vacuum_projection_twelve_pair_three vir translate weight hx]
  norm_num [crossingVacuumScalarBelowTwelve, crossingVacuumScalarThroughTen, crossingVacuumScalar]
  ring

/-- The fourth symmetric crossing coefficient divided by the external pairing. -/
def fourthCrossingScalar (p : ℂ) : ℂ :=
  -p * (27737 * p ^ 3 - 249633 * p ^ 2 + 749611 * p - 750810) / 72

private theorem crossing_vacuum_fourth (p : ℂ) :
    crossingVacuumScalar p 4 + 4 * crossingVacuumScalar p 5 +
      6 * crossingVacuumScalar p 6 + 4 * crossingVacuumScalar p 7 + crossingVacuumScalar p 8 =
      fourthCrossingScalar p := by
  norm_num [crossingVacuumScalar, fourthCrossingScalar]
  ring

/-- The vacuum fourth coordinate is nonzero at every integral external weight
at least four. -/
theorem fourthCrossingScalar_ne_zero (p : ℕ) (hp : 4 ≤ p) :
    fourthCrossingScalar (p : ℂ) ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  have positive : 0 < (27737 * n ^ 3 + 83211 * n ^ 2 + 83923 * n + 28674 : ℕ) := by positivity
  have nonzero : (27737 * (n : ℂ) ^ 3 + 83211 * (n : ℂ) ^ 2 +
      83923 * (n : ℂ) + 28674) ≠ 0 := by
    exact_mod_cast positive.ne'
  rw [show fourthCrossingScalar ((4 + n : ℕ) : ℂ) =
      -((4 + n : ℕ) : ℂ) *
        (27737 * (n : ℂ) ^ 3 + 83211 * (n : ℂ) ^ 2 + 83923 * (n : ℂ) + 28674) / 72 by
    unfold fourthCrossingScalar
    push_cast
    ring]
  have pnonzero : ((4 + n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 4 + n ≠ 0 by omega)
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr pnonzero) nonzero) (by norm_num)

private theorem choose_successive_sum_sq (j : ℕ) :
    ((j + 2).choose 2 : ℂ) + ((j + 1).choose 2 : ℂ) = ((j : ℂ) + 1) ^ 2 := by
  have twice (n : ℕ) : 2 * ((n + 1).choose 2 : ℂ) = ((n : ℂ) + 1) * (n : ℂ) := by
    have h := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right] at h
    exact_mod_cast (show 2 * (n + 1).choose 2 = (n + 1) * n from
      (Nat.mul_comm _ _).trans h.symm)
  have next := twice (j + 1)
  push_cast at next
  linear_combination (next + twice j) / 2

private def orderedProduct (u v x : V) (k : ℤ) : V :=
  μ (k - 1) u (μ (5 - k) v x)

private theorem sum_dual_swap (L : P →ₗ[ℂ] P →ₗ[ℂ] ℂ)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (symm : s.IsSymm) :
    (∑ i, L (s.dualBasis hs b i) (b i)) = ∑ i, L (b i) (s.dualBasis hs b i) := by
  let d := s.dualBasis hs b
  change (∑ i, L (d i) (b i)) = ∑ i, L (b i) (d i)
  have coeff (i j : ι) : b.repr (d i) j = b.repr (d j) i := by
    have repr (i j : ι) : b.repr (d i) j = s (d i) (d j) := by
      have h := BilinForm.dualBasis_repr_apply hs d (d i) j
      rw [show s.dualBasis hs d = b from BilinForm.dualBasis_dualBasis hs symm b] at h
      exact h
    rw [repr, repr, symm.eq (d i)]
  have left (i : ι) : L (d i) (b i) = ∑ j, b.repr (d i) j • L (b j) (b i) := by
    conv_lhs => rw [← b.sum_repr (d i)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have right (i : ι) : L (b i) (d i) = ∑ j, b.repr (d i) j • L (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr (d i)]
    simp only [map_sum, map_smul]
  simp_rw [left, right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [coeff j i]

include vir grades gradeOne primaryRange translate weightThree in
private theorem primary_product_below_three (p : ℕ) (hp : 4 ≤ p)
    {x : V} (xGrade : x ∈ G.grade p)
    (highest : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (a : P) (j : ℤ) (hj : j < 3) : μ ((p : ℤ) + 2 - j) (iP a) x = 0 := by
  let v (k : ℤ) := μ ((p : ℤ) + 2 - k) (iP a) x
  have grade (k : ℤ) : v k ∈ G.grade k := by
    simpa only [v, show 3 + (p : ℤ) - ((p : ℤ) + 2 - k) - 1 = k by omega] using
      G.mode_mem (primary_mem_grade_three iP primaryRange a) xGrade ((p : ℤ) + 2 - k)
  have ward (k m : ℤ) (hm : 0 < m) :
      μ (m + 1) ω (v k) = ((2 * m + k - (p : ℤ) : ℤ) : ℂ) • v (k - m) := by
    have step := primary_commutator
      (translation_mode_of_conformal translate)
      (show μ 0 ω (iP a) = F.translation (iP a) by rw [translate]) (h := 3)
      (weightThree a) (primary_highest vir grades gradeOne iP primaryRange a)
      m ((p : ℤ) + 2 - k) x
    rw [highest m hm, map_zero, sub_zero,
      show (m + 1) * (3 - 1) - ((p : ℤ) + 2 - k) = 2 * m + k - (p : ℤ) by omega,
      show m + ((p : ℤ) + 2 - k) = (p : ℤ) + 2 - (k - m) by omega] at step
    exact step
  have one : v 1 = 0 := by simpa [gradeOne] using grade 1
  have zero : v 0 = 0 := by
    have h := ward 1 1 (by decide)
    simp only [one, map_zero, show (1 - 1 : ℤ) = 0 by decide] at h
    apply (smul_eq_zero.mp h.symm).resolve_left
    exact_mod_cast (show 2 * (1 : ℤ) + 1 - (p : ℤ) ≠ 0 by omega)
  have two : v 2 = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (grades.conformal_span ▸ grade 2)
    have kill := ward 2 2 (by decide)
    rw [show (2 - 2 : ℤ) = 0 by decide, zero, smul_zero, ← hc, map_smul] at kill
    have paired := congrArg (fun u => form u F.vacuum) kill
    change form (c • μ 3 ω ω) F.vacuum = form 0 F.vacuum at paired
    rw [mode_two_conformal vir, form.map_smul₂, form.map_smul₂, smul_eq_mul, smul_eq_mul,
      grades.vacuum_norm, mul_one, form.map_zero₂] at paired
    rw [(mul_eq_zero.mp paired).resolve_right (by norm_num)] at hc
    simpa using hc.symm
  change v j = 0
  by_cases neg : j < 0
  · simpa [G.negative j neg] using grade j
  · interval_cases j <;> assumption

private def ordinaryProductPair (x y : V) (t : ℤ) : P →ₗ[ℂ] P →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun a d => form (orderedProduct (F := F) (iP a) (iP d) x t) y)
    (by intros; simp [orderedProduct]) (by intros; simp [orderedProduct])
    (by intros; simp [orderedProduct]) (by intros; simp [orderedProduct])

-- The odd iterate index gives a sum of the forward and shifted reverse product weights.
include vir grades gradeOne primaryRange translate weightThree in
private theorem ordinary_product_moment (p h : ℕ) (hh : 4 ≤ h) (hp : h ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (highest : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (symm : s.IsSymm) :
    (∑ j ∈ Finset.range (h + 1), (Nat.choose h j : ℂ) *
      form (μ (2 * (h : ℤ) - 1 - (j : ℤ)) (casimir F (2 * (h : ℤ) - (j : ℤ)) iP b hs) x) y) =
    ∑ j ∈ Finset.range (p - h + 1), crossingDropWeight h (j + (h - 3)) *
      ∑ a, ordinaryProductPair (F := F) (form := form) iP x y (6 - (h : ℤ) - (j : ℤ))
        (b a) (s.dualBasis hs b a) := by
  let L := ordinaryProductPair (F := F) (form := form) iP x y
  let r := 2 * (h - 3)
  let A (j : ℕ) : ℂ := ((j + r).choose r : ℂ)
  let B (j : ℕ) : ℂ := ((j + r - 1).choose r : ℂ)
  let N := p - h + 1
  have below (a : P) (j : ℤ) (hj : (p : ℤ) + 3 - (h : ℤ) - j < 3) :
      μ ((h : ℤ) - 1 + j) (iP a) x = 0 := by
    simpa only [show (p : ℤ) + 2 - ((p : ℤ) + 3 - (h : ℤ) - j) = (h : ℤ) - 1 + j by omega] using
      primary_product_below_three vir grades gradeOne iP primaryRange translate weightThree
        p (by omega) xGrade highest a ((p : ℤ) + 3 - (h : ℤ) - j) hj
  have low (j : ℕ) (hj : N ≤ j) (a d : P) :
      L (6 - (h : ℤ) - (j : ℤ)) a d = 0 := by
    have vanish := below d j (by dsimp only [N] at hj; omega)
    simp [L, ordinaryProductPair, orderedProduct, vanish,
      show 5 - (6 - (h : ℤ) - (j : ℤ)) = (h : ℤ) - 1 + j by omega]
  have shifted (j : ℕ) : 5 - (h : ℤ) - (j : ℤ) = 6 - (h : ℤ) - ((j + 1 : ℕ) : ℤ) := by
    push_cast
    omega
  have raw (a d : P) :
      (∑ j ∈ Finset.range (h + 1), (Nat.choose h j : ℂ) *
        form (μ (2 * (h : ℤ) - 1 - (j : ℤ))
          (μ (5 - 2 * (h : ℤ) + (j : ℤ)) (iP a) (iP d)) x) y) =
      ∑ j ∈ Finset.range N, A j * (L (6 - (h : ℤ) - (j : ℤ)) a d + L (5 - (h : ℤ) - (j : ℤ)) d a) := by
    have borcherds := (F.borcherds (iP a) (iP d) x h ((h : ℤ) - 1) (5 - 2 * (h : ℤ))).2.2.2
    change (∑ᶠ j : ℕ, integerBinomial h j •
        μ ((h : ℤ) + ((h : ℤ) - 1) - (j : ℤ))
          (μ (5 - 2 * (h : ℤ) + (j : ℤ)) (iP a) (iP d)) x) =
      ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial (5 - 2 * (h : ℤ)) j) •
        (μ ((h : ℤ) + (5 - 2 * (h : ℤ)) - (j : ℤ)) (iP a)
          (μ ((h : ℤ) - 1 + (j : ℤ)) (iP d) x) -
          epsilon (5 - 2 * (h : ℤ)) •
            μ ((h : ℤ) - 1 + (5 - 2 * (h : ℤ)) - (j : ℤ)) (iP d)
              (μ ((h : ℤ) + (j : ℤ)) (iP a) x)) at borcherds
    have chooseH (j : ℕ) : integerBinomial h j = (Nat.choose h j : ℂ) := by
      rw [integerBinomial, Ring.choose_natCast, Int.cast_natCast]
    have chooseR (j : ℕ) : (-1 : ℂ) ^ j * integerBinomial (5 - 2 * (h : ℤ)) j = A j := by
      rw [show 5 - 2 * (h : ℤ) = -((r + 1 : ℕ) : ℤ) by dsimp [r]; omega]
      exact signed_choose_negative r j
    have sign : epsilon (5 - 2 * (h : ℤ)) = (-1 : ℂ) := by
      rw [epsilon, neg_one_zpow_eq_ite, ite_eq_right]
      rw [Int.even_iff]
      omega
    simp only [chooseH, chooseR, sign, neg_one_smul, sub_neg_eq_add,
      show (h : ℤ) + ((h : ℤ) - 1) = 2 * (h : ℤ) - 1 by omega,
      show (h : ℤ) + (5 - 2 * (h : ℤ)) = 5 - (h : ℤ) by omega,
      show (h : ℤ) - 1 + (5 - 2 * (h : ℤ)) = 4 - (h : ℤ) by omega] at borcherds
    let f (j : ℕ) : V := (Nat.choose h j : ℂ) •
      μ (2 * (h : ℤ) - 1 - (j : ℤ)) (μ (5 - 2 * (h : ℤ) + (j : ℤ)) (iP a) (iP d)) x
    let g (j : ℕ) : V := A j •
      (μ (5 - (h : ℤ) - (j : ℤ)) (iP a) (μ ((h : ℤ) - 1 + (j : ℤ)) (iP d) x) +
        μ (4 - (h : ℤ) - (j : ℤ)) (iP d) (μ ((h : ℤ) + (j : ℤ)) (iP a) x))
    change (∑ᶠ j, f j) = ∑ᶠ j, g j at borcherds
    have fTail (j : ℕ) (hj : h + 1 ≤ j) : f j = 0 := by
      simp [f, Nat.choose_eq_zero_of_lt (show h < j by omega)]
    have gTail (j : ℕ) (hj : N ≤ j) : g j = 0 := by
      dsimp only [N] at hj
      have next : μ ((h : ℤ) + (j : ℤ)) (iP a) x = 0 := by
        rw [show (h : ℤ) + (j : ℤ) = (h : ℤ) - 1 + ((j : ℤ) + 1) by omega]
        exact below a ((j : ℤ) + 1) (by omega)
      dsimp only [g]
      simp only [below d j (by omega), next, map_zero, add_zero, smul_zero]
    rw [finsum_range fTail, finsum_range gTail] at borcherds
    have paired := congrArg (fun v : V => form v y) borcherds
    simpa only [f, g, map_sum, LinearMap.sum_apply, form.map_smul₂, form.map_add₂,
      smul_eq_mul, L, ordinaryProductPair, LinearMap.mk₂_apply, orderedProduct,
      show ∀ j : ℕ, 6 - (h : ℤ) - (j : ℤ) - 1 = 5 - (h : ℤ) - j by intro; omega,
      show ∀ j : ℕ, 5 - (h : ℤ) - (j : ℤ) - 1 = 4 - (h : ℤ) - j by intro; omega,
      show ∀ j : ℕ, 5 - (6 - (h : ℤ) - (j : ℤ)) = (h : ℤ) - 1 + j by intro; omega,
      show ∀ j : ℕ, 5 - (5 - (h : ℤ) - (j : ℤ)) = (h : ℤ) + j by intro; omega] using paired
  let f (j : ℕ) : ℂ := ∑ a, L (6 - (h : ℤ) - (j : ℤ)) (b a) (s.dualBasis hs b a)
  have fN : f N = 0 := Finset.sum_eq_zero fun a _ => low N le_rfl _ _
  have shift :
      (∑ j ∈ Finset.range N, A j * f (j + 1)) = ∑ j ∈ Finset.range N, B j * f j := by
    have sum := Finset.sum_range_succ' (fun j => B j * f j) N
    rw [Finset.sum_range_succ, fN, mul_zero, add_zero] at sum
    have b0 : B 0 = 0 := by
      have hr : r - 1 < r := by dsimp [r]; omega
      simp [B, Nat.choose_eq_zero_of_lt hr]
    rw [b0, zero_mul, add_zero] at sum
    have step (j : ℕ) : B (j + 1) = A j := by
      dsimp only [B, A]
      rw [show j + 1 + r - 1 = j + r by omega]
    simpa only [step] using sum.symm
  change _ = ∑ j ∈ Finset.range N, crossingDropWeight h (j + (h - 3)) * f j
  calc
    _ = ∑ a, ∑ j ∈ Finset.range (h + 1), (Nat.choose h j : ℂ) *
        form (μ (2 * (h : ℤ) - 1 - (j : ℤ))
          (μ (5 - 2 * (h : ℤ) + (j : ℤ)) (iP (b a)) (iP (s.dualBasis hs b a))) x) y := by
      unfold casimir
      simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum,
        show ∀ j : ℕ, 5 - (2 * (h : ℤ) - (j : ℤ)) = 5 - 2 * (h : ℤ) + j by intro; omega]
      exact Finset.sum_comm
    _ = ∑ a, ∑ j ∈ Finset.range N, A j *
        (L (6 - (h : ℤ) - (j : ℤ)) (b a) (s.dualBasis hs b a) +
          L (5 - (h : ℤ) - (j : ℤ)) (s.dualBasis hs b a) (b a)) :=
      Finset.sum_congr rfl fun a _ => raw _ _
    _ = ∑ j ∈ Finset.range N, A j * (f j + f (j + 1)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_dual_swap _ b hs symm, shifted j]
    _ = ∑ j ∈ Finset.range N, crossingDropWeight h (j + (h - 3)) * f j := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [shift, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← add_mul]
      have index : j + (h - 3) + (h - 3) = j + r := by dsimp [r]; omega
      simp only [crossingDropWeight, index, A, B, r]

include vir grades gradeOne primaryRange translate weightThree pairing adjP in
/-- The paired ordinary Borcherds moment at coordinate `h`. The external
test vector is arbitrary and only the input needs to be a primary. -/
theorem ordinary_crossing_gram (p h : ℕ) (hh : 4 ≤ h) (hp : h ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0) :
    (∑ k ∈ Finset.Ico 3 (p - h + 4), crossingDropWeight h (p - k) *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) =
      -(∑ j ∈ Finset.range (h + 1), (Nat.choose h j : ℂ) *
        form (μ (2 * (h : ℤ) - 1 - (j : ℤ)) (casimir F (2 * (h : ℤ) - (j : ℤ)) iP b hs) x) y) := by
  have symm : s.IsSymm := ⟨fun a d => by rw [← pairing, ← pairing, grades.symmetric.eq]⟩
  have raw := ordinary_product_moment vir grades gradeOne iP primaryRange b hs translate
    weightThree p h hh hp xGrade hx symm (y := y)
  have product (j : ℕ) (a : ι) :
      ordinaryProductPair (F := F) (form := form) iP x y (6 - (h : ℤ) - (j : ℤ))
        (b a) (s.dualBasis hs b a) =
        -form (μ ((h : ℤ) - 1 + (j : ℤ)) (iP (s.dualBasis hs b a)) x)
          (μ ((h : ℤ) - 1 + (j : ℤ)) (iP (b a)) y) := by
    change form (μ (6 - (h : ℤ) - (j : ℤ) - 1) (iP (b a))
      (μ (5 - (6 - (h : ℤ) - (j : ℤ))) (iP (s.dualBasis hs b a)) x)) y = _
    rw [adjP, show 5 - (6 - (h : ℤ) - (j : ℤ)) = (h : ℤ) - 1 + j by omega,
      show 4 - (6 - (h : ℤ) - (j : ℤ) - 1) = (h : ℤ) - 1 + j by omega]
  simp_rw [product, Finset.sum_neg_distrib, mul_neg] at raw
  rw [Finset.sum_neg_distrib] at raw
  have lowered := congrArg Neg.neg raw
  rw [neg_neg] at lowered
  rw [Finset.sum_Ico_eq_sum_range, show p - h + 4 - 3 = p - h + 1 by omega]
  rw [← Finset.sum_range_reflect]
  refine Eq.trans ?_ lowered.symm
  apply Finset.sum_congr rfl
  intro j hj
  have bound := Finset.mem_range.mp hj
  have index : ((3 + (p - h + 1 - 1 - j) : ℕ) : ℤ) = (p : ℤ) + 3 - (h : ℤ) - j := by
    omega
  rw [show p - (3 + (p - h + 1 - 1 - j)) = j + (h - 3) by omega, index,
    show (p : ℤ) + 2 - ((p : ℤ) + 3 - (h : ℤ) - (j : ℤ)) = (h : ℤ) - 1 + j by omega]

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The fourth ordinary Gram pairs a highest-weight input in grade `p`
with an arbitrary test vector. -/
theorem all_weight_ordinary_gram_pair (p : ℕ) (hp : 4 ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (weight : μ 1 ω x = (p : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8) :
    (∑ k ∈ Finset.Ico 3 p, ((p : ℂ) - (k : ℂ)) ^ 2 *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) =
      -fourthCrossingScalar (p : ℂ) * form x y := by
  have raw := ordinary_crossing_gram vir grades gradeOne iP primaryRange b hs
    translate weightThree pairing adjP p 4 (by decide) hp xGrade hx (y := y)
  rw [show p - 4 + 4 = p by omega] at raw
  change _ = -(∑ j ∈ Finset.range 5, (Nat.choose 4 j : ℂ) *
    form (μ (7 - (j : ℤ)) (casimir F (8 - (j : ℤ)) iP b hs) x) y) at raw
  have dropWeight (k : ℕ) (hk : k ∈ Finset.Ico 3 p) :
      crossingDropWeight 4 (p - k) = ((p : ℂ) - (k : ℂ)) ^ 2 := by
    have hkp := (Finset.mem_Ico.mp hk).2
    have drop : p - k - 1 + 1 = p - k := by omega
    have castDrop : ((p - k - 1 : ℕ) : ℂ) + 1 = (p : ℂ) - (k : ℂ) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkp.le] using
        congrArg (fun n : ℕ => (n : ℂ)) drop
    simp only [crossingDropWeight]
    change (((p - k + 1).choose 2 : ℂ) + ((p - k + 1 - 1).choose 2 : ℂ)) = _
    rw [show p - k + 1 = p - k - 1 + 2 by omega,
      show p - k - 1 + 2 - 1 = p - k - 1 + 1 by omega, choose_successive_sum_sq, castDrop]
  have vacuum (j : Fin 9) :
      form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
        crossingVacuumScalar (p : ℂ) j * form x y :=
    crossing_vacuum_casimir_pair_of_eight vir grades gradeOne iP primaryRange b hs dim translate
      weightThree pairing virAdj adjP j eight p weight hx
  have read4 := vacuum 4
  have read5 := vacuum 5
  have read6 := vacuum 6
  have read7 := vacuum 7
  have read8 := vacuum 8
  have readout :
      (∑ j ∈ Finset.range 5, (Nat.choose 4 j : ℂ) *
        form (μ (7 - (j : ℤ)) (casimir F (8 - (j : ℤ)) iP b hs) x) y) =
        fourthCrossingScalar (p : ℂ) * form x y := by
    norm_num [Finset.sum_range_succ, Nat.choose] at read4 read5 read6 read7 read8 ⊢
    rw [read4, read5, read6, read7, read8, ← crossing_vacuum_fourth]
    ring
  rw [readout, ← neg_mul] at raw
  refine Eq.trans (Finset.sum_congr rfl ?_) raw
  intro k hk
  rw [dropWeight k hk]

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The all-weight ordinary Gram on external primaries, expressed by the
invariant pairing of the two lowering modes into each intermediate grade. -/
theorem all_weight_ordinary_gram (p : ℕ) (hp : 4 ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (weight : μ 1 ω x = (p : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8) :
    (∑ k ∈ Finset.Ico 3 p, ((p : ℂ) - (k : ℂ)) ^ 2 *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) =
      -fourthCrossingScalar (p : ℂ) * form x y :=
  all_weight_ordinary_gram_pair vir grades gradeOne iP primaryRange b hs dim translate
    weightThree pairing virAdj adjP p hp xGrade weight hx eight

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- A primary of grade `p` orthogonal to all ordinary products of the
weight-three basis with lower grades is zero. -/
theorem all_weight_lower_product_orthogonal_eq_zero
    (p : ℕ) (hp : 4 ≤ p) (H : Submodule ℂ V)
    (grade : H ≤ G.grade p)
    (weight : ∀ x : H, μ 1 ω (x : V) = (p : ℂ) • (x : V))
    (highest : ∀ (x : H) (r : ℤ), 0 < r → μ (r + 1) ω (x : V) = 0)
    (nondegenerate : (form.restrict H).Nondegenerate)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8)
    (y : H) (orthogonal : ∀ k ∈ Finset.Ico 3 p, ∀ (a : ι) (w : G.grade k),
      form (μ ((k : ℤ) + 2 - (p : ℤ)) (iP (b a)) (w : V)) (y : V) = 0) :
    y = 0 := by
  apply nondegenerate.2
  intro x
  change form (x : V) (y : V) = 0
  have gram := all_weight_ordinary_gram vir grades gradeOne iP primaryRange b hs dim translate
    weightThree pairing virAdj adjP p hp (grade x.property) (weight x) (highest x) (highest y) eight
  have term (k : ℕ) (hk : k ∈ Finset.Ico 3 p) (a : ι) :
      form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) (x : V))
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) (y : V)) = 0 := by
    let w := μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) (x : V)
    have mem : w ∈ G.grade k := by
      simpa only [w, show 3 + (p : ℤ) - ((p : ℤ) + 2 - (k : ℤ)) - 1 = k by omega] using
        G.mode_mem (primary_mem_grade_three iP primaryRange (s.dualBasis hs b a))
          (grade x.property) ((p : ℤ) + 2 - (k : ℤ))
    have h := orthogonal k hk a ⟨w, mem⟩
    change form (μ ((k : ℤ) + 2 - (p : ℤ)) (iP (b a)) w) (y : V) = 0 at h
    rw [adjP, show 4 - ((k : ℤ) + 2 - (p : ℤ)) = (p : ℤ) + 2 - (k : ℤ) by omega,
      neg_eq_zero] at h
    exact h
  have zero : (∑ k ∈ Finset.Ico 3 p, ((p : ℂ) - (k : ℂ)) ^ 2 *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) (x : V))
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) (y : V))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.sum_eq_zero (fun a _ => term k hk a), mul_zero]
  rw [zero] at gram
  exact (mul_eq_zero.mp gram.symm).resolve_left
    (neg_ne_zero.mpr (fourthCrossingScalar_ne_zero p hp))

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- Every subspace containing grades zero through three and closed under
all ordinary conformal and primary modes contains the entire space. -/
theorem ordinary_generation_of_low_grades
    [∀ p : ℕ, FiniteDimensional ℂ (G.grade (p : ℤ))]
    (nondegenerate : ∀ p : ℕ, (form.restrict (G.grade (p : ℤ))).Nondegenerate)
    (weight : ∀ p : ℕ, ∀ x : G.grade (p : ℤ), μ 1 ω (x : V) = (p : ℂ) • (x : V))
    (exhaustive : (⨆ p : ℤ, G.grade p) = ⊤)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8)
    (U : Submodule ℂ V)
    (low : ∀ p : ℕ, p ≤ 3 → G.grade (p : ℤ) ≤ U)
    (conformalModes : ∀ (j : ℤ) (x : V), x ∈ U → μ j ω x ∈ U)
    (primaryModes : ∀ (a : P) (j : ℤ) (x : V), x ∈ U → μ j (iP a) x ∈ U) :
    U = ⊤ := by
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have contained (p : ℕ) : G.grade (p : ℤ) ≤ U := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases hp : p ≤ 3
      · exact low p hp
      have hp4 : 4 ≤ p := by omega
      intro v hv
      let W := U.comap (G.grade (p : ℤ)).subtype
      let B := form.restrict (G.grade (p : ℤ))
      have Bsymm : B.IsSymm := ⟨fun x y => grades.symmetric.eq x y⟩
      change (⟨v, hv⟩ : G.grade (p : ℤ)) ∈ W
      rw [← B.orthogonal_orthogonal (nondegenerate p) Bsymm.isRefl W]
      intro u hu
      change form (u : V) v = 0
      have orthogonal (z : V) (hz : z ∈ G.grade (p : ℤ)) (hzU : z ∈ U) :
          form z (u : V) = 0 :=
        hu ⟨z, hz⟩ hzU
      have highest (r : ℤ) (hr : 0 < r) : μ (r + 1) ω (u : V) = 0 := by
        have hmem : μ (r + 1) ω (u : V) ∈ G.grade ((p : ℤ) - r) := by
          simpa only [show 2 + (p : ℤ) - (r + 1) - 1 = (p : ℤ) - r by omega]
            using G.mode_mem homega u.property (r + 1)
        by_cases hneg : (p : ℤ) - r < 0
        · simpa only [G.negative _ hneg, Submodule.mem_bot] using hmem
        let k := ((p : ℤ) - r).toNat
        have hk : (k : ℤ) = (p : ℤ) - r := Int.toNat_of_nonneg (by omega)
        let z : G.grade (k : ℤ) := ⟨μ (r + 1) ω (u : V), by rwa [hk]⟩
        have hz : z = 0 := by
          apply (nondegenerate k).2
          intro w
          change form (w : V) (μ (r + 1) ω (u : V)) = 0
          rw [← virAdj r]
          exact orthogonal _ (by
            simpa only [show 2 + (k : ℤ) - (1 - r) - 1 = p by omega]
              using G.mode_mem homega w.property (1 - r))
            (conformalModes _ _ (ih k (by omega) w.property))
        exact congrArg Subtype.val hz
      have lowers (k : ℕ) (hk : k ∈ Finset.Ico 3 p) (a : P) :
          μ ((p : ℤ) + 2 - (k : ℤ)) (iP a) (u : V) = 0 := by
        have hkp := (Finset.mem_Ico.mp hk).2
        have ha := primary_mem_grade_three iP primaryRange a
        let z : G.grade (k : ℤ) :=
          ⟨_, by
            simpa only [show 3 + (p : ℤ) - ((p : ℤ) + 2 - (k : ℤ)) - 1 = k by omega]
              using G.mode_mem ha u.property ((p : ℤ) + 2 - (k : ℤ))⟩
        have hz : z = 0 := by
          apply (nondegenerate k).2
          intro w
          change form (w : V) (μ ((p : ℤ) + 2 - (k : ℤ)) (iP a) (u : V)) = 0
          have raised := orthogonal (μ ((k : ℤ) + 2 - (p : ℤ)) (iP a) (w : V)) (by
            simpa only [show 3 + (k : ℤ) - ((k : ℤ) + 2 - (p : ℤ)) - 1 = p by omega]
              using G.mode_mem ha w.property ((k : ℤ) + 2 - (p : ℤ)))
            (primaryModes a _ _ (ih k hkp w.property))
          rwa [adjP, show 4 - ((k : ℤ) + 2 - (p : ℤ)) = (p : ℤ) + 2 - (k : ℤ) by omega,
            neg_eq_zero] at raised
        exact congrArg Subtype.val hz
      have gram := all_weight_ordinary_gram_pair vir grades gradeOne iP primaryRange b hs dim
        translate weightThree pairing virAdj adjP p hp4 u.property (weight p u) highest eight
        (y := v)
      have zero : (∑ k ∈ Finset.Ico 3 p, ((p : ℂ) - (k : ℂ)) ^ 2 *
          ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) (u : V))
            (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) v)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.sum_eq_zero (fun a _ => by rw [lowers k hk, form.map_zero₂]), mul_zero]
      rw [zero] at gram
      exact (mul_eq_zero.mp gram.symm).resolve_left
        (neg_ne_zero.mpr (fourthCrossingScalar_ne_zero p hp4))
  apply top_unique
  rw [← exhaustive]
  apply iSup_le
  intro p
  by_cases hp : p < 0
  · rw [G.negative _ hp]
    exact bot_le
  · simpa only [Int.toNat_of_nonneg (le_of_not_gt hp)] using contained p.toNat

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The vacuum, conformal state and grade-three primaries generate under
all ordinary conformal and primary modes. -/
theorem ordinary_generation_of_vacuum_conformal_primaries
    [∀ p : ℕ, FiniteDimensional ℂ (G.grade (p : ℤ))]
    (nondegenerate : ∀ p : ℕ, (form.restrict (G.grade (p : ℤ))).Nondegenerate)
    (weight : ∀ p : ℕ, ∀ x : G.grade (p : ℤ), μ 1 ω (x : V) = (p : ℂ) • (x : V))
    (exhaustive : (⨆ p : ℤ, G.grade p) = ⊤)
    (eight : casimir F 8 iP b hs ∈ descendantLevel F ω F.vacuum 8)
    (U : Submodule ℂ V)
    (vacuum_mem : F.vacuum ∈ U) (conformal_mem : ω ∈ U)
    (primary_le : LinearMap.range iP ≤ U)
    (conformalModes : ∀ (j : ℤ) (x : V), x ∈ U → μ j ω x ∈ U)
    (primaryModes : ∀ (a : P) (j : ℤ) (x : V), x ∈ U → μ j (iP a) x ∈ U) :
    U = ⊤ := by
  refine ordinary_generation_of_low_grades vir grades gradeOne iP primaryRange b hs dim
    translate weightThree pairing virAdj adjP nondegenerate weight exhaustive eight U
    ?_ conformalModes primaryModes
  intro p hp
  interval_cases p
  · exact grades.vacuum_span ▸ (Submodule.span_singleton_le_iff_mem F.vacuum U).mpr vacuum_mem
  · exact (gradeOne ▸ bot_le)
  · exact grades.conformal_span ▸ (Submodule.span_singleton_le_iff_mem ω U).mpr conformal_mem
  · intro x hx
    obtain ⟨⟨a, c⟩, h⟩ := (C48PrimaryGradeThree.split vir grades).surjective ⟨x, hx⟩
    have read := congrArg Subtype.val h
    change ((a : G.grade 3) : V) + c • μ (-2) ω F.vacuum = x at read
    rw [← read]
    apply U.add_mem
    · apply primary_le
      rw [primaryRange]
      exact Submodule.mem_map.mpr ⟨a, a.property, rfl⟩
    · exact U.smul_mem c (conformalModes (-2) _ vacuum_mem)

#print axioms vacuum_mode_apply
#print axioms mode_two_conformal
#print axioms primary_mem_grade_three
#print axioms finsum_range
#print axioms crossingVacuumScalar
#print axioms crossing_vacuum_casimir_pair
#print axioms crossingVacuumScalarThroughTen
#print axioms crossing_vacuum_casimir_pair_through_ten
#print axioms ordinary_crossing_gram
#print axioms fourthCrossingScalar
#print axioms fourthCrossingScalar_ne_zero
#print axioms all_weight_ordinary_gram_pair
#print axioms all_weight_ordinary_gram
#print axioms all_weight_lower_product_orthogonal_eq_zero
#print axioms ordinary_generation_of_low_grades
#print axioms ordinary_generation_of_vacuum_conformal_primaries

run_cmd do
  for name in [``vacuum_mode_apply, ``mode_two_conformal, ``primary_mem_grade_three,
      ``finsum_range, ``crossingVacuumScalar, ``crossing_vacuum_casimir_pair,
      ``crossingVacuumScalarThroughTen, ``crossing_vacuum_casimir_pair_through_ten, ``ordinary_crossing_gram,
      ``fourthCrossingScalar, ``fourthCrossingScalar_ne_zero, ``all_weight_ordinary_gram_pair,
      ``all_weight_ordinary_gram, ``all_weight_lower_product_orthogonal_eq_zero,
      ``ordinary_generation_of_low_grades,
      ``ordinary_generation_of_vacuum_conformal_primaries] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"


end

end D5.S3.VertexAlgebra.StateField.C48CasimirOrdinaryGram
