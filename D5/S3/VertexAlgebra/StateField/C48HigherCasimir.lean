/- GID: D5/S3/VertexAlgebra/StateField/C48HigherCasimir
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The higher ordinary Casimirs decompose by vacuum Ward identities and skew symmetry. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirTrace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Vacuum and Virasoro-descendant parts of the ordinary Casimirs above weight twelve. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48HigherCasimir

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48PrimaryGradeThree (VirasoroRelations primary)
open BorcherdsPermutations (modesOfStateField)
open C48CasimirTrace (casimir casimirResidualTwelve vacuumProjectionTwelve)
open C48VacuumWard (descendantLevel vacuumWord vacuumGram wardFactor)
open C48CrossingCoefficients (crossingDropWeight)
open C48LowerPairTrace (LowerGrades)
open LinearMap (BilinForm)
open scoped BigOperators VertexOperator

open private sum_dual_swap crossing_finsum_range vacuumProjectionTwelve_mem_span
  gramPivotsNonzero gramPivotsNonzero_sound vector_get_ofFn vacuumWord_adjoint
  crossingWordScalar crossing_vacuum_word_pair primary_mem_grade_three crossing_casimirs_vacuum
  from D5.S3.VertexAlgebra.StateField.C48CasimirTrace

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {ω : V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField
local notation "W" => descendantLevel F ω F.vacuum

/-- At weight thirteen the nonvacuum part is half the translation of the
weight-twelve residual. The lower terms of skew symmetry are vacuum descendants. -/
theorem casimirThirteen_sub_residual_translation_mem_vacuum
    {G : Grading F} (iP : P →ₗ[ℂ] V) (gradeP : ∀ a, iP a ∈ G.grade 3)
    (symm : s.IsSymm) (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (vir : VirasoroRelations F ω) (translate : F.translation = μ 0 ω)
    (lower : ∀ n : ℤ, 0 ≤ n → n < 12 → casimir F n iP b hs ∈ W n) :
    casimir F 13 iP b hs -
      (1 / 2 : ℂ) • μ 0 ω (casimirResidualTwelve F ω b hs iP) ∈ W 13 := by
  let scalar (j : ℕ) : ℂ := (-1 : ℂ) ^ (-7 + (j : ℤ)) / (j.factorial : ℂ)
  let T := F.translation
  let C (n : ℤ) := casimir F n iP b hs
  have exchange (n : ℤ) :
      ∑ a, μ (5 - n) (iP (s.dualBasis hs b a)) (iP (b a)) = C n := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro f
    let A := LinearMap.mk₂ ℂ (fun a d => f (μ (5 - n) (iP a) (iP d)))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    simpa only [C, casimir, map_sub, map_sum, sub_eq_zero, A, LinearMap.mk₂_apply] using
      sum_dual_swap A b hs symm
  have skew (a d : P) :
      μ (-8) (iP a) (iP d) = ∑ j ∈ Finset.range 14,
        scalar j • (T ^ j) (μ (5 - (13 - (j : ℤ))) (iP d) (iP a)) := by
    have raw := (SkewSymmetry.skew_symmetry F (iP a) (iP d)).1 (-8) |>.2
    change μ (-8) (iP a) (iP d) = ∑ᶠ j : ℕ,
      (((-1 : ℂ) ^ (-8 + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
        (T ^ j) (μ (-8 + (j : ℤ)) (iP d) (iP a)) at raw
    have terms (j : ℕ) :
        (((-1 : ℂ) ^ (-8 + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
          (T ^ j) (μ (-8 + (j : ℤ)) (iP d) (iP a)) =
        scalar j • (T ^ j) (μ (5 - (13 - (j : ℤ))) (iP d) (iP a)) := by
      unfold scalar
      rw [show (-8 : ℤ) + j + 1 = -7 + j by omega,
        show (-8 : ℤ) + j = 5 - (13 - j) by omega]
    simp only [terms] at raw
    rw [raw]
    apply crossing_finsum_range
    intro j hj
    have mem := G.mode_mem (gradeP d) (gradeP a) (5 - (13 - (j : ℤ)))
    rw [G.negative _ (by omega), Submodule.mem_bot] at mem
    rw [mem, map_zero, smul_zero]
  have expansion : C 13 = ∑ j ∈ Finset.range 14, scalar j • (T ^ j) (C (13 - (j : ℤ))) := by
    unfold C casimir
    simp only [show (5 - 13 : ℤ) = -8 by decide, skew]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.smul_sum, ← map_sum, exchange]
    rfl
  have raise (n : ℤ) (v : V) (hv : v ∈ W n) (j : ℕ) : (T ^ j) v ∈ W (n + j) := by
    induction j with
    | zero => simpa only [pow_zero, Module.End.one_apply, Nat.cast_zero, add_zero] using hv
    | succ j ih =>
      have step := C48VacuumWard.negative_mode_mem_descendantLevel (m := -1) (by decide) ih
      simpa only [pow_succ', Module.End.mul_apply, T, translate, show (-1 : ℤ) + 1 = 0 by decide,
        show n + (j : ℤ) - -1 = n + (j.succ : ℤ) by omega] using step
  let tail := ∑ j ∈ Finset.range 12, scalar (j + 2) • (T ^ (j + 2)) (C (13 - ((j + 2 : ℕ) : ℤ)))
  have tailMem : tail ∈ W 13 := by
    apply Submodule.sum_mem
    intro j hj
    have bound := Finset.mem_range.mp hj
    have step := raise (13 - ((j + 2 : ℕ) : ℤ)) _ (lower _ (by omega) (by omega)) (j + 2)
    rw [sub_add_cancel] at step
    exact Submodule.smul_mem _ _ step
  have double : (2 : ℂ) • C 13 = T (C 12) + tail := by
    rw [show (14 : ℕ) = 12 + 1 + 1 by decide, Finset.sum_range_succ', Finset.sum_range_succ'] at expansion
    norm_num [scalar, pow_zero, Module.End.one_apply] at expansion
    change C 13 = tail + T (C 12) + -C 13 at expansion
    rw [two_smul]
    calc
      C 13 + C 13 = C 13 + (tail + T (C 12) + -C 13) := congrArg (C 13 + ·) expansion
      _ = _ := by abel
  have projectionMem : vacuumProjectionTwelve F ω ∈ W 12 := by
    rw [C48CasimirTrace.descendantLevel_twelve_eq_word_span vir]
    exact vacuumProjectionTwelve_mem_span
  have translatedMem : T (vacuumProjectionTwelve F ω) ∈ W 13 := by
    simpa only [pow_one, show (12 : ℤ) + (1 : ℕ) = 13 by decide] using
      raise 12 _ projectionMem 1
  have half := congrArg (fun v : V => (1 / 2 : ℂ) • v) double
  rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at half
  rw [← translate]
  change C 13 - (1 / 2 : ℂ) • T (C 12 - vacuumProjectionTwelve F ω) ∈ W 13
  rw [half, map_sub, ← smul_sub]
  rw [show T (C 12) + tail - (T (C 12) - T (vacuumProjectionTwelve F ω)) =
    T (vacuumProjectionTwelve F ω) + tail by abel]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ translatedMem tailMem)

#print axioms casimirThirteen_sub_residual_translation_mem_vacuum

run_cmd do
  let name := ``casimirThirteen_sub_residual_translation_mem_vacuum
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "Unexpected axiom closure for {name}: {axioms}"

private def crossingVacuumWords13 : List (ℚ × List ℤ) := [
   (-506877886534787 / 3991522128, [13]),
   (-88418145093431 / 3991522128, [11, 2]),
   (-4424904606291 / 332626844, [10, 3]),
   (-8829060473305 / 997880532, [9, 4]),
   (-6039197695163 / 2993641596, [9, 2, 2]),
   (-9934730482739 / 1330507376, [8, 5]),
   (-5092929574577 / 1995761064, [8, 3, 2]),
   (-2170806179479 / 332626844, [7, 6]),
   (-1199712772007 / 665253688, [7, 4, 2]),
   (-26362929741 / 30942032, [7, 3, 3]),
   (-133777258189 / 997880532, [7, 2, 2, 2]),
   (-133326990033 / 83156711, [6, 5, 2]),
   (-400080516955 / 332626844, [6, 4, 3]),
   (-66916364153 / 249470133, [6, 3, 2, 2]),
   (-2441860084495 / 3991522128, [5, 5, 3]),
   (-1292483490081 / 2661014752, [5, 4, 4]),
   (-864974813455 / 3991522128, [5, 4, 2, 2]),
   (-67972773873 / 332626844, [5, 3, 3, 2]),
   (-189237301415 / 23949132768, [5, 2, 2, 2, 2]),
   (-216372784285 / 1330507376, [4, 4, 3, 2]),
   (-204058338323 / 3991522128, [4, 3, 3, 3]),
   (-11835918091 / 498940266, [4, 3, 2, 2, 2]),
   (-133715538859 / 11974566384, [3, 3, 3, 2, 2]),
   (-30575327857 / 59872831920, [3, 2, 2, 2, 2, 2])]

private def crossingVacuumWords14 : List (ℚ × List ℤ) := [
   (-1297691784247763 / 11974566384, [14]),
   (-12205077916885 / 665253688, [12, 2]),
   (-176808396059947 / 15966088512, [11, 3]),
   (-9341540249069 / 1330507376, [10, 4]),
   (-336603323107 / 210080112, [10, 2, 2]),
   (-35322284996893 / 5987283192, [9, 5]),
   (-24156690343757 / 11974566384, [9, 3, 2]),
   (-1624357996799 / 332626844, [8, 6]),
   (-41786427909 / 30942032, [8, 4, 2]),
   (-308703703115 / 483820864, [8, 3, 3]),
   (-36455700043 / 362865648, [8, 2, 2, 2]),
   (-13025298644871 / 5322029504, [7, 7]),
   (-4799263429355 / 3991522128, [7, 5, 2]),
   (-2400051689925 / 2661014752, [7, 4, 3]),
   (-84504804205 / 420160224, [7, 3, 2, 2]),
   (-524267288365 / 997880532, [6, 6, 2]),
   (-1600422319055 / 1995761064, [6, 5, 3]),
   (-52930979995 / 166313422, [6, 4, 4]),
   (-47317703845 / 332626844, [6, 4, 2, 2]),
   (-267748565989 / 1995761064, [6, 3, 3, 2]),
   (-471211285 / 90716412, [6, 2, 2, 2, 2]),
   (-430852186221 / 1330507376, [5, 5, 4]),
   (-144143239687 / 1995761064, [5, 5, 2, 2]),
   (-18027770661 / 83156711, [5, 4, 3, 2]),
   (-816025567253 / 23949132768, [5, 3, 3, 3]),
   (-189287632861 / 11974566384, [5, 3, 2, 2, 2]),
   (-76502310175 / 2661014752, [4, 4, 4, 2]),
   (-432962116819 / 10644059008, [4, 4, 3, 3]),
   (-50300512745 / 7983044256, [4, 4, 2, 2, 2]),
   (-94722174611 / 5322029504, [4, 3, 3, 2, 2]),
   (-32524604351 / 119745663840, [4, 2, 2, 2, 2, 2]),
   (-33441764293 / 11974566384, [3, 3, 3, 3, 2]),
   (-61159694269 / 95796531072, [3, 3, 2, 2, 2, 2]),
   (-6912853279 / 2514658940640, [2, 2, 2, 2, 2, 2, 2])]

private def higherWeight (j : Fin 3) : ℕ := 12 + j.val

private def higherBasis (j : Fin 3) : List (List ℤ) :=
  (C48VacuumWard.vacuumCompositions 7 (higherWeight j)).filter (fun rs => decide (rs.Pairwise (· ≥ ·)))

private def higherWord (j : Fin 3) (i : Fin (higherBasis j).length) : List ℤ := (higherBasis j).get i

private theorem higher_word_valid (j : Fin 3) (i : Fin (higherBasis j).length) :
    ∀ r ∈ higherWord j i, 1 < r := by
  have check : ∀ (k : Fin 3) (q : Fin (higherBasis k).length),
      (higherWord k q).all (fun r => decide (1 < r)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using check j i

private theorem higher_word_weight : ∀ (j : Fin 3) (i : Fin (higherBasis j).length),
    (higherWord j i).sum = (higherWeight j : ℤ) := by
  decide +kernel

private theorem higher_vacuum_span (vir : VirasoroRelations F ω) (j : Fin 3) :
    W (higherWeight j) = Submodule.span ℂ (Set.range fun i => vacuumWord F ω (higherWord j i)) := by
  apply C48VacuumWard.descendantLevel_eq_span_word_family vir (higherWord j)
    (higher_word_valid j) (higher_word_weight j)
  intro rs hp ho hw
  have bound := j.isLt
  have mem := C48VacuumWard.mem_vacuumCompositions_of_sum 7 rs hp (by
    rw [hw]
    unfold higherWeight
    omega)
  rw [hw, Int.toNat_natCast] at mem
  exact List.get_of_mem (List.mem_filter.mpr ⟨mem, decide_eq_true ho⟩)

private def higherGram (j : Fin 3) :
    Vector (Vector ℚ (higherBasis j).length) (higherBasis j).length :=
  Vector.ofFn fun i => Vector.ofFn fun k =>
    (vacuumGram (higherWord j i) (higherWord j k) : ℚ)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
-- Rational elimination verifies the two vacuum levels used by the positive modes of C14.
private theorem higher_gram_pivots :
    gramPivotsNonzero (higherGram 0) = true ∧ gramPivotsNonzero (higherGram 1) = true := by
  constructor <;> decide +kernel

private theorem read_vacuum_gram {G : Grading F} {form : BilinForm ℂ V}
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (rs ts : List ℤ) (valid : ∀ r ∈ ts, 1 < r) :
    form (vacuumWord F ω rs) (vacuumWord F ω ts) = (vacuumGram rs ts : ℂ) := by
  have adj (r : ℤ) (x : V) :
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x := by
    rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq x]
  rw [vacuumWord_adjoint virAdj]
  exact C48VacuumWard.vacuumGram_eq_pairing grades.vacuum_norm adj vir rs ts valid

private theorem higher_vacuum_nondegenerate {G : Grading F} {form : BilinForm ℂ V}
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (j : Fin 3) (pivots : gramPivotsNonzero (higherGram j) = true) :
    (form.restrict (W (higherWeight j))).Nondegenerate := by
  rw [higher_vacuum_span vir]
  let v (i : Fin (higherBasis j).length) := vacuumWord F ω (higherWord j i)
  let S := Submodule.span ℂ (Set.range v)
  have trivial (x : S) (orth : ∀ y : S, form (y : V) x = 0) : x = 0 := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp x.property
    have row (i : Fin (higherBasis j).length) :
        (∑ k, (((higherGram j).get i).get k : ℂ) * c k) = 0 := by
      have h := orth ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
      change form (v i) (x : V) = 0 at h
      rw [← hc, map_sum] at h
      simp only [map_smul, smul_eq_mul, v] at h
      simp_rw [read_vacuum_gram vir grades virAdj _ _ (higher_word_valid j _)] at h
      simpa only [higherGram, vector_get_ofFn, Rat.cast_intCast, mul_comm] using h
    have nonzero := gramPivotsNonzero_sound _ pivots c row
    apply Subtype.ext
    simpa [nonzero] using hc.symm
  change (form.restrict S).Nondegenerate
  exact ⟨fun x h => trivial x (fun y => (grades.symmetric.eq (y : V) x).trans (h y)), trivial⟩

private def higherTerms (j : Fin 2) : List (ℚ × List ℤ) :=
  if j = 0 then crossingVacuumWords13 else crossingVacuumWords14

private def higherIndex (j : Fin 2) : Fin 3 := j.succ

private theorem higher_term_valid (j : Fin 2) (term : ℚ × List ℤ) (ht : term ∈ higherTerms j) :
    term.2.sum = (higherWeight (higherIndex j) : ℤ) ∧ ∀ r ∈ term.2, 1 < r := by
  have check : ∀ k : Fin 2, ((higherTerms k).map Prod.snd).all
      (fun rs => decide (rs.sum = (higherWeight (higherIndex k) : ℤ)) &&
        rs.all (fun r => decide (1 < r))) = true := by decide +kernel
  have h := List.all_eq_true.mp (check j) _ (List.mem_map_of_mem ht)
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
    fun r hr => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r hr)⟩

private def higherProjection (F : StateFieldVertexAlgebra V) (ω : V) (j : Fin 2) : V :=
  ((higherTerms j).map fun t => (t.1 : ℂ) • vacuumWord F ω t.2).sum

private theorem higher_projection_mem (j : Fin 2) :
    higherProjection F ω j ∈ W (higherWeight (higherIndex j)) := by
  apply list_sum_mem
  intro x hx
  obtain ⟨term, ht, rfl⟩ := List.mem_map.mp hx
  obtain ⟨weight, valid⟩ := higher_term_valid j term ht
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨term.2, fun r hr => lt_trans (by decide) (valid r hr), weight,
      C48VacuumWard.descendant_vacuum_eq_word ω term.2⟩)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
-- All vacuum Ward pairings at weights thirteen and fourteen are checked over the rationals.
private theorem higher_vacuum_rows :
    ∀ (j : Fin 2) (i : Fin (higherBasis (higherIndex j)).length),
    ((higherTerms j).map (fun t => t.1 * (vacuumGram (higherWord (higherIndex j) i) t.2 : ℚ))).sum =
      -42987519 * (wardFactor 3 (5 - (higherWeight (higherIndex j) : ℤ))
        (higherWord (higherIndex j) i) : ℚ) := by
  decide +kernel

private theorem higher_projection_orthogonal {G : Grading F} {form : BilinForm ℂ V}
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (iP : P →ₗ[ℂ] V) (primaryRange : iP.range = (primary G ω form).map (G.grade 3).subtype)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (dim : Fintype.card ι = 42987519)
    (translate : F.translation = μ 0 ω) (weightThree : ∀ a : P, μ 1 ω (iP a) = (3 : ℂ) • iP a)
    (pairing : ∀ a d : P, form (iP a) (iP d) = s a d)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (adjP : ∀ (a : P) (j : ℤ) (x y : V), form (μ j (iP a) x) y =
      -form x (μ (4 - j) (iP a) y)) (j : Fin 2) :
    ∀ v ∈ W (higherWeight (higherIndex j)),
      form v (casimir F (higherWeight (higherIndex j)) iP b hs - higherProjection F ω j) = 0 := by
  change _ ≤ LinearMap.ker (form.flip
    (casimir F (higherWeight (higherIndex j)) iP b hs - higherProjection F ω j))
  rw [higher_vacuum_span vir]
  apply Submodule.span_le.mpr
  rintro v ⟨i, rfl⟩
  apply LinearMap.mem_ker.mpr
  let w := higherWord (higherIndex j) i
  change form (vacuumWord F ω w)
    (casimir F (higherWeight (higherIndex j)) iP b hs - higherProjection F ω j) = 0
  have actual := C48CasimirTrace.vacuumWord_pair_casimir vir grades gradeOne iP primaryRange b hs
    translate weightThree pairing virAdj adjP w
    (fun r hr => lt_trans (by decide) (higher_word_valid (higherIndex j) i r hr))
  rw [show w.sum = (higherWeight (higherIndex j) : ℤ) from higher_word_weight _ _, dim] at actual
  rw [map_sub, actual, sub_eq_zero, higherProjection, map_list_sum, List.map_map]
  have read (term : ℚ × List ℤ) (ht : term ∈ higherTerms j) :
      form (vacuumWord F ω w) ((term.1 : ℂ) • vacuumWord F ω term.2) =
        ((term.1 * (vacuumGram w term.2 : ℚ) : ℚ) : ℂ) := by
    rw [map_smul, smul_eq_mul, read_vacuum_gram vir grades virAdj _ _ (higher_term_valid j term ht).2,
      Rat.cast_mul, Rat.cast_intCast]
  have cert := congrArg (fun t : ℚ => (t : ℂ)) (higher_vacuum_rows j i)
  symm
  calc
    _ = ((higherTerms j).map (fun term => ((term.1 * (vacuumGram w term.2 : ℚ) : ℚ) : ℂ))).sum :=
      congrArg List.sum (List.map_congr_left read)
    _ = _ := by
      simp only [Rat.cast_list_sum, List.map_map, Rat.cast_neg, Rat.cast_ofNat,
        Rat.cast_mul, Rat.cast_intCast] at cert
      exact cert

private def higherVacuumScalar (p : ℂ) (j : Fin 2) : ℂ :=
  if j = 0 then C48CasimirTrace.crossingVacuumScalarThirteen p
  else C48CasimirTrace.crossingVacuumScalarFourteen p

set_option maxHeartbeats 1500000 in
-- Normalization computes each projected vacuum zero mode from its word coefficients.
private theorem higher_projection_scalar (p : ℂ) (j : Fin 2) :
    ((higherTerms j).map fun (a, rs) => (a : ℂ) * crossingWordScalar p rs).sum =
      higherVacuumScalar p j := by
  fin_cases j <;> norm_num [higherTerms, higherVacuumScalar, crossingVacuumWords13,
    crossingVacuumWords14, C48CasimirTrace.crossingVacuumScalarThirteen,
    C48CasimirTrace.crossingVacuumScalarFourteen, crossingWordScalar] <;> ring

private theorem higher_projection_pair {form : BilinForm ℂ V}
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (p : ℂ) {x y : V} (weight : μ 1 ω x = p • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0) (j : Fin 2) :
    form (μ ((higherWeight (higherIndex j) : ℤ) - 1) (higherProjection F ω j) x) y =
      higherVacuumScalar p j * form x y := by
  rw [higherProjection, ← higher_projection_scalar]
  let eval := (form.flip y).comp ((μ ((higherWeight (higherIndex j) : ℤ) - 1)).flip x)
  change eval _ = _
  rw [map_list_sum, List.map_map, ← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term ht
  obtain ⟨sum, valid⟩ := higher_term_valid j term ht
  change form (μ ((higherWeight (higherIndex j) : ℤ) - 1)
    ((term.1 : ℂ) • vacuumWord F ω term.2) x) y = _
  rw [map_smul, LinearMap.smul_apply, form.map_smul₂, ← sum,
    crossing_vacuum_word_pair translate virAdj p weight hx hy _ valid]
  exact (mul_assoc _ _ _).symm

section WeightFourteen

variable {G : Grading F} {form : BilinForm ℂ V}
variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
  (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V)
  (primaryRange : iP.range = (primary G ω form).map (G.grade 3).subtype)
  (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (dim : Fintype.card ι = 42987519)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ a : P, modesOfStateField F.stateField 1 ω (iP a) = (3 : ℂ) • iP a)
  (pairing : ∀ a d : P, form (iP a) (iP d) = s a d)
  (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
    form x (modesOfStateField F.stateField (r + 1) ω y))
  (adjP : ∀ (a : P) (j : ℤ) (x y : V), form (modesOfStateField F.stateField j (iP a) x) y =
    -form x (modesOfStateField F.stateField (4 - j) (iP a) y))

local notation "K" => casimirResidualTwelve F ω b hs iP
local notation "Cₙ" => fun (n : ℤ) => casimir F n iP b hs
local notation "L" => fun (n : ℤ) => μ (n + 1) ω
local notation "D₁₄" => (1 / 12 : ℂ) • μ (-1) ω K + (1 / 8 : ℂ) • μ 0 ω (μ 0 ω K)

include vir in
private theorem vacuum_shift (r n : ℤ) {v : V} (hv : v ∈ W n) :
    L r v ∈ W (n - r) :=
  C48VacuumWard.virasoro_mode_mem_descendantLevel vir
    (fun m hm => F.creativity ω (m + 1) (by omega))
    (show μ 1 ω F.vacuum = ((0 : ℤ) : ℂ) • F.vacuum by
      rw [Int.cast_zero, zero_smul]
      exact F.creativity ω 1 (by decide))
    r n hv

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
private theorem casimirThirteen_split
    (lower : ∀ n : ℤ, 0 ≤ n → n < 12 → Cₙ n ∈ W n) :
    Cₙ 13 = higherProjection F ω 0 + (1 / 2 : ℂ) • μ 0 ω K := by
  have symm : s.IsSymm := ⟨fun a d => by rw [← pairing, ← pairing, grades.symmetric.eq]⟩
  have mem := casimirThirteen_sub_residual_translation_mem_vacuum iP
    (primary_mem_grade_three iP primaryRange) symm b hs vir translate lower
  let z := Cₙ 13 - (1 / 2 : ℂ) • μ 0 ω K - higherProjection F ω 0
  have zmem : z ∈ W 13 := Submodule.sub_mem _ mem (higher_projection_mem (F := F) (ω := ω) 0)
  have ndeg := higher_vacuum_nondegenerate vir grades virAdj 1 higher_gram_pivots.2
  have kVacuum := (C48CasimirTrace.casimirTwelve_vacuumProjection vir grades gradeOne
    iP primaryRange b hs dim translate weightThree pairing virAdj adjP).2
  rw [← C48CasimirTrace.descendantLevel_twelve_eq_word_span vir] at kVacuum
  have zero : (⟨z, zmem⟩ : W 13) = 0 := ndeg.2 _ (fun v => by
    have c := higher_projection_orthogonal vir grades gradeOne iP primaryRange b hs dim
      translate weightThree pairing virAdj adjP 0 (v : V) v.property
    have moved := kVacuum _ (vacuum_shift vir 1 13 v.property)
    have t : form (v : V) (μ 0 ω K) = 0 := by
      rw [grades.symmetric.eq (v : V),
        show (0 : ℤ) = 1 - 1 by decide, virAdj 1, grades.symmetric.eq]
      exact moved
    change form (v : V) z = 0
    dsimp only [z]
    rw [map_sub, map_sub, map_smul, t, smul_zero, sub_zero]
    rw [show (higherWeight (higherIndex 0) : ℤ) = 13 by decide, map_sub] at c
    exact c)
  have eq : Cₙ 13 - (1 / 2 : ℂ) • μ 0 ω K = higherProjection F ω 0 :=
    sub_eq_zero.mp (congrArg Subtype.val zero)
  exact sub_eq_iff_eq_add.mp eq

include vir in
private theorem casimirFourteen_correction_modes
    (weightK : μ 1 ω K = (12 : ℂ) • K)
    (highestK : ∀ r > (0 : ℤ), L r K = 0) :
    L 1 D₁₄ = (13 / 2 : ℂ) • μ 0 ω K ∧ L 2 D₁₄ = (15 : ℂ) • K := by
  have k1 : μ 2 ω K = 0 := highestK 1 (by decide)
  have k2 : μ 3 ω K = 0 := highestK 2 (by decide)
  have t1 : μ 2 ω (μ 0 ω K) = (24 : ℂ) • K := by
    have read := vir 1 (-1) K
    norm_num [C48VacuumWard.central, k1, weightK, smul_smul] at read
    exact read
  have t0 : μ 1 ω (μ 0 ω K) = (13 : ℂ) • μ 0 ω K := by
    have read := vir 0 (-1) K
    norm_num [C48VacuumWard.central, weightK, map_smul] at read
    rw [read]
    module
  have tt1 : μ 2 ω (μ 0 ω (μ 0 ω K)) = (50 : ℂ) • μ 0 ω K := by
    have read := vir 1 (-1) (μ 0 ω K)
    norm_num [C48VacuumWard.central, t1, t0, map_smul, smul_smul] at read
    rw [read]
    module
  have s1 : μ 2 ω (μ (-1) ω K) = (3 : ℂ) • μ 0 ω K := by
    simpa [C48VacuumWard.central, k1] using vir 1 (-2) K
  have s2 : μ 3 ω (μ (-1) ω K) = (72 : ℂ) • K := by
    have read := vir 2 (-2) K
    norm_num [C48VacuumWard.central, k2, weightK, smul_smul] at read
    rw [read]
    module
  have t2 : μ 3 ω (μ 0 ω K) = 0 := by
    simpa [C48VacuumWard.central, k2, k1] using vir 2 (-1) K
  have tt2 : μ 3 ω (μ 0 ω (μ 0 ω K)) = (72 : ℂ) • K := by
    have read := vir 2 (-1) (μ 0 ω K)
    norm_num [C48VacuumWard.central, t2, t1, smul_smul] at read
    exact read
  constructor
  · change μ 2 ω D₁₄ = _
    rw [map_add, map_smul, map_smul, s1, tt1]
    module
  · change μ 3 ω D₁₄ = _
    rw [map_add, map_smul, map_smul, s2, tt2]
    module

include vir in
private theorem highest_of_first_two {z : V} (one : L 1 z = 0) (two : L 2 z = 0) :
    ∀ r > (0 : ℤ), L r z = 0 := by
  have step (n : ℕ) : 0 < n → L (n : ℤ) z = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases small : n ≤ 2
      · have cases : n = 1 ∨ n = 2 := by omega
        rcases cases with rfl | rfl
        · exact one
        · exact two
      · have hprev : L ((n : ℤ) - 1) z = 0 := by
          rw [← show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]
          exact ih (n - 1) (by omega) (by omega)
        have bracket := vir 1 ((n : ℤ) - 1) z
        change L 1 (L ((n : ℤ) - 1) z) =
          L ((n : ℤ) - 1) (L 1 z) + ((1 - ((n : ℤ) - 1) : ℤ) : ℂ) •
            μ ((1 : ℤ) + ((n : ℤ) - 1) + 1) ω z +
            (C48VacuumWard.central 1 ((n : ℤ) - 1) : ℂ) • z at bracket
        rw [hprev, one, map_zero, map_zero,
          show (1 : ℤ) + ((n : ℤ) - 1) + 1 = (n : ℤ) + 1 by omega,
          show C48VacuumWard.central 1 ((n : ℤ) - 1) = 0 by
            simp [C48VacuumWard.central], Int.cast_zero, zero_smul, add_zero, zero_add] at bracket
        refine (smul_eq_zero.mp bracket.symm).resolve_left ?_
        exact_mod_cast (show (1 : ℤ) - ((n : ℤ) - 1) ≠ 0 by omega)
  intro r hr
  rw [← Int.toNat_of_nonneg hr.le]
  exact step r.toNat (by omega)

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
private theorem casimirFourteen_residual_highest
    (lower : ∀ n : ℤ, 0 ≤ n → n < 12 → Cₙ n ∈ W n) :
    ∀ r > (0 : ℤ), L r (Cₙ 14 - higherProjection F ω 1 - D₁₄) = 0 := by
  let z := Cₙ 14 - higherProjection F ω 1 - D₁₄
  have kVac := C48CasimirTrace.casimirTwelve_vacuumProjection vir grades gradeOne
    iP primaryRange b hs dim translate weightThree pairing virAdj adjP
  rw [← C48CasimirTrace.descendantLevel_twelve_eq_word_span vir] at kVac
  have kh := (C48CasimirTrace.casimirResidualTwelve_primary vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP
    (C48CasimirTrace.descendantLevel_twelve_eq_word_span vir).symm lower
    (C48CasimirTrace.vacuumLevel_nondegenerate_below_twelve vir grades virAdj)).2
  have kw := C48CasimirTrace.casimirResidualTwelve_weight vir grades gradeOne iP primaryRange
    b hs translate weightThree
  have lc := casimirFourteen_correction_modes vir iP b hs kw kh
  have split := casimirThirteen_split vir grades gradeOne iP primaryRange b hs dim
    translate weightThree pairing virAdj adjP lower
  have mh : higherProjection F ω 1 ∈ W 14 := higher_projection_mem 1
  have in13 : L 1 z ∈ W 13 := by
    have v14 := vacuum_shift vir 1 14 mh
    change L 1 (Cₙ 14 - higherProjection F ω 1 - D₁₄) ∈ W 13
    rw [map_sub, map_sub, lc.1, C48CasimirTrace.virasoro_casimir vir grades gradeOne iP
      primaryRange b hs translate weightThree 14 1 (by decide)]
    change (13 : ℂ) • Cₙ 13 - μ 2 ω (higherProjection F ω 1) -
      (13 / 2 : ℂ) • μ 0 ω K ∈ W 13
    rw [split, smul_add, smul_smul, show (13 : ℂ) * (1 / 2) = 13 / 2 by ring,
      add_sub_right_comm, add_sub_cancel_right]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (higher_projection_mem 0)) v14
  have in12 : L 2 z ∈ W 12 := by
    have v14 := vacuum_shift vir 2 14 mh
    change L 2 (Cₙ 14 - higherProjection F ω 1 - D₁₄) ∈ W 12
    rw [map_sub, map_sub, lc.2, C48CasimirTrace.virasoro_casimir vir grades gradeOne iP
      primaryRange b hs translate weightThree 14 2 (by decide)]
    change (15 : ℂ) • Cₙ 12 - μ 3 ω (higherProjection F ω 1) - (15 : ℂ) • K ∈ W 12
    rw [sub_right_comm, ← smul_sub, casimirResidualTwelve, sub_sub_cancel]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ kVac.1) v14
  have orth (v : V) (hv : v ∈ W 14) : form v z = 0 := by
    have fromRow := higher_projection_orthogonal vir grades gradeOne iP primaryRange b hs dim
      translate weightThree pairing virAdj adjP 1 v hv
    change form v (Cₙ 14 - higherProjection F ω 1) = 0 at fromRow
    have down2 := kVac.2 _ (vacuum_shift vir 2 14 hv)
    have down11 := kVac.2 _
      (vacuum_shift vir 1 13 (vacuum_shift vir 1 14 hv))
    have pair2 : form v (μ (-1) ω K) = 0 := by
      rw [grades.symmetric.eq v, show (-1 : ℤ) = 1 - 2 by decide, virAdj 2,
        grades.symmetric.eq]
      exact down2
    have pair11 : form v (μ 0 ω (μ 0 ω K)) = 0 := by
      rw [grades.symmetric.eq v, show (0 : ℤ) = 1 - 1 by decide, virAdj 1, virAdj 1,
        grades.symmetric.eq]
      exact down11
    change form v (Cₙ 14 - higherProjection F ω 1 - D₁₄) = 0
    rw [map_sub, fromRow, map_add, map_smul, map_smul, pair2, pair11]
    simp
  have zero (r : ℤ) (hr : 0 < r) (mem : L r z ∈ W (14 - r))
      (ndeg : (form.restrict (W (14 - r))).Nondegenerate) : L r z = 0 := by
    have hz : (⟨L r z, mem⟩ : W (14 - r)) = 0 := ndeg.2 _ (fun v => by
      change form (v : V) (L r z) = 0
      rw [← virAdj r]
      have raised := vacuum_shift vir (-r) (14 - r) v.property
      change μ (-r + 1) ω (v : V) ∈ W (14 - r - -r) at raised
      rw [show -r + 1 = 1 - r by omega, show 14 - r - -r = 14 by omega] at raised
      exact orth _ raised)
    exact congrArg Subtype.val hz
  exact highest_of_first_two vir (z := z)
    (zero 1 (by decide) in13 (higher_vacuum_nondegenerate vir grades virAdj 1 higher_gram_pivots.2))
    (zero 2 (by decide) in12 (higher_vacuum_nondegenerate vir grades virAdj 0 higher_gram_pivots.1))

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- With the weight-fourteen primary trace zero and its primary form
nondegenerate, the corrected weight-fourteen Casimir is a vacuum descendant. -/
private theorem casimirFourteen_split
    (hi : Function.Injective iP)
    (lower : ∀ n : ℤ, 0 ≤ n → n < 12 → Cₙ n ∈ W n)
    (primarySeparates : ∀ z ∈ G.grade 14, (∀ r > (0 : ℤ), L r z = 0) →
      (∀ v ∈ G.grade 14, (∀ r > (0 : ℤ), L r v = 0) → form z v = 0) → z = 0)
    (modularVanishing : ∀ {v : V} (hv : v ∈ G.grade 14), (∀ r > (0 : ℤ), L r v = 0) →
      LinearMap.trace ℂ P (C48CasimirTrace.projectedZeroModeAt
        (C48PrimaryGradeThree.splitOfRange vir grades iP hi primaryRange).val hv) = 0) :
    Cₙ 14 = higherProjection F ω 1 + D₁₄ := by
  let z := Cₙ 14 - higherProjection F ω 1 - D₁₄
  have confGrade : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have vacGrade : F.vacuum ∈ G.grade 0 := grades.vacuum_span ▸ Submodule.mem_span_singleton_self _
  have pvGrade : higherProjection F ω 1 ∈ G.grade 14 := by
    simpa only [zero_add] using C48VacuumWard.descendantLevel_le_grade confGrade vacGrade 14
      (higher_projection_mem 1)
  have kGrade := (C48CasimirTrace.casimirResidualTwelve_primary vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP
    (C48CasimirTrace.descendantLevel_twelve_eq_word_span vir).symm lower
    (C48CasimirTrace.vacuumLevel_nondegenerate_below_twelve vir grades virAdj)).1
  have dGrade : D₁₄ ∈ G.grade 14 := by
    have one : μ 0 ω K ∈ G.grade 13 := G.mode_mem confGrade kGrade 0
    have two : μ (-1) ω K ∈ G.grade 14 := by
      simpa only [show (2 + 12 - -1 - 1 : ℤ) = 14 by decide] using
        G.mode_mem confGrade kGrade (-1)
    have eleven : μ 0 ω (μ 0 ω K) ∈ G.grade 14 := by
      simpa only [show (2 + 13 - 0 - 1 : ℤ) = 14 by decide] using G.mode_mem confGrade one 0
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ two) (Submodule.smul_mem _ _ eleven)
  have grade : z ∈ G.grade 14 := Submodule.sub_mem _
    (Submodule.sub_mem _ (C48CasimirTrace.casimir_mem_grade iP primaryRange b hs 14) pvGrade)
    dGrade
  have highest := casimirFourteen_residual_highest vir grades gradeOne iP primaryRange b hs dim
    translate weightThree pairing virAdj adjP lower
  have zero : z = 0 := primarySeparates z grade highest (fun v hv hhighest => by
    have vacOrth : ∀ w ∈ W 14, form w v = 0 := by
      change W 14 ≤ LinearMap.ker (form.flip v)
      apply Submodule.span_le.mpr
      rintro _ ⟨rs, valid, sum, rfl⟩
      apply LinearMap.mem_ker.mpr
      change form (C48VacuumWard.descendant F ω F.vacuum rs) v = 0
      cases rs with
      | nil => simp at sum
      | cons r rs =>
        have hr := valid r (by simp)
        rw [C48VacuumWard.descendant, virAdj, hhighest r hr, map_zero]
    have cOrth : form (Cₙ 14) v = 0 := by
      rw [C48CasimirTrace.casimir_pair_eq_neg_trace vir grades gradeOne iP hi primaryRange
        (show Even (14 : ℤ) by decide) b hs pairing translate virAdj adjP hv,
        modularVanishing hv hhighest, neg_zero]
    have kill (r : ℤ) (hr : 0 < r) (w : V) : form (μ (1 - r) ω w) v = 0 := by
      rw [virAdj, hhighest r hr, map_zero]
    have dOrth : form D₁₄ v = 0 := by
      simp only [form.map_add₂, form.map_smul₂,
        show ∀ w, form (μ (-1) ω w) v = 0 from kill 2 (by decide),
        show ∀ w, form (μ 0 ω w) v = 0 from kill 1 (by decide), smul_zero, add_zero]
    change form (Cₙ 14 - higherProjection F ω 1 - D₁₄) v = 0
    rw [form.map_sub₂, form.map_sub₂, cOrth, vacOrth _ (higher_projection_mem 1), dOrth, sub_self,
      sub_zero])
  have eq : Cₙ 14 - higherProjection F ω 1 = D₁₄ := sub_eq_zero.mp zero
  exact sub_eq_iff_eq_add.mp eq |>.trans (add_comm _ _)

set_option maxHeartbeats 1200000 in
-- Matching the concrete projections to the two Gram readouts requires extra elaboration.
include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- Modular primary trace vanishing at weight fourteen eliminates the marked
weight-twelve contribution. The resulting Gram combination uses only grade
drops at least three, without splitting the two external primary spaces. -/
theorem all_weight_ordinary_gram_combined_of_modular_vanishing
    (hi : Function.Injective iP)
    (eleven : Cₙ 11 ∈ W 11)
    (primarySeparates : ∀ z ∈ G.grade 14, (∀ r > (0 : ℤ), L r z = 0) →
      (∀ v ∈ G.grade 14, (∀ r > (0 : ℤ), L r v = 0) → form z v = 0) → z = 0)
    (modularVanishing : ∀ {v : V} (hv : v ∈ G.grade 14), (∀ r > (0 : ℤ), L r v = 0) →
      LinearMap.trace ℂ P (C48CasimirTrace.projectedZeroModeAt
        (C48PrimaryGradeThree.splitOfRange vir grades iP hi primaryRange).val hv) = 0)
    (p : ℕ) (hp : 7 ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (weight : μ 1 ω x = (p : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), L r x = 0) (hy : ∀ r > (0 : ℤ), L r y = 0) :
    (((p : ℂ) - 6) / 12) * (∑ k ∈ Finset.Ico 3 (p - 2), crossingDropWeight 6 (p - k) *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) -
      (∑ k ∈ Finset.Ico 3 (p - 3), crossingDropWeight 7 (p - k) *
        ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
          (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) =
      C48CasimirTrace.combinedCrossingScalar (p : ℂ) * form x y := by
  have lower (n : ℤ) (h0 : 0 ≤ n) (h12 : n < 12) : Cₙ n ∈ W n := by
    have step := crossing_casimirs_vacuum vir grades gradeOne iP primaryRange b hs
      translate weightThree 11 eleven n.toNat (by omega)
    simpa only [Int.toNat_of_nonneg h0] using step
  have split13 := casimirThirteen_split vir grades gradeOne iP primaryRange b hs dim
    translate weightThree pairing virAdj adjP lower
  have split14 := casimirFourteen_split vir grades gradeOne iP primaryRange b hs dim
    translate weightThree pairing virAdj adjP hi lower primarySeparates @modularVanishing
  have row13 : form (μ 12 (higherProjection F ω 0) x) y =
      C48CasimirTrace.crossingVacuumScalarThirteen (p : ℂ) * form x y := by
    have row := higher_projection_pair (F := F) (ω := ω) (form := form) (x := x) (y := y)
      translate virAdj (p : ℂ) weight hx hy (0 : Fin 2)
    have index : (higherWeight (higherIndex 0) : ℤ) - 1 = 12 := by decide
    have scalar : higherVacuumScalar (p : ℂ) 0 = C48CasimirTrace.crossingVacuumScalarThirteen p :=
      by simp [higherVacuumScalar]
    rw [index, scalar] at row
    exact row
  have row14 : form (μ 13 (higherProjection F ω 1) x) y =
      C48CasimirTrace.crossingVacuumScalarFourteen (p : ℂ) * form x y := by
    have row := higher_projection_pair (F := F) (ω := ω) (form := form) (x := x) (y := y)
      translate virAdj (p : ℂ) weight hx hy (1 : Fin 2)
    have index : (higherWeight (higherIndex 1) : ℤ) - 1 = 13 := by decide
    have scalar : higherVacuumScalar (p : ℂ) 1 = C48CasimirTrace.crossingVacuumScalarFourteen p :=
      by norm_num [higherVacuumScalar]
    rw [index, scalar] at row
    exact row
  rw [← add_assoc] at split14
  exact C48CasimirTrace.all_weight_ordinary_gram_combined vir grades gradeOne iP primaryRange
    b hs dim translate weightThree pairing virAdj adjP p hp xGrade weight hx hy eleven
    row13 row14 split13 split14

#print axioms all_weight_ordinary_gram_combined_of_modular_vanishing

run_cmd do
  let name := ``all_weight_ordinary_gram_combined_of_modular_vanishing
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "Unexpected axiom closure for {name}: {axioms}"

end WeightFourteen

end

end D5.S3.VertexAlgebra.StateField.C48HigherCasimir
