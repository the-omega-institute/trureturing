/- GID: D5/S3/VertexAlgebra/StateField/C48MixedPrimaryCovariance
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive-shift Ward covariance for the mixed weight-three, four and five channel. -/

import D5.S3.VertexAlgebra.StateField.C48EvenPrimaryTrace

/-! Ordinary mode commutators reduce the mixed covariance to one-point Ward
traces on grades three and two. The primary projection removes the level-one
weight-three descendant from the raised vector. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryCovariance

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades OddPrimaryModes trace_of_span_singleton)
open C48PrimaryGradeThree (VirasoroRelations)
open C48MixedPrimaryTrace (VacuumTraceDesign onePoint primary_commutator
  translation_mode_of_conformal trace_weightFive_pair trace_prod_diagonal)
open C48VacuumWard
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V} {form : BilinForm ℂ V}
variable {P : Type*} [AddCommGroup P] [Module ℂ P]

local notation "μ" => modesOfStateField F.stateField
local notation "vacuumLine" => μ (-2) ω F.vacuum

/-- The grading, vacuum design and conformal data used by the Ward readouts. -/
structure WardData (G : Grading F) (ω : V) (form : BilinForm ℂ V) (P : Type*)
    [AddCommGroup P] [Module ℂ P] where
  grades : LowerGrades G ω form
  gradeOne : G.grade 1 = ⊥
  iP : P →ₗ[ℂ] V
  split : (P × ℂ) ≃ₗ[ℂ] G.grade 3
  coords : ∀ z : P × ℂ, (split z : V) = iP z.1 + z.2 • μ (-2) ω F.vacuum
  dim : Module.finrank ℂ P = 42987519
  highest : ∀ (x : P) (m : ℤ), 0 < m → μ (m + 1) ω (iP x) = 0
  weightThree : ∀ x : P, μ 1 ω (iP x) = (3 : ℂ) • iP x
  vir : VirasoroRelations F ω
  translate : F.translation = μ 0 ω
  virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y)
  design : VacuumTraceDesign G ω

/-- A homogeneous weight-five primary with its odd-mode adjoint. -/
structure WeightFivePrimary (G : Grading F) (ω : V) (form : BilinForm ℂ V) (a : V) : Prop where
  mem : a ∈ G.grade 5
  weight : μ 1 ω a = (5 : ℂ) • a
  highest : ∀ m : ℤ, 0 < m → μ (m + 1) ω a = 0
  adjoint : ∀ (j : ℤ) (x y : V), form (μ j a x) y = -form x (μ (8 - j) a y)

namespace WardData

variable (H : WardData G ω form P)

include H

private theorem comm {a : V} (ha : WeightFivePrimary G ω form a) (m j : ℤ) (x : V) :
    μ (m + 1) ω (μ j a x) - μ j a (μ (m + 1) ω x) =
      (((m + 1) * (5 - 1) - j : ℤ) : ℂ) • μ (m + j) a x :=
  primary_commutator (translation_mode_of_conformal H.translate) (by rw [H.translate])
    (h := 5) (by simpa using ha.weight) ha.highest m j x

private theorem oddModes {a : V} (ha : WeightFivePrimary G ω form a) :
    OddPrimaryModes F ω form 5 a :=
  ⟨fun m j => H.comm ha m j F.vacuum, ha.adjoint⟩

private theorem conformal_mem : ω ∈ G.grade 2 :=
  H.grades.conformal_span ▸ Submodule.mem_span_singleton_self ω

private theorem vacuum_mem : F.vacuum ∈ G.grade 0 :=
  H.grades.vacuum_span ▸ Submodule.mem_span_singleton_self _

variable [FiniteDimensional ℂ P]

private theorem grade_three_row {a b : V} (ha : WeightFivePrimary G ω form a)
    (hb : WeightFivePrimary G ω form b) (block : Fin 7) (i : ℕ)
    (hw : weight block + ((i : ℤ) - 1) = 9) :
    onePoint G ha.mem hb.mem i =
      (wardCoefficient block 5 ((i : ℤ) - 1) : ℂ) * form a b := by
  have hv : μ ((i : ℤ) - 1) a b ∈ G.grade (weight block) := by
    simpa only [show (5 : ℤ) + 5 - ((i : ℤ) - 1) - 1 = weight block by omega] using
      G.mode_mem ha.mem hb.mem ((i : ℤ) - 1)
  have readout : onePoint G ha.mem hb.mem i =
      G.zeroModeTrace (weight block) (μ ((i : ℤ) - 1) a b) := by
    rw [G.zeroModeTrace_eq hv]
    apply congrArg (LinearMap.trace ℂ (G.grade 3))
    ext x
    change μ (5 + 5 - (i : ℤ) + 3 - 3 - 1) (μ ((i : ℤ) - 1) a b) x =
      μ (weight block + 3 - 3 - 1) (μ ((i : ℤ) - 1) a b) x
    rw [show (5 : ℤ) + 5 - i + 3 - 3 - 1 = weight block + 3 - 3 - 1 by omega]
  have wordTrace (q : Fin (words block).length) := by
    have hu := vacuumWord_mem_grade G H.conformal_mem H.vacuum_mem (word block q)
    have fact := certificate_wordTrace H.iP H.split H.coords H.dim H.vir H.translate H.highest
      H.weightThree H.conformal_mem H.gradeOne H.grades.vacuum_span
      (form F.vacuum) H.grades.vacuum_norm block q hu
    rw [← G.zeroModeTrace_eq hu, word_weight block q] at fact
    exact fact
  rw [readout, projected_iterate_trace H.grades ha.mem hb.mem (H.oddModes ha)
    (fun r _ j => H.comm ha r j b) hb.highest
    (fun r x => by rw [H.grades.symmetric.eq F.vacuum, H.virAdj, H.grades.symmetric.eq x])
    H.vir H.design.projection H.design.fix_vacuum H.design.commute_positive block _ (by omega)
    (G.zeroModeTrace (weight block))
    (by rw [G.zeroModeTrace_eq hv, G.zeroModeTrace_eq (H.design.map_grade hv)]
        exact H.design.trace_design block hv)
    (H.design.spanning_words block hv) wordTrace,
    show (5 - 5 - 1 : ℤ) = -1 by decide, show μ (-1) a F.vacuum = a from F.creation a,
    H.grades.symmetric.eq b a]

omit H in
/-- On grade two the zero mode of a homogeneous state is read off by skew
symmetry on the conformal vector and the norm of that vector. -/
theorem grade_two_zero_mode_coordinate {u : V} {w : ℤ} (hu : u ∈ G.grade w)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y)) :
    LinearMap.trace ℂ (G.grade 2) (G.modeBlock hu 2 2) =
      (-1 : ℂ) ^ w * form F.vacuum (μ 3 ω (μ (w - 1) ω u)) / 24 := by
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have skew := ((SkewSymmetry.skew_symmetry F u ω).1 (w - 1)).2
  let term (i : ℕ) : V := (((-1 : ℂ) ^ (w - 1 + i + 1)) / (i.factorial : ℂ)) •
    (F.translation ^ i) (μ (w - 1 + i) ω u)
  change μ (w - 1) u ω = ∑ᶠ i, term i at skew
  rw [finsum_eq_single _ 0] at skew
  swap
  · intro i hi
    have hgrade := G.mode_mem homega hu (w - 1 + i)
    rw [show (2 : ℤ) + w - (w - 1 + (i : ℤ)) - 1 = 2 - i by omega] at hgrade
    rcases lt_trichotomy i 2 with hlo | rfl | hhi
    · have heq : i = 1 := by omega
      subst i
      change μ (w - 1 + 1) ω u ∈ G.grade 1 at hgrade
      rw [gradeOne, Submodule.mem_bot] at hgrade
      change _ • (F.translation ^ (1 : ℕ)) (μ (w - 1 + 1) ω u) = 0
      rw [hgrade, map_zero, smul_zero]
    · change μ (w - 1 + 2) ω u ∈ G.grade 0 at hgrade
      rw [grades.vacuum_span, Submodule.mem_span_singleton] at hgrade
      obtain ⟨c, hc⟩ := hgrade
      have ht : (F.translation ^ (2 : ℕ)) F.vacuum = 0 := by
        rw [pow_two, Module.End.mul_apply, F.translation_vacuum, map_zero]
      change _ • (F.translation ^ (2 : ℕ)) (μ (w - 1 + 2) ω u) = 0
      rw [← hc, map_smul, ht, smul_zero, smul_zero]
    · rw [G.negative _ (by omega), Submodule.mem_bot] at hgrade
      simp [term, hgrade]
  have action : μ (w - 1) u ω = ((-1 : ℂ) ^ w) • μ (w - 1) ω u := by
    simpa [term] using skew
  have pair := virAdj 2 F.vacuum (μ (w - 1) ω u)
  change form (μ (-1) ω F.vacuum) (μ (w - 1) ω u) =
    form F.vacuum (μ 3 ω (μ (w - 1) ω u)) at pair
  rw [show μ (-1) ω F.vacuum = ω from F.creation ω] at pair
  rw [trace_of_span_singleton grades.conformal_span form (by rw [grades.conformal_norm]; norm_num)]
  change form (μ (w + 2 - 2 - 1) u ω) ω / form ω ω = _
  rw [add_sub_cancel_right, action, form.map_smul₂, smul_eq_mul, grades.conformal_norm,
    grades.symmetric.eq (μ (w - 1) ω u) ω, pair]

private def gradeTwoCoefficient (j : ℕ) : ℚ :=
  (if (9 - (j : ℤ)) % 2 = 0 then -1 else 1) *
    (wardFactor 5 j [7 - (j : ℤ), 2] : ℚ) / 24

omit [FiniteDimensional ℂ P] in
private theorem grade_two_row {a b : V} (ha : WeightFivePrimary G ω form a)
    (hb : WeightFivePrimary G ω form b) (j : ℕ) (hj : j ≤ 5) :
    LinearMap.trace ℂ (G.grade 2) (G.iterateBlock ha.mem hb.mem (j + 1) 2) =
      (gradeTwoCoefficient j : ℂ) * form a b := by
  let w : ℤ := 9 - (j : ℤ)
  have hu : μ (j : ℤ) a b ∈ G.grade w := by
    simpa only [show (5 : ℤ) + 5 - (j : ℤ) - 1 = w by dsimp [w]; omega] using
      G.mode_mem ha.mem hb.mem (j : ℤ)
  have eqBlock : G.iterateBlock ha.mem hb.mem (j + 1) 2 = G.modeBlock hu 2 2 := by
    ext x
    change μ (5 + 5 - (↑(j + 1) : ℤ) + 2 - 2 - 1) (μ ((↑(j + 1) : ℤ) - 1) a b) x =
      μ (w + 2 - 2 - 1) (μ (j : ℤ) a b) x
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [show (5 : ℤ) + 5 - ((j : ℤ) + 1) - 1 = w - 1 by dsimp [w]; omega]
  rw [eqBlock, grade_two_zero_mode_coordinate hu H.grades H.gradeOne H.virAdj]
  have ward := positiveWord_on_primary_iterate (fun r _ k => H.comm ha r k b) hb.highest
    [w - 2, 2] (by simp; dsimp [w]; omega) (j : ℤ)
  have action : μ 3 ω (μ (w - 1) ω (μ (j : ℤ) a b)) =
      (wardFactor 5 (j : ℤ) [w - 2, 2] : ℂ) • μ 9 a b := by
    simpa only [positiveWord, LinearMap.comp_apply, LinearMap.id_apply,
      show w - 2 + 1 = w - 1 by omega, show (2 : ℤ) + 1 = 3 by decide,
      show ([w - 2, 2] : List ℤ).sum + (j : ℤ) = 9 by simp; dsimp [w]; omega]
      using ward
  have top : form F.vacuum (μ 9 a b) = -form a b := by
    rw [H.grades.symmetric.eq F.vacuum, ha.adjoint,
      show (8 - 9 : ℤ) = -1 by decide, show μ (-1) a F.vacuum = a from F.creation a,
      H.grades.symmetric.eq b a]
  rw [action, map_smul, smul_eq_mul, top, neg_one_zpow_eq_ite]
  simp only [Int.even_iff, w, gradeTwoCoefficient]
  rw [show (9 : ℤ) - (j : ℤ) - 2 = 7 - (j : ℤ) by omega]
  split_ifs <;> push_cast <;> ring

omit H in
private theorem shift_one_coefficients :
    wardCoefficient 1 5 4 = 115672550 / 3 ∧
    wardCoefficient 0 5 5 = -98137075 / 3 ∧
    gradeTwoCoefficient 0 = 20 / 3 ∧ gradeTwoCoefficient 1 = -45 / 8 ∧
    gradeTwoCoefficient 2 = 55 / 12 ∧ gradeTwoCoefficient 3 = -85 / 24 ∧
    gradeTwoCoefficient 4 = 5 / 2 ∧ gradeTwoCoefficient 5 = -35 / 24 := by
  decide +kernel

/-- The two actual shift-one commutators on grades three and two, evaluated
from their ordinary zero-mode Ward traces. -/
theorem commutator_trace_weightFive_shift_one {a b : V} (ha : WeightFivePrimary G ω form a)
    (hb : WeightFivePrimary G ω form b) :
    G.shiftedCommutatorTrace ha.mem hb.mem 3 1 = (-372575 / 24 : ℂ) * form a b ∧
    G.shiftedCommutatorTrace ha.mem hb.mem 2 1 = 0 := by
  obtain ⟨_, _, _, _, z0, z1, z2, z3⟩ := one_point_scalar_table
  obtain ⟨z4, z5, c0, c1, c2, c3, c4, c5⟩ := shift_one_coefficients
  have row0 := H.grade_three_row ha hb 5 1 (by decide)
  have row1 := H.grade_three_row ha hb 4 2 (by decide)
  have row2 := H.grade_three_row ha hb 3 3 (by decide)
  have row3 := H.grade_three_row ha hb 2 4 (by decide)
  have row4 := H.grade_three_row ha hb 1 5 (by decide)
  have row5 := H.grade_three_row ha hb 0 6 (by decide)
  change onePoint G ha.mem hb.mem 1 = (wardCoefficient 5 5 0 : ℂ) * _ at row0
  change onePoint G ha.mem hb.mem 2 = (wardCoefficient 4 5 1 : ℂ) * _ at row1
  change onePoint G ha.mem hb.mem 3 = (wardCoefficient 3 5 2 : ℂ) * _ at row2
  change onePoint G ha.mem hb.mem 4 = (wardCoefficient 2 5 3 : ℂ) * _ at row3
  change onePoint G ha.mem hb.mem 5 = (wardCoefficient 1 5 4 : ℂ) * _ at row4
  change onePoint G ha.mem hb.mem 6 = (wardCoefficient 0 5 5 : ℂ) * _ at row5
  rw [z0] at row0
  rw [z1] at row1
  rw [z2] at row2
  rw [z3] at row3
  rw [z4] at row4
  rw [z5] at row5
  constructor
  · rw [G.shiftedCommutatorTrace_eq_sum (h := 5) (k := 5) (p := 5)
      ha.mem hb.mem 3 1 (by decide) (by decide)]
    change (∑ j ∈ Finset.range 6, (Nat.choose 5 j : ℂ) * onePoint G ha.mem hb.mem (j + 1)) = _
    norm_num [Finset.sum_range_succ, Nat.choose, row0, row1, row2, row3, row4, row5]
    ring
  · rw [G.shiftedCommutatorTrace_eq_sum (h := 5) (k := 5) (p := 5)
      ha.mem hb.mem 2 1 (by decide) (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose,
      H.grade_two_row ha hb 0 (by decide), H.grade_two_row ha hb 1 (by decide),
      H.grade_two_row ha hb 2 (by decide), H.grade_two_row ha hb 3 (by decide),
      H.grade_two_row ha hb 4 (by decide), H.grade_two_row ha hb 5 (by decide),
      c0, c1, c2, c3, c4, c5]
    ring

/-- The positive-shift trace of the weight-five modes on the full grade three. -/
theorem trace_weightFive_shift_one {a b : V} (ha : WeightFivePrimary G ω form a)
    (hb : WeightFivePrimary G ω form b) :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha.mem hb.mem 3 4) =
      (-372575 / 24 : ℂ) * form a b := by
  have : FiniteDimensional ℂ (G.grade 3) :=
    Module.Finite.of_surjective H.split.toLinearMap H.split.surjective
  have : FiniteDimensional ℂ (G.grade 2) :=
    H.grades.conformal_span ▸ FiniteDimensional.span_singleton ℂ ω
  obtain ⟨c₃, c₂⟩ := H.commutator_trace_weightFive_shift_one ha hb
  rw [G.trace_shift_one_grade_three ha.mem hb.mem H.gradeOne, c₃, c₂, add_zero]

/-- The zero-shift trace, with its one-point inputs supplied by the same Ward design. -/
theorem trace_weightFive_shift_zero {a b : V} (ha : WeightFivePrimary G ω form a)
    (hb : WeightFivePrimary G ω form b) :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha.mem hb.mem 3 3) =
      -82 * form a b := by
  have : FiniteDimensional ℂ (G.grade 3) :=
    Module.Finite.of_surjective H.split.toLinearMap H.split.surjective
  obtain ⟨_, _, _, z0, z1, z2, z3, z4⟩ := one_point_scalar_table
  apply trace_weightFive_pair G ha.mem hb.mem H.gradeOne H.grades (H.oddModes ha)
    (H.oddModes hb) (form a b)
  · simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub, z0, Rat.cast_neg,
      Rat.cast_div, Rat.cast_ofNat] using
      H.grade_three_row ha hb 6 0 (by decide)
  · simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub, z1,
      Rat.cast_ofNat] using
      H.grade_three_row ha hb 5 1 (by decide)
  · simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub, z2, Rat.cast_neg,
      Rat.cast_div, Rat.cast_ofNat] using
      H.grade_three_row ha hb 4 2 (by decide)
  · simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub, z3,
      Rat.cast_div, Rat.cast_ofNat] using
      H.grade_three_row ha hb 3 3 (by decide)
  · simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub, z4, Rat.cast_neg,
      Rat.cast_div, Rat.cast_ofNat] using
      H.grade_three_row ha hb 2 4 (by decide)

omit [FiniteDimensional ℂ P] in
private theorem kills_on_vacuum_word {a : V} (ha : WeightFivePrimary G ω form a)
    (m j : ℤ) (hj : 0 ≤ j) (hmj : 0 ≤ m + j) :
    μ j a (μ (m + 1) ω F.vacuum) = 0 := by
  have h := H.comm ha m j F.vacuum
  rw [show μ j a F.vacuum = 0 from F.creativity a j hj,
    show μ (m + j) a F.vacuum = 0 from F.creativity a _ hmj,
    map_zero, smul_zero, zero_sub, neg_eq_zero] at h
  exact h

omit H [FiniteDimensional ℂ P] in
private theorem positive_mode_zero_of_span {v u : V} {d : ℤ} (hv : v ∈ G.grade d)
    (hspan : G.grade d = Submodule.span ℂ {u}) (hnorm : form u u ≠ 0)
    (hpair : form v u = 0) : v = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((le_of_eq hspan) hv)
  rw [← hc, form.map_smul₂, smul_eq_mul] at hpair
  rw [← hc, (mul_eq_zero.mp hpair).resolve_right hnorm, zero_smul]

omit [FiniteDimensional ℂ P] in
private theorem primary_orthogonal (x : P) : form vacuumLine (H.iP x) = 0 := by
  change form (μ (1 - 3) ω F.vacuum) (H.iP x) = _
  rw [H.virAdj, H.highest x 3 (by decide), map_zero]

omit [FiniteDimensional ℂ P] in
private theorem iP_mem (x : P) : H.iP x ∈ G.grade 3 := by
  have hx := (H.split (x, 0)).property
  simpa only [H.coords, zero_smul, add_zero] using hx

omit [FiniteDimensional ℂ P] in
private theorem vacuum_line_pair (z : P × ℂ) :
    form (H.split z : V) vacuumLine = z.2 * 96 := by
  have norm : form vacuumLine vacuumLine = 96 := by
    have adj := H.virAdj 3 F.vacuum vacuumLine
    change form vacuumLine vacuumLine = form F.vacuum (μ 4 ω vacuumLine) at adj
    rw [adj, C48PrimaryGradeThree.mode_three_descendant H.vir,
      map_smul, H.grades.vacuum_norm, smul_eq_mul, mul_one]
  have orth : form (H.iP z.1) vacuumLine = 0 :=
    (H.grades.symmetric.eq _ _).trans (H.primary_orthogonal z.1)
  rw [H.coords, form.map_add₂, form.map_smul₂, orth, zero_add, norm, smul_eq_mul]

omit [FiniteDimensional ℂ P] in
private theorem primary_of_vacuum_orthogonal (v : G.grade 3)
    (h : form (v : V) vacuumLine = 0) : ∃ y : P, (v : V) = H.iP y := by
  let z := H.split.symm v
  have hz : H.split z = v := H.split.apply_symm_apply v
  have hval := congrArg (fun t : G.grade 3 => (t : V)) hz
  have vac := (congrArg (fun t : V => form t vacuumLine) hval).trans h
  have hscaled : z.2 * 96 = 0 := (H.vacuum_line_pair z).symm.trans vac
  have hcoord : z.2 = 0 := (mul_eq_zero.mp hscaled).resolve_right (by norm_num)
  refine ⟨z.1, hval.symm.trans ((H.coords z).trans ?_)⟩
  rw [hcoord, zero_smul, add_zero]

omit [FiniteDimensional ℂ P] in
private theorem mode_four_primary {a : V} (ha : WeightFivePrimary G ω form a) (x : P) :
    ∃ y : P, μ 4 a (H.iP x) = H.iP y := by
  let v := G.modeBlock ha.mem 3 3 (H.split (x, 0))
  have vval : (v : V) = μ 4 a (H.iP x) := by
    change μ (5 + 3 - 3 - 1) a (H.split (x, 0)) = _
    rw [show (5 + 3 - 3 - 1 : ℤ) = 4 by decide, H.coords]
    simp only [zero_smul, add_zero]
  have kill : μ 4 a vacuumLine = 0 := by
    simpa only [show (-3 + 1 : ℤ) = -2 by decide] using
      H.kills_on_vacuum_word ha (-3) 4 (by decide) (by decide)
  have pair : form (v : V) vacuumLine = 0 := by
    rw [vval]
    calc
      _ = -form (H.iP x) (μ (8 - 4) a vacuumLine) := ha.adjoint 4 (H.iP x) vacuumLine
      _ = 0 := by rw [show (8 - 4 : ℤ) = 4 by decide, kill, map_zero, neg_zero]
  obtain ⟨y, hy⟩ := H.primary_of_vacuum_orthogonal v pair
  exact ⟨y, vval.symm.trans hy⟩

omit [FiniteDimensional ℂ P] in
private theorem raised_decomposition {a : V} (ha : WeightFivePrimary G ω form a) (x : P) :
    let q := μ 3 a (H.iP x) - (5 / 6 : ℂ) • μ 0 ω (μ 4 a (H.iP x))
    q ∈ G.grade 4 ∧ ∀ r : ℤ, 0 < r → μ (r + 1) ω q = 0 := by
  let v := μ 3 a (H.iP x)
  let z := μ 4 a (H.iP x)
  obtain ⟨y, hy⟩ := H.mode_four_primary ha x
  have hz : z = H.iP y := hy
  have hv : v ∈ G.grade 4 := G.mode_mem ha.mem (H.iP_mem x) 3
  have hd : μ 0 ω z ∈ G.grade 4 := by
    rw [hz]
    exact G.mode_mem H.conformal_mem (H.iP_mem y) 0
  refine ⟨(G.grade 4).sub_mem hv ((G.grade 4).smul_mem _ hd), ?_⟩
  intro r hr
  change μ (r + 1) ω (v - (5 / 6 : ℂ) • μ 0 ω z) = 0
  have up := H.comm ha r 3 (H.iP x)
  rw [H.highest x r hr, map_zero, sub_zero] at up
  have down := H.vir r (-1) z
  have hzpos := H.highest y r hr
  rw [← hz] at hzpos
  have hcen : central r (-1) = 0 := by
    unfold central
    split_ifs with h
    · have hr1 : r = 1 := by omega
      subst r
      decide
    · rfl
  rw [hcen, Int.cast_zero, zero_smul, add_zero, hzpos, map_zero, zero_add,
    show (-1 : ℤ) + 1 = 0 by decide, show r + (-1) + 1 = r by omega] at down
  rw [map_sub, map_smul, down]
  obtain rfl | rfl | rfl | rfl | hbig : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ 4 < r := by omega
  · change μ 2 ω v - (5 / 6 : ℂ) • (((1 - -1 : ℤ) : ℂ) • μ 1 ω z) = 0
    change μ 2 ω v = (5 : ℂ) • z at up
    have wt : μ 1 ω z = (3 : ℂ) • z := by rw [hz, H.weightThree]
    rw [up, wt, smul_smul, smul_smul]
    norm_num
  · have hv₅ : μ 5 a (H.iP x) ∈ G.grade 2 := G.mode_mem ha.mem (H.iP_mem x) 5
    have kill : μ 3 a ω = 0 := by
      have h := H.kills_on_vacuum_word ha (-2) 3 (by decide) (by decide)
      change μ 3 a (μ (-1) ω F.vacuum) = 0 at h
      rwa [show μ (-1) ω F.vacuum = ω from F.creation ω] at h
    have pair : form (μ 5 a (H.iP x)) ω = 0 := by
      rw [ha.adjoint, show (8 - 5 : ℤ) = 3 by decide, kill, map_zero, neg_zero]
    have h₅ := positive_mode_zero_of_span hv₅ H.grades.conformal_span
      (by rw [H.grades.conformal_norm]; norm_num) pair
    change μ 3 ω v = (9 : ℂ) • μ 5 a (H.iP x) at up
    have hz₂ : μ 2 ω z = 0 := by rw [hz]; exact H.highest y 1 (by decide)
    rw [show (2 + 1 : ℤ) = 3 by decide, up, h₅, hz₂]
    simp only [smul_zero, sub_zero]
  · have hv₆ : μ 6 a (H.iP x) ∈ G.grade 1 := G.mode_mem ha.mem (H.iP_mem x) 6
    have h₆ : μ 6 a (H.iP x) = 0 := by simpa only [H.gradeOne, Submodule.mem_bot] using hv₆
    change μ 4 ω v = (13 : ℂ) • μ 6 a (H.iP x) at up
    have hz₃ : μ 3 ω z = 0 := by rw [hz]; exact H.highest y 2 (by decide)
    rw [show (3 + 1 : ℤ) = 4 by decide, up, h₆, hz₃]
    simp only [smul_zero, sub_zero]
  · have hv₇ : μ 7 a (H.iP x) ∈ G.grade 0 := G.mode_mem ha.mem (H.iP_mem x) 7
    have pair : form (μ 7 a (H.iP x)) F.vacuum = 0 := by
      rw [ha.adjoint, show (8 - 7 : ℤ) = 1 by decide,
        show μ 1 a F.vacuum = 0 from F.creativity a 1 (by decide), map_zero, neg_zero]
    have h₇ := positive_mode_zero_of_span hv₇ H.grades.vacuum_span
      (by rw [H.grades.vacuum_norm]; norm_num) pair
    change μ 5 ω v = (17 : ℂ) • μ 7 a (H.iP x) at up
    have hz₄ : μ 4 ω z = 0 := by rw [hz]; exact H.highest y 3 (by decide)
    rw [show (4 + 1 : ℤ) = 5 by decide, up, h₇, hz₄]
    simp only [smul_zero, sub_zero]
  · have hv' : μ (r + 1) ω v ∈ G.grade (4 - r) := by
      have hmem := G.mode_mem H.conformal_mem hv (r + 1)
      rwa [show (2 : ℤ) + 4 - (r + 1) - 1 = 4 - r by omega] at hmem
    have hv0 : μ (r + 1) ω v = 0 := by
      have hbot : G.grade (4 - r) = ⊥ := G.negative (4 - r) (by omega)
      have hz := (le_of_eq hbot) hv'
      simpa only [Submodule.mem_bot] using hz
    have hz0 : μ r ω z = 0 := by
      rw [hz, ← show r - 1 + 1 = r by omega]
      exact H.highest y (r - 1) (by omega)
    rw [hv0, hz0, smul_zero, smul_zero, sub_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem dual_sum_eq_neg_trace (basis : Module.Basis ι ℂ P)
    (hn : (form.comp H.iP H.iP).Nondegenerate)
    {a b : V} (ha : WeightFivePrimary G ω form a) (hb : WeightFivePrimary G ω form b)
    (d : ℤ) (hlo : 3 ≤ d) (hhi : d ≤ 4) :
    (∑ i, form (μ (7 - d) a (H.iP ((form.comp H.iP H.iP).dualBasis hn basis i)))
      (μ (7 - d) b (H.iP (basis i)))) =
      -LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha.mem hb.mem 3 d) := by
  let s := form.comp H.iP H.iP
  have symm : s.IsSymm := ⟨fun x y => H.grades.symmetric.eq _ _⟩
  have coordinate (p : P) (i : ι) : s (s.dualBasis hn basis i) p = basis.repr p i := by
    rw [symm.eq, ← BilinForm.dualBasis_repr_apply hn, BilinForm.dualBasis_dualBasis hn symm]
  let T := G.modeProduct ha.mem hb.mem 3 d
  let C := H.split.symm.conj T
  let C₁ := (LinearMap.fst ℂ P ℂ).comp (C.comp (LinearMap.inl ℂ P ℂ))
  have eval (x : P × ℂ) : (H.split (C x) : V) = μ (d + 1) a (μ (7 - d) b (H.split x)) := by
    change (H.split (H.split.symm (T (H.split x))) : V) = _
    rw [H.split.apply_symm_apply]
    change μ (5 + d - 3 - 1) a (μ (5 + 3 - d - 1) b (H.split x)) = _
    rw [show 5 + d - 3 - 1 = d + 1 by omega, show 5 + 3 - d - 1 = 7 - d by omega]
  have kill : μ (7 - d) b vacuumLine = 0 := by
    simpa only [show (-3 + 1 : ℤ) = -2 by decide] using
      H.kills_on_vacuum_word hb (-3) (7 - d) (by omega) (by omega)
  have line : C.comp (LinearMap.inr ℂ P ℂ) = 0 := by
    apply LinearMap.ext
    intro c
    apply H.split.injective
    apply Subtype.ext
    simp only [LinearMap.zero_apply, map_zero, Submodule.coe_zero]
    change (H.split (C (0, c)) : V) = 0
    simp [eval, H.coords, kill]
  have trace : LinearMap.trace ℂ (G.grade 3) T = LinearMap.trace ℂ P C₁ := by
    rw [← LinearMap.trace_conj' T H.split.symm]
    change LinearMap.trace ℂ (P × ℂ) C = _
    rw [trace_prod_diagonal, line, LinearMap.comp_zero, map_zero, add_zero]
  change _ = -LinearMap.trace ℂ (G.grade 3) T
  rw [trace, LinearMap.trace_eq_matrix_trace ℂ basis, Matrix.trace, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha.adjoint, show 8 - (7 - d) = d + 1 by omega]
  congr 1
  have orth : form (H.iP ((form.comp H.iP H.iP).dualBasis hn basis i)) vacuumLine = 0 :=
    (H.grades.symmetric.eq _ _).trans (H.primary_orthogonal _)
  rw [← show (H.split (basis i, 0) : V) = H.iP (basis i) by simp [H.coords],
    ← eval, H.coords, map_add, map_smul, orth, smul_zero, add_zero,
    Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact coordinate (C₁ (basis i)) i

/-- The mixed-channel covariance on the actual weight-four primary subspace.
The only removed component of the raised vector is `(5/6) L₋₁ r₄u`.
The projection is specified by its pairing with every weight-four primary. -/
theorem weightFive_gradeFour_covariance (basis : Module.Basis ι ℂ P)
    (hn : (form.comp H.iP H.iP).Nondegenerate)
    {a b : V} (ha : WeightFivePrimary G ω form a) (hb : WeightFivePrimary G ω form b)
    (π₄ : G.grade 4 →ₗ[ℂ] C48EvenPrimaryTrace.weightFourPrimary G ω)
    (hn₄ : ((form.restrict (G.grade 4)).restrict
      (C48EvenPrimaryTrace.weightFourPrimary G ω)).Nondegenerate)
    (orthogonal : ∀ (v : G.grade 4) (q : C48EvenPrimaryTrace.weightFourPrimary G ω),
      form ((π₄ v : G.grade 4) : V) (q.val : V) = form (v : V) (q.val : V)) :
    (∑ i, form
      (π₄ (G.modeBlock ha.mem 3 4
        (H.split ((form.comp H.iP H.iP).dualBasis hn basis i, 0)))).val.val
      (π₄ (G.modeBlock hb.mem 3 4 (H.split (basis i, 0)))).val.val) =
      (364375 / 24 : ℂ) * form a b := by
  let raised (c : V) (x : P) := μ 3 c (H.iP x)
  let z (c : V) (x : P) := μ 4 c (H.iP x)
  let prim (c : V) (x : P) := raised c x - (5 / 6 : ℂ) • μ 0 ω (z c x)
  have project {c : V} (hc : WeightFivePrimary G ω form c) (x : P) :
      ((π₄ (G.modeBlock hc.mem 3 4 (H.split (x, 0))) : G.grade 4) : V) = prim c x := by
    obtain ⟨hm, hprim⟩ := H.raised_decomposition hc x
    let q : C48EvenPrimaryTrace.weightFourPrimary G ω := ⟨⟨prim c x, hm⟩, by
      rw [C48EvenPrimaryTrace.weightFourPrimary, Submodule.mem_iInf]
      intro r
      exact LinearMap.mem_ker.mpr (hprim r.val r.property)⟩
    let v := G.modeBlock hc.mem 3 4 (H.split (x, 0))
    have hv : (v : V) = raised c x := by
      change μ 3 c (H.split (x, 0)) = _
      simp [raised, H.coords]
    have eq : π₄ v - q = 0 := by
      apply hn₄.1
      intro p
      have hp : μ 2 ω (p.val : V) = 0 := by
        have h := p.property
        change p.val ∈ C48EvenPrimaryTrace.weightFourPrimary G ω at h
        unfold C48EvenPrimaryTrace.weightFourPrimary at h
        exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp h ⟨1, by decide⟩)
      rw [map_sub, LinearMap.sub_apply]
      change form ((π₄ v : G.grade 4) : V) (p.val : V) -
        form (prim c x) (p.val : V) = 0
      rw [orthogonal, hv]
      dsimp only [prim]
      rw [form.map_sub₂, form.map_smul₂, show (0 : ℤ) = 1 - 1 by decide, H.virAdj,
        show (1 + 1 : ℤ) = 2 by decide, hp, map_zero, smul_zero, sub_zero, sub_self]
    exact congrArg (fun p : C48EvenPrimaryTrace.weightFourPrimary G ω => (p.val : V))
      (sub_eq_zero.mp eq)
  have pair (x y : P) : form (raised a x) (raised b y) =
      form (prim a x) (prim b y) + (25 / 6 : ℂ) * form (z a x) (z b y) := by
    obtain ⟨_, pa⟩ := H.raised_decomposition ha x
    obtain ⟨_, pb⟩ := H.raised_decomposition hb y
    have la : μ 2 ω (prim a x) = 0 := pa 1 (by decide)
    have lb : μ 2 ω (prim b y) = 0 := pb 1 (by decide)
    obtain ⟨q, hq⟩ := H.mode_four_primary hb y
    have gram : μ 2 ω (μ 0 ω (z b y)) = (6 : ℂ) • z b y := by
      change z b y = H.iP q at hq
      rw [hq]
      have h := H.vir 1 (-1) (H.iP q)
      have hq₂ : μ 2 ω (H.iP q) = 0 := H.highest q 1 (by decide)
      norm_num [central, hq₂, H.weightThree, smul_smul] at h
      exact h
    have descend (x y : V) : form (μ 0 ω x) y = form x (μ 2 ω y) := H.virAdj 1 x y
    have orthA : form (prim a x) (μ 0 ω (z b y)) = 0 := by
      rw [H.grades.symmetric.eq (prim a x), descend, la, map_zero]
    have orthB : form (μ 0 ω (z a x)) (prim b y) = 0 := by rw [descend, lb, map_zero]
    have split (c : V) (u : P) : raised c u = prim c u + (5 / 6 : ℂ) • μ 0 ω (z c u) :=
      (sub_add_cancel _ _).symm
    rw [split a x, split b y, form.map_add₂, form.map_smul₂, map_add, map_add, map_smul,
      map_smul, orthA, orthB, descend, gram, map_smul]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
    ring
  have raisedTrace := H.dual_sum_eq_neg_trace basis hn ha hb 4 (by decide) (by decide)
  rw [H.trace_weightFive_shift_one ha hb] at raisedTrace
  have zeroTrace := H.dual_sum_eq_neg_trace basis hn ha hb 3 (by decide) (by decide)
  rw [H.trace_weightFive_shift_zero ha hb] at zeroTrace
  simp_rw [project ha, project hb]
  change (∑ i, form (prim a ((form.comp H.iP H.iP).dualBasis hn basis i)) (prim b (basis i))) = _
  have total := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ)
    (fun i _ => pair ((form.comp H.iP H.iP).dualBasis hn basis i) (basis i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  change _ = _ + (25 / 6 : ℂ) *
    (∑ i, form (μ 4 a (H.iP ((form.comp H.iP H.iP).dualBasis hn basis i)))
      (μ 4 b (H.iP (basis i)))) at total
  change (∑ i, form (μ 4 a (H.iP ((form.comp H.iP H.iP).dualBasis hn basis i)))
    (μ 4 b (H.iP (basis i)))) = _ at zeroTrace
  rw [zeroTrace] at total
  change (∑ i, form (μ 3 a (H.iP ((form.comp H.iP H.iP).dualBasis hn basis i)))
    (μ 3 b (H.iP (basis i)))) = _ at total
  change (∑ i, form (μ 3 a (H.iP ((form.comp H.iP H.iP).dualBasis hn basis i)))
    (μ 3 b (H.iP (basis i)))) = _ at raisedTrace
  rw [raisedTrace] at total
  linear_combination -total

#print axioms commutator_trace_weightFive_shift_one
#print axioms trace_weightFive_shift_one
#print axioms trace_weightFive_shift_zero
#print axioms weightFive_gradeFour_covariance

end WardData

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryCovariance
