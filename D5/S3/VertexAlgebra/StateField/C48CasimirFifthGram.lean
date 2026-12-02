/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirFifthGram
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48CasimirFifthGram
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The fifth ordinary Casimir Gram gives spanning by projected lower products. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirOrdinaryGram

/-! The fifth ordinary crossing scalar and Gram identity are due to lexa-ms,
C48CasimirTrace.lean at `7f6ae0509112399e778a4d31e90b106e2aa3162d`. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirFifthGram

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary)
open C48CasimirTrace (casimir primary_mem_grade_three)
open C48VacuumWard (descendantLevel)
open C48CrossingCoefficients (crossingDropWeight)
open C48CasimirOrdinaryGram (crossingVacuumScalarThroughTen
  crossing_vacuum_casimir_pair_through_ten ordinary_crossing_gram)
open BorcherdsPermutations (modesOfStateField)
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

/-- The fifth symmetric coordinate divided by the external pairing when
the weight-ten Casimir is a vacuum descendant. -/
def fifthCrossingScalar (p : ℂ) : ℂ :=
  -p * (p - 4) * (12859 * p ^ 3 - 144814 * p ^ 2 + 541669 * p - 671754) / 1440

/-- The weight-ten crossing scalar is nonzero at every integral external
weight at least five. -/
theorem fifthCrossingScalar_ne_zero (p : ℕ) (hp : 5 ≤ p) :
    fifthCrossingScalar (p : ℂ) ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  have positive : 0 < (12859 * n ^ 3 + 48071 * n ^ 2 + 57954 * n + 23616 : ℕ) :=
    by positivity
  have cubic : (12859 * (n : ℂ) ^ 3 + 48071 * (n : ℂ) ^ 2 + 57954 * (n : ℂ) + 23616) ≠ 0 :=
    by exact_mod_cast positive.ne'
  have extWeight : ((5 + n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 5 + n ≠ 0 by omega)
  have drop : (1 : ℂ) + (n : ℂ) ≠ 0 := by exact_mod_cast (show 1 + n ≠ 0 by omega)
  rw [show fifthCrossingScalar ((5 + n : ℕ) : ℂ) =
      -((5 + n : ℕ) : ℂ) * (1 + (n : ℂ)) *
        (12859 * (n : ℂ) ^ 3 + 48071 * (n : ℂ) ^ 2 + 57954 * (n : ℂ) + 23616) / 1440 by
    unfold fifthCrossingScalar
    push_cast
    ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr extWeight) drop) cubic) (by norm_num)

/-- The fifth symmetric coefficient is the fifth binomial combination of
the vacuum scalars in weights five through ten. -/
theorem fifth_crossing_binomial (p : ℂ) :
    crossingVacuumScalarThroughTen p 5 + 5 * crossingVacuumScalarThroughTen p 6 +
      10 * crossingVacuumScalarThroughTen p 7 + 10 * crossingVacuumScalarThroughTen p 8 +
      5 * crossingVacuumScalarThroughTen p 9 + crossingVacuumScalarThroughTen p 10 =
        fifthCrossingScalar p := by
  norm_num [crossingVacuumScalarThroughTen, C48CasimirOrdinaryGram.crossingVacuumScalar,
    fifthCrossingScalar, Nat.choose]
  ring

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The weight-ten vacuum Casimir gives the all-weight Gram using only
intermediate grades at least two below the external weight. -/
theorem all_weight_ordinary_gram_drop_two (p : ℕ) (hp : 5 ≤ p) {x y : V}
    (xGrade : x ∈ G.grade p) (weight : μ 1 ω x = (p : ℂ) • x)
    (hx : ∀ r > (0 : ℤ), μ (r + 1) ω x = 0)
    (hy : ∀ r > (0 : ℤ), μ (r + 1) ω y = 0)
    (ten : casimir F 10 iP b hs ∈ descendantLevel F ω F.vacuum 10) :
    (∑ k ∈ Finset.Ico 3 (p - 1), crossingDropWeight 5 (p - k) *
      ∑ a, form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) x)
        (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) y)) =
      -fifthCrossingScalar (p : ℂ) * form x y := by
  have raw := ordinary_crossing_gram vir grades gradeOne iP primaryRange b hs translate
    weightThree pairing adjP p 5 (by decide) hp xGrade hx (y := y)
  rw [show p - 5 + 4 = p - 1 by omega] at raw
  have vacuum (j : Fin 11) :
      form (μ ((j.val : ℤ) - 1) (casimir F j.val iP b hs) x) y =
        crossingVacuumScalarThroughTen (p : ℂ) j * form x y :=
    crossing_vacuum_casimir_pair_through_ten vir grades gradeOne iP primaryRange b hs dim
      translate weightThree pairing virAdj adjP j ten p weight hx hy
  have read5 := vacuum 5
  have read6 := vacuum 6
  have read7 := vacuum 7
  have read8 := vacuum 8
  have read9 := vacuum 9
  have read10 := vacuum 10
  have readout :
      (∑ j ∈ Finset.range 6, (Nat.choose 5 j : ℂ) *
        form (μ (9 - (j : ℤ)) (casimir F (10 - (j : ℤ)) iP b hs) x) y) =
        fifthCrossingScalar (p : ℂ) * form x y := by
    norm_num [Finset.sum_range_succ, Nat.choose] at read5 read6 read7 read8 read9 read10 ⊢
    rw [read5, read6, read7, read8, read9, read10, ← fifth_crossing_binomial]
    ring
  change _ = -(∑ j ∈ Finset.range 6, (Nat.choose 5 j : ℂ) *
    form (μ (9 - (j : ℤ)) (casimir F (10 - (j : ℤ)) iP b hs) x) y) at raw
  rwa [readout, ← neg_mul] at raw

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- Projected products of the weight-three basis with grades `3 ≤ k ≤ p - 2`
span a nondegenerate grade-`p` primary subspace under a pairing-preserving
projection. The inverse fifth scalar gives an explicit reconstruction. -/
theorem all_weight_lower_products_span_drop_two
    (p : ℕ) (hp : 5 ≤ p) (H : Submodule ℂ V) (grade : H ≤ G.grade p)
    (weight : ∀ x : H, μ 1 ω (x : V) = (p : ℂ) • (x : V))
    (highest : ∀ (x : H) (r : ℤ), 0 < r → μ (r + 1) ω (x : V) = 0)
    (nondegenerate : (form.restrict H).Nondegenerate)
    (ten : casimir F 10 iP b hs ∈ descendantLevel F ω F.vacuum 10)
    (project : G.grade p →ₗ[ℂ] H)
    (pair_project : ∀ (v : G.grade p) (y : H),
      form (project v : V) (y : V) = form (v : V) (y : V)) :
    Submodule.span ℂ {z : H | ∃ k ∈ Finset.Ico 3 (p - 1), ∃ (a : ι) (w : G.grade k),
      project (G.modeBlock (primary_mem_grade_three iP primaryRange (b a)) k p w) = z} = ⊤ := by
  let products : Set H := {z : H | ∃ k ∈ Finset.Ico 3 (p - 1), ∃ (a : ι) (w : G.grade k),
    project (G.modeBlock (primary_mem_grade_three iP primaryRange (b a)) k p w) = z}
  change Submodule.span ℂ products = ⊤
  apply top_unique
  intro x _
  let gradedX : G.grade p := ⟨(x : V), grade x.property⟩
  let lower (k : ℕ) (a : ι) : G.grade k :=
    G.modeBlock (primary_mem_grade_three iP primaryRange (s.dualBasis hs b a)) p k gradedX
  let product (k : ℕ) (a : ι) : H :=
    project (G.modeBlock (primary_mem_grade_three iP primaryRange (b a)) k p (lower k a))
  let total : H :=
    ∑ k ∈ Finset.Ico 3 (p - 1), crossingDropWeight 5 (p - k) • ∑ a, product k a
  have pair (k : ℕ) (a : ι) (y : H) :
      (form.restrict H) (product k a) y =
        -form (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (s.dualBasis hs b a)) (x : V))
          (μ ((p : ℤ) + 2 - (k : ℤ)) (iP (b a)) (y : V)) := by
    change form (product k a : V) (y : V) = _
    dsimp only [product]
    rw [pair_project]
    change form (μ (3 + (k : ℤ) - (p : ℤ) - 1) (iP (b a))
      (μ (3 + (p : ℤ) - (k : ℤ) - 1) (iP (s.dualBasis hs b a)) (x : V))) (y : V) = _
    rw [adjP, show 4 - (3 + (k : ℤ) - (p : ℤ) - 1) = (p : ℤ) + 2 - k by omega,
      show 3 + (p : ℤ) - (k : ℤ) - 1 = (p : ℤ) + 2 - k by omega]
  have reconstruct : total = fifthCrossingScalar (p : ℂ) • x := by
    apply sub_eq_zero.mp
    apply nondegenerate.1
    intro y
    have gram := all_weight_ordinary_gram_drop_two vir grades gradeOne iP primaryRange b hs dim
      translate weightThree pairing virAdj adjP p hp (grade x.property) (weight x)
      (highest x) (highest y) ten
    simp only [(form.restrict H).map_sub₂, (form.restrict H).map_smul₂, total, map_sum,
      LinearMap.sum_apply, smul_eq_mul, pair, Finset.sum_neg_distrib, mul_neg]
    change -(∑ k ∈ Finset.Ico 3 (p - 1), _) -
      fifthCrossingScalar (p : ℂ) * form (x : V) (y : V) = 0
    rw [gram, neg_mul, neg_neg, sub_self]
  have total_mem : total ∈ Submodule.span ℂ products := by
    apply Submodule.sum_mem
    intro k hk
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro a _
    exact Submodule.subset_span ⟨k, hk, a, lower k a, rfl⟩
  rw [reconstruct] at total_mem
  have recovered := Submodule.smul_mem (Submodule.span ℂ products)
    (fifthCrossingScalar (p : ℂ))⁻¹ total_mem
  simpa only [smul_smul, inv_mul_cancel₀ (fifthCrossingScalar_ne_zero p hp), one_smul]
    using recovered

#print axioms fifthCrossingScalar
#print axioms fifthCrossingScalar_ne_zero
#print axioms fifth_crossing_binomial
#print axioms all_weight_ordinary_gram_drop_two
#print axioms all_weight_lower_products_span_drop_two

run_cmd do
  for name in [``fifthCrossingScalar, ``fifthCrossingScalar_ne_zero, ``fifth_crossing_binomial,
      ``all_weight_ordinary_gram_drop_two, ``all_weight_lower_products_span_drop_two] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48CasimirFifthGram
