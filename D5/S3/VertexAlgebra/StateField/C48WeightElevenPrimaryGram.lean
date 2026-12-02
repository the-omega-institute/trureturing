/- GID: D5/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48WeightElevenPrimaryGram
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The polarized weight-eleven primary Gram from the eighth ordinary commutator. -/

import D5.S3.VertexAlgebra.StateField.C48WeightElevenDescendant
import D5.S3.VertexAlgebra.StateField.C48WeightNineCommutatorGram
import Batteries.Tactic.OpenPrivate

/-! The negative intermediate grade kills the reversed product. Subtract the
actual level-two weight-nine component and a common Virasoro descendant
combination of weight-three primaries before normalizing the primary trace. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48WeightElevenPrimaryGram

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations)
open C48WeightNinePrimaryRank (primarySpace)
open C48VacuumWard (descendant positiveWord)
open C48WeightElevenDescendant (descendantProjection weight_eleven_primary_subtraction)
open C48WeightNineCommutatorGram (projectedCasimirFive)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

open private primaryThreeGram primaryThreeGram_pair descendant_adjoint from
  D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryTrace
open private injective_and_nondegenerate_range from
  D5.S3.VertexAlgebra.StateField.C48WeightNineCommutatorGram
open private descendantProjection_apply from
  D5.S3.VertexAlgebra.StateField.C48WeightElevenDescendant

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V} {B : BilinForm ℂ V}

local notation "P[" n "]" => primarySpace G ω n
local notation "μ" => modesOfStateField F.stateField

private def primaryInGrade (n : ℕ) : P[n] →ₗ[ℂ] G.grade n :=
  Submodule.inclusion fun _ h => h.1

/-- Compression of the ordinary commutator [K₁₉,K₃] to the weight-three primaries. -/
def compressedEighth (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3]) : Module.End ℂ P[3] :=
  π₃.comp ((G.modeProduct K.property.1 K.property.1 3 11 -
    G.modeProduct K.property.1 K.property.1 3 (-5)).comp (primaryInGrade 3))

/-- The actual third mode of K followed by the weight-eleven primary projection. -/
def projectedCasimirThree (K : P[12]) (π₁₁ : G.grade 11 →ₗ[ℂ] P[11]) : P[3] →ₗ[ℂ] P[11] :=
  π₁₁.comp ((G.modeBlock K.property.1 3 11).comp (primaryInGrade 3))

variable (K : primarySpace G ω 12) (π₃ : G.grade 3 →ₗ[ℂ] primarySpace G ω 3)
  (π₉ : G.grade 9 →ₗ[ℂ] primarySpace G ω 9) (π₁₁ : G.grade 11 →ₗ[ℂ] primarySpace G ω 11)

set_option maxHeartbeats 4000000 in
-- Elaborate the nested homogeneous mode restrictions.
/-- The actual reversed product vanishes and even-primary adjunction turns the
eighth compressed commutator into the polarized raw Gram. -/
theorem raw_gram_of_eighth
    (pairs : ∀ (v : G.grade 3) (a : P[3]), B (π₃ v : V) (a : V) = B (v : V) (a : V))
    (adjK : ∀ x y : V, B (μ 19 (K : V) x) y = B x (μ 3 (K : V) y))
    (a b : P[3]) :
    B (μ 3 (K : V) (a : V)) (μ 3 (K : V) (b : V)) =
      B (compressedEighth (G := G) (ω := ω) K π₃ a : V) (b : V) := by
  have negGrade := G.mode_mem K.property.1 a.property.1 19
  change μ 19 (K : V) (a : V) ∈ G.grade (-5) at negGrade
  rw [G.negative (-5) (by decide), Submodule.mem_bot] at negGrade
  let v := (G.modeProduct K.property.1 K.property.1 3 11 -
    G.modeProduct K.property.1 K.property.1 3 (-5)) (primaryInGrade 3 a)
  have hv : (v : V) = μ 19 (K : V) (μ 3 (K : V) (a : V)) := by
    change μ 19 (K : V) (μ 3 (K : V) (a : V)) -
      μ 3 (K : V) (μ 19 (K : V) (a : V)) = _
    rw [negGrade, map_zero, sub_zero]
  change _ = B (π₃ v : V) (b : V)
  rw [pairs, hv, adjK]

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω B)
  (adjoint : ∀ (r : ℤ) (x y : V),
    B (modesOfStateField F.stateField (1 - r) ω x) y =
      B x (modesOfStateField F.stateField (r + 1) ω y))

set_option maxHeartbeats 4000000 in
-- Elaborate the finite sums of actual Virasoro words.
include vir grades adjoint in
/-- Any finite common linear combination of level-eight creation words on
weight-three primaries has a scalar polarized Gram. -/
theorem level_eight_descendant_gram {J : Type*} [Fintype J]
    (word : J → List ℤ) (c : J → ℂ)
    (level : ∀ j, (word j).sum = 8 ∧ ∀ r ∈ word j, 0 < r) :
    ∃ s : ℂ, ∀ a b : P[3],
      B (∑ j, c j • descendant F ω (a : V) (word j))
        (∑ j, c j • descendant F ω (b : V) (word j)) =
        s * B (a : V) (b : V) := by
  refine ⟨∑ i, ∑ j, c i * c j * (primaryThreeGram (word i) (word j) : ℂ), ?_⟩
  intro a b
  have gram (i j : J) :
      B (descendant F ω (a : V) (word i)) (descendant F ω (b : V) (word j)) =
        (primaryThreeGram (word i) (word j) : ℂ) * B (a : V) (b : V) := by
    exact (descendant_adjoint (F := F) (ω := ω) (form := B) adjoint (word i)
      (a : V) (descendant F ω (b : V) (word j))).trans
      (primaryThreeGram_pair (F := F) (G := G) (ω := ω) (form := B) vir grades adjoint
        (a : V) (b : V) a.property.2.2 b.property.2.2 b.property.2.1
        (word i) (word j) (level j).2)
  rw [BilinForm.sum_left, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [BilinForm.smul_left, BilinForm.sum_right, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [BilinForm.smul_right, gram i j]
  ring

set_option maxHeartbeats 4000000 in
-- Elaborate the dependent primary-space coercions.
include adjoint in
private theorem descendant_pair_primary (rs : List ℤ) (hne : rs ≠ [])
    (positive : ∀ r ∈ rs, 0 < r) (x : V) (p : P[11]) :
    B (descendant F ω x rs) (p : V) = 0 := by
  cases rs with
  | nil => exact (hne rfl).elim
  | cons r rs =>
    rw [descendant, adjoint r, p.property.2.2 r (positive r (by simp)), map_zero]

set_option maxHeartbeats 4000000 in
-- Elaborate the actual level-two projection.
include adjoint in
private theorem level_two_pair_primary (a : P[3]) (p : P[11]) :
    B (descendantProjection K π₉ a) (p : V) = 0 := by
  rw [descendantProjection_apply, BilinForm.add_left, BilinForm.smul_left,
    BilinForm.smul_left]
  have two (x : V) : B (μ (-1) ω x) (p : V) = 0 := by
    rw [show (-1 : ℤ) = 1 - 2 by decide, adjoint, p.property.2.2 2 (by decide), map_zero]
  have one (x : V) : B (μ 0 ω x) (p : V) = 0 := by
    rw [show (0 : ℤ) = 1 - 1 by decide, adjoint, p.property.2.2 1 (by decide), map_zero]
  rw [two, one, mul_zero, mul_zero, add_zero]

set_option maxHeartbeats 4000000 in
-- Elaborate the dependent primary-space projections and polarized products.
include vir grades adjoint in
/-- The scalar eighth readout, the weight-nine Gram and the actual Virasoro
decomposition give the polarized weight-eleven Gram. The primary trace is
supplied as a basis/dual-basis contraction of the projected third mode. -/
theorem projectedCasimirThree_gram {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
    (translate : F.translation = μ 0 ω)
    (projectThree : ∀ (v : G.grade 3) (a : P[3]), B (π₃ v : V) (a : V) = B (v : V) (a : V))
    (projectNine : ∀ (v : G.grade 9) (p : P[9]), B (π₉ v : V) (p : V) = B (v : V) (p : V))
    (projectEleven : ∀ (v : G.grade 11) (p : P[11]), B (π₁₁ v : V) (p : V) = B (v : V) (p : V))
    (adjK : ∀ x y : V, B (μ 19 (K : V) x) y = B x (μ 3 (K : V) y))
    (scalar : ∃ s : ℂ, compressedEighth (G := G) (ω := ω) K π₃ = s • LinearMap.id)
    (gramNine : ∀ a b : P[3],
      B (projectedCasimirFive K π₉ a : V) (projectedCasimirFive K π₉ b : V) =
        (378384515625 / 1075772 : ℂ) * B (a : V) (b : V))
    (word : J → List ℤ) (c : J → ℂ)
    (level : ∀ j, (word j).sum = 8 ∧ ∀ r ∈ word j, 0 < r)
    (q : P[3] → P[11])
    (split : ∀ a : P[3], μ 3 (K : V) (a : V) - descendantProjection K π₉ a =
      (∑ j, c j • descendant F ω (a : V) (word j)) + (q a : V))
    (basis : Module.Basis ι ℂ P[3]) (hB : (B.restrict P[3]).Nondegenerate)
    (dim : Fintype.card ι = 42987519)
    (trace : ∑ i, B (projectedCasimirThree K π₁₁ (basis i) : V)
      (projectedCasimirThree K π₁₁ ((B.restrict P[3]).dualBasis hB basis i) : V) =
        (52050596975153550000 / 95663 : ℂ)) :
    (∀ a b : P[3],
      B (projectedCasimirThree K π₁₁ a : V) (projectedCasimirThree K π₁₁ b : V) =
        (1210830450000 / 95663 : ℂ) * B (a : V) (b : V)) ∧
    Function.Injective (projectedCasimirThree K π₁₁) ∧
    ((B.restrict P[11]).restrict
      (LinearMap.range (projectedCasimirThree K π₁₁))).Nondegenerate := by
  let D (a : P[3]) := ∑ j, c j • descendant F ω (a : V) (word j)
  have orthogonal (a : P[3]) (p : P[11]) : B (D a) (p : V) = 0 := by
    dsimp only [D]
    simp only [BilinForm.sum_left, BilinForm.smul_left]
    apply Finset.sum_eq_zero
    intro j _
    have nonempty : word j ≠ [] := by
      intro h
      have hlevel := (level j).1
      rw [h, List.sum_nil] at hlevel
      omega
    rw [descendant_pair_primary adjoint (word j) nonempty (level j).2, mul_zero]
  have project_pair (a : P[3]) (p : P[11]) :
      B (projectedCasimirThree K π₁₁ a : V) (p : V) = B (q a : V) (p : V) := by
    let v := G.modeBlock K.property.1 3 11 (primaryInGrade 3 a)
    change B (π₁₁ v : V) (p : V) = _
    rw [projectEleven]
    change B (μ 3 (K : V) (a : V)) (p : V) = _
    have h := congrArg (fun x : V => B x (p : V)) (split a)
    change B (μ 3 (K : V) (a : V) - descendantProjection K π₉ a) (p : V) =
      B (D a + (q a : V)) (p : V) at h
    rw [BilinForm.sub_left, BilinForm.add_left, orthogonal,
      level_two_pair_primary K π₉ adjoint, sub_zero, zero_add] at h
    exact h
  obtain ⟨s, hs⟩ := scalar
  obtain ⟨t, ht⟩ := level_eight_descendant_gram (G := G) (ω := ω) vir grades adjoint word c level
  let residualScalar : ℂ := s - (60420 / 353 : ℂ) * (378384515625 / 1075772 : ℂ) - t
  have gram (a b : P[3]) :
      B (projectedCasimirThree K π₁₁ a : V) (projectedCasimirThree K π₁₁ b : V) =
        residualScalar * B (a : V) (b : V) := by
    have raw := raw_gram_of_eighth K π₃ projectThree adjK a b
    rw [hs, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul,
      BilinForm.smul_left] at raw
    have sub := (weight_eleven_primary_subtraction K π₉ translate vir adjoint
      projectNine grades.symmetric a b).2
    change B (μ 3 (K : V) (a : V) - descendantProjection K π₉ a)
        (μ 3 (K : V) (b : V) - descendantProjection K π₉ b) =
      _ - (60420 / 353 : ℂ) * B (projectedCasimirFive K π₉ a : V)
        (projectedCasimirFive K π₉ b : V) at sub
    have cross : B (q a : V) (D b) = 0 :=
      (grades.symmetric.eq _ _).trans (orthogonal b (q a))
    rw [split a, split b] at sub
    change B (D a + (q a : V)) (D b + (q b : V)) = _ at sub
    rw [BilinForm.add_left, BilinForm.add_right, BilinForm.add_right,
      orthogonal a (q b), cross, add_zero, zero_add, show B (D a) (D b) = _ from ht a b,
      raw, gramNine] at sub
    rw [project_pair, grades.symmetric.eq (q a : V), project_pair, grades.symmetric.eq (q b : V)]
    dsimp only [residualScalar]
    linear_combination sub
  have dual (i : ι) :
      B (basis i : V) (((B.restrict P[3]).dualBasis hB basis i : P[3]) : V) = 1 := by
    change (B.restrict P[3]) (basis i) ((B.restrict P[3]).dualBasis hB basis i) = 1
    have symm : (B.restrict P[3]).IsSymm := ⟨fun x y => grades.symmetric.eq _ _⟩
    rw [BilinForm.apply_dualBasis_right hB symm]
    simp
  simp only [gram, dual, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dim] at trace
  have value : residualScalar = (1210830450000 / 95663 : ℂ) := by
    apply (mul_left_cancel₀ (show ((42987519 : ℕ) : ℂ) ≠ 0 by norm_num))
    exact trace.trans (by norm_num)
  have gramExact (a b : P[3]) := (gram a b).trans (by rw [value])
  exact ⟨gramExact, injective_and_nondegenerate_range (C := B.restrict P[11]) hB
    (projectedCasimirThree K π₁₁) (c := (1210830450000 / 95663 : ℂ)) (by norm_num) gramExact⟩

run_cmd do
  for decl in [``raw_gram_of_eighth, ``level_eight_descendant_gram, ``projectedCasimirThree_gram] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {decl}: {axioms}"

#print axioms raw_gram_of_eighth
#print axioms level_eight_descendant_gram
#print axioms projectedCasimirThree_gram

end

end D5.S3.VertexAlgebra.StateField.C48WeightElevenPrimaryGram
