/- GID: D5/S3/VertexAlgebra/StateField/C48WeightElevenDescendant
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48WeightElevenDescendant
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The Ward subtraction of weight-nine descendants at weight eleven and c=48. -/

import D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryRank

/-! The positive Virasoro modes of the actual primary iterate determine its
component in the level-two descendants of the full weight-nine primary space. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48WeightElevenDescendant

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48PrimaryGradeThree (VirasoroRelations)
open C48WeightNinePrimaryRank (primarySpace)
open C48CasimirVacuumProjection (primary_commutator translation_mode_of_conformal)
open C48VacuumWard (central)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {A : StateFieldVertexAlgebra V} {G : Grading A} {ω : V} {B : BilinForm ℂ V}

local notation "μ" => modesOfStateField A.stateField
local notation "L₋₂" => μ (-1) ω
local notation "L₋₁" => μ 0 ω
local notation "L₀" => μ 1 ω
local notation "L₁" => μ 2 ω
local notation "L₂" => μ 3 ω
local notation "P₃" => primarySpace G ω 3
local notation "P₉" => primarySpace G ω 9
local notation "P₁₂" => primarySpace G ω 12

variable (G ω) in
/-- The span of the two level-two descendant families from the weight-nine primaries. -/
def levelTwo : Submodule ℂ V :=
  LinearMap.range ((L₋₂.comp (P₉).subtype).coprod ((L₋₁.comp L₋₁).comp (P₉).subtype))

private theorem mem_levelTwo {v : V} :
    v ∈ levelTwo G ω ↔ ∃ p q : P₉, L₋₂ p + L₋₁ (L₋₁ q) = v := by
  constructor
  · rintro ⟨⟨p, q⟩, h⟩
    exact ⟨p, q, h⟩
  · rintro ⟨p, q, h⟩
    exact ⟨(p, q), h⟩

/-- The actual fifth mode of the weight-twelve primary, followed by the grade-nine projection. -/
def projectedModeFive (K : P₁₂) (π₉ : G.grade 9 →ₗ[ℂ] P₉) : P₃ →ₗ[ℂ] P₉ :=
  π₉.comp (LinearMap.codRestrict (G.grade 9) ((μ 5 (K : V)).comp (P₃).subtype)
    (fun a => G.mode_mem K.property.1 a.property.1 5))

/-- The component of the third mode contributed by weight-nine level-two descendants. -/
def descendantProjection (K : P₁₂) (π₉ : G.grade 9 →ₗ[ℂ] P₉) : P₃ →ₗ[ℂ] V :=
  ((19 / 353 : ℂ) • L₋₂.comp (P₉).subtype +
    (175 / 353 : ℂ) • (L₋₁.comp L₋₁).comp (P₉).subtype).comp (projectedModeFive K π₉)

variable (K : primarySpace G ω 12) (π₉ : G.grade 9 →ₗ[ℂ] primarySpace G ω 9)

private theorem descendantProjection_apply (a : P₃) :
    descendantProjection K π₉ a =
      (19 / 353 : ℂ) • L₋₂ (projectedModeFive K π₉ a : V) +
      (175 / 353 : ℂ) • L₋₁ (L₋₁ (projectedModeFive K π₉ a : V)) := rfl

variable (translate : A.translation = modesOfStateField A.stateField 0 ω)
  (vir : VirasoroRelations A ω)
  (adjoint : ∀ (r : ℤ) (x y : V),
    B (modesOfStateField A.stateField (1 - r) ω x) y =
      B x (modesOfStateField A.stateField (r + 1) ω y))

include translate in
/-- The local Ward equations lower the third mode on a weight-three primary
to the same actual fifth mode along both level-two words. -/
theorem weight_eleven_ward (a : P₃) :
    L₂ (μ 3 (K : V) (a : V)) = (30 : ℂ) • μ 5 (K : V) (a : V) ∧
    L₁ (L₁ (μ 3 (K : V) (a : V))) = (342 : ℂ) • μ 5 (K : V) (a : V) := by
  have lower (r : ℤ) (hr : 0 < r) (j : ℤ) :
      μ (r + 1) ω (μ j (K : V) (a : V)) =
        (((r + 1) * (12 - 1) - j : ℤ) : ℂ) • μ (r + j) (K : V) (a : V) := by
    have commute := primary_commutator (F := A) (ω := ω) (a := (K : V))
      (translation_mode_of_conformal (F := A) translate)
      (congrArg (fun t : Module.End ℂ V => t (K : V)) translate.symm)
      (h := 12) K.property.2.1 K.property.2.2 r j (a : V)
    rwa [a.property.2.2 r hr, map_zero, sub_zero] at commute
  have two := lower 2 (by decide) 3
  have first := lower 1 (by decide) 3
  have second := lower 1 (by decide) 4
  norm_num at two first second
  refine ⟨two, ?_⟩
  rw [first, map_smul, second, smul_smul]
  norm_num

include vir in
private theorem level_two_positive (p : P₉) :
    L₂ (L₋₂ p) = (60 : ℂ) • (p : V) ∧
    L₂ (L₋₁ (L₋₁ p)) = (54 : ℂ) • (p : V) ∧
    L₁ (L₁ (L₋₂ p)) = (54 : ℂ) • (p : V) ∧
    L₁ (L₁ (L₋₁ (L₋₁ p))) = (684 : ℂ) • (p : V) := by
  have weight : L₀ p = (9 : ℂ) • (p : V) := p.property.2.1
  have highOne : L₁ p = 0 := p.property.2.2 1 (by decide)
  have highTwo : L₂ p = 0 := p.property.2.2 2 (by decide)
  have oneMinusOne : L₁ (L₋₁ p) = (18 : ℂ) • (p : V) := by
    have step := vir 1 (-1) (p : V)
    norm_num [central, highOne, weight, smul_smul] at step
    exact step
  have zeroMinusOne : L₀ (L₋₁ p) = (10 : ℂ) • L₋₁ p := by
    have step := vir 0 (-1) (p : V)
    norm_num [central, weight, map_smul] at step
    rw [step]
    module
  have oneMinusTwo : L₁ (L₋₂ p) = (3 : ℂ) • L₋₁ p := by
    simpa [central, highOne] using vir 1 (-2) p
  have twoMinusOne : L₂ (L₋₁ p) = 0 := by
    simpa [central, highOne, highTwo] using vir 2 (-1) p
  have oneSquare : L₁ (L₋₁ (L₋₁ p)) = (38 : ℂ) • L₋₁ p := by
    have step := vir 1 (-1) (L₋₁ p)
    norm_num [central, oneMinusOne, zeroMinusOne, map_smul, smul_smul] at step
    rw [step, ← add_smul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have step := vir 2 (-2) (p : V)
    norm_num [central, highTwo, weight, smul_smul] at step
    rw [step, ← add_smul]
    norm_num
  · have step := vir 2 (-1) (L₋₁ p)
    norm_num [central, twoMinusOne, oneMinusOne, smul_smul] at step
    exact step
  · rw [oneMinusTwo, map_smul, oneMinusOne, smul_smul]
    norm_num
  · rw [oneSquare, map_smul, oneMinusOne, smul_smul]
    norm_num

include vir adjoint in
/-- The level-two Gram entries multiply the restricted pairing on the full primary space. -/
theorem level_two_gram (p q : P₉) :
    B (L₋₂ p) (L₋₂ q) = 60 * B (p : V) (q : V) ∧
    B (L₋₂ p) (L₋₁ (L₋₁ q)) = 54 * B (p : V) (q : V) ∧
    B (L₋₁ (L₋₁ p)) (L₋₂ q) = 54 * B (p : V) (q : V) ∧
    B (L₋₁ (L₋₁ p)) (L₋₁ (L₋₁ q)) = 684 * B (p : V) (q : V) := by
  have adjTwo (x y : V) : B (L₋₂ x) y = B x (L₂ y) := adjoint 2 x y
  have adjSquare (x y : V) : B (L₋₁ (L₋₁ x)) y = B x (L₁ (L₁ y)) :=
    (adjoint 1 (L₋₁ x) y).trans (adjoint 1 x (L₁ y))
  obtain ⟨h₂₂, h₂₁, h₁₂, h₁₁⟩ := level_two_positive vir q
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [adjTwo, h₂₂, map_smul, smul_eq_mul]
  · rw [adjTwo, h₂₁, map_smul, smul_eq_mul]
  · rw [adjSquare, h₁₂, map_smul, smul_eq_mul]
  · rw [adjSquare, h₁₁, map_smul, smul_eq_mul]

private theorem projectedModeFive_pair
    (pairs : ∀ (v : G.grade 9) (p : P₉), B (π₉ v : V) (p : V) = B (v : V) (p : V))
    (a : P₃) (p : P₉) :
    B (projectedModeFive K π₉ a : V) (p : V) = B (μ 5 (K : V) (a : V)) (p : V) :=
  pairs ⟨μ 5 (K : V) (a : V), G.mode_mem K.property.1 a.property.1 5⟩ p

set_option maxHeartbeats 800000 in
-- Elaborating the two pairings requires reducing nested state-field mode applications.
include translate vir adjoint in
/-- The two Ward equations give a component in the descendant span whose
subtraction is orthogonal in the first argument to that span. -/
theorem weight_eleven_projection
    (pairs : ∀ (v : G.grade 9) (p : P₉), B (π₉ v : V) (p : V) = B (v : V) (p : V)) (a : P₃) :
    descendantProjection K π₉ a ∈ levelTwo G ω ∧
    μ 3 (K : V) (a : V) - descendantProjection K π₉ a ∈ B.flip.orthogonal (levelTwo G ω) := by
  let f := projectedModeFive K π₉ a
  have inSpan : descendantProjection K π₉ a ∈ levelTwo G ω := by
    refine mem_levelTwo.mpr ⟨(19 / 353 : ℂ) • f, (175 / 353 : ℂ) • f, ?_⟩
    simp only [descendantProjection_apply, Submodule.coe_smul, map_smul, f]
  refine ⟨inSpan, ?_⟩
  obtain ⟨wardTwo, wardSquare⟩ := weight_eleven_ward K translate a
  obtain ⟨posTwoTwo, posTwoSquare, posSquareTwo, posSquareSquare⟩ := level_two_positive vir f
  have projTwo : L₂ (descendantProjection K π₉ a) = (30 : ℂ) • (f : V) := by
    rw [descendantProjection_apply]
    change L₂ ((19 / 353 : ℂ) • L₋₂ f + (175 / 353 : ℂ) • L₋₁ (L₋₁ f)) = _
    rw [map_add, map_smul, map_smul, posTwoTwo, posTwoSquare]
    module
  have projSquare : L₁ (L₁ (descendantProjection K π₉ a)) = (342 : ℂ) • (f : V) := by
    rw [descendantProjection_apply]
    change L₁ (L₁ ((19 / 353 : ℂ) • L₋₂ f + (175 / 353 : ℂ) • L₋₁ (L₋₁ f))) = _
    simp only [map_add, map_smul, posSquareTwo, posSquareSquare]
    module
  intro v hv
  obtain ⟨p, q, rfl⟩ := mem_levelTwo.mp hv
  let residual := μ 3 (K : V) (a : V) - descendantProjection K π₉ a
  have adjTwo (x y : V) : B (L₂ x) y = B x (L₋₂ y) := by
    simpa only [show (1 - -2 : ℤ) = 3 by decide, show (-2 + 1 : ℤ) = -1 by decide]
      using adjoint (-2) x y
  have adjOne (x y : V) : B (L₁ x) y = B x (L₋₁ y) := by
    simpa only [show (1 - -1 : ℤ) = 2 by decide, show (-1 + 1 : ℤ) = 0 by decide]
      using adjoint (-1) x y
  have pairTwo : B residual (L₋₂ p) = 0 := by
    rw [← adjTwo]
    dsimp only [residual]
    rw [map_sub, wardTwo, projTwo, BilinForm.sub_left, BilinForm.smul_left, BilinForm.smul_left,
      show B (f : V) p = _ from projectedModeFive_pair K π₉ pairs a p, sub_self]
  have pairSquare : B residual (L₋₁ (L₋₁ q)) = 0 := by
    rw [← adjOne, ← adjOne]
    dsimp only [residual]
    rw [map_sub, map_sub, wardSquare, projSquare, BilinForm.sub_left, BilinForm.smul_left,
      BilinForm.smul_left, show B (f : V) q = _ from projectedModeFive_pair K π₉ pairs a q,
      sub_self]
  change B residual (L₋₂ p + L₋₁ (L₋₁ q)) = 0
  rw [map_add, pairTwo, pairSquare, add_zero]

include vir adjoint in
/-- The polarized descendant contribution is the weight-nine primary pairing
times the scalar fixed by the level-two Gram system. -/
theorem descendant_projection_pair (a b : P₃) :
    B (descendantProjection K π₉ a) (descendantProjection K π₉ b) =
      (60420 / 353 : ℂ) * B (projectedModeFive K π₉ a : V) (projectedModeFive K π₉ b : V) := by
  obtain ⟨h₂₂, h₂₁, h₁₂, h₁₁⟩ :=
    level_two_gram vir adjoint (projectedModeFive K π₉ a) (projectedModeFive K π₉ b)
  simp only [descendantProjection_apply, BilinForm.add_left, BilinForm.add_right,
    BilinForm.smul_left, BilinForm.smul_right, h₂₂, h₂₁, h₁₂, h₁₁]
  ring

include translate vir adjoint in
/-- For a symmetric form the residual is orthogonal in both orders and its
polarized pairing is the total pairing minus the descendant contribution. -/
theorem weight_eleven_primary_subtraction
    (pairs : ∀ (v : G.grade 9) (p : P₉), B (π₉ v : V) (p : V) = B (v : V) (p : V))
    (symmetric : B.IsSymm) (a b : P₃) :
    μ 3 (K : V) (a : V) - descendantProjection K π₉ a ∈ B.orthogonal (levelTwo G ω) ∧
    B (μ 3 (K : V) (a : V) - descendantProjection K π₉ a)
        (μ 3 (K : V) (b : V) - descendantProjection K π₉ b) =
      B (μ 3 (K : V) (a : V)) (μ 3 (K : V) (b : V)) -
        (60420 / 353 : ℂ) * B (projectedModeFive K π₉ a : V) (projectedModeFive K π₉ b : V) := by
  obtain ⟨ha, hoa⟩ := weight_eleven_projection K π₉ translate vir adjoint pairs a
  obtain ⟨hb, hob⟩ := weight_eleven_projection K π₉ translate vir adjoint pairs b
  have oa : μ 3 (K : V) (a : V) - descendantProjection K π₉ a ∈ B.orthogonal (levelTwo G ω) :=
    fun v hv => (symmetric.eq _ _).trans (hoa v hv)
  refine ⟨oa, ?_⟩
  have crossA := hoa _ hb
  have crossB := (symmetric.eq (descendantProjection K π₉ a)
    (μ 3 (K : V) (b : V) - descendantProjection K π₉ b)).trans (hob _ ha)
  change B (μ 3 (K : V) (a : V) - descendantProjection K π₉ a) (descendantProjection K π₉ b) = 0
    at crossA
  simp only [BilinForm.sub_left, BilinForm.sub_right] at crossA crossB ⊢
  rw [← descendant_projection_pair K π₉ vir adjoint a b]
  linear_combination -crossA - crossB

include translate vir adjoint in
/-- Nondegeneracy on weight-nine primaries makes the orthogonal
level-two component of the third mode unique. -/
theorem descendant_projection_unique
    (pairs : ∀ (v : G.grade 9) (p : P₉), B (π₉ v : V) (p : V) = B (v : V) (p : V))
    (nondegenerate : (B.restrict P₉).Nondegenerate) (a : P₃) {v : V}
    (hv : v ∈ levelTwo G ω)
    (ho : μ 3 (K : V) (a : V) - v ∈ B.flip.orthogonal (levelTwo G ω)) :
    v = descendantProjection K π₉ a := by
  obtain ⟨hu, hou⟩ := weight_eleven_projection K π₉ translate vir adjoint pairs a
  have diff := (B.flip.orthogonal (levelTwo G ω)).sub_mem hou ho
  rw [sub_sub_sub_cancel_left] at diff
  obtain ⟨p, q, hpq⟩ := mem_levelTwo.mp ((levelTwo G ω).sub_mem hv hu)
  rw [← hpq] at diff
  have equations (r : P₉) : B (p : V) (r : V) = 0 ∧ B (q : V) (r : V) = 0 := by
    have inTwo : L₋₂ r ∈ levelTwo G ω := mem_levelTwo.mpr ⟨r, 0, by simp⟩
    have inSquare : L₋₁ (L₋₁ r) ∈ levelTwo G ω := mem_levelTwo.mpr ⟨0, r, by simp⟩
    have h₂ := diff _ inTwo
    have h₁ := diff _ inSquare
    change B (L₋₂ p + L₋₁ (L₋₁ q)) (L₋₂ r) = 0 at h₂
    change B (L₋₂ p + L₋₁ (L₋₁ q)) (L₋₁ (L₋₁ r)) = 0 at h₁
    obtain ⟨hpp, hpq, _, _⟩ := level_two_gram vir adjoint p r
    obtain ⟨_, _, hqp, hqq⟩ := level_two_gram vir adjoint q r
    rw [B.map_add₂, hpp, hqp] at h₂
    rw [B.map_add₂, hpq, hqq] at h₁
    constructor
    · linear_combination (684 / 38124 : ℂ) * h₂ - (54 / 38124 : ℂ) * h₁
    · linear_combination (60 / 38124 : ℂ) * h₁ - (54 / 38124 : ℂ) * h₂
  have hp := nondegenerate.1 p fun r => (equations r).1
  have hq := nondegenerate.1 q fun r => (equations r).2
  rw [hp, hq] at hpq
  exact sub_eq_zero.mp (by simpa using hpq.symm)

run_cmd do
  for decl in [``weight_eleven_ward, ``level_two_gram, ``weight_eleven_projection,
      ``descendant_projection_pair, ``weight_eleven_primary_subtraction,
      ``descendant_projection_unique] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {decl}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48WeightElevenDescendant
