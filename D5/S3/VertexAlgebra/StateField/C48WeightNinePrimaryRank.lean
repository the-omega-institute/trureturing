/- GID: D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryRank
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48WeightNinePrimaryRank
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The complex bilinear rank obstruction for the projected weight-nine Casimir mode. -/

import D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryTrace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! The ordered cubic-trace and sphere-pairing Grams force the kernel of
the grade-nine projected Casimir mode to be totally isotropic. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryRank

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary)
open C48CasimirTrace (GradeThreeConformalTraceDesign primary_mem_grade_three)
open C48CasimirVacuumProjection (casimirResidualTwelve
  casimirResidualTwelve_primary_of_trace_design)
open C48VacuumWard (descendant descendantLevel)
open C48WeightNinePrimaryTrace (cubicTrace cubicTrace_eq_of_weightNine_decomposition
  levelSixWord lowerUnshifted loweringCorrection)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V} {form : BilinForm ℂ V}

local notation "μ" => modesOfStateField F.stateField

/-- The grade-`n` Virasoro primaries, with eigenweight `n`. -/
def primarySpace (G : Grading F) (ω : V) (n : ℕ) : Submodule ℂ V where
  carrier := {v | v ∈ G.grade n ∧ μ 1 ω v = (n : ℂ) • v ∧
    ∀ m > (0 : ℤ), μ (m + 1) ω v = 0}
  zero_mem' := ⟨(G.grade n).zero_mem, by simp, fun _ _ => map_zero _⟩
  add_mem' := fun ⟨hx, hxWeight, hxHighest⟩ ⟨hy, hyWeight, hyHighest⟩ =>
    ⟨(G.grade n).add_mem hx hy, by rw [map_add, hxWeight, hyWeight, smul_add],
      fun m hm => by rw [map_add, hxHighest m hm, hyHighest m hm, add_zero]⟩
  smul_mem' := fun c _ ⟨hx, hxWeight, hxHighest⟩ =>
    ⟨(G.grade n).smul_mem c hx, by rw [map_smul, hxWeight, smul_comm],
      fun m hm => by rw [map_smul, hxHighest m hm, smul_zero]⟩

/-- The Virasoro components of `s₀ r` used in the cubic-trace calculation. -/
structure WeightNineDecomposition (G : Grading F) (ω : V) (form : BilinForm ℂ V)
    (iP : P →ₗ[ℂ] V) (s r : primarySpace G ω 5) (J : Type*) [Fintype J] where
  q : primarySpace G ω 9
  p : Fin 11 → P
  k : J → ℕ
  x : J → V
  lower : J → V
  vacuum : V
  vacuumLevel : vacuum ∈ descendantLevel F ω F.vacuum 9
  lowerWeights : ∀ j, 4 ≤ k j ∧ k j ≤ 8
  lowerGrade : ∀ j, x j ∈ G.grade (k j)
  lowerWeight : ∀ j, μ 1 ω (x j) = (k j : ℂ) • x j
  lowerHighest : ∀ j (m : ℤ), 0 < m → μ (m + 1) ω (x j) = 0
  lowerAdj : ∀ j (n : ℤ) (u v : V), form (μ n (x j) u) v =
    (-1 : ℂ) ^ k j * form u (μ (2 * (k j : ℤ) - 2 - n) (x j) v)
  lowerLevel : ∀ j, lower j ∈ descendantLevel F ω (x j) (9 - (k j : ℤ))
  split : μ 0 (s : V) (r : V) =
    (q : V) + (∑ j, descendant F ω (iP (p j)) (levelSixWord j)) + (vacuum + ∑ j, lower j)
  orthogonal : ∀ (a : P) (i : Fin 11), form (descendant F ω (iP a) (levelSixWord i))
    (vacuum + ∑ j, lower j) = 0

/-- Apply `a₅ K` on weight-three inputs and project its grade-nine value. -/
def projectedModeFive (iP : P →ₗ[ℂ] V) (hP : ∀ a, iP a ∈ G.grade 3)
    (K : G.grade 12) (π₉ : G.grade 9 →ₗ[ℂ] primarySpace G ω 9) :
    P →ₗ[ℂ] primarySpace G ω 9 :=
  π₉.comp ((((μ 5).flip (K : V)).comp iP).codRestrict (G.grade 9) fun a => by
    change μ 5 (iP a) (K : V) ∈ G.grade 9
    exact G.mode_mem (hP a) K.property 5)

private theorem rank_bound_of_dimensions {kerDim rangeDim : ℕ}
    (kerBound : kerDim ≤ 42987519 - kerDim)
    (rankNullity : rangeDim + kerDim = 42987519) : 21493760 ≤ rangeDim := by
  omega

variable {B : BilinForm ℂ P} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
  (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V)
  (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)
  (b : Module.Basis ι ℂ P) (hB : B.Nondegenerate) (dim : Fintype.card ι = 42987519)
  (hi : Function.Injective iP)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ a : P, modesOfStateField F.stateField 1 ω (iP a) = (3 : ℂ) • iP a)
  (pairing : ∀ a a' : P, form (iP a) (iP a') = B a a')
  (virAdj : ∀ (m : ℤ) (x y : V),
    form (modesOfStateField F.stateField (1 - m) ω x) y =
      form x (modesOfStateField F.stateField (m + 1) ω y))
  (adjP : ∀ (a : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP a) x) y =
      -form x (modesOfStateField F.stateField (4 - j) (iP a) y))
  (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)
  (design : GradeThreeConformalTraceDesign G ω 11)

local notation "hP" => primary_mem_grade_three iP primaryRange
local notation "K" => casimirResidualTwelve F ω b hB iP
local notation "κ" => (-1412352 / 268943 : ℂ)
local notation "H₃[" a "," r "," s "]" =>
  cubicTrace (hP a) (And.left (Subtype.property (s : primarySpace G ω 5)))
    (And.left (Subtype.property (r : primarySpace G ω 5)))
local notation "β[" a "," r "," s "]" => form (iP a) (μ 6 (s : V) (r : V))

include vir grades gradeOne dim hi translate weightThree pairing virAdj adjP nondegenerate in
/-- The ordered bilinear Gram identities imply that the projected repository
Casimir mode has totally isotropic kernel and rank at least `21493760`.
The decomposition, the vacuum readout and the two Gram identities supply the
weight-five pairings over the full ordered basis. -/
theorem projectedModeFive_rank_of_weightNine_grams
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {ρ J : Type*} [Fintype ρ] [Fintype J]
    (basisFive : Module.Basis ρ ℂ (primarySpace G ω 5))
    (π₉ : G.grade 9 →ₗ[ℂ] primarySpace G ω 9)
    (preservesPairing : ∀ (v : G.grade 9) (q : primarySpace G ω 9),
      form (π₉ v : V) (q : V) = form (v : V) (q : V))
    (split : ∀ r s : ρ, WeightNineDecomposition G ω form iP (basisFive s) (basisFive r) J)
    (vacuumReadout : ∀ (a : P) (r s : ρ),
      G.zeroModeTrace 12
        (design.projection (μ (-1) (iP a) (μ 0 (basisFive s : V) (basisFive r : V)))) +
      lowerUnshifted (F := F) (iP a) (basisFive s : V) (basisFive r : V)
        (fun h v => G.zeroModeTrace h (design.projection v)) -
      loweringCorrection (hP a) (basisFive s).property.1 (basisFive r).property.1 =
        (-22836816 / 4376669 : ℂ) * β[a, basisFive r, basisFive s])
    (traceGram : ∀ a a' : P,
      (∑ r, ∑ s, H₃[a, basisFive r, basisFive s] * H₃[a', basisFive r, basisFive s]) =
        (3370951972800 : ℂ) * B a a')
    (betaGram : ∀ a a' : P,
      (∑ r, ∑ s, β[a, basisFive r, basisFive s] * β[a', basisFive r, basisFive s]) =
        (13476744713575 / 144 : ℂ) * B a a') :
    let K₁₂ : G.grade 12 := ⟨K, (casimirResidualTwelve_primary_of_trace_design vir grades gradeOne
      iP primaryRange b hB dim hi translate weightThree pairing virAdj adjP
      (fun n hn _ => by
        rw [← Int.toNat_of_nonneg (show 0 ≤ n by omega)]
        infer_instance)
      nondegenerate design).1⟩
    let mode := projectedModeFive iP hP K₁₂ π₉
    mode.ker ≤ B.orthogonal mode.ker ∧ 21493760 ≤ Module.finrank ℂ mode.range := by
  intro K₁₂ mode
  have traceOnKernel (a : P) (ha : a ∈ mode.ker) (r s : ρ) :
      H₃[a, basisFive r, basisFive s] = κ * β[a, basisFive r, basisFive s] := by
    let d := split r s
    have trace := cubicTrace_eq_of_weightNine_decomposition vir grades gradeOne iP primaryRange
      b hB dim hi translate weightThree pairing virAdj adjP nondegenerate design a
      (basisFive s).property.1 (basisFive r).property.1
      (basisFive s).property.2.1 (basisFive s).property.2.2 (basisFive r).property.2.2
      d.q.property d.p d.k d.x d.lower d.vacuumLevel d.lowerWeights d.lowerGrade d.lowerWeight
      d.lowerHighest d.lowerAdj d.lowerLevel d.split (d.orthogonal a) (vacuumReadout a r s)
    have modeZero : mode a = 0 := LinearMap.mem_ker.mp ha
    have pairedMode : form (mode a : V) (d.q : V) = form (μ 5 (iP a) K) (d.q : V) :=
      preservesPairing _ d.q
    have residualPair : form (μ 5 (iP a) K) (d.q : V) =
        form (-K) (μ (-1) (iP a) (d.q : V)) := by
      rw [map_neg, LinearMap.neg_apply]
      exact adjP a 5 K (d.q : V)
    have residualZero : form (-K) (μ (-1) (iP a) (d.q : V)) = 0 := by
      rw [← residualPair, ← pairedMode, modeZero, Submodule.coe_zero, map_zero,
        LinearMap.zero_apply]
    exact trace.trans (by rw [residualZero, add_zero])
  have isotropic : mode.ker ≤ B.orthogonal mode.ker := by
    intro a ha
    apply BilinForm.mem_orthogonal_iff.mpr
    intro a' ha'
    have rescaled : (3370951972800 : ℂ) * B a' a =
        κ ^ 2 * ((13476744713575 / 144 : ℂ) * B a' a) := by
      rw [← traceGram a' a, ← betaGram a' a]
      simp_rw [traceOnKernel a' ha', traceOnKernel a ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    have coefficient : (3370951972800 : ℂ) - κ ^ 2 * (13476744713575 / 144 : ℂ) =
        (57137529756878849880000 / 72330337249 : ℂ) := by norm_num
    have vanishes : ((3370951972800 : ℂ) - κ ^ 2 * (13476744713575 / 144 : ℂ)) * B a' a = 0 := by
      linear_combination rescaled
    rw [coefficient] at vanishes
    exact (mul_eq_zero.mp vanishes).resolve_left (by norm_num)
  let _ := b.finiteDimensional_of_finite
  have dimP : Module.finrank ℂ P = 42987519 := (Module.finrank_eq_card_basis b).trans dim
  have kerBound := Submodule.finrank_mono isotropic
  rw [B.finrank_orthogonal hB, dimP] at kerBound
  have rankNullity := mode.finrank_range_add_finrank_ker
  rw [dimP] at rankNullity
  exact ⟨isotropic, rank_bound_of_dimensions kerBound rankNullity⟩

#print axioms projectedModeFive_rank_of_weightNine_grams

end

end D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryRank
