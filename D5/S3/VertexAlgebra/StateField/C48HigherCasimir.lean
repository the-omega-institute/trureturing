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
open C48VacuumWard (descendantLevel)
open LinearMap (BilinForm)
open scoped BigOperators VertexOperator

open private sum_dual_swap crossing_finsum_range vacuumProjectionTwelve_mem_span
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

end

end D5.S3.VertexAlgebra.StateField.C48HigherCasimir
