/- GID: D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/GradeThreeTraceReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite Borcherds reduction of a two-zero-mode trace on grade three. -/

import D5.S3.VertexAlgebra.LatticeActualVertexAlgebra
import D5.S3.VertexAlgebra.StateField.BorcherdsPermutations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Trace
import OmegaBuild.Commands

/-! A single Borcherds specialization reduces a two-zero-mode trace to
one-point traces and rectangular products between finite grades. -/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V}

local notation "μ" => modesOfStateField F.stateField

/-- The local grading data needed for mode restriction and truncation. -/
structure Grading (F : StateFieldVertexAlgebra V) where
  grade : ℤ → Submodule ℂ V
  negative : ∀ d < 0, grade d = ⊥
  mode_mem : ∀ {h d : ℤ} {a x : V}, a ∈ grade h → x ∈ grade d →
    ∀ j : ℤ, modesOfStateField F.stateField j a x ∈ grade (h + d - j - 1)

namespace Grading

variable (G : Grading F)

/-- The homogeneous mode taking grade `d` to grade `e`. On weight `h` this is
the ordinary mode with index `h - 1 + (d - e)`. -/
def modeBlock {h : ℤ} {a : V} (ha : a ∈ G.grade h) (d e : ℤ) :
    G.grade d →ₗ[ℂ] G.grade e :=
  (μ (h + d - e - 1) a).restrict fun _ hx => by
    have index : h + d - (h + d - e - 1) - 1 = e := by omega
    simpa only [index] using G.mode_mem ha hx (h + d - e - 1)

private theorem modeBlock_apply {h : ℤ} {a : V} (ha : a ∈ G.grade h) (d e : ℤ)
    (x : G.grade d) :
    (G.modeBlock ha d e x : V) = μ (h + d - e - 1) a x :=
  rfl

/-- At a fixed weight, extend the ordinary grade-three trace to a linear
functional on all states by projecting the mode's output onto grade three. -/
def zeroModeTrace (h : ℤ) : V →ₗ[ℂ] ℂ :=
  let pr := (G.grade 3).subtype.leftInverse
  (LinearMap.trace ℂ (G.grade 3)).comp (((μ (h - 1)).compl₂ (G.grade 3).subtype).compr₂ pr)

/-- On the specified weight the extension agrees with the trace of the
ordinary restricted zero mode, independently of the complement. -/
theorem zeroModeTrace_eq {h : ℤ} {a : V} (ha : a ∈ G.grade h) :
    G.zeroModeTrace h a = LinearMap.trace ℂ (G.grade 3) (G.modeBlock ha 3 3) := by
  unfold zeroModeTrace
  apply congrArg (LinearMap.trace ℂ (G.grade 3))
  apply LinearMap.ext
  intro x
  change (G.grade 3).subtype.leftInverse (μ (h - 1) a x) = G.modeBlock ha 3 3 x
  rw [← show (G.grade 3).subtype (G.modeBlock ha 3 3 x) = μ (h - 1) a x by
    change (G.modeBlock ha 3 3 x : V) = _
    rw [modeBlock_apply, add_sub_cancel_right]]
  exact LinearMap.leftInverse_apply_of_inj (G.grade 3).ker_subtype _

/-- The ordered product with the right factor taking grade `d` to grade `e`. -/
def modeProduct {h k : ℤ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (d e : ℤ) : Module.End ℂ (G.grade d) :=
  (G.modeBlock ha e d).comp (G.modeBlock hb d e)

/-- The one-point zero mode on grade `d` for the homogeneous state `a_(i-1)b`. -/
def iterateBlock {h k : ℤ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (i : ℕ) (d : ℤ) : Module.End ℂ (G.grade d) :=
  G.modeBlock (h := h + k - i) (a := μ ((i : ℤ) - 1) a b)
    (by
      have index : h + k - ((i : ℤ) - 1) - 1 = h + k - i := by omega
      simpa only [index] using G.mode_mem ha hb ((i : ℤ) - 1)) d d

private theorem modeBlock_negative {h d e : ℤ} {a : V} (ha : a ∈ G.grade h)
    (he : e < 0) (x : G.grade d) : (G.modeBlock ha d e x : V) = 0 := by
  have hx : (G.modeBlock ha d e x : V) ∈ (⊥ : Submodule ℂ V) :=
    (le_of_eq (G.negative e he)) (G.modeBlock ha d e x).property
  simpa only [Submodule.mem_bot] using hx

omit [Module ℂ V] in
private theorem finsum_range {f : ℕ → V} {n : ℕ} (off : ∀ i ≥ n, f i = 0) :
    (∑ᶠ i, f i) = ∑ i ∈ Finset.range n, f i := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact Finset.mem_range.mpr (Nat.lt_of_not_ge fun hn => hi (off i hn))

private theorem normalWeight (i : ℕ) : (-1 : ℂ) ^ i * integerBinomial (-1) i = 1 := by
  have h := Ring.choose_neg (1 : ℂ) i
  rw [show (1 : ℂ) + (i : ℂ) - 1 = (i : ℂ) by ring, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one] at h
  change (-1 : ℂ) ^ i * (Int.castRingHom ℂ) (Ring.choose (-1) i) = 1
  rw [Ring.map_choose, map_neg, map_one]
  rw [h]
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, mul_one]
  rw [← mul_pow]
  norm_num

private theorem finite_borcherds_grade_three {h : ℕ} {k : ℤ} {a b : V}
    (hh : 0 < h) (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) :
    (∑ i ∈ Finset.range h, ((h - 1).choose i : ℂ) • G.iterateBlock ha hb i 3) =
      (∑ i ∈ Finset.range 3, G.modeProduct ha hb 3 (2 - (i : ℤ))) +
      ∑ i ∈ Finset.range 4, G.modeProduct hb ha 3 (3 - (i : ℤ)) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let first (i : ℕ) : V := G.modeProduct ha hb 3 (2 - (i : ℤ)) x
  let second (i : ℕ) : V := G.modeProduct hb ha 3 (3 - (i : ℤ)) x
  have first_tail (i : ℕ) (hi : 3 ≤ i) : first i = 0 := by
    simp only [first, modeProduct, LinearMap.comp_apply, modeBlock_apply G ha,
      G.modeBlock_negative hb (show (2 : ℤ) - i < 0 by omega), map_zero]
  have second_tail (i : ℕ) (hi : 4 ≤ i) : second i = 0 := by
    simp only [second, modeProduct, LinearMap.comp_apply, modeBlock_apply G hb,
      G.modeBlock_negative ha (show (3 : ℤ) - i < 0 by omega), map_zero]
  have raw := (F.borcherds a b x ((h : ℤ) - 1) k (-1)).2.2.2
  change (∑ᶠ i : ℕ, integerBinomial ((h : ℤ) - 1) i •
      μ ((h : ℤ) - 1 + k - i) (μ (-1 + (i : ℤ)) a b) x) =
    ∑ᶠ i : ℕ, ((-1 : ℂ) ^ i * integerBinomial (-1) i) •
      (μ ((h : ℤ) - 1 + (-1) - i) a (μ (k + i) b x) -
        epsilon (-1) • μ (k + (-1) - i) b (μ ((h : ℤ) - 1 + i) a x)) at raw
  have binom (i : ℕ) : integerBinomial ((h : ℤ) - 1) i = ((h - 1).choose i : ℂ) := by
    rw [show (h : ℤ) - 1 = ((h - 1 : ℕ) : ℤ) by omega, integerBinomial,
      Ring.choose_natCast, Int.cast_natCast]
  simp only [binom, normalWeight, show epsilon (-1) = -1 by norm_num [epsilon],
    neg_one_smul, sub_neg_eq_add, one_smul] at raw
  have first_eq (i : ℕ) :
      μ ((h : ℤ) - 1 + (-1) - i) a (μ (k + i) b x) = first i := by
    simp only [first, modeProduct, LinearMap.comp_apply, modeBlock_apply]
    rw [show (h : ℤ) + (2 - i) - 3 - 1 = (h : ℤ) - 1 + (-1) - i by omega,
      show k + 3 - (2 - i) - 1 = k + i by omega]
  have second_eq (i : ℕ) :
      μ (k + (-1) - i) b (μ ((h : ℤ) - 1 + i) a x) = second i := by
    simp only [second, modeProduct, LinearMap.comp_apply, modeBlock_apply]
    rw [show k + (3 - i) - 3 - 1 = k + (-1) - i by omega,
      show (h : ℤ) + 3 - (3 - i) - 1 = (h : ℤ) - 1 + i by omega]
  have iterate_eq (i : ℕ) :
      μ ((h : ℤ) - 1 + k - i) (μ (-1 + (i : ℤ)) a b) x =
        (G.iterateBlock ha hb i 3 x : V) := by
    simp only [iterateBlock, modeBlock_apply]
    rw [show (h : ℤ) + k - i + 3 - 3 - 1 = (h : ℤ) - 1 + k - i by omega,
      show (i : ℤ) - 1 = -1 + i by omega]
  simp_rw [first_eq, second_eq, iterate_eq] at raw
  have finite {f : ℕ → V} {n : ℕ} (tail : ∀ i ≥ n, f i = 0) :
      Function.HasFiniteSupport f :=
    (Finset.range n).finite_toSet.subset fun _ hi =>
      Finset.mem_range.mpr (Nat.lt_of_not_ge fun hn => hi (tail _ hn))
  rw [finsum_add_distrib (finite first_tail) (finite second_tail),
    finsum_range first_tail, finsum_range second_tail,
    finsum_range (n := h) (fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (by omega : h - 1 < i), Nat.cast_zero, zero_smul])] at raw
  simpa only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul] using raw

/-- The grade-three trace of `A₀ B₀` is the finite iterate trace minus the two
lower-grade products on grades two and zero. The products with shift two
vanish through grade one. -/
theorem two_zero_mode_trace_grade_three {h : ℕ} {k : ℤ} {a b : V}
    (hh : 0 < h) (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (h₁ : G.grade 1 = ⊥)
    [FiniteDimensional ℂ (G.grade 0)] [FiniteDimensional ℂ (G.grade 2)]
    [FiniteDimensional ℂ (G.grade 3)] :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3) =
      (∑ i ∈ Finset.range h,
        ((h - 1).choose i : ℂ) * LinearMap.trace ℂ (G.grade 3) (G.iterateBlock ha hb i 3)) -
      LinearMap.trace ℂ (G.grade 2) (G.modeProduct ha hb 2 3 + G.modeProduct hb ha 2 3) -
      LinearMap.trace ℂ (G.grade 0) (G.modeProduct ha hb 0 3 + G.modeProduct hb ha 0 3) := by
  have middle {u v : ℤ} {c d : V} (hc : c ∈ G.grade u) (hd : d ∈ G.grade v) :
      G.modeProduct hc hd 3 1 = 0 := by
    apply LinearMap.ext
    intro x
    have hx : (G.modeBlock hd 3 1 x : V) ∈ (⊥ : Submodule ℂ V) :=
      (le_of_eq h₁) (G.modeBlock hd 3 1 x).property
    have hz : G.modeBlock hd 3 1 x = 0 := by
      apply Subtype.ext
      change (G.modeBlock hd 3 1 x : V) = 0
      simpa only [Submodule.mem_bot] using hx
    simp [modeProduct, hz]
  have cyclic {u v : ℤ} {c d : V} (hc : c ∈ G.grade u) (hd : d ∈ G.grade v)
      (e : ℤ) [FiniteDimensional ℂ (G.grade e)] :
      LinearMap.trace ℂ (G.grade 3) (G.modeProduct hc hd 3 e) =
        LinearMap.trace ℂ (G.grade e) (G.modeProduct hd hc e 3) :=
    LinearMap.trace_comp_comm' _ _
  have trace_eq := congrArg (LinearMap.trace ℂ (G.grade 3))
    (G.finite_borcherds_grade_three hh ha hb)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, sub_zero, Int.reduceSub, zero_add, middle, add_zero,
    map_add, map_sum, map_smul, smul_eq_mul] at trace_eq
  rw [cyclic ha hb 2, cyclic hb ha 2, cyclic ha hb 0, cyclic hb ha 0,
    cyclic hb ha 3] at trace_eq
  simp only [map_add]
  linear_combination -trace_eq

#print axioms two_zero_mode_trace_grade_three

end Grading

end

end D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
