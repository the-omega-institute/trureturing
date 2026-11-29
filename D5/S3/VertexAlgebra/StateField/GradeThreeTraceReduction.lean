/- GID: D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coefficientwise Borcherds reduction of two-zero-mode traces. -/

import D5.S3.VertexAlgebra.LatticeActualVertexAlgebra
import D5.S3.VertexAlgebra.StateField.BorcherdsPermutations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Trace
import OmegaBuild.Commands

/-! Ordinary Borcherds and rectangular trace cyclicity reduce two-zero-mode
traces to one-point traces on finite grades. -/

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

/-- Extend the ordinary trace at weight `h` to a linear functional on all
states by projecting the mode's output onto grade `n`. -/
def zeroModeTraceAt (n h : ℤ) : V →ₗ[ℂ] ℂ :=
  let pr := (G.grade n).subtype.leftInverse
  (LinearMap.trace ℂ (G.grade n)).comp (((μ (h - 1)).compl₂ (G.grade n).subtype).compr₂ pr)

/-- On the specified weight the extension agrees with the trace of the
ordinary restricted zero mode, independently of the complement. -/
theorem zeroModeTraceAt_eq (n : ℤ) {h : ℤ} {a : V} (ha : a ∈ G.grade h) :
    G.zeroModeTraceAt n h a = LinearMap.trace ℂ (G.grade n) (G.modeBlock ha n n) := by
  unfold zeroModeTraceAt
  apply congrArg (LinearMap.trace ℂ (G.grade n))
  apply LinearMap.ext
  intro x
  change (G.grade n).subtype.leftInverse (μ (h - 1) a x) = G.modeBlock ha n n x
  rw [← show (G.grade n).subtype (G.modeBlock ha n n x) = μ (h - 1) a x by
    change (G.modeBlock ha n n x : V) = _
    rw [modeBlock_apply, add_sub_cancel_right]]
  exact LinearMap.leftInverse_apply_of_inj (G.grade n).ker_subtype _

/-- The ordinary grade-three trace, extended linearly at weight `h`. -/
def zeroModeTrace (h : ℤ) : V →ₗ[ℂ] ℂ := G.zeroModeTraceAt 3 h

/-- The linear extension at grade three agrees with the restricted trace. -/
theorem zeroModeTrace_eq {h : ℤ} {a : V} (ha : a ∈ G.grade h) :
    G.zeroModeTrace h a = LinearMap.trace ℂ (G.grade 3) (G.modeBlock ha 3 3) :=
  G.zeroModeTraceAt_eq 3 ha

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

private theorem finite_borcherds_iterate {h : ℕ} {k : ℤ} {a b : V}
    (N : ℕ) (hh : 0 < h) (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) :
    (∑ i ∈ Finset.range h, ((h - 1).choose i : ℂ) • G.iterateBlock ha hb i N) =
      (∑ i ∈ Finset.range N, G.modeProduct ha hb N ((N : ℤ) - 1 - i)) +
      ∑ i ∈ Finset.range (N + 1), G.modeProduct hb ha N ((N : ℤ) - i) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let first (i : ℕ) : V := G.modeProduct ha hb N ((N : ℤ) - 1 - i) x
  let second (i : ℕ) : V := G.modeProduct hb ha N ((N : ℤ) - i) x
  have first_tail (i : ℕ) (hi : N ≤ i) : first i = 0 := by
    simp only [first, modeProduct, LinearMap.comp_apply, modeBlock_apply G ha,
      G.modeBlock_negative hb (show (N : ℤ) - 1 - i < 0 by omega), map_zero]
  have second_tail (i : ℕ) (hi : N + 1 ≤ i) : second i = 0 := by
    simp only [second, modeProduct, LinearMap.comp_apply, modeBlock_apply G hb,
      G.modeBlock_negative ha (show (N : ℤ) - i < 0 by omega), map_zero]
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
    rw [show (h : ℤ) + ((N : ℤ) - 1 - i) - N - 1 = (h : ℤ) - 1 + (-1) - i by omega,
      show k + N - ((N : ℤ) - 1 - i) - 1 = k + i by omega]
  have second_eq (i : ℕ) :
      μ (k + (-1) - i) b (μ ((h : ℤ) - 1 + i) a x) = second i := by
    simp only [second, modeProduct, LinearMap.comp_apply, modeBlock_apply]
    rw [show k + ((N : ℤ) - i) - N - 1 = k + (-1) - i by omega,
      show (h : ℤ) + N - ((N : ℤ) - i) - 1 = (h : ℤ) - 1 + i by omega]
  have iterate_eq (i : ℕ) :
      μ ((h : ℤ) - 1 + k - i) (μ (-1 + (i : ℤ)) a b) x =
        (G.iterateBlock ha hb i N x : V) := by
    simp only [iterateBlock, modeBlock_apply]
    rw [show (h : ℤ) + k - i + N - N - 1 = (h : ℤ) - 1 + k - i by omega,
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
  have finite :
      (∑ i ∈ Finset.range h, ((h - 1).choose i : ℂ) • G.iterateBlock ha hb i 3) =
        (∑ i ∈ Finset.range 3, G.modeProduct ha hb 3 (2 - (i : ℤ))) +
        ∑ i ∈ Finset.range 4, G.modeProduct hb ha 3 (3 - (i : ℤ)) :=
    G.finite_borcherds_iterate 3 hh ha hb
  have trace_eq := congrArg (LinearMap.trace ℂ (G.grade 3)) finite
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, sub_zero, Int.reduceSub, zero_add, middle, add_zero,
    map_add, map_sum, map_smul, smul_eq_mul] at trace_eq
  rw [cyclic ha hb 2, cyclic hb ha 2, cyclic ha hb 0, cyclic hb ha 0,
    cyclic hb ha 3] at trace_eq
  simp only [map_add]
  linear_combination -trace_eq

/-- Borcherds commutation between arbitrary source and target grades.
The reversed composite uses the grade determined by keeping both mode indices. -/
theorem modeBlock_commutator {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (d e t : ℤ) :
    (G.modeBlock ha e t).comp (G.modeBlock hb d e) -
      (G.modeBlock hb (d + t - e) t).comp (G.modeBlock ha d (d + t - e)) =
      ∑ j ∈ Finset.range (h + k), integerBinomial ((h : ℤ) + e - t - 1) j •
        G.modeBlock (G.mode_mem ha hb j) d t := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let p := (h : ℤ) + e - t - 1
  let q := (k : ℤ) + d - e - 1
  have raw := (F.borcherds a b x p q 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial p j • μ (p + q - j) (μ (0 + (j : ℤ)) a b) x) =
    ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial 0 j) •
      (μ (p + 0 - j) a (μ (q + j) b x) -
        epsilon 0 • μ (q + 0 - j) b (μ (p + j) a x)) at raw
  rw [finsum_range (n := h + k) (fun j hj => ?_)] at raw
  swap
  · have mem := G.mode_mem ha hb (0 + (j : ℤ))
    rw [G.negative _ (by omega), Submodule.mem_bot] at mem
    rw [mem, map_zero, LinearMap.zero_apply, smul_zero]
  rw [finsum_eq_single _ 0] at raw
  swap
  · intro j hj
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]
  have outer (j : ℕ) : (h : ℤ) + k - j - 1 + d - t - 1 = p + q - j := by
    dsimp [p, q]
    omega
  have revB : (k : ℤ) + (d + t - e) - t - 1 = q := by dsimp [q]; omega
  have revA : (h : ℤ) + d - (d + t - e) - 1 = p := by dsimp [p]; omega
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, LinearMap.comp_apply,
    modeBlock_apply, outer, revB, revA]
  simp only [Nat.cast_zero, add_zero, zero_add, sub_zero, pow_zero, one_mul, one_smul,
    show integerBinomial 0 0 = 1 by simp [integerBinomial],
    show epsilon 0 = 1 by simp [epsilon]] at raw
  exact raw.symm

private theorem finite_borcherds_commutator {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (n s : ℤ) :
    G.modeProduct ha hb n (n + s) - G.modeProduct hb ha n (n - s) =
      ∑ j ∈ Finset.range (h + k),
        integerBinomial ((h : ℤ) - 1 + s) j • G.iterateBlock ha hb (j + 1) n := by
  have idx : n + n - (n + s) = n - s := by omega
  have coeff : (h : ℤ) + (n + s) - n - 1 = h - 1 + s := by omega
  rw [modeProduct, modeProduct]
  rw [← idx, G.modeBlock_commutator ha hb, coeff]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [modeBlock_apply, iterateBlock, Nat.cast_add, Nat.cast_one]
  rw [show (j : ℤ) + 1 - 1 = j by omega,
    show (h : ℤ) + k - j - 1 = h + k - ((j : ℤ) + 1) by omega]

/-- Rectangular cyclicity with a mark at each end of an actual grade cut.
The difference records the failure of the downward leg to intertwine the marks. -/
theorem trace_marked_shift {n l : ℤ} [FiniteDimensional ℂ (G.grade n)]
    [FiniteDimensional ℂ (G.grade l)]
    (M : Module.End ℂ (G.grade n)) (M' : Module.End ℂ (G.grade l))
    (up : G.grade l →ₗ[ℂ] G.grade n) (down : G.grade n →ₗ[ℂ] G.grade l) :
    LinearMap.trace ℂ (G.grade n) (M.comp (up.comp down)) =
      LinearMap.trace ℂ (G.grade l) (M'.comp (down.comp up)) +
      LinearMap.trace ℂ (G.grade l) ((down.comp M - M'.comp down).comp up) := by
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm' down (M.comp up)]
  rw [LinearMap.sub_comp, map_sub, LinearMap.comp_assoc, LinearMap.comp_assoc]
  abel

/-- The trace of the actual commutator of modes with shifts `-s` and `s`. -/
def shiftedCommutatorTrace {h k : ℤ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (n s : ℤ) : ℂ :=
  LinearMap.trace ℂ (G.grade n)
    (G.modeProduct ha hb n (n + s) - G.modeProduct hb ha n (n - s))

/-- For a nonnegative first mode index `p`, the trace of the commutator
is the finite binomial sum of ordinary zero-mode traces. -/
theorem shiftedCommutatorTrace_eq_sum {h k p : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (n s : ℤ)
    (hp : (h : ℤ) - 1 + s = p) (hlen : p < h + k) :
    G.shiftedCommutatorTrace ha hb n s =
      ∑ j ∈ Finset.range (p + 1),
        (p.choose j : ℂ) * LinearMap.trace ℂ (G.grade n) (G.iterateBlock ha hb (j + 1) n) := by
  rw [shiftedCommutatorTrace, G.finite_borcherds_commutator ha hb, hp, map_sum]
  simp only [map_smul, smul_eq_mul, integerBinomial, Ring.choose_natCast, Int.cast_natCast]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hj
  rw [Nat.choose_eq_zero_of_lt (by simpa using hj : p < j), Nat.cast_zero, zero_mul]

/-- In shift one, cycling the reversed order down to grade two produces a
second commutator. Its reversed product factors through the zero grade one. -/
theorem trace_shift_one_grade_three {h k : ℤ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (h₁ : G.grade 1 = ⊥)
    [FiniteDimensional ℂ (G.grade 2)] [FiniteDimensional ℂ (G.grade 3)] :
    LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 4) =
      G.shiftedCommutatorTrace ha hb 3 1 + G.shiftedCommutatorTrace ha hb 2 1 := by
  have zero : G.modeBlock ha 2 1 = 0 := by
    ext x
    have hx : (G.modeBlock ha 2 1 x : V) ∈ (⊥ : Submodule ℂ V) :=
      (le_of_eq h₁) (G.modeBlock ha 2 1 x).property
    simpa only [LinearMap.zero_apply, Submodule.coe_zero, Submodule.mem_bot] using hx
  have cyclic : LinearMap.trace ℂ (G.grade 3) (G.modeProduct hb ha 3 2) =
      LinearMap.trace ℂ (G.grade 2) (G.modeProduct ha hb 2 3) :=
    LinearMap.trace_comp_comm' _ _
  unfold shiftedCommutatorTrace
  change _ = LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 4 - G.modeProduct hb ha 3 2) +
    LinearMap.trace ℂ (G.grade 2) (G.modeProduct ha hb 2 3 - G.modeProduct hb ha 2 1)
  rw [map_sub, map_sub, cyclic, show G.modeProduct hb ha 2 1 = 0 by simp [modeProduct, zero],
    map_zero, sub_zero, sub_add_cancel]

private def loweringTrace {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (m n : ℕ) : ℂ :=
  LinearMap.trace ℂ (G.grade n)
    (G.modeProduct ha hb n ((n : ℤ) - m) + G.modeProduct hb ha n ((n : ℤ) - m))

private theorem loweringTrace_eq_zero {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) {m n : ℕ} (hn : n < m) :
    G.loweringTrace ha hb m n = 0 := by
  have zero {u v : ℕ} {c d : V} (hc : c ∈ G.grade u) (hd : d ∈ G.grade v) :
      G.modeProduct hc hd n ((n : ℤ) - m) = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [modeProduct, LinearMap.comp_apply, modeBlock_apply G hc, LinearMap.zero_apply,
      Submodule.coe_zero, G.modeBlock_negative hd (show (n : ℤ) - m < 0 by omega), map_zero]
  simp only [loweringTrace, zero ha hb, zero hb ha, add_zero, map_zero]

/-- Cycling across the two grades turns the shift step into the difference
of the commutators at the positive and negative shifts. -/
private theorem loweringTrace_add {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] (m n : ℕ) :
    G.loweringTrace ha hb m (n + m) = G.loweringTrace ha hb m n +
      ∑ j ∈ Finset.range (h + k),
        (integerBinomial ((h : ℤ) - 1 + m) j - integerBinomial ((h : ℤ) - 1 - m) j) *
          LinearMap.trace ℂ (G.grade n) (G.iterateBlock ha hb (j + 1) n) := by
  let tr := LinearMap.trace ℂ (G.grade n)
  have cyclic {u v : ℕ} {c d : V} (hc : c ∈ G.grade u) (hd : d ∈ G.grade v) :
      LinearMap.trace ℂ (G.grade ((n + m : ℕ) : ℤ)) (G.modeProduct hc hd (↑(n + m : ℕ)) n) =
        tr (G.modeProduct hd hc n ((n : ℤ) + m)) := by
    rw [← Nat.cast_add]
    exact LinearMap.trace_comp_comm' _ _
  have pos := congrArg tr (G.finite_borcherds_commutator ha hb n (m : ℤ))
  have neg := congrArg tr (G.finite_borcherds_commutator ha hb n (-(m : ℤ)))
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, ← sub_eq_add_neg, sub_neg_eq_add] at pos neg
  simp only [loweringTrace, show (↑(n + m : ℕ) : ℤ) - m = n by push_cast; omega,
    map_add, cyclic, sub_mul, Finset.sum_sub_distrib]
  dsimp only [tr] at pos neg ⊢
  linear_combination pos - neg

private theorem sum_of_step {x c : ℕ → ℂ} {m : ℕ} (hm : 0 < m)
    (below : ∀ n < m, x n = 0) (step : ∀ n, x (n + m) = x n + c n) (n : ℕ) :
    x n = ∑ d ∈ Finset.range (n / m), c (n - (d + 1) * m) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m
    · rw [below n hn, Nat.div_eq_of_lt hn, Finset.sum_range_zero]
    · have cancel : n - m + m = n := Nat.sub_add_cancel (by omega)
      have div : n / m = (n - m) / m + 1 := by
        conv_lhs => rw [← cancel]
        rw [Nat.add_div_right _ hm]
      rw [← cancel, step, ih (n - m) (by omega), cancel, div, Finset.sum_range_succ']
      rw [zero_add, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      rw [Nat.sub_sub, show m + (d + 1) * m = (d + 1 + 1) * m by ring]

/-- The ordinary one-point trace of the contraction `a_(i-1)b` on grade `n`. -/
def iterateTraceAt {h k : ℤ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (i : ℕ) (n : ℤ) : ℂ :=
  G.zeroModeTraceAt n (h + k - i) (μ ((i : ℤ) - 1) a b)

theorem iterateTraceAt_eq {h k : ℤ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (i : ℕ) (n : ℤ) :
    G.iterateTraceAt ha hb i n = LinearMap.trace ℂ (G.grade n) (G.iterateBlock ha hb i n) := by
  unfold iterateTraceAt iterateBlock
  apply G.zeroModeTraceAt_eq

/-- The finite one-point expansion of the shifted commutator, including
negative mode indices with their integer binomial coefficients. -/
theorem shiftedCommutatorTrace_eq_onePoint {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (n s : ℤ) :
    G.shiftedCommutatorTrace ha hb n s =
      ∑ j ∈ Finset.range (h + k), integerBinomial ((h : ℤ) - 1 + s) j *
        G.iterateTraceAt ha hb (j + 1) n := by
  rw [shiftedCommutatorTrace, G.finite_borcherds_commutator ha hb, map_sum]
  simp only [map_smul, smul_eq_mul, iterateTraceAt_eq]

/-- The two orders of a lowering-and-raising pair telescope to one-point
traces on the grades reached by repeated downward shifts. -/
theorem trace_lowering_pair {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] (m n : ℕ) (hm : 0 < m) :
    LinearMap.trace ℂ (G.grade n)
        (G.modeProduct ha hb n ((n : ℤ) - m) + G.modeProduct hb ha n ((n : ℤ) - m)) =
      ∑ d ∈ Finset.range (n / m), ∑ j ∈ Finset.range (h + k),
        (integerBinomial ((h : ℤ) - 1 + m) j - integerBinomial ((h : ℤ) - 1 - m) j) *
          G.iterateTraceAt ha hb (j + 1) (↑(n - (d + 1) * m : ℕ)) := by
  simp only [iterateTraceAt_eq]
  exact sum_of_step hm (fun _ hn => G.loweringTrace_eq_zero ha hb hn)
    (G.loweringTrace_add ha hb m) n

/-- The coefficientwise torus trace relation for ordinary modes. The summand
at `(m, d, j)` in the correction uses shift `m + 1`, its `d + 1`-st multiple,
and the zero mode of `a_j b` on grade `N - (d + 1) * (m + 1)`. -/
theorem two_zero_mode_trace_torus {h k : ℕ} {a b : V}
    (hh : 0 < h) (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] (N : ℕ) :
    LinearMap.trace ℂ (G.grade N) (G.modeProduct ha hb N N) =
      (∑ i ∈ Finset.range h,
        ((h - 1).choose i : ℂ) * LinearMap.trace ℂ (G.grade N) (G.iterateBlock ha hb i N)) -
      ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range (N / (m + 1)), ∑ j ∈ Finset.range (h + k),
        (integerBinomial ((h : ℤ) - 1 + (m + 1 : ℕ)) j -
          integerBinomial ((h : ℤ) - 1 - (m + 1 : ℕ)) j) *
          LinearMap.trace ℂ (G.grade (↑(N - (d + 1) * (m + 1) : ℕ)))
            (G.iterateBlock ha hb (j + 1) (↑(N - (d + 1) * (m + 1) : ℕ))) := by
  let tr := LinearMap.trace ℂ (G.grade N)
  have iterate := congrArg tr (G.finite_borcherds_iterate N hh ha hb)
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at iterate
  rw [Finset.sum_range_succ'] at iterate
  have cyclic : tr (G.modeProduct hb ha N N) = tr (G.modeProduct ha hb N N) :=
    LinearMap.trace_comp_comm' _ _
  simp only [Nat.cast_zero, sub_zero, cyclic] at iterate
  have shifts : (∑ m ∈ Finset.range N, G.loweringTrace ha hb (m + 1) N) =
      (∑ i ∈ Finset.range N, tr (G.modeProduct ha hb N ((N : ℤ) - 1 - i))) +
        ∑ i ∈ Finset.range N, tr (G.modeProduct hb ha N ((N : ℤ) - (↑(i + 1 : ℕ) : ℤ))) := by
    simp only [tr, loweringTrace, map_add, Finset.sum_add_distrib, Nat.cast_add, Nat.cast_one,
      sub_add_eq_sub_sub, sub_right_comm (N : ℤ) _ 1]
  have coefficient (m : ℕ) : G.loweringTrace ha hb (m + 1) N =
      ∑ d ∈ Finset.range (N / (m + 1)), ∑ j ∈ Finset.range (h + k),
        (integerBinomial ((h : ℤ) - 1 + (m + 1 : ℕ)) j -
          integerBinomial ((h : ℤ) - 1 - (m + 1 : ℕ)) j) *
          LinearMap.trace ℂ (G.grade (↑(N - (d + 1) * (m + 1) : ℕ)))
            (G.iterateBlock ha hb (j + 1) (↑(N - (d + 1) * (m + 1) : ℕ))) :=
    sum_of_step (Nat.succ_pos m) (fun _ hn => G.loweringTrace_eq_zero ha hb hn)
      (G.loweringTrace_add ha hb (m + 1)) N
  change tr (G.modeProduct ha hb N N) = _
  simp_rw [← coefficient]
  rw [shifts]
  linear_combination -iterate

/-- The one-point expression for two ordinary zero modes on grade `n`. -/
def twoZeroModeTraceRead {h k : ℕ} {a b : V} (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    (n : ℕ) : ℂ :=
  (∑ i ∈ Finset.range h, ((h - 1).choose i : ℂ) * G.iterateTraceAt ha hb i n) -
    ∑ m ∈ Finset.range n, ∑ d ∈ Finset.range (n / (m + 1)), ∑ j ∈ Finset.range (h + k),
      (integerBinomial ((h : ℤ) - 1 + (m + 1 : ℕ)) j -
        integerBinomial ((h : ℤ) - 1 - (m + 1 : ℕ)) j) *
        G.iterateTraceAt ha hb (j + 1) (↑(n - (d + 1) * (m + 1) : ℕ))

theorem twoZeroModeTraceRead_eq {h k : ℕ} {a b : V} (hh : 0 < h)
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] (n : ℕ) :
    G.twoZeroModeTraceRead ha hb n =
      LinearMap.trace ℂ (G.grade n) (G.modeProduct ha hb n n) := by
  simpa only [twoZeroModeTraceRead, iterateTraceAt_eq] using
    (G.two_zero_mode_trace_torus hh ha hb n).symm

private theorem iterateBlock_apply {h k : ℤ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (i : ℕ) (n : ℤ) (x : G.grade n) :
    (G.iterateBlock ha hb i n x : V) =
      μ (h + k - i - 1) (μ ((i : ℤ) - 1) a b) x := by
  simp only [iterateBlock, modeBlock_apply, add_sub_cancel_right]

private theorem conformal_translationBlock {k : ℕ} {ω b : V}
    (hω : ω ∈ G.grade (2 : ℕ)) (hb : b ∈ G.grade k)
    (translate : F.translation = μ 0 ω) (n : ℤ) :
    G.iterateBlock hω hb 1 n = -(k : ℂ) • G.modeBlock hb n n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have blocks := G.finite_borcherds_commutator hω hb n (-1)
  rw [show ((2 : ℕ) : ℤ) - 1 + (-1) = 0 by decide,
    ← Nat.sub_add_cancel (show 1 ≤ 2 + k by omega), Finset.sum_range_succ'] at blocks
  simp only [integerBinomial, Ring.choose_zero_pos ℤ (Nat.succ_pos _),
    Int.cast_zero, zero_smul, Finset.sum_const_zero, Ring.choose_zero_right, Int.cast_one,
    one_smul, zero_add] at blocks
  have comm := congrArg (fun T : Module.End ℂ (G.grade n) => (T x : V)) blocks
  simp only [LinearMap.sub_apply, Submodule.coe_sub, modeProduct, LinearMap.comp_apply,
    modeBlock_apply, iterateBlock_apply, Nat.cast_ofNat, Nat.cast_one, sub_self,
    show (2 : ℤ) + k - 1 - 1 = k by omega,
    show (k : ℤ) + n - (n + -1) - 1 = k by omega,
    show (2 : ℤ) + (n + -1) - n - 1 = 0 by omega,
    show (k : ℤ) + (n - -1) - n - 1 = k by omega,
    show (2 : ℤ) + n - (n - -1) - 1 = 0 by omega] at comm
  have cov := congrArg (fun T : Module.End ℂ V => T x) (F.covariance b (k : ℤ))
  change F.translation (μ (k : ℤ) b x) - μ (k : ℤ) b (F.translation x) =
    -((k : ℤ) : ℂ) • μ ((k : ℤ) - 1) b x at cov
  rw [translate] at cov
  simpa only [iterateBlock_apply, LinearMap.smul_apply, Submodule.coe_smul, modeBlock_apply,
    Nat.cast_ofNat, Nat.cast_one, Int.cast_natCast, sub_self, add_sub_cancel_right,
    show (2 : ℤ) + k - 1 - 1 = k by omega] using comm.symm.trans cov

private theorem conformal_zeroMode {ω : V} (hω : ω ∈ G.grade (2 : ℕ))
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n → μ 1 ω x = (n : ℂ) • x)
    (n : ℕ) : G.modeBlock hω n n = (n : ℂ) • LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simpa only [modeBlock_apply, add_sub_cancel_right, Nat.cast_ofNat, Int.reduceSub,
    LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul] using energy n x.property

private theorem conformal_energyBlock {k : ℕ} {ω b : V}
    (hω : ω ∈ G.grade (2 : ℕ)) (hb : b ∈ G.grade k)
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n → μ 1 ω x = (n : ℂ) • x)
    (n : ℕ) : G.iterateBlock hω hb 2 n = (k : ℂ) • G.modeBlock hb n n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [iterateBlock_apply, modeBlock_apply, Nat.cast_ofNat,
    show (2 : ℤ) + k - 2 - 1 = k - 1 by omega, Int.reduceSub, energy k hb,
    LinearMap.smul_apply, Submodule.coe_smul, add_sub_cancel_right, map_smul]

/-- The ordinary one-point coefficient of `L_{-2} b` for a homogeneous
primary `b`. Here `iterateBlock hω hb 0 N` is the restricted zero mode of
`ω_{-1} b = L_{-2} b`, and the two finite ranges count the positive shift
`m + 1` and the positive multiple `d + 1`. -/
theorem primary_L_neg_two_trace {k : ℕ} {ω b : V}
    (hω : ω ∈ G.grade (2 : ℕ)) (hb : b ∈ G.grade k)
    (translate : F.translation = μ 0 ω)
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n → μ 1 ω x = (n : ℂ) • x)
    (highest : ∀ j : ℤ, 1 < j → μ j ω b = 0)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] (N : ℕ) :
    LinearMap.trace ℂ (G.grade N) (G.iterateBlock hω hb 0 N) =
      ((N : ℂ) + k) * LinearMap.trace ℂ (G.grade N) (G.modeBlock hb N N) +
        2 * (k : ℂ) * ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range (N / (m + 1)),
          ((m + 1 : ℕ) : ℂ) *
            LinearMap.trace ℂ (G.grade (↑(N - (d + 1) * (m + 1) : ℕ)))
              (G.modeBlock hb (↑(N - (d + 1) * (m + 1) : ℕ))
                (↑(N - (d + 1) * (m + 1) : ℕ))) := by
  have correction (m n : ℕ) :
      (∑ j ∈ Finset.range (2 + k),
        (integerBinomial ((2 : ℤ) - 1 + (m + 1 : ℕ)) j -
          integerBinomial ((2 : ℤ) - 1 - (m + 1 : ℕ)) j) *
            LinearMap.trace ℂ (G.grade n) (G.iterateBlock hω hb (j + 1) n)) =
        2 * (k : ℂ) * (((m + 1 : ℕ) : ℂ) *
          LinearMap.trace ℂ (G.grade n) (G.modeBlock hb n n)) := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
    · simp only [integerBinomial, Ring.choose_one_right, G.conformal_energyBlock hω hb energy,
        map_smul, smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast]
      ring
    · intro j _ hj
      rcases Nat.eq_zero_or_pos j with rfl | hj₀
      · simp [integerBinomial]
      · have vanish : G.iterateBlock hω hb (j + 1) n = 0 := by
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          simp only [iterateBlock_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
            highest j (by omega), map_zero, LinearMap.zero_apply, Submodule.coe_zero]
        rw [vanish, map_zero, mul_zero]
  have trace := G.two_zero_mode_trace_torus (h := 2) (by decide) hω hb N
  simp only [modeProduct, G.conformal_zeroMode hω energy, LinearMap.smul_comp, LinearMap.id_comp,
    map_smul, smul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    one_mul, zero_add,
    G.conformal_translationBlock hω hb translate, correction, ← Finset.mul_sum] at trace
  simp only [← Finset.mul_sum]
  linear_combination -trace

private theorem lowering_products_trace_zero {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {N : ℕ}
    (vanish : ∀ n ≤ N, ∀ j < h + k,
      LinearMap.trace ℂ (G.grade n) (G.iterateBlock ha hb (j + 1) n) = 0)
    (s : ℕ) (hs : 0 < s) (n : ℕ) (hn : n ≤ N) :
    LinearMap.trace ℂ (G.grade n) (G.modeProduct ha hb n ((n : ℤ) - s)) = 0 ∧
      LinearMap.trace ℂ (G.grade n) (G.modeProduct hb ha n ((n : ℤ) - s)) = 0 := by
  have comm (d : ℕ) (hd : d ≤ N) (r : ℤ) :
      LinearMap.trace ℂ (G.grade d) (G.modeProduct ha hb d ((d : ℤ) + r)) =
        LinearMap.trace ℂ (G.grade d) (G.modeProduct hb ha d ((d : ℤ) - r)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, G.finite_borcherds_commutator ha hb d r, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [map_smul, vanish d hd j (Finset.mem_range.mp hj), smul_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases below : n < s
    · have zero {u v : ℕ} {x y : V} (hx : x ∈ G.grade u) (hy : y ∈ G.grade v) :
          G.modeProduct hx hy n ((n : ℤ) - s) = 0 := by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        simp only [modeProduct, LinearMap.comp_apply, modeBlock_apply G hx,
          G.modeBlock_negative hy (show (n : ℤ) - s < 0 by omega), map_zero,
          LinearMap.zero_apply, Submodule.coe_zero]
      simp only [zero ha hb, zero hb ha, map_zero, and_self]
    · let d := n - s
      have level : (n : ℤ) - s = d := by dsimp [d]; omega
      have up : (d : ℤ) + s = n := by omega
      have hd : d ≤ N := by dsimp [d]; omega
      obtain ⟨first, second⟩ := ih d (by dsimp [d]; omega) hd
      rw [level]
      constructor
      · calc
          _ = LinearMap.trace ℂ (G.grade d) (G.modeProduct hb ha d n) :=
            LinearMap.trace_comp_comm' _ _
          _ = 0 := by
            rw [← up, ← sub_neg_eq_add, ← comm d hd (-(s : ℤ)), ← sub_eq_add_neg]
            exact first
      · calc
          _ = LinearMap.trace ℂ (G.grade d) (G.modeProduct ha hb d n) :=
            LinearMap.trace_comp_comm' _ _
          _ = 0 := by rw [← up, comm d hd s, second]

/-- The conformal mode `L_r b` is homogeneous of weight `k-r`. -/
theorem virasoroMode_mem {k : ℤ} {ω b : V} (hω : ω ∈ G.grade 2) (hb : b ∈ G.grade k)
    (r : ℤ) : μ (r + 1) ω b ∈ G.grade (k - r) := by
  simpa only [show (2 : ℤ) + k - (r + 1) - 1 = k - r by omega] using
    G.mode_mem hω hb (r + 1)

private theorem negative_virasoro_blocks {k : ℕ} {ω b : V}
    (hω : ω ∈ G.grade (2 : ℕ)) (hb : b ∈ G.grade k) (m n : ℕ) :
    G.modeBlock (G.virasoroMode_mem hω hb (-(m : ℤ) - 2)) n n +
        G.modeBlock (G.virasoroMode_mem hω hb (-(m : ℤ) - 1)) n n =
      (∑ i ∈ Finset.range n, ((-1 : ℂ) ^ i * integerBinomial (-(m : ℤ) - 1) i) •
        G.modeProduct hω hb n ((n : ℤ) - m - 1 - i)) -
      (∑ i ∈ Finset.range (n + 1),
        (epsilon (-(m : ℤ) - 1) * ((-1 : ℂ) ^ i * integerBinomial (-(m : ℤ) - 1) i)) •
          G.modeProduct hb hω n ((n : ℤ) - i)) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let q : ℤ := (k : ℤ) + m
  let r : ℤ := -(m : ℤ) - 1
  let c (i : ℕ) : ℂ := (-1 : ℂ) ^ i * integerBinomial r i
  let first (i : ℕ) : V := c i • G.modeProduct hω hb n ((n : ℤ) - m - 1 - i) x
  let second (i : ℕ) : V := (epsilon r * c i) • G.modeProduct hb hω n ((n : ℤ) - i) x
  have first_tail (i : ℕ) (hi : n ≤ i) : first i = 0 := by
    simp only [first, modeProduct, LinearMap.comp_apply, modeBlock_apply G hω,
      G.modeBlock_negative hb (show (n : ℤ) - m - 1 - i < 0 by omega), map_zero, smul_zero]
  have second_tail (i : ℕ) (hi : n + 1 ≤ i) : second i = 0 := by
    simp only [second, modeProduct, LinearMap.comp_apply, modeBlock_apply G hb,
      G.modeBlock_negative hω (show (n : ℤ) - i < 0 by omega), map_zero, smul_zero]
  have raw := (F.borcherds ω b x 1 q r).2.2.2
  change (∑ᶠ i : ℕ, integerBinomial 1 i • μ (1 + q - i) (μ (r + i) ω b) x) =
    ∑ᶠ i : ℕ, c i •
      (μ (1 + r - i) ω (μ (q + i) b x) - epsilon r • μ (q + r - i) b (μ (1 + i) ω x)) at raw
  have first_eq (i : ℕ) : c i • μ (1 + r - i) ω (μ (q + i) b x) = first i := by
    simp only [first, modeProduct, LinearMap.comp_apply, modeBlock_apply, Nat.cast_ofNat]
    rw [show (2 : ℤ) + ((n : ℤ) - m - 1 - i) - n - 1 = 1 + r - i by dsimp [r]; omega,
      show (k : ℤ) + n - ((n : ℤ) - m - 1 - i) - 1 = q + i by dsimp [q]; omega]
  have second_eq (i : ℕ) :
      (c i * epsilon r) • μ (q + r - i) b (μ (1 + i) ω x) = second i := by
    simp only [second, modeProduct, LinearMap.comp_apply, modeBlock_apply, Nat.cast_ofNat]
    rw [mul_comm (c i), show (k : ℤ) + ((n : ℤ) - i) - n - 1 = q + r - i by
      dsimp [q, r]; omega, show (2 : ℤ) + n - ((n : ℤ) - i) - 1 = 1 + i by omega]
  simp_rw [smul_sub, smul_smul, first_eq, second_eq] at raw
  have finite {f : ℕ → V} {j : ℕ} (tail : ∀ i ≥ j, f i = 0) :
      Function.HasFiniteSupport f :=
    (Finset.range j).finite_toSet.subset fun _ hi =>
      Finset.mem_range.mpr (Nat.lt_of_not_ge fun hn => hi (tail _ hn))
  rw [finsum_sub_distrib (finite first_tail) (finite second_tail),
    finsum_range first_tail, finsum_range second_tail,
    finsum_range (n := 2) (fun i hi => by
      rw [integerBinomial, ← Int.natCast_one, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega : 1 < i), Int.cast_natCast, Nat.cast_zero, zero_smul])]
    at raw
  have iterates :
    (∑ i ∈ Finset.range 2, integerBinomial 1 i • μ (1 + q - i) (μ (r + i) ω b) x) =
      μ (1 + q) (μ r ω b) x + μ (1 + q - 1) (μ (r + 1) ω b) x := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      integerBinomial, Ring.choose_zero_right, Ring.choose_one_right, Int.cast_one,
      add_zero, sub_zero, zero_add, one_smul]
  rw [iterates] at raw
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, modeBlock_apply,
    add_sub_cancel_right]
  have outer₁ : (k : ℤ) - (-(m : ℤ) - 2) - 1 = 1 + q := by dsimp [q]; omega
  have outer₂ : (k : ℤ) - (-(m : ℤ) - 1) - 1 = 1 + q - 1 := by dsimp [q]; omega
  have inner₁ : -(m : ℤ) - 2 + 1 = r := by dsimp [r]; omega
  have inner₂ : -(m : ℤ) - 1 + 1 = r + 1 := rfl
  rw [outer₁, outer₂, inner₁, inner₂]
  exact raw

/-- If a homogeneous state's zero-mode traces and those of its positive
Virasoro iterates vanish through grade `N`, every negative Virasoro mode
on that state has vanishing zero-mode traces through grade `N`. -/
theorem negative_virasoro_trace_zero {k : ℕ} {ω b : V}
    (hω : ω ∈ G.grade (2 : ℕ)) (hb : b ∈ G.grade k)
    (translate : F.translation = μ 0 ω)
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n → μ 1 ω x = (n : ℂ) • x)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {N : ℕ}
    (vanish : ∀ n ≤ N, LinearMap.trace ℂ (G.grade n) (G.modeBlock hb n n) = 0)
    (positive : ∀ n ≤ N, ∀ j < 2 + k, 2 ≤ j →
      LinearMap.trace ℂ (G.grade n) (G.iterateBlock hω hb (j + 1) n) = 0)
    (m n : ℕ) (hn : n ≤ N) :
    LinearMap.trace ℂ (G.grade n)
      (G.modeBlock (G.virasoroMode_mem hω hb (-(m : ℤ) - 1)) n n) = 0 := by
  have translateTrace (u : ℕ) (hu : u ≤ N) :
      LinearMap.trace ℂ (G.grade u) (G.iterateBlock hω hb 1 u) = 0 := by
    rw [G.conformal_translationBlock hω hb translate, map_smul, vanish u hu, smul_zero]
  have singular (u : ℕ) (hu : u ≤ N) (j : ℕ) (hj : j < 2 + k) :
      LinearMap.trace ℂ (G.grade u) (G.iterateBlock hω hb (j + 1) u) = 0 := by
    match j with
    | 0 => exact translateTrace u hu
    | 1 => rw [G.conformal_energyBlock hω hb energy, map_smul, vanish u hu, smul_zero]
    | j + 2 => exact positive u hu (j + 2) hj (by omega)
  induction m with
  | zero =>
    have block : G.modeBlock (G.virasoroMode_mem hω hb (-(0 : ℤ) - 1)) n n =
        G.iterateBlock hω hb 1 n := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      simp only [modeBlock_apply, iterateBlock_apply, Nat.cast_ofNat, Nat.cast_one, neg_zero,
        Int.reduceSub, add_sub_cancel_right, sub_neg_eq_add, neg_add_cancel,
        show (2 : ℤ) + k - 1 - 1 = k by omega]
    rw [block, translateTrace n hn]
  | succ m ih =>
    have raw := congrArg (LinearMap.trace ℂ (G.grade n)) (G.negative_virasoro_blocks hω hb m n)
    have left (i : ℕ) :
        LinearMap.trace ℂ (G.grade n) (G.modeProduct hω hb n ((n : ℤ) - m - 1 - i)) = 0 := by
      rw [show (n : ℤ) - m - 1 - i = (n : ℤ) - (↑(m + 1 + i) : ℤ) by push_cast; omega]
      exact (G.lowering_products_trace_zero hω hb singular (m + 1 + i) (by omega) n hn).1
    have right (i : ℕ) :
        LinearMap.trace ℂ (G.grade n) (G.modeProduct hb hω n ((n : ℤ) - i)) = 0 := by
      by_cases hi : 0 < i
      · exact (G.lowering_products_trace_zero hω hb singular i hi n hn).2
      · have iz : i = 0 := by omega
        subst i
        rw [show (n : ℤ) - (↑(0 : ℕ) : ℤ) = n by omega]
        simp only [modeProduct, G.conformal_zeroMode hω energy, LinearMap.comp_smul,
          LinearMap.comp_id, map_smul, vanish n hn, smul_zero]
    simp only [map_add, map_sub, map_sum, map_smul, left, right, smul_zero,
      Finset.sum_const_zero, sub_self, ih, add_zero] at raw
    have index : (-(↑(m + 1) : ℤ) - 1) = -(m : ℤ) - 2 := by push_cast; omega
    rw [index]
    exact raw

#print axioms two_zero_mode_trace_grade_three
#print axioms two_zero_mode_trace_torus
#print axioms primary_L_neg_two_trace
#print axioms negative_virasoro_trace_zero

end Grading

end

end D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
