/- GID: D5/S3/VertexAlgebra/StateField/GradeThreeTraceReduction
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/GradeThreeTraceReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coefficientwise Borcherds reduction of two- and three-zero-mode traces. -/

import D5.S3.VertexAlgebra.LatticeActualVertexAlgebra
import D5.S3.VertexAlgebra.StateField.BorcherdsPermutations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Trace

/-! Ordinary Borcherds and rectangular trace cyclicity reduce two- and
three-zero-mode traces to one-point traces on finite grades. -/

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

/-- Extend the ordinary grade-three zero-mode trace at weight `h` linearly
to all states by projecting the mode output onto grade three. -/
def zeroModeTrace (h : ℤ) : V →ₗ[ℂ] ℂ :=
  let pr := (G.grade 3).subtype.leftInverse
  (LinearMap.trace ℂ (G.grade 3)).comp (((μ (h - 1)).compl₂ (G.grade 3).subtype).compr₂ pr)

/-- On homogeneous states of the specified weight the extension agrees with
the trace of the restricted zero mode, independently of the complement. -/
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

#print axioms zeroModeTrace_eq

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
/-- If the tail vanishes, the finite-support sum truncates to the indicated range. -/
theorem finsum_range {f : ℕ → V} {n : ℕ} (off : ∀ i ≥ n, f i = 0) :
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

/-- The iterate state `a_(i-1)b` has weight `h + k - i`. When subtraction
underflows it is zero, so the natural weight can also be used for that state. -/
private theorem iterate_mem {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (i : ℕ) :
    μ ((i : ℤ) - 1) a b ∈ G.grade (↑(h + k - i : ℕ) : ℤ) := by
  have mem := G.mode_mem ha hb ((i : ℤ) - 1)
  by_cases hi : i ≤ h + k
  · rwa [show (h : ℤ) + k - ((i : ℤ) - 1) - 1 = (↑(h + k - i : ℕ) : ℤ) by
      push_cast [hi]
      omega] at mem
  · rw [G.negative _ (by omega), Submodule.mem_bot] at mem
    rw [mem]
    exact Submodule.zero_mem _

private theorem iterateBlock_eq_modeBlock {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) {i : ℕ} (hi : i ≤ h + k) (n : ℤ) :
    G.iterateBlock ha hb i n = G.modeBlock (G.iterate_mem ha hb i) n n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [iterateBlock, modeBlock_apply]
  rw [Nat.cast_sub hi, Nat.cast_add]

private theorem finite_borcherds_rectangular {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (n e s : ℤ) :
    (G.modeBlock ha (e + s) e).comp (G.modeBlock hb n (e + s)) -
        (G.modeBlock hb (n - s) e).comp (G.modeBlock ha n (n - s)) =
      ∑ j ∈ Finset.range (h + k),
        integerBinomial ((h : ℤ) - 1 + s) j •
          G.modeBlock (G.iterate_mem ha hb (j + 1)) n e := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let p : ℤ := (h : ℤ) - 1 + s
  let q : ℤ := (k : ℤ) - 1 + n - e - s
  have raw := (F.borcherds a b x p q 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial p j • μ (p + q - j) (μ (0 + j) a b) x) =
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
  have iterate (j : ℕ) (hj : j ∈ Finset.range (h + k)) :
      μ (p + q - j) (μ (0 + (j : ℤ)) a b) x =
        (G.modeBlock (G.iterate_mem ha hb (j + 1)) n e x : V) := by
    have hj' := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    simp only [modeBlock_apply, Nat.cast_sub hj', Nat.cast_succ, Nat.cast_add]
    rw [show (h : ℤ) + k - ((j : ℤ) + 1) + n - e - 1 = p + q - j by
      dsimp [p, q]; omega, show (j : ℤ) + 1 - 1 = 0 + j by omega]
  have forward :
      ((G.modeBlock ha (e + s) e).comp (G.modeBlock hb n (e + s)) x : V) =
        μ p a (μ q b x) := by
    simp only [LinearMap.comp_apply, modeBlock_apply]
    rw [show (h : ℤ) + (e + s) - e - 1 = p by dsimp [p]; omega,
      show (k : ℤ) + n - (e + s) - 1 = q by dsimp [q]; omega]
  have reverse :
      ((G.modeBlock hb (n - s) e).comp (G.modeBlock ha n (n - s)) x : V) =
        μ q b (μ p a x) := by
    simp only [LinearMap.comp_apply, modeBlock_apply]
    rw [show (k : ℤ) + (n - s) - e - 1 = q by dsimp [q]; omega,
      show (h : ℤ) + n - (n - s) - 1 = p by dsimp [p]; omega]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, forward, reverse]
  simp only [Nat.cast_zero, add_zero, sub_zero, pow_zero, one_mul, one_smul,
    show integerBinomial 0 0 = 1 by simp [integerBinomial],
    show epsilon 0 = 1 by simp [epsilon]] at raw
  rw [← raw]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iterate j hj]

private theorem finite_borcherds_commutator {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (n s : ℤ) :
    G.modeProduct ha hb n (n + s) - G.modeProduct hb ha n (n - s) =
      ∑ j ∈ Finset.range (h + k),
        integerBinomial ((h : ℤ) - 1 + s) j • G.iterateBlock ha hb (j + 1) n := by
  unfold modeProduct
  rw [G.finite_borcherds_rectangular ha hb n n s]
  apply Finset.sum_congr rfl
  intro j hj
  rw [G.iterateBlock_eq_modeBlock ha hb (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]

private theorem modeProduct_eq_zero_of_negative {h k : ℤ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (n e : ℤ) (he : e < 0) :
    G.modeProduct ha hb n e = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [modeProduct, LinearMap.comp_apply, modeBlock_apply G ha, LinearMap.zero_apply,
    Submodule.coe_zero, G.modeBlock_negative hb he, map_zero]

private def loweringTrace {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (m n : ℕ) : ℂ :=
  LinearMap.trace ℂ (G.grade n)
    (G.modeProduct ha hb n ((n : ℤ) - m) + G.modeProduct hb ha n ((n : ℤ) - m))

private theorem loweringTrace_eq_zero {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) {m n : ℕ} (hn : n < m) :
    G.loweringTrace ha hb m n = 0 := by
  have he : (n : ℤ) - m < 0 := by omega
  simp only [loweringTrace, G.modeProduct_eq_zero_of_negative _ _ _ _ he, add_zero, map_zero]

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

/-- The finite one-point trace expression for a two-zero-mode trace. -/
abbrev twoModeTraceReduction {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (N : ℕ) : ℂ :=
  (∑ i ∈ Finset.range h,
    ((h - 1).choose i : ℂ) * LinearMap.trace ℂ (G.grade N) (G.iterateBlock ha hb i N)) -
  ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range (N / (m + 1)), ∑ j ∈ Finset.range (h + k),
    (integerBinomial ((h : ℤ) - 1 + (m + 1 : ℕ)) j -
      integerBinomial ((h : ℤ) - 1 - (m + 1 : ℕ)) j) *
      LinearMap.trace ℂ (G.grade (↑(N - (d + 1) * (m + 1) : ℕ)))
        (G.iterateBlock ha hb (j + 1) (↑(N - (d + 1) * (m + 1) : ℕ)))

/-- The coefficientwise torus trace relation for ordinary modes. The summand
at `(m, d, j)` in the correction uses shift `m + 1`, its `d + 1`-st multiple,
and the zero mode of `a_j b` on grade `N - (d + 1) * (m + 1)`. -/
theorem two_zero_mode_trace_torus {h k : ℕ} {a b : V}
    (hh : 0 < h) (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] (N : ℕ) :
    LinearMap.trace ℂ (G.grade N) (G.modeProduct ha hb N N) =
      G.twoModeTraceReduction ha hb N := by
  unfold twoModeTraceReduction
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

private theorem trace_iterate_comp_eq_reduction {h k l : ℕ} {a b c : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (hc : c ∈ G.grade l) (hl : 0 < l)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {i : ℕ} (hi : i ≤ h + k) (N : ℕ) :
    LinearMap.trace ℂ (G.grade N) ((G.iterateBlock ha hb i N).comp (G.modeBlock hc N N)) =
      G.twoModeTraceReduction hc (G.iterate_mem ha hb i) N := by
  rw [G.iterateBlock_eq_modeBlock ha hb hi]
  exact (LinearMap.trace_comp_comm' _ _).trans
    (G.two_zero_mode_trace_torus hl hc (G.iterate_mem ha hb i) N)

/-- The one-point trace expression for the ordered shifted pair
`Tr_{V_n}(a(-m)b(m))` with positive degree shift `m`. -/
def shiftedPairTraceReduction {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (m n : ℕ) : ℂ :=
  ∑ d ∈ Finset.range (n / m), ∑ j ∈ Finset.range (k + h),
    integerBinomial ((k : ℤ) - 1 + m) j *
      LinearMap.trace ℂ (G.grade (↑(n - (d + 1) * m : ℕ)))
        (G.iterateBlock hb ha (j + 1) (↑(n - (d + 1) * m : ℕ)))

private theorem shiftedPairTrace_eq_reduction {h k : ℕ} {a b : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {m : ℕ} (hm : 0 < m) (n : ℕ) :
    LinearMap.trace ℂ (G.grade n) (G.modeProduct ha hb n ((n : ℤ) - m)) =
      G.shiftedPairTraceReduction ha hb m n := by
  refine sum_of_step (x := fun d =>
    LinearMap.trace ℂ (G.grade d) (G.modeProduct ha hb d ((d : ℤ) - m)))
    (c := fun d => ∑ j ∈ Finset.range (k + h),
    integerBinomial ((k : ℤ) - 1 + m) j *
      LinearMap.trace ℂ (G.grade d) (G.iterateBlock hb ha (j + 1) d)) hm ?_ ?_ n
  · intro d hd
    rw [G.modeProduct_eq_zero_of_negative ha hb _ _ (by omega), map_zero]
  · intro d
    have cyclic :
        LinearMap.trace ℂ (G.grade (↑(d + m : ℕ)))
          (G.modeProduct ha hb (↑(d + m : ℕ)) ((↑(d + m : ℕ) : ℤ) - m)) =
        LinearMap.trace ℂ (G.grade d) (G.modeProduct hb ha d ((d : ℤ) + m)) := by
      rw [show (↑(d + m : ℕ) : ℤ) - m = d by omega, ← Nat.cast_add]
      exact LinearMap.trace_comp_comm' _ _
    rw [cyclic]
    have comm := congrArg (LinearMap.trace ℂ (G.grade d))
      (G.finite_borcherds_commutator hb ha d m)
    simp only [map_sub, map_sum, map_smul, smul_eq_mul] at comm
    linear_combination comm

private def tripleModeProduct {h k l : ℤ} {a b c : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (hc : c ∈ G.grade l)
    (n e : ℤ) : Module.End ℂ (G.grade n) :=
  (G.modeProduct ha hb n e).comp (G.modeBlock hc n n)

private def shiftedTripleTrace {h k l : ℕ} {a b c : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (hc : c ∈ G.grade l)
    (m n : ℕ) : ℂ :=
  LinearMap.trace ℂ (G.grade n) (G.tripleModeProduct ha hb hc n ((n : ℤ) - m))

/-- The lower-grade contribution to one step of the ordered shifted triple.
The first sum comes from `[b(m), a(-m)] c(0)` and the second from
`b(m) [c(0), a(-m)]`. Both sums use only one-point traces. -/
def shiftedTripleTraceCorrection {h k l : ℕ} {a b c : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (hc : c ∈ G.grade l)
    (m n : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (k + h), integerBinomial ((k : ℤ) - 1 + m) j *
    G.twoModeTraceReduction hc (G.iterate_mem hb ha (j + 1)) n) +
  ∑ j ∈ Finset.range (l + h), integerBinomial ((l : ℤ) - 1) j *
    G.shiftedPairTraceReduction (G.iterate_mem hc ha (j + 1)) hb m (n + m)

private theorem shiftedTripleTrace_add {h k l : ℕ} {a b c : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (hc : c ∈ G.grade l) (hl : 0 < l)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {m : ℕ} (hm : 0 < m) (n : ℕ) :
    G.shiftedTripleTrace ha hb hc m (n + m) =
      G.shiftedTripleTrace ha hb hc m n + G.shiftedTripleTraceCorrection ha hb hc m n := by
  let N : ℤ := ↑(n + m : ℕ)
  let tr := LinearMap.trace ℂ (G.grade n)
  let A := G.modeBlock ha n N
  let B := G.modeBlock hb N n
  let C₀ := G.modeBlock hc n n
  let C₁ := G.modeBlock hc N N
  have grade_eq : (n : ℤ) + m = N := (Nat.cast_add n m).symm
  have grade_sub : N - m = (n : ℤ) := by rw [← grade_eq]; omega
  have cycle :
      G.shiftedTripleTrace ha hb hc m (n + m) = tr (B.comp (C₁.comp A)) := by
    unfold shiftedTripleTrace
    change LinearMap.trace ℂ (G.grade N) (G.tripleModeProduct ha hb hc N (N - m)) = _
    rw [grade_sub]
    exact LinearMap.trace_comp_comm' (B.comp C₁) A
  have first := G.finite_borcherds_commutator hb ha n m
  rw [grade_eq] at first
  have firstTrace := congrArg
    (tr.comp ((LinearMap.llcomp ℂ (G.grade n) (G.grade n) (G.grade n)).flip C₀)) first
  simp only [LinearMap.comp_apply, map_sub, map_sum, map_smul, smul_eq_mul] at firstTrace
  simp only [LinearMap.flip_apply, LinearMap.llcomp_apply'] at firstTrace
  have second := G.finite_borcherds_rectangular hc ha n N 0
  simp only [add_zero] at second
  have secondTrace := congrArg
    (tr.comp (LinearMap.llcomp ℂ (G.grade n) (G.grade N) (G.grade n) B)) second
  simp only [LinearMap.comp_apply, map_sub, map_sum, map_smul, smul_eq_mul] at secondTrace
  simp only [LinearMap.llcomp_apply'] at secondTrace
  have shifted (j : ℕ) :
      tr (B.comp (G.modeBlock (G.iterate_mem hc ha (j + 1)) n N)) =
        G.shiftedPairTraceReduction (G.iterate_mem hc ha (j + 1)) hb m (n + m) := by
    have hpair := G.shiftedPairTrace_eq_reduction (G.iterate_mem hc ha (j + 1)) hb hm (n + m)
    change LinearMap.trace ℂ (G.grade N)
      (G.modeProduct (G.iterate_mem hc ha (j + 1)) hb N (N - m)) = _ at hpair
    rw [grade_sub] at hpair
    exact (LinearMap.trace_comp_comm' _ _).trans hpair
  have firstSum : (∑ j ∈ Finset.range (k + h), integerBinomial ((k : ℤ) - 1 + m) j *
      tr ((G.iterateBlock hb ha (j + 1) n).comp C₀)) =
      ∑ j ∈ Finset.range (k + h), integerBinomial ((k : ℤ) - 1 + m) j *
        G.twoModeTraceReduction hc (G.iterate_mem hb ha (j + 1)) n := by
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    exact G.trace_iterate_comp_eq_reduction hb ha hc hl
      (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) n
  rw [firstSum] at firstTrace
  simp_rw [shifted] at secondTrace
  rw [cycle]
  unfold shiftedTripleTraceCorrection shiftedTripleTrace tripleModeProduct
  change tr (B.comp (C₁.comp A)) =
    tr ((G.modeProduct ha hb n ((n : ℤ) - m)).comp C₀) + _
  change tr ((B.comp A).comp C₀) -
    tr ((G.modeProduct ha hb n ((n : ℤ) - m)).comp C₀) = _ at firstTrace
  change tr (B.comp (C₁.comp A)) - tr (B.comp (A.comp C₀)) = _ at secondTrace
  change tr (B.comp (C₁.comp A)) - tr ((B.comp A).comp C₀) = _ at secondTrace
  linear_combination firstTrace + secondTrace

private theorem shiftedTripleTrace_eq_sum {h k l : ℕ} {a b c : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (hc : c ∈ G.grade l) (hl : 0 < l)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {m : ℕ} (hm : 0 < m) (N : ℕ) :
    G.shiftedTripleTrace ha hb hc m N =
      ∑ d ∈ Finset.range (N / m), G.shiftedTripleTraceCorrection ha hb hc m (N - (d + 1) * m) := by
  apply sum_of_step hm _ (G.shiftedTripleTrace_add ha hb hc hl hm)
  intro n hn
  simp only [shiftedTripleTrace, tripleModeProduct,
    G.modeProduct_eq_zero_of_negative ha hb _ _ (by omega : (n : ℤ) - m < 0),
    LinearMap.zero_comp, map_zero]

/-- The coefficientwise three-zero-mode trace formula in the ordinary-mode
convention, with (b(0)a(0)c(0)) in the order isolated by Borcherds iteration.
The first sum reduces the two-zero-mode traces of `a_(i-1)b` and `c` on
grade `N`. Each remaining summand is a one-point expression for the
commutator corrections on grades below the original coefficient. -/
theorem three_zero_mode_trace_torus {h k l : ℕ} {a b c : V}
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (hc : c ∈ G.grade l)
    (hh : 0 < h) (hl : 0 < l)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] (N : ℕ) :
    LinearMap.trace ℂ (G.grade N)
      ((G.modeProduct hb ha N N).comp (G.modeBlock hc N N)) =
      (∑ i ∈ Finset.range h, ((h - 1).choose i : ℂ) *
        G.twoModeTraceReduction hc (G.iterate_mem ha hb i) N) -
      ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range (N / (m + 1)),
        (G.shiftedTripleTraceCorrection ha hb hc (m + 1) (N - (d + 1) * (m + 1)) +
          G.shiftedTripleTraceCorrection hb ha hc (m + 1) (N - (d + 1) * (m + 1))) := by
  let tr := LinearMap.trace ℂ (G.grade N)
  let C₀ := G.modeBlock hc N N
  have iterate := congrArg
    (tr.comp ((LinearMap.llcomp ℂ (G.grade N) (G.grade N) (G.grade N)).flip C₀))
    (G.finite_borcherds_iterate N hh ha hb)
  simp only [LinearMap.comp_apply, map_add, map_sum, map_smul, smul_eq_mul] at iterate
  simp only [LinearMap.flip_apply, LinearMap.llcomp_apply'] at iterate
  have pair : (∑ i ∈ Finset.range h, ((h - 1).choose i : ℂ) *
      tr ((G.iterateBlock ha hb i N).comp C₀)) =
      ∑ i ∈ Finset.range h, ((h - 1).choose i : ℂ) *
        G.twoModeTraceReduction hc (G.iterate_mem ha hb i) N := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    exact G.trace_iterate_comp_eq_reduction ha hb hc hl
      ((Finset.mem_range.mp hi).le.trans (Nat.le_add_right h k)) N
  rw [pair, Finset.sum_range_succ'] at iterate
  simp only [Nat.cast_zero, sub_zero] at iterate
  have shifts (x y : ℕ) {u v : V} (hu : u ∈ G.grade x) (hv : v ∈ G.grade y) (m : ℕ) :
      tr ((G.modeProduct hu hv N ((N : ℤ) - (m + 1 : ℕ))).comp C₀) =
        ∑ d ∈ Finset.range (N / (m + 1)),
          G.shiftedTripleTraceCorrection hu hv hc (m + 1) (N - (d + 1) * (m + 1)) :=
    G.shiftedTripleTrace_eq_sum hu hv hc hl (Nat.succ_pos m) N
  simp_rw [show ∀ m : ℕ, (N : ℤ) - 1 - m = (N : ℤ) - (m + 1 : ℕ) by
    intro m; omega, shifts h k ha hb, shifts k h hb ha] at iterate
  simp only [Finset.sum_add_distrib]
  change tr ((G.modeProduct hb ha N N).comp C₀) = _
  linear_combination -iterate

#print axioms three_zero_mode_trace_torus

#print axioms two_zero_mode_trace_grade_three
#print axioms two_zero_mode_trace_torus

end Grading

end

end D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
