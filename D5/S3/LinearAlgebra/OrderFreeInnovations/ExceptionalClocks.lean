/- GID: D5/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/OrderFreeInnovations/ExceptionalClocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Order-free innovation sums that are not functions of the length and the Gram ratio. -/

/-
admission_basis: escape-witness
oddClock_eq_countP: content.  escape_witness: `v_p (u² + v²)` is even for a prime `p ≡ 3 (mod 4)`.
oddClock_three_not_function_of_gramRatio: content.  escape_witness: two lists in `ℚ³` with the
  innovations `(2/3, 2/3)` and `(1, 4/9)`.
signClock_eq_countP: content.  escape_witness: the conjugate of the form is negative on the
  orthogonal complement of the seed.
signClock_not_function_of_gramRatio: content.  escape_witness: two lists with the innovations
  `(a, a)` and `(1, a²)` for `a = s / (4 + s)`, `s² = 2`.
signClock_sqrt_two: content.  escape_witness: the automorphism `√2 ↦ -√2` of `ℚ(√2)`.
Direct frozen dependencies: none.
-/

import D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finsupp.Order
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Order-free sums that are not functions of the Gram ratio

If `f = f 1 + χ` for a homomorphism `χ`, then the clock `T_f(L) = ∑ f(tᵢ)` is a function of the
length and of the Gram ratio `D(L)` on linearly independent lists.  Two families of clocks show that
invariance under permutations of these lists does not force such a formula.

* On `ℚ³` with the dot product and the seed `(1, 0, 0)`, for a prime `p ≡ 3 (mod 4)`, the function
  `f t = 1` if `t ≠ 0` and `v_p t` is odd, `f t = 0` otherwise.  The clock counts the vectors `x` of
  the list with `v_p (x ⬝ x)` odd.
* On the finitely supported vectors over an ordered field `K` with the form
  `x₀² + d ∑_{i ≠ 0} xᵢ²`, `d > 0`, the seed `e₀` and a homomorphism `σ` to an ordered field with
  `σ d < 0`, the function `f t = 1` if `σ t < 0`, `f t = 0` otherwise.  The clock counts the vectors
  whose value under the form has a positive image under `σ`.  For `K = ℚ(√2)` and `d = √2` the
  conjugation is such a `σ`.

For `p = 3` and for `d = √2` two lists of length two with the same Gram ratio have the clock values
`2` and `0`.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks

open Submodule Module
open D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks

section general
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

private lemma innovation_of_add (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    {U : Submodule K V} [FiniteDimensional K U] (x u r : V) (h : x = u + r) (hu : u ∈ U)
    (hr : ∀ v ∈ U, B v r = 0) : innovation B U x = B r r / (B u u + B r r) := by
  rw [h]
  exact (innovation_values hs hB U).2.2 u hu r hr

private lemma admissible_iff (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {o : V} (ho : o ≠ 0)
    (L : List V) : Admissible K o L ↔ ∀ t ∈ innovations B (span K {o}) L, t ≠ 0 :=
  (prod_innovations hs hB ho L).2.1

private lemma innovations_mem_attained (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {o : V}
    (ho : o ≠ 0) {L : List V} (hL : Admissible K o L) :
    ∀ t ∈ innovations B (span K {o}) L, t ∈ attained B o := by
  intro t ht
  rw [(attained_eq hs hB ho).1]
  exact ⟨L, hL, ht⟩

private lemma orth_span {o r : V} (h : B o r = 0) : ∀ v ∈ span K {o}, B v r = 0 := by
  intro v hv
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hv
  simp [h]

private lemma orth_sup {o x r : V} (h : B o r = 0) (h' : B x r = 0) :
    ∀ v ∈ span K {o} ⊔ span K {x}, B v r = 0 := by
  intro v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.1 hv
  simp [orth_span h u hu, orth_span h' w hw]

private lemma mem_sup_pair {o x : V}
    (a b : K) : a • o + b • x ∈ span K {o} ⊔ span K {x} :=
  add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self o)))
    (mem_sup_right (smul_mem _ _ (mem_span_singleton_self x)))

private lemma sum_indicator {α : Type*} (P : α → Prop) [DecidablePred P] (L : List α) :
    (L.map fun x => if P x then (1 : ℤ) else 0).sum = L.countP (fun x => P x) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : P x <;> simp [h, add_comm]

end general

section rational

private def dot (n : ℕ) : LinearMap.BilinForm ℚ (Fin n → ℚ) := dotProductBilin ℚ ℚ

private lemma dot_apply (n : ℕ) (x y : Fin n → ℚ) : dot n x y = x ⬝ᵥ y := rfl

private lemma dot_symm (n : ℕ) : (dot n).IsSymm := ⟨fun x y => dotProduct_comm x y⟩

private lemma dot_ne (n : ℕ) (x : Fin n → ℚ) (hx : x ≠ 0) : dot n x x ≠ 0 :=
  dotProduct_self_eq_zero.not.2 hx

/-- Sums of two rational squares have even valuation at every prime `p ≡ 3 (mod 4)`. -/
private lemma even_padicValRat_sq_add_sq (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (u v : ℚ)
    (h : u ^ 2 + v ^ 2 ≠ 0) : Even (padicValRat p (u ^ 2 + v ^ 2)) := by
  set a := u.num * v.den
  set b := v.num * u.den
  have hd : ((u.den * v.den : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero u.den_ne_zero v.den_ne_zero
  have e : (((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℤ) : ℚ) =
      (u ^ 2 + v ^ 2) * ((u.den * v.den : ℕ) : ℚ) ^ 2 := by
    have hu : (u.num : ℚ) = u * u.den := (Rat.mul_den_eq_num u).symm
    have hv : (v.num : ℚ) = v * v.den := (Rat.mul_den_eq_num v).symm
    push_cast [Int.natCast_natAbs, sq_abs]
    simp only [a, b]
    push_cast
    rw [hu, hv]
    ring
  have h1 : padicValRat p (u ^ 2 + v ^ 2) =
      padicValNat p (a.natAbs ^ 2 + b.natAbs ^ 2) -
        2 * padicValRat p ((u.den * v.den : ℕ) : ℚ) := by
    have h2 := congrArg (padicValRat p) e
    rw [padicValRat.mul h (pow_ne_zero 2 hd), padicValRat.pow, Int.cast_natCast,
      padicValRat.of_nat] at h2
    rw [h2]
    push_cast
    ring
  have h3 : Even (padicValNat p (a.natAbs ^ 2 + b.natAbs ^ 2)) := by
    by_cases hmem : p ∈ (a.natAbs ^ 2 + b.natAbs ^ 2).primeFactors
    · exact Nat.eq_sq_add_sq_iff.1 ⟨_, _, rfl⟩ p hmem hp4
    · have : padicValNat p (a.natAbs ^ 2 + b.natAbs ^ 2) = 0 := by
        rw [padicValNat.eq_zero_iff]
        by_contra! hc
        exact hmem (Nat.mem_primeFactors.2 ⟨Fact.out, hc.2.2, hc.2.1⟩)
      rw [this]
      exact Even.zero
  rw [h1]
  exact ((Int.even_coe_nat _).2 h3).sub (even_two_mul _)

/-- The clock `f(t) = [t ≠ 0, v_p(t) odd]` on `ℚ`, with values in `ℤ`. -/
def oddClock (p : ℕ) (t : ℚ) : ℤ := if t ≠ 0 ∧ Odd (padicValRat p t) then 1 else 0

/-- **Odd valuations, the count.** On `ℚ³` with the dot product and the seed `e₀`, and for every
prime `p ≡ 3 (mod 4)`, the clock `[t ≠ 0, v_p(t) odd]` counts on admissible lists the entries with
`v_p(q(xᵢ))` odd. So it is invariant under permutations of admissible lists. -/
theorem oddClock_eq_countP (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) {L : List (Fin 3 → ℚ)}
    (hL : Admissible ℚ ![1, 0, 0] L) :
    clock (dotProductBilin ℚ ℚ) ![1, 0, 0] (oddClock p) L =
        L.countP (fun x => Odd (padicValRat p (x ⬝ᵥ x))) ∧
      ∀ L' : List (Fin 3 → ℚ), L.Perm L' →
        clock (dotProductBilin ℚ ℚ) ![1, 0, 0] (oddClock p) L =
          clock (dotProductBilin ℚ ℚ) ![1, 0, 0] (oddClock p) L' := by
  rw [show (dotProductBilin ℚ ℚ : LinearMap.BilinForm ℚ (Fin 3 → ℚ)) = dot 3 from rfl]
  have ho : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by simpa using congrFun h 0
  have h := clock_eq_sum_of_constant_on_orthogonal (A := ℤ) (dot_symm 3) (dot_ne 3)
    (ε := fun t : ℚ => ((padicValRat p t : ℤ) : ZMod 2))
    (fun a b ha hb => by rw [padicValRat.mul ha hb]; push_cast; rfl) (e := 0)
    (fun m hm hom => by
      have h0 : m 0 = 0 := by simpa [dot_apply, dotProduct, Fin.sum_univ_three] using hom
      have h1 : dot 3 m m = m 1 ^ 2 + m 2 ^ 2 := by
        simp [dot_apply, dotProduct, Fin.sum_univ_three, h0, sq]
      have h2 := dot_ne 3 m hm
      rw [h1] at h2
      rw [h1, ZMod.intCast_eq_zero_iff_even]
      exact even_padicValRat_sq_add_sq p hp4 _ _ h2)
    (φ := fun z : ZMod 2 => if z = 1 then (1 : ℤ) else 0) (f := oddClock p)
    (fun t ht => by simp only [oddClock, ne_eq, ht, not_false_eq_true, true_and,
      ZMod.intCast_eq_one_iff_odd]) hL
  refine ⟨h.1.trans ?_, h.2⟩
  rw [← sum_indicator]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  have : ∀ z : ZMod 2, 0 - z = 1 ↔ z = 1 := by decide
  simp only [this, ZMod.intCast_eq_one_iff_odd, dot_apply]

private lemma ho3 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by simpa using congrFun h 0

private lemma innovations_first :
    innovations (dot 3) (span ℚ {![1, 0, 0]}) [![1, 1, 1], ![1, 1, -1]] = [2 / 3, 2 / 3] := by
  have h1 : innovation (dot 3) (span ℚ {![1, 0, 0]}) ![1, 1, 1] = 2 / 3 := by
    rw [innovation_of_add (dot_symm 3) (dot_ne 3) _ ![1, 0, 0] ![0, 1, 1] (by simp)
      (mem_span_singleton_self _) (orth_span (by simp [dot_apply]))]
    simp [dot_apply]
    norm_num
  have h2 : innovation (dot 3) (span ℚ {![1, 0, 0]} ⊔ span ℚ {![1, 1, 1]}) ![1, 1, -1] =
      2 / 3 := by
    rw [innovation_of_add (dot_symm 3) (dot_ne 3) _ ![1, 0, 0] ![0, 1, -1] (by simp)
      (mem_sup_left (mem_span_singleton_self _))
      (orth_sup (by simp [dot_apply]) (by simp [dot_apply]))]
    simp [dot_apply]
    norm_num
  simp only [innovations, h1, h2]

private lemma innovations_second :
    innovations (dot 3) (span ℚ {![1, 0, 0]}) [![0, 1, 0], ![2, 1, 2]] = [1, 4 / 9] := by
  have h1 : innovation (dot 3) (span ℚ {![1, 0, 0]}) ![0, 1, 0] = 1 := by
    rw [innovation_of_add (dot_symm 3) (dot_ne 3) _ 0 ![0, 1, 0] (by simp)
      (zero_mem _) (orth_span (by simp [dot_apply]))]
    simp [dot_apply]
  have h2 : innovation (dot 3) (span ℚ {![1, 0, 0]} ⊔ span ℚ {![0, 1, 0]}) ![2, 1, 2] =
      4 / 9 := by
    rw [innovation_of_add (dot_symm 3) (dot_ne 3) _
      ((2 : ℚ) • ![1, 0, 0] + (1 : ℚ) • ![0, 1, 0]) ![0, 0, 2] (by simp)
      (mem_sup_pair _ _) (orth_sup (by simp [dot_apply]) (by simp [dot_apply]))]
    simp [dot_apply]
    norm_num
  simp only [innovations, h1, h2]

private lemma val_two_thirds : padicValRat 3 (2 / 3 : ℚ) = -1 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    have : padicValRat 3 ((2 : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
      rfl
    simpa using this
  have h3 : padicValRat 3 (3 : ℚ) = 1 := by
    have := padicValRat.self (p := 3) (by norm_num)
    simpa using this
  rw [padicValRat.div (by norm_num) (by norm_num), h2, h3]
  norm_num

private lemma val_four_ninths : padicValRat 3 (4 / 9 : ℚ) = -2 := by
  have : (4 / 9 : ℚ) = (2 / 3) ^ 2 := by norm_num
  rw [this, padicValRat.pow, val_two_thirds]
  norm_num

private lemma oddClock_two_thirds : oddClock 3 (2 / 3) = 1 := by
  rw [oddClock, val_two_thirds, ite_eq_left]
  exact ⟨by norm_num, by decide⟩

private lemma oddClock_four_ninths : oddClock 3 (4 / 9) = 0 := by
  rw [oddClock, val_four_ninths, ite_eq_right]
  exact fun h => absurd h.2 (by decide)

private lemma oddClock_one : oddClock 3 1 = 0 := by
  rw [oddClock, padicValRat.one, ite_eq_right]
  exact fun h => absurd h.2 (by decide)

/-- **Odd valuations, the counterexample.** The admissible lists `((1,1,1),(1,1,-1))` and
`((0,1,0),(2,1,2))` of `ℚ³` have the same length `2` and the same `D = 4/9`, but the clock
`[t ≠ 0, v₃(t) odd]` has the values `2` and `0`. The numbers `2/3` and `4/9 = (2/3)²` are attained
innovations, and `χ = f - f(1)` does not satisfy `χ(2/3 · 2/3) = χ(2/3) + χ(2/3)`. -/
theorem oddClock_three_not_function_of_gramRatio :
    let o : Fin 3 → ℚ := ![1, 0, 0]
    let L₁ : List (Fin 3 → ℚ) := [![1, 1, 1], ![1, 1, -1]]
    let L₂ : List (Fin 3 → ℚ) := [![0, 1, 0], ![2, 1, 2]]
    Admissible ℚ o L₁ ∧ Admissible ℚ o L₂ ∧
    gramRatio (dotProductBilin ℚ ℚ) o L₁ = 4 / 9 ∧ gramRatio (dotProductBilin ℚ ℚ) o L₂ = 4 / 9 ∧
    clock (dotProductBilin ℚ ℚ) o (oddClock 3) L₁ = 2 ∧
    clock (dotProductBilin ℚ ℚ) o (oddClock 3) L₂ = 0 ∧
    2 / 3 ∈ attained (dotProductBilin ℚ ℚ) o ∧ 2 / 3 * (2 / 3) ∈ attained (dotProductBilin ℚ ℚ) o ∧
    oddClock 3 (2 / 3 * (2 / 3)) - oddClock 3 1 ≠
      (oddClock 3 (2 / 3) - oddClock 3 1) + (oddClock 3 (2 / 3) - oddClock 3 1) := by
  rw [show (dotProductBilin ℚ ℚ : LinearMap.BilinForm ℚ (Fin 3 → ℚ)) = dot 3 from rfl]
  intro o L₁ L₂
  have e : (2 / 3 * (2 / 3) : ℚ) = 4 / 9 := by norm_num
  have a1 : Admissible ℚ o L₁ := by
    rw [admissible_iff (dot_symm 3) (dot_ne 3) ho3, innovations_first]
    simp
  have a2 : Admissible ℚ o L₂ := by
    rw [admissible_iff (dot_symm 3) (dot_ne 3) ho3, innovations_second]
    simp
  refine ⟨a1, a2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← (prod_innovations (dot_symm 3) (dot_ne 3) ho3 _).1, innovations_first]
    norm_num
  · rw [← (prod_innovations (dot_symm 3) (dot_ne 3) ho3 _).1, innovations_second]
    norm_num
  · simp [clock, o, L₁, innovations_first, oddClock_two_thirds]
  · simp [clock, o, L₂, innovations_second, oddClock_one, oddClock_four_ninths]
  · exact innovations_mem_attained (dot_symm 3) (dot_ne 3) ho3 a1 _
      (by simp [L₁, innovations_first])
  · rw [e]
    exact innovations_mem_attained (dot_symm 3) (dot_ne 3) ho3 a2 _
      (by simp [L₂, innovations_second])
  · rw [e, oddClock_four_ninths, oddClock_two_thirds, oddClock_one]
    norm_num

end rational

section conjugate
open IntermediateField

open Classical in
/-- The form `B(x, y) = x₀ y₀ + d ∑_{i ≠ 0} xᵢ yᵢ` on the finitely supported vectors `ι →₀ K`,
where `i₀` plays the role of the index `0`. -/
noncomputable def weightedForm {K ι : Type*} [Field K] (d : K) (i₀ : ι) :
    LinearMap.BilinForm K (ι →₀ K) :=
  Finsupp.linearCombination K fun i => (if i = i₀ then 1 else d) • Finsupp.lapply i

variable {K F ι : Type*} [Field K] [Field F]

open Classical in
private lemma weightedForm_apply (d : K) (i₀ : ι) (x y : ι →₀ K) (s : Finset ι)
    (hs : x.support ⊆ s) :
    weightedForm d i₀ x y = ∑ i ∈ s, (if i = i₀ then 1 else d) * (x i * y i) := by
  rw [weightedForm, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ hs _ (by simp), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
  ring

private lemma weightedForm_symm (d : K) (i₀ : ι) : (weightedForm d i₀).IsSymm := by
  classical
  refine ⟨fun x y => ?_⟩
  rw [weightedForm_apply d i₀ x y (x.support ∪ y.support) Finset.subset_union_left,
    weightedForm_apply d i₀ y x (x.support ∪ y.support) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder F] [IsStrictOrderedRing F]

private lemma weightedForm_pos {d : K} (hd : 0 < d) (i₀ : ι) (x : ι →₀ K) (hx : x ≠ 0) :
    0 < weightedForm d i₀ x x := by
  classical
  rw [weightedForm_apply d i₀ x x x.support subset_rfl]
  refine Finset.sum_pos (fun i hi => mul_pos ?_ (mul_self_pos.2 (Finsupp.mem_support_iff.1 hi)))
    (Finsupp.support_nonempty_iff.2 hx)
  split_ifs
  exacts [one_pos, hd]

private lemma weightedForm_ne {d : K} (hd : 0 < d) (i₀ : ι) (x : ι →₀ K) (hx : x ≠ 0) :
    weightedForm d i₀ x x ≠ 0 := (weightedForm_pos hd i₀ x hx).ne'

private lemma single_ne (i₀ : ι) : (Finsupp.single i₀ 1 : ι →₀ K) ≠ 0 := by simp

/-- **Signs under a conjugation, the count**, for every `d > 0` in an ordered field `K` that some
ring homomorphism `σ` to an ordered field makes negative (`K = ℚ(√2)`, `d = √2`, `σ` the
conjugation), and every index set. With the form `x₀² + d ∑_{i ≠ 0} xᵢ²` and the seed `e₀`, the
clock `f(t) = [σ(t) < 0]` (so `f(0) = 0`) counts on admissible lists the entries with `σ(q(xᵢ)) >
0`. So it is invariant under permutations of admissible lists. -/
theorem signClock_eq_countP (σ : K →+* F) {d : K} (hd : 0 < d) (hσ : σ d < 0) (i₀ : ι)
    {L : List (ι →₀ K)} (hL : Admissible K (Finsupp.single i₀ 1) L) :
    let o : ι →₀ K := Finsupp.single i₀ 1
    let f : K → ℤ := fun t => if σ t < 0 then 1 else 0
    clock (weightedForm d i₀) o f L = L.countP (fun x => 0 < σ (weightedForm d i₀ x x)) ∧
      ∀ L' : List (ι →₀ K), L.Perm L' →
        clock (weightedForm d i₀) o f L = clock (weightedForm d i₀) o f L' := by
  intro o f
  classical
  have hσ0 : ∀ a : K, a ≠ 0 → σ a ≠ 0 := fun a ha => (map_ne_zero σ).2 ha
  have h := clock_eq_sum_of_constant_on_orthogonal (A := ℤ) (weightedForm_symm d i₀)
    (weightedForm_ne hd i₀)
    (ε := fun t : K => if σ t < 0 then (1 : ZMod 2) else 0)
    (fun a b ha hb => by
      rcases lt_or_gt_of_ne (hσ0 a ha) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (hσ0 b hb) with h2 | h2
      · simp only [map_mul, h1, h2, not_lt.2 (mul_pos_of_neg_of_neg h1 h2).le, ite_true, ite_false]
        decide
      · simp [map_mul, h1, not_lt.2 h2.le, mul_neg_of_neg_of_pos h1 h2]
      · simp [map_mul, h2, not_lt.2 h1.le, mul_neg_of_pos_of_neg h1 h2]
      · simp [map_mul, not_lt.2 h2.le, not_lt.2 h1.le, not_lt.2 (mul_pos h1 h2).le])
    (e := 1)
    (fun m hm hom => by
      have h0 : m i₀ = 0 := by
        rw [weightedForm_apply d i₀ _ _ {i₀} Finsupp.support_single_subset] at hom
        simpa using hom
      refine ite_eq_left ?_
      rw [weightedForm_apply d i₀ m m m.support subset_rfl, map_sum]
      refine Finset.sum_neg (fun i hi => ?_) (Finsupp.support_nonempty_iff.2 hm)
      have hi' := Finsupp.mem_support_iff.1 hi
      have hii : i ≠ i₀ := by rintro rfl; exact hi' h0
      rw [ite_eq_right hii, map_mul, map_mul]
      exact mul_neg_of_neg_of_pos hσ (mul_self_pos.2 (hσ0 _ hi')))
    (φ := fun z : ZMod 2 => if z = 1 then (1 : ℤ) else 0) (f := f)
    (fun t _ => by by_cases h2 : σ t < 0 <;> simp [f, h2]) hL
  refine ⟨h.1.trans ?_, h.2⟩
  rw [← sum_indicator]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have hx0 : x ≠ 0 := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (List.mem_cons_of_mem (Finsupp.single i₀ 1) hx)
    exact LinearIndependent.ne_zero i hL
  rcases lt_or_gt_of_ne (hσ0 _ (weightedForm_ne hd i₀ x hx0)) with h1 | h1
  · simp [h1, not_lt.2 h1.le]
  · simp [h1, not_lt.2 h1.le]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma form_single (d : K) (i₀ i j : ι) (a b : K) [Decidable (i = i₀)] [Decidable (i = j)] :
    weightedForm d i₀ (Finsupp.single i a) (Finsupp.single j b) =
      (if i = i₀ then 1 else d) * (if i = j then a * b else 0) := by
  classical
  rw [weightedForm_apply d i₀ _ _ {i} Finsupp.support_single_subset, Finset.sum_singleton]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- **Signs, the counterexample.** Let `s > 0` in an ordered field `K` satisfy `s² = 2`, and
let `σ` be a ring homomorphism to an ordered field with `σ(s) < 0`. On `ι →₀ K` with at least three
indices `i₀, i, j` and the form `x₀² + s ∑_{k ≠ 0} x_k²`, the admissible lists
`(2 e₀ + e_i, 2 e₀ + e_j)` and `(e_j, 2 s e₀ + e_i + 2 s e_j)` have length `2` and the same
`D = a² = 1 / (9 + 4 s)`, `a = s / (4 + s)`, but the clock
`[σ(t) < 0]` has the values `2` and `0`. Both `a` and
`a²` are attained, and `χ = f - f(1)` does not satisfy `χ(a a) = χ(a) + χ(a)`. -/
theorem signClock_not_function_of_gramRatio (σ : K →+* F) {s : K} (hs2 : s ^ 2 = 2) (hs : 0 < s)
    (hσ : σ s < 0) {i₀ i j : ι} (hi : i ≠ i₀) (hj : j ≠ i₀) (hij : i ≠ j) :
    let e : ι → K → ι →₀ K := Finsupp.single
    let f : K → ℤ := fun t => if σ t < 0 then 1 else 0
    let L₁ : List (ι →₀ K) := [e i₀ 2 + e i 1, e i₀ 2 + e j 1]
    let L₂ : List (ι →₀ K) := [e j 1, e i₀ (2 * s) + e i 1 + e j (2 * s)]
    let a : K := s / (4 + s)
    a * a = 1 / (9 + 4 * s) ∧ Admissible K (e i₀ 1) L₁ ∧ Admissible K (e i₀ 1) L₂ ∧
    gramRatio (weightedForm s i₀) (e i₀ 1) L₁ = a * a ∧
    gramRatio (weightedForm s i₀) (e i₀ 1) L₂ = a * a ∧
    clock (weightedForm s i₀) (e i₀ 1) f L₁ = 2 ∧ clock (weightedForm s i₀) (e i₀ 1) f L₂ = 0 ∧
    a ∈ attained (weightedForm s i₀) (e i₀ 1) ∧ a * a ∈ attained (weightedForm s i₀) (e i₀ 1) ∧
    f (a * a) - f 1 ≠ (f a - f 1) + (f a - f 1) := by
  classical
  intro e f L₁ L₂ a
  have hS := weightedForm_symm s i₀
  have hP := weightedForm_ne hs i₀
  have ho : e i₀ 1 ≠ 0 := single_ne i₀
  have hs4 : 4 + s ≠ 0 := by positivity
  have hs9 : 9 + 4 * s ≠ 0 := by positivity
  have hs0 := hs.ne'
  have ea : a * a = 1 / (9 + 4 * s) := by
    simp only [a]
    field_simp
    linear_combination (8 + 4 * s) * hs2
  have i1 : innovation (weightedForm s i₀) (span K {e i₀ 1}) (e i₀ 2 + e i 1) = a := by
    rw [innovation_of_add hS hP _ (e i₀ 2) (e i 1) rfl
      (mem_span_singleton.2 ⟨2, by simp [e]⟩) (orth_span (by simp [e, form_single, hi.symm]))]
    simp [e, form_single, hi, a]
    norm_num
  have i2 : innovation (weightedForm s i₀) (span K {e i₀ 1} ⊔ span K {e i₀ 2 + e i 1})
      (e i₀ 2 + e j 1) = a := by
    rw [innovation_of_add hS hP _ (e i₀ 2) (e j 1) rfl
      (mem_sup_left (mem_span_singleton.2 ⟨2, by simp [e]⟩))
      (orth_sup (by simp [e, form_single, hj.symm]) (by simp [e, form_single, hj.symm, hij]))]
    simp [e, form_single, hj, a]
    norm_num
  have i3 : innovation (weightedForm s i₀) (span K {e i₀ 1}) (e j 1) = 1 := by
    rw [innovation_of_add hS hP _ 0 (e j 1) (by simp) (zero_mem _)
      (orth_span (by simp [e, form_single, hj.symm]))]
    simp [e, form_single, hj, hs0]
  have i4 : innovation (weightedForm s i₀) (span K {e i₀ 1} ⊔ span K {e j 1})
      (e i₀ (2 * s) + e i 1 + e j (2 * s)) = a * a := by
    rw [innovation_of_add hS hP _ ((2 * s) • e i₀ 1 + (2 * s) • e j 1) (e i 1)
      (by simp [e]; abel) (mem_sup_pair _ _)
      (orth_sup (by simp [e, form_single, hi.symm]) (by simp [e, form_single, hj, hij.symm])), ea]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, e,
      form_single, hi, hj, hj.symm, ite_true, ite_false, mul_zero, add_zero, zero_add, mul_one]
    have : 2 * s * (2 * s) + 2 * s * (2 * s * s) + s = s * (9 + 4 * s) := by
      linear_combination (4 * s) * hs2
    rw [this]
    field_simp
  have l1 : innovations (weightedForm s i₀) (span K {e i₀ 1}) L₁ = [a, a] := by
    simp only [L₁, innovations, i1, i2]
  have l2 : innovations (weightedForm s i₀) (span K {e i₀ 1}) L₂ = [1, a * a] := by
    simp only [L₂, innovations, i3, i4]
  have ha : a ≠ 0 := div_ne_zero hs0 hs4
  have a1 : Admissible K (e i₀ 1) L₁ := by
    rw [admissible_iff hS hP ho, l1]
    simpa using ha
  have a2 : Admissible K (e i₀ 1) L₂ := by
    rw [admissible_iff hS hP ho, l2]
    simpa using ha
  have t2 : σ s ^ 2 = 2 := by rw [← map_pow, hs2, map_ofNat]
  have t3 : -2 < σ s := by nlinarith
  have f1 : f 1 = 0 := by simp [f]
  have fa : f a = 1 := by
    simp only [f, a, map_div₀, map_add, map_ofNat]
    exact ite_eq_left (div_neg_of_neg_of_pos hσ (by linarith))
  have faa : f (a * a) = 0 := by
    simp only [f, map_mul]
    exact ite_eq_right (not_lt.2 (mul_self_nonneg _))
  refine ⟨ea, a1, a2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← (prod_innovations hS hP ho _).1, l1]
    simp
  · rw [← (prod_innovations hS hP ho _).1, l2]
    simp
  · simp [clock, l1, fa]
  · simp [clock, l2, f1, faa]
  · exact innovations_mem_attained hS hP ho a1 _ (by simp [l1])
  · exact innovations_mem_attained hS hP ho a2 _ (by simp [l2])
  · rw [f1, fa, faa]
    norm_num

/-- `ℚ(√2) ⊂ ℝ` has an automorphism `σ` with `σ(√2) = -√2`. -/
private lemma exists_conjugation_sqrt_two : ∃ (s : ℚ⟮√2⟯) (σ : ℚ⟮√2⟯ ≃ₐ[ℚ] ℚ⟮√2⟯),
    (s : ℝ) = √2 ∧ s ^ 2 = 2 ∧ 0 < s ∧ σ s = -s ∧ σ s < 0 := by
  have hm : minpoly ℚ (√2) = Polynomial.X ^ 2 - Polynomial.C 2 := by
    symm
    refine minpoly.eq_of_irreducible_of_monic
      (X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_) (by simp)
      (Polynomial.monic_X_pow_sub_C 2 two_ne_zero)
    have h1 : (b : ℝ) ^ 2 = 2 := by exact_mod_cast hb
    refine irrational_sqrt_two ⟨|b|, ?_⟩
    rw [← h1, Real.sqrt_sq_eq_abs, Rat.cast_abs]
  have hint : IsIntegral ℚ (√2) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.monic_X_pow_sub_C 2 two_ne_zero, by simp⟩
  let s : ℚ⟮√2⟯ := AdjoinSimple.gen ℚ (√2)
  have hs : (s : ℝ) = √2 := AdjoinSimple.coe_gen ℚ (√2)
  have hs2 : s ^ 2 = 2 := by
    have h : ((s ^ 2 : ℚ⟮√2⟯) : ℝ) = 2 := by
      push_cast
      rw [hs]
      norm_num
    exact Subtype.ext h
  have hs0 : 0 < s := by
    have : (0 : ℝ) < s := by rw [hs]; positivity
    exact_mod_cast this
  have hroot : -s ∈ (minpoly ℚ (√2)).aroots ℚ⟮√2⟯ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [hm]
    simp [hs2]
  let φ : ℚ⟮√2⟯ →ₐ[ℚ] ℚ⟮√2⟯ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨-s, hroot⟩
  have hφ : φ s = -s := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have : FiniteDimensional ℚ ℚ⟮√2⟯ := adjoin.finiteDimensional hint
  refine ⟨s, AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), hs, hs2, hs0, hφ, ?_⟩
  change φ s < 0
  rw [hφ]
  exact neg_neg_of_pos hs0

/-- **Signs under the conjugation**, for `K = ℚ(√2) ⊂ ℝ`, on `K^N` with `3 ≤ N ≤ ∞` (any index set
with three different elements), the form `x₀² + √2 ∑_{k ≠ 0} x_k²` and the seed `e₀`. With the
conjugation `σ(√2) = -√2`, the clock `f(t) = [σ(t) < 0]` counts on admissible lists the entries with
`σ(q(xᵢ)) > 0`, is invariant under their permutations, takes two values on two admissible lists with
the same length and the same `D`, and `χ = f - f(1)` is not additive on attained values. -/
theorem signClock_sqrt_two {ι : Type*} {i₀ i j : ι} (hi : i ≠ i₀) (hj : j ≠ i₀) (hij : i ≠ j) :
    ∃ (s : ℚ⟮√2⟯) (σ : ℚ⟮√2⟯ ≃ₐ[ℚ] ℚ⟮√2⟯), (s : ℝ) = √2 ∧ σ s = -s ∧
      let B := weightedForm s i₀
      let o : ι →₀ ℚ⟮√2⟯ := Finsupp.single i₀ 1
      let f : ℚ⟮√2⟯ → ℤ := fun t => if σ t < 0 then 1 else 0
      (∀ L : List (ι →₀ ℚ⟮√2⟯), Admissible ℚ⟮√2⟯ o L →
        clock B o f L = L.countP (fun x => 0 < σ (B x x))) ∧
      (∀ L L' : List (ι →₀ ℚ⟮√2⟯), Admissible ℚ⟮√2⟯ o L → L.Perm L' →
        clock B o f L = clock B o f L') ∧
      (∃ L L' : List (ι →₀ ℚ⟮√2⟯), Admissible ℚ⟮√2⟯ o L ∧ Admissible ℚ⟮√2⟯ o L' ∧
        L.length = 2 ∧ L'.length = 2 ∧ gramRatio B o L = gramRatio B o L' ∧
        clock B o f L = 2 ∧ clock B o f L' = 0) ∧
      ∃ a ∈ attained B o, a * a ∈ attained B o ∧
        f (a * a) - f 1 ≠ (f a - f 1) + (f a - f 1) := by
  obtain ⟨s, σ, h1, h2, h3, h4, h5⟩ := exists_conjugation_sqrt_two
  refine ⟨s, σ, h1, h4, ?_⟩
  have h := (signClock_not_function_of_gramRatio (σ : ℚ⟮√2⟯ →+* ℚ⟮√2⟯) h2 h3 h5 hi hj hij).2
  refine ⟨fun L hL => (signClock_eq_countP (σ : ℚ⟮√2⟯ →+* ℚ⟮√2⟯) h3 h5 i₀ hL).1,
    fun L L' hL hLL' => (signClock_eq_countP (σ : ℚ⟮√2⟯ →+* ℚ⟮√2⟯) h3 h5 i₀ hL).2 L' hLL',
    ⟨_, _, h.1, h.2.1, rfl, rfl, h.2.2.1.trans h.2.2.2.1.symm, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
    ⟨_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩

end conjugate

end D5.S3.LinearAlgebra.OrderFreeInnovations.ExceptionalClocks
