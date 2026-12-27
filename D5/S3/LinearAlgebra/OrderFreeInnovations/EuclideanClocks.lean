/- GID: D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Over Euclidean fields, order-free innovation sums come from characters of K>0. -/

/-
admission_basis: escape-witness
exists_innovations_eq_iff: content.  escape_witness: scaling the seed by a square root gives one
  vector with a prescribed innovation, and the construction repeats on the enlarged subspace.
linked_iff_mem_Ioc: content.  escape_witness: `p = c r + q` with `r` the residual of `x` and `q`
  orthogonal to `U + K x` realizes every second value.
euclidean_orderFree_iff: content.  escape_witness: a solution of the multiplicative Cauchy equation
  on `(0, 1]` extends to the positive elements through quotients.
real_orderFree_iff_log: content.  escape_witness: the homomorphism `u ↦ χ (exp u)` is bounded on the
  difference set of a set of positive measure, hence continuous.
Consumers: the module on the plain sum of the innovations.
Direct frozen dependencies: none.
-/

import D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Order-free sums over ordered fields with square roots

Let `K` be an ordered field in which every nonnegative element is a square, and let `q x = B x x` be
positive for `x ≠ 0`.  The sequences of innovations of linearly independent lists are exactly the
sequences with entries in `(0, 1]` that are shorter than the dimension.  In dimension at least three
every pair in `(0, 1] × (0, 1]` is linked.  So a clock `T_f` is invariant under permutations of
linearly independent lists exactly if `f = f 1 + χ` on `(0, 1]` for a homomorphism `χ` on the
positive elements, and then `T_f(L) = n f(1) + χ(D(L))`.

For `K = ℝ` and a Lebesgue measurable `f : ℝ → ℝ` the condition is `f t = f 1 + c log t`.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks

open Submodule Module Set
open D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks

section field
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

private lemma isResidual_residual (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    (U : Submodule K V) [FiniteDimensional K U] (x : V) : IsResidual B U x (residual B U x) :=
  (isResidual_iff_eq_residual hs hB U x _).2 rfl

private lemma residual_ne_zero (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    {U : Submodule K V} [FiniteDimensional K U] {x : V} (hx : x ∉ U) : residual B U x ≠ 0 :=
  fun h => hx (by simpa [h] using (isResidual_residual hs hB U x).1)

private lemma innovation_ne_zero (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    {U : Submodule K V} [FiniteDimensional K U] {x : V} : innovation B U x ≠ 0 ↔ x ∉ U :=
  ((innovation_values hs hB U).1 x).not

private lemma innovations_length (B : LinearMap.BilinForm K V) (U : Submodule K V)
    (L : List V) : (innovations B U L).length = L.length := by
  induction L generalizing U with
  | nil => rfl
  | cons x L ih => simp [innovations, ih]

private lemma finrank_step {U : Submodule K V} [FiniteDimensional K U] {x : V} (hx : x ∉ U) :
    finrank K ↥(U ⊔ span K {x}) = finrank K U + 1 := by
  have h := finrank_sup_add_finrank_inf_eq U (span K {x})
  rw [(disjoint_span_singleton_of_notMem hx).eq_bot, finrank_bot,
    finrank_span_singleton (by rintro rfl; exact hx U.zero_mem)] at h
  simpa using h

private lemma exists_not_mem {U : Submodule K V} [FiniteDimensional K U] {n : ℕ}
    (h : finrank K U < n) (hn : (n : Cardinal) ≤ Module.rank K V) : ∃ y, y ∉ U := by
  by_contra hU
  push Not at hU
  have hU : U = ⊤ := by ext; simp [hU]
  subst hU
  have h1 : (finrank K (⊤ : Submodule K V) : Cardinal) = Module.rank K V := by
    rw [finrank_eq_rank, rank_top]
  rw [← h1] at hn
  exact absurd (Nat.cast_le.1 hn) (not_le.2 h)

end field

section ordered
variable {K V A : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] {B : LinearMap.BilinForm K V} {o : V}

omit [IsStrictOrderedRing K] in
private lemma aniso (hp : ∀ x, x ≠ 0 → 0 < B x x) : ∀ x, x ≠ 0 → B x x ≠ 0 :=
  fun x hx => (hp x hx).ne'

private lemma mul_mem_Ioc {a b : K} (ha : a ∈ Ioc (0 : K) 1) (hb : b ∈ Ioc (0 : K) 1) :
    a * b ∈ Ioc (0 : K) 1 :=
  ⟨mul_pos ha.1 hb.1, (mul_le_of_le_one_right ha.1.le hb.2).trans ha.2⟩

/-- Over a Euclidean field, `t(λ u + r | U)` takes every value in `(0, 1]`. -/
private lemma exists_innovation_eq (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hK : ∀ a : K, 0 ≤ a → IsSquare a) {U : Submodule K V} [FiniteDimensional K U] {u r : V}
    (hu : u ∈ U) (hu0 : u ≠ 0)
    (hr : ∀ v ∈ U, B v r = 0) (hr0 : r ≠ 0) {a : K} (ha : a ∈ Ioc (0 : K) 1) :
    ∃ c : K, innovation B U (c • u + r) = a := by
  have h1 := hp u hu0
  have h2 := hp r hr0
  obtain ⟨h3, h4⟩ := ha
  obtain ⟨c, hc⟩ := hK (B r r * (1 / a - 1) / B u u)
    (div_nonneg (mul_nonneg h2.le (sub_nonneg.2 (one_le_one_div h3 h4))) h1.le)
  refine ⟨c, ?_⟩
  rw [(innovation_values hs (aniso hp) U).2.2 _ (U.smul_mem c hu) r hr]
  have h5 : B (c • u) (c • u) = B r r * (1 / a - 1) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← hc]
    field_simp
  rw [h5]
  field_simp
  ring

/-- Over a Euclidean field, every list of values in `(0, 1]` that fits the dimension is the list
of innovations of a list of vectors. -/
private lemma exists_list_innovations (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hK : ∀ a : K, 0 ≤ a → IsSquare a) (ho : o ≠ 0) (c : List K)
    (hc : ∀ t ∈ c, t ∈ Ioc (0 : K) 1) : ∀ (U : Submodule K V) [FiniteDimensional K U], o ∈ U →
      ((finrank K U + c.length : ℕ) : Cardinal) ≤ Module.rank K V →
      ∃ L : List V, innovations B U L = c := by
  induction c with
  | nil => intro U _ _ _; exact ⟨[], rfl⟩
  | cons a c ih =>
    intro U _ hoU h
    simp only [List.mem_cons, forall_eq_or_imp] at hc
    obtain ⟨y, hy⟩ := exists_not_mem (U := U) (by simp) h
    have hr0 : residual B U y ≠ 0 := residual_ne_zero hs (aniso hp) hy
    obtain ⟨l, hl⟩ := exists_innovation_eq hs hp hK hoU ho
      (isResidual_residual hs (aniso hp) U y).2 hr0 hc.1
    set x := l • o + residual B U y
    have hx : x ∉ U := (innovation_ne_zero hs (aniso hp)).1 (by rw [hl]; exact hc.1.1.ne')
    obtain ⟨L, hL⟩ := ih hc.2 (U ⊔ span K {x}) (mem_sup_left hoU) (by
      rw [finrank_step hx]
      refine le_trans (Nat.cast_le.2 ?_) h
      simp only [List.length_cons]
      omega)
    exact ⟨x :: L, by simp [innovations, hl, hL]⟩

/-- **Prescribed innovations.** Let every nonnegative element of the ordered field `K` be a square,
and let `q(x) > 0` for `x ≠ 0`. A sequence `c` is the sequence of innovations of a linearly
independent list exactly if its length is less than `dim V` and its entries lie in `(0, 1]`. The
attained nonzero innovations are all elements of `(0, 1]` exactly if `dim V ≥ 2`. -/
theorem exists_innovations_eq_iff (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (ho : o ≠ 0)
    (hK : ∀ a : K, 0 ≤ a → IsSquare a) :
    (∀ c : List K, (∃ L : List V, Admissible K o L ∧ innovations B (span K {o}) L = c) ↔
      ((c.length + 1 : ℕ) : Cardinal) ≤ Module.rank K V ∧ ∀ t ∈ c, t ∈ Ioc (0 : K) 1) ∧
    (attained B o = Ioc (0 : K) 1 ↔ 2 ≤ Module.rank K V) := by
  have key : ∀ (L : List V), Admissible K o L →
      ∀ t ∈ innovations B (span K {o}) L, t ∈ Ioc (0 : K) 1 := fun L hL t ht =>
    ⟨lt_of_le_of_ne ((innovations_mem_Icc hs hp ho L).1 t ht).1
      ((prod_innovations hs (aniso hp) ho L).2.1.1 hL t ht).symm,
      ((innovations_mem_Icc hs hp ho L).1 t ht).2⟩
  have h1 : ∀ c : List K, (∃ L : List V, Admissible K o L ∧ innovations B (span K {o}) L = c) ↔
      ((c.length + 1 : ℕ) : Cardinal) ≤ Module.rank K V ∧ ∀ t ∈ c, t ∈ Ioc (0 : K) 1 := by
    intro c
    constructor
    · rintro ⟨L, hL, rfl⟩
      refine ⟨?_, key L hL⟩
      rw [innovations_length]
      simpa using LinearIndependent.cardinal_lift_le_rank hL
    · rintro ⟨hV, hc⟩
      obtain ⟨L, hL⟩ := exists_list_innovations hs hp hK ho c hc (span K {o})
        (mem_span_singleton_self o) (by rwa [finrank_span_singleton ho, add_comm])
      refine ⟨L, (prod_innovations hs (aniso hp) ho L).2.1.2 ?_, hL⟩
      rw [hL]
      exact fun t ht => (hc t ht).1.ne'
  refine ⟨h1, fun h => (attained_eq hs (aniso hp) ho).2.2.2.1.1 (h ▸ ⟨one_pos, le_rfl⟩),
    fun hV => ?_⟩
  rw [(attained_eq hs (aniso hp) ho).1]
  ext a
  constructor
  · rintro ⟨L, hL, ha⟩
    exact key L hL a ha
  · intro ha
    obtain ⟨L, hL, hLa⟩ := (h1 [a]).2 ⟨by exact_mod_cast hV, by simpa using ha⟩
    exact ⟨L, hL, by simp [hLa]⟩

/-- **Linked pairs.** Over a Euclidean ordered field and `dim V ≥ 3`, the linked pairs
are exactly the pairs in `(0, 1] × (0, 1]`. -/
theorem linked_iff_mem_Ioc (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (ho : o ≠ 0)
    (hK : ∀ a : K, 0 ≤ a → IsSquare a) (hV : 3 ≤ Module.rank K V) (a s : K) :
    Linked B o a s ↔ a ∈ Ioc (0 : K) 1 ∧ s ∈ Ioc (0 : K) 1 := by
  have hV2 : (2 : Cardinal) ≤ Module.rank K V := le_trans (by norm_num) hV
  have hS := (exists_innovations_eq_iff hs hp ho hK).2.2 hV2
  constructor
  · intro h
    obtain ⟨h1, h2, -⟩ := (attained_eq hs (aniso hp) ho).2.2.1 a s h
    exact ⟨hS ▸ h1, hS ▸ h2⟩
  · rintro ⟨ha, hs1⟩
    obtain ⟨y, hy⟩ := exists_not_mem (K := K) (V := V) (U := span K {o}) (n := 3)
      (by rw [finrank_span_singleton ho]; norm_num) (by exact_mod_cast hV)
    have hr0 : residual B (span K {o}) y ≠ 0 := residual_ne_zero hs (aniso hp) hy
    have hr := (isResidual_residual hs (aniso hp) (span K {o}) y).2
    set r := residual B (span K {o}) y
    obtain ⟨l, hl⟩ := exists_innovation_eq hs hp hK (mem_span_singleton_self o) ho hr hr0 ha
    set x := l • o + r
    have hx : x ∉ span K {o} := (innovation_ne_zero hs (aniso hp)).1 (by rw [hl]; exact ha.1.ne')
    have hrU : r ∈ span K {o} ⊔ span K {x} := by
      have h1 : r = x - l • o := by simp [x]
      rw [h1]
      exact sub_mem (mem_sup_right (mem_span_singleton_self x))
        (mem_sup_left (smul_mem _ l (mem_span_singleton_self o)))
    obtain ⟨z, hz⟩ := exists_not_mem (K := K) (V := V) (U := span K {o} ⊔ span K {x}) (n := 3)
      (by rw [finrank_step hx, finrank_span_singleton ho]; norm_num)
      (by exact_mod_cast hV)
    have hq0 : residual B (span K {o} ⊔ span K {x}) z ≠ 0 :=
      residual_ne_zero hs (aniso hp) hz
    have hq := (isResidual_residual hs (aniso hp) (span K {o} ⊔ span K {x}) z).2
    obtain ⟨c, hc⟩ := exists_innovation_eq hs hp hK hrU hr0 hq hq0 hs1
    refine ⟨span K {o}, x, _, inferInstance, mem_span_singleton_self o, hx, fun u hu => ?_,
      (innovation_ne_zero hs (aniso hp)).1 (by rw [hc]; exact hs1.1.ne'), hl.symm, hc.symm⟩
    rw [map_add, map_smul, hr u hu, hq u (mem_sup_left hu)]
    simp

/-- A solution of Cauchy's equation on `(0, 1]` extends to a homomorphism on the positive
elements. -/
private lemma exists_hom [AddCommGroup A] {g : K → A}
    (hg : ∀ a ∈ Ioc (0 : K) 1, ∀ s ∈ Ioc (0 : K) 1, g (a * s) = g a + g s) :
    ∃ χ : Additive {x : K // 0 < x} →+ A,
      ∀ (t : K) (ht : 0 < t), t ≤ 1 → g t = χ (Additive.ofMul ⟨t, ht⟩) := by
  have h1 : g 1 = 0 := by
    have := hg 1 ⟨one_pos, le_rfl⟩ 1 ⟨one_pos, le_rfl⟩
    rw [one_mul] at this
    simpa using this
  -- `x = a / b` with `a, b ∈ (0, 1]`
  let G : K → A := fun x => g (min x 1) - g (min x⁻¹ 1)
  have key : ∀ x a b : K, 0 < x → a ∈ Ioc (0 : K) 1 → b ∈ Ioc (0 : K) 1 → x * b = a →
      G x = g a - g b := by
    intro x a b hx ha hb hab
    have hx' : 0 < x⁻¹ := inv_pos.2 hx
    have m1 : min x 1 ∈ Ioc (0 : K) 1 := ⟨lt_min hx one_pos, min_le_right _ _⟩
    have m2 : min x⁻¹ 1 ∈ Ioc (0 : K) 1 := ⟨lt_min hx' one_pos, min_le_right _ _⟩
    have h2 : min x 1 * b = a * min x⁻¹ 1 := by
      rw [← hab]
      rcases le_total x 1 with h | h
      · rw [min_eq_left h, min_eq_right ((one_le_inv₀ hx).2 h), mul_one]
      · rw [min_eq_right h, min_eq_left (inv_le_one_of_one_le₀ h)]
        field_simp
    have h3 := hg _ m1 _ hb
    rw [h2, hg _ ha _ m2] at h3
    exact sub_eq_sub_iff_add_eq_add.2 h3.symm
  have rep : ∀ x : K, 0 < x → ∃ a ∈ Ioc (0 : K) 1, ∃ b ∈ Ioc (0 : K) 1, x * b = a := by
    intro x hx
    refine ⟨min x 1, ⟨lt_min hx one_pos, min_le_right _ _⟩, min x⁻¹ 1,
      ⟨lt_min (inv_pos.2 hx) one_pos, min_le_right _ _⟩, ?_⟩
    rcases le_total x 1 with h | h
    · rw [min_eq_left h, min_eq_right ((one_le_inv₀ hx).2 h), mul_one]
    · rw [min_eq_right h, min_eq_left (inv_le_one_of_one_le₀ h)]
      field_simp
  refine ⟨AddMonoidHom.mk' (fun x => G ((Additive.toMul x : {x : K // 0 < x}) : K)) ?_, ?_⟩
  · intro x y
    obtain ⟨a, ha, b, hb, hab⟩ := rep _ (Additive.toMul x).2
    obtain ⟨c, hc, d, hd, hcd⟩ := rep _ (Additive.toMul y).2
    have h2 : ((Additive.toMul (x + y) : {x : K // 0 < x}) : K) =
        (Additive.toMul x : {x : K // 0 < x}) * (Additive.toMul y : {x : K // 0 < x}) := rfl
    rw [h2, key _ _ _ (Additive.toMul x).2 ha hb hab, key _ _ _ (Additive.toMul y).2 hc hd hcd,
      key _ (a * c) (b * d) (mul_pos (Additive.toMul x).2 (Additive.toMul y).2)
        (mul_mem_Ioc ha hc) (mul_mem_Ioc hb hd)
        (by rw [← hab, ← hcd]; ring), hg a ha c hc, hg b hb d hd]
    abel
  · intro t ht ht1
    change g t = G t
    rw [key t t 1 ht ⟨ht, ht1⟩ ⟨one_pos, le_rfl⟩ (mul_one t), h1, sub_zero]

private lemma hom_unique [AddCommGroup A] {χ χ' : Additive {x : K // 0 < x} →+ A}
    (h : ∀ (t : K) (ht : 0 < t), t ≤ 1 →
      χ (Additive.ofMul ⟨t, ht⟩) = χ' (Additive.ofMul ⟨t, ht⟩)) : χ = χ' := by
  refine DFunLike.ext _ _ fun x => ?_
  rcases le_total ((Additive.toMul x : {x : K // 0 < x}) : K) 1 with h1 | h1
  · exact h _ (Additive.toMul x).2 h1
  · have h2 := h _ (inv_pos.2 (Additive.toMul x).2) (inv_le_one_of_one_le₀ h1)
    have h3 : (Additive.ofMul (⟨((Additive.toMul x : {x : K // 0 < x}) : K)⁻¹,
        inv_pos.2 (Additive.toMul x).2⟩ : {x : K // 0 < x}) :
          Additive {x : K // 0 < x}) = -x := rfl
    rw [h3, map_neg, map_neg, neg_inj] at h2
    exact h2

/-- **Euclidean fields.** Over a Euclidean ordered field and `dim V ≥ 3`, `T_f` is invariant under
permutations of admissible lists iff `f(t) = f(1) + χ(t)` on `(0, 1]` for a homomorphism `χ` from
the positive elements to `A`. This `χ` is unique, and `T_f(L) = n f(1) + χ(D(L))` for every
admissible list. -/
theorem euclidean_orderFree_iff [AddCommGroup A] (hs : B.IsSymm)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (ho : o ≠ 0) (hK : ∀ a : K, 0 ≤ a → IsSquare a)
    (hV : 3 ≤ Module.rank K V) (f : K → A) :
    ((∀ L L' : List V, Admissible K o L → L.Perm L' → clock B o f L = clock B o f L') ↔
      ∃! χ : Additive {x : K // 0 < x} →+ A,
        ∀ (t : K) (ht : 0 < t), t ≤ 1 → f t = f 1 + χ (Additive.ofMul ⟨t, ht⟩)) ∧
    ∀ χ : Additive {x : K // 0 < x} →+ A,
      (∀ (t : K) (ht : 0 < t), t ≤ 1 → f t = f 1 + χ (Additive.ofMul ⟨t, ht⟩)) →
      ∀ (L : List V) (hD : 0 < gramRatio B o L),
        clock B o f L = L.length • f 1 + χ (Additive.ofMul ⟨gramRatio B o L, hD⟩) := by
  have htfae := (clock_admissible_orderFree_tfae hs (aniso hp) ho f).1
  constructor
  · refine (htfae.out 1 3).trans ?_
    constructor
    · intro h
      obtain ⟨χ, hχ⟩ := exists_hom (g := fun t => f t - f 1) fun a ha s hs1 =>
        h a s ((linked_iff_mem_Ioc hs hp ho hK hV a s).2 ⟨ha, hs1⟩)
      refine ⟨χ, fun t ht ht1 => by rw [← hχ t ht ht1]; abel, fun χ' hχ' => ?_⟩
      refine hom_unique fun t ht ht1 => ?_
      rw [← hχ t ht ht1, hχ' t ht ht1]
      abel
    · rintro ⟨χ, hχ, -⟩ a s has
      obtain ⟨ha, hs1⟩ := (linked_iff_mem_Ioc hs hp ho hK hV a s).1 has
      have h1 : (Additive.ofMul (⟨a * s, mul_pos ha.1 hs1.1⟩ : {x : K // 0 < x})) =
        Additive.ofMul ⟨a, ha.1⟩ + Additive.ofMul ⟨s, hs1.1⟩ := rfl
      rw [hχ _ (mul_pos ha.1 hs1.1) (mul_mem_Ioc ha hs1).2, hχ a ha.1 ha.2,
        hχ s hs1.1 hs1.2, h1, map_add]
      abel
  · intro χ hχ L hD
    obtain ⟨h1, h3⟩ := innovations_mem_Icc hs hp ho L
    have h2 := (prod_innovations hs (aniso hp) ho L).1
    have h4 := (prod_innovations hs (aniso hp) ho L).2.1.1 (h3.1 hD)
    have H : ∀ l : List K, (∀ t ∈ l, t ∈ Icc (0 : K) 1) → (∀ t ∈ l, t ≠ 0) →
        ∀ h : 0 < l.prod, (l.map f).sum = l.length • f 1 + χ (Additive.ofMul ⟨l.prod, h⟩) := by
      intro l
      induction l with
      | nil =>
        intro _ _ h
        have : (Additive.ofMul (⟨([] : List K).prod, h⟩ : {x : K // 0 < x})) = 0 := by
          apply Additive.toMul.injective
          exact Subtype.ext (by simp)
        rw [this]
        simp
      | cons t l ih =>
        intro h1 h2 h
        simp only [List.mem_cons, forall_eq_or_imp] at h1 h2
        have ht : 0 < t := lt_of_le_of_ne h1.1.1 (Ne.symm h2.1)
        have hl : 0 < l.prod := by rw [List.prod_cons] at h; exact (mul_pos_iff_of_pos_left ht).1 h
        have h5 : (Additive.ofMul (⟨(t :: l).prod, h⟩ : {x : K // 0 < x})) =
            Additive.ofMul ⟨t, ht⟩ + Additive.ofMul ⟨l.prod, hl⟩ := by
          apply Additive.toMul.injective
          exact Subtype.ext (by simp)
        rw [h5, map_add, List.map_cons, List.sum_cons, ih h1.2 h2.2 hl, hχ t ht h1.1.2,
          List.length_cons, add_smul, one_smul]
        abel
    have h5 := H _ h1 h4 (h2 ▸ hD)
    rw [innovations_length] at h5
    rw [clock, h5]
    congr 4

end ordered

section real
open MeasureTheory Topology
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V} {o : V}

private lemma real_isSquare (a : ℝ) (ha : 0 ≤ a) : IsSquare a :=
  ⟨√a, (Real.mul_self_sqrt ha).symm⟩

/-- Banach–Sierpiński for a homomorphism that is Lebesgue measurable on a half-line. -/
private lemma continuous_of_aemeasurable (g : ℝ →+ ℝ) {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioc 0 1)))
    (hg : ∀ u v : ℝ, u ≤ 0 → v ≤ 0 → g (u - v) = f (Real.exp u) - f (Real.exp v)) :
    Continuous g := by
  set μ := volume.restrict (Ioc (0 : ℝ) 1) with hμ
  let f' := hf.mk f
  have hf' : Measurable f' := hf.measurable_mk
  let Z := toMeasurable μ {t | f t ≠ f' t}
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ : μ Z = 0 := by
    rw [measure_toMeasurable]
    exact hf.ae_eq_mk
  have hZ' : ∀ t, t ∉ Z → f t = f' t := fun t ht => by
    by_contra h
    exact ht (subset_toMeasurable _ _ h)
  let F : ℕ → Set ℝ := fun n => (Ioc 0 1 ∩ {t | |f' t| ≤ n}) \ Z
  have hF : ∀ n, MeasurableSet (F n) := fun n =>
    (measurableSet_Ioc.inter (measurableSet_le
      (continuous_abs.measurable.comp hf') measurable_const)).diff hZm
  obtain ⟨n, hn⟩ : ∃ n, volume (F n) ≠ 0 := by
    by_contra! h
    have h1 : volume (⋃ n, F n) = 0 := measure_iUnion_null h
    have h2 : Ioc (0 : ℝ) 1 ⊆ (⋃ n, F n) ∪ (Ioc 0 1 ∩ Z) := by
      intro t ht
      by_cases hz : t ∈ Z
      · exact Or.inr ⟨ht, hz⟩
      · obtain ⟨n, hn⟩ := exists_nat_ge |f' t|
        exact Or.inl (mem_iUnion.2 ⟨n, ⟨ht, hn⟩, hz⟩)
    have h3 : volume (Ioc (0 : ℝ) 1 ∩ Z) = 0 := by
      rw [hμ, Measure.restrict_apply hZm] at hZ
      rwa [inter_comm]
    have h4 := measure_mono_null h2 (measure_union_null h1 h3)
    simp at h4
  let H : Set ℝ := Real.exp ⁻¹' F n
  have hH : MeasurableSet H := Real.measurable_exp (hF n)
  have hHn : volume H ≠ 0 := by
    intro h
    refine hn (measure_mono_null ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        Real.differentiable_exp.differentiableOn h))
    intro t ht
    exact ⟨Real.log t, by simpa [H, Real.exp_log ht.1.1.1] using ht, Real.exp_log ht.1.1.1⟩
  have hS := Measure.sub_mem_nhds_zero_of_addHaar_pos volume H hH (pos_iff_ne_zero.2 hHn)
  refine g.continuous_of_isBounded_nhds_zero hS ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := n + n)).subset ?_
  rintro _ ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
  have hb : ∀ w ∈ H, w ≤ 0 ∧ |f (Real.exp w)| ≤ n := fun w hw => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw
    exact ⟨by simpa using Real.exp_le_one_iff.1 h1.2, by rw [hZ' _ h3]; exact h2⟩
  simp only [mem_closedBall_zero_iff, Real.norm_eq_abs]
  rw [hg u v (hb u hu).1 (hb v hv).1]
  exact (abs_sub _ _).trans (add_le_add (hb u hu).2 (hb v hv).2)

/-- **Real spaces.** Over `ℝ` with `dim V ≥ 3`, let `f : ℝ → ℝ` be Lebesgue measurable on
`(0, 1]`. Then `T_f` is invariant under permutations of admissible lists iff
`f(t) = f(1) + c log t` on `(0, 1]` for a real `c`, and then `T_f(L) = n f(1) + c log D(L)` on
admissible lists. -/
theorem real_orderFree_iff_log (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (ho : o ≠ 0)
    (hV : 3 ≤ Module.rank ℝ V) {f : ℝ → ℝ} (hf : AEMeasurable f (volume.restrict (Ioc 0 1))) :
    ((∀ L L' : List V, Admissible ℝ o L → L.Perm L' → clock B o f L = clock B o f L') ↔
      ∃ c : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, f t = f 1 + c * Real.log t) ∧
    ∀ c : ℝ, (∀ t ∈ Ioc (0 : ℝ) 1, f t = f 1 + c * Real.log t) →
      ∀ L : List V, Admissible ℝ o L →
        clock B o f L = L.length * f 1 + c * Real.log (gramRatio B o L) := by
  constructor
  · constructor
    · intro h
      obtain ⟨χ, hχ, -⟩ := (euclidean_orderFree_iff hs hp ho real_isSquare hV f).1.1 h
      let g : ℝ →+ ℝ := AddMonoidHom.mk'
        (fun u => χ (Additive.ofMul ⟨Real.exp u, Real.exp_pos u⟩)) fun u v => by
          rw [← map_add]
          congr 1
          apply Additive.toMul.injective
          exact Subtype.ext (Real.exp_add u v)
      have hg0 : ∀ u : ℝ, u ≤ 0 → g u = f (Real.exp u) - f 1 := fun u hu => by
        rw [hχ _ (Real.exp_pos u) (Real.exp_le_one_iff.2 hu)]
        exact (add_sub_cancel_left _ _).symm
      have hg : Continuous g := continuous_of_aemeasurable g hf fun u v hu hv => by
        rw [map_sub, hg0 u hu, hg0 v hv]
        ring
      refine ⟨g 1, fun t ht => ?_⟩
      have h1 := hg0 (Real.log t) (Real.log_nonpos ht.1.le ht.2)
      rw [Real.exp_log ht.1] at h1
      have h2 := map_real_smul g hg (Real.log t) 1
      simp only [smul_eq_mul, mul_one] at h2
      rw [h2] at h1
      linarith
    · rintro ⟨c, hc⟩
      refine ((clock_admissible_orderFree_tfae hs (aniso hp) ho f).1.out 3 1).1 fun a s has => ?_
      obtain ⟨ha, hs1⟩ := (linked_iff_mem_Ioc hs hp ho real_isSquare hV a s).1 has
      rw [hc _ (mul_mem_Ioc ha hs1), hc a ha, hc s hs1,
        Real.log_mul ha.1.ne' hs1.1.ne']
      ring
  · intro c hc L hL
    obtain ⟨h1, h3⟩ := innovations_mem_Icc hs hp ho L
    have h2 := (prod_innovations hs (aniso hp) ho L).1
    have h4 := (prod_innovations hs (aniso hp) ho L).2.1.1 hL
    rw [(clock_admissible_orderFree_tfae hs (aniso hp) ho f).2 L, ← h2, nsmul_eq_mul]
    congr 1
    generalize innovations B (span ℝ {o}) L = l at h1 h4
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at h1 h4
      have h5 : l.prod ≠ 0 := fun h0 => h4.2 0 (List.prod_eq_zero_iff.1 h0) rfl
      rw [List.map_cons, List.sum_cons, ih h1.2 h4.2, List.prod_cons, Real.log_mul h4.1 h5,
        hc t ⟨lt_of_le_of_ne h1.1.1 (Ne.symm h4.1), h1.1.2⟩]
      ring

end real

end D5.S3.LinearAlgebra.OrderFreeInnovations.EuclideanClocks
