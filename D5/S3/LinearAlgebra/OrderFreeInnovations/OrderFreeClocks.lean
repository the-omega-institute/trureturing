/- GID: D5/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/OrderFreeInnovations/OrderFreeClocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Order-free innovation sums are those additive on linked pairs, on independent lists. -/

/-
admission_basis: escape-witness
attained_eq: content.  escape_witness: every finite-dimensional subspace containing the seed is
  spanned by the seed and a list whose innovations are all nonzero.
clock_orderFree_tfae: content.  escape_witness: swapping a vector with its own residual exchanges
  the last innovations `(a, 0)` and `(1, 0)`.
clock_admissible_orderFree_tfae: content.  escape_witness: the last innovations of `(x, z)` and
  `(z, x)` are `(a, b s)` and `(b, a s)` with `(a, s)` and `(b, s)` linked.
clock_eq_of_hom: content.  escape_witness: the product of the innovations is a member of the
  subgroup with the value of the Gram ratio.
clock_eq_sum_of_constant_on_orthogonal: content.  escape_witness: the residuals lie in the
  orthogonal complement of the seed, where the homomorphism is constant.
Consumers: the remaining modules of this directory.
Direct frozen dependencies: none.
-/

import D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
import Mathlib.Tactic.TFAE

/-!
# Sums over innovations that do not depend on the order

Let `B` be a symmetric bilinear form over a field `K` with `q x = B x x ≠ 0` for `x ≠ 0`, let
`o ≠ 0` be a seed, and let `t₁, …, tₙ` be the innovations of a list `L`.  A function `f : K → A`
into an abelian group gives the clock `T_f(L) = ∑ f(tᵢ)`.

`T_f` is invariant under permutations of all lists of nonzero vectors exactly if `f` is constant on
the set `S` of nonzero innovations; then `T_f(L)` depends only on the length of `L` and on the
dimension of the span of `o` and `L`.  On linearly independent lists the condition is weaker: with
`χ = f - f 1`, invariance holds exactly if `χ (a s) = χ a + χ s` for the linked pairs `(a, s)`,
which are the pairs `a = t(x | U)`, `s = t(p | U + K x)` with `p ⟂ U`.  Two sufficient conditions
follow: `χ` extends to a homomorphism, and then `T_f` is a function of the length and the Gram
ratio; or `f` factors through a homomorphism that is constant on the values of `q` on `o^⊥`.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks

open Submodule Module
open D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The clock `T_f(L) = ∑ f(tᵢ)` of a list with seed `o`. -/
noncomputable def clock [AddCommGroup A] (B : LinearMap.BilinForm K V) (o : V) (f : K → A)
    (L : List V) : A :=
  ((innovations B (span K {o}) L).map f).sum

/-- `W_n(L) = span(o, x₁, …, xₙ)`. -/
def core (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (o : V) (L : List V) :
    Submodule K V := span K {v | v ∈ o :: L}

/-- The set `S` of attained nonzero innovations over all lists of nonzero vectors. -/
def attained (B : LinearMap.BilinForm K V) (o : V) : Set K :=
  {a | a ≠ 0 ∧ ∃ L : List V, (∀ x ∈ L, x ≠ 0) ∧ a ∈ innovations B (span K {o}) L}

/-- `(a, s)` is a linked pair: `a = t(x | U)` and `s = t(p | U + K x)` for a finite-dimensional
`U ∋ o`, a vector `x ∉ U` and a vector `p ⟂ U` with `p ∉ U + K x`. -/
def Linked (B : LinearMap.BilinForm K V) (o : V) (a s : K) : Prop :=
  ∃ (U : Submodule K V) (x p : V), FiniteDimensional K U ∧ o ∈ U ∧ x ∉ U ∧
    (∀ u ∈ U, B u p = 0) ∧ p ∉ U ⊔ span K {x} ∧
    a = innovation B U x ∧ s = innovation B (U ⊔ span K {x}) p

variable {B : LinearMap.BilinForm K V}

section basics
variable (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {U : Submodule K V} [FiniteDimensional K U]
include hs hB

private lemma isResidual_residual (x : V) : IsResidual B U x (residual B U x) :=
  (isResidual_iff_eq_residual hs hB U x _).2 rfl

private lemma residual_ne_zero {x : V} (hx : x ∉ U) : residual B U x ≠ 0 := fun h => hx (by
  simpa [h] using (isResidual_residual hs hB (U := U) x).1)

private lemma innovation_eq_zero {x : V} : innovation B U x = 0 ↔ x ∈ U :=
  (innovation_values hs hB U).1 x

private lemma innovation_ne_zero {x : V} : innovation B U x ≠ 0 ↔ x ∉ U :=
  (innovation_eq_zero hs hB).not

private lemma innovation_of_orth {x : V} (hx : x ≠ 0) (h : ∀ u ∈ U, B u x = 0) :
    innovation B U x = 1 :=
  ((innovation_values hs hB U).2.1 x hx).2 h

private lemma sup_residual (x : V) : U ⊔ span K {residual B U x} = U ⊔ span K {x} := by
  have h := (isResidual_residual hs hB (U := U) x).1
  apply le_antisymm
  · refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_)
    have := (U ⊔ span K {x}).sub_mem (mem_sup_right (mem_span_singleton_self x))
      (mem_sup_left h)
    simpa using this
  · refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_)
    have := (U ⊔ span K {residual B U x}).add_mem
      (mem_sup_right (mem_span_singleton_self (residual B U x))) (mem_sup_left h)
    simpa using this

end basics

section lists

private lemma innovations_append (B : LinearMap.BilinForm K V) (U : Submodule K V)
    (L L' : List V) : innovations B U (L ++ L') =
      innovations B U L ++ innovations B (U ⊔ span K {v | v ∈ L}) L' := by
  induction L generalizing U with
  | nil => simp [innovations]
  | cons x L ih =>
    have : {v | v ∈ x :: L} = {x} ∪ {v | v ∈ L} := by ext; simp
    simp only [List.cons_append, innovations, ih, this, span_union, sup_assoc]

private lemma innovations_length (B : LinearMap.BilinForm K V) (U : Submodule K V)
    (L : List V) : (innovations B U L).length = L.length := by
  induction L generalizing U with
  | nil => rfl
  | cons x L ih => simp [innovations, ih]

/-- A clock is the clock of `f - c` plus `c` for each entry. -/
private lemma clock_eq_length_add_sum [AddCommGroup A] (B : LinearMap.BilinForm K V) (o : V)
    (f : K → A) (c : A) (L : List V) : clock B o f L =
      L.length • c + ((innovations B (span K {o}) L).map fun t => f t - c).sum := by
  rw [clock, ← innovations_length B (span K {o}) L]
  induction innovations B (span K {o}) L with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_smul, one_smul, ih]
    abel

/-- The seed of an admissible list is nonzero. -/
private lemma seed_ne_zero {o : V} {L : List V} (h : Admissible K o L) : o ≠ 0 :=
  LinearIndependent.ne_zero (⟨0, by simp⟩ : Fin (o :: L).length) h

private lemma finrank_core {o : V} {L : List V} (h : Admissible K o L) :
    finrank K (core K o L) = L.length + 1 := by
  have h1 := finrank_span_eq_card h
  have h2 : Set.range (o :: L).get = {v | v ∈ o :: L} := Set.ext fun v => List.mem_iff_get.symm
  rwa [h2, Fintype.card_fin] at h1

private instance (L : List V) : FiniteDimensional K (span K {v | v ∈ L}) :=
  FiniteDimensional.span_of_finite K L.finite_toSet

private lemma core_eq (o : V) (L : List V) :
    core K o L = span K {o} ⊔ span K {v | v ∈ L} := by
  have : {v | v ∈ o :: L} = {o} ∪ {v | v ∈ L} := by ext; simp
  rw [core, this, span_union]

variable (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
include hs hB

private lemma innovations_ne_zero_imp (U : Submodule K V) [FiniteDimensional K U] (L : List V)
    (h : ∀ t ∈ innovations B U L, t ≠ 0) : ∀ x ∈ L, x ≠ 0 := by
  induction L generalizing U with
  | nil => simp
  | cons x L ih =>
    simp only [innovations, List.mem_cons, forall_eq_or_imp] at h ⊢
    refine ⟨?_, ih _ h.2⟩
    rintro rfl
    exact (innovation_ne_zero hs hB).1 h.1 U.zero_mem

/-- Admissible lists are the lists with nonzero innovations. -/
private lemma admissible_iff {o : V} (ho : o ≠ 0) (L : List V) :
    Admissible K o L ↔ ∀ t ∈ innovations B (span K {o}) L, t ≠ 0 :=
  (prod_innovations hs hB ho L).2.1

/-- Every finite-dimensional subspace above `U` is reached by a list with nonzero innovations. -/
private lemma exists_list (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W]
    (h : U ≤ W) : ∃ L : List V, (∀ t ∈ innovations B U L, t ≠ 0) ∧
      U ⊔ span K {v | v ∈ L} = W := by
  obtain ⟨n, hn⟩ : ∃ n, finrank K W - finrank K U = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  by_cases hUW : U = W
  · exact ⟨[], by simp [innovations], by simp [hUW]⟩
  obtain ⟨x, hxW, hxU⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne h hUW)
  have h1 : U ⊔ span K {x} ≤ W := sup_le h ((span_singleton_le_iff_mem _ _).2 hxW)
  have h2 : U < U ⊔ span K {x} := lt_of_le_of_ne le_sup_left fun h0 =>
    hxU (h0 ▸ mem_sup_right (mem_span_singleton_self x))
  have h3 := finrank_lt_finrank_of_lt h2
  have h4 := finrank_mono h1
  obtain ⟨L, hL, hLW⟩ := ih _ (by omega) (U ⊔ span K {x}) h1 rfl
  refine ⟨x :: L, ?_, ?_⟩
  · simp only [innovations, List.mem_cons, forall_eq_or_imp]
    exact ⟨(innovation_ne_zero hs hB).2 hxU, hL⟩
  · have : {v | v ∈ x :: L} = {x} ∪ {v | v ∈ L} := by ext; simp
    rw [this, span_union, ← sup_assoc, hLW]

omit hs hB in
private lemma finrank_step {U : Submodule K V} [FiniteDimensional K U] {x : V} (hx : x ∉ U) :
    finrank K ↥(U ⊔ span K {x}) = finrank K U + 1 := by
  have h := finrank_sup_add_finrank_inf_eq U (span K {x})
  rw [(disjoint_span_singleton_of_notMem hx).eq_bot, finrank_bot,
    finrank_span_singleton (by rintro rfl; exact hx U.zero_mem)] at h
  simpa using h

/-- The number of steps with a nonzero innovation is the dimension gained; a clock with
`f a = c` at every nonzero innovation counts them. -/
private lemma sum_eq_finrank [AddCommGroup A] {f : K → A} (h0 : f 0 = 0) (c : A)
    (U : Submodule K V) [FiniteDimensional K U] (L : List V)
    (h : ∀ t ∈ innovations B U L, t ≠ 0 → f t = c) :
    ((innovations B U L).map f).sum + finrank K U • c =
      finrank K ↥(U ⊔ span K {v | v ∈ L}) • c := by
  induction L generalizing U with
  | nil =>
    have : U ⊔ span K {v | v ∈ ([] : List V)} = U := by simp
    rw [this]
    simp [innovations]
  | cons x L ih =>
    simp only [innovations, List.mem_cons, forall_eq_or_imp] at h
    have h1 : {v | v ∈ x :: L} = {x} ∪ {v | v ∈ L} := by ext; simp
    rw [h1, span_union, ← sup_assoc, ← ih _ h.2]
    simp only [innovations, List.map_cons, List.sum_cons]
    by_cases hx : x ∈ U
    · have h2 : U ⊔ span K {x} = U := sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 hx)
      rw [(innovation_eq_zero hs hB).2 hx, h0, zero_add, h2]
    · rw [h.1 ((innovation_ne_zero hs hB).2 hx), finrank_step hx, add_smul, one_smul]
      abel

omit hs hB in
private lemma not_mem_exchange {U : Submodule K V} {x p : V} (hx : x ∉ U)
    (hpx : p ∉ U ⊔ span K {x}) : x ∉ U ⊔ span K {p} := by
  intro h
  obtain ⟨u, hu, w, hw, h1⟩ := mem_sup.1 h
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
  have hc : c ≠ 0 := by
    rintro rfl
    exact hx (by simpa [← h1] using hu)
  apply hpx
  have : p = -(c⁻¹ • u) + c⁻¹ • x := by
    rw [← h1, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
    abel
  rw [this]
  exact add_mem (mem_sup_left (neg_mem (smul_mem _ _ hu)))
    (mem_sup_right (smul_mem _ _ (mem_span_singleton_self x)))

omit hs hB in
private lemma innovations_snoc2 (B : LinearMap.BilinForm K V) (U : Submodule K V) (y : List V)
    (x z : V) : innovations B U (y ++ [x, z]) = innovations B U y ++
      [innovation B (U ⊔ span K {v | v ∈ y}) x,
        innovation B (U ⊔ span K {v | v ∈ y} ⊔ span K {x}) z] := by
  rw [innovations_append]
  rfl

end lists

section attained
variable {o : V}

private lemma exists_of_mem_innovations (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    {a : K} (h0 : a ≠ 0) (L : List V) (U : Submodule K V) [FiniteDimensional K U] (hoU : o ∈ U)
    (h : a ∈ innovations B U L) : ∃ (U : Submodule K V) (x : V), FiniteDimensional K U ∧ o ∈ U ∧
      x ∉ U ∧ a = innovation B U x := by
  induction L generalizing U with
  | nil => simp [innovations] at h
  | cons x L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨U, x, inferInstance, hoU, (innovation_ne_zero hs hB).1 h0, rfl⟩
    · exact ih _ (mem_sup_left hoU) h

private lemma mem_attained_iff (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {a : K} :
    a ∈ attained B o ↔ ∃ (U : Submodule K V) (x : V), FiniteDimensional K U ∧ o ∈ U ∧
      x ∉ U ∧ a = innovation B U x := by
  constructor
  · rintro ⟨h0, L, -, hL⟩
    exact exists_of_mem_innovations hs hB h0 L _ (mem_span_singleton_self o) hL
  · rintro ⟨U, x, _, hoU, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := exists_list hs hB (span K {o}) U
      ((span_singleton_le_iff_mem _ _).2 hoU)
    have h0 := (innovation_ne_zero hs hB).2 hx
    refine ⟨h0, y ++ [x], ?_, by simp [innovations_append, innovations]⟩
    refine innovations_ne_zero_imp hs hB (span K {o}) _ ?_
    simp only [innovations_append, innovations, List.mem_append, List.mem_singleton]
    rintro t (ht | rfl)
    exacts [hy t ht, h0]

/-- **Attained innovations.** The nonzero innovations over all lists are the innovations over the
admissible lists, and are the values `t(x | U)` with `U ∋ o` finite-dimensional and `x ∉ U`. If
`(a, s)` is a linked pair, then `a`, `s` and `a s` are attained. The number `1` is attained exactly
if `V` has dimension at least two, and otherwise no number is attained. -/
theorem attained_eq (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (ho : o ≠ 0) :
    attained B o = {a | ∃ L : List V, Admissible K o L ∧ a ∈ innovations B (span K {o}) L} ∧
    attained B o = {a | ∃ (U : Submodule K V) (x : V), FiniteDimensional K U ∧ o ∈ U ∧
      x ∉ U ∧ a = innovation B U x} ∧
    (∀ a s : K, Linked B o a s → a ∈ attained B o ∧ s ∈ attained B o ∧ a * s ∈ attained B o) ∧
    (1 ∈ attained B o ↔ 2 ≤ Module.rank K V) ∧
    ((attained B o).Nonempty ↔ 2 ≤ Module.rank K V) := by
  have h1 : attained B o = {a | ∃ (U : Submodule K V) (x : V), FiniteDimensional K U ∧ o ∈ U ∧
      x ∉ U ∧ a = innovation B U x} := Set.ext fun a => mem_attained_iff hs hB
  have h2 : 2 ≤ Module.rank K V → 1 ∈ attained B o := by
    intro h2
    obtain ⟨y, hy⟩ : ∃ y, y ∉ span K {o} := by
      by_contra! h
      have h3 := rank_span_le (R := K) ({o} : Set V)
      rw [(span K {o}).eq_top_iff'.2 h, rank_top, Cardinal.mk_singleton] at h3
      exact Cardinal.one_lt_two.not_ge (h2.trans h3)
    have hr := residual_ne_zero hs hB hy
    have hu := (isResidual_residual hs hB (U := span K {o}) y).2
    exact (mem_attained_iff hs hB).2 ⟨span K {o}, _, inferInstance, mem_span_singleton_self o,
      fun h => hB _ hr (hu _ h), (innovation_of_orth hs hB hr hu).symm⟩
  have h3 : (attained B o).Nonempty → 2 ≤ Module.rank K V := by
    rintro ⟨a, ha⟩
    obtain ⟨U, x, _, hoU, hx, -⟩ := (mem_attained_iff hs hB).1 ha
    have h : LinearIndependent K ![o, x] :=
      (LinearIndependent.pair_iff' ho).2 fun c hc => hx (hc ▸ U.smul_mem c hoU)
    simpa using h.cardinal_lift_le_rank
  refine ⟨?_, h1, ?_, ⟨fun h => h3 ⟨1, h⟩, h2⟩, h3, fun h => ⟨1, h2 h⟩⟩
  · ext a
    constructor
    · intro ha
      obtain ⟨U, x, _, hoU, hx, rfl⟩ := (mem_attained_iff hs hB).1 ha
      obtain ⟨y, hy, rfl⟩ := exists_list hs hB (span K {o}) U
        ((span_singleton_le_iff_mem _ _).2 hoU)
      refine ⟨y ++ [x], (admissible_iff hs hB ho _).2 ?_, by simp [innovations_append, innovations]⟩
      simp only [innovations_append, innovations, List.mem_append, List.mem_singleton]
      rintro t (ht | rfl)
      exacts [hy t ht, (innovation_ne_zero hs hB).2 hx]
    · rintro ⟨L, hL, ha⟩
      have h := (admissible_iff hs hB ho L).1 hL
      exact ⟨h a ha, L, innovations_ne_zero_imp hs hB _ L h, ha⟩
  · rintro _ _ ⟨U, x, p, _, hoU, hx, hpU, hpx, rfl, rfl⟩
    have hp0 : p ≠ 0 := by rintro rfl; exact hpx (zero_mem _)
    refine ⟨(mem_attained_iff hs hB).2 ⟨U, x, inferInstance, hoU, hx, rfl⟩,
      (mem_attained_iff hs hB).2 ⟨U ⊔ span K {x}, p, inferInstance, mem_sup_left hoU, hpx, rfl⟩,
      (mem_attained_iff hs hB).2 ⟨U ⊔ span K {p}, x, inferInstance, mem_sup_left hoU,
        not_mem_exchange hx hpx, (innovation_exchange hs hB U hp0 hpU x).symm⟩⟩

/-- The data behind a value of `S`, in list form. -/
private lemma exists_list_of_mem_attained (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    {a : K} (ha : a ∈ attained B o) : ∃ (y : List V) (x : V),
      (∀ t ∈ innovations B (span K {o}) y, t ≠ 0) ∧ x ∉ span K {o} ⊔ span K {v | v ∈ y} ∧
        a = innovation B (span K {o} ⊔ span K {v | v ∈ y}) x := by
  obtain ⟨U, x, _, hoU, hx, rfl⟩ := (mem_attained_iff hs hB).1 ha
  obtain ⟨y, hy, rfl⟩ := exists_list hs hB (span K {o}) U
    ((span_singleton_le_iff_mem _ _).2 hoU)
  exact ⟨y, x, hy, hx, rfl⟩

/-- **The formula.** If `f` is constant on `S`, then `T_f(L) = n f(0) + (dim W_n - 1) (f(1) - f(0))`
for every list. -/
private lemma clock_eq_of_const [AddCommGroup A] (hs : B.IsSymm)
    (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (ho : o ≠ 0) {f : K → A}
    (h : ∀ a ∈ attained B o, f a = f 1) (L : List V) :
    clock B o f L = L.length • f 0 + (finrank K (core K o L) - 1) • (f 1 - f 0) := by
  have key := sum_eq_finrank hs hB (f := fun t => f t - f 0) (sub_self _) (f 1 - f 0)
    (span K {o}) L ?_
  · rw [finrank_span_singleton ho, one_smul, ← core_eq] at key
    have : 1 ≤ finrank K (core K o L) := by
      have h1 : finrank K (span K {o}) ≤ finrank K ↥(span K {o} ⊔ span K {v | v ∈ L}) :=
        finrank_mono le_sup_left
      rwa [finrank_span_singleton ho, ← core_eq] at h1
    rw [clock_eq_length_add_sum B o f (f 0) L, eq_sub_of_add_eq key]
    conv_rhs => rw [← add_sub_cancel_right ((finrank K (core K o L) - 1) • (f 1 - f 0)) (f 1 - f 0),
      ← succ_nsmul, Nat.sub_add_cancel this]
  · intro t ht h1
    exact congrArg (· - f 0) (h t ((mem_attained_iff hs hB).2
      (exists_of_mem_innovations hs hB h1 L _ (mem_span_singleton_self o) ht)))

private lemma core_perm {L L' : List V} (h : L.Perm L') : core K o L = core K o L' := by
  have : {v | v ∈ o :: L} = {v | v ∈ o :: L'} := by
    ext v
    exact (h.cons o).mem_iff
  rw [core, core, this]

/-- **Invariance on all lists.** For every function `f` five conditions on the clock `T_f` are
equivalent: invariance under every permutation of every list of nonzero vectors; invariance under
swapping the last two entries; dependence of `T_f(L)` on the span `W_n(L)` alone for admissible `L`;
`f = f(1)` on the set `S` of attained nonzero innovations; and
`T_f(L) = n f(0) + (dim W_n(L) - 1) (f(1) - f(0))` for every list `L` of length `n`. -/
theorem clock_orderFree_tfae [AddCommGroup A] (hs : B.IsSymm)
    (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (ho : o ≠ 0) (f : K → A) :
    [∀ L L' : List V, (∀ x ∈ L, x ≠ 0) → L.Perm L' → clock B o f L = clock B o f L',
      ∀ (y : List V) (x z : V), (∀ v ∈ y ++ [x, z], v ≠ 0) →
        clock B o f (y ++ [x, z]) = clock B o f (y ++ [z, x]),
      ∀ L L' : List V, Admissible K o L → Admissible K o L' → core K o L = core K o L' →
        clock B o f L = clock B o f L',
      ∀ a ∈ attained B o, f a = f 1,
      ∀ L : List V, clock B o f L =
        L.length • f 0 + (finrank K (core K o L) - 1) • (f 1 - f 0)].TFAE := by
  tfae_have 1 → 2 := fun h y x z hy =>
    h _ _ hy (List.Perm.append_left y (List.Perm.swap z x []))
  tfae_have 2 → 4 := by
    intro h a ha
    obtain ⟨y, x, hy, hx, rfl⟩ := exists_list_of_mem_attained hs hB ha
    set U := span K {o} ⊔ span K {v | v ∈ y} with hU
    have hr : residual B U x ≠ 0 := residual_ne_zero hs hB hx
    have hres := isResidual_residual hs hB (U := U) x
    have h1 := h y x (residual B U x) (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro v (hv | rfl | rfl)
      · exact innovations_ne_zero_imp hs hB _ y hy v hv
      · rintro rfl; exact hx U.zero_mem
      · exact hr)
    simp only [clock, innovations_snoc2, List.map_append, List.sum_append, add_right_inj,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← hU] at h1
    rw [(innovation_eq_zero hs hB (U := U ⊔ span K {x})).2 (by
        rw [← sup_residual hs hB]; exact mem_sup_right (mem_span_singleton_self _)),
      (innovation_eq_zero hs hB (U := U ⊔ span K {residual B U x})).2 (by
        rw [sup_residual hs hB]; exact mem_sup_right (mem_span_singleton_self _)),
      innovation_of_orth hs hB hr hres.2] at h1
    exact add_right_cancel h1
  tfae_have 4 → 5 := fun h L => clock_eq_of_const hs hB ho h L
  tfae_have 5 → 1 := fun h L L' _ hL => by rw [h, h, core_perm hL, hL.length_eq]
  tfae_have 5 → 3 := fun h L L' h1 h2 hL => by
    have h3 := finrank_core h1
    rw [hL, finrank_core h2, Nat.add_right_cancel_iff] at h3
    rw [h, h, hL, h3]
  tfae_have 3 → 4 := by
    intro h a ha
    obtain ⟨y, x, hy, hx, rfl⟩ := exists_list_of_mem_attained hs hB ha
    set U := span K {o} ⊔ span K {v | v ∈ y} with hU
    have hr : residual B U x ≠ 0 := residual_ne_zero hs hB hx
    have hres := isResidual_residual hs hB (U := U) x
    have hr1 : innovation B U (residual B U x) = 1 := innovation_of_orth hs hB hr hres.2
    have hc : ∀ z : V, core K o (y ++ [z]) = U ⊔ span K {z} := fun z => by
      have : {v | v ∈ y ++ [z]} = {v | v ∈ y} ∪ {z} := by ext; simp [or_comm]
      rw [core_eq, this, span_union, ← sup_assoc]
    have ha : ∀ z : V, innovation B U z ≠ 0 → Admissible K o (y ++ [z]) := fun z hz => by
      rw [admissible_iff hs hB ho, innovations_append]
      simp only [innovations, List.mem_append, List.mem_singleton, ← hU]
      rintro t (ht | rfl)
      exacts [hy t ht, hz]
    have h1 := h (y ++ [x]) (y ++ [residual B U x])
      (ha x ((innovation_ne_zero hs hB).2 hx)) (ha _ (by rw [hr1]; exact one_ne_zero))
      (by rw [hc, hc, sup_residual hs hB])
    simp only [clock, innovations_append, innovations, List.map_append, List.sum_append,
      add_right_inj, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← hU,
      hr1] at h1
    exact h1
  tfae_finish

end attained

section linked
variable {o : V}

/-- The last two innovations of an exchange. -/
private lemma exchange_data (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    {U : Submodule K V} [FiniteDimensional K U] (hoU : o ∈ U) {x z : V} (hx : x ∉ U)
    (hz : z ∉ U ⊔ span K {x}) :
    ∃ s : K, Linked B o (innovation B U x) s ∧ Linked B o (innovation B U z) s ∧
      innovation B (U ⊔ span K {x}) z = innovation B U z * s ∧
      innovation B (U ⊔ span K {z}) x = innovation B U x * s := by
  have hzU : z ∉ U := fun h => hz (mem_sup_left h)
  have hr0 : residual B U x ≠ 0 := residual_ne_zero hs hB hx
  have hq0 : residual B U z ≠ 0 := residual_ne_zero hs hB hzU
  have hr := isResidual_residual hs hB (U := U) x
  have hq := isResidual_residual hs hB (U := U) z
  have hsymm := innovation_exchange hs hB U hr0 hr.2 (residual B U z)
  rw [sup_residual hs hB, sup_residual hs hB, innovation_of_orth hs hB hq0 hq.2, one_mul] at hsymm
  have hz' : residual B U z ∉ U ⊔ span K {x} := fun h => hz (by
    simpa using add_mem h (mem_sup_left hq.1 : z - residual B U z ∈ U ⊔ span K {x}))
  have hx' : residual B U x ∉ U ⊔ span K {z} := fun h =>
    not_mem_exchange hx hz (by
      simpa using add_mem h (mem_sup_left hr.1 : x - residual B U x ∈ U ⊔ span K {z}))
  have e1 := innovation_exchange hs hB U hr0 hr.2 z
  have e2 := innovation_exchange hs hB U hq0 hq.2 x
  rw [sup_residual hs hB] at e1 e2
  exact ⟨innovation B (U ⊔ span K {x}) (residual B U z),
    ⟨U, x, _, inferInstance, hoU, hx, hq.2, hz', rfl, rfl⟩,
    ⟨U, z, _, inferInstance, hoU, hzU, hr.2, hx', rfl, hsymm⟩, by rw [e1, hsymm], e2⟩

private lemma perm_of_law [AddCommGroup A] (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    {f : K → A} (hf : ∀ a s, Linked B o a s → f (a * s) - f 1 = (f a - f 1) + (f s - f 1))
    {L L' : List V} (h : L.Perm L') : ∀ (U : Submodule K V) [FiniteDimensional K U], o ∈ U →
      (∀ t ∈ innovations B U L, t ≠ 0) → (∀ t ∈ innovations B U L', t ≠ 0) ∧
        ((innovations B U L).map f).sum = ((innovations B U L').map f).sum := by
  induction h with
  | nil => intro U _ _ h; exact ⟨h, rfl⟩
  | cons x _ ih =>
    intro U _ hoU h
    simp only [innovations, List.mem_cons, forall_eq_or_imp] at h ⊢
    obtain ⟨h1, h2⟩ := ih (U ⊔ span K {x}) (mem_sup_left hoU) h.2
    exact ⟨⟨h.1, h1⟩, by simp [h2]⟩
  | swap x z L =>
    intro U _ hoU h
    simp only [innovations, List.mem_cons, forall_eq_or_imp] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨s, l1, l2, e1, e2⟩ := exchange_data hs hB hoU ((innovation_ne_zero hs hB).1 h1)
      ((innovation_ne_zero hs hB).1 h2)
    have hzs : innovation B U x ≠ 0 ∧ s ≠ 0 := by rwa [e1, mul_ne_zero_iff] at h2
    have hsw : U ⊔ span K {z} ⊔ span K {x} = U ⊔ span K {x} ⊔ span K {z} := by
      rw [sup_assoc, sup_comm (span K {z}), ← sup_assoc]
    rw [hsw] at h3
    refine ⟨⟨hzs.1, by rw [e2]; exact mul_ne_zero h1 hzs.2, h3⟩, ?_⟩
    simp only [List.map_cons, List.sum_cons, hsw, ← add_assoc, e1, e2, add_left_inj]
    have h5 := hf _ _ l1
    have h6 := hf _ _ l2
    rw [sub_eq_iff_eq_add] at h5 h6
    rw [h5, h6]
    abel
  | trans _ _ ih1 ih2 =>
    intro U _ hoU h
    obtain ⟨h1, h2⟩ := ih1 U hoU h
    obtain ⟨h3, h4⟩ := ih2 U hoU h1
    exact ⟨h3, h2.trans h4⟩

private lemma admissible_perm (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (ho : o ≠ 0)
    {L L' : List V} (h : L.Perm L') (hL : Admissible K o L) : Admissible K o L' := by
  rw [admissible_iff hs hB ho] at hL ⊢
  exact (perm_of_law (A := K) (f := fun _ => 0) hs hB (by simp) h _
    (mem_span_singleton_self o) hL).1

/-- **Independent lists.** `T_f` is invariant under permutations of admissible lists iff it is
invariant under swapping the last two entries of admissible lists, iff `χ = f - f(1)` satisfies the
linked law `χ(a s) = χ(a) + χ(s)` for every linked pair `(a, s)`. Moreover `T_f(L) = n f(1) + ∑
χ(tᵢ)` for every list of length `n`. -/
theorem clock_admissible_orderFree_tfae [AddCommGroup A] (hs : B.IsSymm)
    (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (ho : o ≠ 0) (f : K → A) :
    [∀ L L' : List V, Admissible K o L → L.Perm L' → clock B o f L = clock B o f L',
      ∀ (y : List V) (x z : V), Admissible K o (y ++ [x, z]) →
        clock B o f (y ++ [x, z]) = clock B o f (y ++ [z, x]),
      ∀ a s : K, Linked B o a s → f (a * s) - f 1 = (f a - f 1) + (f s - f 1)].TFAE ∧
    ∀ L : List V, clock B o f L =
      L.length • f 1 + ((innovations B (span K {o}) L).map fun t => f t - f 1).sum := by
  refine ⟨?_, clock_eq_length_add_sum B o f (f 1)⟩
  tfae_have 1 → 2 := fun h y x z hy =>
    h _ _ hy (List.Perm.append_left y (List.Perm.swap z x []))
  tfae_have 2 → 3 := by
    rintro h _ _ ⟨U, x, p, _, hoU, hx, hpU, hpx, rfl, rfl⟩
    obtain ⟨y, hy, rfl⟩ := exists_list hs hB (span K {o}) U
      ((span_singleton_le_iff_mem _ _).2 hoU)
    have hp0 : p ≠ 0 := by rintro rfl; exact hpx (zero_mem _)
    set U := span K {o} ⊔ span K {v | v ∈ y} with hU
    have h1 := h y x p ((admissible_iff hs hB ho _).2 (by
      simp only [innovations_snoc2, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, ← hU]
      rintro t (ht | rfl | rfl)
      exacts [hy t ht, (innovation_ne_zero hs hB).2 hx, (innovation_ne_zero hs hB).2 hpx]))
    simp only [clock, innovations_snoc2, List.map_append, List.sum_append, add_right_inj,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← hU,
      innovation_of_orth hs hB hp0 hpU, innovation_exchange hs hB U hp0 hpU] at h1
    rw [sub_eq_iff_eq_add, add_assoc, sub_add_cancel, sub_add_eq_add_sub, h1, add_sub_cancel_left]
  tfae_have 3 → 1 := fun h L L' hL hLL' =>
    (perm_of_law hs hB h hLL' _ (mem_span_singleton_self o) ((admissible_iff hs hB ho L).1 hL)).2
  tfae_finish

private lemma innovations_mem_attained (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (ho : o ≠ 0)
    {L : List V} (hL : Admissible K o L) :
    ∀ t ∈ innovations B (span K {o}) L, t ∈ attained B o := by
  intro t ht
  rw [(attained_eq hs hB ho).1]
  exact ⟨L, hL, ht⟩

/-- **Homomorphisms.** If `χ = f - f(1)` on `S` is the restriction of a homomorphism `χ : G → A`
from a subgroup `G` of `Kˣ` containing `S`, then `D(L) ∈ G` and `T_f(L) = n f(1) + χ(D(L))` for
every admissible `L`. -/
theorem clock_eq_of_hom [AddCommGroup A] (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    {f : K → A} (G : Subgroup Kˣ) (χ : Additive G →+ A)
    (hG : ∀ u : Kˣ, (u : K) ∈ attained B o → u ∈ G)
    (hχ : ∀ (u : Kˣ) (hu : (u : K) ∈ attained B o),
      f u - f 1 = χ (Additive.ofMul ⟨u, hG u hu⟩))
    {L : List V} (hL : Admissible K o L) :
    ∃ d : G, ((d : Kˣ) : K) = gramRatio B o L ∧
      clock B o f L = L.length • f 1 + χ (Additive.ofMul d) := by
  have ho := seed_ne_zero hL
  rw [clock_eq_length_add_sum B o f (f 1), ← (prod_innovations hs hB ho L).1]
  have h := innovations_mem_attained hs hB ho hL
  generalize innovations B (span K {o}) L = l at h
  suffices H : ∃ d : G, ((d : Kˣ) : K) = l.prod ∧
      (l.map fun t => f t - f 1).sum = χ (Additive.ofMul d) by
    obtain ⟨d, h1, h2⟩ := H
    exact ⟨d, h1, by rw [h2]⟩
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons t l ih =>
    obtain ⟨d, h1, h2⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ht := h t List.mem_cons_self
    have h3 := hχ (Units.mk0 t ht.1) ht
    refine ⟨⟨_, hG (Units.mk0 t ht.1) ht⟩ * d, by simp [h1], ?_⟩
    rw [List.map_cons, List.sum_cons, h2, ofMul_mul, map_add, ← h3, Units.val_mk0]

/-- The residual of an admissible step is a nonzero vector of `M = o^⊥`. -/
private lemma map_innovations_eq [AddCommGroup A] {E : Type*} [AddCommGroup E] (hs : B.IsSymm)
    (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {ε : K → E}
    (hε : ∀ a b : K, a ≠ 0 → b ≠ 0 → ε (a * b) = ε a + ε b) {e : E}
    (he : ∀ m : V, m ≠ 0 → B o m = 0 → ε (B m m) = e) {φ : E → A} {f : K → A}
    (hf : ∀ t, t ≠ 0 → f t = φ (ε t)) (U : Submodule K V) [FiniteDimensional K U] (hoU : o ∈ U)
    (L : List V)
    (hL : ∀ t ∈ innovations B U L, t ≠ 0) :
    (innovations B U L).map f =
      L.map fun x => φ (e - ε (B x x)) := by
  induction L generalizing U with
  | nil => rfl
  | cons x L ih =>
    simp only [innovations, List.mem_cons, forall_eq_or_imp] at hL
    simp only [innovations, List.map_cons, hf _ hL.1]
    rw [ih _ (mem_sup_left hoU) hL.2]
    have hx := (innovation_ne_zero hs hB).1 hL.1
    have hx0 : x ≠ 0 := by rintro rfl; exact hx U.zero_mem
    have hr := residual_ne_zero hs hB hx
    have h1 : innovation B U x * B x x = B (residual B U x) (residual B U x) := by
      rw [innovation, div_mul_cancel₀ _ (hB x hx0)]
    have h2 := hε _ _ hL.1 (hB x hx0)
    rw [h1, he _ hr ((isResidual_residual hs hB (U := U) x).2 o hoU)] at h2
    rw [h2, add_sub_cancel_right]

/-- **Classes of vectors.** Let `ε : Kˣ → E` be a homomorphism into an abelian group (given as a
function on `K` that is additive on products of nonzero elements) with the constant value `e` on
`q(M \ 0)`, `M = o^⊥`, let `φ : E → A` be any map, and let `f(t) = φ(ε(t))` for `t ≠ 0`. Then
`T_f(L) = ∑ φ(e - ε(q(xᵢ)))` on admissible lists, so `T_f` is invariant under their
permutations. -/
theorem clock_eq_sum_of_constant_on_orthogonal [AddCommGroup A] {E : Type*} [AddCommGroup E]
    (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {ε : K → E}
    (hε : ∀ a b : K, a ≠ 0 → b ≠ 0 → ε (a * b) = ε a + ε b) {e : E}
    (he : ∀ m : V, m ≠ 0 → B o m = 0 → ε (B m m) = e) {φ : E → A} {f : K → A}
    (hf : ∀ t, t ≠ 0 → f t = φ (ε t)) {L : List V} (hL : Admissible K o L) :
    clock B o f L = (L.map fun x => φ (e - ε (B x x))).sum ∧
      ∀ L' : List V, L.Perm L' → clock B o f L = clock B o f L' := by
  have ho := seed_ne_zero hL
  have h : ∀ L : List V, Admissible K o L →
      clock B o f L = (L.map fun x => φ (e - ε (B x x))).sum := fun L hL => by
    rw [clock, map_innovations_eq hs hB hε he hf _ (mem_span_singleton_self o) L
      ((admissible_iff hs hB ho L).1 hL)]
  refine ⟨h L hL, fun L' hLL' => ?_⟩
  rw [h L hL, h L' (admissible_perm hs hB ho hLL' hL), (hLL'.map _).sum_eq]

end linked

end D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
