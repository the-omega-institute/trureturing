/- GID: D5/S3/LinearAlgebra/OrderFreeInnovations/CompositionClocks
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/OrderFreeInnovations/CompositionClocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For composition forms, order-free innovation sums depend on length and Gram ratio. -/

/-
admission_basis: escape-witness
composition_orderFree_tfae: content.  escape_witness: the differences of the function at two
  innovations against `y - y'` form a cocycle in `(y, y')`, whose potential depends on `q y` alone.
  The difference of two characters is constant off the line of the seed, so it vanishes.
Direct frozen dependencies: none.
-/

import D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.CosetCover

/-!
# Order-free sums for forms that permit composition

Let `q x = B x x` be an anisotropic quadratic form on a space of finite dimension at least three
over a field of characteristic other than two, and let `μ` be a bilinear product with
`q (μ x y) = q x * q y`.  Examples are the norm forms of quaternion and octonion division algebras,
and the dot product on `K⁴` and `K⁸` over an ordered field.

For every seed, a clock `T_f` is invariant under permutations of linearly independent lists as soon
as it is invariant under swapping the two entries of the lists of length two.  This happens exactly
if `f = f 1 + χ` on the attained innovations, where `χ` turns products of values of `q` into sums.
So `T_f(L) = n f(1) + χ(D(L))`.  The function `χ` is unique on the nonzero values of `q`.

The proof studies `c(y, y') = f(t(y | K(y - y'))) - f(t(y' | K(y - y')))` for independent `y, y'`.
Multiplication from one side carries the swap identity from the seed `o` to every other seed.  Hence
`c(y, y') + c(y', y'') = c(y, y'')`, so `c(y, y') = h(y) - h(y')` for a function `h`.  If
`q y = q y'`, then `c(y, y') = 0`, so `h` depends on `q y` alone.  Multiplication from the other
side shows that this dependence turns products into sums.

For the uniqueness let `δ x` be the difference of two such functions `χ` at `q x`.  A vector outside
a subspace that contains the seed has the same `δ` as its residual.  Hence `δ` has the same value
at all vectors outside the line of the seed.  Since `δ (μ x y) = δ x + δ y`, this value is zero.
-/

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks

open Submodule Module
open D5.S3.LinearAlgebra.OrderFreeInnovations.InnovationProduct
open D5.S3.LinearAlgebra.OrderFreeInnovations.OrderFreeClocks

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

section innovations
variable (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
include hs hB

private lemma innovation_congr {U U' : Submodule K V} [FiniteDimensional K U]
    [FiniteDimensional K U'] {x r : V} (h : IsResidual B U x r) (h' : IsResidual B U' x r) :
    innovation B U x = innovation B U' x := by
  rw [innovation, innovation, ← (isResidual_iff_eq_residual hs hB U x r).1 h,
    ← (isResidual_iff_eq_residual hs hB U' x r).1 h']

/-- Similarities preserve innovations. -/
private lemma innovation_map {φ : V →ₗ[K] V} {c : K} (hc : c ≠ 0)
    (hφ : ∀ x y, B (φ x) (φ y) = c * B x y) (U : Submodule K V) [FiniteDimensional K U] (x : V) :
    innovation B (U.map φ) (φ x) = innovation B U x := by
  have h := (isResidual_iff_eq_residual hs hB U x _).2 rfl
  have h1 : IsResidual B (U.map φ) (φ x) (φ (residual B U x)) := by
    refine ⟨by rw [← map_sub]; exact mem_map_of_mem h.1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [hφ, h.2 u hu, mul_zero]
  rw [innovation, ← (isResidual_iff_eq_residual hs hB _ _ _).1 h1, hφ, hφ, innovation,
    mul_div_mul_left _ _ hc]

omit hs hB in
private lemma map_span_pair (φ : V →ₗ[K] V) (U : Submodule K V) (x : V) :
    (U ⊔ span K {x}).map φ = U.map φ ⊔ span K {φ x} := by
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]

private lemma innovations_map {φ : V →ₗ[K] V} {c : K} (hc : c ≠ 0)
    (hφ : ∀ x y, B (φ x) (φ y) = c * B x y) (U : Submodule K V) [FiniteDimensional K U]
    (L : List V) : innovations B (U.map φ) (L.map φ) = innovations B U L := by
  induction L generalizing U with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, innovations, innovation_map hs hB hc hφ, ← map_span_pair, ih]

private lemma admissible_pair {y : V} (hy : y ≠ 0) (w z : V) :
    Admissible K y [w, z] ↔ w ∉ span K {y} ∧ z ∉ span K {y} ⊔ span K {w} := by
  rw [(prod_innovations hs hB hy _).2.1]
  simp only [innovations, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ne_eq, (innovation_values hs hB _).1]

omit hs hB in
private lemma clock_pair [AddCommGroup A] (o : V) (f : K → A) (w z : V) :
    clock B o f [w, z] = f (innovation B (span K {o}) w) +
      f (innovation B (span K {o} ⊔ span K {w}) z) := by
  simp [clock, innovations]

end innovations

section independence

private lemma coeff_of_admissible {u v w : V} (h : Admissible K u [v, w]) (a b c : K)
    (h0 : a • u + b • v + c • w = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 := Fintype.linearIndependent_iff.1 h ![a, b, c] (by
    simpa [Fin.sum_univ_succ, add_assoc] using h0)
  exact ⟨h1 0, h1 1, h1 2⟩

private lemma admissible_of_coeff {u v w : V}
    (h : ∀ a b c : K, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    Admissible K u [v, w] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  obtain ⟨h1, h2, h3⟩ := h (g ⟨0, by simp⟩) (g ⟨1, by simp⟩) (g ⟨2, by simp⟩) (by
    simpa [Fin.sum_univ_succ, add_assoc] using hg)
  intro i
  fin_cases i
  exacts [h1, h2, h3]

private lemma span_sub_sup (z z' : V) :
    span K {z - z'} ⊔ span K {z} = span K {z - z'} ⊔ span K {z'} := by
  have h1 := mem_span_singleton_self (R := K) z
  have h2 := mem_span_singleton_self (R := K) z'
  have h3 := mem_span_singleton_self (R := K) (z - z')
  apply le_antisymm <;> refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_)
  · simpa using add_mem (mem_sup_left (T := span K {z'}) h3)
      (mem_sup_right (S := span K {z - z'}) h2)
  · simpa using sub_mem (mem_sup_right (S := span K {z - z'}) h1)
      (mem_sup_left (T := span K {z}) h3)

variable [Infinite K]

/-- Finitely many proper subspaces over an infinite field do not cover the space. -/
private lemma exists_avoid (s : Finset (Submodule K V)) (h : ∀ P ∈ s, P ≠ ⊤) :
    ∃ w, ∀ P ∈ s, w ∉ P := by
  have h1 := Subspace.biUnion_ne_univ_of_top_notMem (s := s) fun h2 => h _ h2 rfl
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).1 h1
  exact ⟨w, by simpa using hw⟩

omit [Infinite K] in
private lemma plane_ne_top [FiniteDimensional K V] (hV : 3 ≤ finrank K V) (a b : V) :
    span K {a} ⊔ span K {b} ≠ ⊤ := by
  classical
  intro h
  have h1 := finrank_span_le_card (R := K) ({a} : Set V)
  have h2 := finrank_span_le_card (R := K) ({b} : Set V)
  have h3 := finrank_add_le_finrank_add_finrank (span K {a}) (span K {b})
  rw [h, finrank_top] at h3
  simp only [Set.toFinset_singleton, Finset.card_singleton] at h1 h2
  omega

end independence

section cocycle

/-- The difference of `f` at the innovations of `y` and `y'` against the line of `y - y'`. -/
private noncomputable def coc [AddCommGroup A] (B : LinearMap.BilinForm K V) (f : K → A)
    (y y' : V) : A :=
  f (innovation B (span K {y - y'}) y) - f (innovation B (span K {y - y'}) y')

variable [AddCommGroup A] {f : K → A} (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
  (H : ∀ u : V, u ≠ 0 → ∀ x z : V, Admissible K u [x, z] →
    clock B u f [x, z] = clock B u f [z, x])

private lemma ne_zero_of_admissible {u : V} {L : List V} (h : Admissible K u L) : u ≠ 0 :=
  LinearIndependent.ne_zero (⟨0, by simp⟩ : Fin (u :: L).length) h

include H in
private lemma coc_aux {z z' v : V} (h : Admissible K (z - z') [v, z])
    (h' : Admissible K (z - z') [v, z']) :
    f (innovation B (span K {z - z'} ⊔ span K {v}) z) -
      f (innovation B (span K {z - z'} ⊔ span K {v}) z') = coc B f z z' := by
  have h1 := H _ (ne_zero_of_admissible h) _ _ h
  have h2 := H _ (ne_zero_of_admissible h') _ _ h'
  rw [clock_pair, clock_pair] at h1 h2
  rw [span_sub_sup] at h1
  rw [coc, sub_eq_sub_iff_add_eq_add]
  rw [← eq_sub_iff_add_eq'] at h1 h2
  rw [h1, h2]
  abel

include H in
/-- The cocycle identity. -/
private lemma coc_add {y y' y'' : V} (h : Admissible K y [y', y'']) :
    coc B f y y' + coc B f y' y'' = coc B f y y'' := by
  have hc := coeff_of_admissible h
  have a1 := coc_aux (f := f) H (z := y) (z' := y') (v := y' - y'')
    (admissible_of_coeff fun a b c h0 => by
      obtain ⟨h1, h2, h3⟩ := hc (a + c) (b - a) (-b) (by rw [← h0]; module)
      have : b = 0 := neg_eq_zero.1 h3
      subst this
      have : a = 0 := by simpa using h2
      subst this
      exact ⟨rfl, rfl, by simpa using h1⟩)
    (admissible_of_coeff fun a b c h0 => by
      obtain ⟨h1, h2, h3⟩ := hc a (b - a + c) (-b) (by rw [← h0]; module)
      have : b = 0 := neg_eq_zero.1 h3
      subst this
      subst h1
      exact ⟨rfl, rfl, by simpa using h2⟩)
  have a2 := coc_aux (f := f) H (z := y') (z' := y'') (v := y - y')
    (admissible_of_coeff fun a b c h0 => by
      obtain ⟨h1, h2, h3⟩ := hc b (a - b + c) (-a) (by rw [← h0]; module)
      have : a = 0 := neg_eq_zero.1 h3
      subst this
      subst h1
      exact ⟨rfl, rfl, by simpa using h2⟩)
    (admissible_of_coeff fun a b c h0 => by
      obtain ⟨h1, h2, h3⟩ := hc b (a - b) (c - a) (by rw [← h0]; module)
      subst h1
      have : a = 0 := by simpa using h2
      subst this
      exact ⟨rfl, rfl, by simpa using h3⟩)
  have a3 := coc_aux (f := f) H (z := y) (z' := y'') (v := y' - y'')
    (admissible_of_coeff fun a b c h0 => by
      obtain ⟨h1, h2, h3⟩ := hc (a + c) b (-a - b) (by rw [← h0]; module)
      subst h2
      have : a = 0 := by simpa using h3
      subst this
      exact ⟨rfl, rfl, by simpa using h1⟩)
    (admissible_of_coeff fun a b c h0 => by
      obtain ⟨h1, h2, h3⟩ := hc a b (c - a - b) (by rw [← h0]; module)
      subst h1 h2
      exact ⟨rfl, rfl, by simpa using h3⟩)
  have e2 : span K {y' - y''} ⊔ span K {y - y'} = span K {y - y'} ⊔ span K {y' - y''} :=
    sup_comm _ _
  have e3 : span K {y - y''} ⊔ span K {y' - y''} = span K {y - y'} ⊔ span K {y' - y''} := by
    have := span_sub_sup (K := K) (y - y'') (y' - y'')
    rw [sub_sub_sub_cancel_right] at this
    rw [← this]
    apply le_antisymm
    · refine sup_le le_sup_right ((span_singleton_le_iff_mem _ _).2 ?_)
      rw [this]
      exact mem_sup_right (mem_span_singleton_self _)
    · refine sup_le ((span_singleton_le_iff_mem _ _).2 ?_) le_sup_left
      have h1 := sub_mem
        (mem_sup_left (T := span K {y' - y''}) (mem_span_singleton_self (R := K) (y - y'')))
        (mem_sup_right (S := span K {y - y''}) (mem_span_singleton_self (R := K) (y' - y'')))
      simpa using h1
  rw [e2] at a2
  rw [e3] at a3
  rw [← a1, ← a2, ← a3]
  abel

variable [Infinite K] [FiniteDimensional K V]

include hs hB H in
/-- The cocycle has a potential. -/
private lemma exists_potential (hV : 3 ≤ finrank K V) {e : V} (he : e ≠ 0) :
    ∃ h : V → A, ∀ y y', y ≠ 0 → y' ∉ span K {y} → coc B f y y' = h y - h y' := by
  classical
  have hp := plane_ne_top (K := K) (V := V) hV
  have hw : ∀ y : V, ∃ w, w ∉ span K {y} ⊔ span K {e} := fun y => by
    obtain ⟨w, hw⟩ := exists_avoid {span K {y} ⊔ span K {e}} (by simpa using hp y e)
    exact ⟨w, by simpa using hw⟩
  have key : ∀ y w w' : V, y ≠ 0 → w ∉ span K {y} ⊔ span K {e} → w' ∉ span K {y} ⊔ span K {w} →
      w' ∉ span K {e} ⊔ span K {w} → coc B f y w - coc B f e w = coc B f y w' - coc B f e w' := by
    intro y w w' hy h1 h2 h3
    have h4 := coc_add (f := f) H ((admissible_pair hs hB hy w w').2
      ⟨fun h => h1 (mem_sup_left h), h2⟩)
    have h5 := coc_add (f := f) H ((admissible_pair hs hB he w w').2
      ⟨fun h => h1 (mem_sup_right h), h3⟩)
    rw [← h4, ← h5]
    abel
  have wd : ∀ y w w' : V, y ≠ 0 → w ∉ span K {y} ⊔ span K {e} → w' ∉ span K {y} ⊔ span K {e} →
      coc B f y w - coc B f e w = coc B f y w' - coc B f e w' := by
    intro y w w' hy h1 h2
    obtain ⟨z, hz⟩ := exists_avoid {span K {y} ⊔ span K {w}, span K {e} ⊔ span K {w},
      span K {y} ⊔ span K {w'}, span K {e} ⊔ span K {w'}} (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro P (rfl | rfl | rfl | rfl) <;> exact hp _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hz
    rw [key y w z hy h1 hz.1 hz.2.1, key y w' z hy h2 hz.2.2.1 hz.2.2.2]
  choose w hw using hw
  refine ⟨fun y => coc B f y (w y) - coc B f e (w y), fun y y' hy hy' => ?_⟩
  have hy0 : y' ≠ 0 := by rintro rfl; exact hy' (zero_mem _)
  obtain ⟨z, hz⟩ := exists_avoid {span K {y} ⊔ span K {y'}, span K {y} ⊔ span K {e},
      span K {y'} ⊔ span K {e}} (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro P (rfl | rfl | rfl) <;> exact hp _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hz
  have h1 := coc_add (f := f) H ((admissible_pair hs hB hy y' z).2 ⟨hy', hz.1⟩)
  dsimp only
  rw [wd y (w y) z hy (hw y) hz.2.1, wd y' (w y') z hy0 (hw y') hz.2.2, ← h1]
  abel

omit [AddCommGroup A] [Infinite K] [FiniteDimensional K V] in
/-- Two vectors with the same value of `q` have the same innovation against their difference. -/
private lemma innovation_sub_eq (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) {y y' : V}
    (h : B y y = B y' y') :
    innovation B (span K {y - y'}) y = innovation B (span K {y - y'}) y' := by
  have h1 := (isResidual_iff_eq_residual hs hB (span K {y - y'}) y' _).2 rfl
  have h2 : residual B (span K {y - y'}) y' = residual B (span K {y - y'}) y := by
    refine (isResidual_iff_eq_residual hs hB _ y _).1 ⟨?_, h1.2⟩
    have := add_mem (mem_span_singleton_self (R := K) (y - y')) h1.1
    simpa using this
  rw [innovation, innovation, h2, h]

omit [AddCommGroup A] [FiniteDimensional K V] in
/-- Every nonzero vector has a vector with the same value of `q` outside a given line. -/
private lemma exists_same_value (h2 : (2 : K) ≠ 0) (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    (hV : ∀ a : V, span K {a} ≠ ⊤) {y : V} (hy : y ≠ 0) (e : V) :
    ∃ w, w ∉ span K {e} ∧ B w w = B y y := by
  classical
  by_cases hye : y ∈ span K {e}
  swap
  · exact ⟨y, hye, rfl⟩
  obtain ⟨u, hu⟩ := exists_avoid {span K {e}, LinearMap.ker (B y)} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro P (rfl | rfl)
    · exact hV e
    · intro h
      have : y ∈ LinearMap.ker (B y) := h ▸ mem_top
      exact hB y hy this)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    LinearMap.mem_ker] at hu
  have hu0 : B u u ≠ 0 := hB u fun h => hu.1 (h ▸ zero_mem _)
  refine ⟨y - (2 * B y u / B u u) • u, fun h => hu.1 ?_, ?_⟩
  · have h3 := sub_mem hye h
    rw [sub_sub_cancel] at h3
    exact (smul_mem_iff _ (div_ne_zero (mul_ne_zero h2 hu.2) hu0)).1 h3
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hs.eq u y]
    field_simp
    ring

end cocycle

section main
variable [AddCommGroup A] {μ : V →ₗ[K] V →ₗ[K] V}

private lemma left_similarity (h2 : (2 : K) ≠ 0) (hs : B.IsSymm)
    (hμ : ∀ x y, B (μ x y) (μ x y) = B x x * B y y) (g x y : V) :
    B (μ g x) (μ g y) = B g g * B x y := by
  have h := hμ g (x + y)
  simp only [map_add, LinearMap.add_apply, hμ] at h
  rw [hs.eq (μ g y) (μ g x), hs.eq y x] at h
  exact mul_left_cancel₀ h2 (by linear_combination h)

private lemma right_similarity (h2 : (2 : K) ≠ 0) (hs : B.IsSymm)
    (hμ : ∀ x y, B (μ x y) (μ x y) = B x x * B y y) (g x y : V) :
    B (μ x g) (μ y g) = B g g * B x y := by
  have h := hμ (x + y) g
  simp only [map_add, LinearMap.add_apply, hμ] at h
  rw [hs.eq (μ y g) (μ x g), hs.eq y x] at h
  exact mul_left_cancel₀ h2 (by linear_combination h)

private lemma exists_factor [FiniteDimensional K V] (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    (hμ : ∀ x y, B (μ x y) (μ x y) = B x x * B y y) {x : V} (hx : x ≠ 0) (z : V) :
    ∃ g, μ x g = z := by
  refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun g hg => ?_) z
  by_contra hg0
  have := hμ x g
  rw [hg, map_zero, eq_comm] at this
  exact mul_ne_zero (hB x hx) (hB g hg0) this

/-- The swap identity for one seed gives it for every seed. -/
private lemma swap_all [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) (hs : B.IsSymm)
    (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (hμ : ∀ x y, B (μ x y) (μ x y) = B x x * B y y) {o : V}
    (ho : o ≠ 0) {f : K → A}
    (H : ∀ x z : V, Admissible K o [x, z] → clock B o f [x, z] = clock B o f [z, x]) :
    ∀ u : V, u ≠ 0 → ∀ x z : V, Admissible K u [x, z] →
      clock B u f [x, z] = clock B u f [z, x] := by
  intro u hu x z h
  obtain ⟨g, hg⟩ := exists_factor hB hμ hu o
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact ho (by rw [← hg, map_zero])
  have key : ∀ L : List V, innovations B (span K {o}) (L.map (μ.flip g)) =
      innovations B (span K {u}) L := fun L => by
    have h1 := innovations_map hs hB (hB g hg0) (φ := μ.flip g) (right_similarity h2 hs hμ g)
      (span K {u}) L
    rwa [Submodule.map_span, Set.image_singleton, LinearMap.flip_apply, hg] at h1
  have hc : ∀ L : List V, clock B u f L = clock B o f (L.map (μ.flip g)) := fun L => by
    rw [clock, clock, key]
  rw [hc, hc]
  refine H _ _ ((prod_innovations hs hB ho _).2.1.2 ?_)
  have h1 := key [x, z]
  rw [List.map_cons, List.map_cons, List.map_nil] at h1
  rw [h1]
  exact (prod_innovations hs hB hu _).2.1.1 h

private lemma exists_character [Infinite K] [FiniteDimensional K V] (h2 : (2 : K) ≠ 0)
    (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (hV : 3 ≤ finrank K V)
    (hμ : ∀ x y, B (μ x y) (μ x y) = B x x * B y y) {o : V} (ho : o ≠ 0) {f : K → A}
    (H : ∀ x z : V, Admissible K o [x, z] → clock B o f [x, z] = clock B o f [z, x]) :
    ∃ χ : K → A, (∀ x y : V, x ≠ 0 → y ≠ 0 → χ (B x x * B y y) = χ (B x x) + χ (B y y)) ∧
      ∀ a ∈ attained B o, f a = f 1 + χ a := by
  classical
  obtain ⟨h, hh⟩ := exists_potential hs hB (swap_all h2 hs hB hμ ho H) hV ho
  have hline : ∀ a : V, span K {a} ≠ ⊤ := fun a h0 =>
    plane_ne_top hV a a (by rw [h0, sup_top_eq])
  have same : ∀ y w : V, y ≠ 0 → B w w = B y y → h w = h y := by
    have h3 : ∀ y w : V, y ≠ 0 → w ∉ span K {y} → B w w = B y y → h w = h y := by
      intro y w hy hw e
      have := hh y w hy hw
      rw [coc, innovation_sub_eq hs hB e.symm, sub_self] at this
      exact (sub_eq_zero.1 this.symm).symm
    intro y w hy e
    obtain ⟨z, hz, hzy⟩ := exists_same_value h2 hs hB hline hy y
    by_cases hw : w ∈ span K {y}
    · have hw0 : w ≠ 0 := by
        rintro rfl
        exact hB y hy (by rw [← e]; simp)
      rw [← h3 y z hy hz hzy, ← h3 w z hw0 (fun h0 => hz ?_) (hzy.trans e.symm)]
      exact (span_singleton_le_iff_mem _ _).2 hw h0
    · exact h3 y w hy hw e
  obtain ⟨e, he⟩ := exists_factor hB hμ ho o
  have he0 : e ≠ 0 := by
    rintro rfl
    exact ho (by rw [← he, map_zero])
  have he1 : B e e = 1 := by
    have := hμ o e
    rw [he] at this
    exact mul_left_cancel₀ (hB o ho) (by rw [← this, mul_one])
  let χ : K → A := fun a => if ha : ∃ x : V, x ≠ 0 ∧ B x x = a then h e - h ha.choose else 0
  have hχ : ∀ x : V, x ≠ 0 → χ (B x x) = h e - h x := by
    intro x hx
    have ha : ∃ y : V, y ≠ 0 ∧ B y y = B x x := ⟨x, hx, rfl⟩
    simp only [χ, dite_eq_left ha]
    rw [same x _ hx ha.choose_spec.2]
  have hmul : ∀ x y : V, x ≠ 0 → y ≠ 0 → χ (B x x * B y y) = χ (B x x) + χ (B y y) := by
    intro x y hx hy
    obtain ⟨w, hw, hwy⟩ := exists_same_value h2 hs hB hline hy e
    have hw0 : w ≠ 0 := by rintro rfl; exact hw (zero_mem _)
    have hne : ∀ z : V, z ≠ 0 → μ x z ≠ 0 := fun z hz h0 => by
      have := hμ x z
      rw [h0, map_zero, eq_comm] at this
      exact mul_ne_zero (hB x hx) (hB z hz) this
    have h5 : μ x w ∉ span K {μ x e} := by
      intro h0
      obtain ⟨c, hc⟩ := mem_span_singleton.1 h0
      have h6 : μ x (c • e - w) = 0 := by rw [map_sub, map_smul, hc, sub_self]
      by_cases h7 : c • e - w = 0
      · exact hw (mem_span_singleton.2 ⟨c, sub_eq_zero.1 h7⟩)
      · exact hne _ h7 h6
    have h8 : coc B f (μ x e) (μ x w) = coc B f e w := by
      have h9 : ∀ z, innovation B (span K {μ x e - μ x w}) (μ x z) =
          innovation B (span K {e - w}) z := fun z => by
        have h1 := innovation_map hs hB (hB x hx) (left_similarity h2 hs hμ x) (span K {e - w}) z
        rwa [Submodule.map_span, Set.image_singleton, map_sub] at h1
      rw [coc, coc, h9, h9]
    rw [hh _ _ (hne e he0) h5, hh _ _ he0 hw, same x (μ x e) hx (by rw [hμ, he1, mul_one])] at h8
    rw [← hwy, ← hμ, hχ _ (hne w hw0), hχ x hx, hχ w hw0, ← h8]
    abel
  refine ⟨χ, hmul, fun a ha => ?_⟩
  rw [(attained_eq hs hB ho).2.1] at ha
  obtain ⟨U, x, _, -, hx, rfl⟩ := ha
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  obtain ⟨h3, h4⟩ := (isResidual_iff_eq_residual hs hB U x _).2 rfl
  have hr0 : residual B U x ≠ 0 := fun h0 => hx (by simpa [h0] using h3)
  have hi : innovation B U x = B (residual B U x) (residual B U x) / B x x := rfl
  generalize residual B U x = r at h3 h4 hr0 hi
  -- `χ (t(x | U)) = h x - h r`
  have h5 : χ (innovation B U x) = h x - h r := by
    obtain ⟨g, hg⟩ := exists_factor hB hμ hx0 r
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hr0 (by rw [← hg, map_zero])
    have h6 : innovation B U x = B g g := by
      rw [hi, ← hg, hμ, mul_div_cancel_left₀ _ (hB x hx0)]
    have h7 := hmul x g hx0 hg0
    rw [← hμ, hg, hχ r hr0, hχ x hx0] at h7
    rw [h6, ← sub_eq_iff_eq_add'.2 h7]
    abel
  rw [h5]
  by_cases hw : x - r = 0
  · obtain rfl := sub_eq_zero.1 hw
    rw [hi, div_self (hB x hx0), sub_self, add_zero]
  have h6 : r ∉ span K {x} := by
    intro h0
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 h0
    have h7 := h4 _ h3
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h7
    have h8 : c * (1 - c) * B x x = 0 := by linear_combination h7
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h8).resolve_right (hB x hx0)) with h9 | h9
    · exact hr0 (by rw [h9, zero_smul])
    · exact hw (by rw [← sub_eq_zero.1 h9, one_smul, sub_self])
  have h7 : ∀ v ∈ span K {x - r}, B v r = 0 := by
    intro v hv
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hv
    rw [map_smul, LinearMap.smul_apply, h4 _ h3, smul_zero]
  rw [← hh x r hx0 h6, coc, ← innovation_congr hs hB (U := U) (r := r) ⟨h3, h4⟩
    ⟨mem_span_singleton_self _, h7⟩, ((innovation_values hs hB _).2.1 r hr0).2 h7]
  abel

/-- An innovation of a vector `x` outside `U` is a nonzero value of `q`, namely at `g` with
`μ x g = residual B U x`. -/
private lemma exists_value [FiniteDimensional K V] (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0)
    (hμ : ∀ x y, B (μ x y) (μ x y) = B x x * B y y) {U : Submodule K V} {x : V} (hx : x ∉ U) :
    ∃ g : V, g ≠ 0 ∧ μ x g = residual B U x ∧ B g g = innovation B U x := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  obtain ⟨h1, -⟩ := (isResidual_iff_eq_residual hs hB U x _).2 rfl
  obtain ⟨g, hg⟩ := exists_factor hB hμ hx0 (residual B U x)
  refine ⟨g, ?_, hg, by rw [innovation, ← hg, hμ, mul_div_cancel_left₀ _ (hB x hx0)]⟩
  rintro rfl
  rw [map_zero] at hg
  exact hx (by simpa [← hg] using h1)

/-- Two functions that are additive on products of nonzero values of `q` and agree on the attained
innovations agree on all nonzero values of `q`. -/
private lemma character_unique [FiniteDimensional K V] (hs : B.IsSymm)
    (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (hV : 3 ≤ finrank K V)
    (hμ : ∀ x y, B (μ x y) (μ x y) = B x x * B y y) {o : V} (ho : o ≠ 0) {χ χ' : K → A}
    (h : ∀ x y : V, x ≠ 0 → y ≠ 0 → χ (B x x * B y y) = χ (B x x) + χ (B y y))
    (h' : ∀ x y : V, x ≠ 0 → y ≠ 0 → χ' (B x x * B y y) = χ' (B x x) + χ' (B y y))
    (hS : ∀ a ∈ attained B o, χ' a = χ a) {x : V} (hx : x ≠ 0) : χ' (B x x) = χ (B x x) := by
  let δ : V → A := fun x => χ' (B x x) - χ (B x x)
  have hδ : ∀ x y : V, x ≠ 0 → y ≠ 0 → δ (μ x y) = δ x + δ y := fun x y hx hy => by
    simp only [δ, hμ, h x y hx hy, h' x y hx hy]
    abel
  have out : ∀ a b : V, ∃ y, y ∉ span K {a} ⊔ span K {b} := fun a b => by
    by_contra! h
    exact plane_ne_top hV a b (eq_top_iff'.2 h)
  have res : ∀ {U : Submodule K V} {x : V}, x ∉ U → residual B U x ≠ 0 ∧
      ∀ u ∈ U, B u (residual B U x) = 0 := fun {U x} hx => by
    obtain ⟨h1, h2⟩ := (isResidual_iff_eq_residual hs hB U x _).2 rfl
    exact ⟨fun h0 => hx (by simpa [h0] using h1), h2⟩
  -- a vector outside `U ∋ o` has the same `δ` as its residual
  have step : ∀ (U : Submodule K V), o ∈ U → ∀ x ∉ U, δ x = δ (residual B U x) := by
    intro U hoU x hx
    obtain ⟨g, hg0, hg, hgi⟩ := exists_value hs hB hμ hx
    have h4 : B g g ∈ attained B o := by
      rw [(attained_eq hs hB ho).2.1]
      exact ⟨U, x, inferInstance, hoU, hx, hgi⟩
    rw [← hg, hδ x g (by rintro rfl; exact hx (zero_mem _)) hg0]
    simp [δ, hS _ h4]
  -- `δ` has the same value at two orthogonal vectors that are orthogonal to `o`
  have aux : ∀ r s : V, s ≠ 0 → B o s = 0 → B r s = 0 → δ (r + s) = δ s := by
    intro r s hs0 h2 h3
    have h4 : ∀ u ∈ span K {o} ⊔ span K {r}, B u s = 0 := fun u hu => by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 hu
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 ha
      obtain ⟨d, rfl⟩ := mem_span_singleton.1 hb
      simp [h2, h3]
    have h5 := (isResidual_iff_eq_residual hs hB (span K {o} ⊔ span K {r}) (r + s) s).1
      ⟨by simpa using mem_sup_right (mem_span_singleton_self r), h4⟩
    rw [step (span K {o} ⊔ span K {r}) (mem_sup_left (mem_span_singleton_self o)) (r + s), ← h5]
    exact fun h6 => hB s hs0 (by simpa [h3] using h4 _ h6)
  have orth : ∀ r s : V, r ≠ 0 → s ≠ 0 → B o r = 0 → B o s = 0 → B r s = 0 → δ r = δ s :=
    fun r s hr hs0 h1 h2 h3 => by
      rw [← aux r s hs0 h2 h3, add_comm, aux s r hr h1 (by rw [hs.eq, h3])]
  have far : ∀ r x : V, r ≠ 0 → B o r = 0 → x ∉ span K {o} ⊔ span K {r} → δ x = δ r := by
    intro r x hr h1 hx
    obtain ⟨h2, h3⟩ := res hx
    rw [step _ (mem_sup_left (mem_span_singleton_self o)) x hx]
    exact (orth r _ hr h2 h1 (h3 _ (mem_sup_left (mem_span_singleton_self o)))
      (h3 _ (mem_sup_right (mem_span_singleton_self r)))).symm
  -- `δ` is constant off the line of `o`
  obtain ⟨y0, hy0⟩ := out o o
  rw [sup_idem] at hy0
  obtain ⟨hr0, hro⟩ := res hy0
  set r := residual B (span K {o}) y0
  have hor : B o r = 0 := hro o (mem_span_singleton_self o)
  have const : ∀ x : V, x ∉ span K {o} → δ x = δ r := by
    intro x hx
    by_cases hx1 : x ∈ span K {o} ⊔ span K {r}
    swap
    · exact far r x hr0 hor hx1
    obtain ⟨z, hz⟩ := out o r
    obtain ⟨hs0, hs1⟩ := res hz
    set s := residual B (span K {o} ⊔ span K {r}) z
    have hos := hs1 _ (mem_sup_left (mem_span_singleton_self o))
    rw [far s x hs0 hos,
      orth r s hr0 hs0 hor hos (hs1 _ (mem_sup_right (mem_span_singleton_self r)))]
    intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 h
    obtain ⟨d, rfl⟩ := mem_span_singleton.1 hb
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 ha
    have h2 := hs1 _ hx1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hos, mul_zero,
      zero_add, smul_eq_mul] at h2
    rcases mul_eq_zero.1 h2 with rfl | h3
    · exact hx (by simpa using ha)
    · exact hB s hs0 h3
  -- a vector `y` such that `y` and `μ x y` both lie off the line of `o`
  obtain ⟨y, hy1, hy2⟩ : ∃ y, y ∉ span K {o} ∧ μ x y ∉ span K {o} := by
    obtain ⟨b, hb⟩ := exists_factor hB hμ hx y0
    by_cases h1 : μ x y0 ∈ span K {o}
    swap
    · exact ⟨y0, hy0, h1⟩
    by_cases h2 : b ∈ span K {o}
    swap
    · exact ⟨b, h2, hb ▸ hy0⟩
    refine ⟨y0 + b, fun h3 => hy0 (by simpa using sub_mem h3 h2), fun h3 => hy0 ?_⟩
    rw [map_add, hb] at h3
    simpa using sub_mem h3 h1
  have h1 := hδ x y hx (by rintro rfl; exact hy1 (zero_mem _))
  rw [const _ hy2, const _ hy1, right_eq_add] at h1
  exact sub_eq_zero.1 h1

/-- Over a finite field with `2 ≠ 0` every quadratic form in three variables has a nontrivial zero,
so a field with an anisotropic form in three variables is infinite. -/
private lemma infinite_of_anisotropic [FiniteDimensional K V] (h2 : (2 : K) ≠ 0) (hs : B.IsSymm)
    (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (hV : 3 ≤ finrank K V) : Infinite K := by
  by_contra h
  have : Fintype K := @Fintype.ofFinite _ (not_infinite_iff_finite.1 h)
  have hodd : Fintype.card K % 2 = 1 := FiniteField.odd_card_of_char_ne_two fun h3 => h2 (by
    have := (ringChar.spec K 2).2 (by rw [h3])
    exact_mod_cast this)
  have hne : ∀ a b : V, ∃ r, r ≠ 0 ∧ B a r = 0 ∧ B b r = 0 := fun a b => by
    obtain ⟨y, hy⟩ : ∃ y, y ∉ span K {a} ⊔ span K {b} := by
      by_contra! h3
      exact plane_ne_top hV a b (eq_top_iff.2 fun y _ => h3 y)
    obtain ⟨h3, h4⟩ := (isResidual_iff_eq_residual hs hB (span K {a} ⊔ span K {b}) y _).2 rfl
    exact ⟨_, fun h0 => hy (by simpa [h0] using h3),
      h4 _ (mem_sup_left (mem_span_singleton_self a)),
      h4 _ (mem_sup_right (mem_span_singleton_self b))⟩
  obtain ⟨u, hu, -⟩ := hne 0 0
  obtain ⟨v, hv, huv, -⟩ := hne u u
  obtain ⟨w, hw, huw, hvw⟩ := hne u v
  open Polynomial in
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic
    (f := C (B u u) * X ^ 2 + C (B w w)) (g := C (B v v) * X ^ 2)
    (by rw [degree_add_C (by rw [degree_C_mul_X_pow 2 (hB u hu)]; norm_num),
      degree_C_mul_X_pow 2 (hB u hu)]; rfl)
    (by rw [degree_C_mul_X_pow 2 (hB v hv)]; rfl) hodd
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hab
  have hvu : B v u = 0 := by rw [hs.eq, huv]
  have hwu : B w u = 0 := by rw [hs.eq, huw]
  have hwv : B w v = 0 := by rw [hs.eq, hvw]
  have h3 : a • u + b • v + w = 0 := by
    by_contra h4
    refine hB _ h4 ?_
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, huv, huw,
      hvw, hvu, hwu, hwv]
    linear_combination hab
  refine hB w hw ?_
  have h4 := congrArg (B w) h3
  simpa only [map_add, map_smul, hwu, hwv, smul_zero, zero_add, map_zero] using h4

/-- **Forms that permit composition.** Let `2 ≠ 0` in the field `K`, let `V` have finite dimension
at least three, let `q x = B x x` be anisotropic, and let `μ` be a bilinear product on `V` with
`q (μ x y) = q x * q y`. For every seed `o ≠ 0` and every `f`, the clock `T_f` is invariant under
permutations of admissible lists iff it is invariant under swapping the entries of admissible lists
of length two, iff `f = f 1 + χ` on the attained innovations for a function `χ` that is additive on
products of nonzero values of `q`. Then `T_f(L) = n f(1) + χ(D(L))` for every admissible list of
length `n`, and `χ` is unique on the nonzero values of `q`. -/
theorem composition_orderFree_tfae (h2 : (2 : K) ≠ 0)
    (hs : B.IsSymm) (hB : ∀ x, x ≠ 0 → B x x ≠ 0) (hV : 3 ≤ finrank K V) (μ : V →ₗ[K] V →ₗ[K] V)
    (hμ : ∀ x y, B (μ x y) (μ x y) = B x x * B y y) {o : V} (ho : o ≠ 0) (f : K → A) :
    [∀ L L' : List V, Admissible K o L → L.Perm L' → clock B o f L = clock B o f L',
      ∀ x z : V, Admissible K o [x, z] → clock B o f [x, z] = clock B o f [z, x],
      ∃ χ : K → A, (∀ x y : V, x ≠ 0 → y ≠ 0 → χ (B x x * B y y) = χ (B x x) + χ (B y y)) ∧
        ∀ a ∈ attained B o, f a = f 1 + χ a].TFAE ∧
    ∀ χ : K → A, (∀ x y : V, x ≠ 0 → y ≠ 0 → χ (B x x * B y y) = χ (B x x) + χ (B y y)) →
      (∀ a ∈ attained B o, f a = f 1 + χ a) →
      (∀ L : List V, Admissible K o L →
        clock B o f L = L.length • f 1 + χ (gramRatio B o L)) ∧
      ∀ χ' : K → A,
        (∀ x y : V, x ≠ 0 → y ≠ 0 → χ' (B x x * B y y) = χ' (B x x) + χ' (B y y)) →
        (∀ a ∈ attained B o, f a = f 1 + χ' a) → ∀ x : V, x ≠ 0 → χ' (B x x) = χ (B x x) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Infinite K := infinite_of_anisotropic h2 hs hB hV
  -- attained innovations are nonzero values of `q`
  have hval : ∀ a ∈ attained B o, ∃ x : V, x ≠ 0 ∧ B x x = a := by
    intro a ha
    rw [(attained_eq hs hB ho).2.1] at ha
    obtain ⟨U, x, _, -, hx, rfl⟩ := ha
    obtain ⟨g, hg0, -, hg⟩ := exists_value hs hB hμ hx
    exact ⟨g, hg0, hg⟩
  constructor
  · tfae_have 1 → 2 := fun h x z hL => h _ _ hL (List.Perm.swap z x [])
    tfae_have 2 → 3 := exists_character h2 hs hB hV hμ ho
    tfae_have 3 → 1 := by
      rintro ⟨χ, h3, h4⟩
      refine ((clock_admissible_orderFree_tfae hs hB ho f).1.out 1 3).2 fun a s has => ?_
      obtain ⟨ha, hs', has'⟩ := (attained_eq hs hB ho).2.2.1 a s has
      obtain ⟨x, hx, rfl⟩ := hval a ha
      obtain ⟨y, hy, rfl⟩ := hval s hs'
      rw [h4 _ ha, h4 _ hs', h4 _ has', h3 x y hx hy]
      abel
    tfae_finish
  · intro χ h3 h4
    refine ⟨fun L hL => ?_, fun χ' h5 h6 x hx => character_unique hs hB hV hμ ho h3 h5
      (fun a ha => add_left_cancel ((h6 a ha).symm.trans (h4 a ha))) hx⟩
    have hne : ∀ x y : V, x ≠ 0 → y ≠ 0 → μ x y ≠ 0 := fun x y hx hy h0 => by
      have := hμ x y
      rw [h0, map_zero, eq_comm] at this
      exact mul_ne_zero (hB x hx) (hB y hy) this
    obtain ⟨e, he⟩ := exists_factor hB hμ ho o
    have he0 : e ≠ 0 := by
      rintro rfl
      exact ho (by rw [← he, map_zero])
    have he1 : B e e = 1 := by
      have := hμ o e
      rw [he] at this
      exact mul_left_cancel₀ (hB o ho) (by rw [← this, mul_one])
    rw [(clock_admissible_orderFree_tfae hs hB ho f).2 L, ← (prod_innovations hs hB ho L).1]
    congr 1
    have h5 : ∀ t ∈ innovations B (span K {o}) L, t ∈ attained B o := fun t ht => by
      rw [(attained_eq hs hB ho).1]
      exact ⟨L, hL, ht⟩
    generalize innovations B (span K {o}) L = l at h5
    suffices h6 : ∃ x : V, x ≠ 0 ∧ B x x = l.prod ∧
        (l.map fun t => f t - f 1).sum = χ l.prod by
      obtain ⟨-, -, -, h7⟩ := h6
      exact h7
    induction l with
    | nil =>
      have h6 := h3 e e he0 he0
      rw [he1, mul_one, left_eq_add] at h6
      exact ⟨e, he0, by simpa using he1, by simp [h6]⟩
    | cons t l ih =>
      obtain ⟨x, hx, hxl, h6⟩ := ih fun t ht => h5 t (List.mem_cons_of_mem _ ht)
      have ht := h5 t List.mem_cons_self
      obtain ⟨y, hy, rfl⟩ := hval t ht
      refine ⟨μ y x, hne y x hy hx, by rw [hμ, List.prod_cons, hxl], ?_⟩
      rw [List.map_cons, List.sum_cons, h6, List.prod_cons, ← hxl, h3 y x hy hx, h4 _ ht]
      abel

end main

end D5.S3.LinearAlgebra.OrderFreeInnovations.CompositionClocks
