/- GID: D5/S3/Geometry/FiniteGeometry/BartoliBorelloMarino44
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/BartoliBorelloMarino44
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A minimum rank-two saturating system outside the Moore classes over odd finite fields. -/

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bartoli–Borello–Marino Question 4.4

Over a degree-five extension of a finite field of odd order, the graph of
`x ↦ x^q - x^(q^4)` with two base-field coordinates gives a rank-two
saturating system of minimum base-field dimension. Its projective point set
cannot map into any of the Moore point sets under a semilinear projective map.

The question is from *Saturating linear sets of minimal rank*,
arXiv:2306.17081v2, Question 4.4. Nyx GPT Pro supplied the difference-polynomial
construction and its proof.
-/

namespace D5.S3.Geometry.FiniteGeometry.BartoliBorelloMarino44

section Frobenius

open Polynomial
open scoped BigOperators

/-- Below the field cardinality, distinct Frobenius exponents have independent
coefficients as functions on the entire field. -/
private theorem frobenius_coefficients_zero {E : Type*} [Field E] [Fintype E]
    (q n : ℕ) (hq : 1 < q) (hcard : q ^ n ≤ Fintype.card E)
    (c : Fin n → E) (h : ∀ x : E, ∑ i, c i * x ^ (q ^ i.val) = 0) :
    ∀ i, c i = 0 := by
  classical
  let p : E[X] := ∑ i, monomial (q ^ i.val) (c i)
  have hdeg : p.natDegree < Fintype.card E := by
    apply lt_of_le_of_lt (natDegree_sum_le _ _)
    change (Finset.univ.sup fun i : Fin n => (monomial (q ^ i.val) (c i)).natDegree) < _
    rw [Finset.sup_lt_iff (Fintype.card_pos (α := E))]
    intro i _
    exact (natDegree_monomial_le _).trans_lt
      ((Nat.pow_lt_pow_right hq i.isLt).trans_le hcard)
  have hp : p = 0 :=
    eq_zero_of_forall_eval_zero_of_natDegree_lt_card p
      (fun x => by simpa [p, eval_finsetSum] using h x)
      (by simpa only [Cardinal.mk_fintype, Nat.cast_lt] using hdeg)
  intro i
  have hcoeff := congrArg (fun f : E[X] => f.coeff (q ^ i.val)) hp
  have hinj : Function.Injective (fun j : Fin n => q ^ j.val) :=
    (show StrictMono (fun j : ℕ => q ^ j) from fun _ _ hlt =>
      Nat.pow_lt_pow_right hq hlt).injective.comp Fin.val_injective
  simpa [p, finsetSum_coeff, coeff_monomial, hinj.eq_iff] using hcoeff

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

/-- The (n)-th power of the base-field Frobenius as an algebra homomorphism. -/
noncomputable def frob (n : ℕ) : E →ₐ[F] E :=
  FiniteField.frobeniusAlgHom F E ^ n

@[simp] private theorem frob_apply (n : ℕ) (x : E) :
    frob F E n x = x ^ (Fintype.card F ^ n) := by
  simp only [frob, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

private theorem frob_comp_apply (m n : ℕ) (x : E) :
    frob F E m (frob F E n x) = frob F E (m + n) x := by
  simp only [frob_apply, ← pow_mul, pow_add, mul_comm]

private theorem frob_five [Finite E] (hdeg : Module.finrank F E = 5) (x : E) :
    frob F E 5 x = x := by
  let : Fintype E := Fintype.ofFinite E
  rw [frob_apply, ← hdeg, ← Module.card_eq_pow_finrank]
  exact FiniteField.pow_card x

/-- The difference of the first and fourth Frobenius powers. -/
noncomputable def difference : E →ₗ[F] E :=
  (frob F E 1).toLinearMap - (frob F E 4).toLinearMap

private theorem difference_apply (x : E) :
    difference F E x = frob F E 1 x - frob F E 4 x := rfl

private theorem coefficients_five [Finite E] (hdeg : Module.finrank F E = 5)
    (c : Fin 5 → E)
    (h : ∀ x, ∑ i : Fin 5, c i * frob F E i.val x = 0) :
    ∀ i, c i = 0 := by
  let : Fintype E := Fintype.ofFinite E
  refine frobenius_coefficients_zero (Fintype.card F) 5 Fintype.one_lt_card ?_ c ?_
  · exact le_of_eq (by rw [← hdeg, Module.card_eq_pow_finrank (K := F) (V := E)])
  · simpa only [frob_apply] using h

/-- A block sending the difference graph into a Moore graph has zero second
column. In particular every invertible such block is excluded. -/
private theorem moore_graph_block_second_column_zero [Finite E] (hdeg : Module.finrank F E = 5)
    (s : Fin 4) (a b c d : E)
    (h : ∀ x : E, c * x + d * difference F E x =
      frob F E (s.val + 1) (a * x + b * difference F E x)) :
    b = 0 ∧ d = 0 := by
  have cycle (n : ℕ) (x : E) : frob F E (n + 5) x = frob F E n x := by
    rw [← frob_comp_apply, frob_five F E hdeg]
  have expand (x : E) := h x
  simp only [difference_apply, map_add, map_mul, map_sub, frob_comp_apply] at expand
  fin_cases s
  · have hz := coefficients_five F E hdeg
      ![c + frob F E 1 b, d - frob F E 1 a, -frob F E 1 b, 0, -d]
      (fun x => by
        have hx := expand x
        change _ = frob F E 1 a * frob F E 1 x + frob F E 1 b *
          (frob F E 2 x - frob F E 5 x) at hx
        rw [frob_five F E hdeg] at hx
        simp [Fin.sum_univ_succ]
        simp [frob_apply] at hx
        linear_combination hx)
    exact ⟨(frob F E 1).injective (by simpa using hz 2), by simpa using hz 4⟩
  · have hz := coefficients_five F E hdeg
      ![c, d + frob F E 2 b, -frob F E 2 a, -frob F E 2 b, -d]
      (fun x => by
        have hx := expand x
        change _ = frob F E 2 a * frob F E 2 x + frob F E 2 b *
          (frob F E 3 x - frob F E (1 + 5) x) at hx
        rw [cycle] at hx
        simp [Fin.sum_univ_succ]
        simp [frob_apply] at hx
        linear_combination hx)
    exact ⟨(frob F E 2).injective (by simpa using hz 3), by simpa using hz 4⟩
  · have hz := coefficients_five F E hdeg
      ![c, d, frob F E 3 b, -frob F E 3 a, -d - frob F E 3 b]
      (fun x => by
        have hx := expand x
        change _ = frob F E 3 a * frob F E 3 x + frob F E 3 b *
          (frob F E 4 x - frob F E (2 + 5) x) at hx
        rw [cycle] at hx
        simp [Fin.sum_univ_succ]
        simp [frob_apply] at hx
        linear_combination hx)
    exact ⟨(frob F E 3).injective (by simpa using hz 2), by simpa using hz 1⟩
  · have hz := coefficients_five F E hdeg
      ![c - frob F E 4 b, d, 0, frob F E 4 b, -d - frob F E 4 a]
      (fun x => by
        have hx := expand x
        change _ = frob F E 4 a * frob F E 4 x + frob F E 4 b *
          (frob F E 5 x - frob F E (3 + 5) x) at hx
        rw [cycle 3, frob_five F E hdeg] at hx
        simp [Fin.sum_univ_succ]
        simp [frob_apply] at hx
        linear_combination hx)
    exact ⟨(frob F E 4).injective (by simpa using hz 3), by simpa using hz 1⟩

end Frobenius

section Scattered

open Polynomial

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

omit [Finite E] in
/-- The first Frobenius fixes exactly the embedded base field. -/
private theorem frob_one_fixed_iff (z : E) :
    frob F E 1 z = z ↔ z ∈ Set.range (algebraMap F E) := by
  classical
  let p : E[X] := Polynomial.X ^ Fintype.card F - Polynomial.X
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero E Fintype.one_lt_card
  have hroot (x : E) : x ∈ p.roots ↔ frob F E 1 x = x := by
    simp [p, Polynomial.mem_roots hp, Polynomial.IsRoot, sub_eq_zero]
  have himage : (Finset.univ.image (algebraMap F E)) ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((hroot _).mpr ((frob F E 1).commutes c))
  have hcard : p.roots.toFinset.card ≤ (Finset.univ.image (algebraMap F E)).card := by
    rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans_eq
      (FiniteField.X_pow_card_sub_X_natDegree_eq E Fintype.one_lt_card))
  constructor
  · intro h
    have hx : z ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((hroot z).mpr h)
    rw [← Finset.eq_of_subset_of_card_le himage hcard] at hx
    simpa using hx
  · rintro ⟨c, rfl⟩
    exact (frob F E 1).commutes c

/-- The norm obstruction for the difference graph. The explicit hypothesis
excludes characteristic two. -/
private theorem difference_scattered (hdeg : Module.finrank F E = 5) (hodd : (2 : F) ≠ 0)
    {z x : E} (hx : x ≠ 0)
    (h : difference F E (z * x) = z * difference F E x) :
    z ∈ Set.range (algebraMap F E) := by
  let : Fintype E := Fintype.ofFinite E
  let C := frob F E 1 z - z
  let D := frob F E 4 z - z
  let N := Algebra.norm F (S := E)
  have hinv (a : E) : N (frob F E 1 a) = N a := by
    rw [frob_apply, pow_one, map_pow, FiniteField.pow_card]
  have hneg : N (-1) = -1 := by
    change Algebra.norm F (-1 : E) = -1
    rw [show (-1 : E) = algebraMap F E (-1) by simp, Algebra.norm_algebraMap, hdeg]
    exact Odd.neg_one_pow (by decide : Odd 5)
  have hDC : frob F E 1 D = -C := by
    simp only [D, C, map_sub, frob_comp_apply]
    rw [frob_five F E hdeg]
    ring
  have hNneg : N D = -N C := by
    rw [← hinv D, hDC, ← neg_one_mul, map_mul, hneg, neg_one_mul]
  have hprod : C * frob F E 1 x = D * frob F E 4 x := by
    simp only [difference_apply, map_mul] at h
    dsimp [C, D]
    linear_combination h
  have hNeq : N C = N D := by
    have hn := congrArg N hprod
    simp only [map_mul, frob_apply, map_pow, FiniteField.pow_card_pow] at hn
    exact mul_right_cancel₀ (Algebra.norm_ne_zero_iff.mpr hx) hn
  have hNC : N C = 0 := by
    have hz : (2 : F) * N C = 0 := by linear_combination hNeq + hNneg
    exact (mul_eq_zero.mp hz).resolve_left hodd
  exact (frob_one_fixed_iff F E z).mp (sub_eq_zero.mp (Algebra.norm_eq_zero_iff.mp hNC))

end Scattered

section Saturation

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

abbrev Ambient (E : Type*) := (E × E) × (E × E)

private noncomputable def systemMap (f : E →ₗ[F] E) :
    E × (F × F) →ₗ[F] Ambient E :=
  (LinearMap.id.prod f).prodMap
    ((Algebra.linearMap F E).prodMap (Algebra.linearMap F E))

noncomputable def system (f : E →ₗ[F] E) : Submodule F (Ambient E) :=
  LinearMap.range (systemMap F E f)

omit [Fintype F] [Finite E] in
private theorem systemMap_apply (f : E →ₗ[F] E) (x : E) (a b : F) :
    systemMap F E f (x, a, b) = ((x, f x), algebraMap F E a, algebraMap F E b) := rfl

omit [Fintype F] [Finite E] in
private theorem systemMap_injective (f : E →ₗ[F] E) : Function.Injective (systemMap F E f) := by
  rintro ⟨x, a, b⟩ ⟨y, c, d⟩ h
  exact Prod.ext (congrArg (fun v : Ambient E => v.1.1) h)
    (Prod.ext ((algebraMap F E).injective (congrArg (fun v : Ambient E => v.2.1) h))
      ((algebraMap F E).injective (congrArg (fun v : Ambient E => v.2.2) h)))

omit [Fintype F] in
private theorem system_finrank (f : E →ₗ[F] E) (hdeg : Module.finrank F E = 5) :
    Module.finrank F (system F E f) = 7 := by
  rw [system, LinearMap.finrank_range_of_inj (systemMap_injective F E f), Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self, hdeg]

def CoversTwo (U : Submodule F (Ambient E)) : Prop :=
  ∀ z : Ambient E, ∃ u ∈ U, ∃ v ∈ U, ∃ l m : E, l • u + m • v = z

def CoversOne (U : Submodule F (Ambient E)) : Prop :=
  ∀ z : Ambient E, ∃ u ∈ U, ∃ l : E, l • u = z

omit [Fintype F] in
/-- Two scalar copies of a scattered graph give a decomposition of every
element of the ambient plane. -/
private theorem complementary_graph_copies (f : E →ₗ[F] E)
    (hf : ∀ {t x : E}, x ≠ 0 → f (t * x) = t * f x →
      t ∈ Set.range (algebraMap F E))
    (l m : E) (hl : l ≠ 0) (hr : m / l ∉ Set.range (algebraMap F E)) :
    ∀ z : E × E, ∃ x y : E, l • (x, f x) + m • (y, f y) = z := by
  let g : E →ₗ[F] E × E := LinearMap.id.prod f
  let T : E × E →ₗ[F] E × E := (l • g).coprod (m • g)
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    rintro ⟨x, y⟩ h
    have hx : l * x + m * y = 0 :=
      congrArg Prod.fst (LinearMap.mem_ker.mp h)
    have hy : l * f x + m * f y = 0 :=
      congrArg Prod.snd (LinearMap.mem_ker.mp h)
    have hsolve (a b : E) (hab : l * a + m * b = 0) :
        a = -(m / l) * b := by
      apply mul_left_cancel₀ hl
      calc
        l * a = -(m * b) := eq_neg_of_add_eq_zero_left hab
        _ = l * (-(m / l) * b) := by field_simp
    have hy₀ : y = 0 := by
      by_contra hny
      apply hr
      apply hf hny
      have hxf := congrArg f (hsolve x y hx)
      rw [hsolve (f x) (f y) hy] at hxf
      simp only [neg_mul, map_neg] at hxf
      exact neg_injective hxf.symm
    have hx₀ : x = 0 := by simp [hsolve x y hx, hy₀]
    simpa using (Prod.ext hx₀ hy₀ : (x, y) = 0)
  intro z
  obtain ⟨⟨x, y⟩, h⟩ := Finite.surjective_of_injective hinj z
  exact ⟨x, y, h⟩

omit [Fintype F] in
/-- A degree-five extension contains a scalar outside the base field. -/
private theorem exists_outside_base (hdeg : Module.finrank F E = 5) :
    ∃ t : E, t ∉ Set.range (algebraMap F E) := by
  let : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  classical
  by_contra! h
  have hle := Fintype.card_le_of_surjective (algebraMap F E) h
  rw [Module.card_eq_pow_finrank (K := F) (V := E), hdeg] at hle
  exact (not_le_of_gt (by
    have := Nat.pow_lt_pow_right (Fintype.one_lt_card (α := F)) (show 1 < 5 by decide)
    simpa using this)) hle

omit [Fintype F] [Finite E] in
private theorem exists_scalar_pair (t : E) (ht : t ∉ Set.range (algebraMap F E))
    (A B : E) :
    ∃ l m : E, l ≠ 0 ∧ m / l ∉ Set.range (algebraMap F E) ∧
      ∃ a b c d : F, l * algebraMap F E a + m * algebraMap F E c = A ∧
        l * algebraMap F E b + m * algebraMap F E d = B := by
  classical
  by_cases hA : A = 0
  · by_cases hB : B = 0
    · exact ⟨1, t, one_ne_zero, by simpa using ht, 0, 0, 0, 0, by simp [hA], by simp [hB]⟩
    · refine ⟨B, t * B, hB, ?_, 0, 1, 0, 0, by simp [hA], by simp⟩
      rwa [mul_div_cancel_right₀ _ hB]
  · by_cases hB : B / A ∈ Set.range (algebraMap F E)
    · obtain ⟨b, hb⟩ := hB
      refine ⟨A, t * A, hA, ?_, 1, b, 0, 0, by simp, ?_⟩
      · rwa [mul_div_cancel_right₀ _ hA]
      · simp [hb, mul_div_cancel₀ _ hA]
    · exact ⟨A, B, hA, hB, 1, 0, 0, 1, by simp, by simp⟩

omit [Fintype F] in
private theorem system_covers_two (f : E →ₗ[F] E)
    (hf : ∀ {t x : E}, x ≠ 0 → f (t * x) = t * f x →
      t ∈ Set.range (algebraMap F E))
    (hdeg : Module.finrank F E = 5) :
    CoversTwo F E (system F E f) := by
  obtain ⟨t, ht⟩ := exists_outside_base F E hdeg
  rintro ⟨z, A, B⟩
  obtain ⟨l, m, hl, hr, a, b, c, d, hA, hB⟩ := exists_scalar_pair F E t ht A B
  obtain ⟨x, y, hxy⟩ := complementary_graph_copies F E f hf l m hl hr z
  refine ⟨_, ⟨(x, a, b), rfl⟩, _, ⟨(y, c, d), rfl⟩, l, m, ?_⟩
  rw [systemMap_apply, systemMap_apply]
  exact Prod.ext hxy (Prod.ext hA hB)

omit [Fintype F] in
private theorem system_not_covers_one (f : E →ₗ[F] E)
    (hdeg : Module.finrank F E = 5) :
    ¬ CoversOne F E (system F E f) := by
  obtain ⟨t, ht⟩ := exists_outside_base F E hdeg
  intro h
  obtain ⟨_, ⟨⟨x, a, b⟩, rfl⟩, l, hl⟩ := h (0, 1, t)
  have ha : l * algebraMap F E a = 1 := congrArg (fun v : Ambient E => v.2.1) hl
  have hb : l * algebraMap F E b = t := congrArg (fun v : Ambient E => v.2.2) hl
  have ha₀ : algebraMap F E a ≠ 0 := by
    intro hz
    simp [hz] at ha
  apply ht
  refine ⟨b / a, ?_⟩
  rw [map_div₀, div_eq_iff ha₀, ← hb]
  calc
    _ = 1 * algebraMap F E b := by simp
    _ = _ := by rw [← ha]; ring

private theorem difference_exact_saturation (hdeg : Module.finrank F E = 5)
    (hodd : (2 : F) ≠ 0) :
    Module.finrank F (system F E (difference F E)) = 7 ∧
      CoversTwo F E (system F E (difference F E)) ∧
      ¬ CoversOne F E (system F E (difference F E)) :=
  ⟨system_finrank F E _ hdeg,
    system_covers_two F E _ (difference_scattered F E hdeg hodd) hdeg,
    system_not_covers_one F E _ hdeg⟩

end Saturation

section Minimality

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

omit [Fintype F] [Finite E] in
private theorem independent_scalar_sums (l m : E) (hl : l ≠ 0)
    (hm : m / l ∉ Set.range (algebraMap F E)) (a b c d : F)
    (h : algebraMap F E a * l + algebraMap F E b * m =
      algebraMap F E c * l + algebraMap F E d * m) : a = c ∧ b = d := by
  have hdiff : algebraMap F E (b - d) * m = algebraMap F E (c - a) * l := by
    simp only [map_sub]
    linear_combination h
  have hbd : b = d := by
    by_contra hn
    have hn' : algebraMap F E (b - d) ≠ 0 := fun hz =>
      hn (sub_eq_zero.mp ((algebraMap F E).injective (by simpa using hz)))
    apply hm
    refine ⟨(c - a) / (b - d), ?_⟩
    rw [map_div₀, div_eq_div_iff hn' hl, mul_comm (m : E)]
    exact hdiff.symm
  subst d
  exact ⟨(algebraMap F E).injective (mul_right_cancel₀ hl (add_right_cancel h)), rfl⟩

omit [Fintype F] in
private theorem independent_cover (U : Submodule F (Ambient E)) (hc : CoversTwo F E U)
    (hdeg : Module.finrank F E = 5) (z : Ambient E) :
    ∃ (l m : E) (u v : U), l ≠ 0 ∧ m / l ∉ Set.range (algebraMap F E) ∧
      l • (u : Ambient E) + m • (v : Ambient E) = z := by
  obtain ⟨t, ht⟩ := exists_outside_base F E hdeg
  obtain ⟨u, hu, v, hv, l, m, hz⟩ := hc z
  obtain ⟨L, M, hL, hM, a, b, c, d, ha, hb⟩ := exists_scalar_pair F E t ht l m
  refine ⟨L, M, a • (⟨u, hu⟩ : U) + b • (⟨v, hv⟩ : U),
    c • (⟨u, hu⟩ : U) + d • (⟨v, hv⟩ : U), hL, hM, ?_⟩
  change L • (a • u + b • v) + M • (c • u + d • v) = z
  rw [← hz, ← ha, ← hb]
  rw [← IsScalarTower.algebraMap_smul E a u, ← IsScalarTower.algebraMap_smul E b v,
    ← IsScalarTower.algebraMap_smul E c u, ← IsScalarTower.algebraMap_smul E d v]
  simp only [smul_add, smul_smul, add_smul]
  abel

/-- Each covered vector supplies at least (q(q-1)^2) distinct ordered
representations, by independently rescaling the two scalars and shearing one
by a base-field multiple of the other. -/
private theorem cardinal_cover_bound (U : Submodule F (Ambient E)) (hc : CoversTwo F E U)
    (hdeg : Module.finrank F E = 5) :
    Fintype.card F ^ 20 * (Fintype.card F - 1) ^ 2 * Fintype.card F ≤
      Fintype.card F ^ (10 + 2 * Module.finrank F U) := by
  let : Fintype E := Fintype.ofFinite E
  classical
  choose l m u v hl hm huv using independent_cover F E U hc hdeg
  let encode (input : Ambient E × (Fˣ × Fˣ × F)) : (E × E) × (U × U) :=
    let (z, a, b, t) := input
    ((algebraMap F E a * l z, algebraMap F E b * (m z + algebraMap F E t * l z)),
      (↑a⁻¹ : F) • (u z - t • v z), (↑b⁻¹ : F) • v z)
  let decode (p : (E × E) × (U × U)) : Ambient E :=
    p.1.1 • (p.2.1 : Ambient E) + p.1.2 • (p.2.2 : Ambient E)
  have hcancel (a : Fˣ) (k : E) (w : Ambient E) :
      (algebraMap F E a * k) • ((↑a⁻¹ : F) • w) = k • w := by
    rw [← IsScalarTower.algebraMap_smul E (↑a⁻¹ : F) w, smul_smul]
    have he : algebraMap F E (↑a : F) * k * algebraMap F E (↑a⁻¹ : F) = k := by
      rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
    rw [he]
  have hdecode (z : Ambient E) (a b : Fˣ) (t : F) : decode (encode (z, a, b, t)) = z := by
    change (algebraMap F E a * l z) • ((↑a⁻¹ : F) • ((u z : Ambient E) - t • (v z : Ambient E))) +
      (algebraMap F E b * (m z + algebraMap F E t * l z)) • ((↑b⁻¹ : F) • (v z : Ambient E)) = z
    rw [hcancel, hcancel]
    conv_rhs => rw [← huv z]
    rw [← IsScalarTower.algebraMap_smul E t (v z : Ambient E)]
    simp only [smul_sub, add_smul, smul_smul, mul_comm]
    abel
  have hinj : Function.Injective encode := by
    rintro ⟨z, a, b, t⟩ ⟨z', a', b', t'⟩ h
    have hz : z = z' := by
      have he := congrArg decode h
      rwa [hdecode, hdecode] at he
    subst z'
    have ha : a = a' := Units.ext ((algebraMap F E).injective
      (mul_right_cancel₀ (hl z) (congrArg (fun p : (E × E) × (U × U) => p.1.1) h)))
    have hbc : algebraMap F E b * (m z + algebraMap F E t * l z) =
        algebraMap F E b' * (m z + algebraMap F E t' * l z) :=
      congrArg (fun p : (E × E) × (U × U) => p.1.2) h
    obtain ⟨hbt, hb⟩ := independent_scalar_sums F E (l z) (m z) (hl z) (hm z)
      ((b : F) * t) (b : F) ((b' : F) * t') (b' : F) (by
        simp only [map_mul]
        linear_combination hbc)
    have hb' : b = b' := Units.ext hb
    have ht : t = t' := mul_left_cancel₀ b.ne_zero (by simpa only [← hb] using hbt)
    rw [ha, hb', ht]
  let := Fintype.ofFinite U
  have hcard := Fintype.card_le_of_injective encode hinj
  simp only [Fintype.card_prod, Fintype.card_units,
    Module.card_eq_pow_finrank (K := F) (V := E), hdeg,
    Module.card_eq_pow_finrank (K := F) (V := U)] at hcard
  calc
    _ = (Fintype.card F ^ 5 * Fintype.card F ^ 5) *
        (Fintype.card F ^ 5 * Fintype.card F ^ 5) *
        ((Fintype.card F - 1) * ((Fintype.card F - 1) * Fintype.card F)) := by ring
    _ ≤ _ := hcard.trans_eq (by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega)

private theorem minimal_dimension_of_cover (U : Submodule F (Ambient E)) (hc : CoversTwo F E U)
    (hdeg : Module.finrank F E = 5) (hq : 3 ≤ Fintype.card F) :
    7 ≤ Module.finrank F U := by
  let q := Fintype.card F
  have h := cardinal_cover_bound F E U hc hdeg
  change q ^ 20 * (q - 1) ^ 2 * q ≤ q ^ (10 + 2 * Module.finrank F U) at h
  change 3 ≤ q at hq
  by_contra! hn
  have hle : q ^ (10 + 2 * Module.finrank F U) ≤ q ^ 22 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsmall : q < (q - 1) ^ 2 := by
    have he : q - 1 + 1 = q := by omega
    have hl : 2 ≤ q - 1 := by omega
    nlinarith
  have hq0 : 0 < q := by omega
  have hh : q ^ 22 < q ^ 20 * (q - 1) ^ 2 * q := by
    rw [show (22 : ℕ) = 20 + 1 + 1 from rfl, pow_add q (20 + 1), pow_add q 20]
    simp only [pow_one]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsmall
      (Nat.pow_pos hq0)) hq0
  exact hh.not_ge (h.trans hle)

end Minimality

section Projective

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

omit [Fintype F] [Finite E] in
private theorem mem_system_iff (f : E →ₗ[F] E) (v : Ambient E) :
    v ∈ system F E f ↔ v.1.2 = f v.1.1 ∧
      v.2.1 ∈ Set.range (algebraMap F E) ∧ v.2.2 ∈ Set.range (algebraMap F E) := by
  rcases v with ⟨⟨x, y⟩, a, b⟩
  constructor
  · rintro ⟨⟨u, c, d⟩, h⟩
    change ((u, f u), algebraMap F E c, algebraMap F E d) = ((x, y), a, b) at h
    rcases Prod.mk.inj h with ⟨h₁, h₂⟩
    rcases Prod.mk.inj h₁ with ⟨rfl, rfl⟩
    exact ⟨rfl, ⟨c, congrArg Prod.fst h₂⟩, ⟨d, congrArg Prod.snd h₂⟩⟩
  · change y = f x ∧ _ ∧ _ → _
    rintro ⟨rfl, ⟨c, rfl⟩, ⟨d, rfl⟩⟩
    exact ⟨(x, c, d), rfl⟩

private def IsScatteredGraph (f : E →ₗ[F] E) : Prop :=
  ∀ {t x : E}, x ≠ 0 → f (t * x) = t * f x → t ∈ Set.range (algebraMap F E)

private theorem moore_scattered (hdeg : Module.finrank F E = 5) (s : Fin 4) :
    IsScatteredGraph F E (frob F E (s.val + 1)).toLinearMap := by
  intro t x hx h
  change frob F E (s.val + 1) (t * x) = t * frob F E (s.val + 1) x at h
  rw [map_mul] at h
  have ht : frob F E (s.val + 1) t = t :=
    mul_right_cancel₀
      (fun hz => hx ((frob F E (s.val + 1)).injective (hz.trans (map_zero _).symm))) h
  apply (frob_one_fixed_iff F E t).mp
  have repeatFixed (n k : ℕ) (h : frob F E n t = t) : frob F E (k * n) t = t := by
    induction k with
    | zero => simp [frob_apply]
    | succ k ih => rw [Nat.succ_mul, ← frob_comp_apply, h, ih]
  have cycle (n : ℕ) : frob F E (n + 5) t = frob F E n t := by
    rw [← frob_comp_apply, frob_five F E hdeg]
  fin_cases s
  · exact ht
  · rw [← cycle 1]
    exact repeatFixed 2 3 ht
  · rw [← cycle 1]
    exact repeatFixed 3 2 ht
  · rw [← cycle 1, ← cycle 6, ← cycle 11]
    exact repeatFixed 4 4 ht

omit [Fintype F] [Finite E] in
private theorem graph_line_finrank_le_one (f : E →ₗ[F] E) (hf : IsScatteredGraph F E f)
    (T : Submodule E (E × E)) (hT : Module.finrank E T ≤ 1) :
    Module.finrank F ((T.restrictScalars F).comap (LinearMap.id.prod f)) ≤ 1 := by
  classical
  let P := (T.restrictScalars F).comap (LinearMap.id.prod f)
  by_cases hP : P = ⊥
  · change Module.finrank F P ≤ 1
    rw [hP, finrank_bot]
    exact Nat.zero_le _
  · obtain ⟨x, hxP, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    have hxT : (x, f x) ∈ T := hxP
    have hxg : (x, f x) ≠ 0 := fun h => hx₀ (congrArg Prod.fst h)
    have heq : E ∙ (x, f x) = T := Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxT))
      (by simpa [finrank_span_singleton hxg] using hT)
    have hle : P ≤ F ∙ x := by
      intro y hy
      have hyT : (y, f y) ∈ T := hy
      rw [← heq] at hyT
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hyT
      have htx : t * x = y := congrArg Prod.fst ht
      have htf : t * f x = f y := congrArg Prod.snd ht
      obtain ⟨a, ha⟩ := hf hx₀ (by rw [htx, htf])
      exact Submodule.mem_span_singleton.mpr ⟨a, by simpa [Algebra.smul_def, ha] using htx⟩
    exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hx₀)

/-- The first-coordinate plane in the four-dimensional ambient space. -/
private def firstPlane : Submodule E (Ambient E) :=
  LinearMap.range (LinearMap.inl E (E × E) (E × E))

omit [Finite E] in
private theorem mem_firstPlane (v : Ambient E) : v ∈ firstPlane E ↔ v.2 = 0 := by
  rcases v with ⟨x, y⟩
  constructor
  · rintro ⟨z, h⟩
    exact (congrArg Prod.snd h).symm
  · rintro rfl
    exact ⟨x, rfl⟩

omit [Fintype F] in
private theorem off_plane_intersection_finrank_le_three
    (g : E →ₗ[F] E) (hg : IsScatteredGraph F E g)
    (T : Submodule E (Ambient E)) (hT : Module.finrank E T = 2)
    (hne : T ≠ firstPlane E) :
    Module.finrank F (system F E g ⊓ T.restrictScalars F : Submodule F (Ambient E)) ≤ 3 := by
  let inc := LinearMap.inl E (E × E) (E × E)
  let S := T.comap inc
  have hplane : Module.finrank E (E × E) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hS : Module.finrank E S ≤ 1 := by
    have hmap : Submodule.map inc S ≤ T := Submodule.map_comap_le _ _
    have hi : Function.Injective inc := fun _ _ h => congrArg Prod.fst h
    have heq : Module.finrank E (Submodule.map inc S) = Module.finrank E S :=
      (S.equivMapOfInjective inc hi).finrank_eq.symm
    have hb := Submodule.finrank_mono hmap
    rw [heq, hT] at hb
    by_contra! hgt
    have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have hle : firstPlane E ≤ T := by simpa [htop, firstPlane, inc] using hmap
    have hdim : Module.finrank E (firstPlane E) = 2 := by
      exact (LinearMap.finrank_range_of_inj hi).trans hplane
    exact hne (Submodule.eq_of_le_of_finrank_le hle (by rw [hT, hdim])).symm
  let Q : Submodule F (Ambient E) := system F E g ⊓ T.restrictScalars F
  let e := LinearEquiv.ofInjective (systemMap F E g) (systemMap_injective F E g)
  let extract : Q →ₗ[F] E × (F × F) :=
    e.symm.toLinearMap.comp (Submodule.inclusion (inf_le_left : Q ≤ system F E g))
  have hread (w : Q) : systemMap F E g (extract w) = w.1 :=
    congrArg Subtype.val (e.apply_symm_apply
      (Submodule.inclusion (inf_le_left : Q ≤ system F E g) w))
  let v : Q →ₗ[F] F × F := (LinearMap.snd F E (F × F)).comp extract
  let P := (S.restrictScalars F).comap (LinearMap.id.prod g)
  have hP : Module.finrank F P ≤ 1 := graph_line_finrank_le_one F E g hg S hS
  have hkernel (w : v.ker) : (((extract w.1).1), g (extract w.1).1) ∈ S := by
    have hv : (extract w.1).2 = 0 := LinearMap.mem_ker.mp w.2
    rcases h : extract w.1 with ⟨x, a, b⟩
    rw [h] at hv
    have ha : a = 0 := congrArg Prod.fst hv
    have hb : b = 0 := congrArg Prod.snd hv
    have hr := hread w.1
    rw [h, ha, hb, systemMap_apply, map_zero] at hr
    have hwT : w.1.1 ∈ T := w.1.2.2
    rw [← hr] at hwT
    exact hwT
  let kerToGraph : v.ker →ₗ[F] P :=
    (((LinearMap.fst F E (F × F)).comp extract).comp v.ker.subtype).codRestrict P hkernel
  have hkerinj : Function.Injective kerToGraph := by
    intro w w' h
    have hp : (extract w.1).1 = (extract w'.1).1 := congrArg Subtype.val h
    have hw : (extract w.1).2 = 0 := LinearMap.mem_ker.mp w.2
    have hw' : (extract w'.1).2 = 0 := LinearMap.mem_ker.mp w'.2
    have he := congrArg (systemMap F E g) (Prod.ext hp (hw.trans hw'.symm))
    rw [hread, hread] at he
    exact Subtype.ext (Subtype.ext he)
  have hk := (LinearMap.finrank_le_finrank_of_injective hkerinj).trans hP
  have hr : Module.finrank F v.range ≤ 2 := by
    simpa [Module.finrank_prod, Module.finrank_self] using v.range.finrank_le
  have hd := v.finrank_range_add_finrank_ker
  change Module.finrank F Q ≤ 3
  omega

/-- Every represented nonzero vector goes to a ray represented in the target. -/
private def MapsRaysInto (f g : E →ₗ[F] E) (T : Ambient E → Ambient E) : Prop :=
  ∀ v ∈ system F E f, v ≠ 0 → ∃ w ∈ system F E g, ∃ r : Eˣ, r • w = T v

omit [Fintype F] [Finite E] in
private theorem graphVector_mem (f : E →ₗ[F] E) (x : E) :
    ((x, f x), 0) ∈ system F E f :=
  (mem_system_iff F E f _).mpr ⟨rfl, ⟨0, map_zero _⟩, ⟨0, map_zero _⟩⟩

omit [Fintype F] in
private theorem maps_rays_preserves_plane (f g : E →ₗ[F] E)
    (hf : IsScatteredGraph F E f) (hg : IsScatteredGraph F E g)
    (hdeg : Module.finrank F E = 5)
    (T : Ambient E ≃ₗ[E] Ambient E) (hm : MapsRaysInto F E f g T) :
    (firstPlane E).map T.toLinearMap = firstPlane E := by
  let : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  let : Fintype F := Fintype.ofFinite F
  classical
  let L := (firstPlane E).map T.toLinearMap
  by_contra hne
  have hL : Module.finrank E L = 2 := by
    rw [← ((firstPlane E).equivMapOfInjective T.toLinearMap T.injective).finrank_eq]
    unfold firstPlane
    rw [LinearMap.finrank_range_of_inj (fun _ _ h => congrArg Prod.fst h),
      Module.finrank_prod, Module.finrank_self]
  let Q : Submodule F (Ambient E) := system F E g ⊓ L.restrictScalars F
  have hQ := off_plane_intersection_finrank_le_three F E g hg L hL hne
  let repr := (Module.finBasisOfFinrankEq F E hdeg).equivFun
  let x (i : Fin 4 → F) : E := repr.symm (Fin.cons 1 i)
  have hcoord (i : Fin 4 → F) : repr (x i) 0 = 1 := by simp [x]
  have hx (i : Fin 4 → F) : x i ≠ 0 := by
    intro hz
    simpa [hz] using hcoord i
  let vec (i : Fin 4 → F) : Ambient E := ((x i, f (x i)), 0)
  have hvec (i : Fin 4 → F) : vec i ≠ 0 := fun hz => hx i (congrArg (fun v : Ambient E => v.1.1) hz)
  choose w hw r hr using fun i => hm (vec i) (graphVector_mem F E f (x i)) (hvec i)
  have hwL (i : Fin 4 → F) : w i ∈ L := by
    have hv : T (vec i) ∈ L := ⟨vec i, (mem_firstPlane E _).mpr rfl, rfl⟩
    rw [← hr i] at hv
    have hinv := L.smul_mem (↑((r i)⁻¹) : E) hv
    simpa [Units.smul_def, smul_smul] using hinv
  let pick (i : Fin 4 → F) : Q := ⟨w i, hw i, hwL i⟩
  have hpick : Function.Injective pick := by
    intro i j hij
    have hw' : w i = w j := congrArg Subtype.val hij
    let t : E := (↑(r i / r j) : E)
    have hv : vec i = t • vec j := by
      apply T.injective
      rw [map_smul, ← hr i, ← hr j, hw']
      simp [t, Units.smul_def, smul_smul, div_eq_mul_inv]
    have hfirst : x i = t * x j := congrArg (fun v : Ambient E => v.1.1) hv
    have hsecond : f (x i) = t * f (x j) := congrArg (fun v : Ambient E => v.1.2) hv
    obtain ⟨c, hc⟩ := hf (hx j) (by rw [← hfirst, hsecond])
    have hsmul : x i = c • x j := by simpa [Algebra.smul_def, hc] using hfirst
    have hc' := congrArg (fun z => repr z 0) hsmul
    have hc1 : c = 1 := by simpa [map_smul, hcoord, eq_comm] using hc'
    have hxi : x i = x j := by simpa [hc1] using hsmul
    funext k
    simpa [x] using congrArg (fun z : E => repr z k.succ) hxi
  let := Fintype.ofFinite Q
  have hbound := Fintype.card_le_of_injective pick hpick
  rw [Fintype.card_fun, Fintype.card_fin,
    Module.card_eq_pow_finrank (K := F) (V := Q)] at hbound
  change Module.finrank F Q ≤ 3 at hQ
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right Fintype.one_lt_card (by omega))) hbound

omit [Fintype F] [Finite E] in
/-- A projective map preserving the first plane induces an injective graph
block. A single affine fiber supplies a common normalization. -/
private theorem graph_block_of_maps_rays (f g : E →ₗ[F] E)
    (T : Ambient E ≃ₗ[E] Ambient E) (hm : MapsRaysInto F E f g T)
    (hplane : (firstPlane E).map T.toLinearMap = firstPlane E) :
    ∃ A : (E × E) →ₗ[E] (E × E), Function.Injective A ∧
      ∀ x : E, (A (x, f x)).2 = g (A (x, f x)).1 := by
  have hfirst (z : E × E) : (T (z, 0)).2 = 0 := by
    apply (mem_firstPlane E _).mp
    rw [← hplane]
    exact ⟨(z, 0), (mem_firstPlane E _).mpr rfl, rfl⟩
  let v (x : E) : Ambient E := ((x, f x), 1)
  have hv (x : E) : v x ∈ system F E f := by
    refine (mem_system_iff F E f _).mpr ⟨rfl, ⟨1, map_one _⟩, ⟨1, map_one _⟩⟩
  have hnv (x : E) : v x ≠ 0 := fun h => one_ne_zero (congrArg (fun z : Ambient E => z.2.1) h)
  obtain ⟨w, hw, r, hr⟩ := hm (v 0) (hv 0) (hnv 0)
  have hw₂ : w.2 ≠ 0 := by
    intro hz
    have hmem : T (v 0) ∈ firstPlane E := by
      rw [← hr]
      exact (firstPlane E).smul_mem _ ((mem_firstPlane E _).mpr hz)
    rw [← hplane] at hmem
    obtain ⟨u, hu, heq⟩ := hmem
    have he : u = v 0 := T.injective heq
    rw [he] at hu
    exact one_ne_zero (congrArg Prod.fst ((mem_firstPlane E _).mp hu))
  let A : (E × E) →ₗ[E] (E × E) :=
    (↑r⁻¹ : E) • ((LinearMap.fst E (E × E) (E × E)).comp
      (T.toLinearMap.comp (LinearMap.inl E (E × E) (E × E))))
  have hform (z : E × E) : A z = (↑r⁻¹ : E) • (T (z, 0)).1 := rfl
  refine ⟨A, ?_, ?_⟩
  · intro z z' h
    have h' : T (z, 0) = T (z', 0) := by
      apply Prod.ext
      · rw [hform, hform] at h
        have hc := congrArg (fun k : E × E => (↑r : E) • k) h
        simpa [smul_smul] using hc
      · rw [hfirst, hfirst]
    exact congrArg Prod.fst (T.injective h')
  · intro x
    obtain ⟨w', hw', r', hr'⟩ := hm (v x) (hv x) (hnv x)
    have hsum : v x = ((x, f x), (0 : E × E)) + v 0 := by simp [v]
    have htail : (T (v x)).2 = (T (v 0)).2 := by
      rw [hsum, map_add]
      change (T ((x, f x), 0)).2 + (T (v 0)).2 = (T (v 0)).2
      rw [hfirst, zero_add]
    let k : E := ↑(r⁻¹ * r' : Eˣ)
    have hnorm : (↑r⁻¹ : E) • T (v x) = k • w' := by
      rw [← hr']
      simp [k, Units.smul_def, smul_smul]
    have hzero : (↑r⁻¹ : E) • T (v 0) = w := by
      rw [← hr]
      simp [Units.smul_def, smul_smul]
    have htail' : (k • w').2 = w.2 := by
      rw [← hnorm, ← hzero]
      change (↑r⁻¹ : E) • (T (v x)).2 = (↑r⁻¹ : E) • (T (v 0)).2
      rw [htail]
    have hbase : k ∈ Set.range (algebraMap F E) := by
      rcases (mem_system_iff F E g _).mp hw with ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩
      rcases (mem_system_iff F E g _).mp hw' with ⟨_, ⟨c, hc⟩, ⟨d, hd⟩⟩
      by_cases hca : w.2.1 = 0
      · have hcb : w.2.2 ≠ 0 := fun hz => hw₂ (Prod.ext hca hz)
        have he : k * w'.2.2 = w.2.2 := congrArg Prod.snd htail'
        have hdn : w'.2.2 ≠ 0 := fun hz => hcb (by simpa [hz] using he.symm)
        exact ⟨b / d, by rw [map_div₀, hb, hd, ← he, mul_div_cancel_right₀ _ hdn]⟩
      · have he : k * w'.2.1 = w.2.1 := congrArg Prod.fst htail'
        have hcn : w'.2.1 ≠ 0 := fun hz => hca (by simpa [hz] using he.symm)
        exact ⟨a / c, by rw [map_div₀, ha, hc, ← he, mul_div_cancel_right₀ _ hcn]⟩
    have hspan : (↑r⁻¹ : E) • T ((x, f x), 0) ∈ system F E g := by
      obtain ⟨b, hb⟩ := hbase
      have hmem : k • w' ∈ system F E g := by
        rw [← hb, IsScalarTower.algebraMap_smul E b w']
        exact (system F E g).smul_mem b hw'
      have hd := (system F E g).sub_mem hmem hw
      rw [← hnorm, ← hzero, ← smul_sub, ← map_sub, hsum, add_sub_cancel_right] at hd
      exact hd
    exact ((mem_system_iff F E g _).mp hspan).1

private theorem no_linear_map_of_rays_to_moore (hdeg : Module.finrank F E = 5)
    (hodd : (2 : F) ≠ 0) (s : Fin 4) (T : Ambient E ≃ₗ[E] Ambient E) :
    ¬ MapsRaysInto F E (difference F E) (frob F E (s.val + 1)).toLinearMap T := by
  intro hm
  have hp := maps_rays_preserves_plane F E _ _ (difference_scattered F E hdeg hodd)
    (moore_scattered F E hdeg s) hdeg T hm
  obtain ⟨A, hi, h⟩ := graph_block_of_maps_rays F E _ _ T hm hp
  let a := (A (1, 0)).1
  let b := (A (0, 1)).1
  let c := (A (1, 0)).2
  let d := (A (0, 1)).2
  have hformula (x y : E) : A (x, y) = (a * x + b * y, c * x + d * y) := by
    have decomp : (x, y) = x • ((1, 0) : E × E) + y • ((0, 1) : E × E) := by simp
    nth_rw 1 [decomp]
    rw [map_add, map_smul, map_smul]
    exact Prod.ext (by change x * a + y * b = _; ring)
      (by change x * c + y * d = _; ring)
  have hb := moore_graph_block_second_column_zero F E hdeg s a b c d (fun x => by
    have hx := h x
    rw [hformula] at hx
    exact hx)
  have hz : A (0, 1) = A 0 := by
    rw [map_zero]
    exact Prod.ext hb.1 hb.2
  exact one_ne_zero (congrArg Prod.snd (hi hz))

open scoped LinearAlgebra.Projectivization

local instance ringInv (σ : E ≃+* E) :
    RingHomInvPair (σ : E →+* E) (σ.symm : E →+* E) :=
  RingHomInvPair.of_ringEquiv σ

/-- The projective point set of the nonzero vectors of a base-field subspace. -/
def projectivePoints (U : Submodule F (Ambient E)) : Set (ℙ E (Ambient E)) :=
  {p | ∃ v ∈ U, ∃ hv : v ≠ 0, Projectivization.mk E v hv = p}

private def twist (σ : E ≃+* E) : Ambient E ≃ₛₗ[(σ : E →+* E)] Ambient E where
  toFun v := ((σ v.1.1, σ v.1.2), σ v.2.1, σ v.2.2)
  invFun v := ((σ.symm v.1.1, σ.symm v.1.2), σ.symm v.2.1, σ.symm v.2.2)
  left_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp
  right_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp
  map_add' := by rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩; simp
  map_smul' := by rintro k ⟨⟨a, b⟩, c, d⟩; simp [smul_eq_mul]

omit [Finite E] in
private theorem twist_mem_difference (σ : E ≃+* E) (v : Ambient E)
    (hv : v ∈ system F E (difference F E)) :
    twist E σ v ∈ system F E (difference F E) := by
  obtain ⟨hf, ha, hb⟩ := (mem_system_iff F E _ _).mp hv
  have base (z : E) (hz : z ∈ Set.range (algebraMap F E)) :
      σ z ∈ Set.range (algebraMap F E) := by
    have h := congrArg σ ((frob_one_fixed_iff F E z).mpr hz)
    apply (frob_one_fixed_iff F E _).mp
    simpa only [frob_apply, map_pow] using h
  refine (mem_system_iff F E _ _).mpr ⟨?_, base _ ha, base _ hb⟩
  change σ v.1.2 = difference F E (σ v.1.1)
  rw [hf]
  simp [difference_apply]

/-- The point set of the difference system cannot even map into a Moore
point set under a semilinear projective transformation. -/
private theorem no_semilinear_projective_inclusion (hdeg : Module.finrank F E = 5)
    (hodd : (2 : F) ≠ 0) (s : Fin 4) (σ : E ≃+* E)
    (T : Ambient E ≃ₛₗ[(σ : E →+* E)] Ambient E) :
    ¬ Projectivization.map T.toLinearMap T.injective ''
      projectivePoints F E (system F E (difference F E)) ⊆
        projectivePoints F E (system F E (frob F E (s.val + 1)).toLinearMap) := by
  intro h
  let S : Ambient E ≃ₗ[E] Ambient E := (twist E σ.symm).trans T
  apply no_linear_map_of_rays_to_moore F E hdeg hodd s S
  intro v hv hv₀
  let v' := twist E σ.symm v
  have hv' := twist_mem_difference F E σ.symm v hv
  have hv'₀ : v' ≠ 0 := by
    simpa only [map_zero] using (twist E σ.symm).injective.ne hv₀
  have himage := h (Set.mem_image_of_mem (Projectivization.map T.toLinearMap T.injective)
    (show Projectivization.mk E v' hv'₀ ∈ projectivePoints F E
      (system F E (difference F E)) from ⟨v', hv', hv'₀, rfl⟩))
  obtain ⟨w, hw, hw₀, he⟩ := himage
  rw [Projectivization.map_mk] at he
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff E _ _ _ _).mp he.symm
  exact ⟨w, hw, r, hr⟩

end Projective

section Question44

open scoped LinearAlgebra.Projectivization

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

local instance ringInvForWitness (σ : E ≃+* E) :
    RingHomInvPair (σ : E →+* E) (σ.symm : E →+* E) :=
  RingHomInvPair.of_ringEquiv σ

private theorem card_ge_three_of_two_ne_zero (hodd : (2 : F) ≠ 0) :
    3 ≤ Fintype.card F := by
  have h12 : (1 : F) ≠ 2 := by
    intro h
    exact one_ne_zero (by linear_combination -h)
  let v : Fin 3 → F := ![0, 1, 2]
  have hv : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v, eq_comm]
  simpa using Fintype.card_le_of_injective v hv

/-- The affirmative answer for every odd base-field cardinality. -/
theorem result (hdeg : Module.finrank F E = 5) (hodd : Odd (Fintype.card F)) :
    let U := system F E (difference F E)
    Module.finrank F U = 7 ∧ CoversTwo F E U ∧ ¬ CoversOne F E U ∧
      (∀ V : Submodule F (Ambient E), CoversTwo F E V → Module.finrank F U ≤ Module.finrank F V) ∧
      ∀ (s : Fin 4) (σ : E ≃+* E) (T : Ambient E ≃ₛₗ[(σ : E →+* E)] Ambient E),
        ¬ Projectivization.map T.toLinearMap T.injective '' projectivePoints F E U ⊆
          projectivePoints F E (system F E (frob F E (s.val + 1)).toLinearMap) := by
  have hchar : ringChar F ≠ 2 := by
    intro he
    have hmod := FiniteField.even_card_iff_char_two.mp he
    rw [Nat.odd_iff, hmod] at hodd
    exact Nat.zero_ne_one hodd
  have htwo_ne : (2 : F) ≠ 0 := by
    intro htwo
    exact Ring.neg_one_ne_one_of_char_ne_two hchar (by linear_combination -htwo)
  obtain ⟨hdim, htwo, hone⟩ := difference_exact_saturation F E hdeg htwo_ne
  refine ⟨hdim, htwo, hone, ?_, ?_⟩
  · intro V hv
    rw [hdim]
    exact minimal_dimension_of_cover F E V hv hdeg (card_ge_three_of_two_ne_zero F htwo_ne)
  · exact no_semilinear_projective_inclusion F E hdeg htwo_ne

end Question44

end D5.S3.Geometry.FiniteGeometry.BartoliBorelloMarino44
