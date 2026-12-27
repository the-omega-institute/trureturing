/- GID: D5/S3/Algebra/PlaneClosedLie/QuadraticDirection
   generality: G
   mirror-B: D5/B/S3/Algebra/PlaneClosedLie/QuadraticDirection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Lie.Subalgebra]
   utility: none
   digest: Lie algebras with one element X for which ad X is quadratic modulo X. -/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Tactic

/-!
# One quadratic direction in a Lie algebra

Let `L` be a Lie algebra of any dimension over a field `K`, and let `X` be one element.

* `quadratic_mod_self_iff`: `[X, [X, Y]]` lies in the span of `X, Y, [X, Y]` for every `Y` exactly
  when one quadratic equation `[X, [X, Y]] = p [X, Y] + q Y` holds modulo `X` for all `Y`.
* `shapes_of_one_direction`: if `q ≠ 0` and `3` is invertible, that single equation leaves few
  shapes for `L`. Either `X` has an abelian ideal as complement, or a multiple of `X` acts with
  weights `1` and `2` on a complement of nilpotency class at most two, or `L` is three-dimensional.
  In dimension three `X` is a multiple of the third vector of a basis with `[b₀, b₁] = b₂`; an extra
  shape, in which `ad X` is a scalar modulo `X`, exists only in characteristic two.

`IsQuadraticExtension` and `IsGradedExtension` name the first two shapes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Algebra.PlaneClosedLie.QuadraticDirection

section Quadratic

open Module Submodule Polynomial

/-- An operator for which `T² v` always lies in the span of `v` and `T v` is annihilated by one
monic quadratic polynomial. The space may have any dimension. -/
private theorem exists_quadratic_of_forall_mem_span {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (T : V →ₗ[K] V) (h : ∀ v, ∃ p q : K, T (T v) = p • T v + q • v) :
    ∃ p q : K, ∀ v, T (T v) = p • T v + q • v := by
  by_cases hs : ∀ v, ∃ c : K, T v = c • v
  · -- every vector is an eigenvector: the operator is a scalar
    obtain ⟨c, hc⟩ : ∃ c : K, ∀ v, T v = c • v := by
      by_cases ht : ∀ v : V, v = 0
      · exact ⟨0, fun v => by simp [ht v]⟩
      push Not at ht
      obtain ⟨v, hv⟩ := ht
      obtain ⟨c, hc⟩ := hs v
      refine ⟨c, fun w => ?_⟩
      obtain ⟨d, hd⟩ := hs w
      obtain ⟨e, he⟩ := hs (v + w)
      have h1 : (c - e) • v + (d - e) • w = 0 := by
        rw [map_add, hc, hd] at he
        linear_combination (norm := module) he
      by_cases hde : d = e
      · subst hde
        simp only [sub_self, zero_smul, add_zero, smul_eq_zero, hv, or_false] at h1
        rw [hd, sub_eq_zero.mp h1]
      · have hw : w = ((d - e)⁻¹ * (e - c)) • v := by
          have hne : d - e ≠ 0 := sub_ne_zero.mpr hde
          have : (d - e) • w = (e - c) • v := by linear_combination (norm := module) h1
          rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hw, map_smul, hc, smul_comm]
    exact ⟨c, 0, fun v => by simp [hc]⟩
  push Not at hs
  obtain ⟨v, hv⟩ := hs
  obtain ⟨p, q, hpq⟩ := h v
  refine ⟨p, q, fun w => ?_⟩
  obtain ⟨a, b, hab⟩ := h w
  let V' : Submodule K V := span K {v, T v, w, T w}
  have hvV : v ∈ V' := subset_span (by simp)
  have hTvV : T v ∈ V' := subset_span (by simp)
  have hwV : w ∈ V' := subset_span (by simp)
  have hTwV : T w ∈ V' := subset_span (by simp)
  have hT : ∀ x ∈ V', T x ∈ V' := by
    intro x hx
    induction hx using span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hTvV
      · rw [hpq]; exact V'.add_mem (V'.smul_mem _ hTvV) (V'.smul_mem _ hvV)
      · exact hTwV
      · rw [hab]; exact V'.add_mem (V'.smul_mem _ hTwV) (V'.smul_mem _ hwV)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V'.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact V'.smul_mem _ hx
  have : FiniteDimensional K V' :=
    FiniteDimensional.span_of_finite K (Set.toFinite _)
  let T' : Module.End K V' := T.restrict hT
  obtain ⟨x, hx⟩ := exists_ker_toSpanSingleton_eq_annihilator K[X] (AEval' T')
  let x' : V' := (AEval'.of T').symm x
  obtain ⟨c, d, hcd⟩ := h (x' : V)
  have hann : ∀ y : V', T (T y) = c • T y + d • (y : V) := by
    intro y
    have h1 : (X ^ 2 - C c * X - C d : K[X]) ∈ annihilator K[X] (AEval' T') := by
      rw [← hx, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      have h2 : x = AEval'.of T' x' := by simp [x']
      rw [h2, ← AEval.of_aeval_smul]
      have h0 : aeval T' (X ^ 2 - C c * X - C d : K[X]) x' = 0 := by
        ext
        simp only [map_sub, aeval_X, map_mul, aeval_C, LinearMap.sub_apply,
          Module.End.mul_apply, pow_two, algebraMap_end_apply,
          AddSubgroupClass.coe_sub, SetLike.val_smul, T', LinearMap.coe_restrict_apply, hcd,
          ZeroMemClass.coe_zero]
        module
      have h3 : aeval T' (X ^ 2 - C c * X - C d : K[X]) • x' = 0 := h0
      rw [h3, map_zero]
    have h2 := Module.mem_annihilator.mp h1 (AEval'.of T' y)
    rw [← AEval.of_aeval_smul] at h2
    have h3 := congrArg (Subtype.val) ((AEval'.of T').map_eq_zero_iff.mp h2)
    simp only [map_sub, aeval_X, map_mul, aeval_C, LinearMap.sub_apply,
        Module.End.smul_def, Module.End.mul_apply, pow_two, algebraMap_end_apply,
        AddSubgroupClass.coe_sub, SetLike.val_smul, T', LinearMap.coe_restrict_apply,
        ZeroMemClass.coe_zero] at h3
    linear_combination (norm := module) h3
  have hv' := hann ⟨v, hvV⟩
  have hw' := hann ⟨w, hwV⟩
  simp only at hv' hw'
  have hcp : c = p := by
    by_contra hne
    have hne' : p - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    apply hv ((p - c)⁻¹ * (d - q))
    have : (p - c) • T v = (d - q) • v := by
      rw [hpq] at hv'
      linear_combination (norm := module) hv'
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hne', one_smul]
  subst hcp
  have hv0 : v ≠ 0 := fun h0 => hv 0 (by simp [h0])
  have hdq : d = q := by
    have : (d - q) • v = 0 := by
      rw [hpq] at hv'
      linear_combination (norm := module) -hv'
    simpa [sub_eq_zero, hv0] using this
  subst hdq
  exact hw'

end Quadratic

open Module Submodule

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- `L` is `K t` plus an abelian ideal `V` on which `ad t` satisfies the quadratic equation
`(ad t)² = p (ad t) + q`. -/
structure IsQuadraticExtension (t : L) (V : Submodule K L) (p q : K) : Prop where
  ne_zero : t ≠ 0
  isCompl : IsCompl (K ∙ t) V
  abelian : ∀ u ∈ V, ∀ v ∈ V, ⁅u, v⁆ = 0
  stable : ∀ v ∈ V, ⁅t, v⁆ ∈ V
  quadratic : ∀ v ∈ V, ⁅t, ⁅t, v⁆⁆ = p • ⁅t, v⁆ + q • v

/-- `L` is `K t ⊕ V ⊕ Z` with `[V, V] ⊆ Z`, with `Z` central in `V ⊕ Z`, and with `ad t` equal to
`1` on `V` and to `2` on `Z`. -/
structure IsGradedExtension (t : L) (V Z : Submodule K L) : Prop where
  ne_zero : t ≠ 0
  isCompl : IsCompl (K ∙ t) (V ⊔ Z)
  disjoint : Disjoint V Z
  lie_mem : ∀ u ∈ V, ∀ v ∈ V, ⁅u, v⁆ ∈ Z
  central : ∀ x ∈ V ⊔ Z, ∀ z ∈ Z, ⁅x, z⁆ = 0
  one : ∀ v ∈ V, ⁅t, v⁆ = v
  two : ∀ z ∈ Z, ⁅t, z⁆ = (2 : K) • z

/-- **The operator `ad X` is quadratic modulo `X`.** The double bracket `[X, [X, Y]]` lies in the
span of `X, Y, [X, Y]` for every `Y` iff there are `p, q`, not depending on `Y`, such that
`[X, [X, Y]] - p [X, Y] - q Y` is always a multiple of `X`. The dimension is arbitrary. -/
theorem quadratic_mod_self_iff {X : L} :
    (∀ Y, ⁅X, ⁅X, Y⁆⁆ ∈ span K {X, Y, ⁅X, Y⁆}) ↔
      ∃ p q : K, ∀ Y, ∃ r : K, ⁅X, ⁅X, Y⁆⁆ = p • ⁅X, Y⁆ + q • Y + r • X := by
  constructor
  swap
  · rintro ⟨p, q, h⟩ Y
    obtain ⟨r, hr⟩ := h Y
    exact mem_span_triple.mpr ⟨r, q, p, by rw [hr]; abel⟩
  intro h
  let T : (L ⧸ (K ∙ X)) →ₗ[K] (L ⧸ (K ∙ X)) :=
    (K ∙ X).mapQ (K ∙ X) (LieAlgebra.ad K L X) (by
      rw [span_singleton_le_iff_mem, mem_comap]; simp)
  have hT : ∀ Y : L, T (Submodule.Quotient.mk Y) = Submodule.Quotient.mk ⁅X, Y⁆ :=
    fun Y => rfl
  obtain ⟨p, q, h'⟩ := exists_quadratic_of_forall_mem_span T (by
    intro v
    obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨a, b, c, e⟩ := mem_span_triple.mp (h Y)
    refine ⟨c, b, ?_⟩
    rw [hT, hT, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_add, Submodule.Quotient.eq, ← e, mem_span_singleton]
    exact ⟨a, by module⟩)
  refine ⟨p, q, fun Y => ?_⟩
  have h1 := h' (Submodule.Quotient.mk Y)
  rw [hT, hT, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_add, Submodule.Quotient.eq, mem_span_singleton] at h1
  obtain ⟨r, hr⟩ := h1
  exact ⟨r, by rw [hr]; abel⟩

/-- The eigen-equation of `ad X` on a complement of `X`. -/
private def quadSpace (X : L) (p q : K) : Submodule K L where
  carrier := {Y | ⁅X, ⁅X, Y⁆⁆ = p • ⁅X, Y⁆ + q • Y}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, lie_add] at ha hb ⊢
    rw [ha, hb]; module
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, lie_smul] at ha ⊢
    rw [ha]; module

private theorem mem_quadSpace {X Y : L} {p q : K} :
    Y ∈ quadSpace X p q ↔ ⁅X, ⁅X, Y⁆⁆ = p • ⁅X, Y⁆ + q • Y := Iff.rfl

section OneDirection

variable {X : L} {p q : K} (hX : X ≠ 0) (hq : q ≠ 0)
  (h : ∀ Y, ∃ r : K, ⁅X, ⁅X, Y⁆⁆ = p • ⁅X, Y⁆ + q • Y + r • X)

include hq h

private theorem mem_span_of_lie_eq_zero {Y : L} (hY : ⁅X, Y⁆ = 0) : ∃ c : K, Y = c • X := by
  obtain ⟨r, hr⟩ := h Y
  refine ⟨-(q⁻¹ * r), ?_⟩
  rw [hY, lie_zero, smul_zero, zero_add] at hr
  have h1 : q⁻¹ • (q • Y) = Y := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
  rw [← h1]
  linear_combination (norm := module) -(q⁻¹ • hr)

private theorem quadSpace_isCompl : IsCompl (K ∙ X) (quadSpace X p q) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro Y hY hE
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hY
    rw [mem_quadSpace] at hE
    simp only [lie_smul, lie_self, smul_zero, lie_zero, zero_add] at hE
    exact (smul_eq_zero.mp hE.symm).resolve_left hq
  · rw [codisjoint_iff, eq_top_iff]
    intro Y _
    obtain ⟨r, hr⟩ := h Y
    have h1 : Y + (q⁻¹ * r) • X ∈ quadSpace X p q := by
      rw [mem_quadSpace]
      have h2 : (q * (q⁻¹ * r)) = r := by field_simp
      simp only [lie_add, lie_smul, lie_self, smul_zero, add_zero, hr, smul_add, smul_smul, h2]
      module
    have h3 : Y = -(q⁻¹ * r) • X + (Y + (q⁻¹ * r) • X) := by module
    rw [h3]
    exact add_mem_sup (smul_mem _ _ (mem_span_singleton_self X)) h1

omit hq h in
private theorem quadSpace_stable {Y : L} (hY : Y ∈ quadSpace X p q) : ⁅X, Y⁆ ∈ quadSpace X p q := by
  rw [mem_quadSpace] at hY ⊢
  rw [hY, lie_add, lie_smul, lie_smul, hY]

omit h in
private theorem eq_zero_of_lie_eq_zero {Y : L} (hY : Y ∈ quadSpace X p q) (h0 : ⁅X, Y⁆ = 0) :
    Y = 0 := by
  rw [mem_quadSpace, h0, lie_zero, smul_zero, zero_add] at hY
  exact (smul_eq_zero.mp hY.symm).resolve_left hq

omit h in
private theorem quadSpace_surj {Y : L} (hY : Y ∈ quadSpace X p q) :
    ∃ Z ∈ quadSpace X p q, ⁅X, Z⁆ = Y := by
  refine ⟨q⁻¹ • (⁅X, Y⁆ - p • Y),
    smul_mem _ _ (sub_mem (quadSpace_stable hY) (smul_mem _ _ hY)), ?_⟩
  rw [mem_quadSpace] at hY
  have h1 : q⁻¹ • (q • Y) = Y := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
  rw [lie_smul, lie_sub, lie_smul, hY]
  linear_combination (norm := module) h1

omit hq in
/-- The two relations between `ad X` and the bracket of two eigenvectors. -/
private theorem bracket_relations {u v : L} (hu : u ∈ quadSpace X p q) (hv : v ∈ quadSpace X p q) :
    (∃ r : K, q • ⁅u, v⁆ + (2 : K) • ⁅⁅X, u⁆, ⁅X, v⁆⁆ = r • X) ∧
      (3 * q) • ⁅X, ⁅u, v⁆⁆ + (4 * p) • ⁅⁅X, u⁆, ⁅X, v⁆⁆ = 0 := by
  rw [mem_quadSpace] at hu hv
  have d1 : ⁅X, ⁅u, v⁆⁆ = ⁅⁅X, u⁆, v⁆ + ⁅u, ⁅X, v⁆⁆ := leibniz_lie X u v
  have d2 : ⁅X, ⁅⁅X, u⁆, v⁆⁆ = ⁅⁅X, ⁅X, u⁆⁆, v⁆ + ⁅⁅X, u⁆, ⁅X, v⁆⁆ := leibniz_lie X _ v
  have d3 : ⁅X, ⁅u, ⁅X, v⁆⁆⁆ = ⁅⁅X, u⁆, ⁅X, v⁆⁆ + ⁅u, ⁅X, ⁅X, v⁆⁆⁆ := leibniz_lie X u _
  have d4 : ⁅X, ⁅⁅X, u⁆, ⁅X, v⁆⁆⁆ =
      ⁅⁅X, ⁅X, u⁆⁆, ⁅X, v⁆⁆ + ⁅⁅X, u⁆, ⁅X, ⁅X, v⁆⁆⁆ := leibniz_lie X _ _
  rw [hu, add_lie, smul_lie, smul_lie] at d2 d4
  rw [hv, lie_add, lie_smul, lie_smul] at d3 d4
  obtain ⟨r, hr⟩ := h ⁅u, v⁆
  have e1 : ⁅X, ⁅X, ⁅u, v⁆⁆⁆ =
      p • ⁅X, ⁅u, v⁆⁆ + (2 * q) • ⁅u, v⁆ + (2 : K) • ⁅⁅X, u⁆, ⁅X, v⁆⁆ := by
    conv_lhs => rw [d1]
    rw [lie_add, d2, d3, d1]
    module
  have e2 : q • ⁅u, v⁆ + (2 : K) • ⁅⁅X, u⁆, ⁅X, v⁆⁆ = r • X := by
    linear_combination (norm := module) hr - e1
  refine ⟨⟨r, e2⟩, ?_⟩
  have e3 := congrArg (fun Y => ⁅X, Y⁆) e2
  simp only [lie_add, lie_smul, lie_self, smul_zero, d4] at e3
  rw [d1] at e3 ⊢
  linear_combination (norm := module) e3

omit hq h in
/-- The eigenspace of `ad X` for the value `c`. -/
private theorem mem_ker_ad {Y : L} {c : K} :
    Y ∈ LinearMap.ker (LieAlgebra.ad K L X - c • LinearMap.id) ↔ ⁅X, Y⁆ = c • Y := by
  simp [sub_eq_zero]

/-- If the complement has its brackets in `K X` and `[u, v] = c X` is not zero, the complement is
spanned by `u` and `v`, so `u, v` and a multiple of `X` form a basis. -/
private theorem exists_basis_of_lie_ne_zero (hX : X ≠ 0)
    (hbr : ∀ u ∈ quadSpace X p q, ∀ v ∈ quadSpace X p q, ∃ c : K, ⁅u, v⁆ = c • X) {u v : L}
    (hu : u ∈ quadSpace X p q) (hv : v ∈ quadSpace X p q) {c d : K} (hc0 : c ≠ 0)
    (hc : ⁅u, v⁆ = c • X) (hd : d ≠ 0) :
    (∀ Y ∈ quadSpace X p q, ∃ a b : K, Y = a • u + b • v) ∧
      ∃ b : Basis (Fin 3) K L, b 0 = u ∧ b 1 = v ∧ b 2 = d • X := by
  have hC := quadSpace_isCompl hq h
  -- the Jacobi identity puts every vector of the complement into the span of `u` and `v`
  have hspan : ∀ Y ∈ quadSpace X p q, ∃ a b : K, Y = a • u + b • v := by
    intro Y hY
    obtain ⟨a, ha⟩ := hbr v hv Y hY
    obtain ⟨b, hb⟩ := hbr Y hY u hu
    have hj : ⁅⁅u, v⁆, Y⁆ + ⁅⁅v, Y⁆, u⁆ + ⁅⁅Y, u⁆, v⁆ = 0 := by
      have := lie_jacobi u v Y
      rw [← lie_skew u ⁅v, Y⁆, ← lie_skew v ⁅Y, u⁆, ← lie_skew Y ⁅u, v⁆] at this
      linear_combination (norm := module) -this
    rw [hc, ha, hb, smul_lie, smul_lie, smul_lie, ← lie_smul, ← lie_smul, ← lie_smul, ← lie_add,
      ← lie_add] at hj
    have h0 := eq_zero_of_lie_eq_zero hq
      (add_mem (add_mem (smul_mem _ _ hY) (smul_mem _ _ hu)) (smul_mem _ _ hv)) hj
    refine ⟨-(c⁻¹ * a), -(c⁻¹ * b), ?_⟩
    have h1 : c⁻¹ • (c • Y) = Y := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [← h1]
    linear_combination (norm := module) c⁻¹ • h0
  refine ⟨hspan, ?_⟩
  have hli : LinearIndependent K ![u, v, d • X] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
    have hg2 : g 2 = 0 := by
      have hm : g 2 • d • X ∈ quadSpace X p q := by
        have : g 2 • d • X = -(g 0 • u + g 1 • v) := by
          linear_combination (norm := module) hg
        rw [this]
        exact neg_mem (add_mem (smul_mem _ _ hu) (smul_mem _ _ hv))
      have := Submodule.disjoint_def.mp hC.1 _
        (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self X))) hm
      simpa [hX, hd] using this
    rw [hg2, zero_smul, add_zero] at hg
    have hg1 : g 1 = 0 := by
      have := congrArg (fun Y => ⁅u, Y⁆) hg
      simpa [hc, hc0, hX] using this
    have hg0 : g 0 = 0 := by
      have := congrArg (fun Y => ⁅Y, v⁆) hg
      simpa [hc, hc0, hX] using this
    intro i
    fin_cases i <;> assumption
  have hsp : ⊤ ≤ span K (Set.range ![u, v, d • X]) := by
    intro Y _
    have hY : Y ∈ (K ∙ X) ⊔ quadSpace X p q := by rw [hC.sup_eq_top]; trivial
    obtain ⟨Y1, h1, Y2, h2', rfl⟩ := mem_sup.mp hY
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp h1
    obtain ⟨a, b, rfl⟩ := hspan _ h2'
    have e : r • X = (r * d⁻¹) • d • X := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    rw [e]
    exact add_mem (smul_mem _ _ (subset_span ⟨2, rfl⟩))
      (add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩)) (smul_mem _ _ (subset_span ⟨1, rfl⟩)))
  exact ⟨Basis.mk hli hsp, by simp, by simp, by simp⟩

/-- The three-dimensional cases: the complement is not abelian and has its brackets in `K X`. -/
private theorem basis_of_central_brackets (hX : X ≠ 0)
    (hbr : ∀ u ∈ quadSpace X p q, ∀ v ∈ quadSpace X p q, ∃ c : K, ⁅u, v⁆ = c • X)
    (hab : ¬ ∀ u ∈ quadSpace X p q, ∀ v ∈ quadSpace X p q, ⁅u, v⁆ = 0) :
    (p = 0 ∧ ∃ (b : Basis (Fin 3) K L) (ω : K), ω ≠ 0 ∧ b 2 = ω • X ∧
      ⁅b 0, b 1⁆ = b 2 ∧ ⁅b 1, b 2⁆ = -(ω * q) • b 0 ∧ ⁅b 2, b 0⁆ = ω • b 1) ∨
    ((2 : K) = 0 ∧ ∃ (b : Basis (Fin 3) K L) (a : K), a ≠ 0 ∧ b 2 = X ∧
      ⁅b 0, b 1⁆ = b 2 ∧ ⁅b 2, b 0⁆ = a • b 0 ∧ ⁅b 2, b 1⁆ = a • b 1) := by
  by_cases hsq : ∀ u ∈ quadSpace X p q, ⁅u, ⁅X, u⁆⁆ = 0
  · -- `ad X` is a scalar on the complement, and its double is zero
    right
    push Not at hab
    obtain ⟨u, hu, v, hv, huv⟩ := hab
    obtain ⟨c, hc⟩ := hbr u hu v hv
    have hc0 : c ≠ 0 := fun h0 => huv (by rw [hc, h0, zero_smul])
    have hu0 : u ≠ 0 := by rintro rfl; simp at huv
    have hvu : ⁅v, u⁆ = -(c • X) := by rw [← lie_skew, hc]
    obtain ⟨hspan, -⟩ := exists_basis_of_lie_ne_zero hq h hX hbr hu hv hc0 hc one_ne_zero
    obtain ⟨a, a', h1⟩ := hspan _ (quadSpace_stable hu)
    obtain ⟨e', e, h2⟩ := hspan _ (quadSpace_stable hv)
    have h1' := hsq u hu
    rw [h1, lie_add, lie_smul, lie_self, smul_zero, zero_add, lie_smul, hc, smul_smul] at h1'
    have ha' : a' = 0 := by simpa [hc0, hX] using h1'
    have h2' := hsq v hv
    rw [h2, lie_add, lie_smul, lie_smul, lie_self, smul_zero, add_zero, hvu, smul_neg,
      smul_smul] at h2'
    have he' : e' = 0 := by simpa [hc0, hX] using h2'
    rw [ha', zero_smul, add_zero] at h1
    rw [he', zero_smul, zero_add] at h2
    have h3 : (a + e) • c • X = 0 := by
      have h4 := leibniz_lie X u v
      rw [hc, lie_smul, lie_self, smul_zero, h1, h2, smul_lie, lie_smul, hc] at h4
      linear_combination (norm := module) -h4
    have h4 : (e - a) • c • X = 0 := by
      have h5 := hsq _ (add_mem hu hv)
      rw [lie_add X, h1, h2, add_lie, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
        lie_self, lie_self, hc, hvu] at h5
      linear_combination (norm := module) h5
    have hcX : c • X ≠ 0 := smul_ne_zero hc0 hX
    have hea : e = a := sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right hcX)
    have hae : a + e = 0 := (smul_eq_zero.mp h3).resolve_right hcX
    rw [hea] at h2 hae
    have ha : a ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h1
      exact hu0 (eq_zero_of_lie_eq_zero hq hu h1)
    have hc1 : ⁅u, c⁻¹ • v⁆ = (1 : K) • X := by
      rw [lie_smul, hc, smul_smul, inv_mul_cancel₀ hc0]
    obtain ⟨-, b, b0, b1, b2⟩ := exists_basis_of_lie_ne_zero hq h hX hbr hu
      (smul_mem _ c⁻¹ hv) one_ne_zero hc1 one_ne_zero
    refine ⟨(mul_eq_zero.mp (by linear_combination hae : (2 : K) * a = 0)).resolve_right ha,
      b, a, ha, by rw [b2, one_smul], ?_, ?_, ?_⟩
    · rw [b0, b1, b2, hc1]
    · rw [b2, b0, one_smul, h1]
    · rw [b2, b1, one_smul, lie_smul, h2, smul_comm]
  · left
    push Not at hsq
    obtain ⟨u, hu, huw⟩ := hsq
    have hw : ⁅X, u⁆ ∈ quadSpace X p q := quadSpace_stable hu
    obtain ⟨c, hc⟩ := hbr u hu _ hw
    have hc0 : c ≠ 0 := fun h0 => huw (by rw [hc, h0, zero_smul])
    have hXw : ⁅X, ⁅X, u⁆⁆ = p • ⁅X, u⁆ + q • u := hu
    have hp : p = 0 := by
      have h1 := leibniz_lie X u ⁅X, u⁆
      rw [hc, lie_smul, lie_self, smul_zero, lie_self, zero_add, hXw, lie_add, lie_smul, lie_smul,
        lie_self, smul_zero, add_zero, hc, smul_smul] at h1
      simpa [hc0, hX] using h1.symm
    rw [hp, zero_smul, zero_add] at hXw
    obtain ⟨-, b, b0, b1, b2⟩ := exists_basis_of_lie_ne_zero hq h hX hbr hu hw hc0 hc hc0
    refine ⟨hp, b, c, hc0, b2, ?_, ?_, ?_⟩
    · rw [b0, b1, b2, hc]
    · rw [b0, b1, b2, lie_smul, ← lie_skew, hXw]; module
    · rw [b0, b1, b2, smul_lie]

end OneDirection

/-- The graded case, normalised so that the eigenvalues of `ad X` modulo `X` are `1` and `2`. -/
private theorem gradedExtension_of_normalised (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {X : L}
    (hX : X ≠ 0) (h : ∀ Y, ∃ r : K, ⁅X, ⁅X, Y⁆⁆ = (3 : K) • ⁅X, Y⁆ + (-2 : K) • Y + r • X) :
    ∃ V Z : Submodule K L, IsGradedExtension X V Z := by
  have hq : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2
  have hC := quadSpace_isCompl hq h
  let V := LinearMap.ker (LieAlgebra.ad K L X - (1 : K) • LinearMap.id)
  let Z := LinearMap.ker (LieAlgebra.ad K L X - (2 : K) • LinearMap.id)
  have mV : ∀ {Y}, Y ∈ V ↔ ⁅X, Y⁆ = (1 : K) • Y := mem_ker_ad
  have mZ : ∀ {Y}, Y ∈ Z ↔ ⁅X, Y⁆ = (2 : K) • Y := mem_ker_ad
  have hVE : V ≤ quadSpace X 3 (-2) := by
    intro Y hY
    rw [mV] at hY
    rw [mem_quadSpace, hY, lie_smul, hY]
    module
  have hZE : Z ≤ quadSpace X 3 (-2) := by
    intro Y hY
    rw [mZ] at hY
    rw [mem_quadSpace, hY, lie_smul, hY]
    module
  have hVZ : V ⊔ Z = quadSpace X 3 (-2) := by
    refine le_antisymm (sup_le hVE hZE) fun Y hY => ?_
    rw [mem_quadSpace] at hY
    have e : Y = ((2 : K) • Y - ⁅X, Y⁆) + (⁅X, Y⁆ - Y) := by module
    rw [e]
    refine add_mem_sup ?_ ?_
    · rw [mV, lie_sub, hY, lie_smul]; module
    · rw [mZ, lie_sub, hY]; module
  have hEE : ∀ u ∈ quadSpace X (3 : K) (-2), ∀ v ∈ quadSpace X (3 : K) (-2), ⁅u, v⁆ ∈ Z := by
    intro u' hu' v' hv'
    obtain ⟨u, hu, rfl⟩ := quadSpace_surj hq hu'
    obtain ⟨v, hv, rfl⟩ := quadSpace_surj hq hv'
    obtain ⟨⟨r, e1⟩, e2⟩ := bracket_relations h hu hv
    have e3 := congrArg (fun Y => ⁅X, Y⁆) e1
    simp only [lie_add, lie_smul, lie_self, smul_zero] at e3
    have e4 : (6 : K) • (⁅X, ⁅⁅X, u⁆, ⁅X, v⁆⁆⁆ - (2 : K) • ⁅⁅X, u⁆, ⁅X, v⁆⁆) = 0 := by
      linear_combination (norm := module) (3 : K) • e3 - e2
    have h6 : (6 : K) ≠ 0 := by
      have : (6 : K) = 2 * 3 := by norm_num
      rw [this]; exact mul_ne_zero h2 h3
    rw [mZ]
    exact sub_eq_zero.mp ((smul_eq_zero.mp e4).resolve_left h6)
  refine ⟨V, Z, hX, by rw [hVZ]; exact hC, ?_, fun u hu v hv => hEE u (hVE hu) v (hVE hv), ?_,
    fun v hv => by simpa using mV.mp hv, fun z hz => mZ.mp hz⟩
  · rw [Submodule.disjoint_def]
    intro Y h1 h2'
    rw [mV] at h1
    rw [mZ] at h2'
    linear_combination (norm := module) h1 - h2'
  · intro x hx z hz
    obtain ⟨v, hv, z', hz', rfl⟩ := mem_sup.mp hx
    have e1 := mZ.mp (hEE v (hVE hv) z (hZE hz))
    have e2 := mZ.mp (hEE z' (hZE hz') z (hZE hz))
    rw [leibniz_lie, mV.mp hv, mZ.mp hz, smul_lie, lie_smul] at e1
    rw [leibniz_lie, mZ.mp hz', mZ.mp hz, smul_lie, lie_smul] at e2
    have e3 : ⁅v, z⁆ = 0 := by linear_combination (norm := module) e1
    have e4 : (2 : K) • ⁅z', z⁆ = 0 := by linear_combination (norm := module) e2
    rw [add_lie, e3, (smul_eq_zero.mp e4).resolve_left h2, add_zero]

/-- **One direction decides.** Let `3` be invertible in `K` and let `X ≠ 0` satisfy
`[X, [X, Y]] = p [X, Y] + q Y` modulo `X` for all `Y`, with `q ≠ 0`. Then `L` is `K X` plus an
abelian ideal, or `(3 / p) X` acts with weights `1` and `2` on a complement and `9 q = -2 p²`, or
`p = 0` and `L` has a basis `b₀, b₁, b₂ = ω X` with `[b₀, b₁] = b₂`, `[b₁, b₂] = -ω q b₀` and
`[b₂, b₀] = ω b₁`. A fourth shape exists only if `2 = 0` in `K`: a basis `b₀, b₁, b₂ = X` with
`[b₀, b₁] = b₂`, `[b₂, b₀] = a b₀` and `[b₂, b₁] = a b₁`. Nothing is assumed about other elements,
and the dimension is arbitrary. -/
theorem shapes_of_one_direction (h3 : (3 : K) ≠ 0) {X : L} {p q : K} (hX : X ≠ 0) (hq : q ≠ 0)
    (h : ∀ Y, ∃ r : K, ⁅X, ⁅X, Y⁆⁆ = p • ⁅X, Y⁆ + q • Y + r • X) :
    (∃ V : Submodule K L, IsQuadraticExtension X V p q) ∨
    (p ≠ 0 ∧ 9 * q = -2 * p ^ 2 ∧ ∃ V Z : Submodule K L, IsGradedExtension ((3 / p) • X) V Z) ∨
    (p = 0 ∧ ∃ (b : Basis (Fin 3) K L) (ω : K), ω ≠ 0 ∧ b 2 = ω • X ∧
      ⁅b 0, b 1⁆ = b 2 ∧ ⁅b 1, b 2⁆ = -(ω * q) • b 0 ∧ ⁅b 2, b 0⁆ = ω • b 1) ∨
    ((2 : K) = 0 ∧ ∃ (b : Basis (Fin 3) K L) (a : K), a ≠ 0 ∧ b 2 = X ∧
      ⁅b 0, b 1⁆ = b 2 ∧ ⁅b 2, b 0⁆ = a • b 0 ∧ ⁅b 2, b 1⁆ = a • b 1) := by
  have hC := quadSpace_isCompl hq h
  by_cases hab : ∀ u ∈ quadSpace X p q, ∀ v ∈ quadSpace X p q, ⁅u, v⁆ = 0
  · exact Or.inl ⟨quadSpace X p q, hX, hC, hab, fun v hv => quadSpace_stable hv, fun v hv => hv⟩
  right
  by_cases hp : p = 0
  · refine Or.inr (basis_of_central_brackets hq h hX (fun u hu v hv => ?_) hab)
    have h1 := (bracket_relations h hu hv).2
    rw [hp, mul_zero, zero_smul, add_zero, smul_eq_zero] at h1
    exact mem_span_of_lie_eq_zero hq h (h1.resolve_left (mul_ne_zero h3 hq))
  by_cases h2 : (2 : K) = 0
  · refine Or.inr (basis_of_central_brackets hq h hX (fun u hu v hv => ?_) hab)
    obtain ⟨r, hr⟩ := (bracket_relations h hu hv).1
    refine ⟨q⁻¹ * r, ?_⟩
    rw [h2, zero_smul, add_zero] at hr
    rw [mul_smul, ← hr, smul_smul, inv_mul_cancel₀ hq, one_smul]
  left
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h9 : 9 * q = -2 * p ^ 2 := by
    by_contra hne
    apply hab
    intro u' hu' v' hv'
    obtain ⟨u, hu, rfl⟩ := quadSpace_surj hq hu'
    obtain ⟨v, hv, rfl⟩ := quadSpace_surj hq hv'
    obtain ⟨⟨r, e1⟩, e2⟩ := bracket_relations h hu hv
    obtain ⟨r', e3⟩ := h ⁅u, v⁆
    have e4 : (3 * q) • ⁅X, ⁅u, v⁆⁆ = (2 * p * q) • ⁅u, v⁆ - (2 * p * r) • X := by
      linear_combination (norm := module) e2 - (2 * p) • e1
    have e5 : (3 * q) • ⁅X, ⁅X, ⁅u, v⁆⁆⁆ = (2 * p * q) • ⁅X, ⁅u, v⁆⁆ := by
      have := congrArg (fun Y => ⁅X, Y⁆) e4
      simpa only [lie_sub, lie_smul, lie_self, smul_zero, sub_zero] using this
    have e6 : (q * (9 * q + 2 * p ^ 2)) • ⁅u, v⁆ = (2 * p ^ 2 * r - 9 * q * r') • X := by
      linear_combination (norm := module)
        (3 : K) • e5 - (9 * q) • e3 - p • e4
    have hne' : q * (9 * q + 2 * p ^ 2) ≠ 0 :=
      mul_ne_zero hq fun h0 => hne (by linear_combination h0)
    have e7 : ⁅X, ⁅u, v⁆⁆ = 0 := by
      have := congrArg (fun Y => ⁅X, Y⁆) e6
      simp only [lie_smul, lie_self, smul_zero, smul_eq_zero] at this
      exact this.resolve_left hne'
    rw [e7, smul_zero, zero_add, smul_eq_zero] at e2
    exact e2.resolve_left (mul_ne_zero h4 hp)
  refine ⟨hp, h9,
    gradedExtension_of_normalised h2 h3 (smul_ne_zero (div_ne_zero h3 hp) hX) fun Y => ?_⟩
  obtain ⟨r, hr⟩ := h Y
  refine ⟨3 / p * r, ?_⟩
  have ha1 : 3 / p * p = 3 := div_mul_cancel₀ _ hp
  have ha2 : 3 / p * (3 / p) * q = -2 := by
    have h5 : p ^ 2 * (3 / p * (3 / p) * q + 2) = 0 := by
      linear_combination (3 / p * p * q + 3 * q) * ha1 + h9
    linear_combination (mul_eq_zero.mp h5).resolve_left (pow_ne_zero 2 hp)
  have e8 : (3 / p) • (3 / p) • (p • ⁅X, Y⁆ + q • Y + r • X) =
      (3 / p * p) • (3 / p) • ⁅X, Y⁆ + (3 / p * (3 / p) * q) • Y +
        (3 / p * r) • (3 / p) • X := by module
  simp only [lie_smul, smul_lie, hr]
  rw [e8, ha1, ha2]

end D5.S3.Algebra.PlaneClosedLie.QuadraticDirection
