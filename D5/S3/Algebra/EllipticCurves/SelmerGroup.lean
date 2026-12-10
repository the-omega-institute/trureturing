/- GID: D5/S3/Algebra/EllipticCurves/SelmerGroup
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Point transport and the size of the elliptic-curve descent image. -/
/-
This file contains code from Michael Stoll's EllipticCurves project.
https://github.com/MichaelStollBayreuth/EllipticCurves/blob/e26c519963ec7809f873de0b7498052e806b1024/EllipticCurves/SelmerGroup.lean
This excerpt retains point transport, two-torsion, and descent cardinality.
The Apache 2.0 license text accompanies the code in D5.S3.Algebra.EllipticCurves.Mathlib.Basic.Arithmetic.
The host may retire the port after its pinned Mathlib supplies the used results
and verifies all remaining consumers against the replacement.
-/
module

public import D5.S3.Algebra.EllipticCurves.WeakMordellWeil

@[expose] public section

open Polynomial IsDedekindDomain

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)

section TwoTorsion

variable {W} [DecidableEq K] [W.IsCharNeTwoNF] [W.IsElliptic]

/-!
### The `2`-torsion of the group of points

In our situation (`a₁ = a₃ = 0`, so `-(x, y) = (x, -y)`), the `2`-torsion consists of the
origin together with the points `(x, 0)` at the roots of `f`; in particular its order is
the number of roots of `f` in `K` plus one.
-/

lemma two_nsmul_some_eq_zero {x : K} (hx : W.f.eval x = 0) :
    (2 : ℕ) • (Point.some _ _ (W.nonsingular_of_eval_f_eq_zero hx) : W.Point) = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  refine ⟨rfl, ?_⟩
  rw [negY_of_isCharNeTwoNF, neg_zero]

lemma y_eq_zero_of_two_nsmul_eq_zero {x y : K} (h : W.Nonsingular x y)
    (h2 : (2 : ℕ) • (Point.some _ _ h : W.Point) = 0) :
    y = 0 := by
  have h20 : (2 : K) ≠ 0 := W.two_ne_zero
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at h2
  have hy : 2 * y = 0 := by linear_combination h2.2.trans (negY_of_isCharNeTwoNF ..)
  rcases mul_eq_zero.mp hy with h' | h'
  · exact absurd h' h20
  · exact h'

/-- The `2`-torsion of the group of points consists of the origin and the points `(x, 0)`
at the roots of `f`. -/
theorem card_ker_nsmul_two :
    Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker =
      Nat.card {x : K // W.f.eval x = 0} + 1 := by
  have hfin : Finite {x : K | W.f.eval x = 0} :=
    Set.Finite.to_subtype (Polynomial.finite_setOfPred_isRoot W.f_ne_zero)
  set pt : {x : K | W.f.eval x = 0} → W.Point :=
    fun x ↦ Point.some _ _ (W.nonsingular_of_eval_f_eq_zero x.2)
  have hinj : Function.Injective pt := by
    intro a b hab
    exact Subtype.ext ((Point.some.injEq _ _ _ _ _ _).mp hab).1
  -- the kernel is the origin together with the image of the roots
  have hset : ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point) =
      insert 0 (Set.range pt) := by
    ext P
    constructor
    · intro hP
      induction P with
      | zero => exact Set.mem_insert _ _
      | some x y h =>
        have hy := W.y_eq_zero_of_two_nsmul_eq_zero h hP
        subst hy
        have hx : W.f.eval x = 0 := by
          have := (W.equation_iff_eval_f_eq_sq x 0).mp h.1
          simpa using this
        exact Set.mem_insert_of_mem _ ⟨⟨x, hx⟩, rfl⟩
    · intro hP
      rcases Set.mem_insert_iff.mp hP with rfl | ⟨x, rfl⟩
      · exact zero_mem _
      · exact W.two_nsmul_some_eq_zero x.2
  calc Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker
      = ((nsmulAddMonoidHom (α := W.Point) 2).ker : Set W.Point).ncard :=
        Nat.card_coe_set_eq _
    _ = (insert 0 (Set.range pt)).ncard := by rw [hset]
    _ = (Set.range pt).ncard + 1 :=
        Set.ncard_insert_of_notMem (by intro ⟨x, hx⟩; exact Point.some_ne_zero _ hx)
    _ = Nat.card {x : K // W.f.eval x = 0} + 1 := by
        rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj]
        rfl

/-!
### Step 5: show that `im μ` is contained in the kernel of the norm map.

The norm `Algebra.norm K : W.A →* K` sends units to units, hence induces a homomorphism
`normM : W.M →* Units.modPow K 2` on square classes. We must show `normM ∘ μ = 1`.

Writing `f = (X - θ₁) * (X - θ₂) * (X - θ₃)` over a splitting field, the two cases are:

* if `f x ≠ 0`, then `N (x - θ) = ∏ᵢ (x - θᵢ) = f x = y²`, a square;
* if `f x = 0`, then `N (f' θ) = (f' x)²`, again a square.

Both are instances of `AdjoinRoot.norm_mk_eq_resultant`: the norm of `AdjoinRoot.mk g p` for monic
`g` is the resultant of `g` and `p`. `WeierstrassCurve.Affine.norm_mk_C_sub_X` and
`WeierstrassCurve.Affine.norm_mk_C_sub_X_add_fCofactor` (Step 1) deduce them from it by resultant
algebra; in the second case the factorization `f = fCofactor x * (X - C x)` splits the resultant
into two factors, each equal to `(W.fCofactor x).eval x = f' x`.

`AdjoinRoot.norm_mk_eq_resultant` is proved in `EllipticCurves.Mathlib.Basic`; it is a general fact
about `AdjoinRoot g` for monic `g` and looks worth upstreaming.
-/

end TwoTorsion

variable (L : Type*) [Field L] [Algebra K L]

/-- Nonsingularity of a `K`-point is preserved and reflected by base change to `L`. This is
`map_nonsingular` stated for `W⁄L`, so that the proof terms it produces mention the
base-changed curve in the `W⁄L` spelling. -/
lemma nonsingular_baseChange {x y : K} :
    (W⁄L).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y) ↔ W.Nonsingular x y :=
  W.map_nonsingular (algebraMap K L).injective x y

lemma baseChange_self : (W⁄K).toAffine = W := by
  change W.map (algebraMap K K) = W
  rw [show algebraMap K K = RingHom.id K from Algebra.algebraMap_self]
  exact W.map_id

section PointMap

variable [DecidableEq K] [DecidableEq L]

/-- Transport of points along an equality of Weierstrass curves. -/
def Point.congr {W₁ W₂ : Affine K} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

lemma Point.congr_zero {W₁ W₂ : Affine K} (h : W₁ = W₂) :
    Point.congr h (0 : W₁.Point) = 0 := by subst h; rfl

lemma Point.congr_some {W₁ W₂ : Affine K} (h : W₁ = W₂) {x y : K}
    (hp : W₁.Nonsingular x y) :
    Point.congr h (Point.some x y hp) = Point.some x y (h ▸ hp) := by subst h; rfl

/-- The base-change homomorphism on points, `E(K) →+ E(L)`: Mathlib's
`WeierstrassCurve.Affine.Point.map`, aligned with the plain base change `W⁄L` via
`baseChange_self`. -/
noncomputable def pointMap : W.Point →+ (W⁄L).toAffine.Point :=
  (Point.map (W' := W) (Algebra.ofId K L)).comp
    (Point.congr (W.baseChange_self).symm).toAddMonoidHom

lemma pointMap_zero : W.pointMap L 0 = 0 := by
  simp [pointMap, Point.congr_zero]

lemma pointMap_some {x y : K} (h : W.Nonsingular x y) :
    W.pointMap L (Point.some x y h) =
      Point.some (W' := (W⁄L).toAffine) (algebraMap K L x) (algebraMap K L y)
        ((W.nonsingular_baseChange L).mpr h) := by
  rw [pointMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Point.congr_some,
    Point.map_some]
  rfl

/-- The base change of points along a field extension `K → L` is injective. -/
lemma pointMap_injective : Function.Injective (W.pointMap L) := by
  rw [pointMap]
  exact (Point.map_injective _).comp (Point.congr _).injective

end PointMap

variable [DecidableEq K] [W.IsElliptic] [W.IsCharNeTwoNF]

/-- The size of the image of `μ` in terms of the rank and the rational 2-torsion:
`im μ ≅ E(K)/2E(K)`, which for a finitely generated `E(K)` has order
`2 ^ rank E(K) * #E(K)[2]`. -/
theorem card_range_μ [IsAddFG W.Point] :
    Nat.card (μ (W := W)).range =
      2 ^ Module.finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (μ (W := W))).toEquiv, ker_μ_eq,
    ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup,
    AddSubgroup.index_range_nsmul_of_fg _ two_ne_zero]


end WeierstrassCurve.Affine
