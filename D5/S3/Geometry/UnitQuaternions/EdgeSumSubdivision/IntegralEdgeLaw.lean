/- GID: D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For the form sum of squares plus t times the squared coordinate sum, two vertices of an iterated edge-sum face have equal norms exactly when neither label occurs in the address, and only then is the product of the norms a square. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The edge law for iterated edge-sum faces of the integer lattice

The root of the subdivision is the standard basis of `ℤ^ι`, and lengths are measured by the
integral quadratic form `∑ xᵢ² + t (∑ xᵢ)²` with a natural number `t`. The basis vectors have the
inner products `δᵢⱼ + t`, so a Euclidean model of the form turns the standard basis into a tame
tuple, and the gap law becomes an exact statement in integers. The product `N p * N q` of the two
norms of an edge lies strictly between `(p·q)²` and `(p·q + 1)²`, or it equals `(p·q + 1)²`, and
the second case occurs exactly on the edges whose two labels are absent from the address.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace

namespace D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw

open D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw

open private face_map linearIndependent_face inner_nonneg_face weaklyTame_of_tame
  face_sub_of_notMem from D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw

variable {ι : Type*} [Fintype ι]

/-- The symmetric bilinear form of the quadratic form `∑ xᵢ² + t (∑ xᵢ)²` on `ℤ^ι`. -/
def form (t : ℕ) (x y : ι → ℤ) : ℤ := ∑ i, x i * y i + t * (∑ i, x i) * ∑ i, y i

/-- A Euclidean model of the form with parameter `t`. One further coordinate records
`√t ∑ xᵢ`. -/
private noncomputable def realize (t : ℕ) : (ι → ℤ) →+ EuclideanSpace ℝ (Option ι) where
  toFun x := WithLp.toLp 2 fun o => o.elim (√t * ∑ i, (x i : ℝ)) fun i => (x i : ℝ)
  map_zero' := by ext o; cases o <;> simp
  map_add' x y := by ext o; cases o <;> simp [Finset.sum_add_distrib, mul_add]

private lemma inner_realize (t : ℕ) (x y : ι → ℤ) : ⟪realize t x, realize t y⟫_ℝ = form t x y := by
  simp only [realize, form, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fintype.sum_option, Option.elim]
  push_cast
  have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) t)
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · linear_combination ((∑ i, (x i : ℝ)) * ∑ i, (y i : ℝ)) * this

private lemma norm_realize_sq (t : ℕ) (x : ι → ℤ) : ‖realize t x‖ ^ 2 = form t x x := by
  rw [← real_inner_self_eq_norm_sq, inner_realize]

private lemma norm_realize_eq_iff (t : ℕ) (x y : ι → ℤ) :
    ‖realize t x‖ = ‖realize t y‖ ↔ form t x x = form t y y := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_realize_sq,
    norm_realize_sq, Int.cast_inj]

variable [DecidableEq ι]

/-- The standard basis of `ℤ^ι`, the root of the subdivision. -/
def standardRoot : ι → ι → ℤ := fun i => Pi.single i 1

private lemma form_standardRoot (t : ℕ) (i j : ι) :
    form t (standardRoot i) (standardRoot j) = (if i = j then 1 else 0) + t := by
  simp [form, standardRoot, Pi.single_apply, eq_comm]

private lemma realRoot_tame (t : ℕ) :
    LinearIndependent ℝ (fun i : ι => realize t (standardRoot i)) ∧
      Tame fun i : ι => realize t (standardRoot i) :=
  formRoot_tame (Nat.cast_nonneg t) fun i j => by
    rw [inner_realize, form_standardRoot]; push_cast; rfl

private lemma realize_face (t : ℕ) (w : List (Option ι)) (k : ι) :
    face (fun i : ι => realize t (standardRoot i)) w k = realize t (face standardRoot w k) :=
  congrFun (face_map (realize t) _ w) k

private lemma form_self_pos (t : ℕ) (w : List (Option ι)) [Nontrivial ι] (i : ι) :
    0 < form t (face standardRoot w i) (face standardRoot w i) := by
  have h := (linearIndependent_face (realRoot_tame (ι := ι) t).1 w).ne_zero i
  rw [realize_face] at h
  have h2 : (0 : ℝ) < form t (face standardRoot w i) (face standardRoot w i) := by
    rw [← norm_realize_sq]; positivity
  exact_mod_cast h2

/-- **The edge law on `ℤ^ι`.** Let `p, q` be the vertices with labels `i ≠ j` of the face at the
address `w`, let `N x = form t x x` and `D = form t p q`. Then `D ≥ 0`. The norms are equal exactly
when neither label occurs in the address. For equal norms `p - q = (-1) ^ c (eᵢ - eⱼ)`, where `c`
is the number of central letters in the address, and `N p * N q = (D + 1)²`. For different norms
`D² < N p * N q < (D + 1)²`. So `N p * N q` is a perfect square exactly for equal norms. -/
theorem form_edge_law (t : ℕ) (w : List (Option ι)) {i j : ι} (hij : i ≠ j) :
    let p := face standardRoot w i
    let q := face standardRoot w j
    0 ≤ form t p q ∧
    (form t p p = form t q q ↔ some i ∉ w ∧ some j ∉ w) ∧
    (form t p p = form t q q →
      p - q = (-1 : ℤ) ^ w.count none • (standardRoot i - standardRoot j) ∧
      form t p p * form t q q = (form t p q + 1) ^ 2) ∧
    (form t p p ≠ form t q q →
      form t p q ^ 2 < form t p p * form t q q ∧
      form t p p * form t q q < (form t p q + 1) ^ 2) ∧
    (IsSquare (form t p p * form t q q) ↔ form t p p = form t q q) := by
  intro p q
  obtain ⟨hli, hT⟩ := realRoot_tame (ι := ι) t
  have hroot : ‖realize t (standardRoot i)‖ = ‖realize t (standardRoot j)‖ := by
    rw [norm_realize_eq_iff, form_standardRoot, form_standardRoot]; simp
  have hint : ∀ i j : ι, ∃ z : ℤ,
      ⟪realize t (standardRoot i), realize t (standardRoot j)⟫_ℝ = z :=
    fun i j => ⟨_, inner_realize t _ _⟩
  have hD : (0 : ℝ) ≤ form t p q := by
    have := inner_nonneg_face hT.inner_nonneg w i j
    rwa [realize_face, realize_face, inner_realize] at this
  have hA := norm_realize_sq t p
  have hB := norm_realize_sq t q
  have hsq := (weaklyTame_square_law hli (weaklyTame_of_tame hT) hint w hij).1
  have hg := tame_gap hli hT w hij
  simp only [realize_face] at hsq hg
  change ((∃ z : ℤ, ‖realize t p‖ ^ 2 * ‖realize t q‖ ^ 2 = (z : ℝ) ^ 2) ↔
    ‖realize t p‖ = ‖realize t q‖) at hsq
  change (_ → ‖realize t p‖ = ‖realize t q‖ ∧ _ ∧ ‖realize t p‖ * ‖realize t q‖ -
      ⟪realize t p, realize t q⟫_ℝ = 1) ∧
    (_ → ‖realize t p‖ ≠ ‖realize t q‖ ∧ 0 < ‖realize t p‖ * ‖realize t q‖ -
      ⟪realize t p, realize t q⟫_ℝ ∧ ‖realize t p‖ * ‖realize t q‖ -
      ⟪realize t p, realize t q⟫_ℝ < 1) at hg
  rw [inner_realize] at hg
  have hiff : form t p p = form t q q ↔ some i ∉ w ∧ some j ∉ w := by
    rw [← norm_realize_eq_iff]
    exact ⟨fun heq => by_contra fun hn => (hg.2 fun h => hn h.2).1 heq,
      fun h => (hg.1 ⟨hroot, h⟩).1⟩
  refine ⟨by exact_mod_cast hD, hiff,
    fun heq => ⟨face_sub_of_notMem w (hiff.mp heq).1 (hiff.mp heq).2, ?_⟩, fun hne => ?_, ?_⟩
  · have h1 := (hg.1 ⟨hroot, hiff.mp heq⟩).2.2
    have h2 : (form t p p : ℝ) * form t q q = (form t p q + 1) ^ 2 := by
      rw [← hA, ← hB, ← mul_pow, sub_eq_iff_eq_add'.mp h1]
    exact_mod_cast h2
  · obtain ⟨-, h0, h1⟩ := hg.2 fun h => hne (hiff.mpr h.2)
    have hnn : 0 ≤ ‖realize t p‖ * ‖realize t q‖ := by positivity
    have h2 : (form t p q : ℝ) ^ 2 < form t p p * form t q q := by
      rw [← hA, ← hB, ← mul_pow]
      exact pow_lt_pow_left₀ (by linarith) hD two_ne_zero
    have h3 : (form t p p : ℝ) * form t q q < (form t p q + 1) ^ 2 := by
      rw [← hA, ← hB, ← mul_pow]
      exact pow_lt_pow_left₀ (by linarith) hnn two_ne_zero
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  · rw [← norm_realize_eq_iff, ← hsq, hA, hB, isSquare_iff_exists_sq]
    exact exists_congr fun z => by exact_mod_cast Iff.rfl

end D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw
