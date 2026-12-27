/- GID: D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: If every edge of squared length above two is a cone edge, then on all iterated edge-sum children the norm product minus the inner product of two vertices is at most one, with equality exactly for equal norms and squared distance two. -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The gap law for iterated edge-sum subdivision

A tuple `v` of vectors in a real inner product space has a central child `(S - vᵢ)ᵢ`, with `S` the
sum of the tuple, and one corner child for every label `j`, which keeps `vⱼ` and replaces every
other `vᵢ` by `vᵢ + vⱼ`. For triples these are the four triangles of the edge-sum subdivision. An
address is a word in the letters `none` (central) and `some j` (corner). The gap of an edge
`{p, q}` is `|p||q| - p·q`.

A tuple is weakly tame if every edge `d = vᵢ - vⱼ` of squared length above two has the whole tuple
in one of the two cones `√(|d|² - 2) |y| ≤ ± d·y`. Weak tameness passes to every child. A corner
child of label `j` has the differences `vᵢ` along the edges at `j`, so the point to prove is that
the tuple lies in the cone of `vᵢ` if `|vᵢ|² > 2`. The inner products of such a vector with the
tuple are nonnegative, and the rest follows from the invariance of the Gram determinant under
`(x, y) ↦ (x - y, y)`. On an edge of squared length at most two, the gap is at most one because it
equals `(|p - q|² - (|p| - |q|)²) / 2`. On a longer edge the cone condition gives a strict
inequality.

If the tuple is linearly independent and its inner products are integers, the gap law decides when
the product of the two squared norms of an edge is a perfect square: this happens exactly for equal
norms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace

namespace D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw

section Subdivision

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]

/-- The children of a labelled tuple. The central child `none` replaces `v i` by `S - v i`,
where `S` is the sum of the tuple. The corner child `some j` keeps `v j` and replaces every
other `v i` by `v i + v j`. -/
def child (v : ι → M) : Option ι → ι → M
  | none => fun i => (∑ k, v k) - v i
  | some j => fun i => if i = j then v j else v i + v j

/-- The tuple at the address `w`, whose letters are applied from left to right. -/
def face (v : ι → M) (w : List (Option ι)) : ι → M := w.foldl child v

@[simp] private lemma face_nil (v : ι → M) : face v [] = v := rfl

@[simp] private lemma face_cons (v : ι → M) (a : Option ι) (w : List (Option ι)) :
    face v (a :: w) = face (child v a) w := rfl

private lemma face_append (v : ι → M) (w u : List (Option ι)) :
    face v (w ++ u) = face (face v w) u := List.foldl_append

private lemma child_map {M' : Type*} [AddCommGroup M'] (f : M →+ M') (v : ι → M) (a : Option ι) :
    child (fun i => f (v i)) a = fun i => f (child v a i) := by
  cases a with
  | none => funext i; simp [child, map_sum]
  | some j => funext i; by_cases h : i = j <;> simp [child, h]

private lemma face_map {M' : Type*} [AddCommGroup M'] (f : M →+ M') (v : ι → M)
    (w : List (Option ι)) : face (fun i => f (v i)) w = fun i => f (face v w i) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => rw [face_cons, face_cons, child_map, ih]

/-- An additive submonoid containing a tuple contains its children. -/
private lemma child_mem (P : AddSubmonoid M) {v : ι → M} (h : ∀ k, v k ∈ P) (a : Option ι)
    (i : ι) : child v a i ∈ P := by
  cases a with
  | none =>
    have : child v none i = ∑ k ∈ Finset.univ.erase i, v k := by
      simp only [child]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
    rw [this]
    exact P.sum_mem fun k _ => h k
  | some j =>
    by_cases hij : i = j
    · simpa [child, hij] using h j
    · simpa [child, hij] using P.add_mem (h i) (h j)

/-- A homomorphism that vanishes on a child vanishes on the parent. -/
private lemma map_eq_zero_of_child [Nontrivial ι] {M' : Type*} [AddCommGroup M']
    [HasUniqueDiv M'] (f : M →+ M') {v : ι → M} {a : Option ι}
    (h : ∀ i, f (child v a i) = 0) (i : ι) : f (v i) = 0 := by
  cases a with
  | some j =>
    have hj : f (v j) = 0 := by simpa [child] using h j
    by_cases hij : i = j
    · rw [hij, hj]
    · simpa [child, hij, hj] using h i
  | none =>
    have hS : ∀ k, f (v k) = ∑ l, f (v l) := fun k => by
      have := h k
      simp only [child, map_sub, map_sum, sub_eq_zero] at this
      exact this.symm
    have hcard : (Fintype.card ι - 1) • f (v i) = 0 := by
      have h1 : Fintype.card ι • f (v i) = f (v i) := by
        conv_rhs => rw [hS i]
        rw [Finset.sum_congr rfl (fun k _ => (hS k).trans (hS i).symm), Finset.sum_const,
          Finset.card_univ]
      have h2 : Fintype.card ι = (Fintype.card ι - 1) + 1 :=
        (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm
      rw [h2, add_smul, one_smul] at h1
      simpa using h1
    have hne : Fintype.card ι - 1 ≠ 0 := by
      have := Fintype.one_lt_card (α := ι)
      omega
    exact (nsmul_eq_zero_iff_right hne).mp hcard

private lemma map_eq_zero_of_face [Nontrivial ι] {M' : Type*} [AddCommGroup M']
    [HasUniqueDiv M'] (f : M →+ M') (w : List (Option ι)) {v : ι → M}
    (h : ∀ i, f (face v w i) = 0) (i : ι) : f (v i) = 0 := by
  induction w generalizing v i with
  | nil => exact h i
  | cons a w ih => exact map_eq_zero_of_child f (a := a) (fun k => ih h k) i

/-- Children of linearly independent tuples of length at least two are linearly independent. -/
private lemma linearIndependent_child [Nontrivial ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : ι → E} (hv : LinearIndependent ℝ v) (a : Option ι) :
    LinearIndependent ℝ (child v a) := by
  rw [linearIndependent_iff_card_eq_finrank_span] at hv ⊢
  suffices hspan : Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range (child v a)) by
    rw [hv, Set.finrank, Set.finrank, hspan]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : HasUniqueDiv (E ⧸ Submodule.span ℝ (Set.range (child v a))) :=
      ⟨fun n hn x y h => by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      apply smul_right_injective _ hn'
      simpa only [Nat.cast_smul_eq_nsmul] using h⟩
    have h := map_eq_zero_of_child
      (Submodule.mkQ (Submodule.span ℝ (Set.range (child v a)))).toAddMonoidHom (v := v) (a := a)
      (fun k => by
        simpa using Submodule.subset_span (Set.mem_range_self k)) i
    simpa using h
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact child_mem (Submodule.span ℝ (Set.range v)).toAddSubmonoid
      (fun k => Submodule.subset_span (Set.mem_range_self k)) a i

private lemma linearIndependent_face [Nontrivial ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : ι → E} (hv : LinearIndependent ℝ v) (w : List (Option ι)) :
    LinearIndependent ℝ (face v w) := by
  induction w generalizing v with
  | nil => exact hv
  | cons a w ih => exact ih (linearIndependent_child hv a)

end Subdivision

section Cones

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cone `d · y ≥ √(max 0 (N d - 2)) |y|` attached to a difference vector `d`. -/
def forwardCone (d : E) : Set E := {y | √(max 0 (‖d‖ ^ 2 - 2)) * ‖y‖ ≤ ⟪d, y⟫_ℝ}

/-- All vectors of the tuple lie in the cone of `v i - v j`, or all lie in the opposite cone. -/
def ConeEdge (v : ι → E) (i j : ι) : Prop :=
  (∀ k, v k ∈ forwardCone (v i - v j)) ∨ ∀ k, v k ∈ forwardCone (v j - v i)

/-- The reflection in `v i - v j` exchanges `v i` and `v j`, fixes the other vectors, and
`v i - v j` has squared norm two. -/
def MirrorEdge (v : ι → E) (i j : ι) : Prop :=
  ‖v i - v j‖ ^ 2 = 2 ∧ ‖v i‖ = ‖v j‖ ∧ ∀ k, k ≠ i → k ≠ j → ⟪v i - v j, v k⟫_ℝ = 0

/-- All inner products are nonnegative and every edge is a mirror edge or a cone edge. -/
structure Tame (v : ι → E) : Prop where
  inner_nonneg : ∀ i j, 0 ≤ ⟪v i, v j⟫_ℝ
  mirror_or_cone : ∀ i j, i ≠ j → MirrorEdge v i j ∨ ConeEdge v i j

/-- Every edge whose squared length exceeds two is a cone edge. Shorter edges carry no
condition. -/
def WeaklyTame (v : ι → E) : Prop := ∀ i j, 2 < ‖v i - v j‖ ^ 2 → ConeEdge v i j

/-- Every tame tuple is weakly tame. -/
private lemma weaklyTame_of_tame {v : ι → E} (hv : Tame v) : WeaklyTame v := fun i j h =>
  (hv.mirror_or_cone i j (by rintro rfl; norm_num at h)).resolve_left fun hm => by
    linarith [hm.1]

/-- The cone is an additive submonoid by the triangle inequality. -/
private def coneMonoid (d : E) : AddSubmonoid E where
  carrier := forwardCone d
  zero_mem' := by simp [forwardCone]
  add_mem' {y z} hy hz := by
    simp only [forwardCone, Set.mem_ofPred_eq, inner_add_right] at hy hz ⊢
    nlinarith [mul_le_mul_of_nonneg_left (norm_add_le y z)
      (Real.sqrt_nonneg (max 0 (‖d‖ ^ 2 - 2)))]

private lemma two_mul_gap (p q : E) :
    2 * (‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ) = ‖p - q‖ ^ 2 - (‖p‖ - ‖q‖) ^ 2 := by
  rw [norm_sub_sq_real]; ring

private lemma gap_pos {p q : E} (h : LinearIndependent ℝ ![p, q]) :
    0 < ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ := by
  rw [sub_pos, inner_lt_norm_mul_iff_real]
  intro heq
  have := LinearIndependent.pair_iff.mp h ‖q‖ (-‖p‖) (by rw [heq, neg_smul, add_neg_cancel])
  have hp : p = 0 := by simpa using this.2
  exact h.ne_zero 0 (by simpa using hp)

/-- On an edge of squared length above two the cone condition alone makes the gap less than one. -/
private lemma long_cone_gap {p q : E} (hs : 2 < ‖p - q‖ ^ 2) (hq : q ∈ forwardCone (p - q)) :
    ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ < 1 := by
  have hg := two_mul_gap p q
  simp only [forwardCone, Set.mem_ofPred_eq, inner_sub_left, real_inner_self_eq_norm_sq] at hq
  rw [max_eq_right (by linarith)] at hq
  have h0 := Real.sqrt_nonneg (‖p - q‖ ^ 2 - 2)
  have h2 := Real.sq_sqrt (show 0 ≤ ‖p - q‖ ^ 2 - 2 by linarith)
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ‖p‖ - ‖q‖ - √(‖p - q‖ ^ 2 - 2) := by
    by_contra h; push Not at h
    nlinarith [norm_nonneg q]
  nlinarith

/-- If `q` lies in the cone of `p - q`, then `|p| > |q| + κ(p-q)`. -/
private lemma norm_gt_of_cone {p q : E} (h : LinearIndependent ℝ ![p, q])
    (hq : q ∈ forwardCone (p - q)) : ‖q‖ + √(max 0 (‖p - q‖ ^ 2 - 2)) < ‖p‖ := by
  have hpos := gap_pos h
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (by simpa using h.ne_zero 1)
  simp only [forwardCone, Set.mem_ofPred_eq, inner_sub_left, real_inner_self_eq_norm_sq] at hq
  have : (‖q‖ + √(max 0 (‖p - q‖ ^ 2 - 2))) * ‖q‖ < ‖p‖ * ‖q‖ := by nlinarith
  exact lt_of_mul_lt_mul_right this hq0.le

private lemma cone_gap {p q : E} (h : LinearIndependent ℝ ![p, q])
    (hq : q ∈ forwardCone (p - q)) : ‖p‖ ≠ ‖q‖ ∧ ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ < 1 := by
  have h1 := norm_gt_of_cone h hq
  have h0 := Real.sqrt_nonneg (max 0 (‖p - q‖ ^ 2 - 2))
  have hs := Real.sq_sqrt (le_max_left 0 (‖p - q‖ ^ 2 - 2))
  have hm := le_max_right 0 (‖p - q‖ ^ 2 - 2)
  have hg := two_mul_gap p q
  refine ⟨by intro heq; linarith, ?_⟩
  nlinarith

private lemma pair_independent {v : ι → E} (hli : LinearIndependent ℝ v) {i j : ι}
    (hij : i ≠ j) : LinearIndependent ℝ ![v i, v j] := by
  have h := hli.comp ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
  have e : v ∘ ![i, j] = ![v i, v j] := by funext a; fin_cases a <;> rfl
  rwa [e] at h

private lemma coneEdge_gap {v : ι → E} (hli : LinearIndependent ℝ v) {i j : ι} (hij : i ≠ j)
    (h : ConeEdge v i j) : ‖v i‖ ≠ ‖v j‖ ∧ ‖v i‖ * ‖v j‖ - ⟪v i, v j⟫_ℝ < 1 := by
  rcases h with h | h
  · exact cone_gap (pair_independent hli hij) (h j)
  · have := cone_gap (pair_independent hli hij.symm) (h i)
    rw [real_inner_comm, mul_comm]
    exact ⟨this.1.symm, this.2⟩

/-- In a weakly tame tuple a vector of squared length above two has nonnegative inner products
with all vectors of the tuple. -/
private lemma inner_nonneg_of_long {v : ι → E} (hv : WeaklyTame v) {i : ι} (hs : 2 < ‖v i‖ ^ 2)
    (k : ι) : 0 ≤ ⟪v i, v k⟫_ℝ := by
  have hd := norm_sub_sq_real (v i) (v k)
  rcases le_or_gt (‖v i - v k‖ ^ 2) 2 with h | h
  · nlinarith [sq_nonneg ‖v k‖]
  rcases hv i k h with h | h
  · have := (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans (h k)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at this
    nlinarith [sq_nonneg ‖v k‖]
  · have := (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans (h i)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at this
    nlinarith [sq_nonneg ‖v i‖]

/-- Each vector of a weakly tame tuple lies in the cone of every vector with which it has a
nonnegative inner product. -/
private lemma mem_forwardCone_vertex {v : ι → E} (hv : WeaklyTame v) {i k : ι}
    (hnn : 0 ≤ ⟪v i, v k⟫_ℝ) : v k ∈ forwardCone (v i) := by
  simp only [forwardCone, Set.mem_ofPred_eq]
  rcases le_or_gt (‖v i‖ ^ 2) 2 with hs | hs
  · rw [max_eq_left (by linarith), Real.sqrt_zero, zero_mul]; exact hnn
  rw [max_eq_right (by linarith)]
  apply le_of_sq_le_sq _ hnn
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hk : ⟪v i - v k, v k⟫_ℝ = ⟪v i, v k⟫_ℝ - ‖v k‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hd := norm_sub_sq_real (v i) (v k)
  have key : (‖v i - v k‖ ^ 2 - 2) * ‖v k‖ ^ 2 ≤ ⟪v i - v k, v k⟫_ℝ ^ 2 := by
    rcases le_or_gt (‖v i - v k‖ ^ 2) 2 with hs' | hs'
    · nlinarith [sq_nonneg ‖v k‖, sq_nonneg ⟪v i - v k, v k⟫_ℝ]
    have hsq : √(‖v i - v k‖ ^ 2 - 2) ^ 2 = ‖v i - v k‖ ^ 2 - 2 := Real.sq_sqrt (by linarith)
    rw [← hsq, ← mul_pow]
    have h0 : 0 ≤ √(‖v i - v k‖ ^ 2 - 2) * ‖v k‖ := by positivity
    rcases hv i k hs' with h | h
    · have := h k
      simp only [forwardCone, Set.mem_ofPred_eq] at this
      rw [max_eq_right (by linarith)] at this
      exact pow_le_pow_left₀ h0 this 2
    · have := h k
      simp only [forwardCone, Set.mem_ofPred_eq] at this
      rw [norm_sub_rev, max_eq_right (by linarith), ← neg_sub (v i) (v k), inner_neg_left] at this
      rw [← neg_sq ⟪v i - v k, v k⟫_ℝ]
      exact pow_le_pow_left₀ h0 this 2
  rw [hk, hd] at key
  nlinarith

variable [Fintype ι] [DecidableEq ι]

private lemma child_sub_of_notMem {M : Type*} [AddCommGroup M] {v : ι → M} {a : Option ι}
    {i j : ι} (hi : a ≠ some i) (hj : a ≠ some j) :
    child v a i - child v a j = v i - v j ∨ child v a i - child v a j = -(v i - v j) := by
  cases a with
  | none => right; simp [child]
  | some l =>
    have hi' : i ≠ l := fun h => hi (by rw [h])
    have hj' : j ≠ l := fun h => hj (by rw [h])
    left; simp [child, hi', hj']

private lemma child_sub_of_right {M : Type*} [AddCommGroup M] {v : ι → M} {i j : ι}
    (hij : i ≠ j) : child v (some j) i - child v (some j) j = v i := by
  simp [child, hij]

private lemma inner_nonneg_child {v : ι → E} (hv : ∀ i j, 0 ≤ ⟪v i, v j⟫_ℝ) (a : Option ι)
    (i j : ι) : 0 ≤ ⟪child v a i, child v a j⟫_ℝ := by
  let P (x : E) : AddSubmonoid E :=
    { carrier := {y | 0 ≤ ⟪x, y⟫_ℝ}
      zero_mem' := by simp
      add_mem' := fun {y z} hy hz => by
        simp only [Set.mem_ofPred_eq, inner_add_right] at hy hz ⊢; linarith }
  have h1 : ∀ k, child v a j ∈ P (v k) := fun k => child_mem (P (v k)) (hv k) a j
  have h2 : child v a i ∈ P (child v a j) := child_mem (P (child v a j)) (fun k => by
    change 0 ≤ ⟪child v a j, v k⟫_ℝ
    rw [real_inner_comm]; exact h1 k) a i
  rw [real_inner_comm]; exact h2

private lemma coneEdge_child_of_notMem {v : ι → E} {a : Option ι} {i j : ι}
    (hi : a ≠ some i) (hj : a ≠ some j) (h : ConeEdge v i j) : ConeEdge (child v a) i j := by
  have H (d : E) (hd : ∀ k, v k ∈ forwardCone d) (k : ι) : child v a k ∈ forwardCone d :=
    child_mem (coneMonoid d) hd a k
  rcases child_sub_of_notMem hi hj (v := v) with e | e
  · have e' : child v a j - child v a i = v j - v i := by rw [← neg_sub, e, neg_sub]
    unfold ConeEdge
    rw [e, e']
    exact h.imp (H _) (H _)
  · have e' : child v a j - child v a i = v i - v j := by rw [← neg_sub, e, neg_neg]
    unfold ConeEdge
    rw [e, e', neg_sub]
    exact (Or.symm h).imp (H _) (H _)

private lemma coneEdge_child_of_mem {v : ι → E} (hv : WeaklyTame v) {a : Option ι} {i j : ι}
    (hij : i ≠ j) (hi : a = some i → ∀ k, 0 ≤ ⟪v j, v k⟫_ℝ)
    (hj : a = some j → ∀ k, 0 ≤ ⟪v i, v k⟫_ℝ) (h : a = some i ∨ a = some j) :
    ConeEdge (child v a) i j := by
  have H (l : ι) (hl : ∀ k, 0 ≤ ⟪v l, v k⟫_ℝ) (k : ι) : child v a k ∈ forwardCone (v l) :=
    child_mem (coneMonoid (v l)) (fun m => mem_forwardCone_vertex hv (hl m)) a k
  rcases h with rfl | rfl
  · right; rw [child_sub_of_right hij.symm]; exact H j (hi rfl)
  · left; rw [child_sub_of_right hij]; exact H i (hj rfl)

private lemma weaklyTame_child {v : ι → E} (hv : WeaklyTame v) (a : Option ι) :
    WeaklyTame (child v a) := by
  intro i j hlong
  have hij : i ≠ j := by rintro rfl; norm_num at hlong
  by_cases ha : a = some i ∨ a = some j
  · refine coneEdge_child_of_mem hv hij ?_ ?_ ha
    · rintro rfl
      rw [norm_sub_rev, child_sub_of_right hij.symm] at hlong
      exact inner_nonneg_of_long hv hlong
    · rintro rfl
      rw [child_sub_of_right hij] at hlong
      exact inner_nonneg_of_long hv hlong
  rw [not_or] at ha
  apply coneEdge_child_of_notMem ha.1 ha.2
  apply hv i j
  rcases child_sub_of_notMem ha.1 ha.2 (v := v) with e | e
  · rwa [e] at hlong
  · rwa [e, norm_neg] at hlong

private lemma weaklyTame_face {v : ι → E} (hv : WeaklyTame v) (w : List (Option ι)) :
    WeaklyTame (face v w) := by
  induction w generalizing v with
  | nil => exact hv
  | cons a w ih => exact ih (weaklyTame_child hv a)

private lemma inner_nonneg_face {v : ι → E} (hv : ∀ i j, 0 ≤ ⟪v i, v j⟫_ℝ)
    (w : List (Option ι)) : ∀ i j, 0 ≤ ⟪face v w i, face v w j⟫_ℝ := by
  induction w generalizing v with
  | nil => exact hv
  | cons a w ih => exact ih (inner_nonneg_child hv a)

private lemma mirrorEdge_child {v : ι → E} {a : Option ι} {i j : ι} (hij : i ≠ j)
    (hi : a ≠ some i) (hj : a ≠ some j) (h : MirrorEdge v i j) :
    MirrorEdge (child v a) i j := by
  obtain ⟨h2, hn, h0⟩ := h
  have hsum : ⟪v i - v j, v i + v j⟫_ℝ = 0 := by
    rw [real_inner_comm, real_inner_add_sub_eq_zero_iff]; exact hn
  have hS : ⟪v i - v j, ∑ k, v k⟫_ℝ = 0 := by
    rw [inner_sum, Finset.sum_eq_add i j hij (fun k _ hk => h0 k hk.1 hk.2) (by simp) (by simp),
      ← inner_add_right, hsum]
  have hother : ∀ k, k ≠ i → k ≠ j → ⟪v i - v j, child v a k⟫_ℝ = 0 := by
    intro k hki hkj
    cases a with
    | none => simp only [child, inner_sub_right _ (∑ l, v l), hS, h0 k hki hkj, sub_zero]
    | some l =>
      have hil : l ≠ i := fun e => hi (by rw [e])
      have hjl : l ≠ j := fun e => hj (by rw [e])
      by_cases hkl : k = l
      · simp only [child, hkl, ite_true, h0 l hil hjl]
      · simp only [child, hkl, ite_false, inner_add_right, h0 l hil hjl, h0 k hki hkj, add_zero]
  have hends : ⟪v i - v j, child v a i + child v a j⟫_ℝ = 0 := by
    cases a with
    | none =>
      have : child v none i + child v none j = (∑ l, v l) + (∑ l, v l) - (v i + v j) := by
        simp only [child]; abel
      rw [this, inner_sub_right, inner_add_right, hS, hsum]; simp
    | some l =>
      have hil : l ≠ i := fun e => hi (by rw [e])
      have hjl : l ≠ j := fun e => hj (by rw [e])
      have : child v (some l) i + child v (some l) j = (v i + v j) + (v l + v l) := by
        simp only [child, hil.symm, hjl.symm, ite_false]; abel
      rw [this, inner_add_right _ (v i + v j), inner_add_right _ (v l), hsum, h0 l hil hjl]; simp
  have hnorm : ‖child v a i‖ = ‖child v a j‖ := by
    rw [← real_inner_add_sub_eq_zero_iff, real_inner_comm]
    rcases child_sub_of_notMem hi hj (v := v) with e | e
    · rw [e, hends]
    · rw [e, inner_neg_left, hends, neg_zero]
  refine ⟨?_, hnorm, fun k hki hkj => ?_⟩
  · rcases child_sub_of_notMem hi hj (v := v) with e | e
    · rw [e, h2]
    · rw [e, norm_neg, h2]
  · rcases child_sub_of_notMem hi hj (v := v) with e | e
    · rw [e, hother k hki hkj]
    · rw [e, inner_neg_left, hother k hki hkj, neg_zero]

/-- An edge whose labels do not occur in the address keeps its difference vector up to the sign
`(-1) ^ c`, where `c` is the number of central letters. -/
private lemma face_sub_of_notMem {M : Type*} [AddCommGroup M] {v : ι → M} {i j : ι}
    (w : List (Option ι)) (hi : some i ∉ w) (hj : some j ∉ w) :
    face v w i - face v w j = (-1 : ℤ) ^ w.count none • (v i - v j) := by
  induction w generalizing v with
  | nil => simp
  | cons a w ih =>
    rw [List.mem_cons, not_or] at hi hj
    rw [face_cons, ih hi.2 hj.2]
    cases a with
    | none =>
      have h : child v none i - child v none j = (-1 : ℤ) • (v i - v j) := by
        simp only [child]; module
      rw [h, List.count_cons_self, pow_succ, mul_smul]
    | some l =>
      have hil : i ≠ l := fun h => hi.1 (by rw [h])
      have hjl : j ≠ l := fun h => hj.1 (by rw [h])
      have h : child v (some l) i - child v (some l) j = v i - v j := by simp [child, hil, hjl]
      rw [h, List.count_cons_of_ne (by simp)]

private lemma mirrorEdge_face {v : ι → E} {i j : ι} (hij : i ≠ j) (w : List (Option ι))
    (hi : some i ∉ w) (hj : some j ∉ w) (h : MirrorEdge v i j) : MirrorEdge (face v w) i j := by
  induction w generalizing v with
  | nil => exact h
  | cons a w ih =>
    rw [List.mem_cons, not_or] at hi hj
    exact ih hi.2 hj.2 (mirrorEdge_child hij (Ne.symm hi.1) (Ne.symm hj.1) h)

private lemma coneEdge_face {v : ι → E} (hv : WeaklyTame v)
    (hnn : ∀ i j, 0 ≤ ⟪v i, v j⟫_ℝ) {i j : ι} (hij : i ≠ j)
    (w : List (Option ι)) (h : ConeEdge v i j ∨ some i ∈ w ∨ some j ∈ w) :
    ConeEdge (face v w) i j := by
  induction w generalizing v with
  | nil => simpa using h
  | cons a w ih =>
    apply ih (weaklyTame_child hv a) (inner_nonneg_child hnn a)
    by_cases ha : a = some i ∨ a = some j
    · exact Or.inl (coneEdge_child_of_mem hv hij (fun _ => hnn j) (fun _ => hnn i) ha)
    · have ha' := not_or.mp ha
      rcases h with h | h | h
      · exact Or.inl (coneEdge_child_of_notMem ha'.1 ha'.2 h)
      · exact Or.inr (Or.inl ((List.mem_cons.mp h).resolve_left (Ne.symm ha'.1)))
      · exact Or.inr (Or.inr ((List.mem_cons.mp h).resolve_left (Ne.symm ha'.2)))

end Cones

section EdgeGap

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gap law, general form.** If every edge of squared length above two is a cone edge, then each
pair `p, q` of vertices of every iterated child satisfies `|p||q| - p·q ≤ 1`, with equality exactly
for equal norms and squared distance two. For a linearly independent root and different labels the
gap is positive. -/
theorem weaklyTame_gap {v : ι → E} (hv : WeaklyTame v) (w : List (Option ι)) (i j : ι) :
    let p := face v w i
    let q := face v w j
    ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ ≤ 1 ∧
      (‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ = 1 ↔ ‖p‖ = ‖q‖ ∧ ‖p - q‖ ^ 2 = 2) ∧
      (LinearIndependent ℝ v → i ≠ j → 0 < ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ) := by
  intro p q
  have h2 := two_mul_gap p q
  rw [← and_assoc]
  refine ⟨?_, fun hli hij => ?_⟩
  · rcases le_or_gt (‖p - q‖ ^ 2) 2 with hs | hs
    · refine ⟨by nlinarith [sq_nonneg (‖p‖ - ‖q‖)], fun h => ?_, fun h => ?_⟩
      · have h0 : (‖p‖ - ‖q‖) ^ 2 = 0 := by nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
        exact ⟨sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0), by nlinarith⟩
      · rw [h.1, sub_self, h.2] at h2
        rw [h.1]
        linarith
    · have hlt : ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ < 1 := by
        rcases weaklyTame_face hv w i j hs with h | h
        · exact long_cone_gap hs (h j)
        · rw [real_inner_comm, mul_comm]
          exact long_cone_gap (by rwa [norm_sub_rev]) (h i)
      exact ⟨hlt.le, fun h => absurd h hlt.ne, fun h => absurd h.2 hs.ne'⟩
  · have : Nontrivial ι := ⟨i, j, hij⟩
    exact gap_pos (pair_independent (linearIndependent_face hli w) hij)

/-- The inner products of a child are integers if those of the parent are. -/
private lemma integral_child {v : ι → E} (h : ∀ i j, ∃ z : ℤ, ⟪v i, v j⟫_ℝ = z) (a : Option ι)
    (i j : ι) : ∃ z : ℤ, ⟪child v a i, child v a j⟫_ℝ = z := by
  let P (x : E) : AddSubmonoid E :=
    { carrier := {y | ∃ z : ℤ, ⟪x, y⟫_ℝ = z}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro y y' ⟨z, hz⟩ ⟨z', hz'⟩
        exact ⟨z + z', by rw [inner_add_right, hz, hz']; push_cast; rfl⟩ }
  have h1 : ∀ k, child v a j ∈ P (v k) := fun k => child_mem (P (v k)) (h k) a j
  have h2 : child v a i ∈ P (child v a j) := child_mem (P (child v a j)) (fun k => by
    change ∃ z : ℤ, ⟪child v a j, v k⟫_ℝ = z
    rw [real_inner_comm]; exact h1 k) a i
  rw [real_inner_comm]; exact h2

private lemma integral_face {v : ι → E} (h : ∀ i j, ∃ z : ℤ, ⟪v i, v j⟫_ℝ = z)
    (w : List (Option ι)) (i j : ι) : ∃ z : ℤ, ⟪face v w i, face v w j⟫_ℝ = z := by
  induction w generalizing v with
  | nil => exact h i j
  | cons a w ih => exact ih (integral_child h a)

/-- **Square law, general form.** Let the root be linearly independent and weakly tame, with
integral inner products. Then the product of the two squared norms of an edge of an iterated child
is a perfect square exactly when the norms are equal, and in this case the edge has squared length
two and the product is `(p·q + 1)²`. -/
theorem weaklyTame_square_law {v : ι → E} (hli : LinearIndependent ℝ v) (hv : WeaklyTame v)
    (hint : ∀ i j, ∃ z : ℤ, ⟪v i, v j⟫_ℝ = z) (w : List (Option ι)) {i j : ι} (hij : i ≠ j) :
    let p := face v w i
    let q := face v w j
    ((∃ z : ℤ, ‖p‖ ^ 2 * ‖q‖ ^ 2 = (z : ℝ) ^ 2) ↔ ‖p‖ = ‖q‖) ∧
      (‖p‖ = ‖q‖ → ‖p - q‖ ^ 2 = 2 ∧ ‖p‖ ^ 2 * ‖q‖ ^ 2 = (⟪p, q⟫_ℝ + 1) ^ 2) := by
  intro p q
  obtain ⟨hle, hone, hpos⟩ := weaklyTame_gap hv w i j
  replace hpos := hpos hli hij
  change 0 < ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ at hpos
  change ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ ≤ 1 at hle
  change ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ = 1 ↔ ‖p‖ = ‖q‖ ∧ ‖p - q‖ ^ 2 = 2 at hone
  obtain ⟨D, hD⟩ := integral_face hint w i j
  change ⟪p, q⟫_ℝ = D at hD
  obtain ⟨A, hA⟩ := integral_face hint w i i
  change ⟪p, p⟫_ℝ = A at hA
  rw [hD] at hpos hle hone ⊢
  have key : ∀ z : ℤ, ‖p‖ * ‖q‖ = z → ‖p‖ * ‖q‖ - D = 1 := by
    intro z hz
    rw [hz] at hpos hle ⊢
    have h1 : 0 < z - D := by exact_mod_cast hpos
    have h2 : z - D ≤ 1 := by exact_mod_cast hle
    have h3 : z - D = 1 := by omega
    exact_mod_cast h3
  have heq : ‖p‖ = ‖q‖ → ‖p‖ * ‖q‖ - D = 1 := fun h => key A (by
    rw [← h, ← sq, ← real_inner_self_eq_norm_sq, hA])
  refine ⟨⟨?_, fun h => ⟨A, ?_⟩⟩, fun h => ⟨(hone.mp (heq h)).2, ?_⟩⟩
  · rintro ⟨z, hz⟩
    rw [← mul_pow, ← sq_abs (z : ℝ)] at hz
    have h : ‖p‖ * ‖q‖ = ((|z| : ℤ) : ℝ) := by
      push_cast
      exact (pow_left_inj₀ (by positivity) (abs_nonneg _) two_ne_zero).mp hz
    exact (hone.mp (key _ h)).1
  · rw [← h, ← hA, real_inner_self_eq_norm_sq]; ring
  · rw [← mul_pow, sub_eq_iff_eq_add'.mp (heq h)]

omit [Fintype ι] [DecidableEq ι] in
private lemma mirrorEdge_iff {v : ι → E} (hli : LinearIndependent ℝ v) (hv : Tame v) {i j : ι}
    (hij : i ≠ j) : MirrorEdge v i j ↔ ‖v i‖ = ‖v j‖ :=
  ⟨fun h => h.2.1, fun h => (hv.mirror_or_cone i j hij).resolve_right fun hc =>
    (coneEdge_gap hli hij hc).1 h⟩

/-- **Gap law for tame roots.** An edge whose two labels do not occur in the address and whose
root norms are equal keeps equal norms and has gap one, and its difference vector is multiplied by
`(-1) ^ c`, where `c` is the number of central letters in the address. Every other edge has
different norms and gap strictly between zero and one. -/
theorem tame_gap {v : ι → E} (hli : LinearIndependent ℝ v) (hv : Tame v)
    (w : List (Option ι)) {i j : ι} (hij : i ≠ j) :
    let p := face v w i
    let q := face v w j
    (‖v i‖ = ‖v j‖ ∧ some i ∉ w ∧ some j ∉ w →
      ‖p‖ = ‖q‖ ∧ p - q = (-1 : ℤ) ^ w.count none • (v i - v j) ∧ ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ = 1) ∧
    (¬(‖v i‖ = ‖v j‖ ∧ some i ∉ w ∧ some j ∉ w) →
      ‖p‖ ≠ ‖q‖ ∧ 0 < ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ ∧ ‖p‖ * ‖q‖ - ⟪p, q⟫_ℝ < 1) := by
  intro p q
  have hgap := weaklyTame_gap (weaklyTame_of_tame hv) w i j
  refine ⟨fun ⟨hn, hi, hj⟩ => ?_, fun h => ?_⟩
  · have hm := mirrorEdge_face hij w hi hj ((mirrorEdge_iff hli hv hij).mpr hn)
    exact ⟨hm.2.1, face_sub_of_notMem w hi hj, hgap.2.1.mpr ⟨hm.2.1, hm.1⟩⟩
  · have : Nontrivial ι := ⟨i, j, hij⟩
    have hc := coneEdge_gap (linearIndependent_face hli w) hij
      (coneEdge_face (weaklyTame_of_tame hv) hv.inner_nonneg hij w (by
        by_contra hcon
        push Not at hcon
        exact h ⟨(((hv.mirror_or_cone i j hij).resolve_right hcon.1).2.1), hcon.2⟩))
    exact ⟨hc.1, hgap.2.2 hli hij, hc.2⟩

omit [Fintype ι] in
/-- **The form roots are tame.** If `e i · e j = δᵢⱼ + t` with `t ≥ 0`, the vectors are linearly
independent and tame. -/
theorem formRoot_tame {e : ι → E} {t : ℝ} (ht : 0 ≤ t)
    (he : ∀ i j, ⟪e i, e j⟫_ℝ = (if i = j then 1 else 0) + t) :
    LinearIndependent ℝ e ∧ Tame e := by
  have hsq : ∀ i, ‖e i‖ ^ 2 = 1 + t := fun i => by
    rw [← real_inner_self_eq_norm_sq, he]; simp
  refine ⟨linearIndependent_iff'.mpr fun s g hg => ?_, ?_, ?_⟩
  · have h1 : ∀ j ∈ s, g j + (∑ i ∈ s, g i) * t = 0 := fun j hj => by
      have : ⟪e j, ∑ i ∈ s, g i • e i⟫_ℝ = 0 := by rw [hg, inner_zero_right]
      simpa [inner_sum, inner_smul_right, he, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, hj] using this
    have h2 : (∑ i ∈ s, g i) * (1 + s.card * t) = 0 := by
      have := Finset.sum_eq_zero h1
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have h3 : (∑ i ∈ s, g i) = 0 :=
      (mul_eq_zero.mp h2).resolve_right (by positivity)
    intro j hj
    simpa [h3] using h1 j hj
  · intro i j
    rw [he]; split_ifs <;> linarith
  · intro i j hij
    left
    refine ⟨?_, ?_, fun k hki hkj => ?_⟩
    · rw [norm_sub_sq_real, hsq, hsq, he, ite_eq_right hij]; ring
    · have := (hsq i).trans (hsq j).symm
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
    · rw [inner_sub_left, he, he, ite_eq_right hki.symm, ite_eq_right hkj.symm]; ring

end EdgeGap

end D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
