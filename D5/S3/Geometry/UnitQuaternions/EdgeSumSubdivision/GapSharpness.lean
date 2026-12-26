/- GID: D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapSharpness
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapSharpness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On edges with different norms the gap never equals one, its supremum over all iterated edge-sum faces is one exactly for at least three labels, and for two labels it has the maximum √((1+t)(2+4t)) - (1+2t). -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The constant one in the edge-sum gap law

On an edge with different norms the gap `|p||q| - p·q` is smaller than one. With at least three
labels the constant one is nevertheless optimal on these edges. Repeating one corner letter `k`
translates the two vertices `p, q` by multiples of the fixed vertex `c`, and the gap converges to
`(|p - q|² - ((p - q)·c)² / |c|²) / 2`. Along the addresses `k^a j k^l` this limit in `l` is
`1 - (1 + t)(a + 1) / (1 + (a + 1)² + t (a + 2)²)`, which tends to one as `a` grows.

With two labels the Gram determinant of every face is `1 + 2t`, so the gap of the edge is
`√(D² + 1 + 2t) - D`, a decreasing function of the inner product `D`. A central child does not
change `D`, and a corner child adds to it the squared norm of the vertex that it keeps, which is at
least `1 + t`. The first corner child therefore has the smallest inner product `1 + 2t` among the
edges with different norms, and its gap `√((1 + t) (2 + 4t)) - (1 + 2t)` is the maximum.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace
open Filter Topology

namespace D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapSharpness

open D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
open D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw

open private face_cons face_append two_mul_gap from
  D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
open private realize inner_realize norm_realize_sq form_standardRoot realize_face from
  D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw

section Limit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tendsto_norm_add_smul_sub (x : E) {c : E} (hc : c ≠ 0) :
    Tendsto (fun l : ℕ => ‖x + (l : ℝ) • c‖ - l * ‖c‖) atTop (𝓝 (⟪x, c⟫_ℝ / ‖c‖)) := by
  have h1 : HasDerivAt (fun s : ℝ => c + s • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add c
  have h2 : HasDerivAt (fun s : ℝ => √(‖c + s • x‖ ^ 2)) (⟪x, c⟫_ℝ / ‖c‖) 0 := by
    have h := h1.norm_sq.sqrt (by simpa using hc)
    convert h using 1
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg c)]
    rw [real_inner_comm, mul_div_mul_left _ _ two_ne_zero]
  have h3 := h2.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _),
    inv_inv, smul_eq_mul, mul_sub]
  congr 1
  have : x + (l : ℝ) • c = (l : ℝ) • (c + (l : ℝ)⁻¹ • x) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hl'.ne', one_smul, add_comm]
  rw [this, norm_smul, Real.norm_of_nonneg hl'.le]

/-- The gap of the edge `{x + l c, y + l c}` has the limit `(|x-y|² - ((x-y)·c)² / |c|²) / 2`. -/
private lemma tendsto_gap_add_smul (x y : E) {c : E} (hc : c ≠ 0) :
    Tendsto (fun l : ℕ => ‖x + (l : ℝ) • c‖ * ‖y + (l : ℝ) • c‖ -
      ⟪x + (l : ℝ) • c, y + (l : ℝ) • c⟫_ℝ) atTop
      (𝓝 ((‖x - y‖ ^ 2 - (⟪x - y, c⟫_ℝ / ‖c‖) ^ 2) / 2)) := by
  have h := (tendsto_norm_add_smul_sub x hc).sub (tendsto_norm_add_smul_sub y hc)
  rw [← sub_div, ← inner_sub_left] at h
  refine (((h.pow 2).const_sub (‖x - y‖ ^ 2)).div_const 2).congr fun l => ?_
  have := two_mul_gap (x + (l : ℝ) • c) (y + (l : ℝ) • c)
  rw [add_sub_add_right_eq_sub] at this
  rw [sub_sub_sub_cancel_right]
  linarith

end Limit

variable {ι : Type*} [Fintype ι]

/-- The gap `|x| |y| - x·y` for the form with parameter `t`. -/
noncomputable def gap (t : ℕ) (x y : ι → ℤ) : ℝ :=
  √(form t x x) * √(form t y y) - form t x y

private lemma gap_eq_realize (t : ℕ) (x y : ι → ℤ) :
    gap t x y = ‖realize t x‖ * ‖realize t y‖ - ⟪realize t x, realize t y⟫_ℝ := by
  rw [gap, ← norm_realize_sq, ← norm_realize_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), inner_realize]

private lemma gap_add (t : ℕ) (x y : ι → ℤ) :
    gap t x y + form t x y = √(form t x x * form t y y) := by
  have hx : (0 : ℝ) ≤ form t x x := by rw [← norm_realize_sq]; positivity
  rw [gap, sub_add_cancel, Real.sqrt_mul hx]

variable [DecidableEq ι]

private lemma gap_lt_one {t : ℕ} {w : List (Option ι)} {i j : ι}
    (hne : form t (face standardRoot w i) (face standardRoot w i) ≠
      form t (face standardRoot w j) (face standardRoot w j)) :
    gap t (face standardRoot w i) (face standardRoot w j) < 1 := by
  have hij : i ≠ j := fun h => hne (by rw [h])
  obtain ⟨hD, -, -, h, -⟩ := form_edge_law t w hij
  have h2 := (h hne).2
  have h3 := gap_add t (face standardRoot w i) (face standardRoot w j)
  have h4 : √((form t (face standardRoot w i) (face standardRoot w i) : ℝ) *
      form t (face standardRoot w j) (face standardRoot w j)) <
      form t (face standardRoot w i) (face standardRoot w j) + 1 := by
    rw [Real.sqrt_lt' (by exact_mod_cast Int.lt_add_one_of_le hD)]
    exact_mod_cast h2
  linarith

section ThreeLabels

private lemma face_replicate {M : Type*} [AddCommGroup M] (v : ι → M) (j : ι) (l : ℕ) :
    face v (List.replicate l (some j)) = fun i => if i = j then v j else v i + l • v j := by
  induction l generalizing v with
  | zero => funext i; by_cases h : i = j <;> simp [h, face]
  | succ l ih =>
    rw [List.replicate_succ, face_cons, ih]
    funext i
    by_cases h : i = j
    · simp [h, child]
    · simp only [child, h, ite_false, ite_true, add_smul, one_smul]; abel

private lemma face_cornerWord {M : Type*} [AddCommGroup M] (v : ι → M) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (a l : ℕ) :
    let w := List.replicate a (some k) ++ some j :: List.replicate l (some k)
    face v w i = (v i + v j + (2 * a) • v k) + l • (v j + (a + 1) • v k) ∧
      face v w j = (v j + a • v k) + l • (v j + (a + 1) • v k) := by
  intro w
  have hv : face v w = face (child (face v (List.replicate a (some k))) (some j))
      (List.replicate l (some k)) := by
    rw [face_append, face_cons]
  rw [hv, face_replicate, face_replicate]
  constructor
  · simp only [child, hij, hik, hjk, hjk.symm, ite_true, ite_false]
    module
  · simp only [child, hjk, hjk.symm, ite_true, ite_false]
    module

/-- Along the addresses `k^a j k^l` the gap of the edge with labels `i` and `j` converges. -/
private lemma tendsto_gap_cornerWord (t : ℕ) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (a : ℕ) :
    Tendsto (fun l : ℕ =>
      let w := List.replicate a (some k) ++ some j :: List.replicate l (some k)
      gap t (face standardRoot w i) (face standardRoot w j)) atTop
      (𝓝 (1 - (1 + t) * (a + 1) / (1 + (a + 1) ^ 2 + t * (a + 2) ^ 2))) := by
  let u : ι → EuclideanSpace ℝ (Option ι) := fun m => realize t (standardRoot m)
  have hu : ∀ m n, ⟪u m, u n⟫_ℝ = (if m = n then 1 else 0) + t := fun m n => by
    rw [inner_realize, form_standardRoot]; push_cast; rfl
  set c := u j + (a + 1) • u k with hcdef
  have hcc : ‖c‖ ^ 2 = 1 + ((a : ℝ) + 1) ^ 2 + t * ((a : ℝ) + 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hcdef, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hu, hjk,
      hjk.symm, ite_true, ite_false, conj_trivial]
    push_cast; ring
  have hc : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcc
    have : (0 : ℝ) < 1 + ((a : ℝ) + 1) ^ 2 + t * ((a : ℝ) + 2) ^ 2 := by positivity
    linarith
  have hd : (u i + u j + (2 * a) • u k) - (u j + a • u k) = u i + a • u k := by module
  have h := tendsto_gap_add_smul (u i + u j + (2 * a) • u k) (u j + a • u k) hc
  have hdd : ‖u i + a • u k‖ ^ 2 = 1 + (a : ℝ) ^ 2 + t * ((a : ℝ) + 1) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hu, hik,
      hik.symm, ite_true, ite_false, conj_trivial]
    ring
  have hdc : ⟪u i + a • u k, c⟫_ℝ =
      (a : ℝ) * (a + 1) + t * ((a : ℝ) + 1) * ((a : ℝ) + 2) := by
    rw [hcdef, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hu, hij, hik,
      hjk.symm, ite_true, ite_false, conj_trivial]
    push_cast; ring
  rw [hd, div_pow, hcc, hdd, hdc] at h
  have hne : 1 + ((a : ℝ) + 1) ^ 2 + t * ((a : ℝ) + 2) ^ 2 ≠ 0 := by positivity
  have hlim : (1 + (a : ℝ) ^ 2 + t * ((a : ℝ) + 1) ^ 2 -
      ((a : ℝ) * (a + 1) + t * ((a : ℝ) + 1) * ((a : ℝ) + 2)) ^ 2 /
        (1 + ((a : ℝ) + 1) ^ 2 + t * ((a : ℝ) + 2) ^ 2)) / 2 =
      1 - (1 + t) * (a + 1) / (1 + (a + 1) ^ 2 + t * (a + 2) ^ 2) := by
    field_simp
    ring
  rw [hlim] at h
  refine h.congr fun l => ?_
  obtain ⟨h1, h2⟩ := face_cornerWord u hij hik hjk a l
  simp only [gap_eq_realize, ← realize_face]
  rw [h1, h2, Nat.cast_smul_eq_nsmul]

private lemma tendsto_cornerLimit (t : ℕ) :
    Tendsto (fun a : ℕ => 1 - (1 + (t : ℝ)) * ((a : ℝ) + 1) /
      (1 + ((a : ℝ) + 1) ^ 2 + t * ((a : ℝ) + 2) ^ 2)) atTop (𝓝 1) := by
  have h : Tendsto (fun a : ℕ => 1 - (1 + (t : ℝ)) * ((a : ℝ) + 1) /
      (1 + ((a : ℝ) + 1) ^ 2 + t * ((a : ℝ) + 2) ^ 2)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub (squeeze_zero (fun a => by positivity) (fun a => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith [mul_nonneg ht ha]
  rwa [sub_zero] at h

end ThreeLabels

section TwoLabels

omit [DecidableEq ι] in
private lemma sum_two {M : Type*} [AddCommMonoid M] {i j : ι} (hij : i ≠ j)
    (huniv : ∀ k, k = i ∨ k = j) (f : ι → M) : ∑ k, f k = f i + f j := by
  classical
  have h : (Finset.univ : Finset ι) = {i, j} := by
    ext k; simpa using huniv k
  rw [h, Finset.sum_pair hij]

/-- With two labels every face has the Gram determinant `1 + 2t`. -/
private lemma gram_face_two (t : ℕ) {i j : ι} (hij : i ≠ j) (huniv : ∀ k, k = i ∨ k = j)
    (w : List (Option ι)) :
    form t (face standardRoot w i) (face standardRoot w i) *
        form t (face standardRoot w j) (face standardRoot w j) -
      form t (face standardRoot w i) (face standardRoot w j) ^ 2 = 1 + 2 * t := by
  suffices H : ∀ v : ι → ι → ℤ, form t (face v w i) (face v w i) * form t (face v w j)
      (face v w j) - form t (face v w i) (face v w j) ^ 2 =
      form t (v i) (v i) * form t (v j) (v j) - form t (v i) (v j) ^ 2 by
    rw [H, form_standardRoot, form_standardRoot, form_standardRoot]
    simp only [hij, ite_true, ite_false]; ring
  induction w with
  | nil => exact fun v => rfl
  | cons a w ih =>
    intro v
    rw [face_cons, ih]
    rcases a with _ | l
    · simp only [form, child, sum_two hij huniv, Pi.sub_apply, Pi.add_apply]; ring
    · rcases huniv l with rfl | rfl
      · simp only [form, child, sum_two hij huniv, hij.symm, ite_true, ite_false, Pi.add_apply]
        ring
      · simp only [form, child, sum_two hij huniv, hij, ite_true, ite_false, Pi.add_apply]
        ring

/-- With two labels the inner product never decreases along an address, and it grows at least by
`1 + t` if a corner letter occurs. -/
private lemma inner_face_two (t : ℕ) {i j : ι} (hij : i ≠ j) (huniv : ∀ k, k = i ∨ k = j)
    (w : List (Option ι)) (v : ι → ι → ℤ) (hi : 1 + (t : ℤ) ≤ form t (v i) (v i))
    (hj : 1 + (t : ℤ) ≤ form t (v j) (v j)) (hD : 0 ≤ form t (v i) (v j)) :
    form t (v i) (v j) ≤ form t (face v w i) (face v w j) ∧
      (some i ∈ w ∨ some j ∈ w →
        form t (v i) (v j) + (1 + t) ≤ form t (face v w i) (face v w j)) := by
  induction w generalizing v with
  | nil => simp [face]
  | cons a w ih =>
    rw [face_cons]
    rcases a with _ | l
    · have hA : form t (child v none i) (child v none i) = form t (v j) (v j) := by
        simp only [form, child, sum_two hij huniv, Pi.sub_apply, Pi.add_apply]; ring
      have hB : form t (child v none j) (child v none j) = form t (v i) (v i) := by
        simp only [form, child, sum_two hij huniv, Pi.sub_apply, Pi.add_apply]; ring
      have hC : form t (child v none i) (child v none j) = form t (v i) (v j) := by
        simp only [form, child, sum_two hij huniv, Pi.sub_apply, Pi.add_apply]; ring
      have := ih (child v none) (by rwa [hA]) (by rwa [hB]) (by rwa [hC])
      rw [hC] at this
      simpa using this
    · rcases huniv l with rfl | rfl
      · have hA : form t (child v (some l) l) (child v (some l) l) = form t (v l) (v l) := by
          simp [child]
        have hB : form t (child v (some l) j) (child v (some l) j) =
            form t (v l) (v l) + 2 * form t (v l) (v j) + form t (v j) (v j) := by
          simp only [form, child, sum_two hij huniv, hij.symm, ite_false, Pi.add_apply]; ring
        have hC : form t (child v (some l) l) (child v (some l) j) =
            form t (v l) (v l) + form t (v l) (v j) := by
          simp only [form, child, sum_two hij huniv, hij.symm, ite_true, ite_false, Pi.add_apply]
          ring
        have := (ih (child v (some l)) (by rwa [hA]) (by rw [hB]; linarith)
          (by rw [hC]; linarith)).1
        rw [hC] at this
        exact ⟨by linarith, fun _ => by linarith⟩
      · have hA : form t (child v (some l) l) (child v (some l) l) = form t (v l) (v l) := by
          simp [child]
        have hB : form t (child v (some l) i) (child v (some l) i) =
            form t (v i) (v i) + 2 * form t (v i) (v l) + form t (v l) (v l) := by
          simp only [form, child, sum_two hij huniv, hij, ite_false, Pi.add_apply]; ring
        have hC : form t (child v (some l) i) (child v (some l) l) =
            form t (v i) (v l) + form t (v l) (v l) := by
          simp only [form, child, sum_two hij huniv, hij, ite_true, ite_false, Pi.add_apply]
          ring
        have := (ih (child v (some l)) (by rw [hB]; linarith) (by rwa [hA])
          (by rw [hC]; linarith)).1
        rw [hC] at this
        exact ⟨by linarith, fun _ => by linarith⟩

private lemma gap_le_two {t : ℕ} {i j : ι} (huniv : ∀ k, k = i ∨ k = j) {w : List (Option ι)}
    (hne : form t (face standardRoot w i) (face standardRoot w i) ≠
      form t (face standardRoot w j) (face standardRoot w j)) :
    gap t (face standardRoot w i) (face standardRoot w j) ≤
      √((1 + t) * (2 + 4 * t)) - (1 + 2 * t) := by
  have hij : i ≠ j := fun h => hne (by rw [h])
  have hdet := gram_face_two t hij huniv w
  have hmem : some i ∈ w ∨ some j ∈ w := by
    by_contra h
    exact hne ((form_edge_law t w hij).2.1.mpr (not_or.mp h))
  have hD := (inner_face_two t hij huniv w standardRoot
    (by rw [form_standardRoot]; simp) (by rw [form_standardRoot]; simp)
    (by rw [form_standardRoot, ite_eq_right hij]; positivity)).2 hmem
  rw [form_standardRoot, ite_eq_right hij] at hD
  have h3 := gap_add t (face standardRoot w i) (face standardRoot w j)
  generalize form t (face standardRoot w i) (face standardRoot w i) = A at *
  generalize form t (face standardRoot w j) (face standardRoot w j) = B at *
  generalize form t (face standardRoot w i) (face standardRoot w j) = D at *
  have hD' : 1 + 2 * (t : ℝ) ≤ D := by
    have : 1 + 2 * (t : ℤ) ≤ D := by linarith
    exact_mod_cast this
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hAB : (A : ℝ) * B = D ^ 2 + (1 + 2 * t) := by
    have : A * B = D ^ 2 + (1 + 2 * t) := by linarith
    exact_mod_cast this
  rw [hAB] at h3
  have hs := Real.sq_sqrt (show 0 ≤ (1 + (t : ℝ)) * (2 + 4 * t) by positivity)
  have h1 : 1 + 2 * (t : ℝ) ≤ √((1 + t) * (2 + 4 * t)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have h4 : √((D : ℝ) ^ 2 + (1 + 2 * t)) ≤ D + (√((1 + t) * (2 + 4 * t)) - (1 + 2 * t)) := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hD' (sub_nonneg.mpr h1)]
  linarith

omit [Fintype ι] in
private lemma face_corner {M : Type*} [Fintype ι] [AddCommGroup M] (v : ι → M) {i j : ι}
    (hij : i ≠ j) : face v [some j] i = v i + v j ∧ face v [some j] j = v j := by
  simp [face, child, hij]

private lemma gap_corner (t : ℕ) {i j : ι} (hij : i ≠ j) :
    gap t (face standardRoot [some j] i) (face standardRoot [some j] j) =
      √((1 + t) * (2 + 4 * t)) - (1 + 2 * t) := by
  have hadd : ∀ x y z : ι → ℤ, form t (x + y) z = form t x z + form t y z := fun x y z => by
    simp only [form, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]; ring
  have hcomm : ∀ x y : ι → ℤ, form t x y = form t y x := fun x y => by
    simp only [form, mul_comm (x _)]; ring
  obtain ⟨h1, h2⟩ := face_corner (standardRoot : ι → ι → ℤ) hij
  have hA : form t (standardRoot i + standardRoot j) (standardRoot i + standardRoot j) =
      2 + 4 * (t : ℤ) := by
    rw [hadd, hcomm (standardRoot i), hcomm (standardRoot j), hadd, hadd]
    simp only [form_standardRoot, hij, hij.symm, ite_true, ite_false]; ring
  have hD : form t (standardRoot i + standardRoot j) (standardRoot j) = 1 + 2 * (t : ℤ) := by
    rw [hadd]
    simp only [form_standardRoot, hij, ite_true, ite_false]; ring
  have h := gap_add t (standardRoot i + standardRoot j) (standardRoot j)
  rw [hA, hD, form_standardRoot] at h
  rw [h1, h2, eq_sub_iff_add_eq]
  convert h using 2
  · push_cast; ring
  · push_cast; simp; ring

end TwoLabels

/-- **Sharpness of the gap law.** Consider the gaps of all edges with different norms, over all
addresses. The value one does not occur among them. Their supremum is one exactly when there are at
least three labels. For two labels they have the maximum `√((1 + t) (2 + 4t)) - (1 + 2t)`, which is
smaller than one. -/
theorem isLUB_gap_iff (t : ℕ) :
    let G : Set ℝ := {δ | ∃ (w : List (Option ι)) (i j : ι),
      form t (face standardRoot w i) (face standardRoot w i) ≠
        form t (face standardRoot w j) (face standardRoot w j) ∧
      δ = gap t (face standardRoot w i) (face standardRoot w j)}
    1 ∉ G ∧ (IsLUB G 1 ↔ 3 ≤ Fintype.card ι) ∧
      (Fintype.card ι = 2 → IsGreatest G (√((1 + t) * (2 + 4 * t)) - (1 + 2 * t))) := by
  intro G
  have hub (hle : Fintype.card ι ≤ 2) :
      √((1 + t) * (2 + 4 * t)) - (1 + 2 * t) ∈ upperBounds G := by
    rintro δ ⟨w, i, j, hne, rfl⟩
    have hij : i ≠ j := fun h => hne (by rw [h])
    refine gap_le_two (fun k => ?_) hne
    by_contra hk
    rw [not_or] at hk
    have := Fintype.two_lt_card_iff.mpr ⟨i, j, k, hij, Ne.symm hk.1, Ne.symm hk.2⟩
    omega
  have hcorner {i j : ι} (hij : i ≠ j) : √((1 + t) * (2 + 4 * t)) - (1 + 2 * t) ∈ G :=
    ⟨[some j], i, j, fun h => ((form_edge_law t _ hij).2.1.mp h).2 (by simp),
      (gap_corner t hij).symm⟩
  refine ⟨fun ⟨w, i, j, hne, h⟩ => (gap_lt_one hne).ne h.symm,
    ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩, fun h => ⟨?_, hub h.le⟩⟩
  · by_contra hcard
    have h1 := h.2 (hub (by omega))
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h2 : √((1 + (t : ℝ)) * (2 + 4 * t)) < 2 + 2 * t := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith
    linarith
  · rintro δ ⟨w, i, j, hne, rfl⟩
    exact (gap_lt_one hne).le
  · intro b hb
    obtain ⟨i, j, k, hij, hik, hjk⟩ := Fintype.two_lt_card_iff.mp (show 2 < Fintype.card ι by omega)
    refine le_of_tendsto' (tendsto_cornerLimit t) fun a =>
      le_of_tendsto' (tendsto_gap_cornerWord t hij hik hjk a) fun l => hb ⟨_, i, j, ?_, rfl⟩
    intro heq
    exact ((form_edge_law t _ hij).2.1.mp heq).2 (by simp)
  · obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card ι by omega)
    exact hcorner hij

end D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapSharpness
