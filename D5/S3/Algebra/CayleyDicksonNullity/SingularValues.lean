/- GID: D5/S3/Algebra/CayleyDicksonNullity/SingularValues
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonNullity/SingularValues
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Singular values of a two-term left multiplication in a standard real algebra. -/

/-
admission_basis: escape-witness
leftSingularValues: definition; consumer: `singularValues_two_term`.
singularValues_two_term: content.  escape_witness: the Gram operator couples the coordinates `k` and
  `k xor a xor b` with the weight `α β (σ(a,k) σ(b,k') + σ(b,k) σ(a,k'))`, which is `± 2 α β` or
  zero according to the sign comparison of `PlaneSigns`.
Direct frozen dependency: D5.S3.Algebra.CayleyDicksonLeftRank (the sign function only).
-/

import D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks
import D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Singular values of a two-term left multiplication

Take the standard real algebra with `2^n` basis vectors and declare the basis orthonormal.  The
module computes all singular values of left multiplication by `α • e a + β • e b`, with
multiplicities.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.CayleyDicksonNullity.SingularValues

open CayleyDicksonRank (sign)
open PairNullity DoublingAlgebra PlaneSigns InvolutionBlocks

/-! ### Left multiplication on indices -/

variable {n : ℕ}

private def xL (n a : ℕ) (ha : a < 2 ^ n) (k : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨a ^^^ k, Nat.xor_lt_two_pow ha k.2⟩

private theorem xL_xL {n a : ℕ} (ha : a < 2 ^ n) (k : Fin (2 ^ n)) : xL n a ha (xL n a ha k) = k :=
  Fin.ext (Nat.xor_xor_cancel_left ..)

private theorem xL_iff {n a : ℕ} (ha : a < 2 ^ n) (r k : Fin (2 ^ n)) :
    xL n a ha r = k ↔ r = xL n a ha k :=
  ⟨fun h => by rw [← h, xL_xL], fun h => by rw [h, xL_xL]⟩

/-! ### The Gram operator -/

private noncomputable abbrev MT (n a b : ℕ) (α β : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  LinearMap.toMatrix (basis (std ℝ) n) (basis (std ℝ) n)
    (LinearMap.mulLeft ℝ (α • e (std ℝ) n a + β • e (std ℝ) n b))

private theorem MT_apply {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (α β : ℝ)
    (r k : Fin (2 ^ n)) :
    MT n a b α β r k = α * sign n a k * (if r = xL n a ha k then 1 else 0) +
      β * sign n b k * (if r = xL n b hb k then 1 else 0) := by
  have hb' := (basis_products (g := std ℝ) n).1
  have hm := (basis_products (g := std ℝ) n).2.1
  have hC : ∀ x y, coeff (std ℝ) n x y = sign n x y := fun x y => by simp [coeff, std]
  have hr : ∀ x y : Fin (2 ^ n), (basis (std ℝ) n).repr (e (std ℝ) n x) y = if y =
      x then 1 else 0 :=
    fun x y => by rw [← hb' x, Module.Basis.repr_self, Finsupp.single_apply]; simp only [eq_comm]
  rw [MT, LinearMap.toMatrix_apply, hb', LinearMap.mulLeft_apply, add_mul, smul_mul_assoc,
    smul_mul_assoc, hm a ha k k.2, hm b hb k k.2, map_add, map_smul, map_smul, map_smul, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.smul_apply,
    hC, hC]
  have h1 := hr (xL n a ha k) r
  have h2 := hr (xL n b hb k) r
  simp only [xL] at h1 h2 ⊢
  rw [h1, h2]
  simp only [smul_eq_mul, mul_assoc]

private theorem MT_mul {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (α β : ℝ)
    (v : EuclideanSpace ℝ (Fin (2 ^ n))) (r : Fin (2 ^ n)) :
    (MT n a b α β).toEuclideanLin v r = α * sign n a (xL n a ha r) * v (xL n a ha r) +
      β * sign n b (xL n b hb r) * v (xL n b hb r) := by
  change ∑ k, MT n a b α β r k * v k = _
  simp only [MT_apply ha hb, add_mul, Finset.sum_add_distrib, ← xL_iff]
  simp

private theorem MT_adj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (α β : ℝ)
    (v : EuclideanSpace ℝ (Fin (2 ^ n))) (k : Fin (2 ^ n)) :
    ((MT n a b α β).toEuclideanLin.adjoint) v k = α * sign n a k * v (xL n a ha k) +
      β * sign n b k * v (xL n b hb k) := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change ∑ r, MT n a b α β r k * v r = _
  simp only [MT_apply ha hb, add_mul, Finset.sum_add_distrib]
  simp

private noncomputable def wt (n a b : ℕ) (α β : ℝ) (k : ℕ) : ℝ :=
  α * β * (sign n a k * sign n b (k ^^^ (a ^^^ b)) + sign n b k * sign n a (k ^^^ (a ^^^ b)))

private theorem gram_apply {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (α β : ℝ)
    (v : EuclideanSpace ℝ (Fin (2 ^ n))) (k : Fin (2 ^ n)) :
    ((MT n a b α β).toEuclideanLin.adjoint ∘ₗ (MT n a b α β).toEuclideanLin) v k =
      (α ^ 2 + β ^ 2) * v k + wt n a b α β k * v (partner ⟨a, ha⟩ ⟨b, hb⟩ k) := by
  have e3 : xL n b hb (xL n a ha k) = partner ⟨a, ha⟩ ⟨b, hb⟩ k := Fin.ext (by
    change b ^^^ (a ^^^ k.1) = k.1 ^^^ (a ^^^ b)
    rw [Nat.xor_comm a k, Nat.xor_comm b, Nat.xor_assoc])
  have e4 : xL n a ha (xL n b hb k) = partner ⟨a, ha⟩ ⟨b, hb⟩ k := Fin.ext (by
    change a ^^^ (b ^^^ k.1) = k.1 ^^^ (a ^^^ b)
    rw [← Nat.xor_assoc, Nat.xor_comm])
  rw [LinearMap.comp_apply, MT_adj ha hb, MT_mul ha hb, MT_mul ha hb, xL_xL, xL_xL, e3, e4]
  have h1 : (sign n a k : ℝ) * sign n a k = 1 := by
    rcases sign_cases n a k with h | h <;> simp [h]
  have h2 : (sign n b k : ℝ) * sign n b k = 1 := by
    rcases sign_cases n b k with h | h <;> simp [h]
  unfold wt
  change _ = _ + α * β * (sign n a k * sign n b (partner ⟨a, ha⟩ ⟨b, hb⟩ k) +
    sign n b k * sign n a (partner ⟨a, ha⟩ ⟨b, hb⟩ k)) * _
  linear_combination (α ^ 2 * v k) * h1 + (β ^ 2 * v k) * h2

private theorem wt_sq (n a b k : ℕ) (α β : ℝ) :
    wt n a b α β k * wt n a b α β (k ^^^ (a ^^^ b)) =
      if Agree n a b k then 4 * (α * β) ^ 2 else 0 := by
  unfold wt Agree
  rw [Nat.xor_xor_cancel_right]
  rcases sign_cases n a k with h1 | h1 <;> rcases sign_cases n a (k ^^^ (a ^^^ b)) with h2 | h2 <;>
    rcases sign_cases n b k with h3 | h3 <;> rcases sign_cases n b (k ^^^ (a ^^^ b)) with
        h4 | h4 <;>
    simp [h1, h2, h3, h4] <;> ring

private theorem finrank_eigen {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hab : a ≠ b)
    (α β μ : ℝ)
    (hμ : μ ≠ α ^ 2 + β ^ 2) :
    Module.finrank ℝ (Module.End.eigenspace
      ((MT n a b α β).toEuclideanLin.adjoint ∘ₗ (MT n a b α β).toEuclideanLin) μ) =
      if (α ^ 2 + β ^ 2 - μ) ^ 2 = 4 * (α * β) ^ 2 then nu n a b else 0 := by
  classical
  obtain ⟨hinv, hne⟩ := partner_involution (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    fun h => hab (congrArg Fin.val h)
  have hA : α ^ 2 + β ^ 2 - μ ≠ 0 := fun h => hμ (by linear_combination -h)
  have h := two_mul_finrank_eq_card (WithLp.linearEquiv 2 ℝ (Fin (2 ^ n) → ℝ))
      (partner ⟨a, ha⟩ ⟨b, hb⟩) hinv hne (fun _ => α ^ 2 + β ^ 2 - μ) (fun k => wt n a b α β k)
    (Module.End.eigenspace
        ((MT n a b α β).toEuclideanLin.adjoint ∘ₗ (MT n a b α β).toEuclideanLin) μ)
    (fun v => by
      rw [Module.End.mem_eigenspace_iff]
      constructor
      · intro h k
        have := congrArg (fun u : EuclideanSpace ℝ (Fin (2 ^ n)) => u k) h
        simp only [gram_apply ha hb, PiLp.smul_apply, smul_eq_mul] at this
        change (α ^ 2 + β ^ 2 - μ) * v k + _ * v _ = 0
        linear_combination this
      · intro h
        ext k
        rw [gram_apply ha hb, PiLp.smul_apply, smul_eq_mul]
        have := h k
        change (α ^ 2 + β ^ 2 - μ) * v k + _ * v _ = 0 at this
        linear_combination this)
  have hw : ∀ k : Fin (2 ^ n), ((α ^ 2 + β ^ 2 - μ) * (α ^ 2 + β ^ 2 - μ) =
      wt n a b α β k * wt n a b α β (partner ⟨a, ha⟩ ⟨b, hb⟩ k)) ↔
      ((α ^ 2 + β ^ 2 - μ) ^ 2 = 4 * (α * β) ^ 2 ∧ Agree n a b k) := by
    intro k
    rw [show ((partner ⟨a, ha⟩ ⟨b, hb⟩ k : Fin (2 ^ n)) : ℕ) = k.1 ^^^ (a ^^^ b) from rfl, wt_sq,
      ← pow_two]
    by_cases h : Agree n a b k
    · simp [h]
    · simpa [h] using hA
  replace h : 2 * Module.finrank ℝ (Module.End.eigenspace
      ((MT n a b α β).toEuclideanLin.adjoint ∘ₗ (MT n a b α β).toEuclideanLin) μ) = _ := h
  simp only [hA, false_and, Finset.filter_false, Finset.card_empty, Nat.add_zero] at h
  rw [Finset.filter_congr fun k _ => hw k] at h
  have hc : (Finset.univ.filter fun k : Fin (2 ^ n) => Agree n a b k).card = 2 * nu n a b := by
    rw [← card_sign_agreement ha hb hab, Finset.card_filter, Finset.card_filter, Finset.sum_range]
  split_ifs with h0
  · simp only [h0, true_and] at h
    omega
  · simp only [h0, false_and, Finset.filter_false, Finset.card_empty] at h
    omega

/-- A decreasing sequence with three values is determined by the multiplicities of the extreme
values. -/
private theorem three_levels (f : ℕ → ℝ) (N ν : ℕ) (hf : Antitone f) {s1 s2 s3 : ℝ}
    (h12 : s2 < s1) (h23 : s3 < s2) (h : ∀ i < N, f i = s1 ∨ f i = s2 ∨ f i = s3)
    (h1 : ((Finset.range N).filter fun i => f i = s1).card = ν)
    (h3 : ((Finset.range N).filter fun i => f i = s3).card = ν) (hν : 2 * ν ≤ N) (i : ℕ) :
    (i < ν → f i = s1) ∧ (ν ≤ i → i < N - ν → f i = s2) ∧ (N - ν ≤ i → i < N → f i = s3) := by
  have k1 : ∀ i < N, f i = s1 → i < ν := by
    intro i hi hs
    have : Finset.range (i + 1) ⊆ (Finset.range N).filter fun i => f i = s1 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj' := hf (show j ≤ i by omega)
      rw [hs] at hj'
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rcases h j (by omega) with e | e | e
      · exact e
      · linarith
      · linarith
    have := Finset.card_le_card this
    rw [Finset.card_range, h1] at this
    omega
  have k2 : ∀ i < N, f i ≠ s1 → ν ≤ i := by
    intro i hi hs
    have : ((Finset.range N).filter fun i => f i = s1) ⊆ Finset.range i := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]
      by_contra hij
      have hj' := hf (show i ≤ j by omega)
      rw [hj.2] at hj'
      rcases h i hi with e | e | e
      · exact hs e
      · linarith
      · linarith
    have := Finset.card_le_card this
    rw [Finset.card_range, h1] at this
    exact this
  have k3 : ∀ i < N, f i = s3 → N - ν ≤ i := by
    intro i hi hs
    have : Finset.Ico i N ⊆ (Finset.range N).filter fun i => f i = s3 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj' := hf hj.1
      rw [hs] at hj'
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hj.2, ?_⟩
      rcases h j hj.2 with e | e | e
      · linarith
      · linarith
      · exact e
    have := Finset.card_le_card this
    rw [Nat.card_Ico, h3] at this
    omega
  have k4 : ∀ i < N, f i ≠ s3 → i < N - ν := by
    intro i hi hs
    have : ((Finset.range N).filter fun i => f i = s3) ⊆ Finset.Ico (i + 1) N := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      refine ⟨?_, hj.1⟩
      by_contra hij
      have hj' := hf (show j ≤ i by omega)
      rw [hj.2] at hj'
      rcases h i hi with e | e | e
      · linarith
      · linarith
      · exact hs e
    have := Finset.card_le_card this
    rw [Nat.card_Ico, h3] at this
    omega
  refine ⟨fun hi => ?_, fun hi hi' => ?_, fun hi hi' => ?_⟩
  · by_contra hs
    exact absurd (k2 i (by omega) hs) (by omega)
  · rcases h i (by omega) with e | e | e
    · exact absurd (k1 i (by omega) e) (by omega)
    · exact e
    · exact absurd (k3 i (by omega) e) (by omega)
  · by_contra hs
    exact absurd (k4 i (by omega) hs) (by omega)

/-! ### The theorem -/

/-- The singular values, in decreasing order and followed by zeros, of left multiplication by `v` in
the standard real algebra whose basis `e 0, …, e (2^n - 1)` is declared orthonormal. -/
noncomputable def leftSingularValues (n : ℕ) (v : CD (std ℝ) n) : ℕ → ℝ :=
  (LinearMap.toMatrix (basis (std ℝ) n) (basis (std ℝ) n)
    (LinearMap.mulLeft ℝ v)).toEuclideanLin.singularValues

/-- In the standard real algebra with orthonormal basis `e 0, …, e (2^n - 1)` let `a ≠ b` be indices
and let `α, β` be real.  Listed in decreasing order, the singular values of left multiplication by
`α • e a + β • e b` are `|α| + |β|` with multiplicity `nu n a b`, then `√(α^2 + β^2)` with
multiplicity `2^n - 2 nu n a b`, then `||α| - |β||` with multiplicity `nu n a b`. -/
theorem singularValues_two_term {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hab : a ≠ b)
    (α β : ℝ) :
    2 * nu n a b ≤ 2 ^ n ∧
    (∀ i, i < nu n a b →
      leftSingularValues n (α • e (std ℝ) n a + β • e (std ℝ) n b) i = |α| + |β|) ∧
    (∀ i, nu n a b ≤ i → i < 2 ^ n - nu n a b →
      leftSingularValues n (α • e (std ℝ) n a + β • e (std ℝ) n b) i = √(α ^ 2 + β ^ 2)) ∧
    (∀ i, 2 ^ n - nu n a b ≤ i → i < 2 ^ n →
      leftSingularValues n (α • e (std ℝ) n a + β • e (std ℝ) n b) i = |(|α| - |β|)|) := by
  set σ := leftSingularValues n (α • e (std ℝ) n a + β • e (std ℝ) n b)
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 ^ n))) = 2 ^ n := by simp
  set T := (MT n a b α β).toEuclideanLin with hT
  have hαβ : α ^ 2 + β ^ 2 = |α| ^ 2 + |β| ^ 2 := by rw [sq_abs, sq_abs]
  have hαβ' : (α * β) ^ 2 = (|α| * |β|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]
  have hsq : ∀ j : Fin (2 ^ n), σ j ^ 2 = T.isSymmetric_adjoint_comp_self.eigenvalues hfr j :=
    fun j => T.sq_singularValues_fin hfr j
  have hσ0 : ∀ j, 0 ≤ σ j := T.singularValues_nonneg
  have hcard : ∀ s : ℝ, 0 ≤ s → ((Finset.range (2 ^ n)).filter fun j => σ j = s).card =
      Module.finrank ℝ (Module.End.eigenspace (T.adjoint ∘ₗ T) (s ^ 2)) := by
    intro s hs
    rw [← T.isSymmetric_adjoint_comp_self.card_filter_eigenvalues_eq hfr, Finset.card_filter,
      Finset.sum_range, ← Finset.card_filter]
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    rw [← hsq j]
    exact ⟨fun h => by rw [h]; rfl, fun h => (pow_left_inj₀ (hσ0 _) hs two_ne_zero).1 h⟩
  have hlev : ∀ j < 2 ^ n, σ j = |α| + |β| ∨ σ j = √(α ^ 2 + β ^ 2) ∨ σ j = |(|α| - |β|)| := by
    intro j hj
    by_cases hm : σ j ^ 2 = α ^ 2 + β ^ 2
    · right; left
      rw [← hm, Real.sqrt_sq (hσ0 j)]
    · have hev : 0 < Module.finrank ℝ (Module.End.eigenspace (T.adjoint ∘ₗ T) (σ j ^ 2)) := by
        rw [← hcard _ (hσ0 j)]
        exact Finset.card_pos.2 ⟨j, by simp [hj]⟩
      rw [finrank_eigen ha hb hab α β _ hm] at hev
      split_ifs at hev with h0
      · have : (σ j ^ 2 - (|α| + |β|) ^ 2) * (σ j ^ 2 - (|α| - |β|) ^ 2) = 0 := by
          rw [hαβ, hαβ'] at h0
          linear_combination h0
        rcases mul_eq_zero.1 this with h | h
        · left
          exact (pow_left_inj₀ (hσ0 j) (by positivity) two_ne_zero).1 (sub_eq_zero.1 h)
        · right; right
          exact (pow_left_inj₀ (hσ0 j) (abs_nonneg _) two_ne_zero).1
            (by rw [sq_abs (|α| - |β|)]; exact sub_eq_zero.1 h)
      · exact absurd hev (lt_irrefl _)
  have hν : 2 * nu n a b ≤ 2 ^ n := by
    rw [← card_sign_agreement ha hb hab]
    exact (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨hν, ?_⟩
  rw [← forall_and, ← forall_and]
  intro i
  by_cases h0 : α = 0 ∨ β = 0
  · have e1 : |α| + |β| = √(α ^ 2 + β ^ 2) := by
      rcases h0 with rfl | rfl <;> simp [Real.sqrt_sq_eq_abs]
    have e2 : |(|α| - |β|)| = √(α ^ 2 + β ^ 2) := by
      rcases h0 with rfl | rfl <;> simp [Real.sqrt_sq_eq_abs]
    rw [e1, e2] at hlev ⊢
    simp only [or_self] at hlev
    exact ⟨fun hi => hlev i (by omega), fun _ hi => hlev i (by omega), fun _ hi => hlev i hi⟩
  · push Not at h0
    have pα := abs_pos.2 h0.1
    have pβ := abs_pos.2 h0.2
    have h1 := hcard (|α| + |β|) (by positivity)
    have h3 := hcard (|(|α| - |β|)|) (abs_nonneg _)
    have hpos := mul_pos pα pβ
    have n1 : (|α| + |β|) ^ 2 ≠ α ^ 2 + β ^ 2 := by rw [hαβ]; nlinarith
    have n3 : |(|α| - |β|)| ^ 2 ≠ α ^ 2 + β ^ 2 := by rw [hαβ, sq_abs (|α| - |β|)]; nlinarith
    rw [finrank_eigen ha hb hab α β _ n1, ite_eq_left (by rw [hαβ, hαβ']; ring)] at h1
    rw [finrank_eigen ha hb hab α β _ n3,
      ite_eq_left (by rw [hαβ, hαβ', sq_abs (|α| - |β|)]; ring)] at h3
    refine three_levels σ (2 ^ n) (nu n a b) T.singularValues_antitone ?_ ?_ hlev h1 h3 hν i
    · rw [Real.sqrt_lt' (by positivity), hαβ]; nlinarith
    · apply Real.lt_sqrt_of_sq_lt; rw [hαβ, sq_abs (|α| - |β|)]; nlinarith

end D5.S3.Algebra.CayleyDicksonNullity.SingularValues
