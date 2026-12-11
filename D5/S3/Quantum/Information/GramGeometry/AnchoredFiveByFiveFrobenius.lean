/- GID: D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveFrobenius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The anchored real flat Gram has an attained Frobenius minimum over the proper-product maximizer orbit. -/

import D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly
import D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit
import D5.S3.Weil.ZetaLinear.VonNeumann
import Mathlib.Analysis.Matrix.Normed
/-!
Omega original.

# Frobenius distance of an anchored five-by-five Gram to the sharp purity orbit
-/

open Matrix Polynomial
open scoped Classical Matrix.Norms.Frobenius Kronecker
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (sharp_normalized_flat_five_by_five_purity raw_spectrum_of_maximal_flat_purity)
open D5.S3.Quantum.Information.GramGeometry.FiveByFiveMaximizerOrbit
  (maximal_flat_purity_same_special_orthogonal_orbit exists_det_one_orthogonal_mulVec
    alternating_eq_determinant_contraction determinant_contraction_pullback
    exists_anchored_factor_of_maximal_flat_purity)
open D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveCharpoly
  (ordered_gram_anchored_charpoly)
open D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveGram
  (ordered_gram_anchored_alternating_pairing ordered_gram_anchored_aligned_pairing)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
  (dot_mulVec_mulVec kronecker_productVector)
open D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition (productVector_single)
open D5.S3.QuantumBounds.SpectralTracePrefix (trace_sq_eq_sum_eigenvalue_sq)

set_option autoImplicit false

namespace D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius

private noncomputable def profile (q : ℝ) : List ℝ :=
  [5, 2+q, 2+q, 2+q, 2, 2, 2, 2, 2-q, 2-q, 2-q] ++ List.replicate 14 0

private theorem orderedProfile_of_charpoly
    (A : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hA : A.IsHermitian)
    (q : ℝ) (hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (hχ : A.charpoly = X^14 * (X - C 5) * (X - C 2)^4 *
      (X - C (2-q))^3 * (X - C (2+q))^3) :
    List.ofFn hA.eigenvalues₀ = profile q := by
  have hp : (Multiset.map (fun a : ℝ => X - C a) (profile q : Multiset ℝ)).prod =
      A.charpoly := by
    rw [hχ]
    simp [profile]
    ring
  have hr : A.charpoly.roots = (profile q : Multiset ℝ) := by
    rw [← hp, Polynomial.roots_multiset_prod_X_sub_C]
  have hs : (profile q).Pairwise (· ≥ ·) := by
    simp [profile, List.replicate_succ, List.pairwise_cons]
    repeat' apply And.intro
    all_goals linarith
  rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, hr]
  change ((profile q : Multiset ℝ).map (fun x => x)).sort (· ≥ ·) = profile q
  rw [Multiset.map_id', Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simpa only [decide_eq_true_eq] using hs

private theorem profile_prefix (q : ℝ) : ((profile q).take 5).sum = 13 + 3*q := by
  simp [profile]
  ring

private theorem profile_trace_square (q : ℝ) :
    ((profile q).map (fun x => x^2)).sum = 65 + 6*q^2 := by
  simp [profile]
  ring

private theorem profile_at_two :
    profile 2 = [5, 4, 4, 4, 2, 2, 2, 2] ++ List.replicate 17 0 := by
  norm_num [profile, List.replicate_succ]

private theorem gramHermitian {ρ : Type*} [Fintype ρ]
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) : (Gᵀ * G).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self G

private theorem ordered_gram_profile
    {ρ : Type*} [Fintype ρ]
    (G : Matrix ρ (Fin 5 × Fin 5) ℝ) (v : Fin 5 × Fin 5 → ℝ)
    (hv : v ⬝ᵥ v = 1) (heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (hflat : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 2 ∧
      List.ofFn (gramHermitian G).eigenvalues₀ = profile q := by
  obtain ⟨q, hq0, hq2, hχ⟩ := ordered_gram_anchored_charpoly G v hv heigen hflat
  exact ⟨q, hq0, hq2, orderedProfile_of_charpoly _ _ q hq0 hq2 hχ⟩

abbrev Joint := Fin 5 × Fin 5

def Flat (B : Matrix Joint Joint ℝ) : Prop :=
  ∀ x y : Fin 5 → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
    (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y))

def IsMaximizer (B : Matrix Joint Joint ℝ) : Prop :=
  B.PosSemidef ∧ B.trace = 1 ∧ Flat B ∧
    ∀ C : Matrix Joint Joint ℝ, C.PosSemidef → C.trace = 1 → Flat C →
      (C ^ 2).trace ≤ (B ^ 2).trace

private theorem isMaximizer_iff (B : Matrix Joint Joint ℝ) :
    IsMaximizer B ↔ B.PosSemidef ∧ B.trace = 1 ∧ Flat B ∧
      (B ^ 2).trace = (89 : ℝ) / 625 := by
  obtain ⟨⟨C, hC, hc, hfc, hpc⟩, hbound⟩ := sharp_normalized_flat_five_by_five_purity
  constructor
  · rintro ⟨hB, hb, hfb, hmax⟩
    refine ⟨hB, hb, hfb, le_antisymm (hbound ⟨B, hB, hb, hfb, rfl⟩) ?_⟩
    rw [← hpc]
    exact hmax C hC hc hfc
  · rintro ⟨hB, hb, hfb, hpb⟩
    refine ⟨hB, hb, hfb, fun D hD hd hfd => ?_⟩
    rw [hpb]
    exact hbound ⟨D, hD, hd, hfd, rfl⟩

private theorem exists_maximizer : ∃ B, IsMaximizer B := by
  obtain ⟨B, hB, hb, hf, hp⟩ := sharp_normalized_flat_five_by_five_purity.1
  exact ⟨B, (isMaximizer_iff B).2 ⟨hB, hb, hf, hp⟩⟩

noncomputable def leadingFive (A : Matrix Joint Joint ℝ) (hA : A.IsHermitian) : ℝ :=
  ((List.ofFn hA.eigenvalues₀).take 5).sum

private theorem norm_sq_eq_trace_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ‖A‖ ^ 2 = (A ^ 2).trace := by
  have ht : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [pow_two]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show A j i = A i j from congrFun (congrFun ht i) j, pow_two]

private theorem norm_sq_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖A - B‖ ^ 2 = (A ^ 2).trace + (B ^ 2).trace - 2 * (A * B).trace := by
  rw [norm_sq_eq_trace_sq (hA.sub hB), pow_two, sub_mul, mul_sub, mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
  simp only [pow_two]
  ring

private theorem sum_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (∑ j, f (hA.eigenvalues j)) = ∑ i, f (hA.eigenvalues₀ i) := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  rw [← e.sum_comp (fun j => f (hA.eigenvalues j))]
  simp [Matrix.IsHermitian.eigenvalues, e]

private theorem trace_sq_eq₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ i, hA.eigenvalues₀ i ^ 2 :=
  (trace_sq_eq_sum_eigenvalue_sq hA).trans (sum_eigenvalues₀ hA (fun x => x ^ 2))

private theorem ordered_spectrum_distance_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∑ i, (hA.eigenvalues₀ i - hB.eigenvalues₀ i)^2) ≤ ‖A - B‖ ^ 2 := by
  have h := RHLinalg.vonNeumann_trace_ineq hA hB
  change (A * B).trace ≤ _ at h
  have he : (∑ i, (hA.eigenvalues₀ i - hB.eigenvalues₀ i)^2) =
      (∑ i, hA.eigenvalues₀ i ^ 2) + (∑ i, hB.eigenvalues₀ i ^ 2) -
        2 * (∑ i, hA.eigenvalues₀ i * hB.eigenvalues₀ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, norm_sq_sub_eq hA hB, trace_sq_eq₀ hA, trace_sq_eq₀ hB]
  linarith

private theorem zipWith_ofFn {n : ℕ} (f : ℝ → ℝ → ℝ) (a b : Fin n → ℝ) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_zipWith, List.getElem?_ofFn]
  by_cases hi : i < n <;> simp [hi]

private theorem squared_profile_distance (q : ℝ) :
    (List.zipWith (fun x y : ℝ => (x - y)^2)
      (profile q) (profile 2)).sum = 6 * (2 - q)^2 := by
  norm_num [profile, List.replicate_succ, List.zipWith]
  ring

private theorem sharp_profile (B : Matrix Joint Joint ℝ) (hB : B.PosSemidef)
    (hflat : Flat B) (hp : (B ^ 2).trace = (89 : ℝ) / 625) :
    List.ofFn (hB.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian.eigenvalues₀ =
      profile 2 := by
  rw [profile_at_two]
  apply List.ext_getElem?
  intro n
  by_cases hn : n < 25
  · have h := raw_spectrum_of_maximal_flat_purity B hB hflat hp ⟨n, hn⟩
    have hlen : ([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ).length = 8 := rfl
    rw [List.getElem?_ofFn]
    simp only [show Fintype.card Joint = 25 by decide, hn, dite_true]
    change some ((hB.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian.eigenvalues₀
      (Fin.cast (by decide : 25 = Fintype.card Joint) ⟨n, hn⟩)) = _
    rw [h]
    change some (([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ)[n]?.getD 0) = _
    by_cases h8 : n < 8
    · rw [List.getElem?_append_left (by simpa only [hlen] using h8),
        List.getElem?_eq_getElem h8]
      rfl
    · rw [List.getElem?_append_right (by simpa only [hlen] using Nat.le_of_not_gt h8),
        hlen, List.getElem?_replicate]
      have ha : n - 8 < 17 := by omega
      have hb : ([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ)[n]? = none :=
        List.getElem?_eq_none (by simpa only [hlen] using Nat.le_of_not_gt h8)
      simp [ha, hb]
  · have hl : (([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ) ++ List.replicate 17 0).length = 25 := by decide
    rw [List.getElem?_ofFn, List.getElem?_eq_none (by rw [hl]; omega)]
    simp [show Fintype.card Joint = 25 by decide, hn]

private theorem anchored_maximizer_distance_lower
    {ρ : Type*} [Fintype ρ] (G : Matrix ρ Joint ℝ) (v : Joint → ℝ)
    (hv : v ⬝ᵥ v = 1) (heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (hflat : ∀ x y : Fin 5 → ℝ, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hR : (Gᵀ * G).IsHermitian)
    (B : Matrix Joint Joint ℝ) (hB : IsMaximizer B) :
    (2 / 3 : ℝ) * (19 - leadingFive (Gᵀ * G) hR)^2 ≤
      ‖Gᵀ * G - (25 : ℝ) • B‖ ^ 2 := by
  obtain ⟨hpB, _, hflatB, hpurB⟩ := (isMaximizer_iff B).1 hB
  let hS := (hpB.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian
  obtain ⟨q, _, _, hprofile⟩ := ordered_gram_profile G v hv heigen hflat
  have htarget : List.ofFn hS.eigenvalues₀ = profile 2 :=
    sharp_profile B hpB hflatB hpurB
  have hs := squared_profile_distance q
  rw [← hprofile, ← htarget, zipWith_ofFn, List.sum_ofFn] at hs
  have hl := ordered_spectrum_distance_le hR hS
  rw [hs] at hl
  rw [leadingFive, hprofile, profile_prefix]
  convert hl using 1
  ring

abbrev Rotation := Matrix (Fin 5) (Fin 5) ℝ

private theorem mul_transpose_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hK : Kᵀ * K = 1) : K * Kᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl ι)).mp hK

private theorem kronecker_orthogonal (P Q : Rotation) (hP : Pᵀ * P = 1)
    (hQ : Qᵀ * Q = 1) : (P ⊗ₖ Q)ᵀ * (P ⊗ₖ Q) = 1 := by
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hP, hQ,
    Matrix.one_kronecker_one]

private theorem trace_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A K : Matrix ι ι ℝ) (hK : Kᵀ * K = 1) : (Kᵀ * A * K).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, mul_transpose_eq_one K hK, Matrix.one_mul]

private theorem square_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A K : Matrix ι ι ℝ) (hK : Kᵀ * K = 1) : (Kᵀ * A * K)^2 = Kᵀ * A^2 * K := by
  simp only [pow_two, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc K Kᵀ, mul_transpose_eq_one K hK, Matrix.one_mul]

private theorem hermitian_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (K : Matrix ι ι ℝ) :
    (Kᵀ * A * K).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
    using Matrix.isHermitian_conjTranspose_mul_mul K hA

private theorem norm_sq_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (K : Matrix ι ι ℝ) (hK : Kᵀ * K = 1) :
    ‖Kᵀ * A * K‖^2 = ‖A‖^2 := by
  rw [norm_sq_eq_trace_sq (hermitian_conj hA K), square_conj A K hK,
    trace_conj (A^2) K hK, norm_sq_eq_trace_sq hA]

private theorem isMaximizer_conj (B : Matrix Joint Joint ℝ) (hB : IsMaximizer B)
    (P Q : Rotation) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    IsMaximizer ((P ⊗ₖ Q)ᵀ * B * (P ⊗ₖ Q)) := by
  obtain ⟨hp, ht, hf, h89⟩ := (isMaximizer_iff B).1 hB
  let K := P ⊗ₖ Q
  have hK := kronecker_orthogonal P Q hP hQ
  have hp' : (Kᵀ * B * K).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
      using hp.conjTranspose_mul_mul_same K
  refine (isMaximizer_iff _).2 ⟨hp', (trace_conj B K hK).trans ht, ?_, ?_⟩
  · intro x y
    change productVector x y ⬝ᵥ ((Kᵀ * B * K) *ᵥ productVector x y) = _
    rw [Matrix.mul_assoc Kᵀ, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, ← Matrix.mulVec_mulVec,
      show K *ᵥ productVector x y = productVector (P *ᵥ x) (Q *ᵥ y) from
        kronecker_productVector P Q x y,
      dotProduct_comm, hf, dot_mulVec_mulVec P, dot_mulVec_mulVec Q, hP, hQ, Matrix.one_mulVec, Matrix.one_mulVec]
  · exact (congrArg Matrix.trace (square_conj B K hK)).trans
      ((trace_conj (B^2) K hK).trans h89)

theorem isMaximizer_iff_productOrbit (C : Matrix Joint Joint ℝ) (hC : IsMaximizer C)
    (B : Matrix Joint Joint ℝ) : IsMaximizer B ↔
      ∃ P Q : Rotation, Pᵀ * P = 1 ∧ P.det = 1 ∧ Qᵀ * Q = 1 ∧ Q.det = 1 ∧
        B = (P ⊗ₖ Q)ᵀ * C * (P ⊗ₖ Q) := by
  constructor
  · intro hB
    obtain ⟨hpB, _, hfB, heB⟩ := (isMaximizer_iff B).1 hB
    obtain ⟨hpC, _, hfC, heC⟩ := (isMaximizer_iff C).1 hC
    exact maximal_flat_purity_same_special_orthogonal_orbit B C hpB hpC hfB hfC heB heC
  · rintro ⟨P, Q, hP, _, hQ, _, rfl⟩
    exact isMaximizer_conj C hC P Q hP hQ

private theorem scale_sub (A B : Matrix Joint Joint ℝ) (r : ℝ) :
    ‖r • A - r • B‖^2 = r^2 * ‖A - B‖^2 := by
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem raw_trace_sq (A : Matrix Joint Joint ℝ) (hA : A.IsHermitian)
    (q : ℝ) (hprofile : List.ofFn hA.eigenvalues₀ = profile q) :
    (A^2).trace = 65 + 6*q^2 := by
  have h := congrArg (fun l : List ℝ => (l.map (fun x => x^2)).sum) hprofile
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, profile_trace_square] at h
  exact (trace_sq_eq₀ hA).trans h

abbrev Coord := Fin 5 → ℝ
abbrev FourForm := Coord [⋀^Fin 4]→ₗ[ℝ] ℝ

private def axis (i : Fin 5) : Coord := Pi.single i 1

private def baseEntry (i j : Joint) : ℤ :=
  (if i.1 = i.2 ∧ j.1 = j.2 then 1 else 0) +
  (if i = j then 1 else 0) -
  (if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0)

private def base : Matrix Joint Joint ℝ := fun i j => baseEntry i j

private noncomputable def formMatrix (φ : FourForm) : Matrix Joint Joint ℝ :=
  fun i j => φ ![axis i.1, axis i.2, axis j.1, axis j.2] / 2

private theorem base_hermitian : base.IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [base, baseEntry, and_comm, eq_comm, Prod.mk.injEq]

private theorem base_trace : (base^2).trace = 65 := by
  have h : (∑ i : Joint, ∑ j : Joint, baseEntry i j * baseEntry j i) = 65 := by decide
  have hc := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at hc
  simpa only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, base] using hc

private theorem axis_dot (i j : Fin 5) : axis i ⬝ᵥ axis j = if i = j then 1 else 0 := by
  simp [axis, Pi.single_apply, eq_comm]

private theorem base_pairing (a b c d : Fin 5) :
    base (a,b) (c,d) = (axis a ⬝ᵥ axis b) * (axis c ⬝ᵥ axis d) +
      (axis a ⬝ᵥ axis c) * (axis b ⬝ᵥ axis d) -
      (axis a ⬝ᵥ axis d) * (axis b ⬝ᵥ axis c) := by
  simp only [base, baseEntry, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one,
    Int.cast_zero, axis_dot, Prod.mk.injEq]
  have term (p q : Prop) [Decidable p] [Decidable q] :
      (if p ∧ q then 1 else 0 : ℝ) = (if p then 1 else 0) * (if q then 1 else 0) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [term, term, term]

private theorem repeated_axes (φ : FourForm) (v : Fin 4 → Coord)
    (i j : Fin 4) (hij : i ≠ j) (h : v i = v j) : φ v = 0 :=
  φ.map_eq_zero_of_eq v h hij

private theorem base_form_trace (φ : FourForm) : (base * formMatrix φ).trace = 0 := by
  rw [Matrix.trace, ← Finset.sum_const_zero]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a,b⟩ _
  rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_const_zero]
  refine Finset.sum_congr rfl ?_
  rintro ⟨c,d⟩ _
  let v : Fin 4 → Coord := ![axis c, axis d, axis a, axis b]
  by_cases h₁ : a = b ∧ c = d
  · have hv : φ v = 0 := repeated_axes φ v 2 3 (by decide) (by simpa [v] using congrArg axis h₁.1)
    change base (a,b) (c,d) * (φ v / 2) = 0
    rw [hv, zero_div, mul_zero]
  by_cases h₂ : a = c ∧ b = d
  · have hv : φ v = 0 := repeated_axes φ v 0 2 (by decide) (by simpa [v] using congrArg axis h₂.1.symm)
    change base (a,b) (c,d) * (φ v / 2) = 0
    rw [hv, zero_div, mul_zero]
  by_cases h₃ : a = d ∧ b = c
  · have hv : φ v = 0 := repeated_axes φ v 1 2 (by decide) (by simpa [v] using congrArg axis h₃.1.symm)
    change base (a,b) (c,d) * (φ v / 2) = 0
    rw [hv, zero_div, mul_zero]
  simp [base, baseEntry, Prod.mk.injEq, h₁, h₂, h₃]

private theorem conj_pairing (A K : Matrix Joint Joint ℝ) (x y : Joint → ℝ) :
    x ⬝ᵥ ((Kᵀ * A * K) *ᵥ y) = (K *ᵥ x) ⬝ᵥ (A *ᵥ (K *ᵥ y)) := by
  rw [Matrix.mul_assoc Kᵀ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_comm]

private theorem aligned_matrix_of_pairing (A : Matrix Joint Joint ℝ)
    (P Q : Rotation) (φ : FourForm)
    (h : ∀ a b c d : Coord,
      productVector (P *ᵥ a) (Q *ᵥ b) ⬝ᵥ (A *ᵥ productVector (P *ᵥ c) (Q *ᵥ d)) =
        (a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) -
        (a ⬝ᵥ d) * (b ⬝ᵥ c) - φ ![a,b,c,d] / 2) :
    (P ⊗ₖ Q)ᵀ * A * (P ⊗ₖ Q) = base - formMatrix φ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have h' := h (axis a) (axis b) (axis c) (axis d)
  rw [← kronecker_productVector, ← kronecker_productVector, ← conj_pairing] at h'
  change productVector (Pi.single a 1) (Pi.single b 1) ⬝ᵥ
    (((P ⊗ₖ Q)ᵀ * A * (P ⊗ₖ Q)) *ᵥ productVector (Pi.single c 1) (Pi.single d 1)) = _ at h'
  rw [productVector_single, productVector_single] at h'
  rw [Matrix.sub_apply, base_pairing]
  simpa only [single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply,
    formMatrix] using h'

private theorem aligned_formula {ρ : Type*} [Fintype ρ] (G : Matrix ρ Joint ℝ)
    (v : Joint → ℝ) (hv : v ⬝ᵥ v = 1) (he : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (hf : ∀ x y : Coord, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    ∃ (M : Rotation) (φ : FourForm), Mᵀ * M = 1 ∧
      (M ⊗ₖ (1 : Rotation))ᵀ * (Gᵀ * G) * (M ⊗ₖ (1 : Rotation)) = base - formMatrix φ := by
  obtain ⟨M, φ, hM, hpair⟩ := ordered_gram_anchored_aligned_pairing G v hv he hf
  refine ⟨M, φ, hM, aligned_matrix_of_pairing _ M 1 φ ?_⟩
  intro a b c d
  simpa only [Matrix.one_mulVec] using hpair a b c d

private theorem form_norm_of_aligned (A : Matrix Joint Joint ℝ) (hA : A.IsHermitian)
    (K : Matrix Joint Joint ℝ) (hK : Kᵀ * K = 1) (φ : FourForm)
    (h : Kᵀ * A * K = base - formMatrix φ) :
    ‖formMatrix φ‖^2 = (A^2).trace - 65 := by
  have herm := hermitian_conj hA K
  have hf : formMatrix φ = base - Kᵀ * A * K := by rw [h, sub_sub_cancel]
  have hfH : (formMatrix φ).IsHermitian := hf ▸ base_hermitian.sub herm
  have hsq := norm_sq_conj hA K hK
  rw [h, norm_sq_sub_eq base_hermitian hfH, base_trace, base_form_trace,
    norm_sq_eq_trace_sq hA] at hsq
  rw [norm_sq_eq_trace_sq hfH]
  linarith only [hsq]

private noncomputable def normal (φ : FourForm) : Coord :=
  fun i => (-1 : ℝ) ^ (i : ℕ) * φ (fun j => (Pi.basisFun ℝ (Fin 5)) (i.succAbove j))

private theorem formMatrix_smul (c : ℝ) (φ : FourForm) :
    formMatrix (c • φ) = c • formMatrix φ := by
  ext i j
  change (c * φ _) / 2 = c * (φ _ / 2)
  ring

private theorem scaled_normal_match (φ ψ : FourForm) (hφ : formMatrix φ ≠ 0)
    (hψ : normal ψ ⬝ᵥ normal ψ = 4) :
    ∃ (T : Rotation) (c : ℝ), Tᵀ * T = 1 ∧ 0 < c ∧
      ∀ u : Fin 4 → Coord, ψ (fun i => T *ᵥ u i) = (c • φ) u := by
  let n := normal φ
  let volume := (Pi.basisFun ℝ (Fin 5)).det
  have hp : φ = volume.curryLeft n := alternating_eq_determinant_contraction φ
  have hn : n ≠ 0 := by
    intro he
    have hzero : φ = 0 := by simpa [he] using hp
    apply hφ
    ext i j
    simp [formMatrix, hzero]
  have hz : 0 < n ⬝ᵥ n := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (n i))
    (Ne.symm fun h => hn (dotProduct_self_eq_zero.mp h))
  let c := 2 / Real.sqrt (n ⬝ᵥ n)
  have hc : 0 < c := div_pos (by norm_num) (Real.sqrt_pos.2 hz)
  have he : (c • n) ⬝ᵥ (c • n) = normal ψ ⬝ᵥ normal ψ := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hψ]
    have hs := Real.sq_sqrt hz.le
    rw [← hs]
    dsimp only [c]
    field_simp [(Real.sqrt_pos.2 hz).ne']
    ring
  obtain ⟨T, hT, hdet, hTn⟩ := exists_det_one_orthogonal_mulVec (c • n) (normal ψ) he
  refine ⟨T, c, hT, hc, fun u => ?_⟩
  have hs : ψ = volume.curryLeft (normal ψ) := alternating_eq_determinant_contraction ψ
  rw [hs, ← hTn]
  change ((Pi.basisFun ℝ (Fin 5)).det.curryLeft (T *ᵥ (c • n))) (fun i => T *ᵥ u i)
    = (c • φ) u
  rw [determinant_contraction_pullback, hdet, one_mul, hp]
  exact congrFun (congrArg DFunLike.coe (volume.curryLeft.map_smul c n)) u

private theorem orthogonal_mul (P Q : Rotation) (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    (P * Q)ᵀ * (P * Q) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Pᵀ, hP, Matrix.one_mul, hQ]

private theorem sharp_reference_alignment (C : Matrix Joint Joint ℝ) (hC : IsMaximizer C) :
    ∃ (N : Rotation) (ψ : FourForm), Nᵀ * N = 1 ∧ normal ψ ⬝ᵥ normal ψ = 4 ∧
      ∀ a b c d : Coord,
        productVector (N *ᵥ a) b ⬝ᵥ (((25 : ℝ) • C) *ᵥ productVector (N *ᵥ c) d) =
          (a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) -
            (a ⬝ᵥ d) * (b ⬝ᵥ c) - ψ ![a,b,c,d] / 2 := by
  obtain ⟨hc, _, hf, hp⟩ := (isMaximizer_iff C).1 hC
  obtain ⟨G, hG, hflat, h89, v, hv, he⟩ := exists_anchored_factor_of_maximal_flat_purity C hc hf hp
  obtain ⟨N, ψ, hN, hn, hread⟩ :=
    ordered_gram_anchored_alternating_pairing G v hv he hflat h89
  rw [hG] at hread
  exact ⟨N, ψ, hN, hn, hread⟩

private theorem rotated_alignment (A : Matrix Joint Joint ℝ)
    (N T : Rotation) (hT : Tᵀ * T = 1) (ψ χ : FourForm)
    (h : ∀ a b c d : Coord,
        productVector (N *ᵥ a) b ⬝ᵥ (A *ᵥ productVector (N *ᵥ c) d) =
          (a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) -
            (a ⬝ᵥ d) * (b ⬝ᵥ c) - ψ ![a,b,c,d] / 2)
    (hForm : ∀ u : Fin 4 → Coord, ψ (fun i => T *ᵥ u i) = χ u) :
    ((N * T) ⊗ₖ T)ᵀ * A * ((N * T) ⊗ₖ T) = base - formMatrix χ := by
  apply aligned_matrix_of_pairing
  intro a b c d
  have ht := h (T *ᵥ a) (T *ᵥ b) (T *ᵥ c) (T *ᵥ d)
  have htuple : (![T *ᵥ a, T *ᵥ b, T *ᵥ c, T *ᵥ d] : Fin 4 → Coord) =
      fun i => T *ᵥ (![a,b,c,d] : Fin 4 → Coord) i := by
    funext i
    fin_cases i <;> rfl
  rw [htuple, hForm] at ht
  simpa only [Matrix.mulVec_mulVec, dot_mulVec_mulVec T, hT, Matrix.one_mulVec] using ht

private theorem trace_raw_sharp (C : Matrix Joint Joint ℝ) (hC : IsMaximizer C) :
    (((25 : ℝ) • C)^2).trace = 89 := by
  have hp := ((isMaximizer_iff C).1 hC).2.2.2
  rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, ← pow_two C, hp]
  norm_num

private theorem match_distance (A : Matrix Joint Joint ℝ) (hA : A.IsHermitian)
    (C : Matrix Joint Joint ℝ) (hC : IsMaximizer C) (M N T : Rotation)
    (hM : Mᵀ * M = 1) (hN : Nᵀ * N = 1) (hT : Tᵀ * T = 1) (φ χ : FourForm)
    (hAread : (M ⊗ₖ (1 : Rotation))ᵀ * A * (M ⊗ₖ (1 : Rotation)) = base - formMatrix φ)
    (hCread : ((N * T) ⊗ₖ T)ᵀ * ((25 : ℝ) • C) * ((N * T) ⊗ₖ T) = base - formMatrix χ) :
    ∃ B, IsMaximizer B ∧ ‖A - (25 : ℝ) • B‖^2 = ‖formMatrix χ - formMatrix φ‖^2 := by
  let P := N * T * Mᵀ
  let F := P ⊗ₖ T
  let E := M ⊗ₖ (1 : Rotation)
  let K := (N * T) ⊗ₖ T
  have hp : Pᵀ * P = 1 :=
    orthogonal_mul _ _ (orthogonal_mul N T hN hT)
      (by simpa only [Matrix.transpose_transpose] using mul_transpose_eq_one M hM)
  have hFE : F * E = K := by
    change (P ⊗ₖ T) * (M ⊗ₖ (1 : Rotation)) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    simp [P, K, Matrix.mul_assoc, hM]
  let B := Fᵀ * C * F
  have hB : IsMaximizer B := isMaximizer_conj C hC P T hp hT
  have hBherm := (((isMaximizer_iff B).1 hB).1.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian
  refine ⟨B, hB, ?_⟩
  have hk : Eᵀ * ((25 : ℝ) • B) * E = Kᵀ * ((25 : ℝ) • C) * K := by
    rw [← hFE, Matrix.transpose_mul]
    simp only [B, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hconj := norm_sq_conj (hA.sub hBherm) E (kronecker_orthogonal M 1 hM (by simp))
  rw [Matrix.mul_sub, Matrix.sub_mul, hk] at hconj
  change ‖(M ⊗ₖ (1 : Rotation))ᵀ * A * (M ⊗ₖ (1 : Rotation)) -
    ((N * T) ⊗ₖ T)ᵀ * ((25 : ℝ) • C) * ((N * T) ⊗ₖ T)‖^2 = _ at hconj
  rw [hAread, hCread, show (base - formMatrix φ) - (base - formMatrix χ) =
    formMatrix χ - formMatrix φ by abel] at hconj
  exact hconj.symm

private theorem anchored_maximizer_distance_attained
    {ρ : Type*} [Fintype ρ] (G : Matrix ρ Joint ℝ) (v : Joint → ℝ)
    (hv : v ⬝ᵥ v = 1) (heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (hflat : ∀ x y : Coord, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hR : (Gᵀ * G).IsHermitian) :
    ∃ B, IsMaximizer B ∧ ‖Gᵀ * G - (25 : ℝ) • B‖^2 =
      (2 / 3 : ℝ) * (19 - leadingFive (Gᵀ * G) hR)^2 := by
  let A := Gᵀ * G
  obtain ⟨q, hq0, _, hprofile⟩ := ordered_gram_profile G v hv heigen hflat
  have htrace := raw_trace_sq A hR q hprofile
  have hprefix : leadingFive A hR = 13 + 3*q := by
    rw [leadingFive, hprofile, profile_prefix]
  change (∃ B, IsMaximizer B ∧ ‖A - (25 : ℝ) • B‖^2 = (2/3 : ℝ) * (19 - leadingFive A hR)^2)
  rw [hprefix,
    show (2/3 : ℝ) * (19 - (13 + 3*q))^2 = 6 * (2 - q)^2 by ring]
  obtain ⟨M, φ, hM, hAread⟩ := aligned_formula G v hv heigen hflat
  obtain ⟨C, hC⟩ := exists_maximizer
  obtain ⟨N, ψ, hN, hnψ, hCread⟩ := sharp_reference_alignment C hC
  have hhA := form_norm_of_aligned A hR _ (kronecker_orthogonal M 1 hM (by simp)) φ hAread
  have hnφ : ‖formMatrix φ‖^2 = 6*q^2 := by linarith only [hhA, htrace]
  have hhermC := (((isMaximizer_iff C).1 hC).1.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian
  have measure (T : Rotation) (hT : Tᵀ * T = 1) (χ : FourForm)
      (hχ : ((N * T) ⊗ₖ T)ᵀ * ((25 : ℝ) • C) * ((N * T) ⊗ₖ T) =
        base - formMatrix χ) : ‖formMatrix χ‖^2 = 24 := by
    rw [form_norm_of_aligned _ hhermC _
      (kronecker_orthogonal _ T (orthogonal_mul N T hN hT) hT) χ hχ, trace_raw_sharp C hC]
    norm_num
  by_cases hz : q = 0
  · have hzero : formMatrix φ = 0 := by
      apply norm_eq_zero.mp
      simpa [hz] using hnφ
    have hh := rotated_alignment _ N 1 (by simp) ψ ψ hCread (fun u => by simp)
    obtain ⟨B, hB, he⟩ := match_distance A hR C hC M N 1 hM hN (by simp) φ ψ hAread hh
    refine ⟨B, hB, ?_⟩
    rw [he, hzero, sub_zero, measure 1 (by simp) ψ hh, hz]
    norm_num
  · have hf : formMatrix φ ≠ 0 := by
      intro h
      have hs : q^2 = 0 := by simpa [h] using hnφ.symm
      exact hz ((sq_eq_zero_iff).1 hs)
    obtain ⟨T, c, hT, hc, hform⟩ := scaled_normal_match φ ψ hf hnψ
    have hh := rotated_alignment _ N T hT ψ (c • φ) hCread hform
    have hy := measure T hT (c • φ) hh
    rw [formMatrix_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnφ] at hy
    have hcq : c*q = 2 := by
      apply (sq_eq_sq₀ (mul_nonneg hc.le hq0) (by norm_num)).1
      calc (c*q)^2 = c^2 * (6*q^2) / 6 := by ring
        _ = (2 : ℝ)^2 := by rw [hy]; norm_num
    obtain ⟨B, hB, he⟩ := match_distance A hR C hC M N T hM hN hT φ (c • φ) hAread hh
    refine ⟨B, hB, ?_⟩
    have hsub : c • formMatrix φ - formMatrix φ = (c - 1) • formMatrix φ := by
      rw [sub_smul, one_smul]
    rw [he, formMatrix_smul, hsub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnφ]
    calc (c - 1)^2 * (6*q^2) = 6 * (c*q - q)^2 := by ring
      _ = 6 * (2-q)^2 := by rw [hcq]

theorem anchored_maximizer_distance
    {ρ : Type*} [Fintype ρ] (G : Matrix ρ Joint ℝ) (v : Joint → ℝ)
    (hv : v ⬝ᵥ v = 1) (heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (hflat : ∀ x y : Coord, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let hR : (Gᵀ * G).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self G
    IsLeast {d : ℝ | ∃ B, IsMaximizer B ∧ d = ‖Gᵀ * G - (25 : ℝ) • B‖^2}
      ((2 / 3 : ℝ) * (19 - leadingFive (Gᵀ * G) hR)^2) := by
  dsimp only
  constructor
  · obtain ⟨B, hB, h⟩ := anchored_maximizer_distance_attained G v hv heigen hflat _
    exact ⟨B, hB, h.symm⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact anchored_maximizer_distance_lower G v hv heigen hflat _ B hB

theorem anchored_normalized_maximizer_distance
    {ρ : Type*} [Fintype ρ] (G : Matrix ρ Joint ℝ) (v : Joint → ℝ)
    (hv : v ⬝ᵥ v = 1) (heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (hflat : ∀ x y : Coord, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let hR : (Gᵀ * G).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self G
    IsLeast {d : ℝ | ∃ B, IsMaximizer B ∧ d = ‖(25 : ℝ)⁻¹ • (Gᵀ * G) - B‖^2}
      (2 * (19 - leadingFive (Gᵀ * G) hR)^2 / 1875) := by
  dsimp only
  have hs (B : Matrix Joint Joint ℝ) :
      ‖(25 : ℝ)⁻¹ • (Gᵀ * G) - B‖^2 = (1/625 : ℝ) * ‖Gᵀ * G - (25 : ℝ) • B‖^2 := by
    have h := scale_sub (Gᵀ * G) ((25 : ℝ) • B) ((25 : ℝ)⁻¹)
    rw [smul_smul] at h
    norm_num at h
    simpa only [one_div] using h
  constructor
  · obtain ⟨B, hB, h⟩ := anchored_maximizer_distance_attained G v hv heigen hflat _
    refine ⟨B, hB, ?_⟩
    rw [hs, h]
    ring
  · rintro _ ⟨B, hB, rfl⟩
    rw [hs]
    have hR : (Gᵀ * G).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self G
    have h := anchored_maximizer_distance_lower G v hv heigen hflat hR B hB
    linarith only [h]

theorem anchored_normalized_productOrbit_distance
    {ρ : Type*} [Fintype ρ] (G : Matrix ρ Joint ℝ) (v : Joint → ℝ)
    (hv : v ⬝ᵥ v = 1) (heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (hflat : ∀ x y : Coord, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (C : Matrix Joint Joint ℝ) (hC : IsMaximizer C) :
    let hR : (Gᵀ * G).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self G
    IsLeast {d : ℝ | ∃ P Q : Rotation, Pᵀ * P = 1 ∧ P.det = 1 ∧ Qᵀ * Q = 1 ∧ Q.det = 1 ∧
      d = ‖(25 : ℝ)⁻¹ • (Gᵀ * G) - (P ⊗ₖ Q)ᵀ * C * (P ⊗ₖ Q)‖^2}
      (2 * (19 - leadingFive (Gᵀ * G) hR)^2 / 1875) := by
  dsimp only
  have hset :
      {d : ℝ | ∃ P Q : Rotation, Pᵀ * P = 1 ∧ P.det = 1 ∧ Qᵀ * Q = 1 ∧ Q.det = 1 ∧
        d = ‖(25 : ℝ)⁻¹ • (Gᵀ * G) - (P ⊗ₖ Q)ᵀ * C * (P ⊗ₖ Q)‖^2}
      = {d : ℝ | ∃ B, IsMaximizer B ∧ d = ‖(25 : ℝ)⁻¹ • (Gᵀ * G) - B‖^2} := by
    ext d
    constructor
    · rintro ⟨P, Q, hP, _, hQ, _, hd⟩
      exact ⟨_, isMaximizer_conj C hC P Q hP hQ, hd⟩
    · rintro ⟨B, hB, hd⟩
      obtain ⟨P, Q, hP, hp, hQ, hq, rfl⟩ := (isMaximizer_iff_productOrbit C hC B).1 hB
      exact ⟨P, Q, hP, hp, hQ, hq, hd⟩
  rw [hset]
  exact anchored_normalized_maximizer_distance G v hv heigen hflat

end D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius
