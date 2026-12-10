/- GID: D5/S3/QuadraticForms/SignedSkewPolynomial
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/SignedSkewPolynomial
   mirror-E: none(waiver:kernel-checked-alternating-form)
   anchors: []
   utility: none
   digest: Continuous odd real skew families of order two modulo four have a signed singularity function. -/

import D5.S0.Certificates.Combinatorics.NormalizedPfaffian
import D5.S3.QuadraticForms.SymplecticBasis
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real

namespace D5.S3.QuadraticForms.SignedSkewPolynomial

set_option autoImplicit false

open scoped BigOperators Matrix
open D5.S3.Combinatorics.PerfectMatchings.CanonicalPairListing
open D5.S0.Certificates.Combinatorics.DeformedJucysMurphyNoncommutation (e ep)
open D5.S0.Certificates.IshikawaKoutschanMotzkinPfaffianRefutation (normalizedListings)
open D5.S3.QuadraticForms.SymplecticBasis

private abbrev Position (m : ℕ) := Fin (2 * m)

private def slots (m : ℕ) : Fin m × Fin 2 ≃ Position m :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))

@[simp] private theorem slots_zero {m : ℕ} (i : Fin m) : slots m (i, 0) = first i := by
  apply Fin.ext
  simp [slots, first]

@[simp] private theorem slots_one {m : ℕ} (i : Fin m) : slots m (i, 1) = second i := by
  apply Fin.ext
  simp [slots, second, Nat.add_comm]

private noncomputable def pairMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) : MultilinearMap ℝ (fun _ : Fin 2 => V) ℝ where
  toFun v := B (v 0) (v 1)
  map_update_add' v i x y := by
    classical
    fin_cases i <;> simp
  map_update_smul' v i c x := by
    classical
    fin_cases i <;> simp

private noncomputable def pairProduct {V : Type*} [AddCommGroup V] [Module ℝ V]
    (m : ℕ) (B : LinearMap.BilinForm ℝ V) :
    MultilinearMap ℝ (fun _ : Position m => V) ℝ :=
  ((MultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compMultilinearMap
    (fun _ => pairMap B)).domDomCongr
      ((Equiv.sigmaEquivProd (Fin m) (Fin 2)).trans (slots m))

private theorem pairProduct_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (B : LinearMap.BilinForm ℝ V) (v : Position m → V) :
    pairProduct m B v = ∏ i : Fin m, B (v (first i)) (v (second i)) := by
  simp [pairProduct, MultilinearMap.domDomCongr, MultilinearMap.compMultilinearMap, pairMap,
    Sigma.curry]

private noncomputable def pairingAlternatization {V : Type*} [AddCommGroup V] [Module ℝ V]
    (m : ℕ) (B : LinearMap.BilinForm ℝ V) : V [⋀^Position m]→ₗ[ℝ] ℝ :=
  (pairProduct m B).alternatization

private theorem pairingAlternatization_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (B : LinearMap.BilinForm ℝ V) (v : Position m → V) :
    pairingAlternatization m B v =
      ∑ σ : Equiv.Perm (Position m), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin m, B (v (σ (first i))) (v (σ (second i))) := by
  simp [pairingAlternatization, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr, pairProduct_apply, zsmul_eq_mul, Units.smul_def]

/-- The unnormalized signed matching polynomial, given by all pair listings. -/
private noncomputable def signedPolynomial {m : ℕ} (A : Matrix (Position m) (Position m) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Position m), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ i : Fin m, A (σ (first i)) (σ (second i))

private theorem continuous_signedPolynomial {m : ℕ} {X : Type*} [TopologicalSpace X]
    (A : X → Matrix (Position m) (Position m) ℝ)
    (hA : ∀ i j, Continuous (fun x => A x i j)) :
    Continuous (fun x => signedPolynomial (A x)) := by
  unfold signedPolynomial
  refine continuous_finsetSum _ (fun σ _ => continuous_const.mul ?_)
  exact continuous_finsetProd _ (fun i _ => hA (σ (first i)) (σ (second i)))

private theorem signedPolynomial_neg {m : ℕ} (hm : Odd m)
    (A : Matrix (Position m) (Position m) ℝ) :
    signedPolynomial (-A) = -signedPolynomial A := by
  classical
  unfold signedPolynomial
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.neg_apply, ← neg_one_mul (A _ _), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hm.neg_one_pow]
  ring

private def orientation {m : ℕ} (x y : Position m) : ℤˣ :=
  if x < y then 1 else -1

private theorem orientation_reverse {m : ℕ} (x y : Position m) (h : x ≠ y) :
    orientation y x = -orientation x y := by
  rcases lt_or_gt_of_ne h with hxy | hyx
  · simp [orientation, hxy, not_lt_of_gt hxy]
  · simp [orientation, hyx, not_lt_of_gt hyx]

private theorem partner_first {m : ℕ} (i : Fin m) : (e m).val (first i) = second i := by
  apply Fin.ext
  simp [e, ep, first, second]

private theorem partner_second {m : ℕ} (i : Fin m) : (e m).val (second i) = first i := by
  apply Fin.ext
  simp [e, ep, first, second]

private theorem first_lt_second {m : ℕ} (i : Fin m) : first i < second i := by
  change 2 * i.val < 2 * i.val + 1
  omega

private theorem canonical_partner {m : ℕ} :
    canonicalListing (e m) = (1 : Equiv.Perm (Position m)) := by
  have hnormalized : (1 : Equiv.Perm (Position m)) ∈ normalizedListings m := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, first_lt_second, ?_⟩
    intro i j hij
    change 2 * i.val < 2 * j.val
    exact Nat.mul_lt_mul_of_pos_left hij (by decide)
  have hp : pairingOfListing (1 : Equiv.Perm (Position m)) = e m :=
    (pairing_eq_iff _ _).mpr (fun i => partner_first i)
  have h := congrArg (fun p => ((listingEquiv m).symm p).val) hp
  exact h.symm.trans (congrArg Subtype.val ((listingEquiv m).left_inv ⟨1, hnormalized⟩))

private theorem listingValue_partner {m : ℕ} (σ : Equiv.Perm (Position m))
    (hs : pairingOfListing σ = e m) : listingValue orientation σ = 1 := by
  rw [listing_value_canonical orientation orientation_reverse, hs, canonical_partner]
  simp [listingValue, orientation, first_lt_second]

private def pairIndex {m : ℕ} (x : Fin m × Fin 2) : Fin m ⊕ Fin m :=
  if x.2 = 0 then Sum.inl x.1 else Sum.inr x.1

private theorem pairingAlternatization_ne_zero_of_symplecticBasis {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsAlt) {b : Module.Basis (Fin m ⊕ Fin m) ℝ V}
    (hb : IsSymplecticBasis B b) : pairingAlternatization m B ≠ 0 := by
  classical
  let g : Position m → V := fun x => b (pairIndex ((slots m).symm x))
  have hfirst (i : Fin m) : g (first i) = b (Sum.inl i) := by
    have h : (slots m).symm (first i) = (i, 0) := by rw [← slots_zero i, Equiv.symm_apply_apply]
    simp [g, h, pairIndex]
  have hsecond (i : Fin m) : g (second i) = b (Sum.inr i) := by
    have h : (slots m).symm (second i) = (i, 1) := by rw [← slots_one i, Equiv.symm_apply_apply]
    simp [g, h, pairIndex]
  have hform (x y : Position m) :
      B (g x) (g y) = if (e m).val x = y then ((orientation x y : ℤ) : ℝ) else 0 := by
    obtain ⟨i, rfl | rfl⟩ := index_cases x <;>
      obtain ⟨j, rfl | rfl⟩ := index_cases y
    · rw [hfirst, hfirst, partner_first, hb.inl_inl, ite_eq_right]
      intro h
      have hv := congrArg Fin.val h
      simp only [first, second] at hv
      omega
    · rw [hfirst, hsecond, partner_first]
      by_cases h : i = j
      · subst j
        simp [hb.inl_inr_self, orientation, first_lt_second]
      · rw [hb.inl_inr_of_ne i j h, ite_eq_right]
        intro heq
        have hv := congrArg Fin.val heq
        simp only [second] at hv
        exact h (Fin.ext (by omega))
    · rw [hsecond, hfirst, partner_second,
        ← LinearMap.IsAlt.neg hB (b (Sum.inl j)) (b (Sum.inr i))]
      by_cases h : j = i
      · subst j
        simp [hb.inl_inr_self, orientation, not_lt_of_gt (first_lt_second i)]
      · rw [hb.inl_inr_of_ne j i h, neg_zero, ite_eq_right]
        intro heq
        have hv := congrArg Fin.val heq
        simp only [first] at hv
        exact h (Fin.ext (by omega))
    · rw [hsecond, hsecond, partner_second, hb.inr_inr, ite_eq_right]
      intro h
      have hv := congrArg Fin.val h
      simp only [first, second] at hv
      omega
  have hterm (σ : Equiv.Perm (Position m)) :
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∏ i : Fin m, B (g (σ (first i))) (g (σ (second i)))) =
          if pairingOfListing σ = e m then 1 else 0 := by
    split_ifs with hs
    · have hpartners (i : Fin m) : (e m).val (σ (first i)) = σ (second i) :=
        (pairing_eq_iff σ (e m)).mp hs i
      simp_rw [hform, hpartners, ite_true]
      have hsign := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) (listingValue_partner σ hs)
      simpa [listingValue] using hsign
    · have hn := not_forall.mp (mt ((pairing_eq_iff σ (e m)).mpr) hs)
      obtain ⟨i, hi⟩ := hn
      change (e m).val (σ (first i)) ≠ σ (second i) at hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hform, hi]), mul_zero]
  intro hzero
  have hpositive : (0 : ℝ) <
      ∑ σ : Equiv.Perm (Position m), if pairingOfListing σ = e m then 1 else 0 := by
    refine Finset.sum_pos' (fun σ _ => by split_ifs <;> norm_num)
      ⟨1, Finset.mem_univ _, ?_⟩
    have h : pairingOfListing (1 : Equiv.Perm (Position m)) = e m :=
      (pairing_eq_iff _ _).mpr (fun i => partner_first i)
    simp [h]
  have hvalue := pairingAlternatization_apply B g
  simp_rw [hterm] at hvalue
  rw [hzero, zero_apply] at hvalue
  exact (ne_of_gt hpositive) hvalue.symm

private theorem det_eq_zero_of_signedPolynomial_eq_zero {m : ℕ}
    (A : Matrix (Position m) (Position m) ℝ)
    (hskew : Aᵀ = -A) (hzero : signedPolynomial A = 0) : A.det = 0 := by
  classical
  by_contra hn
  let std := Pi.basisFun ℝ (Position m)
  let B := A.toBilin'
  have hstd (i j : Position m) : B (std i) (std j) = A i j := by
    simp [B, std, Pi.basisFun_apply]
  have hB : B.IsAlt := by
    change LinearMap.IsAlt B
    rw [LinearMap.isAlt_iff_eq_neg_flip]
    apply std.ext
    intro i
    apply std.ext
    intro j
    simp only [LinearMap.neg_apply, LinearMap.flip_apply, hstd]
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrArg (fun M : Matrix (Position m) (Position m) ℝ => M j i) hskew
  have hnd : B.Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hn
  obtain ⟨k, b, hb⟩ := exists_isSymplecticBasis hB hnd
  have hk : k = m := by
    have hcard := (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis std)
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  subst k
  have hstdZero : pairingAlternatization m B std = 0 := by
    simpa [pairingAlternatization_apply, hstd, signedPolynomial] using hzero
  apply pairingAlternatization_ne_zero_of_symplecticBasis hB hb
  apply std.ext_alternating
  intro v hv
  let σ := Equiv.ofBijective v ⟨hv, Finite.surjective_of_injective hv⟩
  change pairingAlternatization m B (std ∘ σ) = 0
  rw [AlternatingMap.map_perm, hstdZero, smul_zero]

/-- An entrywise continuous odd family of real skew matrices of order twice an
odd number has a continuous odd scalar function whose zeros are singular parameters. -/
theorem exists_continuous_odd_of_skewFamily {m : ℕ} (hm : Odd m)
    {X : Type*} [TopologicalSpace X] [Neg X]
    (A : X → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hcont : ∀ i j, Continuous (fun x => A x i j))
    (hneg : ∀ x, A (-x) = -A x)
    (hskew : ∀ x, (A x)ᵀ = -A x) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f (-x) = -f x) ∧
      ∀ x, f x = 0 → (A x).det = 0 := by
  refine ⟨fun x => signedPolynomial (A x), continuous_signedPolynomial A hcont, ?_, ?_⟩
  · intro x
    change signedPolynomial (A (-x)) = -signedPolynomial (A x)
    rw [hneg, signedPolynomial_neg hm]
  · intro x hx
    exact det_eq_zero_of_signedPolynomial_eq_zero (A x) (hskew x) hx

#print axioms exists_continuous_odd_of_skewFamily

end D5.S3.QuadraticForms.SignedSkewPolynomial
