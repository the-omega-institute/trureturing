/- GID: D5/S3/LinearAlgebra/GaloisSubspaces/LayerRigidity
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/GaloisSubspaces/LayerRigidity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: All bijections turning the Gray step into the Frobenius map preserve a proper layer exactly when its index is a power of p. -/

/-
admission_basis: escape-witness
layer_preserved_iff: content.  escape_witness: the inverse of an equivariant bijection onto a field
  is again equivariant, so a layer preserved by all of them is closed under inversion, and Hua's
  identity makes it a subfield.
-/

import D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords

/-!
# Which layers do all equivariant bijections share?

Let `K` be a finite field with `q` elements and let `L/K` be an extension whose degree `n` is a
power of the characteristic `p`.  Linear bijections `φ` from the words of length `n` over `K` to `L`
with `φ (w + S w) = φ w ^ q` map the layer `{w | S ^ k w = 0}` onto the zeros of the `k`-th iterate
of `z ↦ z ^ q - z`, for every `k`.  Without linearity this survives exactly for the layers whose
index is a power of `p` and for the layers with `k ≥ n`, which contain all words.
-/

set_option autoImplicit false

open Module

namespace D5.S3.LinearAlgebra.GaloisSubspaces.LayerRigidity

open CyclicExtensions FrobeniusLattice ShiftWords

section Inverse
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Hua's identity: a subspace closed under inversion contains `a * a * b` with `a` and `b`. -/
private lemma mul_mul_mem {V : Submodule K L} (hinv : ∀ x ∈ V, x⁻¹ ∈ V) {a b : L} (ha : a ∈ V)
    (hb : b ∈ V) : a * a * b ∈ V := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  rcases eq_or_ne (a * b) 1 with h1 | h1
  · rwa [mul_assoc, h1, mul_one]
  have hc : b⁻¹ - a ≠ 0 := fun h => h1 (by rw [← sub_eq_zero.1 h, inv_mul_cancel₀ hb0])
  have hd : 1 - a * b ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have key : a * a * b = a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ := by
    have h2 : a⁻¹ + (b⁻¹ - a)⁻¹ = (a * (1 - a * b))⁻¹ := by
      have h3 : b⁻¹ - a = (1 - a * b) * b⁻¹ := by
        rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
      rw [h3]
      field_simp
      ring
    rw [h2, inv_inv]; ring
  rw [key]
  exact V.sub_mem ha (hinv _ (V.add_mem (hinv _ ha) (hinv _ (V.sub_mem (hinv _ hb) ha))))

/-- A subspace that contains `1`, is closed under inversion and consists of `q`-th powers of its
elements is closed under multiplication. -/
private lemma mul_mem [Finite K] {V : Submodule K L} (h1 : (1 : L) ∈ V)
    (hinv : ∀ x ∈ V, x⁻¹ ∈ V) (hpow : ∀ x ∈ V, ∃ y ∈ V, y ^ Nat.card K = x) {a b : L} (ha : a ∈ V)
    (hb : b ∈ V) : a * b ∈ V := by
  rcases Nat.even_or_odd (Nat.card K) with ⟨i, hi⟩ | hodd
  · obtain ⟨c, hc, rfl⟩ := hpow a ha
    have : ∀ i : ℕ, c ^ (i + i) * b ∈ V := by
      intro i
      induction i with
      | zero => simpa using hb
      | succ i ih =>
        have := mul_mul_mem hinv hc ih
        rwa [← mul_assoc, ← pow_two, ← pow_add, show 2 + (i + i) = i + 1 + (i + 1) by omega] at this
    rw [hi]
    exact this i
  · have h2 : (2 : K) ≠ 0 := by
      intro h2
      have := Fintype.ofFinite K
      have h3 := FiniteField.cast_card_eq_zero K
      rw [← Nat.card_eq_fintype_card] at h3
      obtain ⟨i, hi⟩ := hodd
      rw [hi, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, Nat.cast_one,
        zero_add] at h3
      exact one_ne_zero h3
    have hsq : ∀ {x}, x ∈ V → x * x ∈ V := fun {x} hx => by
      simpa using mul_mul_mem hinv hx h1
    have h4 : (2 : K) • (a * b) ∈ V := by
      have : (2 : K) • (a * b) = (a + b) * (a + b) - a * a - b * b := by
        rw [Algebra.smul_def, map_ofNat]; ring
      rw [this]
      exact V.sub_mem (V.sub_mem (hsq (V.add_mem ha hb)) (hsq ha)) (hsq hb)
    simpa [smul_smul, inv_mul_cancel₀ h2] using V.smul_mem (2 : K)⁻¹ h4

end Inverse

section Rigidity
variable (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite L]
  [CharP K p]

/-- **Which layers all equivariant bijections share.**  Let `K` be a finite field with `q` elements
and characteristic `p`, and let `L/K` be an extension of degree `n = p ^ a`.  Every bijection `φ`
from the words of length `n` over `K` to `L` with `φ (w + S w) = φ w ^ q` maps the words with
`S ^ k w = 0` onto the zeros in `L` of the `k`-th iterate of `z ↦ z ^ q - z` if and only if `k` is a
power of `p` or `k ≥ n`.  For `k ≥ n` both sets are everything.  In degrees that are not powers of
`p` there is no such bijection, by `exists_injective_equivariant_iff`. -/
theorem layer_preserved_iff {n a : ℕ} (hn : finrank K L = n) (ha : n = p ^ a) (k : ℕ) :
    (∀ φ : (Fin n → K) ≃ L, (∀ w, φ (w + shift K n w) = φ w ^ Nat.card K) →
        φ '' {w | (shift K n ^ k) w = 0} = {z | (fun z : L => z ^ Nat.card K - z)^[k] z = 0}) ↔
      (∃ j, k = p ^ j) ∨ n ≤ k := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hp : p.Prime := Fact.out
  have hν : ordProj[p] (finrank K L) = n := by rw [hn, ha]; simp [hp.factorization_self]
  have hzero := (zeros_iterate_pow_sub_self p (K := K) (L := L)).2.1
  obtain ⟨φ, hinj, hφ⟩ := (exists_injective_equivariant_iff p K L n).2.1.2 hν.ge
  have hmem : ∀ w, (fun z : L => z ^ Nat.card K - z)^[min k n] (φ w) = 0 ↔
      (shift K n ^ k) w = 0 := fun w =>
    (Set.ext_iff.1 (linear_equivariant_image φ hinj hφ k) (φ w)).symm.trans hinj.mem_set_image
  constructor
  · intro H
    refine or_iff_not_imp_right.2 fun hnk => ?_
    have hk : k ≤ n := (not_le.1 hnk).le
    have hbij : Function.Bijective φ := hinj.bijective_of_nat_card_le (by
      rw [Module.natCard_eq_pow_finrank (K := K), hn, Nat.card_fun,
        Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin])
    set V := LinearMap.ker (powSubSelf K L ^ k)
    have hV : ∀ z : L, z ∈ V ↔ (fun z : L => z ^ Nat.card K - z)^[k] z = 0 := fun z => by
      rw [LinearMap.mem_ker, Module.End.pow_apply]; rfl
    have himg : ∀ w, φ w ∈ V ↔ (shift K n ^ k) w = 0 := fun w => by
      rw [hV, ← hmem, min_eq_left hk]
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h := H ((Equiv.ofBijective φ hbij).trans (Equiv.addRight 1)) fun w => by
        have hadd : ∀ x y : L, (x + y) ^ Nat.card K = x ^ Nat.card K + y ^ Nat.card K := by
          intro x y
          have h : (x + y) ^ Nat.card K - (x + y) =
              (x ^ Nat.card K - x) + (y ^ Nat.card K - y) := map_add (powSubSelf K L) x y
          linear_combination h
        simp only [Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.coe_addRight, hφ, hadd,
          one_pow]
      have h0 : (1 : L) ∈ {z : L | (fun z : L => z ^ Nat.card K - z)^[0] z = 0} := by
        rw [← h]
        exact ⟨0, by simp, by simp⟩
      exact one_ne_zero h0
    have h1 : (1 : L) ∈ V := by
      rw [LinearMap.mem_ker, ← Nat.succ_pred_eq_of_ne_zero hk0, pow_succ, Module.End.mul_apply,
        show powSubSelf K L 1 = (1 : L) ^ Nat.card K - 1 from rfl, one_pow, sub_self, map_zero]
    have hinv : ∀ x ∈ V, x⁻¹ ∈ V := by
      intro x hx
      have h := H ((Equiv.ofBijective φ hbij).trans (Equiv.inv L)) fun w => by
        simp only [Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.inv_apply, hφ, inv_pow]
      obtain ⟨w, rfl⟩ := hbij.2 x
      exact (hV _).2 ((Set.ext_iff.1 h (φ w)⁻¹).1 ⟨w, (himg w).1 hx, rfl⟩)
    have hpow : ∀ x ∈ V, ∃ y ∈ V, y ^ Nat.card K = x := by
      have hmaps : ∀ x ∈ V, x ^ Nat.card K ∈ V := fun x hx => by
        have h2 : x ^ Nat.card K = powSubSelf K L x + x := (sub_add_cancel _ _).symm
        rw [h2]
        refine V.add_mem ?_ hx
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ, pow_succ',
          Module.End.mul_apply, LinearMap.mem_ker.1 hx, map_zero]
      have hinjV : Function.Injective fun x : V => (⟨x.1 ^ Nat.card K, hmaps x.1 x.2⟩ : V) := by
        intro x y hxy
        have hxy : x.1 ^ Nat.card K = y.1 ^ Nat.card K := congrArg Subtype.val hxy
        have := Fintype.ofFinite K
        rw [Nat.card_eq_fintype_card] at hxy
        exact Subtype.ext ((FiniteField.frobeniusAlgHom K L).toRingHom.injective hxy)
      intro x hx
      obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinjV ⟨x, hx⟩
      exact ⟨y.1, y.2, congrArg Subtype.val hy⟩
    let E : IntermediateField K L :=
      { carrier := V
        mul_mem' := fun ha hb => mul_mem h1 hinv hpow ha hb
        one_mem' := h1
        add_mem' := V.add_mem
        zero_mem' := V.zero_mem
        algebraMap_mem' := fun r => by
          rw [Algebra.algebraMap_eq_smul_one]; exact V.smul_mem r h1
        inv_mem' := hinv }
    have := Fintype.ofFinite K
    have hN : (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toLinearMap - 1 = powSubSelf K L := by
      ext z
      simp only [LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
        FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Module.End.one_apply]
      rw [← Nat.card_eq_fintype_card]; rfl
    refine ((ker_sub_one_pow_isField_iff p (FiniteField.frobeniusAlgEquivOfAlgebraic K L)
      (fun τ => ?_) k).1 ⟨E, ?_⟩).resolve_right (by rwa [hν])
    · obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 τ
      exact Subgroup.npow_mem_zpowers _ _
    · rw [hN]; rfl
  · rintro (⟨j, rfl⟩ | hk) ψ hψ
    · rw [equivariant_image_pow p ψ ψ.injective hψ j]
      ext z
      simp only [Set.mem_ofPred_eq, hzero, ψ.surjective.range_eq, Set.mem_univ, true_and]
    · have hall : ∀ z : L, (fun z : L => z ^ Nat.card K - z)^[n] z = 0 := fun z => by
        have := Fintype.ofFinite L
        rw [ha, hzero, ← ha, ← hn, ← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card,
          FiniteField.pow_card]
      have hword : ∀ w, (shift K n ^ k) w = 0 := fun w => by
        rw [← hmem, min_eq_right hk, hall]
      ext z
      refine ⟨fun _ => ?_, fun _ => ⟨ψ.symm z, hword _, ψ.apply_symm_apply z⟩⟩
      rw [Set.mem_ofPred_eq, ← Nat.sub_add_cancel hk, Function.iterate_add_apply, hall]
      exact Function.iterate_fixed (by simp [Nat.card_pos.ne']) _

end Rigidity

end D5.S3.LinearAlgebra.GaloisSubspaces.LayerRigidity
