/- GID: D5/S3/LinearAlgebra/GaloisSubspaces/CantorBases
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/GaloisSubspaces/CantorBases
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Linear bijections turning the Gray step into the Frobenius map are the coordinate maps of the Cantor bases; there are q^n - q^(n-1) of them. -/

/-
admission_basis: escape-witness
cantor_basis_tfae: content.  escape_witness: the lowest vector of a chain for `z ↦ z ^ q - z` is the
  trace of the highest one, which is defined exactly when the degree is a power of `p`.  Consumer:
  `card_linear_equivariant`.
card_linear_equivariant: content.  escape_witness: a chain is determined by its highest vector, and
  the elements of trace zero are counted as zeros of the iterate of order `n - 1`.
-/

import D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
import Mathlib.Data.List.TFAE
import Mathlib.Data.Set.Card
import Mathlib.Tactic.TFAE

/-!
# Cantor bases

Let `K` be a finite field with `q` elements and let `L/K` be an extension of degree `n`.  A chain
`β 0, …, β (n - 1)` in `L` with `β 0` a nonzero element of `K` and `β i ^ q - β i = β (i - 1)` is a
basis of `L`; for `q = 2` such bases are due to Cantor.  This module shows that the linear maps
sending the unit words to these chains are exactly the linear bijections which turn the Gray step
`w ↦ w + S w` into the Frobenius map `z ↦ z ^ q`, and counts them.
-/

set_option autoImplicit false

open Module

namespace D5.S3.LinearAlgebra.GaloisSubspaces.CantorBases

open FrobeniusLattice ShiftWords

variable (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite L]
  [CharP K p] {n : ℕ}

omit [Fact p.Prime] [CharP K p] in
private lemma natCard_words (hn : finrank K L = n) : Nat.card (Fin n → K) = Nat.card L := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hn, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]

/-- **Cantor bases.**  Let `K` be a finite field with `q` elements and characteristic `p`, let `L/K`
be an extension of degree `n`, and let `φ` be a `K`-linear map from the words of length `n` over `K`
to `L`, with values `β i` on the unit words.  The following are equivalent.
* `φ` is bijective and `φ (w + S w) = φ w ^ q` for all words `w`.
* `β 0` is nonzero and satisfies `β 0 ^ q = β 0`, and `β i ^ q - β i = β (i - 1)` for `1 ≤ i < n`.
* The degree `n` is a power of `p`, and there is an element `θ` of nonzero trace such that `β i` is
  the value at `θ` of the iterate of order `n - 1 - i` of `z ↦ z ^ q - z`. -/
theorem cantor_basis_tfae (hn : finrank K L = n) (φ : (Fin n → K) →ₗ[K] L) :
    List.TFAE [
      Function.Bijective φ ∧ ∀ w, φ (w + shift K n w) = φ w ^ Nat.card K,
      (∀ i : Fin n, (i : ℕ) = 0 →
          φ (Pi.single i 1) ≠ 0 ∧ φ (Pi.single i 1) ^ Nat.card K = φ (Pi.single i 1)) ∧
        ∀ i j : Fin n, (j : ℕ) + 1 = i →
          φ (Pi.single i 1) ^ Nat.card K - φ (Pi.single i 1) = φ (Pi.single j 1),
      (∃ a, n = p ^ a) ∧ ∃ θ : L, Algebra.trace K L θ ≠ 0 ∧
        ∀ i : Fin n, φ (Pi.single i 1) =
          (fun z : L => z ^ Nat.card K - z)^[n - 1 - i] θ] := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hn0 : n ≠ 0 := hn ▸ finrank_pos.ne'
  have htr := (zeros_iterate_pow_sub_self p (K := K) (L := L)).2.2.1
  have h12 : (Function.Bijective φ ∧ ∀ w, φ (w + shift K n w) = φ w ^ Nat.card K) ↔
      (∀ i : Fin n, (i : ℕ) = 0 →
          φ (Pi.single i 1) ≠ 0 ∧ φ (Pi.single i 1) ^ Nat.card K = φ (Pi.single i 1)) ∧
        ∀ i j : Fin n, (j : ℕ) + 1 = i →
          φ (Pi.single i 1) ^ Nat.card K - φ (Pi.single i 1) = φ (Pi.single j 1) := by
    have h := shift_intertwiner (powSubSelf K L) φ
    have hbij : Function.Bijective φ ↔ Function.Injective φ :=
      ⟨fun h => h.1, fun h => h.bijective_of_nat_card_le (natCard_words hn).ge⟩
    rw [hbij]
    refine Iff.trans (and_congr_right fun _ => forall_congr' fun w => ?_) (h.trans
      (and_congr (forall_congr' fun i => imp_congr_right fun _ => and_congr_right fun _ => ?_)
        Iff.rfl))
    · change _ ↔ φ (shift K n w) = φ w ^ Nat.card K - φ w
      rw [map_add, eq_sub_iff_add_eq, add_comm]
    · exact sub_eq_zero
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨h0, hrec⟩ := h
    obtain ⟨hbij, hφ⟩ := h12.2 ⟨h0, hrec⟩
    obtain ⟨-, a, ha⟩ :=
      (exists_injective_equivariant_iff p K L n).2.2.1 ⟨Equiv.ofBijective φ hbij, hφ⟩
    have key : ∀ k : ℕ, ∀ i : Fin n, (i : ℕ) + k = n - 1 → φ (Pi.single i 1) =
        (fun z : L => z ^ Nat.card K - z)^[k] (φ (Pi.single ⟨n - 1, by omega⟩ 1)) := by
      intro k
      induction k with
      | zero =>
        intro i hi
        rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hi, Function.iterate_zero_apply]
      | succ k ih =>
        intro i hi
        have hi1 : (i : ℕ) + 1 < n := by omega
        rw [← hrec ⟨i + 1, hi1⟩ i rfl, ih ⟨i + 1, hi1⟩ (show (i : ℕ) + 1 + k = n - 1 by omega),
          Function.iterate_succ_apply']
    refine ⟨⟨a, ha⟩, φ (Pi.single ⟨n - 1, by omega⟩ 1), fun h => ?_, fun i => key _ i (by
      have := i.2; omega)⟩
    have := htr ⟨a, hn.trans ha⟩ (φ (Pi.single ⟨n - 1, by omega⟩ 1))
    rw [h, map_zero, hn, ← key (n - 1) ⟨0, by omega⟩ (Nat.zero_add _)] at this
    exact (h0 ⟨0, by omega⟩ rfl).1 this.symm
  tfae_have 3 → 2 := by
    rintro ⟨⟨a, ha⟩, θ, hθ, hφ⟩
    refine ⟨fun i hi => ?_, fun i j hij => ?_⟩
    · have := Fintype.ofFinite K
      have h := htr ⟨a, hn.trans ha⟩ θ
      rw [hn] at h
      rw [hφ, hi, Nat.sub_zero, ← h, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
      exact ⟨(map_ne_zero _).2 hθ, rfl⟩
    · rw [hφ i, hφ j, show n - 1 - (j : ℕ) = n - 1 - i + 1 by have := i.2; omega,
        Function.iterate_succ_apply']
  tfae_finish

/-- **Number of Cantor bases.**  Let `K` be a finite field with `q` elements and characteristic `p`,
and let `L/K` be an extension whose degree `n` is a power of `p`.  There are exactly
`q ^ n - q ^ (n - 1)` linear bijections `φ` from the words of length `n` over `K` to `L` with
`φ (w + S w) = φ w ^ q`.  For all other degrees there are none, by
`exists_injective_equivariant_iff`. -/
theorem card_linear_equivariant (hn : finrank K L = n) (ha : ∃ a, n = p ^ a) :
    Nat.card {φ : (Fin n → K) ≃ₗ[K] L // ∀ w, φ (w + shift K n w) = φ w ^ Nat.card K} =
      Nat.card K ^ n - Nat.card K ^ (n - 1) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hp : p.Prime := Fact.out
  have hn0 : n ≠ 0 := hn ▸ finrank_pos.ne'
  have hzeros := zeros_iterate_pow_sub_self p (K := K) (L := L)
  have hker : {θ : L | Algebra.trace K L θ = 0}.ncard = Nat.card K ^ (n - 1) := by
    have h := hzeros.1 (n - 1)
    rw [hn, show ordProj[p] n = n by
      obtain ⟨a, rfl⟩ := ha; simp [hp.factorization_self], min_eq_left (Nat.sub_le _ _)] at h
    rw [← h, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    have h2 := hzeros.2.2.1 (hn ▸ ha) z
    rw [hn] at h2
    rw [← h2, map_eq_zero, Set.mem_ofPred_eq]
  have hcard : Nat.card {θ : L // Algebra.trace K L θ ≠ 0} =
      Nat.card K ^ n - Nat.card K ^ (n - 1) := by
    have h := Set.ncard_add_ncard_compl {θ : L | Algebra.trace K L θ = 0}
    rw [hker, Module.natCard_eq_pow_finrank (K := K) (V := L), hn] at h
    rw [← h, Nat.add_sub_cancel_left, ← Nat.card_coe_set_eq]
    rfl
  rw [← hcard]
  set last : Fin n := ⟨n - 1, Nat.sub_one_lt hn0⟩
  have hval : ∀ φ : (Fin n → K) ≃ₗ[K] L, (∀ w, φ (w + shift K n w) = φ w ^ Nat.card K) →
      Algebra.trace K L (φ (Pi.single last 1)) ≠ 0 ∧ ∀ i : Fin n, φ (Pi.single i 1) =
        (fun z : L => z ^ Nat.card K - z)^[n - 1 - i] (φ (Pi.single last 1)) := by
    intro φ hφ
    have h13 := (cantor_basis_tfae p hn φ.toLinearMap).out 1 3
    obtain ⟨-, θ, hθ, h⟩ := h13.1 ⟨φ.bijective, hφ⟩
    have hlast : φ (Pi.single last 1) = θ := by
      have := h last
      rw [show n - 1 - (last : ℕ) = 0 by simp [last]] at this
      exact this
    rw [hlast]
    exact ⟨hθ, h⟩
  refine Nat.card_congr (Equiv.ofBijective
    (fun φ => ⟨φ.1 (Pi.single last 1), (hval φ.1 φ.2).1⟩) ⟨?_, ?_⟩)
  · rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ h
    have h' : φ (Pi.single last 1) = ψ (Pi.single last 1) := congrArg Subtype.val h
    refine Subtype.ext (LinearEquiv.toLinearMap_injective (LinearMap.pi_ext fun i c => ?_))
    have hc : (Pi.single i c : Fin n → K) = c • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, hc, map_smul, map_smul, (hval φ hφ).2 i,
      (hval ψ hψ).2 i, h']
  · rintro ⟨θ, hθ⟩
    set φ : (Fin n → K) →ₗ[K] L := Fintype.linearCombination K
      fun i : Fin n => (fun z : L => z ^ Nat.card K - z)^[n - 1 - i] θ
    have hφ : ∀ i : Fin n, φ (Pi.single i 1) =
        (fun z : L => z ^ Nat.card K - z)^[n - 1 - i] θ := fun i => by
      rw [Fintype.linearCombination_apply_single, one_smul]
    have h13 := (cantor_basis_tfae p hn φ).out 1 3
    have H := h13.2 ⟨ha, θ, hθ, hφ⟩
    refine ⟨⟨LinearEquiv.ofBijective φ H.1, H.2⟩, Subtype.ext ?_⟩
    change φ (Pi.single last 1) = θ
    rw [hφ, show n - 1 - (last : ℕ) = 0 by simp [last], Function.iterate_zero_apply]

end D5.S3.LinearAlgebra.GaloisSubspaces.CantorBases
