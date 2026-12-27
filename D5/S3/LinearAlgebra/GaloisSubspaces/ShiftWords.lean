/- GID: D5/S3/LinearAlgebra/GaloisSubspaces/ShiftWords
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/GaloisSubspaces/ShiftWords
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Injections of digit words into a finite field that turn the Gray step w + Sw into the Frobenius map exist exactly up to length nu. -/

/-
admission_basis: escape-witness
shift: definition; consumers: every statement of this module and the modules `LayerRigidity`,
  `CantorBases` and `CornerCubes` of this directory.
periods_add_end: content.  escape_witness: in characteristic `p` the `p ^ i`-th power of
  `1 + S` is `1 + S ^ (p ^ i)`, so periods are powers of `p` bounded below by the nilpotency length.
  Consumers: `exists_injective_equivariant_iff`, `equivariant_image_pow` and the module
  `CornerCubes`.
shift_intertwiner: content.  escape_witness: iterating the shift moves the highest nonzero digit of
  a word to position zero.  Consumers: `exists_injective_equivariant_iff` and `CantorBases`.
exists_injective_equivariant_iff: content.  escape_witness: the period of the highest unit word
  must divide the degree of the field.  Consumers: `linear_equivariant_image` and the modules
  `LayerRigidity`, `CantorBases` and `CornerCubes`.
linear_equivariant_image: content.  escape_witness: the image of a linear injection is the kernel
  of the iterate of matching order, by comparison of dimensions.  Consumer: the module
  `LayerRigidity` of this directory.
equivariant_image_pow: content.  escape_witness: a word is killed by the `p ^ j`-th power of the
  shift exactly when it is fixed by the `p ^ j`-th iterate of the Gray step.  Consumer: the module
  `LayerRigidity` of this directory.
Frozen neighbours: `D5.S1.Digit.Admissibility.GrayCodeBinaryRecurrenceClosedForm.gray` is the binary
  Gray code on integers; the module `CornerCubes` identifies it with `w ↦ w + S w` on digits.
-/

import D5.S3.LinearAlgebra.GaloisSubspaces.FrobeniusLattice
import Mathlib.Data.Nat.Log
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Digit words, the Gray step and the Frobenius map

Words `w = (w 0, …, w (k - 1))` over a commutative ring carry the shift `S`, which moves every digit
one position down and puts `0` in the highest position.  The Gray step is `w ↦ w + S w`; over the
field with two elements it is the binary reflected Gray code.  This module determines for which
lengths `k` the words over a finite field `K` can be placed injectively into a finite extension `L`
of `K` such that the Gray step becomes the Frobenius map `z ↦ z ^ q`, and it computes the images of
the layers `{w | S ^ j w = 0}`, the words whose digits vanish from position `j` on.
-/

set_option autoImplicit false

open Polynomial Module

namespace D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords

open FrobeniusLattice

/-! ### The shift -/

/-- The shift on words of length `k`: `(S w) i = w (i + 1)`, and the highest digit of `S w` is
`0`. -/
def shift (R : Type*) [Semiring R] (k : ℕ) : Module.End R (Fin k → R) where
  toFun w i := if h : (i : ℕ) + 1 < k then w ⟨i + 1, h⟩ else 0
  map_add' w v := by funext i; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c w := by funext i; dsimp only [Pi.smul_apply]; split_ifs <;> simp

section Shift
variable {R : Type*} [Semiring R] {k : ℕ}

private lemma shift_apply (w : Fin k → R) (i : Fin k) :
    shift R k w i = if h : (i : ℕ) + 1 < k then w ⟨i + 1, h⟩ else 0 := rfl

private lemma shift_pow_apply (t : ℕ) (w : Fin k → R) (i : Fin k) :
    (shift R k ^ t) w i = if h : (i : ℕ) + t < k then w ⟨i + t, h⟩ else 0 := by
  induction t generalizing w with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    by_cases h1 : (i : ℕ) + (t + 1) < k
    · have h2 : (i : ℕ) + t < k := by omega
      have h3 : (i : ℕ) + t + 1 < k := by omega
      simp only [h1, h2, dite_true, shift_apply, h3]
      congr 1
    · simp only [h1, dite_false]
      by_cases h2 : (i : ℕ) + t < k
      · have h3 : ¬ ((i : ℕ) + t + 1 < k) := by omega
        simp only [h2, dite_true, shift_apply, h3, dite_false]
      · simp only [h2, dite_false]

private lemma shift_pow_eq_zero_of_le {t : ℕ} (ht : k ≤ t) (w : Fin k → R) :
    (shift R k ^ t) w = 0 := by
  ext i
  rw [shift_pow_apply, dite_eq_right (by omega : ¬ (i : ℕ) + t < k)]
  rfl

private lemma shift_pow_single_last (t : ℕ) (ht : t < k) :
    (shift R k ^ t) (Pi.single ⟨k - 1, by omega⟩ 1) = Pi.single ⟨k - 1 - t, by omega⟩ 1 := by
  ext i
  rw [shift_pow_apply]
  split_ifs with h
  · simp only [Pi.single_apply, Fin.ext_iff]
    congr 1; apply propext; omega
  · rw [Pi.single_apply, ite_eq_right_iff.2]; rw [Fin.ext_iff]; intro h'; simp at h'; omega

private lemma shift_single (i : Fin k) (c : R) :
    shift R k (Pi.single i c) =
      if h : (i : ℕ) = 0 then 0 else Pi.single ⟨i - 1, by omega⟩ c := by
  ext j
  rw [shift_apply]
  by_cases hi : (i : ℕ) = 0
  · simp only [hi, dite_true, Pi.zero_apply]
    split_ifs with h
    · rw [Pi.single_apply, ite_eq_right_iff]
      intro h'
      rw [Fin.ext_iff] at h'
      simp only at h'
      omega
    · rfl
  · simp only [hi, dite_false]
    by_cases hj : (j : ℕ) + 1 = i
    · have h1 : (j : ℕ) + 1 < k := by omega
      have e1 : (⟨j + 1, h1⟩ : Fin k) = i := Fin.ext hj
      have e2 : j = ⟨i - 1, by omega⟩ := Fin.ext (show (j : ℕ) = (i : ℕ) - 1 by omega)
      simp only [h1, dite_true, e1, Pi.single_eq_same]
      rw [e2, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (show j ≠ ⟨i - 1, by omega⟩ from fun h => hj (by
        have := congrArg Fin.val h; simp only at this; omega))]
      split_ifs with h1
      · rw [Pi.single_eq_of_ne (show (⟨(j : ℕ) + 1, h1⟩ : Fin k) ≠ i from
          fun h => hj (congrArg Fin.val h))]
      · rfl

end Shift

/-! ### Periods -/

section Period
variable (p : ℕ) [Fact p.Prime] {R V : Type*} [CommRing R] [CharP R p] [AddCommGroup V]
  [Module R V]

private lemma one_add_pow (S : Module.End R V) (i : ℕ) :
    (1 + S) ^ p ^ i = 1 + S ^ p ^ i := by
  have h : ((1 + X : R[X]) ^ p ^ i) = 1 + X ^ p ^ i := by rw [add_pow_expChar_pow, one_pow]
  simpa using congrArg (aeval S) h

omit [Fact p.Prime] [CharP R p] in
private lemma iterate_add_end (S : Module.End R V) (t : ℕ) (w : V) :
    (fun w => w + S w)^[t] w = ((1 + S) ^ t) w := by
  rw [Module.End.pow_apply]
  congr 1

omit [Fact p.Prime] [CharP R p] in
private lemma pow_apply_eq_zero_of_le {S : Module.End R V} {w : V} {s t : ℕ} (h : (S ^ s) w = 0)
    (hst : s ≤ t) : (S ^ t) w = 0 := by
  rw [← Nat.sub_add_cancel hst, pow_add, Module.End.mul_apply, h, map_zero]

/-- **Periods of the Gray step.**  Let `R` be a commutative ring of prime characteristic `p`, let
`S` be an endomorphism of an `R`-module `V`, and let `w ∈ V`.  For a power `s` of `p`, the `s`-th
iterate of `w ↦ w + S w` fixes `w` if and only if `S ^ s w = 0`.  If `S ^ t w ≠ 0` and
`S ^ (t + 1) w = 0`, then the smallest period of `w` is the smallest power of `p` that is at least
`t + 1`. -/
theorem periods_add_end (S : Module.End R V) (w : V) :
    (∀ i : ℕ, (fun w => w + S w)^[p ^ i] w = w ↔ (S ^ p ^ i) w = 0) ∧
      ∀ t : ℕ, (S ^ t) w ≠ 0 → (S ^ (t + 1)) w = 0 →
        Function.minimalPeriod (fun w => w + S w) w = p ^ Nat.clog p (t + 1) := by
  have hp : p.Prime := Fact.out
  have hiter : ∀ i : ℕ, (fun w => w + S w)^[p ^ i] w = w ↔ (S ^ p ^ i) w = 0 := fun i => by
    rw [iterate_add_end, one_add_pow p S i, LinearMap.add_apply, Module.End.one_apply, add_eq_left]
  refine ⟨hiter, fun t h1 h2 => ?_⟩
  have hzero : ∀ s, (S ^ s) w = 0 ↔ t + 1 ≤ s := fun s =>
    ⟨fun h => by
      by_contra hs
      exact h1 (pow_apply_eq_zero_of_le h (by omega)), pow_apply_eq_zero_of_le h2⟩
  have hper : ∀ i, Function.IsPeriodicPt (fun w => w + S w) (p ^ i) w ↔ t + 1 ≤ p ^ i := fun i =>
    (hiter i).trans (hzero _)
  have hc := (hper _).2 (Nat.le_pow_clog hp.one_lt (t + 1))
  obtain ⟨i, hi, hieq⟩ := (Nat.dvd_prime_pow hp).1 hc.minimalPeriod_dvd
  have hmin := (hper i).1 (hieq ▸ Function.isPeriodicPt_minimalPeriod _ _)
  rw [hieq, le_antisymm hi ((Nat.clog_le_iff_le_pow hp.one_lt).2 hmin)]

end Period

/-! ### Linear maps intertwining the shift -/

section Chain
variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V] {k : ℕ}

private lemma comp_shift_pow {A : Module.End R V} {φ : (Fin k → R) →ₗ[R] V}
    (h : ∀ w, φ (shift R k w) = A (φ w)) (t : ℕ) (w : Fin k → R) :
    φ ((shift R k ^ t) w) = (A ^ t) (φ w) := by
  induction t generalizing w with
  | zero => simp
  | succ t ih => rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ, Module.End.mul_apply]

/-- **Chains of vectors.**  Let `A` be an endomorphism of a vector space `V` and let `φ` be a linear
map from words of length `k` to `V`, with values `β i` on the unit words.  Then `φ` is injective and
satisfies `φ (S w) = A (φ w)` for all words if and only if `β 0 ≠ 0`, `A (β 0) = 0` and
`A (β i) = β (i - 1)` for `1 ≤ i < k`. -/
theorem shift_intertwiner (A : Module.End R V) (φ : (Fin k → R) →ₗ[R] V) :
    (Function.Injective φ ∧ ∀ w, φ (shift R k w) = A (φ w)) ↔
      (∀ i : Fin k, (i : ℕ) = 0 → φ (Pi.single i 1) ≠ 0 ∧ A (φ (Pi.single i 1)) = 0) ∧
        ∀ i j : Fin k, (j : ℕ) + 1 = i → A (φ (Pi.single i 1)) = φ (Pi.single j 1) := by
  classical
  constructor
  · rintro ⟨hinj, h⟩
    refine ⟨fun i hi => ⟨fun h0 => ?_, ?_⟩, fun i j hij => ?_⟩
    · have := congr_fun (hinj (h0.trans (map_zero φ).symm)) i
      simp at this
    · rw [← h, shift_single, dite_eq_left hi, map_zero]
    · rw [← h, shift_single, dite_eq_right (by omega)]
      congr 3
      omega
  · rintro ⟨h0, h1⟩
    have h : ∀ w, φ (shift R k w) = A (φ w) := fun w => by
      have : φ ∘ₗ shift R k = A ∘ₗ φ := by
        apply LinearMap.pi_ext
        intro i c
        have hc : ∀ i : Fin k, (Pi.single i c : Fin k → R) = c • Pi.single i 1 := fun i => by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [LinearMap.comp_apply, LinearMap.comp_apply, shift_single, hc i, map_smul, map_smul]
        split_ifs with hi
        · rw [(h0 i hi).2, map_zero, smul_zero]
        · rw [hc, map_smul, h1 i ⟨i - 1, by omega⟩ (by simp only; omega)]
      exact LinearMap.congr_fun this w
    refine ⟨?_, h⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hne
    have hs : (Finset.univ.filter fun i => w i ≠ 0).Nonempty := by
      by_contra hs
      apply hne
      ext i
      by_contra hi
      exact hs ⟨i, by simpa using hi⟩
    set i1 := (Finset.univ.filter fun i => w i ≠ 0).max' hs
    have hi1 : w i1 ≠ 0 := by
      have := Finset.max'_mem _ hs
      simpa using this
    have hmax : ∀ i, w i ≠ 0 → i ≤ i1 := fun i hi => Finset.le_max' _ i (by simp [hi])
    have hk0 : 0 < k := Fin.pos i1
    have hshift : (shift R k ^ (i1 : ℕ)) w = w i1 • Pi.single ⟨0, hk0⟩ 1 := by
      ext j
      rw [shift_pow_apply, Pi.smul_apply]
      by_cases hj : (j : ℕ) = 0
      · have : j = ⟨0, hk0⟩ := Fin.ext hj
        subst this
        simp
      · rw [Pi.single_eq_of_ne (by rw [Ne, Fin.ext_iff]; exact hj), smul_zero]
        split_ifs with hlt
        · by_contra hw'
          have := hmax _ hw'
          rw [Fin.le_iff_val_le_val] at this
          simp at this; omega
        · rfl
    have := comp_shift_pow h i1 w
    rw [hw, map_zero, hshift, map_smul] at this
    exact (smul_eq_zero.1 this).elim hi1 (h0 ⟨0, hk0⟩ rfl).1

end Chain

/-! ### Equivariant maps into monoids -/

section Monoid
variable {R : Type*} [CommRing R] {k : ℕ}

private lemma iterate_equivariant {M : Type*} [Monoid M] {q : ℕ} {ψ : (Fin k → R) → M}
    (hψ : ∀ w, ψ (w + shift R k w) = ψ w ^ q) (t : ℕ) (w : Fin k → R) :
    ψ ((fun w => w + shift R k w)^[t] w) = ψ w ^ q ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', hψ, ih, ← pow_mul, pow_succ]

/-- **Layers preserved by every map.**  Let `R` be a commutative ring of prime characteristic `p`,
let `M` be a monoid, let `q` be a natural number and let `ψ` be an injective map from the words of
length `k` over `R` to `M` with `ψ (w + S w) = ψ w ^ q`.  For every power `s` of `p` the image of
the words with `S ^ s w = 0` consists of the values `z` of `ψ` with `z ^ (q ^ s) = z`.  For `s ≥ k`
this says that all values satisfy the equation. -/
theorem equivariant_image_pow (p : ℕ) [Fact p.Prime] [CharP R p] {M : Type*} [Monoid M] {q : ℕ}
    (ψ : (Fin k → R) → M) (hinj : Function.Injective ψ)
    (hψ : ∀ w, ψ (w + shift R k w) = ψ w ^ q) (j : ℕ) :
    ψ '' {w | (shift R k ^ p ^ j) w = 0} = {z ∈ Set.range ψ | z ^ q ^ p ^ j = z} := by
  have key : ∀ w, ψ w ^ q ^ p ^ j = ψ w ↔ (shift R k ^ p ^ j) w = 0 := fun w => by
    rw [← iterate_equivariant hψ, hinj.eq_iff, (periods_add_end p (shift R k) w).1 j]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, rfl⟩, (key w).2 hw⟩
  · rintro ⟨⟨w, rfl⟩, hw⟩
    exact ⟨w, (key w).1 hw, rfl⟩

end Monoid

/-! ### Words against the Frobenius map -/

section Field
variable (p : ℕ) [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite L]
  [CharP K p] {k : ℕ}

omit [Fact p.Prime] [Finite L] [CharP K p] in
private lemma linear_equivariant_iff [Finite K] (φ : (Fin k → K) →ₗ[K] L) :
    (∀ w, φ (w + shift K k w) = φ w ^ Nat.card K) ↔
      ∀ w, φ (shift K k w) = powSubSelf K L (φ w) := by
  refine forall_congr' fun w => ?_
  change _ ↔ φ (shift K k w) = φ w ^ Nat.card K - φ w
  rw [map_add, eq_sub_iff_add_eq, add_comm]

omit [Fact p.Prime] [Finite L] [CharP K p] in
private lemma powSubSelf_pow_apply [Finite K] (j : ℕ) (z : L) :
    (powSubSelf K L ^ j) z = (fun z : L => z ^ Nat.card K - z)^[j] z := by
  rw [Module.End.pow_apply]; rfl

private lemma natCard_ker [Finite K] (j : ℕ) :
    Nat.card (LinearMap.ker (powSubSelf K L ^ j)) =
      Nat.card K ^ min j (ordProj[p] (finrank K L)) := by
  rw [← (zeros_iterate_pow_sub_self p (K := K) (L := L)).1 j]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun z => by
    rw [LinearMap.mem_ker, powSubSelf_pow_apply])

/-- **Words in a finite field.**  Let `K` be a finite field with `q` elements and characteristic
`p`, let `L/K` be an extension of degree `n`, and let `ν` be the largest power of `p` dividing `n`.
An injective map `ψ` from the words of length `k` over `K` to `L` with `ψ (w + S w) = ψ w ^ q`
exists if and only if `k ≤ ν`, and in that case there is a `K`-linear one.  A bijection with this
property exists if and only if `k = n` and `n` is a power of `p`. -/
theorem exists_injective_equivariant_iff (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Finite L] [CharP K p] (k : ℕ) :
    ((∃ ψ : (Fin k → K) → L, Function.Injective ψ ∧
        ∀ w, ψ (w + shift K k w) = ψ w ^ Nat.card K) ↔ k ≤ ordProj[p] (finrank K L)) ∧
      ((∃ ψ : (Fin k → K) →ₗ[K] L, Function.Injective ψ ∧
        ∀ w, ψ (w + shift K k w) = ψ w ^ Nat.card K) ↔ k ≤ ordProj[p] (finrank K L)) ∧
      ((∃ φ : (Fin k → K) ≃ L, ∀ w, φ (w + shift K k w) = φ w ^ Nat.card K) ↔
        k = finrank K L ∧ ∃ a, k = p ^ a) := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hp : p.Prime := Fact.out
  have hset : (∃ ψ : (Fin k → K) → L, Function.Injective ψ ∧
      ∀ w, ψ (w + shift K k w) = ψ w ^ Nat.card K) → k ≤ ordProj[p] (finrank K L) := by
    rintro ⟨ψ, hinj, hψ⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Nat.zero_le _
    have hper := (periods_add_end p (shift K k) (Pi.single ⟨k - 1, by omega⟩ 1)).2 (k - 1)
      (by
        rw [shift_pow_single_last _ (by omega)]
        intro h
        have := congr_fun h ⟨k - 1 - (k - 1), by omega⟩
        simp at this)
      (shift_pow_eq_zero_of_le (by omega) _)
    rw [Nat.sub_add_cancel hk0] at hper
    have hn : Function.IsPeriodicPt (fun w => w + shift K k w) (finrank K L)
        (Pi.single ⟨k - 1, by omega⟩ 1) := by
      apply hinj
      have := Fintype.ofFinite L
      rw [iterate_equivariant hψ, ← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card,
        FiniteField.pow_card]
    have hdvd := hn.minimalPeriod_dvd
    rw [hper] at hdvd
    calc k ≤ p ^ Nat.clog p k := Nat.le_pow_clog hp.one_lt k
      _ ≤ ordProj[p] (finrank K L) := Nat.pow_le_pow_right hp.pos
        ((hp.pow_dvd_iff_le_factorization finrank_pos.ne').1 hdvd)
  have hlin : k ≤ ordProj[p] (finrank K L) → ∃ ψ : (Fin k → K) →ₗ[K] L, Function.Injective ψ ∧
      ∀ w, ψ (w + shift K k w) = ψ w ^ Nat.card K := by
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨0, Function.injective_of_subsingleton _, fun w => by simp [Nat.card_pos.ne']⟩
    set N := powSubSelf K L
    obtain ⟨u, hu, hu1⟩ : ∃ u, (N ^ k) u = 0 ∧ (N ^ (k - 1)) u ≠ 0 := by
      by_contra h
      push Not at h
      have hle : LinearMap.ker (N ^ k) ≤ LinearMap.ker (N ^ (k - 1)) := fun x hx =>
        LinearMap.mem_ker.2 (h x hx)
      have := Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hle)
      rw [natCard_ker p, natCard_ker p] at this
      have := (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := K))).1 this
      omega
    refine ⟨Fintype.linearCombination K fun i : Fin k => (N ^ (k - 1 - i)) u, ?_⟩
    rw [linear_equivariant_iff, shift_intertwiner]
    simp only [Fintype.linearCombination_apply_single, one_smul]
    refine ⟨fun i hi => ⟨by rwa [hi, Nat.sub_zero], ?_⟩, fun i j hij => ?_⟩
    · change (N * N ^ (k - 1 - i)) u = 0
      rwa [← pow_succ', hi, Nat.sub_zero, Nat.sub_add_cancel hk0]
    · change (N * N ^ (k - 1 - i)) u = _
      rw [← pow_succ', show k - 1 - (i : ℕ) + 1 = k - 1 - j by have := i.2; omega]
  refine ⟨⟨hset, fun h => ?_⟩, ⟨fun ⟨ψ, hψ⟩ => hset ⟨ψ, hψ⟩, hlin⟩, fun ⟨φ, hφ⟩ => ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := hlin h
    exact ⟨ψ, hψ⟩
  · have hcard := Nat.card_congr φ
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), Nat.card_fun,
      Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at hcard
    have hk := Nat.pow_right_injective (Finite.one_lt_card (α := K)) hcard
    exact ⟨hk, _, le_antisymm (hset ⟨φ, φ.injective, hφ⟩)
      (hk ▸ Nat.ordProj_le p (hk ▸ finrank_pos.ne'))⟩
  · rintro ⟨hk, a, ha⟩
    obtain ⟨ψ, hinj, hψ⟩ := hlin (by rw [← hk, ha]; simp [hp.factorization_self])
    refine ⟨Equiv.ofBijective ψ (hinj.bijective_of_nat_card_le ?_), hψ⟩
    rw [Module.natCard_eq_pow_finrank (K := K), ← hk, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]

/-- **Images of the layers under linear maps.**  Let `K` be a finite field with `q` elements, let
`L/K` be a finite extension and let `ψ` be an injective `K`-linear map from the words of length `k`
over `K` to `L` with `ψ (w + S w) = ψ w ^ q`.  For every `j` the image of the words with
`S ^ j w = 0` is the set of zeros in `L` of the iterate of order `min j k` of `z ↦ z ^ q - z`. -/
theorem linear_equivariant_image (ψ : (Fin k → K) →ₗ[K] L) (hinj : Function.Injective ψ)
    (hψ : ∀ w, ψ (w + shift K k w) = ψ w ^ Nat.card K) (j : ℕ) :
    ψ '' {w | (shift K k ^ j) w = 0} =
      {z | (fun z : L => z ^ Nat.card K - z)^[min j k] z = 0} := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  obtain ⟨p, _⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have hk := (exists_injective_equivariant_iff p K L k).2.1.1 ⟨ψ, hinj, hψ⟩
  have hSt := comp_shift_pow ((linear_equivariant_iff ψ).1 hψ)
  have hrange : LinearMap.range ψ = LinearMap.ker (powSubSelf K L ^ k) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, ← hSt, shift_pow_eq_zero_of_le le_rfl, map_zero]
    · have h := natCard_ker p (K := K) (L := L) k
      rw [Module.natCard_eq_pow_finrank (K := K), min_eq_left hk] at h
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun,
        Nat.pow_right_injective (Finite.one_lt_card (α := K)) h]
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, ← powSubSelf_pow_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [← hSt]
    rcases le_total j k with h | h
    · rw [min_eq_left h, hw, map_zero]
    · rw [min_eq_right h, shift_pow_eq_zero_of_le le_rfl, map_zero]
  · intro hz
    obtain ⟨w, rfl⟩ : z ∈ LinearMap.range ψ := hrange ▸ LinearMap.mem_ker.2
      (pow_apply_eq_zero_of_le hz (min_le_right j k))
    rw [← hSt] at hz
    have hw := hinj (hz.trans (map_zero ψ).symm)
    exact ⟨w, pow_apply_eq_zero_of_le hw (min_le_left j k), rfl⟩

end Field

end D5.S3.LinearAlgebra.GaloisSubspaces.ShiftWords
