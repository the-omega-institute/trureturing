/- GID: D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats]
   utility: none
   digest: Feasible dimensions determine the two-flat additive triple spectrum. -/

import D5.S3.Combinatorics.AdditiveTripleSpectrum.TwoFlats
import Mathlib.Order.Interval.Finset.Fin

/-!
# The numerical additive triple spectrum of two disjoint affine flats

Coordinate intervals realize all feasible dimensions of the two directions and their
intersection. An unused axis separates the affine offsets. The five shift classes of
the resulting union give a criterion in powers of three for Johnson–Ravi, Problem 7.6,
in the case of exactly two components.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.AdditiveTripleSpectrum

open scoped BigOperators
open Module (finrank)

variable {n : ℕ}

private def coordinateSubspace (s : Finset (Fin n)) :
    Submodule (ZMod 3) (Fin n → ZMod 3) :=
  ⨅ j ∈ (↑s : Set (Fin n))ᶜ, LinearMap.ker (LinearMap.proj j)

private theorem mem_coordinateSubspace (s : Finset (Fin n)) (x : Fin n → ZMod 3) :
    x ∈ coordinateSubspace s ↔ ∀ j ∉ s, x j = 0 := by
  simp [coordinateSubspace, Submodule.mem_iInf, LinearMap.mem_ker]

private theorem finrank_coordinateSubspace (s : Finset (Fin n)) :
    finrank (ZMod 3) (coordinateSubspace s) = s.card := by
  classical
  let e := LinearMap.iInfKerProjEquiv (ZMod 3) (fun _ : Fin n => ZMod 3)
    (I := (↑s : Set (Fin n))) (J := (↑s : Set (Fin n))ᶜ) disjoint_compl_right (by simp)
  unfold coordinateSubspace
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_coe s

private theorem coordinateSubspace_inf (s t : Finset (Fin n)) :
    coordinateSubspace s ⊓ coordinateSubspace t = coordinateSubspace (s ∩ t) := by
  unfold coordinateSubspace
  rw [Finset.coe_inter, Set.compl_inter, iInf_union]

private theorem finrank_twoFlat_sup (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    finrank (ZMod 3) ↥(U ⊔ W) =
      finrank (ZMod 3) U + finrank (ZMod 3) W - finrank (ZMod 3) ↥(U ⊓ W) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

/-- The intersection dimension is at most each direction dimension, and a separating
offset exists exactly when the dimension of the sum is smaller than the ambient dimension. -/
theorem twoFlat_dimensions_iff (n dU dW dI : ℕ) :
    (∃ (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) (b : Fin n → ZMod 3),
      b ∉ U ⊔ W ∧ finrank (ZMod 3) U = dU ∧ finrank (ZMod 3) W = dW ∧
      finrank (ZMod 3) ↥(U ⊓ W) = dI) ↔
    dI ≤ min dU dW ∧ dU + dW - dI < n := by
  constructor
  · rintro ⟨U, W, b, hb, rfl, rfl, rfl⟩
    refine ⟨le_min (Submodule.finrank_mono inf_le_left)
      (Submodule.finrank_mono inf_le_right), ?_⟩
    rw [← finrank_twoFlat_sup]
    have hproper : U ⊔ W ≠ ⊤ := fun h => hb (h.symm ▸ Submodule.mem_top)
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_lt hproper
  · rintro ⟨hI, hsum⟩
    obtain ⟨hIU, hIW⟩ := le_min_iff.mp hI
    let u : Fin n := ⟨dU, by omega⟩
    let w : Fin n := ⟨dU - dI, by omega⟩
    let z : Fin n := ⟨dU + dW - dI, hsum⟩
    have huz : u ≤ z := by
      change dU ≤ dU + dW - dI
      omega
    have hinter : Finset.Iio u ∩ Finset.Ico w z = Finset.Ico w u := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_Iio, Finset.mem_Ico]
      exact ⟨fun ⟨hju, hwj, _⟩ => ⟨hwj, hju⟩,
        fun ⟨hwj, hju⟩ => ⟨hju, hwj, hju.trans_le huz⟩⟩
    refine ⟨coordinateSubspace (Finset.Iio u), coordinateSubspace (Finset.Ico w z),
      Pi.single z 1, ?_, ?_, ?_, ?_⟩
    · intro hb
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hb
      have hxz := (mem_coordinateSubspace _ _).mp hx z (by simpa using not_lt_of_ge huz)
      have hyz := (mem_coordinateSubspace _ _).mp hy z (by simp)
      have h := congrFun hxy z
      simp [Pi.add_apply, hxz, hyz] at h
    · rw [finrank_coordinateSubspace, Fin.card_Iio]
    · rw [finrank_coordinateSubspace, Fin.card_Ico]
      change (dU + dW - dI) - (dU - dI) = dW
      omega
    · rw [coordinateSubspace_inf, hinter, finrank_coordinateSubspace, Fin.card_Ico]
      exact Nat.sub_sub_self hIU

private theorem direction_card (S : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Nat.card S = 3 ^ finrank (ZMod 3) S := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_eq_fintype_card, ZMod.card]

private theorem twoFlat_affine_union_card (d c : Fin n → ZMod 3)
    (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    (twoFlatCoset d U ∪ twoFlatCoset c W).card = (twoFlatUnion (c - d) U W).card := by
  classical
  let e : (Fin n → ZMod 3) ≃ (Fin n → ZMod 3) := Equiv.addRight d
  have hmap : (twoFlatUnion (c - d) U W).map e.toEmbedding =
      twoFlatCoset d U ∪ twoFlatCoset c W := by
    ext x
    rw [Finset.mem_map_equiv, show e.symm x = x - d by simp [e, sub_eq_add_neg]]
    simp [twoFlatUnion, sub_sub_sub_cancel_right]
  rw [← hmap, Finset.card_map]

private theorem twoFlat_tripleCount_finrank_iff
    (b : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hb : b ∉ U ⊔ W) (s k : ℕ) :
    let p := 3 ^ finrank (ZMod 3) U
    let q := 3 ^ finrank (ZMod 3) W
    let r := 3 ^ finrank (ZMod 3) ↥(U ⊓ W)
    let h := 3 ^ (finrank (ZMod 3) U + finrank (ZMod 3) W - finrank (ZMod 3) ↥(U ⊓ W))
    (∃ A : Finset (Fin n → ZMod 3), A.card = s ∧ tripleCount A (twoFlatUnion b U W) = k) ↔
    ∃ m : Fin 5 → ℕ,
      (∀ i, m i ≤
        (![r, p - r, q - r, 2 * h, 3 ^ n - (p + q - r + 2 * h)] : Fin 5 → ℕ) i) ∧
      (∑ i, m i) = s ∧ (∑ i, m i * (![p + q, p, q, r, 0] : Fin 5 → ℕ) i) = k := by
  dsimp only
  rw [twoFlat_tripleCount_iff b U W hb]
  simp only [twoFlatClass_card b U W hb, twoFlatClassWeight, direction_card, finrank_twoFlat_sup]

/-- For two disjoint affine flats with a total of `t` points, the ordered triple
counts from `s` shifts are exactly the bounded weighted sums over the five rows
for feasible direction and intersection dimensions. -/
theorem twoAffineFlats_tripleCount_iff (n s t k : ℕ) :
    (∃ (d c : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
      (A : Finset (Fin n → ZMod 3)),
      Disjoint (twoFlatCoset d U) (twoFlatCoset c W) ∧
      (twoFlatCoset d U ∪ twoFlatCoset c W).card = t ∧ A.card = s ∧
      tripleCount A (twoFlatCoset d U ∪ twoFlatCoset c W) = k) ↔
    ∃ dU dW dI : ℕ, dI ≤ min dU dW ∧ dU + dW - dI < n ∧
      let p := 3 ^ dU
      let q := 3 ^ dW
      let r := 3 ^ dI
      let h := 3 ^ (dU + dW - dI)
      p + q = t ∧
      ∃ m : Fin 5 → ℕ,
        (∀ i, m i ≤
          (![r, p - r, q - r, 2 * h, 3 ^ n - (p + q - r + 2 * h)] : Fin 5 → ℕ) i) ∧
        (∑ i, m i) = s ∧ (∑ i, m i * (![p + q, p, q, r, 0] : Fin 5 → ℕ) i) = k := by
  constructor
  · rintro ⟨d, c, U, W, A, hd, ht, hs, hk⟩
    have hb := (twoFlatCoset_disjoint_iff d c U W).mp hd
    obtain ⟨hI, hn⟩ := (twoFlat_dimensions_iff n _ _ _).mp
      ⟨U, W, c - d, hb, rfl, rfl, rfl⟩
    refine ⟨_, _, _, hI, hn, ?_, (twoFlat_tripleCount_finrank_iff (c - d) U W hb s k).mp
      ⟨A, hs, ?_⟩⟩
    · simpa only [twoFlat_affine_union_card, twoFlatUnion_card (c - d) U W hb, direction_card]
        using ht
    · simpa only [tripleCount_eq_sum_differenceWeight,
        twoFlat_differenceWeight_normalize d c _ U W hd] using hk
  · rintro ⟨dU, dW, dI, hI, hn, ht, hm⟩
    obtain ⟨U, W, b, hb, hU, hW, hUW⟩ := (twoFlat_dimensions_iff n dU dW dI).mpr ⟨hI, hn⟩
    have hcount := twoFlat_tripleCount_finrank_iff b U W hb s k
    dsimp only at hcount
    rw [hU, hW, hUW] at hcount
    obtain ⟨A, hs, hk⟩ := hcount.mpr hm
    refine ⟨0, b, U, W, A, (twoFlatCoset_disjoint_iff 0 b U W).mpr (by simpa using hb),
      ?_, hs, hk⟩
    change (twoFlatUnion b U W).card = t
    rw [twoFlatUnion_card b U W hb, direction_card, direction_card, hU, hW]
    exact ht

end D5.S3.Combinatorics.AdditiveTripleSpectrum
