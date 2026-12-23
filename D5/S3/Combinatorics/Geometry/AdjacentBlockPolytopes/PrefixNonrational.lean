/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Some infinite binary words have nonrational adjacent-block path prefix series. -/

import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.HeightFibers
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.Finsupp.Encodable

/-! A two-letter counterexample to rationality for arbitrary infinite path prefixes. -/

set_option autoImplicit false

open Function PowerSeries
open scoped BigOperators

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

private def prefixPath (n : ℕ) : Shape (n + 2) := ⟨false, by omega, by simp⟩

private def binaryCaps (w : ℕ → Bool) (i : ℕ) : ℕ := if w i then 2 else 1

private def prefixHeights (w : ℕ → Bool) (n : ℕ) :=
  AdmissibleHeights (prefixPath n) (fun i => binaryCaps w i.val) 2
deriving Fintype

/-- The path-prefix series, with coefficient of degree (n+1) given by the
unit-dilate lattice count of the first (n+1) edges. -/
noncomputable def binaryPrefixSeries (w : ℕ → Bool) : PowerSeries ℚ :=
  mk fun
    | 0 => 0
    | n + 1 => (Nat.card (DilateLattice (prefixPath n)
        (fun i => (binaryCaps w i.val : ℝ)) 1 1) : ℚ)

private theorem coeff_prefix (w : ℕ → Bool) (n : ℕ) :
    coeff (n + 1) (binaryPrefixSeries w) = (Fintype.card (prefixHeights w n) : ℚ) := by
  simp only [binaryPrefixSeries, coeff_mk]
  congr 1
  have hcap (e : Fin (n + 2)) : edgeThreshold 1 (binaryCaps w e.val : ℝ) =
      binaryCaps w e.val := by simp [edgeThreshold]
  have hpos : ∀ e, (prefixPath n).Active e → (0 : ℝ) < (binaryCaps w e.val : ℝ) := by
    intro e _
    unfold binaryCaps
    split_ifs <;> norm_num
  have hmax : ∀ e, (prefixPath n).Active e → edgeThreshold 1 (binaryCaps w e.val : ℝ) ≤ 2 := by
    intro e _
    rw [hcap]
    unfold binaryCaps
    split_ifs <;> decide
  rw [card_dilate_eq_heightSum (H := 2) _ (by decide : 0 < 1) hpos 1 hmax]
  simp only [hcap, heightWeight, Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right,
    Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rfl

private theorem prefix_strict {w v : ℕ → Bool} (n : ℕ) (hprev : ∀ i < n, w i = v i)
    (hw : w n = false) (hv : v n = true) :
    Fintype.card (prefixHeights w n) < Fintype.card (prefixHeights v n) := by
  classical
  have hactive (e : Fin (n + 2)) (he : (prefixPath n).Active e) : e.val ≤ n := by
    change false = true ∨ e.val + 1 < n + 2 at he
    have := he.resolve_left (by decide)
    omega
  have hle (e : Fin (n + 2)) (he : (prefixPath n).Active e) :
      binaryCaps w e.val ≤ binaryCaps v e.val := by
    rcases (hactive e he).lt_or_eq with h | h
    · simp [binaryCaps, hprev _ h]
    · simp [binaryCaps, h, hw, hv]
  let inc : prefixHeights w n → prefixHeights v n :=
    fun s => ⟨s.val, fun e he => (s.property e he).trans (hle e he)⟩
  have hinc : Injective inc := fun s t h => Subtype.ext
    (congrArg (fun x : prefixHeights v n => x.val) h)
  refine Fintype.card_lt_of_injective_not_surjective inc hinc ?_
  let s (i : Fin (n + 2)) : Fin (2 + 1) := if i = Fin.last (n + 1) then 2 else 0
  have hs : ∀ e, (prefixPath n).Active e → (s e).val + (s (next e)).val ≤ binaryCaps v e.val := by
    intro e he
    have heval := hactive e he
    have hne : e ≠ Fin.last (n + 1) := by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
      omega
    have hnext := next_val (prefixPath n) e
    rw [ite_eq_left (show e.val + 1 < n + 2 by omega)] at hnext
    simp only [s, hne, ite_false, Fin.val_zero, zero_add]
    by_cases hlast : next e = Fin.last (n + 1)
    · have hh := congrArg Fin.val hlast
      simp only [Fin.val_last] at hh
      have hindex : e.val = n := by omega
      simp [hlast, binaryCaps, hindex, hv]
    · simp [hlast]
  intro hsurj
  obtain ⟨t, ht⟩ := hsurj ⟨s, hs⟩
  have hts : t.val = s := congrArg Subtype.val ht
  let e : Fin (n + 2) := ⟨n, by omega⟩
  have he : (prefixPath n).Active e := Or.inr (by dsimp [e]; omega)
  have hbad := t.property e he
  rw [hts] at hbad
  have hnext : next e = Fin.last (n + 1) := by
    apply Fin.ext
    rw [next_val (prefixPath n), ite_eq_left (show e.val + 1 < n + 2 by dsimp [e]; omega)]
    rfl
  have hne : e ≠ Fin.last (n + 1) := by
    intro h
    have hh := congrArg Fin.val h
    simp [e] at hh
  simp [s, hne, hnext, binaryCaps, e, hw] at hbad

/-- The path-prefix lattice enumeration distinguishes any two infinite binary words. -/
theorem binaryPrefixSeries_injective : Injective binaryPrefixSeries := by
  intro w v h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hne
    have he := congrArg (coeff (n + 1)) h
    rw [coeff_prefix, coeff_prefix] at he
    have hcard : Fintype.card (prefixHeights w n) = Fintype.card (prefixHeights v n) := by
      exact_mod_cast he
    cases hw : w n <;> cases hv : v n
    · exact hne (hw.trans hv.symm)
    · exact (prefix_strict n (fun i hi => ih i hi) hw hv).ne hcard
    · exact (prefix_strict n (fun i hi => (ih i hi).symm) hv hw).ne hcard.symm
    · exact hne (hw.trans hv.symm)

private theorem no_countable_binary_words : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := countable_iff_exists_surjective.mp h
  obtain ⟨b, hb⟩ := Function.exists_fixed_point_of_surjective f hf Bool.not
  cases b <;> simp at hb

/-- Some infinite capacity word over `{1, 2}` has a nonrational path-prefix series,
already at block size one and dilation one. -/
theorem exists_nonrational_binaryPrefix :
    ∃ w : ℕ → Bool, ¬ ∃ D N : Polynomial ℚ, D ≠ 0 ∧
      (D : PowerSeries ℚ) * binaryPrefixSeries w = (N : PowerSeries ℚ) := by
  classical
  by_contra! h
  choose D N hD hEq using h
  let _ : Countable (Polynomial ℚ) :=
    (show Injective (fun f : Polynomial ℚ => f.toFinsupp.coeff) from
      fun _ _ h => Polynomial.toFinsupp_injective (AddMonoidAlgebra.coeff_injective h)).countable
  apply no_countable_binary_words
  apply Injective.countable (f := fun w => (D w, N w))
  intro w v hv
  have hd : D w = D v := congrArg Prod.fst hv
  have hn : N w = N v := congrArg Prod.snd hv
  apply binaryPrefixSeries_injective
  have hd₀ : (D w : PowerSeries ℚ) ≠ 0 := fun hzero =>
    hD w (Polynomial.coe_injective ℚ (by simpa using hzero))
  apply mul_left_cancel₀ hd₀
  rw [hEq w, hd, hEq v, hn]

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
