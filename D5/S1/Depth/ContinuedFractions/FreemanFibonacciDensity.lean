/- GID: D5/S1/Depth/ContinuedFractions/FreemanFibonacciDensity
   generality: I
   mirror-B: D5/B/S1/Depth/ContinuedFractions/FreemanFibonacciDensity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Analysis.SpecificLimits.Fibonacci, mathlib/module/Mathlib.Data.List.OfFn, mathlib/module/Mathlib.Data.Nat.Nth]
   utility: none
   digest: Freeman's Fibonacci continued fractions have palindromic density equal to the reciprocal golden ratio. -/

import D5.S1.Depth.ContinuedFractions.FreemanPalindromicDensityRefutation
import D5.S1.Words.Palindromes.GoldenPalindromicPrefixComplete
import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Nth

/-! The Fibonacci equality in Freeman's Conjecture 7.1 (issue #44181).
The golden-word prefix classification gives the even qualifying lengths.
The finite continued-fraction characterization handles the odd lengths.
Mathlib's limit for consecutive Fibonacci ratios gives the density.
-/

namespace D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity

open D5.S1.Words (goldenWord)
open FreemanPalindromicDensityRefutation (PrefixLength IsFiniteMPalindrome density encodeBlocks
  isFiniteMPalindrome_encodeBlocks_iff isFiniteOnePalindrome_iff
  not_isFiniteMPalindrome_encodeBlocks_append)

/-- The qualifying nonempty golden-word block prefixes have Fibonacci-core block counts. -/
private theorem goldenBlock_isFiniteMPalindrome_iff {m r s n : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) (hn : 0 < n) :
    IsFiniteMPalindrome m (encodeBlocks m
      ((List.ofFn fun i : Fin n => goldenWord i).map fun b => if b then r else s)) ↔
    ∃ Q, 1 ≤ Q ∧ n = Nat.fib (Q + 2) - 2 := by
  let letters := List.ofFn fun i : Fin n => goldenWord i
  let digit : Bool → ℕ := fun b => if b then r else s
  let decode : ℕ → Bool := fun t => decide (t = r)
  have hDecode : Function.LeftInverse decode digit := by
    intro b
    cases b <;> simp [decode, digit, Ne.symm hrs]
  have hDecodeList : Function.LeftInverse (List.map decode) (List.map digit) := by
    intro w
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.map_cons, hDecode b, ih]
  have hNonempty : letters.map digit ≠ [] := by
    intro h
    exact (Nat.ne_of_gt hn) (by simpa [letters] using congrArg List.length h)
  have hDigits : ∀ t ∈ letters.map digit, 0 < t := by
    intro t ht
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht
    cases b with
    | false => simpa [digit] using hs
    | true => simpa [digit] using hr
  have hPal : List.Palindrome (letters.map digit) ↔ List.Palindrome letters := by
    constructor
    · intro h
      apply List.Palindrome.of_reverse_eq
      apply hDecodeList.injective
      simpa only [List.map_reverse] using h.reverse_eq
    · intro h
      apply List.Palindrome.of_reverse_eq
      simpa only [List.map_reverse] using congrArg (List.map digit) h.reverse_eq
  exact (isFiniteMPalindrome_encodeBlocks_iff hm hNonempty hDigits).trans
    (hPal.trans (D5.S1.Words.goldenWord_palindromic_prefix_iff n))

/-- Freeman's digit sequence with zero-based indexing. -/
def goldenDigit (m r s k : ℕ) : ℕ :=
  let t := if goldenWord (k / 2) then r else s
  if k % 2 = 0 then m * t else t

private theorem goldenDigit_even_prefix (m r s n : ℕ) :
    (List.ofFn fun i : Fin (2 * n) => goldenDigit m r s i) =
      encodeBlocks m ((List.ofFn fun i : Fin n => goldenWord i).map
        fun b => if b then r else s) := by
  rw [List.ofFn_mul', encodeBlocks, List.flatMap_def, List.map_map, List.map_ofFn]
  refine congrArg (fun blocks : Fin n → List ℕ => (List.ofFn blocks).flatten) ?_
  funext i
  simp only [List.ofFn_succ, List.ofFn_zero]
  let t := if goldenWord i then r else s
  change [goldenDigit m r s (2 * (i : ℕ) + 0), goldenDigit m r s (2 * (i : ℕ) + 1)] =
    [m * t, t]
  have h0div : (2 * (i : ℕ) + 0) / 2 = i := by omega
  have h1div : (2 * (i : ℕ) + 1) / 2 = i := by omega
  have h0mod : (2 * (i : ℕ) + 0) % 2 = 0 := by omega
  have h1mod : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
  simp only [goldenDigit, h0div, h1div, h0mod, h1mod,
    ite_true, ite_eq_right Nat.one_ne_zero, t]

/-- The positive even qualifying digit lengths are twice the positive Fibonacci-core lengths. -/
private theorem goldenDigit_even_prefix_iff {m r s n : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) (hn : 0 < n) :
    PrefixLength m (goldenDigit m r s) (2 * n) ↔
      ∃ Q, 1 ≤ Q ∧ n = Nat.fib (Q + 2) - 2 := by
  rw [PrefixLength, goldenDigit_even_prefix, and_iff_right (Nat.mul_pos (by decide) hn)]
  exact goldenBlock_isFiniteMPalindrome_iff hm hr hs hrs hn

private theorem goldenDigit_odd_prefix (m r s n : ℕ) :
    (List.ofFn fun i : Fin (2 * n + 1) => goldenDigit m r s i) =
      encodeBlocks m ((List.ofFn fun i : Fin n => goldenWord i).map
        fun b => if b then r else s) ++ [m * (if goldenWord n then r else s)] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  change (List.ofFn fun i : Fin (2 * n) => goldenDigit m r s i) ++
      [goldenDigit m r s (2 * n)] = _
  rw [goldenDigit_even_prefix]
  have hdiv : (2 * n) / 2 = n := by omega
  have hmod : (2 * n) % 2 = 0 := by omega
  simp [goldenDigit, hdiv, hmod]

private theorem goldenDigit_one (r s k : ℕ) :
    goldenDigit 1 r s k = if goldenWord (k / 2) then r else s := by
  simp [goldenDigit]

/-- At weight one, the only qualifying odd prefix has length one. -/
private theorem goldenDigit_odd_prefix_iff {r s n : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    PrefixLength 1 (goldenDigit 1 r s) (2 * n + 1) ↔ n = 0 := by
  let w := List.ofFn fun i : Fin (2 * n + 1) => goldenDigit 1 r s i
  have hw : w ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp [w] at hl
  have hpos : ∀ a ∈ w, 0 < a := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rw [goldenDigit_one]
    split <;> assumption
  change (0 < 2 * n + 1 ∧ IsFiniteMPalindrome 1 w) ↔ n = 0
  rw [and_iff_right (by omega : 0 < 2 * n + 1), isFiniteOnePalindrome_iff hw hpos]
  constructor
  · intro hPal
    by_contra hne
    have hn : 0 < n := Nat.pos_of_ne_zero hne
    have reflect (i : ℕ) (hi : i < 2 * n + 1) :
        goldenDigit 1 r s (2 * n - i) = goldenDigit 1 r s i := by
      have hIndex : i < w.length := by simpa [w] using hi
      have hRevIndex : i < w.reverse.length := by simpa using hIndex
      have hVal : w.reverse[i] = w[i] := by simp only [hPal.reverse_eq]
      rw [List.getElem_reverse] at hVal
      simpa only [w, List.length_ofFn, List.getElem_ofFn,
        (show 2 * n + 1 - 1 = 2 * n by omega)] using hVal
    have hPair : goldenDigit 1 r s (2 * n - 2) = goldenDigit 1 r s (2 * n - 1) := by
      have hFirst : (2 * n - 2) / 2 = n - 1 := by omega
      have hSecond : (2 * n - 1) / 2 = n - 1 := by omega
      simp only [goldenDigit_one, hFirst, hSecond]
    have hDigits := (reflect 2 (by omega)).symm.trans (hPair.trans (reflect 1 (by omega)))
    have hZero : goldenWord 0 = true := by decide
    have hOne : goldenWord 1 = false := by decide
    have hsr : s = r := by
      simpa only [goldenDigit_one, (show (2 : ℕ) / 2 = 1 by decide),
        (show (1 : ℕ) / 2 = 0 by decide), hZero, hOne, Bool.false_eq_true, ite_false,
        ite_true] using hDigits
    exact hrs hsr.symm
  · intro h
    subst n
    simpa [w, List.ofFn_succ] using List.Palindrome.singleton (goldenDigit 1 r s 0)

private theorem three_le_fib_add_four (j : ℕ) : 3 ≤ Nat.fib (j + 4) :=
  (show 3 ≤ Nat.fib 4 by decide).trans (Nat.fib_mono (by omega))

/-- Qualifying lengths consist of the Fibonacci-core lengths and the singleton at weight one. -/
private theorem goldenDigit_prefixLength_iff {m r s L : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    PrefixLength m (goldenDigit m r s) L ↔
      (m = 1 ∧ L = 1) ∨ ∃ j, L = 2 * (Nat.fib (j + 4) - 2) := by
  by_cases hEven : L % 2 = 0
  · obtain ⟨n, rfl⟩ : ∃ n, L = 2 * n := ⟨L / 2, by omega⟩
    constructor
    · intro h
      have hn : 0 < n := by
        have hLength : 0 < 2 * n := h.1
        omega
      obtain ⟨Q, hQ, hLength⟩ := (goldenDigit_even_prefix_iff hm hr hs hrs hn).mp h
      have hQtwo : 2 ≤ Q := by
        by_contra! h
        have hQone : Q = 1 := by omega
        subst Q
        have hFib : Nat.fib (1 + 2) = 2 := by decide
        omega
      obtain ⟨j, rfl⟩ : ∃ j, Q = j + 2 := ⟨Q - 2, by omega⟩
      refine Or.inr ⟨j, ?_⟩
      simpa only [Nat.add_assoc] using congrArg (fun k : ℕ => 2 * k) hLength
    · rintro (⟨_, hLength⟩ | ⟨j, hLength⟩)
      · omega
      · have hFib := three_le_fib_add_four j
        have hn : 0 < n := by omega
        refine (goldenDigit_even_prefix_iff hm hr hs hrs hn).mpr ⟨j + 2, by omega, ?_⟩
        rw [show j + 2 + 2 = j + 4 by omega]
        omega
  · obtain ⟨n, rfl⟩ : ∃ n, L = 2 * n + 1 := ⟨L / 2, by omega⟩
    constructor
    · intro h
      by_cases hOne : m = 1
      · subst m
        have hn := (goldenDigit_odd_prefix_iff hr hs hrs).mp h
        exact Or.inl ⟨rfl, by omega⟩
      · rw [PrefixLength, goldenDigit_odd_prefix] at h
        have hm' : 1 < m := by omega
        exact (not_isFiniteMPalindrome_encodeBlocks_append hm' _ _ h.2).elim
    · rintro (⟨rfl, hLength⟩ | ⟨j, hLength⟩)
      · exact (goldenDigit_odd_prefix_iff hr hs hrs).mpr (by omega)
      · omega

open Filter
open scoped Topology

/-- The even qualifying lengths, in order and with zero-based indexing. -/
private def evenPrefixLength (j : ℕ) : ℕ := 2 * (Nat.fib (j + 4) - 2)

private theorem evenPrefixLength_strictMono : StrictMono evenPrefixLength := by
  intro i j hij
  have hFib : Nat.fib (i + 4) < Nat.fib (j + 4) :=
    (Nat.fib_lt_fib (m := i + 4) (by omega)).2 (by omega)
  have hi := three_le_fib_add_four i
  unfold evenPrefixLength
  omega

private theorem one_lt_evenPrefixLength (j : ℕ) : 1 < evenPrefixLength j := by
  have hj := three_le_fib_add_four j
  unfold evenPrefixLength
  omega

private theorem nth_eq_of_strictMono_range {P : ℕ → Prop} {f : ℕ → ℕ}
    (hMono : StrictMono f) (hRange : ∀ L, P L ↔ ∃ j, L = f j) (j : ℕ) :
    Nat.nth P j = f j := by
  have hSet : Set.range f = Set.ofPred P := by
    ext L
    change (∃ k, f k = L) ↔ P L
    constructor
    · rintro ⟨k, hk⟩
      exact (hRange L).mpr ⟨k, hk.symm⟩
    · intro hL
      obtain ⟨k, hk⟩ := (hRange L).mp hL
      exact ⟨k, hk.symm⟩
  have hInfinite : (Set.ofPred P).Infinite :=
    hSet ▸ Set.infinite_range_of_injective hMono.injective
  have hIndex : ∀ k : ℕ,
      k ∈ {n : ℕ | ∀ hf : (Set.ofPred P).Finite, n < hf.toFinset.card} :=
    fun _ hf => (hInfinite hf).elim
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := P) f ?_ ?_ (hMono.strictMonoOn _)
    (hIndex j)).symm
  · intro L hL
    obtain ⟨k, hk⟩ := (hRange L).mp hL
    exact ⟨k, hIndex k, hk.symm⟩
  · intro k _
    exact (hRange (f k)).mpr ⟨k, rfl⟩

/-- The qualifier characterization used for the density calculation. -/
private abbrev GoldenPrefixCharacterization (m r s : ℕ) : Prop :=
  ∀ L, PrefixLength m (goldenDigit m r s) L ↔
    (m = 1 ∧ L = 1) ∨ ∃ j, L = 2 * (Nat.fib (j + 4) - 2)

private theorem goldenDigit_nth_of_ne_one {m r s : ℕ}
    (h : GoldenPrefixCharacterization m r s) (hm : m ≠ 1) (j : ℕ) :
    Nat.nth (PrefixLength m (goldenDigit m r s)) j = evenPrefixLength j :=
  nth_eq_of_strictMono_range evenPrefixLength_strictMono
    (fun L => by simpa only [hm, false_and, false_or, evenPrefixLength] using h L) j

private def prefixLengthWithOne : ℕ → ℕ
  | 0 => 1
  | j + 1 => evenPrefixLength j

private theorem prefixLengthWithOne_strictMono : StrictMono prefixLengthWithOne := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero => exact one_lt_evenPrefixLength 0
  | succ j => exact evenPrefixLength_strictMono (Nat.lt_succ_self j)

private theorem goldenDigit_nth_one {r s : ℕ}
    (h : GoldenPrefixCharacterization 1 r s) (j : ℕ) :
    Nat.nth (PrefixLength 1 (goldenDigit 1 r s)) j = prefixLengthWithOne j := by
  apply nth_eq_of_strictMono_range prefixLengthWithOne_strictMono
  intro L
  rw [h L]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨k, hk⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k + 1, hk⟩
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ k => exact Or.inr ⟨k, rfl⟩

private theorem goldenDigit_nth_one_succ {r s : ℕ} (h : GoldenPrefixCharacterization 1 r s) (j : ℕ) :
    Nat.nth (PrefixLength 1 (goldenDigit 1 r s)) (j + 1) = evenPrefixLength j :=
  goldenDigit_nth_one h (j + 1)

private theorem tendsto_fib_add_four_div_fib_add_five :
    Tendsto (fun j : ℕ => (Nat.fib (j + 4) : ℝ) / Nat.fib (j + 5)) atTop
      (𝓝 (1 / Real.goldenRatio)) := by
  simpa only [Function.comp_def, Nat.add_assoc, one_div, Real.inv_goldenRatio] using
    tendsto_fib_div_fib_succ_atTop.comp (tendsto_add_atTop_nat 4)

private theorem tendsto_two_div_fib_add_five :
    Tendsto (fun j : ℕ => (2 : ℝ) / Nat.fib (j + 5)) atTop (𝓝 0) := by
  have hFib : Tendsto (fun j : ℕ => (Nat.fib (j + 5) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (show j ≤ Nat.fib (j + 5) from
      (show j ≤ j + 5 by omega).trans (Nat.le_fib_self (by omega)))
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp hFib).const_mul (2 : ℝ)

private theorem cast_evenPrefixLength (j : ℕ) :
    (evenPrefixLength j : ℝ) = 2 * ((Nat.fib (j + 4) : ℝ) - 2) := by
  have hj : 2 ≤ Nat.fib (j + 4) := (by decide : 2 ≤ 3).trans (three_le_fib_add_four j)
  simp only [evenPrefixLength, Nat.cast_mul, Nat.cast_sub hj, Nat.cast_ofNat]

private theorem tendsto_evenPrefixLength_ratio :
    Tendsto (fun j : ℕ => (evenPrefixLength j : ℝ) / evenPrefixLength (j + 1)) atTop
      (𝓝 (1 / Real.goldenRatio)) := by
  have hNormalized : Tendsto (fun j : ℕ =>
      ((Nat.fib (j + 4) : ℝ) / Nat.fib (j + 5) - (2 : ℝ) / Nat.fib (j + 5)) /
        (1 - (2 : ℝ) / Nat.fib (j + 5))) atTop (𝓝 (1 / Real.goldenRatio)) := by
    have hQuotient :=
      (tendsto_fib_add_four_div_fib_add_five.sub tendsto_two_div_fib_add_five).div
        (tendsto_const_nhds.sub tendsto_two_div_fib_add_five) (show (1 : ℝ) - 0 ≠ 0 by norm_num)
    simp only [sub_zero, div_one] at hQuotient
    exact hQuotient
  refine hNormalized.congr (fun j => ?_)
  rw [cast_evenPrefixLength, cast_evenPrefixLength, Nat.add_right_comm j 1 4]
  have hIndex : j + 4 + 1 = j + 5 := by omega
  rw [hIndex]
  have hFib : (3 : ℝ) ≤ Nat.fib (j + 5) := by
    exact_mod_cast (three_le_fib_add_four (j + 1))
  have hDen : (Nat.fib (j + 5) : ℝ) ≠ 0 := ne_of_gt (by linarith)
  rw [← sub_div, ← div_self hDen, ← sub_div, div_div_div_cancel_right₀ hDen,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem tendsto_goldenDigit_nth_ratio {m r s : ℕ}
    (h : GoldenPrefixCharacterization m r s) :
    Tendsto (fun j : ℕ => (Nat.nth (PrefixLength m (goldenDigit m r s)) j : ℝ) /
      Nat.nth (PrefixLength m (goldenDigit m r s)) (j + 1)) atTop
      (𝓝 (1 / Real.goldenRatio)) := by
  by_cases hm : m = 1
  · subst m
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [goldenDigit_nth_one_succ h] using tendsto_evenPrefixLength_ratio
  · simpa only [goldenDigit_nth_of_ne_one h hm] using tendsto_evenPrefixLength_ratio

/-- The density is the reciprocal of the golden ratio under the qualifier characterization. -/
private theorem goldenDigit_density_of_qualifiers {m r s : ℕ}
    (h : GoldenPrefixCharacterization m r s) :
    density m (goldenDigit m r s) = 1 / Real.goldenRatio :=
  (tendsto_goldenDigit_nth_ratio h).limsup_eq

/-- Freeman's golden-word digit sequence has density equal to the reciprocal golden ratio. -/
theorem goldenDigit_density {m r s : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    density m (goldenDigit m r s) = 1 / Real.goldenRatio :=
  goldenDigit_density_of_qualifiers (fun _ => goldenDigit_prefixLength_iff hm hr hs hrs)

end D5.S1.Depth.ContinuedFractions.FreemanFibonacciDensity
