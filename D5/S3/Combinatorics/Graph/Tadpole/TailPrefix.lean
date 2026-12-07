/- GID: D5/S3/Combinatorics/Graph/Tadpole/TailPrefix
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tadpole/TailPrefix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Arithmetic bounds and first failures for tadpole tail prefixes. -/

module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega
import Mathlib.Order.Monotone.Basic

/-!
# Bounded tail prefixes for tadpoles

The prefix tests take the cycle detour distance and distance from the attachment as inputs.
A positive tail height `h` corresponds to the label `h - 1` in `Fin n`.
-/

@[expose] public section

namespace AlsinaiAhmed.Tadpole.TailPrefix

open scoped BigOperators

/-- Height at zero-based index k of the progression starting at a with step s. -/
def height (a s k : ℕ) : ℕ := a + k * s

/-- Number of progression terms up to height n when 1 ≤ a ≤ n and 0 < s. -/
def heightBound (n a s : ℕ) : ℕ := 1 + (n - a) / s

theorem index_lt_heightBound_iff {n a s : ℕ} (ha : 1 ≤ a) (han : a ≤ n)
    (hs : 0 < s) (k : ℕ) :
    k < heightBound n a s ↔ 1 ≤ height a s k ∧ height a s k ≤ n := by
  have hdiv : k ≤ (n - a) / s ↔ k * s ≤ n - a := Nat.le_div_iff_mul_le hs
  unfold heightBound height
  constructor
  · intro hk
    have hmul := hdiv.mp (by omega)
    omega
  · rintro ⟨_, hk⟩
    have hquot := hdiv.mpr (by omega)
    omega

private theorem height_strictMono (a : ℕ) {s : ℕ} (hs : 0 < s) :
    StrictMono (height a s) := by
  intro j k hjk
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hjk hs) a

/-- The selected native tail labels for the first L progression terms. -/
def selectedTail (n a s L : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val + 1 ∈ (Finset.range L).image (height a s)

theorem mem_selectedTail_iff {n a s L : ℕ} {i : Fin n} :
    i ∈ selectedTail n a s L ↔ ∃ k < L, i.val + 1 = height a s k := by
  unfold selectedTail
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨k, hk, he⟩ => ⟨k, hk, he.symm⟩, fun ⟨k, hk, he⟩ => ⟨k, hk, he.symm⟩⟩

@[simp] theorem selectedTail_zero (n a s : ℕ) : selectedTail n a s 0 = ∅ := by
  ext i
  simp [mem_selectedTail_iff]

theorem exists_mem_selectedTail_iff {n a s L : ℕ} (ha : 1 ≤ a) (han : a ≤ n)
    (hs : 0 < s) (hL : L ≤ heightBound n a s) {h : ℕ} :
    (∃ i ∈ selectedTail n a s L, i.val + 1 = h) ↔ ∃ k < L, h = height a s k := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact mem_selectedTail_iff.mp hi
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hpos, hle⟩ := (index_lt_heightBound_iff ha han hs k).mp (hk.trans_le hL)
    let i : Fin n := ⟨height a s k - 1, by omega⟩
    have hi : i.val + 1 = height a s k := by
      change height a s k - 1 + 1 = height a s k
      omega
    exact ⟨i, mem_selectedTail_iff.mpr ⟨k, hk, hi⟩, hi⟩

/-- The mixed test for cycle observers outside C. -/
def CycleTest {m : ℕ} (C : Finset (Fin m)) (D : Fin m → Fin m → ℕ)
    (R : Fin m → ℕ) (i : ℕ) : Prop :=
  ∀ u ∈ C, ∀ x : Fin m, x ∉ C → D x u ≠ R x + i

/-- The mixed test for a tail observer forced by a cycle vertex at depth R. -/
def TailTest (a s R i : ℕ) : Prop :=
  R < i → i % 2 = R % 2 → R + 2 * a ≤ i ∧ 2 * s ∣ i - R - 2 * a

/-- Both original mixed tests at the selected height i. -/
def MixedTests {m : ℕ} (C : Finset (Fin m)) (D : Fin m → Fin m → ℕ)
    (R : Fin m → ℕ) (a s i : ℕ) : Prop :=
  CycleTest C D R i ∧ ∀ u ∈ C, TailTest a s (R u) i

instance {m : ℕ} (C : Finset (Fin m)) (D : Fin m → Fin m → ℕ)
    (R : Fin m → ℕ) (a s i : ℕ) : Decidable (MixedTests C D R a s i) := by
  unfold MixedTests CycleTest TailTest
  infer_instance

theorem tailTest_iff_exists_progression_term (a s R i : ℕ) :
    TailTest a s R i ↔ ∀ j : ℕ, 1 ≤ j → i = R + 2 * j →
      ∃ r : ℕ, j = height a s r := by
  constructor
  · intro h j hj he
    obtain ⟨_, r, hr⟩ := h (by omega) (by omega)
    rw [Nat.mul_assoc 2 s r, Nat.mul_comm s r] at hr
    exact ⟨r, by unfold height; omega⟩
  · intro h hi hpar
    let j := (i - R) / 2
    have hj : 1 ≤ j := by dsimp [j]; omega
    have he : i = R + 2 * j := by dsimp [j]; omega
    obtain ⟨r, hr⟩ := h j hj he
    unfold height at hr
    refine ⟨by omega, r, ?_⟩
    rw [Nat.mul_assoc 2 s r, Nat.mul_comm s r]
    omega

theorem tailTest_at_index_iff_exists_earlier_term {a s : ℕ} (hs : 0 < s) (R k : ℕ) :
    TailTest a s R (height a s k) ↔
      ∀ j : ℕ, 1 ≤ j → height a s k = R + 2 * j → ∃ r < k, j = height a s r := by
  rw [tailTest_iff_exists_progression_term]
  constructor
  · intro h j hj he
    obtain ⟨r, hr⟩ := h j hj he
    have hlt : height a s r < height a s k := by omega
    exact ⟨r, (height_strictMono a hs).lt_iff_lt.mp hlt, hr⟩
  · intro h j hj he
    obtain ⟨r, _, hr⟩ := h j hj he
    exact ⟨r, hr⟩

/-- The arithmetic tests are the two mixed fields of ObserverConditions under the native
substitution for D and R. The equations below use the native positive height i.val + 1. -/
theorem mixedTests_on_prefix_iff {m n a s L : ℕ} {C : Finset (Fin m)}
    {D : Fin m → Fin m → ℕ} {R : Fin m → ℕ}
    (ha : 1 ≤ a) (han : a ≤ n) (hs : 0 < s) (hL : L ≤ heightBound n a s) :
    (∀ k < L, MixedTests C D R a s (height a s k)) ↔
      (∀ u ∈ C, ∀ i ∈ selectedTail n a s L, ∀ x : Fin m,
        D x u = R x + (i.val + 1) → x ∈ C) ∧
      (∀ u ∈ C, ∀ i ∈ selectedTail n a s L, ∀ j : Fin n,
        i.val + 1 = R u + 2 * (j.val + 1) → j ∈ selectedTail n a s L) := by
  constructor
  · intro h
    constructor
    · intro u hu i hi x he
      obtain ⟨k, hk, hki⟩ := mem_selectedTail_iff.mp hi
      by_contra hx
      exact (h k hk).1 u hu x hx (by rwa [hki] at he)
    · intro u hu i hi j he
      obtain ⟨k, hk, hki⟩ := mem_selectedTail_iff.mp hi
      have hpos : 1 ≤ j.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
      obtain ⟨r, hr, hjr⟩ :=
        (tailTest_at_index_iff_exists_earlier_term hs (R u) k).mp ((h k hk).2 u hu)
          (j.val + 1) hpos (by rwa [hki] at he)
      exact mem_selectedTail_iff.mpr ⟨r, hr.trans hk, hjr⟩
  · intro ⟨hcycle, htail⟩ k hk
    obtain ⟨i, hi, hki⟩ := (exists_mem_selectedTail_iff ha han hs hL).mpr ⟨k, hk, rfl⟩
    constructor
    · intro u hu x hx he
      exact hx (hcycle u hu i hi x (by rwa [hki]))
    · intro u hu
      apply (tailTest_iff_exists_progression_term a s (R u) (height a s k)).mpr
      intro j hj he
      have hiBound : height a s k ≤ n :=
        ((index_lt_heightBound_iff ha han hs k).mp (hk.trans_le hL)).2
      let jLabel : Fin n := ⟨j - 1, by omega⟩
      have hjLabel : jLabel.val + 1 = j := by
        change j - 1 + 1 = j
        omega
      have hmem : jLabel ∈ selectedTail n a s L :=
        htail u hu i hi jLabel (by rwa [hki, hjLabel])
      obtain ⟨r, _, hr⟩ := mem_selectedTail_iff.mp hmem
      exact ⟨r, hjLabel.symm.trans hr⟩

/-- Minimum among all failing indices below N and the sentinel N. -/
def firstFailure (N : ℕ) (pass : ℕ → Prop) [DecidablePred pass] : ℕ :=
  (insert N ((Finset.range N).filter fun k => ¬ pass k)).min'
    ⟨N, Finset.mem_insert_self _ _⟩

theorem firstFailure_spec (N : ℕ) (pass : ℕ → Prop) [DecidablePred pass] :
    firstFailure N pass ≤ N ∧
      (∀ k < firstFailure N pass, pass k) ∧
      (firstFailure N pass < N → ¬ pass (firstFailure N pass)) := by
  let failures := insert N ((Finset.range N).filter fun k => ¬ pass k)
  have hN : N ∈ failures := Finset.mem_insert_self _ _
  have hmin (k : ℕ) (hk : k ∈ failures) : firstFailure N pass ≤ k :=
    Finset.min'_le failures k hk
  have hmem : firstFailure N pass ∈ failures := Finset.min'_mem failures ⟨N, hN⟩
  refine ⟨hmin N hN, ?_, ?_⟩
  · intro k hk
    by_contra hfail
    have hkN : k < N := hk.trans_le (hmin N hN)
    have hkMem : k ∈ failures :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hfail⟩)
    exact (not_lt_of_ge (hmin k hkMem)) hk
  · intro hlt
    rcases Finset.mem_insert.mp hmem with he | hf
    · exact (hlt.ne he).elim
    · exact (Finset.mem_filter.mp hf).2

theorem le_firstFailure_iff (N L : ℕ) (pass : ℕ → Prop) [DecidablePred pass] :
    L ≤ firstFailure N pass ↔ L ≤ N ∧ ∀ k < L, pass k := by
  obtain ⟨hbound, hpass, hfail⟩ := firstFailure_spec N pass
  constructor
  · intro hL
    exact ⟨hL.trans hbound, fun k hk => hpass k (hk.trans_le hL)⟩
  · rintro ⟨hL, h⟩
    by_contra hle
    have hlt : firstFailure N pass < L := lt_of_not_ge hle
    exact hfail (hlt.trans_le hL) (h _ hlt)

/-- The longest passing prefix with fixed cycle part, start and step. -/
def longestPrefix {m : ℕ} (C : Finset (Fin m)) (D : Fin m → Fin m → ℕ)
    (R : Fin m → ℕ) (n a s : ℕ) : ℕ :=
  firstFailure (heightBound n a s) fun k => MixedTests C D R a s (height a s k)

theorem longestPrefix_spec {m : ℕ} (C : Finset (Fin m)) (D : Fin m → Fin m → ℕ)
    (R : Fin m → ℕ) (n a s : ℕ) :
    longestPrefix C D R n a s ≤ heightBound n a s ∧
      (∀ k < longestPrefix C D R n a s, MixedTests C D R a s (height a s k)) ∧
      (longestPrefix C D R n a s < heightBound n a s →
        ¬ MixedTests C D R a s (height a s (longestPrefix C D R n a s))) :=
  firstFailure_spec _ _

theorem le_longestPrefix_iff {m : ℕ} (C : Finset (Fin m)) (D : Fin m → Fin m → ℕ)
    (R : Fin m → ℕ) (n a s L : ℕ) :
    L ≤ longestPrefix C D R n a s ↔
      L ≤ heightBound n a s ∧ ∀ k < L, MixedTests C D R a s (height a s k) :=
  le_firstFailure_iff _ _ _

theorem exists_mem_longestTail_iff {m n a s : ℕ} {C : Finset (Fin m)}
    {D : Fin m → Fin m → ℕ} {R : Fin m → ℕ}
    (ha : 1 ≤ a) (han : a ≤ n) (hs : 0 < s) {h : ℕ} :
    (∃ i ∈ selectedTail n a s (longestPrefix C D R n a s), i.val + 1 = h) ↔
      ∃ k < heightBound n a s, h = height a s k ∧
        ∀ j ≤ k, MixedTests C D R a s (height a s j) := by
  obtain ⟨hbound, hpass, _⟩ := longestPrefix_spec C D R n a s
  rw [exists_mem_selectedTail_iff ha han hs hbound]
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨k, hk.trans_le hbound, he, fun j hj => hpass j (hj.trans_lt hk)⟩
  · rintro ⟨k, hk, he, hp⟩
    have hle := (le_longestPrefix_iff C D R n a s (k + 1)).mpr
      ⟨by omega, fun j hj => hp j (by omega)⟩
    exact ⟨k, by omega, he⟩

/-- The finite sum of products in the issue draft counts exactly the passing prefix. -/
theorem longestPrefix_eq_sum_prod {m : ℕ} (C : Finset (Fin m)) (D : Fin m → Fin m → ℕ)
    (R : Fin m → ℕ) (n a s : ℕ) :
    longestPrefix C D R n a s =
      ∑ j ∈ Finset.range (heightBound n a s),
        ∏ k ∈ Finset.range (j + 1), if MixedTests C D R a s (height a s k) then 1 else 0 := by
  let N := heightBound n a s
  let L := longestPrefix C D R n a s
  obtain ⟨hbound, hpass, hfail⟩ := longestPrefix_spec C D R n a s
  have hproduct (j : ℕ) (hj : j < N) :
      (∏ k ∈ Finset.range (j + 1),
        if MixedTests C D R a s (height a s k) then (1 : ℕ) else 0) =
        (if j < L then 1 else 0) := by
    rw [Finset.prod_boole]
    have hequiv :
        (∀ k ∈ Finset.range (j + 1), MixedTests C D R a s (height a s k)) ↔ j < L := by
      constructor
      · intro h
        by_contra hn
        have hle : L ≤ j := Nat.le_of_not_gt hn
        exact hfail (hle.trans_lt hj) (h L (Finset.mem_range.mpr (by omega)))
      · intro h k hk
        exact hpass k (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) h)
    simp only [hequiv]
  have hfilter : (Finset.range N).filter (· < L) = Finset.range L := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le hbound, h⟩⟩
  change L = ∑ j ∈ Finset.range N, _
  calc
    L = ∑ _j ∈ Finset.range L, (1 : ℕ) :=
      (Finset.card_range L).symm.trans (Finset.card_eq_sum_ones _)
    _ = ∑ _j ∈ (Finset.range N).filter (· < L), (1 : ℕ) := by rw [hfilter]
    _ = ∑ j ∈ Finset.range N, (if j < L then 1 else 0) :=
      Finset.sum_filter (s := Finset.range N) (· < L) (fun _ => 1)
    _ = _ := Finset.sum_congr rfl fun j hj => (hproduct j (Finset.mem_range.mp hj)).symm

/-- First index at which the progression is strictly above R. -/
def firstAbove (a s R : ℕ) : ℕ :=
  if R < a then 0 else 1 + (R - a) / s

/-- First index above R whose height has the same parity as R, for odd s. -/
def firstTrigger (a s R : ℕ) : ℕ :=
  let q := firstAbove a s R
  q + (a + q + R) % 2

private theorem depth_lt_height_iff {a s R : ℕ} (hs : 0 < s) (k : ℕ) :
    R < height a s k ↔ firstAbove a s R ≤ k := by
  by_cases h : R < a
  · rw [firstAbove, ite_eq_left h]
    unfold height
    omega
  · rw [firstAbove, ite_eq_right h]
    have hdiv : k ≤ (R - a) / s ↔ k * s ≤ R - a := Nat.le_div_iff_mul_le hs
    unfold height
    constructor
    · intro hgt
      by_contra hk
      have hmul := hdiv.mp (by omega)
      omega
    · intro hk
      by_contra hgt
      have hquot := hdiv.mpr (by omega)
      omega

private theorem height_mod_two {a s k : ℕ} (hodd : s % 2 = 1) :
    height a s k % 2 = (a + k) % 2 := by
  unfold height
  calc
    (a + k * s) % 2 = (a % 2 + (k * s) % 2) % 2 := Nat.add_mod _ _ _
    _ = (a % 2 + k % 2) % 2 := by rw [Nat.mul_mod k s 2, hodd, Nat.mul_one, Nat.mod_mod]
    _ = (a + k) % 2 := (Nat.add_mod _ _ _).symm

theorem triggers_iff {a s R k : ℕ} (hodd : s % 2 = 1) :
    (R < height a s k ∧ height a s k % 2 = R % 2) ↔
      ∃ t : ℕ, k = firstTrigger a s R + 2 * t := by
  have hs : 0 < s := by omega
  rw [depth_lt_height_iff hs, height_mod_two hodd]
  unfold firstTrigger
  generalize firstAbove a s R = q
  change (q ≤ k ∧ (a + k) % 2 = R % 2) ↔
    ∃ t : ℕ, k = q + (a + q + R) % 2 + 2 * t
  constructor
  · rintro ⟨hq, hpar⟩
    refine ⟨(k - q) / 2, ?_⟩
    have hmod : (k - q) % 2 = (a + q + R) % 2 := by omega
    omega
  · rintro ⟨t, ht⟩
    exact ⟨by omega, by omega⟩

theorem tailTest_at_firstTrigger_iff {a s R : ℕ} (ha : 1 ≤ a) (hodd : s % 2 = 1) :
    TailTest a s R (height a s (firstTrigger a s R)) ↔
      height a s (firstTrigger a s R) = R + 2 * a := by
  let p := firstTrigger a s R
  have hs : 0 < s := by omega
  have htrigger : R < height a s p ∧ height a s p % 2 = R % 2 :=
    (triggers_iff hodd).mpr ⟨0, by simp [p]⟩
  obtain ⟨hgt, hpar⟩ := htrigger
  change TailTest a s R (height a s p) ↔ height a s p = R + 2 * a
  constructor
  · intro h
    let j := (height a s p - R) / 2
    have hj : 1 ≤ j := by dsimp [j]; omega
    have he : height a s p = R + 2 * j := by dsimp [j]; omega
    obtain ⟨r, hr, hterm⟩ :=
      (tailTest_at_index_iff_exists_earlier_term hs R p).mp h j hj he
    have hzero : r = 0 := by
      by_cases hRa : R < a
      · have hp : p < 2 := by
          dsimp [p, firstTrigger, firstAbove]
          rw [ite_eq_left hRa]
          omega
        omega
      · have hp : p ≤ (R - a) / s + 2 := by
          dsimp [p, firstTrigger, firstAbove]
          rw [ite_eq_right hRa]
          omega
        have hmul := Nat.mul_le_mul_right s hp
        rw [Nat.add_mul] at hmul
        have hquot := Nat.div_mul_le_self (R - a) s
        change a + p * s = R + 2 * j at he
        have hjle : j ≤ s := by omega
        by_contra hrzero
        have hrmul : s ≤ r * s := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right s (show 1 ≤ r by omega)
        change j = a + r * s at hterm
        omega
    have hja : j = a := by simpa [hzero, height] using hterm
    exact he.trans (congrArg (fun h : ℕ => R + 2 * h) hja)
  · intro he _ _
    rw [he]
    exact ⟨le_rfl, by simp⟩

private theorem tailTest_before_firstTrigger {a s R k : ℕ} (hodd : s % 2 = 1)
    (hk : k < firstTrigger a s R) : TailTest a s R (height a s k) := by
  intro hgt hpar
  obtain ⟨t, hindex⟩ := (triggers_iff hodd).mp ⟨hgt, hpar⟩
  exact (not_lt_of_ge (show firstTrigger a s R ≤ k by omega) hk).elim

theorem tailTest_all_of_firstTrigger_passes {a s R : ℕ} (hodd : s % 2 = 1)
    (hfirst : height a s (firstTrigger a s R) = R + 2 * a) (k : ℕ) :
    TailTest a s R (height a s k) := by
  intro hgt hpar
  obtain ⟨t, ht⟩ := (triggers_iff hodd).mp ⟨hgt, hpar⟩
  have he : height a s k = R + 2 * height a s t := by
    rw [ht]
    unfold height at hfirst ⊢
    rw [Nat.add_mul, Nat.mul_assoc 2 t s]
    omega
  have hmul : (2 * s) * t = 2 * (t * s) := by
    rw [Nat.mul_assoc 2 s t, Nat.mul_comm s t]
  unfold height at hfirst hgt hpar he ⊢
  rw [he]
  refine ⟨by omega, t, ?_⟩
  rw [hmul]
  omega

private theorem cycleFailureAt_iff {a s d R k : ℕ} (ha : 1 ≤ a) (hs : 0 < s) :
    (a ≤ d - R ∧ s ∣ d - R - a ∧ (d - R - a) / s = k) ↔ d = R + height a s k := by
  constructor
  · rintro ⟨hlo, hdvd, hidx⟩
    have hmul := Nat.div_mul_cancel hdvd
    rw [hidx] at hmul
    unfold height
    omega
  · intro he
    unfold height at he
    have hdiff : d - R - a = k * s := by omega
    refine ⟨by omega, ⟨k, hdiff.trans (Nat.mul_comm k s)⟩, ?_⟩
    rw [hdiff, Nat.mul_div_left _ hs]

def cycleFailureIndices {m : ℕ} (C : Finset (Fin m)) (D : Fin m → Fin m → ℕ)
    (R : Fin m → ℕ) (a s : ℕ) : Finset ℕ :=
  (((C ×ˢ (Finset.univ \ C)).filter fun ux =>
      a ≤ D ux.2 ux.1 - R ux.2 ∧ s ∣ D ux.2 ux.1 - R ux.2 - a).image fun ux =>
      (D ux.2 ux.1 - R ux.2 - a) / s)

private theorem mem_cycleFailureIndices_iff {m a s k : ℕ} {C : Finset (Fin m)}
    {D : Fin m → Fin m → ℕ} {R : Fin m → ℕ} (ha : 1 ≤ a) (hs : 0 < s) :
    k ∈ cycleFailureIndices C D R a s ↔
      ∃ u ∈ C, ∃ x : Fin m, x ∉ C ∧ D x u = R x + height a s k := by
  unfold cycleFailureIndices
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, x⟩, ⟨⟨hu, hx⟩, hguard⟩, hidx⟩
    exact ⟨u, hu, x, hx, (cycleFailureAt_iff ha hs).mp ⟨hguard.1, hguard.2, hidx⟩⟩
  · rintro ⟨u, hu, x, hx, he⟩
    obtain ⟨hlo, hdvd, hidx⟩ := (cycleFailureAt_iff ha hs).mpr he
    exact ⟨(u, x), ⟨⟨hu, hx⟩, ⟨hlo, hdvd⟩⟩, hidx⟩

def tailFailureIndices {m : ℕ} (C : Finset (Fin m)) (R : Fin m → ℕ)
    (a s : ℕ) : Finset ℕ :=
  (C.filter fun u => height a s (firstTrigger a s (R u)) ≠ R u + 2 * a).image
    fun u => firstTrigger a s (R u)

/-- Minimum of the height bound, the cycle failure indices and the failed first triggers. -/
def arithmeticPrefixLength {m : ℕ} (C : Finset (Fin m)) (D : Fin m → Fin m → ℕ)
    (R : Fin m → ℕ) (n a s : ℕ) : ℕ :=
  (insert (heightBound n a s) (cycleFailureIndices C D R a s ∪ tailFailureIndices C R a s)).min'
    ⟨heightBound n a s, Finset.mem_insert_self _ _⟩

theorem longestPrefix_eq_arithmeticPrefixLength {m : ℕ} (C : Finset (Fin m))
    (D : Fin m → Fin m → ℕ) (R : Fin m → ℕ) (n : ℕ)
    {a s : ℕ} (ha : 1 ≤ a) (hodd : s % 2 = 1) :
    longestPrefix C D R n a s = arithmeticPrefixLength C D R n a s := by
  have hs : 0 < s := by omega
  let N := heightBound n a s
  let candidates := insert N (cycleFailureIndices C D R a s ∪ tailFailureIndices C R a s)
  have hN : N ∈ candidates := Finset.mem_insert_self _ _
  let A := arithmeticPrefixLength C D R n a s
  have hle (k : ℕ) (hk : k ∈ candidates) : A ≤ k := Finset.min'_le candidates k hk
  have hbound := hle N hN
  obtain ⟨hlong, hpass, _⟩ := longestPrefix_spec C D R n a s
  apply le_antisymm
  · change longestPrefix C D R n a s ≤ candidates.min' ⟨N, hN⟩
    apply Finset.le_min'
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hlong
    · have hfail : ¬ MixedTests C D R a s (height a s k) := by
        intro h
        rcases Finset.mem_union.mp hk with hc | ht
        · obtain ⟨u, hu, x, hx, he⟩ := (mem_cycleFailureIndices_iff ha hs).mp hc
          exact h.1 u hu x hx he
        · obtain ⟨u, hmem, rfl⟩ := Finset.mem_image.mp ht
          obtain ⟨hu, hbad⟩ := Finset.mem_filter.mp hmem
          exact hbad ((tailTest_at_firstTrigger_iff ha hodd).mp (h.2 u hu))
      exact Nat.le_of_not_gt fun hk' => hfail (hpass k hk')
  · apply (le_longestPrefix_iff C D R n a s A).mpr
    refine ⟨hbound, ?_⟩
    intro k hk
    constructor
    · intro u hu x hx he
      have hc : k ∈ cycleFailureIndices C D R a s :=
        (mem_cycleFailureIndices_iff ha hs).mpr ⟨u, hu, x, hx, he⟩
      exact (not_lt_of_ge (hle k (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc)))) hk
    · intro u hu
      by_cases hfirst : height a s (firstTrigger a s (R u)) = R u + 2 * a
      · exact tailTest_all_of_firstTrigger_passes hodd hfirst k
      · have ht : firstTrigger a s (R u) ∈ tailFailureIndices C R a s :=
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hfirst⟩, rfl⟩
        have hp : A ≤ firstTrigger a s (R u) :=
          hle _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
        exact tailTest_before_firstTrigger hodd (hk.trans_le hp)

end AlsinaiAhmed.Tadpole.TailPrefix
