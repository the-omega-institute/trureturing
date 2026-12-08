/- GID: D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tadpole/CandidateCoverage
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Soundness and coverage of the finite family of native tadpole candidates. -/

/- proof_shape: content
   escape_witness: exists_candidate_superset uses native detour closure to classify the
   nonempty cycle part and show that every index of the selected tail passes both mixed
   tests. The resulting arithmetic candidate contains the original DDD set.
   consumer: LowerDetourNumber uses candidate coverage in
   isLeast_maximalOrders_arithmeticNumber, isLeast_retainedCandidateOrders, and
   lowerNumber_eq_indicatorSum to transfer maximal orders or their minimum.
   exists_exact_tail_prefix: proof_shape: bind-only. Its live consumer is
   exists_candidate_superset. The frozen Lollipop.feasible_progression supplies the
   progression for at least two labels and singleton and parameter bounds normalize.
   selectedTail_subset_iff: proof_shape: bind-only. It normalizes tail-prefix containment
   to endpoint bounds and divisibility using library facts and natural-number arithmetic.
   Its live consumer is extensionCount_eq_arithmetic_sum.
   admission_basis: escape-witness -/

module

public import D5.S3.Combinatorics.Graph.Tadpole.NativeClosure
public import D5.S3.Combinatorics.Graph.Tadpole.NativeCycleCover
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Minimal
import Mathlib.Order.Monotone.Basic

/-! Bounded tail prefixes, strict candidate extensions, and soundness and coverage
of the finite arithmetic family of native tadpole candidates. -/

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

private theorem exists_mem_selectedTail_iff {n a s L : ℕ} (ha : 1 ≤ a) (han : a ≤ n)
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

private theorem tailTest_iff_exists_progression_term (a s R i : ℕ) :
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

private theorem tailTest_at_index_iff_exists_earlier_term {a s : ℕ} (hs : 0 < s) (R k : ℕ) :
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

private theorem firstFailure_spec (N : ℕ) (pass : ℕ → Prop) [DecidablePred pass] :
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

private theorem le_firstFailure_iff (N L : ℕ) (pass : ℕ → Prop) [DecidablePred pass] :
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

end AlsinaiAhmed.Tadpole.TailPrefix

namespace AlsinaiAhmed.Tadpole

open scoped BigOperators

namespace FiniteCandidates

variable {ι α : Type*} [DecidableEq α]
variable (indices : Finset ι) (candidate : ι → Finset α)

/-- Retain the distinct realized candidates with no strict candidate superset. -/
def maximalCandidates : Finset (Finset α) :=
  let realized := indices.image candidate
  realized.filter fun S => (realized.filter fun T => S ⊂ T) = ∅

private theorem mem_maximalCandidates {S : Finset α} :
    S ∈ maximalCandidates indices candidate ↔ Maximal (· ∈ indices.image candidate) S := by
  rw [maximalCandidates, Finset.mem_filter, Finset.filter_eq_empty_iff, maximal_iff_forall_gt]
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, ?_⟩
    intro T hST hT
    exact hmax hT hST
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, ?_⟩
    intro T hT hST
    exact hmax hST hT

/-- Sound candidates that cover every admissible set recover all inclusion-maximal sets. -/
private theorem maximal_iff_mem_maximalCandidates {P : Finset α → Prop}
    (hsound : ∀ i ∈ indices, P (candidate i))
    (hcover : ∀ S, P S → ∃ i ∈ indices, S ⊆ candidate i)
    {S : Finset α} : Maximal P S ↔ S ∈ maximalCandidates indices candidate := by
  rw [mem_maximalCandidates]
  constructor
  · intro hS
    obtain ⟨i, hi, hSi⟩ := hcover S hS.1
    have heq := Finset.Subset.antisymm hSi (hS.2 (hsound i hi) hSi)
    refine ⟨Finset.mem_image.mpr ⟨i, hi, heq.symm⟩, ?_⟩
    intro T hT hST
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hT
    exact hS.2 (hsound j hj) hST
  · intro hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS.1
    refine ⟨hsound i hi, ?_⟩
    intro T hT hST
    obtain ⟨j, hj, hTj⟩ := hcover T hT
    exact hTj.trans (hS.2 (Finset.mem_image_of_mem _ hj) (hST.trans hTj))

/-- The number of indices realizing strict supersets of the candidate at `i`. -/
def extensionCount (i : ι) : ℕ :=
  ∑ j ∈ indices, if (candidate i).card < (candidate j).card ∧
    candidate i ⊆ candidate j then 1 else 0

private theorem extensionCount_eq_zero_iff {i : ι} (hi : i ∈ indices) :
    extensionCount indices candidate i = 0 ↔ candidate i ∈ maximalCandidates indices candidate := by
  simp only [extensionCount, Finset.sum_boole, Nat.cast_id, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rw [mem_maximalCandidates, maximal_iff_forall_gt]
  constructor
  · intro h
    refine ⟨Finset.mem_image_of_mem _ hi, ?_⟩
    intro T hST hT
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hT
    exact h hj ⟨Finset.card_lt_card hST, hST.le⟩
  · rintro ⟨_, hmax⟩ j hj ⟨hc, hsub⟩
    have hlt : candidate i < candidate j :=
      lt_of_le_not_ge hsub fun hrev => hc.not_ge (Finset.card_le_card hrev)
    exact hmax hlt (Finset.mem_image_of_mem _ hj)

/-- Distinct cardinalities of the retained candidates. -/
def candidateOrders : Finset ℕ :=
  (maximalCandidates indices candidate).image Finset.card

theorem mem_candidateOrders_iff {k : ℕ} :
    k ∈ candidateOrders indices candidate ↔
      ∃ i ∈ indices, extensionCount indices candidate i = 0 ∧ (candidate i).card = k := by
  constructor
  · intro hk
    change k ∈ (maximalCandidates indices candidate).image Finset.card at hk
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((mem_maximalCandidates indices candidate).mp hS).1
    exact ⟨i, hi, (extensionCount_eq_zero_iff indices candidate hi).mpr hS, rfl⟩
  · rintro ⟨i, hi, he, rfl⟩
    exact Finset.mem_image_of_mem _ ((extensionCount_eq_zero_iff indices candidate hi).mp he)

/-- Finite minimum of the retained orders, with zero as the empty-family value. -/
def arithmeticNumber : ℕ :=
  if h : (candidateOrders indices candidate).Nonempty then
    (candidateOrders indices candidate).min' h
  else 0

private theorem isLeast_candidateOrders (hne : indices.Nonempty) :
    IsLeast (↑(candidateOrders indices candidate) : Set ℕ) (arithmeticNumber indices candidate) := by
  obtain ⟨S, hS, hcard⟩ :=
    Finset.exists_max_image (indices.image candidate) Finset.card (hne.image candidate)
  have hmax : S ∈ maximalCandidates indices candidate := by
    apply (mem_maximalCandidates indices candidate).mpr
    refine ⟨hS, ?_⟩
    intro T hT hST
    exact (Finset.eq_of_subset_of_card_le hST (hcard T hT)).ge
  have horders : (candidateOrders indices candidate).Nonempty :=
    ⟨S.card, Finset.mem_image_of_mem _ hmax⟩
  rw [arithmeticNumber, dif_pos horders]
  exact Finset.isLeast_min' _ _

/-- The zero indicator in the arithmetic formula. -/
def zeroIndicator (b : ℕ) : ℕ := 1 / (1 + b)

private theorem zeroIndicator_eq_if (b : ℕ) : zeroIndicator b = if b = 0 then 1 else 0 := by
  by_cases hb : b = 0
  · simp [zeroIndicator, hb]
  · rw [zeroIndicator, if_neg hb, Nat.div_eq_of_lt (show 1 < 1 + b by omega)]

/-- The number of maximal indices whose order is at most `k`. -/
def levelCount (k : ℕ) : ℕ :=
  ∑ i ∈ indices, (if (candidate i).card ≤ k then 1 else 0) *
    zeroIndicator (extensionCount indices candidate i)

private theorem levelCount_eq_card_filter (k : ℕ) :
    levelCount indices candidate k = (indices.filter fun i =>
      (candidate i).card ≤ k ∧ extensionCount indices candidate i = 0).card := by
  calc
    levelCount indices candidate k =
        ∑ i ∈ indices,
          (if (candidate i).card ≤ k ∧ extensionCount indices candidate i = 0 then 1 else 0) := by
      unfold levelCount
      apply Finset.sum_congr rfl
      intro i _
      simp only [zeroIndicator_eq_if, ite_zero_mul_ite_zero, Nat.one_mul]
    _ = _ := by simp only [Finset.sum_boole, Nat.cast_id]

private theorem levelCount_eq_zero_iff {d : ℕ}
    (hd : IsLeast (↑(candidateOrders indices candidate) : Set ℕ) d) (k : ℕ) :
    levelCount indices candidate k = 0 ↔ k < d := by
  rw [levelCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hk
    by_contra hkd
    obtain ⟨i, hi, he, hw⟩ := (mem_candidateOrders_iff indices candidate).mp hd.1
    exact hk hi ⟨hw.trans_le (Nat.le_of_not_gt hkd), he⟩
  · intro hk i hi h
    have hmem := (mem_candidateOrders_iff indices candidate).mpr ⟨i, hi, h.2, rfl⟩
    exact hk.not_ge ((hd.2 hmem).trans h.1)

private theorem zeroIndicator_levelCount {d : ℕ}
    (hd : IsLeast (↑(candidateOrders indices candidate) : Set ℕ) d) (k : ℕ) :
    zeroIndicator (levelCount indices candidate k) = if k < d then 1 else 0 := by
  simp only [zeroIndicator_eq_if, levelCount_eq_zero_iff indices candidate hd k]

/-- The arithmetic sum over positive levels through `n`. -/
def outerFormula (n : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.Icc 1 n, zeroIndicator (levelCount indices candidate k)

private theorem outerFormula_eq_of_isLeast {d n : ℕ}
    (hd : IsLeast (↑(candidateOrders indices candidate) : Set ℕ) d)
    (hpos : 0 < d) (hbound : d ≤ n + 1) :
    outerFormula indices candidate n = d := by
  have hfilter : (Finset.Icc 1 n).filter (fun k => k < d) = Finset.Ico 1 d := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  unfold outerFormula
  simp_rw [zeroIndicator_levelCount indices candidate hd]
  simp only [Finset.sum_boole, Nat.cast_id, hfilter, Nat.card_Ico]
  omega

end FiniteCandidates

section ArithmeticContainment

open TailPrefix

private theorem prefixHeight_strictMono (a : ℕ) {s : ℕ} (hs : 0 < s) :
    StrictMono (height a s) := by
  intro i j hij
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hs) a

private def tailLabel {n h : ℕ} (hh : 1 ≤ h ∧ h ≤ n) : Fin n :=
  ⟨h - 1, by omega⟩

private theorem tailLabel_height {n h : ℕ} (hh : 1 ≤ h ∧ h ≤ n) :
    (tailLabel hh).val + 1 = h := by
  change h - 1 + 1 = h
  omega

private theorem card_selectedTail {n a s L : ℕ} (hs : 0 < s)
    (hvalid : ∀ k < L, 1 ≤ height a s k ∧ height a s k ≤ n) :
    (selectedTail n a s L).card = L := by
  let label (k : Fin L) := tailLabel (hvalid k.val k.isLt)
  have hlabel (k : Fin L) : (label k).val + 1 = height a s k.val :=
    tailLabel_height (hvalid k.val k.isLt)
  let e : Fin L ↪ Fin n :=
    ⟨label, by
      intro i j hij
      have hh := congrArg (fun v : Fin n => v.val + 1) hij
      change (label i).val + 1 = (label j).val + 1 at hh
      rw [hlabel i, hlabel j] at hh
      exact Fin.ext ((prefixHeight_strictMono a hs).injective hh)⟩
  have hset : selectedTail n a s L = (Finset.univ : Finset (Fin L)).map e := by
    ext x
    rw [mem_selectedTail_iff, Finset.mem_map]
    constructor
    · rintro ⟨k, hk, hx⟩
      refine ⟨⟨k, hk⟩, Finset.mem_univ _, Fin.ext ?_⟩
      exact Nat.add_right_cancel ((hlabel ⟨k, hk⟩).trans hx.symm)
    · rintro ⟨k, _, rfl⟩
      exact ⟨k.val, k.isLt, hlabel k⟩
  rw [hset, Finset.card_map, Finset.card_fin]

/-- The endpoint and divisibility test for containment of two tail prefixes. -/
def TailIncluded (a s L b t M : ℕ) : Prop :=
  L = 0 ∨ (0 < M ∧ b ≤ a ∧ height a s (L - 1) ≤ height b t (M - 1) ∧
    t ∣ a - b ∧ (L = 1 ∨ t ∣ s))

instance (a s L b t M : ℕ) : Decidable (TailIncluded a s L b t M) := by
  unfold TailIncluded
  infer_instance

private theorem selectedTail_subset_iff {n a s L b t M : ℕ} (ht : 0 < t)
    (hvalid : ∀ k < L, 1 ≤ height a s k ∧ height a s k ≤ n) :
    selectedTail n a s L ⊆ selectedTail n b t M ↔ TailIncluded a s L b t M := by
  by_cases hL : L = 0
  · simp [TailIncluded, hL]
  unfold TailIncluded
  constructor
  · intro hsub
    have hindex (k : ℕ) (hk : k < L) :
        ∃ j < M, height a s k = height b t j := by
      let x := tailLabel (hvalid k hk)
      have hx : x.val + 1 = height a s k := tailLabel_height (hvalid k hk)
      have hmem : x ∈ selectedTail n a s L := mem_selectedTail_iff.mpr ⟨k, hk, hx⟩
      obtain ⟨j, hj, he⟩ := mem_selectedTail_iff.mp (hsub hmem)
      exact ⟨j, hj, hx.symm.trans he⟩
    have hdvd {x j : ℕ} (h : x = height b t j) : t ∣ x - b := by
      unfold height at h
      refine ⟨j, ?_⟩
      rw [Nat.mul_comm t j]
      omega
    obtain ⟨first, hf, hfirst⟩ := hindex 0 (Nat.pos_of_ne_zero hL)
    have hfirst' : a = height b t first := by simpa [height] using hfirst
    have hba : b ≤ a := by
      rw [hfirst', height]
      omega
    have hstart : t ∣ a - b := hdvd hfirst'
    obtain ⟨last, hl, hlast⟩ := hindex (L - 1) (by omega)
    have hend : height a s (L - 1) ≤ height b t (M - 1) :=
      hlast.trans_le ((prefixHeight_strictMono b ht).monotone (by omega))
    refine Or.inr ⟨by omega, hba, hend, hstart, ?_⟩
    by_cases hsingle : L = 1
    · exact Or.inl hsingle
    · obtain ⟨second, _, hsecond⟩ := hindex 1 (by omega)
      have hdiff : (height a s 1 - b) - (a - b) = s := by
        simp only [height, Nat.one_mul]
        omega
      exact Or.inr (hdiff ▸ Nat.dvd_sub (hdvd hsecond) hstart)
  · rintro (hzero | ⟨hM, hba, hend, hstart, hstep⟩)
    · exact (hL hzero).elim
    intro x hx
    obtain ⟨k, hk, hheight⟩ := mem_selectedTail_iff.mp hx
    have hkstep : t ∣ k * s := by
      rcases hstep with hsingle | hstride
      · have hkzero : k = 0 := by omega
        simp [hkzero]
      · exact dvd_mul_of_dvd_right hstride k
    have hdiff : height a s k - b = (a - b) + k * s := by
      unfold height
      omega
    obtain ⟨j, hj⟩ : t ∣ height a s k - b := hdiff.symm ▸ Nat.dvd_add hstart hkstep
    have he : height a s k = height b t j := by
      unfold height at hj ⊢
      rw [Nat.mul_comm t j] at hj
      omega
    have hle : height b t j ≤ height b t (M - 1) := by
      rw [← he]
      unfold height at hend ⊢
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right s (show k ≤ L - 1 by omega)) a).trans hend
    have hjlt : j < M := by
      by_contra h
      exact ((prefixHeight_strictMono b ht) (show M - 1 < j by omega)).not_ge hle
    exact mem_selectedTail_iff.mpr ⟨j, hjlt, hheight.trans he⟩

/-- Realize the cycle part and bounded progression of an index as native vertices. -/
def prefixCandidate {m : ℕ} (n : ℕ) (C : Finset (Fin m)) (a s L : ℕ) :
    Finset (Vertex m n) :=
  C.disjSum (selectedTail n a s L)

theorem prefixCandidate_card {m n a s L : ℕ} (C : Finset (Fin m)) (hs : 0 < s)
    (hvalid : ∀ k < L, 1 ≤ height a s k ∧ height a s k ≤ n) :
    (prefixCandidate n C a s L).card = C.card + L := by
  rw [prefixCandidate, Finset.card_disjSum, card_selectedTail hs hvalid]

/-- The indexed extension count sums the indicators for strict size and inclusion of both parts. -/
theorem extensionCount_eq_arithmetic_sum {m n : ℕ} {ι : Type*}
    (indices : Finset ι) (C : ι → Finset (Fin m)) (a s L : ι → ℕ)
    (hvalid : ∀ i ∈ indices, 0 < s i ∧
      ∀ k < L i, 1 ≤ height (a i) (s i) k ∧ height (a i) (s i) k ≤ n)
    {i : ι} (hi : i ∈ indices) :
    FiniteCandidates.extensionCount indices (fun j => prefixCandidate n (C j) (a j) (s j) (L j)) i =
      ∑ j ∈ indices, (if (C i).card + L i < (C j).card + L j then 1 else 0) *
        (if C i ⊆ C j then 1 else 0) *
        (if TailIncluded (a i) (s i) (L i) (a j) (s j) (L j) then 1 else 0) := by
  unfold FiniteCandidates.extensionCount
  apply Finset.sum_congr rfl
  intro j hj
  have hsub : selectedTail n (a i) (s i) (L i) ⊆ selectedTail n (a j) (s j) (L j) ↔
      TailIncluded (a i) (s i) (L i) (a j) (s j) (L j) :=
    selectedTail_subset_iff (hvalid j hj).1 (hvalid i hi).2
  simp only [prefixCandidate_card (C i) (hvalid i hi).1 (hvalid i hi).2,
    prefixCandidate_card (C j) (hvalid j hj).1 (hvalid j hj).2]
  simp only [prefixCandidate, Finset.subset_disjSum,
    Finset.toLeft_disjSum, Finset.toRight_disjSum, hsub,
    ite_zero_mul_ite_zero, Nat.one_mul, and_assoc]

end ArithmeticContainment

section Native

open FiniteCandidates

variable {m n : ℕ} {ι : Type*}
variable (indices : Finset ι) (candidate : ι → Finset (Vertex m n))
variable (hsound : ∀ i ∈ indices, IsDDD (candidate i))
variable (hcover : ∀ S : Finset (Vertex m n), IsDDD S → ∃ i ∈ indices, S ⊆ candidate i)

include hsound hcover

theorem maximalOrders_eq_candidateOrders :
    maximalOrders m n = (↑(candidateOrders indices candidate) : Set ℕ) := by
  ext k
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact Finset.mem_image_of_mem _
      ((maximal_iff_mem_maximalCandidates indices candidate hsound hcover).mp hS)
  · intro hk
    change k ∈ (maximalCandidates indices candidate).image Finset.card at hk
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨S, (maximal_iff_mem_maximalCandidates indices candidate hsound hcover).mpr hS, rfl⟩

theorem isLeast_maximalOrders (hne : indices.Nonempty) :
    IsLeast (maximalOrders m n) (arithmeticNumber indices candidate) := by
  rw [maximalOrders_eq_candidateOrders indices candidate hsound hcover]
  exact isLeast_candidateOrders indices candidate hne

theorem arithmeticNumber_eq_outerFormula (hne : indices.Nonempty)
    (hbound : arithmeticNumber indices candidate ≤ n + 1) :
    arithmeticNumber indices candidate = outerFormula indices candidate n := by
  have hleast := isLeast_maximalOrders indices candidate hsound hcover hne
  obtain ⟨S, hS, hcard⟩ := hleast.1
  have hpos : 0 < arithmeticNumber indices candidate :=
    (Finset.card_pos.mpr hS.1.1).trans_eq hcard
  exact (outerFormula_eq_of_isLeast indices candidate
    (isLeast_candidateOrders indices candidate hne) hpos hbound).symm

end Native

end AlsinaiAhmed.Tadpole

namespace AlsinaiAhmed.Tadpole

open TailPrefix
open scoped BigOperators

/-- The cycle indices in residue class `a` modulo `q`. -/
def cycleResiduePart (m a q : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun x => x.val % q = a

/-- The singleton, opposite-parity pair, and nonzero residue-class cycle parts. -/
def admissibleCycleParts (m : ℕ) : Finset (Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).image fun u => {u}) ∪
    ((((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
        m % 2 = 0 ∧ p.1.val % 2 ≠ p.2.val % 2).image fun p => {p.1, p.2}) ∪
      (((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
        1 < p.2.val ∧ p.2.val % 2 = 1 ∧ p.2.val ∣ m ∧ 3 ≤ m / p.2.val ∧
          1 ≤ p.1.val ∧ p.1.val < p.2.val).image fun p =>
            cycleResiduePart m p.1.val p.2.val))

private theorem mem_admissibleCycleParts_iff {m : ℕ} {C : Finset (Fin m)} :
    C ∈ admissibleCycleParts m ↔ AdmissibleCyclePart C := by
  simp only [admissibleCycleParts, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨⟨u, v⟩, ⟨heven, hpar⟩, rfl⟩ |
      ⟨⟨a, q⟩, ⟨hq, hodd, hdvd, hsize, ha, haq⟩, rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr (Or.inl ⟨heven, u, v, rfl, hpar⟩)
    · exact Or.inr (Or.inr ⟨a.val, q.val, hq, hodd, hdvd, hsize, ha, haq,
        fun x => by simp [cycleResiduePart]⟩)
  · rintro (⟨u, rfl⟩ | ⟨heven, u, v, rfl, hpar⟩ |
      ⟨a, q, hq, hodd, hdvd, hsize, ha, haq, hres⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr (Or.inl ⟨(u, v), ⟨heven, hpar⟩, rfl⟩)
    · have hmq : 3 * q ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hsize
      let aLabel : Fin m := ⟨a, by omega⟩
      let qLabel : Fin m := ⟨q, by omega⟩
      refine Or.inr (Or.inr ⟨(aLabel, qLabel), ⟨hq, hodd, hdvd, hsize, ha, haq⟩, ?_⟩)
      ext x
      simpa only [cycleResiduePart, Finset.mem_filter, Finset.mem_univ, true_and]
        using (hres x).symm

/-- The empty-tail parameters and all bounded positive starts and odd steps. -/
def candidateTailParameters (n : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, 1) ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.2 % 2 = 1)

private theorem mem_candidateTailParameters_iff {n a s : ℕ} :
    (a, s) ∈ candidateTailParameters n ↔
      (a = 0 ∧ s = 1) ∨ (1 ≤ a ∧ a ≤ n ∧ 1 ≤ s ∧ s ≤ n ∧ s % 2 = 1) := by
  simp only [candidateTailParameters, Finset.mem_insert, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq, and_assoc]

/-- An arithmetic candidate is indexed by its cycle part, tail start, and tail step. -/
structure CandidateIndex (m : ℕ) where
  cycle : Finset (Fin m)
  start : ℕ
  step : ℕ
  deriving DecidableEq

/-- The finite arithmetic index family in Problem 4.3. -/
def candidateIndices (m n : ℕ) : Finset (CandidateIndex m) :=
  (admissibleCycleParts m ×ˢ candidateTailParameters n).image
    fun p => ⟨p.1, p.2.1, p.2.2⟩

private theorem mem_candidateIndices_iff {m n : ℕ} {i : CandidateIndex m} :
    i ∈ candidateIndices m n ↔ AdmissibleCyclePart i.cycle ∧
      ((i.start = 0 ∧ i.step = 1) ∨
        (1 ≤ i.start ∧ i.start ≤ n ∧ 1 ≤ i.step ∧ i.step ≤ n ∧ i.step % 2 = 1)) := by
  unfold candidateIndices
  constructor
  · rintro hi
    obtain ⟨⟨C, a, s⟩, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hC, ht⟩ := Finset.mem_product.mp hp
    exact ⟨mem_admissibleCycleParts_iff.mp hC, mem_candidateTailParameters_iff.mp ht⟩
  · rintro ⟨hC, ht⟩
    exact Finset.mem_image.mpr ⟨(i.cycle, i.start, i.step),
      Finset.mem_product.mpr
        ⟨mem_admissibleCycleParts_iff.mpr hC, mem_candidateTailParameters_iff.mpr ht⟩,
      by cases i; rfl⟩

/-- The selected tail length counts consecutive passing tests by a sum of prefix products. -/
def candidateLength {m : ℕ} (n : ℕ) (i : CandidateIndex m) : ℕ :=
  if i.start = 0 then 0
  else
    ∑ j ∈ Finset.range (heightBound n i.start i.step),
      ∏ k ∈ Finset.range (j + 1),
        if MixedTests i.cycle cycleDistance cycleDepth i.start i.step (height i.start i.step k)
        then 1 else 0

private theorem candidateLength_eq_longestPrefix {m : ℕ} (n : ℕ) (i : CandidateIndex m)
    (hstart : i.start ≠ 0) :
    candidateLength n i = longestPrefix i.cycle cycleDistance cycleDepth n i.start i.step := by
  rw [candidateLength, if_neg hstart, ← longestPrefix_eq_sum_prod]

/-- Realization of an arithmetic index as a finset of native vertices. -/
def candidate {m : ℕ} (n : ℕ) (i : CandidateIndex m) : Finset (Vertex m n) :=
  prefixCandidate n i.cycle i.start i.step (candidateLength n i)

theorem candidate_prefix_valid {m n : ℕ} {i : CandidateIndex m}
    (hi : i ∈ candidateIndices m n) :
    0 < i.step ∧ ∀ k < candidateLength n i, 1 ≤ height i.start i.step k ∧
      height i.start i.step k ≤ n := by
  rcases (mem_candidateIndices_iff.mp hi).2 with ⟨ha, hs⟩ | ⟨ha, han, hs, _, _⟩
  · refine ⟨by omega, ?_⟩
    simp [candidateLength, ha]
  · have hL := (longestPrefix_spec i.cycle cycleDistance cycleDepth n i.start i.step).1
    refine ⟨hs, fun k hk => (index_lt_heightBound_iff ha han hs k).mp ?_⟩
    rw [candidateLength_eq_longestPrefix n i (by omega)] at hk
    exact hk.trans_le hL

theorem candidate_card {m n : ℕ} {i : CandidateIndex m} (hi : i ∈ candidateIndices m n) :
    (candidate n i).card = i.cycle.card + candidateLength n i :=
  prefixCandidate_card i.cycle (candidate_prefix_valid hi).1 (candidate_prefix_valid hi).2

private theorem selectedTail_midpointClosed {n a s L : ℕ} (hodd : s % 2 = 1) :
    TailMidpointClosed (selectedTail n a s L) := by
  intro i hi j hj k hmid
  obtain ⟨p, hp, hpi⟩ := mem_selectedTail_iff.mp hi
  obtain ⟨q, hq, hqj⟩ := mem_selectedTail_iff.mp hj
  change tailHeight i = height a s p at hpi
  change tailHeight j = height a s q at hqj
  rw [hpi, hqj] at hmid
  unfold height at hmid
  have hmul : 2 * (tailHeight k - a) = (p + q) * s := by
    rw [Nat.add_mul]
    omega
  have hpar : ((p + q) * s) % 2 = 0 := by rw [← hmul]; omega
  rw [Nat.mul_mod (p + q) s 2, hodd, Nat.mul_one, Nat.mod_mod] at hpar
  let r := (p + q) / 2
  have hr : 2 * r = p + q := by dsimp only [r]; omega
  have hdouble : 2 * (r * s) = (p + q) * s := by rw [← Nat.mul_assoc, hr]
  apply mem_selectedTail_iff.mpr
  refine ⟨r, by omega, ?_⟩
  change tailHeight k = height a s r
  unfold height
  omega

private theorem disjSum_isDDD_of_observers {m n : ℕ} (hm : 3 ≤ m)
    {C : Finset (Fin m)} {T : Finset (Fin n)}
    (hC : AdmissibleCyclePart C) (hobs : ObserverConditions C T) :
    IsDDD (C.disjSum T) := by
  obtain ⟨u, hu⟩ := hC.nonempty
  apply (isDDD_disjSum_iff hm C T).mpr
  refine ⟨⟨Sum.inl u, Finset.inl_mem_disjSum.mpr hu⟩, ?_, hobs⟩
  intro hfull
  apply hC.ne_univ hm
  apply Finset.eq_univ_of_forall
  intro x
  have hx : Sum.inl x ∈ C.disjSum T := by
    rw [hfull]
    exact Finset.mem_univ _
  exact Finset.inl_mem_disjSum.mp hx

/-- Every indexed candidate is a nonempty proper native DDD set. -/
theorem candidate_isDDD {m n : ℕ} (hm : 3 ≤ m) {i : CandidateIndex m}
    (hi : i ∈ candidateIndices m n) : IsDDD (candidate n i) := by
  obtain ⟨hC, ht⟩ := mem_candidateIndices_iff.mp hi
  change IsDDD (i.cycle.disjSum (selectedTail n i.start i.step (candidateLength n i)))
  apply disjSum_isDDD_of_observers hm hC
  have hcycle := hC.midpointClosed hm
  have hdepth (u : Fin m) (hu : u ∈ i.cycle) (v : Fin m) (hv : v ∈ i.cycle)
      (huv : u ≠ v) (he : cycleDepth u = cycleDepth v) : False :=
    huv (hC.injOn_cycleDepth hm hu hv he)
  rcases ht with ⟨ha, _⟩ | ⟨ha, han, hs, _, hodd⟩
  · have hnil : candidateLength n i = 0 := by simp [candidateLength, ha]
    rw [hnil, selectedTail_zero]
    refine ⟨hcycle, fun u hu v hv huv he _ => (hdepth u hu v hv huv he).elim, ?_, ?_, ?_⟩
    · intro j hj
      exact (Finset.notMem_empty j hj).elim
    · intro u hu j hj
      exact (Finset.notMem_empty j hj).elim
    · intro u hu j hj
      exact (Finset.notMem_empty j hj).elim
  · rw [candidateLength_eq_longestPrefix n i (by omega)]
    obtain ⟨hL, hpass, _⟩ :=
      longestPrefix_spec i.cycle cycleDistance cycleDepth n i.start i.step
    obtain ⟨hmixedCycle, hmixedTail⟩ := (mixedTests_on_prefix_iff ha han hs hL).mp hpass
    exact ⟨hcycle, fun u hu v hv huv he _ => (hdepth u hu v hv huv he).elim,
      selectedTail_midpointClosed hodd, hmixedCycle, hmixedTail⟩

private theorem le_longestPrefix_of_observers {m n a s L : ℕ} {C : Finset (Fin m)}
    (ha : 1 ≤ a) (han : a ≤ n) (hs : 0 < s) (hL : L ≤ heightBound n a s)
    (hobs : ObserverConditions C (selectedTail n a s L)) :
    L ≤ longestPrefix C cycleDistance cycleDepth n a s := by
  apply (le_longestPrefix_iff C cycleDistance cycleDepth n a s L).mpr
  exact ⟨hL, (mixedTests_on_prefix_iff ha han hs hL).mpr
    ⟨hobs.mixed_pair_cycle, hobs.mixed_pair_tail⟩⟩

/-- The full attached path occurs at cycle index zero, start one, and step one. -/
private theorem attachedPath_mem_candidates {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ∃ i ∈ candidateIndices m n, candidate n i = attachedPath hm n := by
  let z : Fin m := ⟨0, by omega⟩
  let i : CandidateIndex m := ⟨{z}, 1, 1⟩
  refine ⟨i, mem_candidateIndices_iff.mpr ⟨Or.inl ⟨z, rfl⟩,
    Or.inr ⟨le_rfl, hn, le_rfl, hn, rfl⟩⟩, ?_⟩
  have htail : selectedTail n 1 1 n = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    exact mem_selectedTail_iff.mpr ⟨j.val, j.isLt, by
      simpa only [height, Nat.mul_one] using Nat.add_comm j.val 1⟩
  have hbound : heightBound n 1 1 = n := by
    simp only [heightBound, Nat.div_one]
    omega
  have hpath : IsDDD (({z} : Finset (Fin m)).disjSum (Finset.univ : Finset (Fin n))) :=
    attachedPath_isDDD hm
  have hobs := ((isDDD_disjSum_iff hm _ _).mp hpath).2.2
  rw [← htail] at hobs
  have hlo := le_longestPrefix_of_observers le_rfl hn Nat.one_pos hbound.symm.le hobs
  have hhi := (longestPrefix_spec ({z} : Finset (Fin m)) cycleDistance cycleDepth n 1 1).1
  have hlen : longestPrefix ({z} : Finset (Fin m)) cycleDistance cycleDepth n 1 1 = n :=
    le_antisymm (hhi.trans_eq hbound) hlo
  change ({z} : Finset (Fin m)).disjSum
    (selectedTail n 1 1 (candidateLength n i)) = ({z} : Finset (Fin m)).disjSum Finset.univ
  have hiLen : candidateLength n i = n :=
    (candidateLength_eq_longestPrefix n i (by simp [i])).trans hlen
  rw [hiLen, htail]

theorem candidateIndices_nonempty {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (candidateIndices m n).Nonempty := by
  obtain ⟨i, hi, _⟩ := attachedPath_mem_candidates hm hn
  exact ⟨i, hi⟩

private theorem exists_exact_tail_prefix {n : ℕ} {T : Finset (Fin n)}
    (hne : T.Nonempty) (hmid : TailMidpointClosed T) :
    ∃ a s : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ s ∧ s ≤ n ∧ s % 2 = 1 ∧
      T.card ≤ heightBound n a s ∧ T = selectedTail n a s T.card := by
  have hpos : 0 < T.card := Finset.card_pos.mpr hne
  have hshape : ∃ a s : ℕ, s % 2 = 1 ∧ (T.card < 2 → s = 1) ∧
      ∀ h : ℕ, h ∈ T.image tailHeight ↔ ∃ k < T.card, h = height a s k := by
    by_cases hsize : 2 ≤ T.card
    · obtain ⟨a, s, hodd, hprog⟩ := tail_heights_progression hmid hsize
      exact ⟨a, s, hodd, fun h => (h.not_ge hsize).elim, hprog⟩
    · have hone : T.card = 1 := by omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hone
      refine ⟨tailHeight i, 1, by decide, fun _ => rfl, ?_⟩
      intro h
      simp only [Finset.image_singleton, Finset.mem_singleton, Finset.card_singleton]
      constructor
      · intro he
        exact ⟨0, by omega, by simpa only [height, Nat.zero_mul, Nat.add_zero] using he⟩
      · rintro ⟨k, hk, he⟩
        have hk0 : k = 0 := by omega
        simpa only [hk0, height, Nat.zero_mul, Nat.add_zero] using he
  obtain ⟨a, s, hodd, hsingle, hprog⟩ := hshape
  have hheight (k : ℕ) (hk : k < T.card) : 1 ≤ height a s k ∧ height a s k ≤ n := by
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp ((hprog (height a s k)).mpr ⟨k, hk, rfl⟩)
    have hi := i.isLt
    unfold tailHeight at he
    omega
  have ha : 1 ≤ a := by simpa [height] using (hheight 0 hpos).1
  have han : a ≤ n := by simpa [height] using (hheight 0 hpos).2
  have hs : 1 ≤ s := by omega
  have hsn : s ≤ n := by
    by_cases hsize : 2 ≤ T.card
    · have he := (hheight 1 (by omega)).2
      simp only [height, Nat.one_mul] at he
      omega
    · rw [hsingle (by omega)]
      exact ha.trans han
  have hbound : T.card ≤ heightBound n a s := by
    by_contra h
    have hk : heightBound n a s < T.card := by omega
    exact (lt_irrefl _) ((index_lt_heightBound_iff ha han hs _).mpr (hheight _ hk))
  refine ⟨a, s, ha, han, hs, hsn, hodd, hbound, ?_⟩
  ext i
  rw [mem_selectedTail_iff]
  change (i ∈ T ↔ ∃ k < T.card, tailHeight i = height a s k)
  rw [← hprog (tailHeight i)]
  constructor
  · exact fun hi => Finset.mem_image_of_mem _ hi
  · intro hi
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
    change j.val + 1 = i.val + 1 at he
    have hji : j = i := Fin.ext (Nat.add_right_cancel he)
    exact hji ▸ hj

/-- Every native DDD set is contained in one of the arithmetic candidates. -/
theorem exists_candidate_superset {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (S : Finset (Vertex m n)) (hS : IsDDD S) :
    ∃ i ∈ candidateIndices m n, S ⊆ candidate n i := by
  rcases S.toLeft.eq_empty_or_nonempty with hC | hC
  · obtain ⟨i, hi, he⟩ := attachedPath_mem_candidates hm hn
    exact ⟨i, hi, he.symm ▸ subset_attachedPath_of_toLeft_empty hm hC⟩
  · have hadm := hS.admissibleCyclePart hm hn hC
    rcases S.toRight.eq_empty_or_nonempty with hT | hT
    · refine ⟨⟨S.toLeft, 0, 1⟩, mem_candidateIndices_iff.mpr
        ⟨hadm, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      change S ⊆ S.toLeft.disjSum (selectedTail n 0 1 0)
      rw [selectedTail_zero, Finset.subset_disjSum, hT]
      exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
    · have hobs := ((isDDD_iff_observerConditions hm S).mp hS).2.2
      obtain ⟨a, s, ha, han, hs, hsn, hodd, hL, hprefix⟩ :=
        exists_exact_tail_prefix hT hobs.tail_midpoint
      let i : CandidateIndex m := ⟨S.toLeft, a, s⟩
      refine ⟨i, mem_candidateIndices_iff.mpr ⟨hadm, Or.inr ⟨ha, han, hs, hsn, hodd⟩⟩, ?_⟩
      have hprefixObs : ObserverConditions S.toLeft (selectedTail n a s S.toRight.card) := by
        rw [← hprefix]
        exact hobs
      have hle := le_longestPrefix_of_observers ha han hs hL hprefixObs
      change S ⊆ S.toLeft.disjSum (selectedTail n a s (candidateLength n i))
      rw [candidateLength_eq_longestPrefix n i (Nat.ne_of_gt ha)]
      apply Finset.subset_disjSum.mpr
      refine ⟨Finset.Subset.rfl, ?_⟩
      intro j hj
      rw [hprefix] at hj
      obtain ⟨k, hk, he⟩ := mem_selectedTail_iff.mp hj
      exact mem_selectedTail_iff.mpr ⟨k, hk.trans_le hle, he⟩

/-- The full attached path is a retained candidate of order `n + 1`. -/
theorem exists_maximal_candidate_card_tail_add_one {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ∃ i ∈ candidateIndices m n, Maximal IsDDD (candidate n i) ∧ (candidate n i).card = n + 1 := by
  obtain ⟨i, hi, he⟩ := attachedPath_mem_candidates hm hn
  refine ⟨i, hi, ?_⟩
  rw [he]
  exact ⟨attachedPath_maximal hm hn, attachedPath_card hm⟩

end AlsinaiAhmed.Tadpole
