/- GID: D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/MarkedRotations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/InversionSeq/KangKimKimSeo/MarkedRotations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/kang2026avoiding]
   utility: none
   digest: Positive cyclic words carry their starting positions through the rotation equivalence. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Positive cyclic words carry their starting positions through the rotation equivalence. -/

open Finset BigOperators

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

/-- The periodically repeated integer prefix height of an indexed block word. -/
def height (N : ℕ) (d : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ k ∈ range i, d (k % N)

private theorem height_succ (N : ℕ) (d : ℕ → ℤ) (i : ℕ) :
    height N d (i+1) = height N d i + d (i % N) := by
  simp [height, sum_range_succ]

private theorem height_period (N : ℕ) (d : ℕ → ℤ) (i : ℕ) :
    height N d (i+N) = height N d i + height N d N := by
  induction i with
  | zero => simp [height]
  | succ i ih =>
    rw [show i+1+N = i+N+1 by omega, height_succ, ih, height_succ, Nat.add_mod_right]
    abel

/-- Positions are marked by their index, including identical rotations. -/
def Good (N : ℕ) (d : ℕ → ℤ) (i : ℕ) : Prop :=
  ∀ k ∈ range N, height N d i < height N d (i+1+k)

instance (N : ℕ) (d : ℕ → ℤ) (i : ℕ) : Decidable (Good N d i) := by
  unfold Good
  infer_instance

noncomputable def window (N : ℕ) (d : ℕ → ℤ) (i : ℕ) : Finset ℤ :=
  (range N).image (fun k => height N d (i+k))

private theorem window_nonempty {N : ℕ} (hN : 0 < N) (d : ℕ → ℤ) (i : ℕ) :
    (window N d i).Nonempty :=
  ⟨height N d i, mem_image.mpr ⟨0, mem_range.mpr hN, by simp⟩⟩

noncomputable def floorHeight {N : ℕ} (hN : 0 < N) (d : ℕ → ℤ) (i : ℕ) : ℤ :=
  (window N d i).min' (window_nonempty hN d i)

private theorem floor_le {N : ℕ} (hN : 0 < N) (d : ℕ → ℤ) (i k : ℕ) (hk : k < N) :
    floorHeight hN d i ≤ height N d (i+k) :=
  min'_le _ _ (mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩)

private theorem floor_attained {N : ℕ} (hN : 0 < N) (d : ℕ → ℤ) (i : ℕ) :
    ∃ k < N, height N d (i+k) = floorHeight hN d i := by
  obtain ⟨k, hk, he⟩ := mem_image.mp (min'_mem _ (window_nonempty hN d i))
  exact ⟨k, mem_range.mp hk, he⟩

private theorem le_floor {N : ℕ} (hN : 0 < N) (d : ℕ → ℤ) (i : ℕ) (x : ℤ)
    (hx : ∀ k < N, x ≤ height N d (i+k)) :
    x ≤ floorHeight hN d i := by
  obtain ⟨k, hk, he⟩ := floor_attained hN d i
  rw [← he]
  exact hx k hk

private theorem floor_period {N : ℕ} (hN : 0 < N) (d : ℕ → ℤ) (i : ℕ) :
    floorHeight hN d (i+N) = floorHeight hN d i + height N d N := by
  apply le_antisymm
  · obtain ⟨k, hk, he⟩ := floor_attained hN d i
    have hl := floor_le hN d (i+N) k hk
    rw [show i+N+k = i+k+N by omega, height_period, he] at hl
    exact hl
  · apply le_floor
    intro k hk
    rw [show i+N+k = i+k+N by omega, height_period]
    have hl := floor_le hN d i k hk
    omega

private theorem floor_step {N : ℕ} (hN : 0 < N) (d : ℕ → ℤ)
    (hd : ∀ k < N, d k ≤ 1) (hH : 0 < height N d N) (i : ℕ) :
    floorHeight hN d (i+1) - floorHeight hN d i =
      if Good N d i then 1 else 0 := by
  classical
  have hzero : floorHeight hN d i ≤ height N d i := by
    simpa using floor_le hN d i 0 hN
  have hnext : floorHeight hN d (i+1) ≤ height N d (i+1) := by
    simpa using floor_le hN d (i+1) 0 hN
  have hmono : floorHeight hN d i ≤ floorHeight hN d (i+1) := by
    apply le_floor
    intro k hk
    by_cases hlast : k+1 < N
    · have := floor_le hN d i (k+1) hlast
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · have he : i+1+k = i+N := by omega
      rw [he, height_period]
      omega
  have hbound : floorHeight hN d (i+1) ≤ floorHeight hN d i + 1 := by
    obtain ⟨k, hk, he⟩ := floor_attained hN d i
    cases k with
    | zero =>
      simp at he
      have hb := hd (i%N) (Nat.mod_lt _ hN)
      rw [height_succ] at hnext
      omega
    | succ k =>
      have hl := floor_le hN d (i+1) k (by omega)
      rw [show i+1+k = i+(k+1) by omega, he] at hl
      omega
  by_cases hg : Good N d i
  · simp only [ite_eq_left hg]
    obtain ⟨k, hk, he⟩ := floor_attained hN d (i+1)
    have hp := hg k (mem_range.mpr hk)
    omega
  · simp only [ite_eq_right hg]
    unfold Good at hg
    push Not at hg
    obtain ⟨k, hk, hl⟩ := hg
    have hp := floor_le hN d (i+1) k (mem_range.mp hk)
    obtain ⟨j, hj, hjval⟩ := floor_attained hN d i
    cases j with
    | zero =>
      simp at hjval
      omega
    | succ j =>
      have hf := floor_le hN d (i+1) j (by omega)
      rw [show i+1+j = i+(j+1) by omega, hjval] at hf
      omega

/-- The number of indexed positive cyclic shifts is the strictly positive total height. -/
private theorem cycle_lemma {N : ℕ} (hN : 0 < N) (d : ℕ → ℤ)
    (hd : ∀ k < N, d k ≤ 1) (hH : 0 < height N d N) :
    (↑((range N).filter (Good N d)).card : ℤ) = height N d N := by
  classical
  have telescope (k : ℕ) :
      (∑ i ∈ range k, (if Good N d i then (1 : ℤ) else 0)) =
        floorHeight hN d k - floorHeight hN d 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, ← floor_step hN d hd hH]
      abel
  rw [← sum_boole, telescope]
  have hp := floor_period hN d 0
  simp only [Nat.zero_add] at hp
  rw [hp]
  simp

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

/-- A vertical step is absent, north, or south of magnitude 1+c. -/
inductive Vertical
  | absent
  | north
  | south (c : ℕ)

def Vertical.increment : Vertical → ℤ
  | .absent => 0
  | .north => 1
  | .south c => -1 - c

structure Block where
  vertical : Vertical
  x : ℕ
  y : ℕ

def Block.increment (b : Block) : ℤ :=
  b.vertical.increment - b.x - b.y

private theorem Block.increment_le_one (b : Block) : b.increment ≤ 1 := by
  cases b with
  | mk v x y =>
    cases v <;> simp [Block.increment, Vertical.increment] <;> omega

/-- Prefix height differences are the actual cyclic prefix sums. -/
private theorem prefix_difference (N : ℕ) (d : ℕ → ℤ) (i k : ℕ) :
    height N d (i+k) - height N d i = ∑ j ∈ range k, d ((i+j)%N) := by
  simp [height, sum_range_add]

private theorem block_cycle {N : ℕ} (hn : 0 < N) (b : ℕ → Block)
    (hp : 0 < ∑ i ∈ range N, (b i).increment) :
    (↑((range N).filter (fun i => ∀ k ∈ range N,
      0 < ∑ j ∈ range (k+1), (b ((i+j)%N)).increment)).card : ℤ) =
      ∑ i ∈ range N, (b i).increment := by
  have he : height N (fun i => (b i).increment) N = ∑ i ∈ range N, (b i).increment := by
    unfold height
    apply sum_congr rfl
    intro i hi
    rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
  have hg : ∀ i, Good N (fun j => (b j).increment) i ↔
      ∀ k ∈ range N, 0 < ∑ j ∈ range (k+1), (b ((i+j)%N)).increment := by
    intro i
    unfold Good
    constructor <;> intro hh k hk
    · rw [← prefix_difference N (fun j => (b j).increment) i (k+1)]
      have := hh k hk
      rw [show i+(k+1) = i+1+k by omega]
      omega
    · have hh' := hh k hk
      rw [← prefix_difference N (fun j => (b j).increment) i (k+1)] at hh'
      rw [show i+(k+1) = i+1+k by omega] at hh'
      omega
  rw [← he, ← cycle_lemma hn (fun i => (b i).increment)
    (fun i _ => (b i).increment_le_one) (he ▸ hp)]
  have hf : (range N).filter (Good N (fun j => (b j).increment)) =
      (range N).filter (fun i => ∀ k ∈ range N,
        0 < ∑ j ∈ range (k+1), (b ((i+j)%N)).increment) := by
    ext i
    simp [hg]
  rw [hf]

/-- Move a single coordinate between the selected set and its complement. -/
def toggle {α : Type*} [DecidableEq α] (a : α) (T : Finset α) : Finset α :=
  if a ∈ T then T.erase a else insert a T

theorem toggle_subset {α : Type*} [DecidableEq α] {a : α} {T J : Finset α}
    (ha : a ∈ J) (ht : T ⊆ J) : toggle a T ⊆ J := by
  unfold toggle
  split
  · exact (erase_subset _ _).trans ht
  · exact insert_subset ha ht

theorem toggle_twice {α : Type*} [DecidableEq α] (a : α) (T : Finset α) :
    toggle a (toggle a T) = T := by
  by_cases h : a ∈ T
  · simp [toggle, h, insert_erase h]
  · simp [toggle, h, erase_insert h]

def sign {α : Type*} (T : Finset α) : ℤ := (-1)^T.card

theorem toggle_sign {α : Type*} [DecidableEq α] (a : α) (T : Finset α) :
    sign T + sign (toggle a T) = 0 := by
  by_cases h : a ∈ T
  · have hc : (T.erase a).card + 1 = T.card := by
      rw [card_erase_of_mem h]
      have := card_pos.mpr ⟨a,h⟩
      omega
    unfold sign toggle
    simp only [ite_eq_left h]
    rw (occs := .pos [1]) [← hc]
    rw [pow_succ]
    ring
  · simp [sign, toggle, h, card_insert_of_notMem h, pow_succ]

/-- The signed sum over free assignments of the remaining coordinates. -/
def subsetSign {α : Type*} (J : Finset α) : ℤ :=
  ∑ T ∈ J.powerset, sign T

private theorem subsetSign_eq {α : Type*} [DecidableEq α] (J : Finset α) :
    subsetSign J = if J = ∅ then 1 else 0 := by
  by_cases h : J = ∅
  · simp [subsetSign, h, sign]
  · simp only [ite_eq_right h, subsetSign]
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr h
    apply sum_involution (fun T _ => toggle a T)
    · intro T _
      exact toggle_sign a T
    · intro T _ hs he
      have hz := toggle_sign a T
      rw [he] at hz
      omega
    · intro T ht
      exact mem_powerset.mpr (toggle_subset ha (mem_powerset.mp ht))
    · intro T _
      exact toggle_twice a T

/-- For a marked restricted coordinate a, it must lie in T; only the other
    coordinates can be toggled. Inserting a reverses the sign. -/
private theorem marked_fiber {α : Type*} [DecidableEq α] (J : Finset α) (a : α)
    (ha : a ∈ J) :
    (∑ T ∈ J.powerset.filter (fun T => a ∈ T), sign T) =
      -subsetSign (J.erase a) := by
  rw [subsetSign, ← sum_neg_distrib]
  apply sum_bij (fun T _ => T.erase a)
  · intro T ht
    rw [mem_filter, mem_powerset] at ht
    exact mem_powerset.mpr (by
      intro x hx
      rw [mem_erase] at hx ⊢
      exact ⟨hx.1, ht.1 hx.2⟩)
  · intro T ht S hs he
    have hT := (mem_filter.mp ht).2
    have hS := (mem_filter.mp hs).2
    rw [← insert_erase hT, ← insert_erase hS, he]
  · intro S hs
    have hsub := mem_powerset.mp hs
    have hn : a ∉ S := fun h => (mem_erase.mp (hsub h)).1 rfl
    refine ⟨insert a S, mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset ha (hsub.trans (erase_subset _ _))), mem_insert_self _ _⟩, erase_insert hn⟩
  · intro T ht
    have hT := (mem_filter.mp ht).2
    have hc : (T.erase a).card + 1 = T.card := by
      rw [card_erase_of_mem hT]
      have := card_pos.mpr ⟨a,hT⟩
      omega
    unfold sign
    rw (occs := .pos [1]) [← hc]
    rw [pow_succ]
    ring

/-- Outside the restricted coordinates there are U ordinary labels. Fix the
    union J of the restricted labels used in T or B. The ordinary part of B
    has size L-|J|. A mark can be any of h ordinary marks or a member of T.
    The two summands enumerate these disjoint classes with their signs. -/
def signedCount (h r U L : ℕ) : ℤ :=
  ∑ J ∈ (univ : Finset (Fin r)).powerset.filter (fun J => J.card ≤ L),
    (Nat.choose U (L-J.card) : ℤ) *
      ((h : ℤ) * subsetSign J +
        ∑ a ∈ J, ∑ T ∈ J.powerset.filter (fun T => a ∈ T), sign T)

private theorem signedCount_eq (h r U L : ℕ) :
    signedCount h r U L =
      (h : ℤ) * Nat.choose U L -
        (r : ℤ) * (if L = 0 then 0 else (Nat.choose U (L-1) : ℤ)) := by
  classical
  let S := (univ : Finset (Fin r)).powerset.filter (fun J => J.card ≤ L)
  have hm (J : Finset (Fin r)) (a : Fin r) (ha : a ∈ J) :
      (∑ T ∈ J.powerset.filter (fun T => a ∈ T), sign T) =
        if J.card = 1 then -1 else 0 := by
    rw [marked_fiber J a ha, subsetSign_eq]
    have he : J.erase a = ∅ ↔ J.card = 1 := by
      rw [← card_eq_zero, card_erase_of_mem ha]
      have := card_pos.mpr ⟨a,ha⟩
      omega
    by_cases hj : J.card = 1 <;> simp [he, hj]
  have href : ∀ J : Finset (Fin r), J ∈ S →
      (Nat.choose U (L-J.card) : ℤ) *
        ((h : ℤ) * subsetSign J +
          ∑ a ∈ J, ∑ T ∈ J.powerset.filter (fun T => a ∈ T), sign T) =
        (if J = ∅ then (h : ℤ) * Nat.choose U L else 0) -
        (if J.card = 1 then (Nat.choose U (L-1) : ℤ) else 0) := by
    intro J _
    rw [show (∑ a ∈ J, ∑ T ∈ J.powerset.filter (fun T => a ∈ T), sign T) =
        ∑ _a ∈ J, (if J.card = 1 then (-1 : ℤ) else 0) from
      sum_congr rfl (fun a ha => hm J a ha)]
    rw [sum_const, subsetSign_eq]
    by_cases he : J = ∅
    · simp [he, mul_comm]
    · by_cases hc : J.card = 1
      · simp [he, hc]
      · simp [he, hc]
  unfold signedCount
  change (∑ J ∈ S, _) = _
  rw [sum_congr rfl href, sum_sub_distrib]
  have hfirst : (∑ J ∈ S, if J = ∅ then (h : ℤ) * Nat.choose U L else 0) =
      (h : ℤ) * Nat.choose U L := by
    rw [sum_eq_single ∅]
    · simp
    · intro J _ hj
      simp [hj]
    · intro hbad
      exact (hbad (by simp [S])).elim
  rw [hfirst]
  congr 1
  by_cases hl : L = 0
  · simp only [hl]
    apply sum_eq_zero
    intro J hj
    have hc := (mem_filter.mp hj).2
    simp [hl] at hc
    simp [hc]
  · simp only [ite_eq_right hl]
    rw [← sum_filter]
    have hs : S.filter (fun J => J.card = 1) =
        (univ : Finset (Fin r)).powersetCard 1 := by
      ext J
      simp [S, mem_powersetCard]
      omega
    rw [hs, sum_const, card_powersetCard]
    simp

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

/-- A finite coordinate encoding of the signed sum. B's ordinary labels are
    disjoint from J; the restricted portion of B is J \ T. A left mark
    ranges over Fin h and a right mark ranges over T. -/
def labelledCount (h r U L : ℕ) : ℤ :=
  ∑ J ∈ (univ : Finset (Fin r)).powerset.filter (fun J => J.card ≤ L),
    ∑ _B ∈ (univ : Finset (Fin U)).powersetCard (L-J.card),
      ((∑ _a : Fin h, ∑ T ∈ J.powerset, sign T) +
        ∑ a ∈ J, ∑ T ∈ J.powerset.filter (fun T => a ∈ T), sign T)

theorem labelledCount_eq (h r U L : ℕ) :
    labelledCount h r U L = (h : ℤ) * Nat.choose U L -
      (r : ℤ) * (if L = 0 then 0 else (Nat.choose U (L-1) : ℤ)) := by
  rw [← signedCount_eq]
  unfold labelledCount signedCount
  apply sum_congr rfl
  intro J _
  simp [sum_const, card_powersetCard, subsetSign]

/-- The source uses ceil(n/2) ≤ m ≤ n, equivalently m ≤ n ≤ 2m. -/
private theorem rank_parameters (n m t j : ℕ)
    (hn : 0 < n) (_hm : m ≤ n) (h2 : n ≤ 2*m)
    (ht : t ≤ n-m) (hj : j ≤ (n-m-t)/2) :
    let M := m+1
    let K := n-m+1
    let h := t+1
    let L := K-h-2*j
    let U := 2*M+j+L-2-1
    K ≤ M ∧ j ≤ K ∧ L = n-m-t-2*j ∧
      (U : ℤ) = (n : ℤ)+m-t-j-1 := by
  dsimp
  omega

private theorem unranked_parameters (n m j : ℕ)
    (_hm : m ≤ n) (h2 : n ≤ 2*m) (hj : j ≤ (n-m)/2) :
    let M := m+1
    let K := n-m+1
    let L := K-1-2*j
    let U := 2*M+j+L-1-1
    K ≤ M ∧ j ≤ K ∧ L = n-m-2*j ∧ U = n+m-j ∧
      U-L = 2*m+j := by
  dsimp
  omega

/-- The signed-coordinate bracket in Theorem 4.1 for the nonempty case.
    The negative lower index at L=0 is represented by an explicit zero. -/
theorem ranked_bracket (n m t j : ℕ)
    (hn : 0 < n) (hm : m ≤ n) (h2 : n ≤ 2*m)
    (ht : t ≤ n-m) (hj : j ≤ (n-m-t)/2) :
    labelledCount (t+1) 2
      (2*(m+1)+j+(n-m+1-(t+1)-2*j)-2-1)
      (n-m+1-(t+1)-2*j) =
    ((t:ℤ)+1) * Nat.choose (n+m-t-j-1) (n-m-t-2*j) -
      2 * (if n-m-t-2*j = 0 then 0 else
        (Nat.choose (n+m-t-j-1) (n-m-t-2*j-1) : ℤ)) := by
  have hp := rank_parameters n m t j hn hm h2 ht hj
  dsimp at hp
  obtain ⟨_, _, hl, hu⟩ := hp
  have hu' : 2*(m+1)+j+(n-m+1-(t+1)-2*j)-2-1 = n+m-t-j-1 := by omega
  rw [labelledCount_eq, hu', hl]
  push_cast
  rfl

/-- The bracket in Corollary 4.3, with its upper-index convention. -/
theorem unranked_bracket (n m j : ℕ)
    (hm : m ≤ n) (h2 : n ≤ 2*m) (hj : j ≤ (n-m)/2) :
    labelledCount 1 1
      (2*(m+1)+j+(n-m+1-1-2*j)-1-1)
      (n-m+1-1-2*j) =
      (Nat.choose (n+m-j) (2*m+j) : ℤ) -
      Nat.choose (n+m-j) (2*m+j+1) := by
  have hp := unranked_parameters n m j hm h2 hj
  dsimp at hp
  obtain ⟨_, _, hl, hu, hcomp⟩ := hp
  have hL : n-m+1-1-2*j ≤ n+m-j := by omega
  have hcomp' : n+m-j-(n-m+1-1-2*j) = 2*m+j := by omega
  have hc := Nat.choose_symm hL
  rw [hcomp'] at hc
  have hu' : 2*(m+1)+j+(n-m+1-1-2*j)-1-1 = n+m-j := by omega
  rw [labelledCount_eq, hu', ← hc]
  simp only [Nat.cast_one, one_mul]
  by_cases hz : n-m+1-1-2*j = 0
  · have hzero : n+m-j < 2*m+j+1 := by omega
    have hz' : n-m-2*j = 0 := by omega
    simp [hz', Nat.choose_eq_zero_of_lt hzero]
  · rw [ite_eq_right hz]
    have hL' : n-m+1-1-2*j-1 ≤ n+m-j := by omega
    have he : n+m-j-(n-m+1-1-2*j-1) = 2*m+j+1 := by omega
    have hc' := Nat.choose_symm hL'
    rw [he] at hc'
    rw [hc']

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

def Vertical.used : Vertical → ℕ
  | .absent => 0
  | _ => 1

def Vertical.negative : Vertical → ℕ
  | .south _ => 1
  | _ => 0

def Vertical.slack : Vertical → ℕ
  | .south c => c
  | _ => 0

def Block.loss (b : Block) : ℕ :=
  b.x + b.y + b.vertical.slack

private theorem Block.increment_balance (b : Block) :
    b.increment = (b.vertical.used : ℤ) -
      2 * (b.vertical.negative : ℤ) - b.loss := by
  cases b with
  | mk v x y =>
    cases v <;> simp [Block.increment, Vertical.increment, Vertical.used,
      Vertical.negative, Vertical.slack, Block.loss] <;> ring

/-- K counts vertical steps, j counts negative vertical steps and L
    accounts for the two UD coordinates and all south-step slack. -/
theorem block_balance {N : ℕ} (b : Fin N → Block) :
    (∑ i, (b i).increment) =
      (↑(∑ i, (b i).vertical.used) : ℤ) -
      2 * (↑(∑ i, (b i).vertical.negative) : ℤ) -
      (↑(∑ i, (b i).loss) : ℤ) := by
  simp only [Block.increment_balance, sum_sub_distrib, Nat.cast_sum, mul_sum]

private theorem loss_budget {N K j L : ℕ} (b : Fin N → Block) (H : ℤ)
    (hK : ∑ i, (b i).vertical.used = K)
    (hj : ∑ i, (b i).vertical.negative = j)
    (hH : ∑ i, (b i).increment = H)
    (hL : (L:ℤ) = K-2*j-H) :
    (∑ i, (b i).loss) = L ∧
      ∀ i, (b i).x ≤ L ∧ (b i).y ≤ L ∧ (b i).vertical.slack ≤ L := by
  have hb := block_balance b
  rw [hK, hj, hH] at hb
  have hs : ∑ i, (b i).loss = L := by omega
  refine ⟨hs, fun i => ?_⟩
  have hi : (b i).loss ≤ ∑ k, (b k).loss :=
    single_le_sum (fun k _ => Nat.zero_le (b k).loss) (mem_univ i)
  rw [hs] at hi
  unfold Block.loss at hi
  omega

/-- Finite coordinates with tag none (absent), some none (north), and
    some (some c) (south of magnitude 1+c). -/
abbrev BlockCode (L : ℕ) :=
  Option (Option (Fin (L+1))) × Fin (L+1) × Fin (L+1)

def decode {L : ℕ} (c : BlockCode L) : Block :=
  ⟨match c.1 with
    | none => .absent
    | some none => .north
    | some (some k) => .south k.val,
    c.2.1.val, c.2.2.val⟩

def encode {L : ℕ} (b : Block) (hx : b.x ≤ L) (hy : b.y ≤ L)
    (hc : b.vertical.slack ≤ L) : BlockCode L :=
  ⟨match h : b.vertical with
    | .absent => none
    | .north => some none
    | .south c => some (some ⟨c, by rw [h, Vertical.slack] at hc; omega⟩),
    ⟨b.x, by omega⟩, ⟨b.y, by omega⟩⟩

private theorem decode_encode {L : ℕ} (b : Block) (hx : b.x ≤ L) (hy : b.y ≤ L)
    (hc : b.vertical.slack ≤ L) : decode (encode b hx hy hc) = b := by
  cases b with
  | mk v x y => cases v <;> rfl

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

variable {N K j L : ℕ}

/-- Unconstrained words with prescribed numbers of used and negative
vertical steps and prescribed total nonnegative loss. -/
def Word (N K j L : ℕ) :=
  {b : Fin N → Block // (∑ i, (b i).vertical.used) = K ∧
    (∑ i, (b i).vertical.negative) = j ∧ (∑ i, (b i).loss) = L}

theorem word_height (b : Word N K j L) :
    (∑ i, (b.val i).increment) = (K : ℤ) - 2*j - L := by
  rw [block_balance, b.property.1, b.property.2.1, b.property.2.2]

private theorem word_bound (b : Word N K j L) (i : Fin N) :
    (b.val i).x ≤ L ∧ (b.val i).y ≤ L ∧ (b.val i).vertical.slack ≤ L :=
  (loss_budget b.val _ b.property.1 b.property.2.1 (word_height b) (by ring)).2 i

noncomputable def wordCode (b : Word N K j L) : Fin N → BlockCode L :=
  fun i => encode (b.val i) (word_bound b i).1 (word_bound b i).2.1 (word_bound b i).2.2

private theorem wordCode_injective : Function.Injective (@wordCode N K j L) := by
  intro a b hab
  apply Subtype.ext
  funext i
  have e := congrArg (fun c => decode (c i)) hab
  simpa [wordCode, decode_encode] using e

noncomputable instance : Fintype (Word N K j L) :=
  Fintype.ofInjective wordCode wordCode_injective

variable [NeZero N]

def rotate (b : Word N K j L) (s : Fin N) : Word N K j L :=
  ⟨fun i => b.val (s+i), by
    refine ⟨?_, ?_, ?_⟩
    · exact (Equiv.sum_comp (Equiv.addLeft s) (fun i => (b.val i).vertical.used)).trans b.property.1
    · exact (Equiv.sum_comp (Equiv.addLeft s) (fun i => (b.val i).vertical.negative)).trans b.property.2.1
    · exact (Equiv.sum_comp (Equiv.addLeft s) (fun i => (b.val i).loss)).trans b.property.2.2⟩

private theorem rotate_zero (b : Word N K j L) : rotate b 0 = b := by
  apply Subtype.ext
  funext i
  simp [rotate]

private theorem rotate_add (b : Word N K j L) (s t : Fin N) :
    rotate (rotate b s) t = rotate b (s+t) := by
  apply Subtype.ext
  funext i
  simp [rotate, add_assoc]

def Positive (b : Word N K j L) : Prop :=
  ∀ k ∈ range N, 0 < ∑ i ∈ range (k+1), (b.val ⟨i%N, Nat.mod_lt _ (NeZero.pos N)⟩).increment

abbrev PositiveWord (N K j L : ℕ) [NeZero N] := {b : Word N K j L // Positive b}

noncomputable instance : Fintype (PositiveWord N K j L) := Fintype.ofFinite _

abbrev Starts (b : Word N K j L) := {s : Fin N // Positive (rotate b s)}

noncomputable instance (b : Word N K j L) : Fintype (Starts b) := Fintype.ofFinite _

/-- Rotating to a positive word and remembering the inverse shift works
even for words with nontrivial rotational stabilizers. -/
def rotationEquiv : (Σ b : Word N K j L, Starts b) ≃ PositiveWord N K j L × Fin N where
  toFun a := (⟨rotate a.1 a.2.val, a.2.property⟩, a.2.val)
  invFun a := ⟨rotate a.1.val (-a.2), ⟨a.2, by
    rw [rotate_add, neg_add_cancel, rotate_zero]
    exact a.1.property⟩⟩
  left_inv a := by
    rcases a with ⟨b,s,hs⟩
    have he : rotate (rotate b s) (-s) = b := by rw [rotate_add, add_neg_cancel, rotate_zero]
    apply Sigma.ext he
    apply (Subtype.heq_iff_coe_eq (fun t => by change Positive (rotate (rotate (rotate b s) (-s)) t) ↔ Positive (rotate b t); rw [he])).mpr
    rfl
  right_inv a := by
    rcases a with ⟨⟨b,hb⟩,s⟩
    simp only [rotate_add, neg_add_cancel, rotate_zero]

theorem starts_card (b : Word N K j L) (h : ℕ)
    (hh : 0 < h) (hb : (h : ℤ) = K-2*j-L) :
    Fintype.card (Starts b) = h := by
  classical
  let hn := NeZero.pos N
  let b' : ℕ → Block := fun i => b.val ⟨i%N, Nat.mod_lt _ hn⟩
  have ht : ∑ i ∈ range N, (b' i).increment = h := by
    rw [← word_height b] at hb
    rw [hb, sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    simp [b', Nat.mod_eq_of_lt (mem_range.mp hi), mem_range.mp hi]
  have hc := block_cycle hn b' (by rw [ht]; exact_mod_cast hh)
  rw [ht] at hc
  let S := (range N).filter (fun s => ∀ k ∈ range N,
      0 < ∑ i ∈ range (k+1), (b' ((s+i)%N)).increment)
  have he : Starts b ≃ S := {
    toFun := fun s => ⟨s.val.val, by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr s.val.isLt, ?_⟩
      simpa [Positive, rotate, Fin.add_def, b', Nat.add_mod_mod, Nat.mod_mod] using s.property⟩
    invFun := fun s => ⟨⟨s.val, mem_range.mp (mem_filter.mp s.property).1⟩, by
      simpa [Positive, rotate, Fin.add_def, b', Nat.add_mod_mod, Nat.mod_mod] using (mem_filter.mp s.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr he, Fintype.card_coe]
  exact_mod_cast hc

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
