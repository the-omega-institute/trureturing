/- GID: D5/S1/Words/HughesPeriodicMasks
   generality: G
   mirror-B: D5/B/S1/Words/HughesPeriodicMasks
   mirror-E: none(waiver:structural-word-proof)
   anchors: []
   utility: none
   digest: Actual masks and maximal exchanges in the separated periodic family. -/

import D5.S1.Words.HughesUnaryInsertion
import D5.S1.Words.Powers.WordPower
import Mathlib.Data.Fintype.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.HughesPeriodicMasks

open D5.S1.Words.HughesBlockExchange
open D5.S1.Words.HughesUnaryInsertion
open D5.S1.Words.Powers
open D5.S1.Words.Complexity.ShuffleOrders.Binary.BinaryScheduleOrder

variable {α : Type*}

local notation "U" => Side.first
local notation "V" => Side.second

/-- The middle block may contain repeated letters. -/
def period (A : α) (S : List α) : List α := [A] ++ S ++ [A]

def left (A : α) (S : List α) (h : Nat) : List α :=
  wordPower (h-1) (period A S) ++ [A] ++ S

def right (A : α) (S : List α) (j : Nat) : List α :=
  S ++ [A] ++ wordPower (j-1) (period A S)

def inserted (A : α) (S : List α) (h j : Nat) : List α :=
  left A S h ++ [A] ++ right A S j

def base (A : α) (S : List α) (k l : Nat) : List α :=
  wordPower (k+l) (period A S)

def output (A : α) (S : List α) (h j k l : Nat) : List α :=
  left A S h ++ wordPower k (period A S) ++ [A] ++
    wordPower l (period A S) ++ right A S j

/-- Five actual consecutive letter blocks, labelled in their original order. -/
def mask3 (a P b Q c : List α) : List Side :=
  List.replicate a.length U ++ List.replicate P.length V ++
    List.replicate b.length U ++ List.replicate Q.length V ++
      List.replicate c.length U

private theorem power_add (n m : Nat) (T : List α) :
    wordPower (n+m) T = wordPower n T ++ wordPower m T := by
  simp only [wordPower, List.replicate_add, List.flatten_append]

private theorem power_last (n : Nat) (T : List α) :
    wordPower (n+1) T = wordPower n T ++ T := by
  simpa using power_add n 1 T

private theorem block_valid (a P b Q c : List α) :
    ValidMask (a++b++c) (P++Q) (a++P++b++Q++c) (mask3 a P b Q c) := by
  apply (mask_projections _ _ _ _).mpr
  refine ⟨by simp [mask3], ?_, ?_⟩ <;>
    simp only [mask3, List.append_assoc] <;>
    repeat rw [projection_append _ _ _ _ _ (by simp)] <;>
    simp [projection_pure, List.append_assoc]

private theorem block_runs (a P b Q c : List α)
    (ha : a ≠ []) (hP : P ≠ []) (hb : b ≠ []) (hQ : Q ≠ []) (hc : c ≠ []) :
    rho (mask3 a P b Q c) = 3 := by
  have ha' := List.length_pos_iff.mpr ha
  have hP' := List.length_pos_iff.mpr hP
  have hb' := List.length_pos_iff.mpr hb
  have hQ' := List.length_pos_iff.mpr hQ
  have hc' := List.length_pos_iff.mpr hc
  simp [mask3, rho_starts, starts_append, starts_rep, last_rep, step,
    ha'.ne', hP'.ne', hb'.ne', hQ'.ne', hc'.ne']

/-- The cuts are ordered 1L, 1R, 2L, 2R. -/
def cut3 (a P b Q c : List α) : Fin 4 → BlockCut α
  | 0 => ⟨[], a, P, b++Q++c⟩
  | 1 => ⟨a, P, b, Q++c⟩
  | 2 => ⟨a++P, b, Q, c⟩
  | 3 => ⟨a++P++b, Q, c, []⟩

private theorem cuts_admissible (a P b Q c : List α)
    (ha : a ≠ []) (hP : P ≠ []) (hb : b ≠ []) (hQ : Q ≠ []) (hc : c ≠ [])
    (i : Fin 4) : Admissible (cut3 a P b Q c i) (mask3 a P b Q c) := by
  have ha' := List.length_pos_iff.mpr ha
  have hb' := List.length_pos_iff.mpr hb
  have hc' := List.length_pos_iff.mpr hc
  fin_cases i
  · apply (admissible_endpoints _ _).mpr
    refine ⟨ha,hP, ⟨[],List.replicate a.length U,List.replicate P.length V,
      List.replicate b.length U ++ List.replicate Q.length V ++ List.replicate c.length U⟩,
      ?_, ?_, Or.inl ?_⟩ <;>
      simp [Fits, oldMask, mask3, cut3, ha'.ne',hb'.ne',hc'.ne', List.append_assoc]
  · apply (admissible_endpoints _ _).mpr
    refine ⟨hP,hb, ⟨List.replicate a.length U,List.replicate P.length V,
      List.replicate b.length U,List.replicate Q.length V ++ List.replicate c.length U⟩,
      ?_, ?_, Or.inr ?_⟩ <;>
      simp [Fits, oldMask, mask3, cut3, ha'.ne',hb'.ne',hc'.ne',
        (List.length_pos_iff.mpr hQ).ne', List.append_assoc]
  · apply (admissible_endpoints _ _).mpr
    refine ⟨hb,hQ, ⟨List.replicate a.length U ++ List.replicate P.length V,
      List.replicate b.length U,List.replicate Q.length V,List.replicate c.length U⟩,
      ?_, ?_, Or.inl ?_⟩ <;>
      simp [Fits, oldMask, mask3, cut3, ha'.ne',hb'.ne',hc'.ne',
        (List.length_pos_iff.mpr hP).ne', List.append_assoc]
  · apply (admissible_endpoints _ _).mpr
    refine ⟨hQ,hc, ⟨List.replicate a.length U ++ List.replicate P.length V ++
      List.replicate b.length U,List.replicate Q.length V,List.replicate c.length U,[]⟩,
      ?_, ?_, Or.inr ?_⟩ <;>
      simp [Fits, oldMask, mask3, cut3, ha'.ne',hb'.ne',hc'.ne', List.append_assoc]

private theorem degree_positive (u v w : List α) (hu : u ≠ []) :
    ((1 : Nat) : WithTop Nat) ≤ degree u v w := by
  apply (le_minRuns _ _).mpr
  intro M hM
  have hcount : 0 < M.count U := by
    have := hM.1.1
    have := List.length_pos_iff.mpr hu
    omega
  exact_mod_cast (show 1 ≤ rho M by have := rho_positive M hcount; omega)

private theorem concat_degree (u v : List α) (hu : u ≠ []) :
    degree u v (u++v) = ((1 : Nat) : WithTop Nat) ∧ degree u v (v++u) = ((1 : Nat) : WithTop Nat) := by
  have hr : 0 < u.length := List.length_pos_iff.mpr hu
  constructor
  · apply le_antisymm
    · have hm : ValidMask u v (u++v)
          (List.replicate u.length U ++ List.replicate v.length V) := by
        apply (mask_projections _ _ _ _).mpr
        refine ⟨by simp, ?_, ?_⟩ <;>
          rw [projection_append _ _ _ _ _ (by simp)] <;> simp [projection_pure]
      have h := minRuns_le _ _ hm
      simpa [degree, rho_starts, starts_append, starts_rep, last_rep, hr.ne', step] using h
    · exact degree_positive u v _ hu
  · apply le_antisymm
    · have hm : ValidMask u v (v++u)
          (List.replicate v.length V ++ List.replicate u.length U) := by
        apply (mask_projections _ _ _ _).mpr
        refine ⟨by simp, ?_, ?_⟩ <;>
          rw [projection_append _ _ _ _ _ (by simp)] <;> simp [projection_pure]
      have h := minRuns_le _ _ hm
      simpa [degree, rho_starts, starts_append, starts_rep, last_rep, hr.ne', step] using h
    · exact degree_positive u v _ hu

/-- The two source identities used by every displayed periodic exchange. -/
theorem source_identities (A : α) (S : List α) (h j : Nat) (hh : 0 < h) (hj : 0 < j) :
    left A S h ++ [A] = wordPower h (period A S) ∧
    [A] ++ right A S j = wordPower j (period A S) := by
  constructor
  · rw [show h = (h-1)+1 by omega, power_last]
    simp [left, period, List.append_assoc]
  · rw [show j = (j-1)+1 by omega, wordPower_succ]
    simp [right, period, List.append_assoc]

/-- M is an actual three-run mask and all four cuts are maximal exchanges.
The block S need not be primitive, injectively lettered, or A-free here. -/
theorem original_masks (A : α) (S : List α) (h j k l : Nat)
    (hh : 0 < h) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    let a := left A S h
    let P := wordPower k (period A S)
    let Q := wordPower l (period A S)
    let c := right A S j
    ValidMask (inserted A S h j) (base A S k l) (output A S h j k l)
      (mask3 a P [A] Q c) ∧
    rho (mask3 a P [A] Q c) = 3 ∧
    ∀ i : Fin 4, original (cut3 a P [A] Q c i) = output A S h j k l ∧
      Admissible (cut3 a P [A] Q c i) (mask3 a P [A] Q c) ∧
      successor (cut3 a P [A] Q c i) =
        (if i.val < 2 then base A S k l ++ inserted A S h j
         else inserted A S h j ++ base A S k l) ∧
      degree (inserted A S h j) (base A S k l)
        (successor (cut3 a P [A] Q c i)) = ((1 : Nat) : WithTop Nat) := by
  dsimp only
  have ha : left A S h ≠ [] := by simp [left]
  have hc : right A S j ≠ [] := by simp [right]
  have hP : wordPower k (period A S) ≠ [] := by
    have he := Nat.mul_pos hk (show 0 < (period A S).length by simp [period])
    rw [← length_wordPower] at he
    exact List.ne_nil_of_length_pos he
  have hQ : wordPower l (period A S) ≠ [] := by
    have he := Nat.mul_pos hl (show 0 < (period A S).length by simp [period])
    rw [← length_wordPower] at he
    exact List.ne_nil_of_length_pos he
  have hu : inserted A S h j ≠ [] := by simp [inserted,ha]
  obtain ⟨hab,hbc⟩ := source_identities A S h j hh hj
  have hv : base A S k l = wordPower k (period A S) ++ wordPower l (period A S) :=
    power_add k l _
  have hleft : inserted A S h j = wordPower h (period A S) ++ right A S j := by
    simpa only [inserted, List.append_assoc] using congrArg (· ++ right A S j) hab
  have hright : inserted A S h j = left A S h ++ wordPower j (period A S) := by
    simpa only [inserted, List.append_assoc] using congrArg (left A S h ++ ·) hbc
  have hsucc (i : Fin 4) :
      successor (cut3 (left A S h) (wordPower k (period A S)) [A]
        (wordPower l (period A S)) (right A S j) i) =
        (if i.val < 2 then base A S k l ++ inserted A S h j
         else inserted A S h j ++ base A S k l) := by
    fin_cases i
    · simp only [cut3, successor, List.nil_append, Fin.reduceFinMk, Nat.reduceLT,
        ↓reduceIte, base]
      rw [show wordPower k (period A S) ++ left A S h ++
          ([A] ++ wordPower l (period A S) ++ right A S j) =
          (wordPower k (period A S) ++ (left A S h ++ [A]) ++
            wordPower l (period A S)) ++ right A S j by simp [List.append_assoc], hab, hleft]
      simp only [← List.append_assoc, ← power_add]
      congr 1; omega
    · simp only [cut3, successor, Fin.reduceFinMk, Nat.reduceLT, ↓reduceIte, base]
      rw [show left A S h ++ [A] ++ wordPower k (period A S) ++
          (wordPower l (period A S) ++ right A S j) =
          ((left A S h ++ [A]) ++ wordPower k (period A S) ++
            wordPower l (period A S)) ++ right A S j by simp [List.append_assoc], hab, hleft]
      simp only [← List.append_assoc, ← power_add]
      congr 1; omega
    · simp only [cut3, successor, Fin.reduceFinMk, Nat.reduceLT, ↓reduceIte, base]
      rw [show (left A S h ++ wordPower k (period A S)) ++ wordPower l (period A S) ++
          [A] ++ right A S j = left A S h ++ (wordPower k (period A S) ++
            wordPower l (period A S) ++ ([A] ++ right A S j)) by simp [List.append_assoc], hbc, hright]
      simp only [List.append_assoc]
      congr 1
      simp only [← List.append_assoc, ← power_add]
      congr 1; omega
    · simp only [cut3, successor, List.append_nil, Fin.reduceFinMk, Nat.reduceLT,
        ↓reduceIte, base]
      rw [show (left A S h ++ wordPower k (period A S) ++ [A]) ++ right A S j ++
          wordPower l (period A S) = left A S h ++ (wordPower k (period A S) ++
            ([A] ++ right A S j) ++ wordPower l (period A S)) by simp [List.append_assoc], hbc, hright]
      simp only [List.append_assoc]
      congr 1
      simp only [← List.append_assoc, ← power_add]
      congr 1; omega
  refine ⟨?_,block_runs _ _ _ _ _ ha hP (by simp) hQ hc,?_⟩
  · simpa [inserted,output,hv] using block_valid
      (left A S h) (wordPower k (period A S)) [A]
      (wordPower l (period A S)) (right A S j)
  · intro i
    refine ⟨?_,cuts_admissible _ _ _ _ _ ha hP (by simp) hQ hc i,hsucc i,?_⟩
    · fin_cases i <;> simp [cut3,original,output,List.append_assoc]
    · rw [hsucc]
      split_ifs
      · exact (concat_degree (inserted A S h j) (base A S k l) hu).2
      · exact (concat_degree (inserted A S h j) (base A S k l) hu).1


/-- The specified shifted 1L output, with its actual ordered sources. -/
def repaired (A : α) (S : List α) (h j k l : Nat) : List α :=
  wordPower (k-1) (period A S) ++ [A] ++ S ++ wordPower h (period A S) ++
    [A] ++ wordPower l (period A S) ++ S ++ [A] ++
      wordPower (j-1) (period A S)

private theorem power_read (A B : α) (m n : Nat) :
    (wordPower m [A,B,A])[n]? =
      if n < 3*m then some (if n%3=1 then B else A) else none := by
  by_cases hn : n < 3*m
  · rw [if_pos hn, wordPower_getElem? m [A,B,A] n (by simpa [Nat.mul_comm] using hn)]
    have hm : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases hm with hm | hm | hm <;> simp [hm]
  · rw [if_neg hn, List.getElem?_eq_none (by simp [length_wordPower]; omega)]

private theorem power_B (A B : α) (hab : A ≠ B) (m n : Nat) :
    (wordPower m [A,B,A])[n]? = some B ↔ n < 3*m ∧ n%3=1 := by
  rw [power_read]
  split_ifs <;> simp_all

private theorem front_pair_B (A B : α) (hab : A ≠ B) (n : Nat) :
    [A,B][n]? = some B ↔ n=1 := by
  cases n with
  | zero => simp [hab]
  | succ n => cases n <;> simp

private theorem back_pair_B (A B : α) (hab : A ≠ B) (n : Nat) :
    [B,A][n]? = some B ↔ n=0 := by
  cases n with
  | zero => simp
  | succ n => cases n <;> simp [hab]

private theorem singleton_not_B (A B : α) (hab : A ≠ B) (n : Nat) :
    [A][n]? ≠ some B := by
  cases n <;> simp [hab]

/-- This describes every B position, rather than selected occurrences. -/
private theorem repaired_B (A B : α) (hab : A ≠ B) (h j k l n : Nat)
    (hh : 0 < h) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    (repaired A [B] h j k l)[n]? = some B ↔
      (n < 3*k-1 ∧ n%3=1) ∨
      (3*k-1 ≤ n ∧ n < 3*(k+h)-1 ∧ n%3=0) ∨
      (3*(k+h) ≤ n ∧ n < 3*(k+h+l) ∧ n%3=1) ∨
      (3*(k+h+l) ≤ n ∧ n < 3*(h+j+k+l)-1 ∧ n%3=0) := by
  have he : repaired A [B] h j k l =
      wordPower (k-1) [A,B,A] ++ [A,B] ++ wordPower h [A,B,A] ++
        [A] ++ wordPower l [A,B,A] ++ [B,A] ++ wordPower (j-1) [A,B,A] := by
    simp [repaired,period,List.append_assoc]
  rw [he]
  simp only [List.getElem?_append, length_wordPower, List.length_cons, List.length_nil]
  split_ifs <;>
    simp only [power_B A B hab, front_pair_B A B hab, back_pair_B A B hab,
      singleton_not_B A B hab, false_iff] <;> omega

/-- The only pairs of B positions at distance two are the two short gaps. -/
private theorem short_gap_positions (A B : α) (hab : A ≠ B) (h j k l n : Nat)
    (hh : 0 < h) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hn : (repaired A [B] h j k l)[n]? = some B)
    (hn' : (repaired A [B] h j k l)[n+2]? = some B) :
    n = 3*k-2 ∨ n = 3*(k+h+l)-2 := by
  have h₁ := (repaired_B A B hab h j k l n hh hj hk hl).mp hn
  have h₂ := (repaired_B A B hab h j k l (n+2) hh hj hk hl).mp hn'
  rcases h₁ with h₁ | h₁ | h₁ | h₁ <;>
    rcases h₂ with h₂ | h₂ | h₂ | h₂ <;> omega

private theorem inserted_length (A B : α) (h j : Nat) (hh : 0 < h) (hj : 0 < j) :
    (inserted A [B] h j).length = 3*(h+j)-1 := by
  simp [inserted,left,right,period,length_wordPower]; omega

private theorem inserted_B (A B : α) (hab : A ≠ B) (h j n : Nat)
    (hh : 0 < h) (hj : 0 < j) :
    (inserted A [B] h j)[n]? = some B ↔
      (n < 3*h ∧ n%3=1) ∨
      (3*h ≤ n ∧ n < 3*(h+j)-1 ∧ n%3=0) := by
  have he : inserted A [B] h j =
      wordPower h [A,B,A] ++ [B,A] ++ wordPower (j-1) [A,B,A] := by
    have ha := (source_identities A [B] h j hh hj).1
    simpa [inserted,right,period,List.append_assoc] using
      congrArg (· ++ right A [B] j) ha
  rw [he]
  simp only [List.getElem?_append, length_wordPower, List.length_cons, List.length_nil]
  split_ifs <;> simp only [power_B A B hab, back_pair_B A B hab] <;> omega

private theorem repaired_triple (A B : α) (h j k l : Nat)
    (hh : 0 < h) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    (repaired A [B] h j k l)[3*(k+h)-2]? = some A ∧
    (repaired A [B] h j k l)[3*(k+h)]? = some A := by
  have he : repaired A [B] h j k l =
      wordPower (k-1) [A,B,A] ++ [A,B] ++ wordPower h [A,B,A] ++
        [A] ++ wordPower l [A,B,A] ++ [B,A] ++ wordPower (j-1) [A,B,A] := by
    simp [repaired,period,List.append_assoc]
  rw [he]
  simp only [List.getElem?_append, length_wordPower, List.length_cons, List.length_nil]
  constructor <;> split_ifs <;> simp_all only [power_read] <;>
    split_ifs <;> simp_all <;> omega

private theorem read_inside (X u Y : List α) (t : Nat) (ht : t < u.length) :
    (X++u++Y)[X.length+t]? = u[t]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left ht]

private theorem read_after_deletion (X u Y : List α) (t : Nat)
    (ht : X.length+u.length ≤ t) :
    (X++u++Y)[t]? = (X++Y)[t-u.length]? := by
  rw [List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  congr 1; omega

/-- No contiguous occurrence of the entire inserted word can be deleted to
leave the base. The proof includes all endpoint and parameter cases. -/
theorem no_contiguous_deletion (A B : α) (hab : A ≠ B) (h j k l : Nat)
    (hh : 0 < h) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    ¬ ∃ X Y : List α,
      repaired A [B] h j k l = X ++ inserted A [B] h j ++ Y ∧
      base A [B] k l = X ++ Y := by
  rintro ⟨X,Y,hz,hv⟩
  have hu := inserted_length A B h j hh hj
  have hB₁ : (inserted A [B] h j)[3*h-2]? = some B :=
    (inserted_B A B hab h j (3*h-2) hh hj).mpr (Or.inl (by omega))
  have hB₂ : (inserted A [B] h j)[3*h]? = some B :=
    (inserted_B A B hab h j (3*h) hh hj).mpr (Or.inr (by omega))
  have hpos₁ : (repaired A [B] h j k l)[X.length+(3*h-2)]? = some B := by
    rw [hz,read_inside X _ Y _ (by omega)]; exact hB₁
  have hpos₂ : (repaired A [B] h j k l)[X.length+(3*h-2)+2]? = some B := by
    rw [show X.length+(3*h-2)+2 = X.length+3*h by omega,
      hz,read_inside X _ Y _ (by omega)]; exact hB₂
  have hshort := short_gap_positions A B hab h j k l _ hh hj hk hl hpos₁ hpos₂
  have htriple := repaired_triple A B h j k l hh hj hk hl
  rcases hshort with hshort | hshort
  · have hi : X.length+3*h=3*k := by omega
    by_cases hjh : h<j
    · let t := 3*(k+h)-X.length
      have ht : t < (inserted A [B] h j).length := by dsimp [t]; omega
      have hb : (inserted A [B] h j)[t]? = some B :=
        (inserted_B A B hab h j t hh hj).mpr (Or.inr (by dsimp [t]; omega))
      have he := read_inside X (inserted A [B] h j) Y t ht
      rw [← hz, show X.length+t=3*(k+h) by dsimp [t]; omega, htriple.2, hb] at he
      exact hab (Option.some.inj he)
    · have he := read_after_deletion X (inserted A [B] h j) Y (3*(k+h)) (by omega)
      rw [← hz, ← hv, htriple.2] at he
      have hb : (base A [B] k l)[3*(k+h)-(inserted A [B] h j).length]? = some B := by
        apply (power_B A B hab (k+l) _).mpr
        omega
      rw [hb] at he
      exact hab (Option.some.inj he)
  · have hi : X.length=3*(k+l) := by omega
    by_cases hlh : l<h
    · let t := 3*(k+h)-2-X.length
      have ht : t < (inserted A [B] h j).length := by dsimp [t]; omega
      have hb : (inserted A [B] h j)[t]? = some B :=
        (inserted_B A B hab h j t hh hj).mpr (Or.inl (by dsimp [t]; omega))
      have he := read_inside X (inserted A [B] h j) Y t ht
      rw [← hz, show X.length+t=3*(k+h)-2 by dsimp [t]; omega, htriple.1, hb] at he
      exact hab (Option.some.inj he)
    · have ht : 3*(k+h)-2 < X.length := by omega
      have he : (repaired A [B] h j k l)[3*(k+h)-2]? =
          (base A [B] k l)[3*(k+h)-2]? := by
        rw [hz,hv,List.getElem?_append_left ht,List.getElem?_append_left ht]
      rw [htriple.1] at he
      have hb : (base A [B] k l)[3*(k+h)-2]? = some B := by
        apply (power_B A B hab (k+l) _).mpr
        omega
      rw [hb] at he
      exact hab (Option.some.inj he)

end D5.S1.Words.HughesPeriodicMasks
