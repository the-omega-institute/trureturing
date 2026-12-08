/- GID: D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Colourings of paired vertices realize sharp discrepancy in arbitrary complete hosts. -/

import D5.S3.Combinatorics.PerfectMatchings.HollomSwap.Core

/-!
Colourings of paired vertices realize sharp discrepancy in arbitrary complete hosts.

The score and swap are from Lawrence Hollom, arXiv:2410.07993v1, equation (1.2)
and Claim 2.2. Question 4.1 appears as Question 12 in the journal version,
*Electronic Journal of Combinatorics* 32(4), #P4.50, DOI 10.37236/13491.
-/

namespace D5.S3.Combinatorics.PerfectMatchings.HollomSwap

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]

def block {m : ℕ} (i : Fin m) : Sym2 (Fin m × Bool) :=
  s((i, false), (i, true))

theorem block_injective (m : ℕ) : Function.Injective (@block m) := by
  intro i j h
  simpa [block, Sym2.eq_iff] using h

def blocks (m : ℕ) : Finset (Sym2 (Fin m × Bool)) :=
  univ.map ⟨block, block_injective m⟩

private theorem mem_blocks {m : ℕ} (a b : Fin m × Bool) :
    s(a,b) ∈ blocks m ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  cases a <;> cases b <;> simp [blocks, block, eq_comm]

theorem perfect_blocks (m : ℕ) : Perfect (blocks m) := by
  constructor
  · intro e
    induction e using Sym2.inductionOn with
    | hf a b =>
      rw [mem_blocks, Sym2.mk_isDiag_iff]
      rintro h rfl
      exact h.2 rfl
  · intro v
    refine ⟨block v.1, ⟨by simp [blocks], ?_⟩, ?_⟩
    · cases v with
      | mk i side => cases side <;> simp [block]
    · intro e he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he.2
      rcases v with ⟨i, a⟩
      rcases w with ⟨j, b⟩
      obtain ⟨hij, hab⟩ := (mem_blocks _ _).mp he.1
      change i = j at hij
      change a ≠ b at hab
      subst j
      cases a <;> cases b <;> simp_all [block]

@[simp] private theorem card_blocks (m : ℕ) : (blocks m).card = m := by
  simp [blocks]

theorem mem_blocks_iff {m : ℕ} (e : Sym2 (Fin m × Bool)) :
    e ∈ blocks m ↔ ∃ i : Fin m, block i = e := by simp [blocks, eq_comm]

def colorByBlocks {m : ℕ} (l : Fin m → C)
    (g : Fin m → Bool → Fin m → Bool → C) : Sym2 (Fin m × Bool) → C :=
  Sym2.lift ⟨fun a b => if a.1 < b.1 then g a.1 a.2 b.1 b.2
    else if b.1 < a.1 then g b.1 b.2 a.1 a.2 else l a.1, by
    intro a b
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · simp [h, not_lt_of_gt h]
    · simp [h]
    · simp [h, not_lt_of_gt h]⟩

@[simp] theorem colorByBlocks_block {m : ℕ} (l : Fin m → C)
    (g : Fin m → Bool → Fin m → Bool → C) (i : Fin m) :
    colorByBlocks l g (block i) = l i := by
  simp [colorByBlocks, block, Sym2.lift_mk]

theorem colorByBlocks_of_lt {m : ℕ} (l : Fin m → C)
    (g : Fin m → Bool → Fin m → Bool → C) {i j : Fin m} (h : i < j) (a b : Bool) :
    colorByBlocks l g s((i,a),(j,b)) = g i a j b := by
  simp [colorByBlocks, Sym2.lift_mk, h]

private theorem colorByBlocks_of_gt {m : ℕ} (l : Fin m → C)
    (g : Fin m → Bool → Fin m → Bool → C) {i j : Fin m} (h : j < i) (a b : Bool) :
    colorByBlocks l g s((i,a),(j,b)) = g j b i a := by
  simp [colorByBlocks, Sym2.lift_mk, h, not_lt_of_gt h]

private theorem edges_blocks {m : ℕ}
    (c : Sym2 (Fin m × Bool) → C) (i : C) :
    edges (blocks m) c i = card (univ.filter fun j : Fin m => c (block j) = i) := by
  unfold edges blocks
  rw [filter_map, card_map]
  rfl

theorem dev_blocks {m : ℕ} (l : Fin m → C)
    (g : Fin m → Bool → Fin m → Bool → C) (n : ℕ) (i : C) :
    dev n (blocks m) (colorByBlocks l g) i =
      (card (univ.filter fun j : Fin m => l j = i) : ℤ) - n := by
  simp [dev, edges_blocks]

theorem strict_blocks {m : ℕ} (l : Fin m → C)
    (g : Fin m → Bool → Fin m → Bool → C) (n : ℕ)
    (H : ∀ i j : Fin m, i < j → ∀ a b : Bool,
      let c := colorByBlocks l g
      score n (blocks m) c <
        ∑ q : C, |dev n (blocks m) c q - (if q = l i then 1 else 0) -
          (if q = l j then 1 else 0) + (if q = g i (!a) j (!b) then 1 else 0) +
          (if q = g i a j b then 1 else 0)|) :
    Strict n (blocks m) (colorByBlocks l g) := by
  intro u v x y huv hxy hne
  rcases u with ⟨i,a⟩
  rcases v with ⟨i',a'⟩
  rcases x with ⟨j,b⟩
  rcases y with ⟨j',b'⟩
  obtain ⟨rfl, ha⟩ := (mem_blocks _ _).mp huv
  obtain ⟨rfl, hb⟩ := (mem_blocks _ _).mp hxy
  have ea : a' = !a := by cases a <;> cases a' <;> simp_all
  have eb : b' = !b := by cases b <;> cases b' <;> simp_all
  subst a'
  subst b'
  have ei : s((i,a),(i,!a)) = block i := by cases a <;> simp [block, Sym2.eq_swap]
  have ej : s((j,b),(j,!b)) = block j := by cases b <;> simp [block, Sym2.eq_swap]
  have hn : i ≠ j := by
    intro h
    subst j
    exact hne (ei.trans ej.symm)
  unfold score
  simp_rw [dev_swap (perfect_blocks m) huv hxy hne, ei, ej, colorByBlocks_block]
  rcases lt_or_gt_of_ne hn with hij | hji
  · simpa only [score, colorByBlocks_of_lt l g hij] using H i j hij a b
  · have H' := H j i hji b a
    simp only [colorByBlocks_of_gt l g hji]
    have hsum : ∀ q : C, dev n (blocks m) (colorByBlocks l g) q -
          (if q = l i then 1 else 0) - (if q = l j then 1 else 0) =
        dev n (blocks m) (colorByBlocks l g) q -
          (if q = l j then 1 else 0) - (if q = l i then 1 else 0) := by
      intro q
      ring
    simp_rw [hsum]
    exact H'

def plainLabel {k : ℕ} (zero one : Fin k) (i : Fin k) : Fin k :=
  if i = one then zero else i

theorem dev_plainLabel {k : ℕ} {zero one : Fin k} (hne : zero ≠ one) (q : Fin k) :
    (card (univ.filter fun i : Fin k => plainLabel zero one i = q) : ℤ) - 1 =
      (if q = zero then 1 else 0) - (if q = one then 1 else 0) := by
  by_cases hqz : q = zero
  · subst q
    have H : (univ.filter fun i : Fin k => plainLabel zero one i = zero) = {zero,one} := by
      ext i
      by_cases hi : i = one <;> simp [plainLabel, hi]
    simp [H, hne]
  · by_cases hqo : q = one
    · subst q
      have H : (univ.filter fun i : Fin k => plainLabel zero one i = one) = ∅ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        by_cases hi : i = one <;> simp [plainLabel, hi, hne]
      simp [H, Ne.symm hne]
    · have H : (univ.filter fun i : Fin k => plainLabel zero one i = q) = {q} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hi : i = one <;> simp [plainLabel, hi, Ne.symm hqz, Ne.symm hqo]
      simp [H, hqz, hqo]

theorem score_profile {m : ℕ} (c : Sym2 (Fin m × Bool) → C) (n : ℕ)
    {s d : C} (hne : s ≠ d)
    (hprof : ∀ i, dev n (blocks m) c i = (if i = s then 1 else 0) - (if i = d then 1 else 0)) :
    score n (blocks m) c = 2 := by
  unfold score
  simp_rw [hprof]
  have H (i : C) : |(if i = s then (1 : ℤ) else 0) - (if i = d then 1 else 0)| =
      (if i = s then 1 else 0) + (if i = d then 1 else 0) := by
    by_cases hs : i = s <;> by_cases hd : i = d <;> simp_all
  simp [H, sum_add_distrib]

theorem sum_shift_eq_zero {v : C → ℤ} (hv : ∑ q, v q = 0) (i j a b : C) :
    ∑ q : C, (v q - (if q = i then 1 else 0) - (if q = j then 1 else 0)
      + (if q = a then 1 else 0) + (if q = b then 1 else 0)) = 0 := by
  simp [sum_add_distrib, sum_sub_distrib, hv]

theorem large_coordinate_strict {f : C → ℤ} (hf : ∑ i, f i = 0) {i : C}
    (hi : 2 ≤ f i) : 2 < ∑ q, |f q| := by
  have H (z : ℤ) : |z| = 2 * max z 0 - z := by
    by_cases h : 0 ≤ z
    · rw [abs_of_nonneg h, max_eq_left h]
      omega
    · rw [abs_of_nonpos (by omega), max_eq_right (by omega)]
      omega
  simp_rw [H]
  rw [sum_sub_distrib, ← mul_sum, hf, sub_zero]
  have h := single_le_sum (s := (univ : Finset C)) (f := fun q => max (f q) 0)
    (fun q _ => le_max_right (f q) 0) (mem_univ i)
  have h' := le_max_left (f i) 0
  omega

private theorem unrestricted_positive_witness (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : Sym2 (Fin k × Bool) → Fin k,
      Strict 1 (blocks k) c ∧ score 1 (blocks k) c = 2 := by
  let s : Fin k := ⟨0, by omega⟩
  let d : Fin k := ⟨1, by omega⟩
  let t : Fin k := ⟨2, by omega⟩
  let l := plainLabel s d
  let g := fun i (_ : Bool) j (_ : Bool) => if i = s ∧ j = d then t else s
  let c := colorByBlocks l g
  have hsd : s ≠ d := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hts : t ≠ s := fun h => (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h)
  have htd : t ≠ d := fun h => (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val h)
  have hprof (q : Fin k) : dev 1 (blocks k) c q =
      (if q = s then 1 else 0) - (if q = d then 1 else 0) := by
    rw [dev_blocks]
    exact dev_plainLabel hsd q
  have hscore := score_profile c 1 hsd hprof
  refine ⟨c, strict_blocks l g 1 ?_, hscore⟩
  intro i j hij a b
  change score 1 (blocks k) c < _
  rw [hscore]
  have hz : ∑ q : Fin k, dev 1 (blocks k) c q = 0 :=
    sum_dev 1 (blocks k) c (by simp)
  by_cases h : i = s ∧ j = d
  · apply large_coordinate_strict (sum_shift_eq_zero hz _ _ _ _) (i := t)
    obtain ⟨rfl, rfl⟩ := h
    simp [g, l, plainLabel, hprof, hsd, hts, htd]
  · apply large_coordinate_strict (sum_shift_eq_zero hz _ _ _ _) (i := s)
    simp only [g, h, ↓reduceIte, hprof, hsd, l, plainLabel]
    have J : ¬(s = (if i = d then s else i) ∧ s = (if j = d then s else j)) := by
      intro ⟨hi, hj⟩
      have hi' : i = d ∨ i = s := by split_ifs at hi <;> aesop
      have hj' : j = d ∨ j = s := by split_ifs at hj <;> aesop
      have hd_gt : d > s := Nat.zero_lt_one
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact (lt_irrefl _ hij)
      · exact (not_lt_of_gt hd_gt hij)
      · exact h ⟨rfl, rfl⟩
      · exact (lt_irrefl _ hij)
    by_cases hi : s = (if i = d then s else i)
    · have hj : ¬s = (if j = d then s else j) := fun hj => J ⟨hi, hj⟩
      rw [ite_eq_left hi, ite_eq_right hj]
      norm_num
    · rw [ite_eq_right hi]
      split_ifs <;> norm_num


private theorem rainbow_dev (k : ℕ) (g : Fin k → Bool → Fin k → Bool → Fin k)
    (q : Fin k) : dev 1 (blocks k) (colorByBlocks id g) q = 0 := by
  rw [dev_blocks]
  have H : (univ.filter fun i : Fin k => id i = q) = {q} := by ext i; simp
  rw [H]
  norm_num

theorem rainbow_witness (k : ℕ) (g : Fin k → Bool → Fin k → Bool → Fin k)
    (hg : ∀ i j a b, g i (!a) j (!b) = g i a j b) :
    Strict 1 (blocks k) (colorByBlocks id g) ∧ score 1 (blocks k) (colorByBlocks id g) = 0 := by
  have hscore : score 1 (blocks k) (colorByBlocks id g) = 0 := by
    simp [score, rainbow_dev]
  refine ⟨strict_blocks id g 1 ?_, hscore⟩
  intro i j hij a b
  dsimp only [id]
  rw [hscore, hg]
  simp_rw [rainbow_dev]
  let t := g i a j b
  have H : 0 < |(0 : ℤ) - (if t = i then 1 else 0) - (if t = j then 1 else 0) +
      (if t = t then 1 else 0) + (if t = t then 1 else 0)| := by
    simp only [↓reduceIte]
    by_cases ht : t = i
    · have hu : t ≠ j := fun hu => (ne_of_lt hij) (ht.symm.trans hu)
      rw [ite_eq_left ht, ite_eq_right hu]
      norm_num
    · rw [ite_eq_right ht]
      split_ifs <;> norm_num
  have HS := single_le_sum (s := (univ : Finset (Fin k)))
    (f := fun q => |(0 : ℤ) - (if q = i then 1 else 0) - (if q = j then 1 else 0) +
      (if q = t then 1 else 0) + (if q = t then 1 else 0)|)
    (fun _ _ => abs_nonneg _) (mem_univ t)
  exact lt_of_lt_of_le H HS

/-- The exact maximum for arbitrary hosts is attained with one target edge per colour. -/
theorem unrestricted_attained (k : ℕ) :
    ∃ (c : Sym2 (Fin k × Bool) → Fin k) (M : Finset (Sym2 (Fin k × Bool))),
      Perfect M ∧ Strict 1 M c ∧ score 1 M c = if k ≤ 2 then 0 else 2 := by
  by_cases h : k ≤ 2
  · let g : Fin k → Bool → Fin k → Bool → Fin k := fun i a j b => if a = b then i else j
    have hg : ∀ i j a b, g i (!a) j (!b) = g i a j b := by
      intro i j a b
      cases a <;> cases b <;> rfl
    obtain ⟨hs, hscore⟩ := rainbow_witness k g hg
    exact ⟨colorByBlocks id g, blocks k, perfect_blocks k, hs, by simpa [h] using hscore⟩
  · obtain ⟨c, hs, hscore⟩ := unrestricted_positive_witness k (by omega)
    exact ⟨c, blocks k, perfect_blocks k, hs, by simpa [h] using hscore⟩

end D5.S3.Combinatorics.PerfectMatchings.HollomSwap
