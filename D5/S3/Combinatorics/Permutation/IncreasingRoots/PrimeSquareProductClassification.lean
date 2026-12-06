/- GID: D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimeSquareProductClassification
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/IncreasingRoots/PrimeSquareProductClassification
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Realizes every proper-divisor upset at a product of two distinct prime squares. -/

import D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
import D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimeSquareProductClassification

open ExactClassification (ProperDivisorUpset Shape shapePermutation shape_profile proper_mem
  realize_principal)
open D5.S3.Combinatorics.SetFamily.UniformPartition (HasUniformPartition)
open Finset
open scoped BigOperators

private def firstPosition {L : ℕ} (hL : 2 ≤ L) : Fin L := ⟨0, by omega⟩

private def secondPosition {L : ℕ} (hL : 2 ≤ L) : Fin L := ⟨1, by omega⟩

private def singleInversionSkewProduct (r L : ℕ) (hL : 2 ≤ L) : Equiv.Perm (Fin (r * L)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr Fin.revPerm (Equiv.swap (firstPosition hL) (secondPosition hL))).trans
      finProdFinEquiv)

private theorem skew_apply {r L : ℕ} (hL : 2 ≤ L) (b : Fin r) (j : Fin L) :
    singleInversionSkewProduct r L hL (finProdFinEquiv (b, j)) =
      finProdFinEquiv (b.rev, Equiv.swap (firstPosition hL) (secondPosition hL) j) := by
  simp [singleInversionSkewProduct]

private theorem block_rank_lt {r L : ℕ} {b c : Fin r} (hbc : b < c) (i j : Fin L) :
    finProdFinEquiv (b, i) < finProdFinEquiv (c, j) := by
  change i.val + L * b.val < j.val + L * c.val
  rw [Nat.add_comm i.val, Nat.mul_comm L c.val]
  exact (Nat.mul_add_lt_mul_of_lt_of_lt hbc i.isLt).trans_le (Nat.le_add_left _ _)

private theorem same_block_rank_lt {r L : ℕ} (b : Fin r) (i j : Fin L) :
    finProdFinEquiv (b, i) < finProdFinEquiv (b, j) ↔ i < j := by
  change i.val + L * b.val < j.val + L * b.val ↔ i.val < j.val
  omega

private theorem swap_increases {L : ℕ} (hL : 2 ≤ L) {i j : Fin L} (hij : i < j)
    (hpair : ¬ (i = firstPosition hL ∧ j = secondPosition hL)) :
    Equiv.swap (firstPosition hL) (secondPosition hL) i <
      Equiv.swap (firstPosition hL) (secondPosition hL) j := by
  have hval : i.val < j.val := hij
  have hj0 : j ≠ firstPosition hL := by
    intro h
    rw [h] at hval
    change i.val < 0 at hval
    omega
  have hj1 : j ≠ secondPosition hL := by
    intro h
    apply hpair
    refine ⟨Fin.ext ?_, h⟩
    rw [h] at hval
    change i.val < 1 at hval
    change i.val = 0
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
  by_cases hi0 : i = firstPosition hL
  · rw [hi0, Equiv.swap_apply_left]
    have hj0' : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
    have hj1' : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
    change 1 < j.val
    omega
  by_cases hi1 : i = secondPosition hL
  · rw [hi1, Equiv.swap_apply_right]
    change 0 < j.val
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  exact hij

private theorem quotient_pos {n k : ℕ} (hn : 0 < n) (hk : k ∣ n) : 0 < n / k := by
  have h := Nat.mul_div_cancel' hk
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz, Nat.mul_zero] at h
  exact hn.ne' h.symm

private theorem increasingRoot_singleInversionSkewProduct_iff
    {r L k : ℕ} (hr : 0 < r) (hL : 2 ≤ L) :
    IncreasingRoot (singleInversionSkewProduct r L hL) k ↔
      0 < k ∧ k ∣ r * L ∧ (r * L) / k ∣ L ∧ (r * L) / k < L := by
  classical
  let π := singleInversionSkewProduct r L hL
  let e : Fin r × Fin L ≃ Fin (r * L) := finProdFinEquiv
  let d := r * L / k
  change (0 < k ∧ k ∣ r * L ∧
    HasUniformPartition (fun (u : Finset (Fin (r * L))) => StrictMonoOn π (u : Set _))
      univ k d) ↔
    0 < k ∧ k ∣ r * L ∧ d ∣ L ∧ d < L
  have hlength (hk : k ∣ r * L) : k * d = r * L := Nat.mul_div_cancel' hk
  have hd (hk : k ∣ r * L) : 0 < d := quotient_pos (Nat.mul_pos hr (by omega)) hk
  have crosses {b c : Fin r} (hbc : b < c) (i j : Fin L) :
      π (e (c, j)) < π (e (b, i)) := by
    change singleInversionSkewProduct r L hL (finProdFinEquiv (c, j)) <
      singleInversionSkewProduct r L hL (finProdFinEquiv (b, i))
    rw [skew_apply, skew_apply]
    exact block_rank_lt (Fin.rev_lt_rev.mpr hbc) _ _
  constructor
  · rintro ⟨hk, hkn, P, _, hP⟩
    have oneBlock {u : Finset (Fin (r * L))} (hu : u ∈ P.parts)
        {x y : Fin (r * L)} (hx : x ∈ u) (hy : y ∈ u) :
        (e.symm x).1 = (e.symm y).1 := by
      rcases hx' : e.symm x with ⟨b, i⟩
      rcases hy' : e.symm y with ⟨c, j⟩
      have ex : e (b, i) = x := hx' ▸ e.apply_symm_apply x
      have ey : e (c, j) = y := hy' ▸ e.apply_symm_apply y
      rcases lt_trichotomy b c with h | h | h
      · have hxy : x < y := by
          rw [← ex, ← ey]
          exact block_rank_lt h i j
        have hinv := crosses h i j
        rw [ex, ey] at hinv
        exact (not_lt_of_ge ((hP u hu).1 hx hy hxy).le hinv).elim
      · exact h
      · have hyx : y < x := by
          rw [← ex, ← ey]
          exact block_rank_lt h j i
        have hinv := crosses h j i
        rw [ey, ex] at hinv
        exact (not_lt_of_ge ((hP u hu).1 hy hx hyx).le hinv).elim
    let b : Fin r := ⟨0, hr⟩
    let emb : Fin L ↪ Fin (r * L) :=
      ⟨fun j => e (b, j), fun _ _ h => congrArg Prod.snd (e.injective h)⟩
    let B : Finset (Fin (r * L)) := univ.map emb
    have memB (x : Fin (r * L)) : x ∈ B ↔ (e.symm x).1 = b := by
      constructor
      · intro hx
        obtain ⟨j, _, rfl⟩ := mem_map.mp hx
        change (e.symm (e (b, j))).1 = b
        rw [e.symm_apply_apply]
      · intro hx
        apply mem_map.mpr
        refine ⟨(e.symm x).2, mem_univ _, ?_⟩
        change e (b, (e.symm x).2) = x
        rw [← hx]
        exact e.apply_symm_apply x
    let hB : B ≤ (univ : Finset (Fin (r * L))) := subset_univ B
    let Q := P.restrict hB
    have whole {u : Finset (Fin (r * L))} (hu : u ∈ P.parts)
        {x : Fin (r * L)} (hx : x ∈ u) (hxB : x ∈ B) : u ⊆ B := by
      intro y hy
      exact (memB y).mpr ((oneBlock hu hy hx).trans ((memB x).mp hxB))
    have sizeQ (u : Finset (Fin (r * L))) (hu : u ∈ Q.parts) : u.card = d := by
      change u ∈ (P.restrict hB).parts at hu
      rw [Finpartition.parts_restrict] at hu
      obtain ⟨hne, hu⟩ := mem_erase.mp hu
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨hxv, hxB⟩ := mem_inter.mp hx
      rw [inf_eq_left.mpr (whole hv hxv hxB)]
      exact (hP v hv).2
    have tally : Q.parts.card * d = L := by
      rw [← sum_const_nat sizeQ, Q.sum_card_parts]
      simp [B]
    let x := e (b, firstPosition hL)
    let y := e (b, secondPosition hL)
    have partQ (z : Fin (r * L)) (hz : z ∈ B) : P.part z ∈ Q.parts := by
      have hm := P.part_mem.mpr (mem_univ z)
      have hself := P.mem_part_self.mpr (mem_univ z)
      change P.part z ∈ (P.restrict hB).parts
      rw [Finpartition.parts_restrict]
      exact mem_erase.mpr ⟨(P.nonempty_of_mem_parts hm).ne_empty,
        mem_image.mpr ⟨P.part z, hm, inf_eq_left.mpr (whole hm hself hz)⟩⟩
    have distinct : P.part x ≠ P.part y := by
      intro h
      have hx := P.mem_part_self.mpr (mem_univ x)
      have hy := P.mem_part_self.mpr (mem_univ y)
      rw [← h] at hy
      have hxy : x < y := (same_block_rank_lt b _ _).mpr (show 0 < 1 by decide)
      have hinv : π y < π x := by
        change singleInversionSkewProduct r L hL (finProdFinEquiv (b, secondPosition hL)) <
          singleInversionSkewProduct r L hL (finProdFinEquiv (b, firstPosition hL))
        rw [skew_apply, skew_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact (same_block_rank_lt b.rev _ _).mpr (show 0 < 1 by decide)
      exact (not_lt_of_ge ((hP _ (P.part_mem.mpr (mem_univ x))).1 hx hy hxy).le hinv)
    have cardQ : 1 < Q.parts.card := Finset.one_lt_card.mpr
      ⟨P.part x, partQ x (mem_map.mpr ⟨firstPosition hL, mem_univ _, rfl⟩),
        P.part y, partQ y (mem_map.mpr ⟨secondPosition hL, mem_univ _, rfl⟩), distinct⟩
    refine ⟨hk, hkn, ⟨Q.parts.card, by simpa [Nat.mul_comm] using tally.symm⟩, ?_⟩
    calc
      d = 1 * d := (Nat.one_mul d).symm
      _ < Q.parts.card * d := Nat.mul_lt_mul_of_pos_right cardQ (hd hkn)
      _ = L := tally
  · rintro ⟨hk, hkn, ⟨s, hds⟩, hdL⟩
    have hs : 1 < s := by
      by_contra! h
      have hle := Nat.mul_le_mul_left d h
      rw [← hds, Nat.mul_one] at hle
      omega
    let f : Fin L ≃ Fin d × Fin s := (finCongr hds).trans finProdFinEquiv.symm
    let label (x : Fin (r * L)) : Fin r × Fin s := ((e.symm x).1, (f (e.symm x).2).2)
    let se := Setoid.ker label
    let _ : DecidableRel se.r := fun i j => inferInstanceAs (Decidable (label i = label j))
    let P := Finpartition.ofSetoid se
    have hP (u : Finset (Fin (r * L))) (hu : u ∈ P.parts) :
        StrictMonoOn π (u : Set (Fin (r * L))) ∧ u.card = d := by
      change u ∈ univ.image (fun a => univ.filter (fun t => label a = label t)) at hu
      obtain ⟨x, _, rfl⟩ := mem_image.mp hu
      constructor
      · intro i hi j hj hij
        have heq : label i = label j := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
        have hblock := congrArg Prod.fst heq
        let b := (e.symm i).1
        let a := (e.symm i).2
        let c := (e.symm j).2
        have ei : e (b, a) = i := e.apply_symm_apply i
        have ej : e (b, c) = j := by
          change (e.symm i).1 = (e.symm j).1 at hblock
          change e ((e.symm i).1, (e.symm j).2) = j
          rw [hblock]
          exact e.apply_symm_apply j
        have hac : a < c := by
          apply (same_block_rank_lt b a c).mp
          show e (b, a) < e (b, c)
          rwa [ei, ej]
        have hres := congrArg (fun v : Fin r × Fin s => v.2.val) heq
        change a.val % s = c.val % s at hres
        have hpair : ¬ (a = firstPosition hL ∧ c = secondPosition hL) := by
          rintro ⟨ha, hc⟩
          rw [ha, hc] at hres
          change 0 % s = 1 % s at hres
          rw [Nat.mod_eq_of_lt (show 0 < s by omega), Nat.mod_eq_of_lt hs] at hres
          omega
        rw [← ei, ← ej]
        change singleInversionSkewProduct r L hL (finProdFinEquiv (b, a)) <
          singleInversionSkewProduct r L hL (finProdFinEquiv (b, c))
        rw [skew_apply, skew_apply]
        exact (same_block_rank_lt b.rev _ _).mpr (swap_increases hL hac hpair)
      · let emb : Fin d ↪ Fin (r * L) :=
          ⟨fun a => e ((label x).1, f.symm (a, (label x).2)),
            fun _ _ h => congrArg Prod.fst (f.symm.injective (congrArg Prod.snd (e.injective h)))⟩
        have hemb (a : Fin d) : label (emb a) = label x := by
          change ((e.symm (e ((label x).1, f.symm (a, (label x).2)))).1,
            (f (e.symm (e ((label x).1, f.symm (a, (label x).2)))).2).2) = label x
          rw [e.symm_apply_apply, f.apply_symm_apply]
        have hf : univ.filter (fun j => label x = label j) = univ.map emb := by
          ext j
          constructor
          · intro hj
            have he := (mem_filter.mp hj).2
            refine mem_map.mpr ⟨(f (e.symm j).2).1, mem_univ _, ?_⟩
            change e ((label x).1, f.symm ((f (e.symm j).2).1, (label x).2)) = j
            rw [he]
            change e ((e.symm j).1, f.symm (f (e.symm j).2)) = j
            rw [f.symm_apply_apply]
            exact e.apply_symm_apply j
          · intro hj
            obtain ⟨a, _, rfl⟩ := mem_map.mp hj
            exact mem_filter.mpr ⟨mem_univ _, (hemb a).symm⟩
        rw [hf, card_map, card_univ, Fintype.card_fin]
    have tally : P.parts.card * d = r * L := by
      rw [← sum_const_nat fun u hu => (hP u hu).2, P.sum_card_parts]
      simp
    exact ⟨hk, hkn, P, Nat.eq_of_mul_eq_mul_right (hd hkn) (tally.trans (hlength hkn).symm), hP⟩

private abbrev Proper (n d : ℕ) : Prop := 1 < d ∧ d < n ∧ d ∣ n

private theorem proper_complement {n k : ℕ} (hk : Proper n k) : Proper n (n / k) := by
  have hn : 0 < n := by omega
  have hd := quotient_pos hn hk.2.2
  have ht := Nat.mul_div_cancel' hk.2.2
  refine ⟨?_, ?_, ⟨k, by simpa only [Nat.mul_comm] using ht.symm⟩⟩
  · by_contra! h
    have hle := Nat.mul_le_mul_left k h
    rw [ht, Nat.mul_one] at hle
    omega
  · have hlt := Nat.mul_lt_mul_of_pos_right hk.1 hd
    simpa only [Nat.one_mul, ht] using hlt

private theorem complement_complement {n k : ℕ} (hk : Proper n k) : n / (n / k) = k := by
  calc
    n / (n / k) = (k * (n / k)) / (n / k) :=
      congrArg (fun x => x / (n / k)) (Nat.mul_div_cancel' hk.2.2).symm
    _ = k := Nat.mul_div_cancel _ (quotient_pos (by omega) hk.2.2)

-- The seven points in order are p, p², q, pq, p²q, q², pq².
private def pExp : Fin 7 → ℕ := ![1, 2, 0, 1, 2, 0, 1]
private def qExp : Fin 7 → ℕ := ![0, 0, 1, 1, 1, 2, 2]

private def gridValue (p q : ℕ) (i : Fin 7) : ℕ := p ^ pExp i * q ^ qExp i

private def gridLE (i j : Fin 7) : Prop := pExp i ≤ pExp j ∧ qExp i ≤ qExp j

private instance : DecidableRel gridLE := fun i j =>
  inferInstanceAs (Decidable (pExp i ≤ pExp j ∧ qExp i ≤ qExp j))

private theorem grid_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (i j : Fin 7) : gridValue p q i ∣ gridValue p q j ↔ gridLE i j := by
  unfold gridValue gridLE
  constructor
  · intro h
    have hP := (Nat.coprime_pow_primes (pExp i) (qExp j) hp hq hpq).dvd_mul_right.mp
      ((dvd_mul_right (p ^ pExp i) (q ^ qExp i)).trans h)
    have hQ := (Nat.coprime_pow_primes (qExp i) (pExp j) hq hp hpq.symm).dvd_mul_left.mp
      ((dvd_mul_left (q ^ qExp i) (p ^ pExp i)).trans h)
    exact ⟨(Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hP,
      (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hQ⟩
  · rintro ⟨hi, hj⟩
    exact mul_dvd_mul (Nat.pow_dvd_pow p hi) (Nat.pow_dvd_pow q hj)

private theorem grid_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (i : Fin 7) :
    Proper (p ^ 2 * q ^ 2) (gridValue p q i) := by
  have hmore (j : Fin 7) : 1 < gridValue p q j := by
    have hpPos (a : ℕ) : 0 < p ^ a := pow_pos hp.pos _
    have hqPos (a : ℕ) : 0 < q ^ a := pow_pos hq.pos _
    have hP (a : ℕ) (ha : 0 < a) : 1 < p ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hp.one_lt ha
    have hQ (a : ℕ) (ha : 0 < a) : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    rcases (show 0 < pExp j ∨ 0 < qExp j from (by decide : ∀ i : Fin 7,
      0 < pExp i ∨ 0 < qExp i) j) with h | h
    · exact (hP _ h).trans_le (Nat.le_mul_of_pos_right _ (hqPos _))
    · exact (hQ _ h).trans_le (Nat.le_mul_of_pos_left _ (hpPos _))
  have hs : ∀ j : Fin 7, pExp j + pExp j.rev = 2 ∧ qExp j + qExp j.rev = 2 := by decide
  have he : gridValue p q i * gridValue p q i.rev = p ^ 2 * q ^ 2 := by
    calc
      _ = (p ^ pExp i * p ^ pExp i.rev) * (q ^ qExp i * q ^ qExp i.rev) := by
        unfold gridValue
        ac_rfl
      _ = _ := by rw [← pow_add, ← pow_add, (hs i).1, (hs i).2]
  refine ⟨hmore i, ?_, ⟨gridValue p q i.rev, he.symm⟩⟩
  have h := Nat.mul_lt_mul_of_pos_left (hmore i.rev) (Nat.zero_lt_one.trans (hmore i))
  simpa only [Nat.mul_one, he] using h

private theorem proper_in_grid {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : Proper (p ^ 2 * q ^ 2) d) : ∃ i : Fin 7, d = gridValue p q i := by
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd.2.2
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hq).mp hy
  interval_cases a <;> interval_cases b
  · have h := hd.1
    norm_num at h
  · exact ⟨2, by simp [gridValue, pExp, qExp]⟩
  · exact ⟨5, by simp [gridValue, pExp, qExp]⟩
  · exact ⟨0, by simp [gridValue, pExp, qExp]⟩
  · exact ⟨3, by simp [gridValue, pExp, qExp]⟩
  · exact ⟨6, by simp [gridValue, pExp, qExp]⟩
  · exact ⟨1, by simp [gridValue, pExp, qExp]⟩
  · exact ⟨4, by simp [gridValue, pExp, qExp]⟩
  · exact (Nat.lt_irrefl _ hd.2.1).elim

private def gridGenerators : List (List (Fin 7)) :=
  [[], [0], [1], [2], [3], [4], [5], [6],
    [0, 2], [0, 5], [1, 2], [1, 5], [4, 5], [1, 6], [4, 6], [1, 3], [3, 5], [1, 3, 5]]

private theorem grid_downset_cases (u : Fin 7 → Prop)
    (hdown : ∀ i j, gridLE i j → u j → u i) :
    ∃ m, m ∈ gridGenerators ∧ ∀ i, u i ↔ ∃ j, j ∈ m ∧ gridLE i j := by
  classical
  by_cases h4 : u 4
  · -- The downset generated by 4 leaves only the chain 5 < 6 to consider.
    have h0 := hdown 0 4 (by decide) h4
    have h1 := hdown 1 4 (by decide) h4
    have h2 := hdown 2 4 (by decide) h4
    have h3 := hdown 3 4 (by decide) h4
    by_cases h6 : u 6
    · have h5 := hdown 5 6 (by decide) h6
      refine ⟨[4, 6], by decide, fun i => ?_⟩
      fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
    · by_cases h5 : u 5
      · refine ⟨[4, 5], by decide, fun i => ?_⟩
        fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
      · refine ⟨[4], by decide, fun i => ?_⟩
        fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
  · by_cases h6 : u 6
    · -- With 4 absent, only 1 lies outside the downset generated by 6.
      have h0 := hdown 0 6 (by decide) h6
      have h2 := hdown 2 6 (by decide) h6
      have h3 := hdown 3 6 (by decide) h6
      have h5 := hdown 5 6 (by decide) h6
      by_cases h1 : u 1
      · refine ⟨[1, 6], by decide, fun i => ?_⟩
        fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
      · refine ⟨[6], by decide, fun i => ?_⟩
        fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
    · by_cases h3 : u 3
      · -- The downset generated by 3 contains 0 and 2. Either of 1 and 5 can be added.
        have h0 := hdown 0 3 (by decide) h3
        have h2 := hdown 2 3 (by decide) h3
        by_cases h1 : u 1 <;> by_cases h5 : u 5
        · refine ⟨[1, 3, 5], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[1, 3], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[3, 5], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[3], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
      · -- Choose the highest present point on each of the remaining chains 0 < 1 and 2 < 5.
        have left : (u 1 ∧ u 0) ∨ (¬ u 1 ∧ u 0) ∨ (¬ u 1 ∧ ¬ u 0) := by
          by_cases h1 : u 1
          · exact Or.inl ⟨h1, hdown 0 1 (by decide) h1⟩
          · by_cases h0 : u 0
            · exact Or.inr (Or.inl ⟨h1, h0⟩)
            · exact Or.inr (Or.inr ⟨h1, h0⟩)
        have right : (u 5 ∧ u 2) ∨ (¬ u 5 ∧ u 2) ∨ (¬ u 5 ∧ ¬ u 2) := by
          by_cases h5 : u 5
          · exact Or.inl ⟨h5, hdown 2 5 (by decide) h5⟩
          · by_cases h2 : u 2
            · exact Or.inr (Or.inl ⟨h5, h2⟩)
            · exact Or.inr (Or.inr ⟨h5, h2⟩)
        rcases left with ⟨h1, h0⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩ <;>
          rcases right with ⟨h5, h2⟩ | ⟨h5, h2⟩ | ⟨h5, h2⟩
        · refine ⟨[1, 5], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[1, 2], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[1], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[0, 5], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[0, 2], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[0], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[5], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[2], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption
        · refine ⟨[], by decide, fun i => ?_⟩
          fin_cases i <;> simp [gridLE, pExp, qExp] <;> assumption

private def sizeProfile (n : ℕ) (P : ℕ → Prop) : Set ℕ :=
  {k | Proper n k ∧ P (n / k)}

private def RealizesSizes (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ π : Equiv.Perm (Fin n), RootProfile π = sizeProfile n P

private theorem realizesSizes_congr {n : ℕ} {P Q : ℕ → Prop}
    (h : ∀ d, Proper n d → (P d ↔ Q d)) (hP : RealizesSizes n P) : RealizesSizes n Q := by
  obtain ⟨π, hπ⟩ := hP
  refine ⟨π, hπ.trans ?_⟩
  ext k
  change (Proper n k ∧ P (n / k)) ↔ (Proper n k ∧ Q (n / k))
  exact and_congr_right (fun hk => h _ (proper_complement hk))

private theorem realizesSizes_principal {n m : ℕ} (hn : 0 < n) (hm : m ∣ n) :
    RealizesSizes n (fun d => d ∣ m) := by
  let U := sizeProfile n (fun d => d ∣ m)
  have hdiv := Nat.mul_div_cancel' hm
  have hgen : n / m ∣ n := ⟨m, by simpa only [Nat.mul_comm] using hdiv.symm⟩
  refine realize_principal hn (quotient_pos hn hm) hgen U (fun _ h => h.1) ?_
  intro k hk
  change (n / m ∣ k) ↔ Proper n k ∧ n / k ∣ m
  rw [and_iff_right hk]
  have hquot := proper_complement hk
  simpa only [complement_complement hk] using (Nat.div_dvd_div_iff_left hn hm hquot.2.2)

private def HitsInterval (lo hi d : ℕ) : Prop :=
  ∃ m : ℕ, lo ≤ m ∧ m ≤ hi ∧ d ∣ m

private theorem interval_score {n lo hi d k : ℕ} (hd : 0 < d)
    (hlohi : lo ≤ hi) (hhi : hi ≤ n) (hnt : d * k = n) :
    (lo ⌈/⌉ d) + ((n - hi) ⌈/⌉ d) ≤ k ↔ HitsInterval lo hi d := by
  have hlen : (n - hi) + lo + (hi - lo) = d * k := by omega
  rw [Nat.add_comm, PrimePowerPrimeClassification.two_block_score_iff_interval hd hlen,
    Nat.add_sub_of_le hlohi]
  constructor
  · rintro ⟨c, hlo, hchi⟩
    exact ⟨d * c, hlo, hchi, dvd_mul_right _ _⟩
  · rintro ⟨m, hlo, hmhi, c, rfl⟩
    exact ⟨c, hlo, hmhi⟩

private theorem realize_interval {n lo hi : ℕ} (hlo : 0 < lo) (hlohi : lo ≤ hi) (hhi : hi < n) :
    RealizesSizes n (HitsInterval lo hi) := by
  let w : Shape := ⟨[lo, n - hi], hi - lo⟩
  have hw : w.length = n := by
    change lo + (n - hi + 0) + (hi - lo) = n
    omega
  have hn : 0 < n := by omega
  refine ⟨shapePermutation n w hw, ?_⟩
  rw [shape_profile hn w hw]
  ext k
  change k ∈ w.profile n ↔ Proper n k ∧ HitsInterval lo hi (n / k)
  simp only [Shape.profile, List.mem_filter, decide_eq_true_eq, proper_mem]
  refine and_congr_right (fun hk => ?_)
  have hprod : (n / k) * k = n := by simpa only [Nat.mul_comm] using Nat.mul_div_cancel' hk.2.2
  simp only [Shape.cutCount, w, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, ← Nat.ceilDiv_eq_add_pred_div]
  exact interval_score (quotient_pos hn hk.2.2) hlohi hhi.le hprod

private theorem dvd_of_endpoint {d m n B a : ℕ} (hd : d ∣ m * n)
    (hB : B ≡ a [MOD m]) (hcop : n.Coprime B) (ha : a ∣ m) :
    d ∣ B ↔ d ∣ a := by
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hy' : y = 1 := Nat.eq_one_of_dvd_coprimes hcop hy ((dvd_mul_left y x).trans h)
    simpa only [hy', Nat.mul_one] using (hB.dvd_iff hx).mp ((dvd_mul_right x y).trans h)
  · intro h
    exact (hB.dvd_iff (h.trans ha)).mpr h

private theorem unit_interval {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (ha₂ : a ≤ 2) (hb : 1 ≤ b) (hb₂ : b ≤ 2) :
    RealizesSizes (p ^ 2 * q ^ 2) (fun d => d ∣ p ^ a ∨ d ∣ q ^ b) := by
  have hp₂ : p ∣ p ^ 2 := by simpa only [pow_one] using Nat.pow_dvd_pow p (by decide : 1 ≤ 2)
  have hq₂ : q ∣ q ^ 2 := by simpa only [pow_one] using Nat.pow_dvd_pow q (by decide : 1 ≤ 2)
  have hpA : p ∣ p ^ a := by simpa only [pow_one] using Nat.pow_dvd_pow p ha
  have hqB : q ∣ q ^ b := by simpa only [pow_one] using Nat.pow_dvd_pow q hb
  let cop := Nat.coprime_pow_primes 2 2 hp hq hpq
  let z := Nat.chineseRemainder cop (p ^ a) (q ^ b + 1)
  let B := z.val
  have hBM : B < p ^ 2 * q ^ 2 :=
    Nat.chineseRemainder_lt_mul cop _ _ (pow_pos hp.pos _).ne' (pow_pos hq.pos _).ne'
  have hBp : p ∣ B := (z.property.1.dvd_iff hp₂).mpr hpA
  have hBq : ¬ q ∣ B := by
    intro h
    have hv := (z.property.2.dvd_iff hq₂).mp h
    have hone : q ∣ 1 := by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hv hqB
    exact hq.ne_one (Nat.dvd_one.mp hone)
  have hBpos : 0 < B := by
    by_contra! h
    exact hBq (by simp [show B = 0 by omega])
  have hB₂ := hp.two_le.trans (Nat.le_of_dvd hBpos hBp)
  have hpredQ : B - 1 ≡ q ^ b [MOD q ^ 2] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (show 1 ≤ B by omega)]
    exact z.property.2
  have hpredP : ¬ p ∣ B - 1 := by
    intro h
    have he : B - (B - 1) = 1 := by omega
    exact hp.ne_one (Nat.dvd_one.mp (he ▸ Nat.dvd_sub hBp h))
  refine realizesSizes_congr ?_ (realize_interval (lo := B - 1) (hi := B)
    (by omega) (by omega) hBM)
  intro d hd
  have htop := dvd_of_endpoint hd.2.2 z.property.1
    ((hq.coprime_iff_not_dvd.mpr hBq).pow_left 2) (Nat.pow_dvd_pow p ha₂)
  have hbot := dvd_of_endpoint
    (show d ∣ q ^ 2 * p ^ 2 by simpa only [Nat.mul_comm] using hd.2.2) hpredQ
    ((hp.coprime_iff_not_dvd.mpr hpredP).pow_left 2) (Nat.pow_dvd_pow q hb₂)
  constructor
  · rintro ⟨m, hlo, hhi, h⟩
    rcases (show m = B ∨ m = B - 1 by omega) with rfl | rfl
    · exact Or.inl (htop.mp h)
    · exact Or.inr (hbot.mp h)
  · rintro (h | h)
    · exact ⟨B, by omega, le_rfl, htop.mpr h⟩
    · exact ⟨B - 1, le_rfl, by omega, hbot.mpr h⟩

private theorem scaled_interval {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    RealizesSizes (p ^ 2 * q ^ 2) (fun d => d ∣ p ^ 2 * q ∨ d ∣ q ^ 2) := by
  let cop := Nat.coprime_pow_primes 2 1 hp hq hpq
  have cop' : (p ^ 2).Coprime q := by simpa only [pow_one] using cop
  let z := Nat.chineseRemainder cop' 0 1
  let B := z.val
  have hBM : B < p ^ 2 * q :=
    Nat.chineseRemainder_lt_mul cop' _ _ (pow_pos hp.pos _).ne' hq.ne_zero
  have hBp : p ^ 2 ∣ B := Nat.modEq_zero_iff_dvd.mp z.property.1
  have hBp' : p ∣ B := (show p ∣ p ^ 2 by simp [pow_two]).trans hBp
  have hBq : ¬ q ∣ B :=
    fun h => hq.ne_one (Nat.dvd_one.mp ((z.property.2.dvd_iff (dvd_refl q)).mp h))
  have hBpos : 0 < B := by
    by_contra! h
    exact hBq (by simp [show B = 0 by omega])
  have hB₂ := hp.two_le.trans (Nat.le_of_dvd hBpos hBp')
  have hpredQ : q ∣ B - 1 := z.property.2.symm.dvd'
  have hpredP : ¬ p ∣ B - 1 := by
    intro h
    have he : B - (B - 1) = 1 := by omega
    exact hp.ne_one (Nat.dvd_one.mp (he ▸ Nat.dvd_sub hBp' h))
  have hhi : q * B < p ^ 2 * q ^ 2 := by
    calc
      _ < q * (p ^ 2 * q) := Nat.mul_lt_mul_of_pos_left hBM hq.pos
      _ = _ := by ring
  apply realizesSizes_congr (P := HitsInterval (q * (B - 1)) (q * B)) ?_
    (realize_interval (Nat.mul_pos hq.pos (by omega))
      (Nat.mul_le_mul_left q (by omega)) hhi)
  intro d hd
  have htop : p ^ 2 * q ∣ q * B := by
    simpa only [Nat.mul_comm] using mul_dvd_mul_left q hBp
  have hbot : q ^ 2 ∣ q * (B - 1) := by
    simpa only [pow_two] using mul_dvd_mul_left q hpredQ
  constructor
  · rintro ⟨m, hlo, hle, hm⟩
    by_cases hqd : q ∣ d
    · obtain ⟨e, rfl⟩ := hqd
      have he : e ∣ p ^ 2 * q := (Nat.mul_dvd_mul_iff_left hq.pos).mp
        (show q * e ∣ q * (p ^ 2 * q) by
          rw [show q * (p ^ 2 * q) = p ^ 2 * q ^ 2 by ring]
          exact hd.2.2)
      obtain ⟨c, rfl⟩ := (dvd_mul_right q e).trans hm
      have hl := Nat.le_of_mul_le_mul_left hlo hq.pos
      have hu := Nat.le_of_mul_le_mul_left hle hq.pos
      have hce : e ∣ c := (Nat.mul_dvd_mul_iff_left hq.pos).mp hm
      rcases (show c = B ∨ c = B - 1 by omega) with rfl | rfl
      · have h := (dvd_of_endpoint he
          (show B ≡ p ^ 2 [MOD p ^ 2] by
            exact z.property.1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm)
          (hq.coprime_iff_not_dvd.mpr hBq) (dvd_refl _)).mp hce
        exact Or.inl (by simpa only [Nat.mul_comm] using mul_dvd_mul_left q h)
      · have he' : e ∣ q * p ^ 2 := by simpa only [Nat.mul_comm] using he
        have h := (dvd_of_endpoint he'
          (show B - 1 ≡ q [MOD q] from
            (Nat.modEq_zero_iff_dvd.mpr hpredQ).trans
              (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm)
          ((hp.coprime_iff_not_dvd.mpr hpredP).pow_left 2) (dvd_refl _)).mp hce
        exact Or.inr (by simpa only [pow_two] using mul_dvd_mul_left q h)
    · have hr := ((hq.coprime_iff_not_dvd.mpr hqd).symm.pow_right 2).dvd_mul_right.mp hd.2.2
      exact Or.inl (hr.trans (dvd_mul_right _ _))
  · rintro (h | h)
    · exact ⟨q * B, Nat.mul_le_mul_left _ (by omega), le_rfl, h.trans htop⟩
    · exact ⟨q * (B - 1), le_rfl, Nat.mul_le_mul_left _ (by omega), h.trans hbot⟩

private theorem triple_interval {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    RealizesSizes (p ^ 2 * q ^ 2) (fun d => d ∣ p ^ 2 ∨ d ∣ p * q ∨ d ∣ q ^ 2) := by
  let A := p ^ 2 * q
  let t := q ^ 2 / A
  let ell := A * t
  let x := ell + p ^ 2
  let y := ell + p * q
  let lo := min (q ^ 2) (min x y)
  let hi := max (q ^ 2) (max x y)
  have hP : 0 < p ^ 2 := pow_pos hp.pos _
  have hQ : 0 < q ^ 2 := pow_pos hq.pos _
  have hA : 0 < A := Nat.mul_pos hP hq.pos
  have hp₂ : p ∣ p ^ 2 := by simp [pow_two]
  have hq₂ : q ∣ q ^ 2 := by simp [pow_two]
  have hpq₂ : ¬ p ∣ q ^ 2 :=
    fun h => hlt.ne (Nat.prime_eq_prime_of_dvd_pow hp hq h)
  have hnot : ¬ A ∣ q ^ 2 :=
    fun h => hpq₂ (hp₂.trans ((dvd_mul_right (p ^ 2) q).trans h))
  have hrem : 0 < q ^ 2 % A :=
    Nat.pos_of_ne_zero (fun h => hnot (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hremA := Nat.mod_lt (q ^ 2) hA
  have hdecomp : q ^ 2 % A + ell = q ^ 2 := Nat.mod_add_div _ _
  have hell : ell < q ^ 2 := by omega
  have hqGap : q ^ 2 < ell + A := by omega
  have hxGap : x < ell + A := by
    have h := Nat.mul_lt_mul_of_pos_left hq.one_lt hP
    have hpA : p ^ 2 < A := by simpa only [Nat.mul_one] using h
    exact Nat.add_lt_add_left hpA ell
  have hyGap : y < ell + A := by
    have hpP : p < p ^ 2 := by
      simpa only [pow_one] using pow_lt_pow_right₀ hp.one_lt (by decide : 1 < 2)
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hpP hq.pos) ell
  have hLo : ell < lo := lt_min hell
    (lt_min (Nat.lt_add_of_pos_right hP) (Nat.lt_add_of_pos_right (Nat.mul_pos hp.pos hq.pos)))
  have hHi : hi < ell + A := max_lt hqGap (max_lt hxGap hyGap)
  have hlo : 0 < lo := (Nat.zero_le _).trans_lt hLo
  have hlohi : lo ≤ hi := (min_le_left _ _).trans (le_max_left _ _)
  have hqA : q ∣ A := dvd_mul_left q (p ^ 2)
  have hellq : q ∣ ell := hqA.trans (dvd_mul_right _ _)
  have hdist : q ≤ q ^ 2 - ell := Nat.le_of_dvd (by omega) (Nat.dvd_sub hq₂ hellq)
  have hpred : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hexpand : p ^ 2 = 1 + (p - 1) * (p + 1) := by
    calc
      _ = (p - 1 + 1) ^ 2 := by rw [hpred]
      _ = 1 + (p - 1) * (p - 1 + 1 + 1) := by ring
      _ = _ := by rw [hpred]
  have hPbound : p ^ 2 ≤ 1 + (p - 1) * q := by
    rw [hexpand]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (p - 1) (by omega)) 1
  have hGap : ell + A ≤ p * q ^ 2 := by
    calc
      _ ≤ ell + (1 + (p - 1) * q) * q :=
        Nat.add_le_add_left (Nat.mul_le_mul_right q hPbound) ell
      _ = (ell + q) + ((p - 1) * q) * q := by ring
      _ ≤ q ^ 2 + ((p - 1) * q) * q := Nat.add_le_add_right (by omega) _
      _ = (p - 1 + 1) * q ^ 2 := by ring
      _ = _ := by rw [hpred]
  have hPQn : p * q ^ 2 ≤ p ^ 2 * q ^ 2 := by
    apply Nat.mul_le_mul_right
    exact Nat.le_of_dvd hP hp₂
  have hhin := hHi.trans_le (hGap.trans hPQn)
  refine realizesSizes_congr ?_ (realize_interval hlo hlohi hhin)
  intro d hd
  constructor
  · rintro ⟨m, hmlo, hmhi, hmd⟩
    obtain ⟨i, rfl⟩ := proper_in_grid hp hq hd
    have cases : ∀ j : Fin 7,
        (gridLE j 1 ∨ gridLE j 3 ∨ gridLE j 5) ∨ j = 4 ∨ j = 6 := by decide
    rcases cases i with h | rfl | rfl
    · simp only [← grid_dvd hp hq hlt.ne] at h
      simpa [gridValue, pExp, qExp] using h
    · have hAm : A ∣ m := by simpa [A, gridValue, pExp, qExp] using hmd
      obtain ⟨u, rfl⟩ := hAm
      have ht : t < u := by
        by_contra! h
        exact (not_lt_of_ge (Nat.mul_le_mul_left A h)) (hLo.trans_le hmlo)
      have hge := Nat.mul_le_mul_left A (Nat.succ_le_of_lt ht)
      have hlt := hmhi.trans_lt hHi
      rw [Nat.mul_succ] at hge
      exact (not_lt_of_ge hge hlt).elim
    · have hlarge : p * q ^ 2 ∣ m := by simpa [gridValue, pExp, qExp] using hmd
      exact (not_lt_of_ge (Nat.le_of_dvd (hlo.trans_le hmlo) hlarge)
        (hmhi.trans_lt (hHi.trans_le hGap))).elim
  · have hx : p ^ 2 ∣ x := Nat.dvd_add
      ((dvd_mul_right (p ^ 2) q).trans (dvd_mul_right A t)) (dvd_refl _)
    have hy : p * q ∣ y := Nat.dvd_add
      ((show p * q ∣ A from mul_dvd_mul_right hp₂ q).trans (dvd_mul_right A t)) (dvd_refl _)
    rintro (h | h | h)
    · exact ⟨x, (min_le_right _ _).trans (min_le_left _ _),
        (le_max_left _ _).trans (le_max_right _ _), h.trans hx⟩
    · exact ⟨y, (min_le_right _ _).trans (min_le_right _ _),
        (le_max_right _ _).trans (le_max_right _ _), h.trans hy⟩
    · exact ⟨q ^ 2, min_le_left _ _, le_max_left _ _, h⟩

private theorem realizesSizes_skew {r L : ℕ} (hr : 0 < r) (hL : 2 ≤ L) :
    RealizesSizes (r * L) (fun d => d ∣ L ∧ d < L) := by
  refine ⟨singleInversionSkewProduct r L hL, ?_⟩
  ext k
  change (1 < k ∧ k < r * L ∧ IncreasingRoot (singleInversionSkewProduct r L hL) k) ↔
    Proper (r * L) k ∧ (r * L) / k ∣ L ∧ (r * L) / k < L
  rw [increasingRoot_singleInversionSkewProduct_iff hr hL]
  exact ⟨fun ⟨h₁, h₂, _, h₃, h₄, h₅⟩ => ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩,
    fun ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩ => ⟨h₁, h₂, Nat.zero_lt_one.trans h₁, h₃, h₄, h₅⟩⟩

private theorem skew_interval {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    RealizesSizes (p ^ 2 * q ^ 2) (fun d => d ∣ p * q ∨ d ∣ q ^ 2) := by
  have hq₂ : 0 < q ^ 2 := pow_pos hq.pos _
  have hL : 2 ≤ p * q ^ 2 := hp.two_le.trans (Nat.le_mul_of_pos_right _ hq₂)
  refine realizesSizes_congr (P := fun d => d ∣ p * q ^ 2 ∧ d < p * q ^ 2) ?_ ?_
  · intro d hd
    obtain ⟨i, rfl⟩ := proper_in_grid hp hq hd
    have hLval : gridValue p q 6 = p * q ^ 2 := by simp [gridValue, pExp, qExp]
    rw [← hLval]
    have strict : gridValue p q i ∣ gridValue p q 6 ∧ gridValue p q i < gridValue p q 6 ↔
        gridLE i 6 ∧ ¬ gridLE 6 i := by
      rw [← grid_dvd hp hq hpq, ← grid_dvd hp hq hpq]
      refine and_congr_right (fun hi => ⟨?_, ?_⟩)
      · intro h h'
        exact h.ne (Nat.dvd_antisymm hi h')
      · intro h
        have hpos := Nat.zero_lt_one.trans ((grid_proper hp hq 6).1)
        exact lt_of_le_of_ne (Nat.le_of_dvd hpos hi)
          (fun he => h (he ▸ dvd_refl _))
    have table : ∀ j : Fin 7, (gridLE j 6 ∧ ¬ gridLE 6 j) ↔ gridLE j 3 ∨ gridLE j 5 := by
      decide
    rw [strict, table i, ← grid_dvd hp hq hpq, ← grid_dvd hp hq hpq]
    simp [gridValue, pExp, qExp]
  · rw [show p ^ 2 * q ^ 2 = p * (p * q ^ 2) by ring]
    exact realizesSizes_skew hp.pos hL

private def GeneratedBy (p q : ℕ) (maxima : List (Fin 7)) (d : ℕ) : Prop :=
  ∃ i ∈ maxima, d ∣ gridValue p q i

@[simp] private theorem generatedBy_nil (p q d : ℕ) : ¬ GeneratedBy p q [] d := by
  simp [GeneratedBy]

@[simp] private theorem generatedBy_cons (p q d : ℕ) (i : Fin 7) (m : List (Fin 7)) :
    GeneratedBy p q (i :: m) d ↔ d ∣ gridValue p q i ∨ GeneratedBy p q m d := by
  constructor
  · rintro ⟨j, hj, hd⟩
    rcases List.mem_cons.mp hj with rfl | hm
    · exact Or.inl hd
    · exact Or.inr ⟨j, hm, hd⟩
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨i, List.mem_cons.mpr (Or.inl rfl), h⟩
    · exact ⟨j, List.mem_cons.mpr (Or.inr hj), h⟩

private theorem realize_generators {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (m : List (Fin 7)) (hm : m ∈ gridGenerators) :
    RealizesSizes (p ^ 2 * q ^ 2) (GeneratedBy p q m) := by
  let n := p ^ 2 * q ^ 2
  have hn : 0 < n := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have single (i : Fin 7) : RealizesSizes n (GeneratedBy p q [i]) := by
    refine realizesSizes_congr (fun d _ => by simp)
      (realizesSizes_principal hn (grid_proper hp hq i).2.2)
  have empty : RealizesSizes n (GeneratedBy p q []) := by
    refine realizesSizes_congr ?_ (realizesSizes_principal hn (one_dvd n))
    intro d hd
    simp [ne_of_gt hd.1]
  have full : RealizesSizes n (GeneratedBy p q [4, 6]) := by
    refine realizesSizes_congr ?_ (realizesSizes_principal hn (dvd_refl n))
    intro d hd
    obtain ⟨i, rfl⟩ := proper_in_grid hp hq hd
    have covers : ∀ j : Fin 7, gridLE j 4 ∨ gridLE j 6 := by decide
    simp only [generatedBy_cons, generatedBy_nil, or_false, grid_dvd hp hq hlt.ne]
    exact iff_of_true hd.2.2 (covers i)
  have scaledSwap : RealizesSizes n (fun d => d ∣ p ^ 2 ∨ d ∣ p * q ^ 2) := by
    dsimp only [n]
    rw [Nat.mul_comm (p ^ 2)]
    simpa only [Nat.mul_comm (q ^ 2) p, or_comm] using scaled_interval hq hp hlt.ne.symm
  have skewSwap : RealizesSizes n (fun d => d ∣ p ^ 2 ∨ d ∣ p * q) := by
    dsimp only [n]
    rw [Nat.mul_comm (p ^ 2)]
    simpa only [Nat.mul_comm q p, or_comm] using skew_interval hq hp hlt.ne.symm
  simp only [gridGenerators, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact empty
  · exact single 0
  · exact single 1
  · exact single 2
  · exact single 3
  · exact single 4
  · exact single 5
  · exact single 6
  · simpa [RealizesSizes, sizeProfile, gridValue, pExp, qExp] using
      unit_interval hp hq hlt.ne (a := 1) (b := 1) (by decide) (by decide) (by decide) (by decide)
  · simpa [RealizesSizes, sizeProfile, gridValue, pExp, qExp] using
      unit_interval hp hq hlt.ne (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide)
  · simpa [RealizesSizes, sizeProfile, gridValue, pExp, qExp] using
      unit_interval hp hq hlt.ne (a := 2) (b := 1) (by decide) (by decide) (by decide) (by decide)
  · simpa [RealizesSizes, sizeProfile, gridValue, pExp, qExp] using
      unit_interval hp hq hlt.ne (a := 2) (b := 2) (by decide) (by decide) (by decide) (by decide)
  · simpa [RealizesSizes, sizeProfile, gridValue, pExp, qExp] using scaled_interval hp hq hlt.ne
  · simpa [RealizesSizes, sizeProfile, gridValue, pExp, qExp] using scaledSwap
  · exact full
  · simpa [RealizesSizes, sizeProfile, gridValue, pExp, qExp] using skewSwap
  · simpa [RealizesSizes, sizeProfile, gridValue, pExp, qExp] using skew_interval hp hq hlt.ne
  · simpa [RealizesSizes, sizeProfile, gridValue, pExp, qExp] using triple_interval hp hq hlt

private theorem realize_ordered_upset {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    {U : Set ℕ} (hU : ProperDivisorUpset (p ^ 2 * q ^ 2) U) :
    ∃ π : Equiv.Perm (Fin (p ^ 2 * q ^ 2)), RootProfile π = U := by
  let n := p ^ 2 * q ^ 2
  have hn : 0 < n := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  let u (i : Fin 7) : Prop := n / gridValue p q i ∈ U
  have hdown (i j : Fin 7) (hij : gridLE i j) (hj : u j) : u i := by
    have hi := grid_proper hp hq i
    have hj' := grid_proper hp hq j
    have hd := (grid_dvd hp hq hlt.ne i j).mpr hij
    exact hU.2 hj (proper_complement hi) ((Nat.div_dvd_div_iff_left hn hj'.2.2 hi.2.2).mpr hd)
  obtain ⟨m, hm, hgen⟩ := grid_downset_cases u hdown
  have hmem (i : Fin 7) :
      n / gridValue p q i ∈ U ↔ GeneratedBy p q m (gridValue p q i) := by
    change u i ↔ _
    rw [hgen i]
    exact exists_congr (fun j => and_congr_right (fun _ => (grid_dvd hp hq hlt.ne i j).symm))
  obtain ⟨π, hπ⟩ := realize_generators hp hq hlt m hm
  refine ⟨π, hπ.trans ?_⟩
  ext k
  change (Proper n k ∧ GeneratedBy p q m (n / k)) ↔ k ∈ U
  by_cases hk : Proper n k
  · obtain ⟨i, hi⟩ := proper_in_grid hp hq (proper_complement hk)
    have hki : n / gridValue p q i = k := by rw [← hi, complement_complement hk]
    rw [and_iff_right hk, hi, ← hki]
    exact (hmem i).symm
  · exact ⟨fun h => (hk h.1).elim, fun h => (hk (hU.1 h)).elim⟩

/-- Every upset of the proper divisors of p²q² is the proper-root profile of a permutation
for distinct primes p and q. -/
theorem all_upsets_prime_square_mul_prime_square {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {U : Set ℕ} (hU : ProperDivisorUpset (p ^ 2 * q ^ 2) U) :
    ∃ π : Equiv.Perm (Fin (p ^ 2 * q ^ 2)), RootProfile π = U := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact realize_ordered_upset hp hq hlt hU
  · have hswap : ProperDivisorUpset (q ^ 2 * p ^ 2) U := by
      simpa only [Nat.mul_comm (q ^ 2) (p ^ 2)] using hU
    rw [Nat.mul_comm (p ^ 2) (q ^ 2)]
    exact realize_ordered_upset hq hp hgt hswap

end D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimeSquareProductClassification
