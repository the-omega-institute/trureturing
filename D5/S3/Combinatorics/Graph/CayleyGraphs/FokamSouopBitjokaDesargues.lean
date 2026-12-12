/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.result; premises=D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.residue_table,D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.tenth_mode_counts
   digest: Structural exclusion of the Desargues graph at abelian Cayley order 30 and degree six. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import D5.S3.Combinatorics.Graph.Kneser.Distance
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# The tight Desargues candidate in Problem 2

A finite Fourier transform in characteristic 211 constrains the indicator of the
ten omitted vertices. Its support gives a separation along the two coordinates
of the Chinese remainder decomposition of the cyclic host.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues

open Finset
open scoped BigOperators

private abbrev C := ZMod 30
private abbrev K := ZMod 211

private instance : Fact (Nat.Prime 211) := ⟨by norm_num⟩

private def phase (x : C) : K := 10 ^ x.val

private theorem phase_add (x y : C) : phase (x + y) = phase x * phase y := by
  simp only [phase, ZMod.val_add, ← pow_add]
  have h : (10 : K) ^ 30 = 1 := by decide
  conv_rhs => rw [← Nat.mod_add_div (x.val + y.val) 30, pow_add, pow_mul, h, one_pow, mul_one]

private theorem phase_ne_one : ∀ x : C, x ≠ 0 → phase x ≠ 1 := by decide +kernel

private theorem phase_sum (x : C) :
    (∑ k : C, phase (x * k)) = if x = 0 then 30 else 0 := by
  split_ifs with hx
  · subst x
    simp [phase, ZMod.card]
  · have h := Equiv.sum_comp (Equiv.addRight (1 : C)) (fun k : C => phase (x * k))
    change (∑ k : C, phase (x * (k + 1))) = ∑ k : C, phase (x * k) at h
    simp only [mul_add, mul_one, phase_add, ← Finset.sum_mul] at h
    have h' : (∑ k : C, phase (x * k)) * (phase x - 1) = 0 := by
      rwa [mul_sub, mul_one, sub_eq_zero]
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr (phase_ne_one x hx))

private def fourier (f : C → K) (k : C) : K := ∑ x : C, f x * phase (k * x)

private theorem fourier_shift (f : C → K) (k s : C) :
    (∑ x : C, f (x + s) * phase (k * x)) = fourier f k * phase (-(k * s)) := by
  rw [fourier, Finset.sum_mul]
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun x : C => f x * phase (k * x) * phase (-(k * s)))]
  apply Finset.sum_congr rfl
  intro x _
  change f (x + s) * phase (k * x) = f (x + s) * phase (k * (x + s)) * phase (-(k * s))
  rw [mul_assoc, ← phase_add, mul_add, add_neg_cancel_right]

private theorem fourier_inversion (f : C → K) (x : C) :
    (∑ k : C, fourier f k * phase (-(k * x))) = 30 * f x := by
  simp only [fourier, Finset.sum_mul, mul_assoc, ← phase_add, ← sub_eq_add_neg, ← mul_sub]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, mul_comm _ (_ - x), phase_sum]
  -- The character sum has just one nonzero term.
  simp [mul_comm, sub_eq_zero]

private theorem fourier_annihilated (S : Finset C) (f : C → K)
    (heq : ∀ x, (∑ s ∈ S, f (x + s)) + 3 * f x = 3) {k : C} (hk : k ≠ 0) :
    fourier f k * (3 + ∑ s ∈ S, phase (-(k * s))) = 0 := by
  have h := congrArg (fun g : C → K => ∑ x : C, g x * phase (k * x)) (funext heq)
  change (∑ x : C, ((∑ s ∈ S, f (x + s)) + 3 * f x) * phase (k * x)) =
    (∑ x : C, 3 * phase (k * x)) at h
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, ← Finset.mul_sum] at h
  rw [phase_sum, ite_eq_right hk, mul_zero, Finset.sum_comm] at h
  simp only [fourier_shift, ← Finset.mul_sum] at h
  rw [mul_add, mul_comm _ (3 : K), add_comm]
  exact h

private def splitFrequency (k : C) : Prop := k.val % 3 = 0 ∨ k.val % 10 = 0

private instance (k : C) : Decidable (splitFrequency k) := inferInstanceAs
  (Decidable (k.val % 3 = 0 ∨ k.val % 10 = 0))

private theorem split_frequency_coordinates : ∀ k : C, splitFrequency k →
    k * 10 = 0 ∨ k * 21 = 0 := by decide +kernel

private theorem fourier_separates (f : C → K)
    (hsupport : ∀ k, ¬ splitFrequency k → fourier f k = 0) (x : C) :
    f x = f (10 * x) + f (21 * x) - f 0 := by
  apply mul_left_cancel₀ (show (30 : K) ≠ 0 by decide)
  rw [mul_sub, mul_add, ← fourier_inversion f x, ← fourier_inversion f (10 * x),
    ← fourier_inversion f (21 * x), ← fourier_inversion f 0, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : splitFrequency k
  · rcases split_frequency_coordinates k hk with h | h
    · have h' : k * 21 = k := by
        calc
          _ = k * 10 + k * 21 := by rw [h, zero_add]
          _ = k := by rw [← mul_add, show (10 + 21 : C) = 1 by decide, mul_one]
      simp [← mul_assoc, h, h']
    · have h' : k * 10 = k := by
        calc
          _ = k * 10 + k * 21 := by rw [h, add_zero]
          _ = k := by rw [← mul_add, show (10 + 21 : C) = 1 by decide, mul_one]
      simp [← mul_assoc, h, h']
  · simp [hsupport k hk]

private def pairedPhase (k s : C) : K := phase (k * s) + phase (-(k * s))

private def representative (s : C) : Prop := 0 < s.val ∧ s.val < 15 ∧ s.val % 3 ≠ 0

private instance (s : C) : Decidable (representative s) := inferInstanceAs
  (Decidable (0 < s.val ∧ s.val < 15 ∧ s.val % 3 ≠ 0))

private def generatingTriple (a b c : C) : Prop :=
  (a.val % 2 ≠ 0 ∨ b.val % 2 ≠ 0 ∨ c.val % 2 ≠ 0) ∧
  (a.val % 5 ≠ 0 ∨ b.val % 5 ≠ 0 ∨ c.val % 5 ≠ 0)

private instance (a b c : C) : Decidable (generatingTriple a b c) := inferInstanceAs
  (Decidable ((_ ∨ _ ∨ _) ∧ (_ ∨ _ ∨ _)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2500000 in
-- Kernel reduction checks the finite table of paired character values.
private theorem residue_table : ∀ (k : C), ¬ splitFrequency k →
    ∀ a : C, representative a → ∀ b : C, representative b → ∀ c : C,
    representative c → generatingTriple a b c →
    3 + pairedPhase k a + pairedPhase k b + pairedPhase k c ≠ 0 := by
  decide +kernel

private def indicator (W : Finset C) (x : C) : ℕ := if x ∈ W then 1 else 0

private theorem indicator_sum (W : Finset C) :
    (∑ x : C, indicator W x) = W.card := by
  simp [indicator]

private theorem phase_ten : ∀ x : C, phase (10 * x) =
    if x.val % 3 = 0 then 1 else if x.val % 3 = 1 then 196 else 14 := by
  decide +kernel

private theorem tenth_mode_counts : ∀ a b c : Fin 11, a.val + b.val + c.val = 10 →
    (a.val : K) + 196 * (b.val : K) + 14 * (c.val : K) ≠ 0 := by decide +kernel

private theorem tenth_mode_nonzero (W : Finset C) (hW : W.card = 10) :
    fourier (fun x => (indicator W x : K)) 10 ≠ 0 := by
  let N (r : ℕ) := (W.filter fun x => x.val % 3 = r).card
  have hN (r : ℕ) : N r ≤ 10 := (card_filter_le _ _).trans_eq hW
  have total : N 0 + N 1 + N 2 = 10 := by
    rw [← hW]
    simp only [N, card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hr := Nat.mod_lt x.val (by decide : 0 < 3)
    interval_cases h : x.val % 3 <;> simp
  have hcoeff : fourier (fun x => (indicator W x : K)) 10 =
      (N 0 : K) + 196 * (N 1 : K) + 14 * (N 2 : K) := by
    simp only [fourier, indicator, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
      one_mul, zero_mul, ← Finset.sum_filter, filter_univ_mem]
    simp only [N, card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum,
      Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hr := Nat.mod_lt x.val (by decide : 0 < 3)
    interval_cases h : x.val % 3 <;> simp [phase_ten, h]
  rw [hcoeff]
  exact tenth_mode_counts ⟨N 0, by have := hN 0; omega⟩ ⟨N 1, by have := hN 1; omega⟩
    ⟨N 2, by have := hN 2; omega⟩ total

private theorem paired_phase_ten : ∀ s : C,
    pairedPhase 10 s = if s.val % 3 = 0 then 2 else -1 := by decide +kernel

private theorem paired_mode (S : Finset C) (a b c : C)
    (hpairs : ∀ g : C → K, (∑ s ∈ S, g s) = g a + g (-a) + (g b + g (-b)) +
      (g c + g (-c))) (k : C) :
    3 + (∑ s ∈ S, phase (-(k * s))) =
      3 + pairedPhase k a + pairedPhase k b + pairedPhase k c := by
  rw [hpairs]
  simp only [mul_neg, neg_neg, pairedPhase]
  ac_rfl

private theorem paired_complement_periodic (S W : Finset C) (hW : W.card = 10)
    (heq : ∀ x, (∑ s ∈ S, indicator W (x + s)) + 3 * indicator W x = 3)
    (a b c : C) (ha : 0 < a.val ∧ a.val < 15) (hb : 0 < b.val ∧ b.val < 15)
    (hc : 0 < c.val ∧ c.val < 15) (hg : generatingTriple a b c)
    (hpairs : ∀ g : C → K, (∑ s ∈ S, g s) = g a + g (-a) + (g b + g (-b)) +
      (g c + g (-c))) :
    ∀ x, indicator W x = indicator W (10 * x) := by
  let f : C → K := fun x => (indicator W x : K)
  have heqK (x : C) : (∑ s ∈ S, f (x + s)) + 3 * f x = 3 := by
    dsimp only [f]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : K)) (heq x)
  have hten := tenth_mode_nonzero W hW
  have hmode := (mul_eq_zero.mp (fourier_annihilated S f heqK
    (show (10 : C) ≠ 0 by decide))).resolve_left hten
  rw [paired_mode S a b c hpairs, paired_phase_ten, paired_phase_ten, paired_phase_ten] at hmode
  have nonzeroSteps : a.val % 3 ≠ 0 ∧ b.val % 3 ≠ 0 ∧ c.val % 3 ≠ 0 := by
    by_cases ha : a.val % 3 = 0 <;> by_cases hb : b.val % 3 = 0 <;>
      by_cases hc : c.val % 3 = 0 <;> simp_all <;> revert hmode <;> decide
  have support (k : C) (hk : ¬ splitFrequency k) : fourier f k = 0 := by
    have hk0 : k ≠ 0 := fun h => hk (h ▸ (by decide : splitFrequency 0))
    apply (mul_eq_zero.mp (fourier_annihilated S f heqK hk0)).resolve_right
    rw [paired_mode S a b c hpairs]
    exact residue_table k hk a ⟨ha.1, ha.2, nonzeroSteps.1⟩
      b ⟨hb.1, hb.2, nonzeroSteps.2.1⟩ c ⟨hc.1, hc.2, nonzeroSteps.2.2⟩ hg
  have sep := fourier_separates f support
  have shiftTen : ∃ x : C, f (10 * x) ≠ f 0 := by
    by_contra! h
    have hperiod (x : C) : f (x + 10) = f x := by
      rw [sep (x + 10), sep x, h, h, mul_add, show (21 * 10 : C) = 0 by decide, add_zero]
    have hshift := fourier_shift f 10 10
    simp only [hperiod] at hshift
    change fourier f 10 = _ at hshift
    have hprod : fourier f 10 * (phase (-(10 * 10)) - 1) = 0 := by
      rw [mul_sub, mul_one, ← hshift, sub_self]
    exact (mul_ne_zero hten (by decide)) hprod
  have boolVal (x : C) : f x = 0 ∨ f x = 1 := by
    by_cases h : x ∈ W <;> simp [f, indicator, h]
  obtain ⟨x, hx⟩ := shiftTen
  have hconstant (y : C) : f (21 * y) = f 0 := by
    have h := sep (10 * x + 21 * y)
    simp only [mul_add, ← mul_assoc, show (10 * 10 : C) = 10 by decide,
      show (21 * 21 : C) = 21 by decide, show (10 * 21 : C) = 0 by decide,
      show (21 * 10 : C) = 0 by decide, zero_mul, add_zero, zero_add] at h
    rcases boolVal 0 with h0 | h0 <;>
      rcases boolVal (10 * x) with hx' | hx' <;>
      rcases boolVal (21 * y) with hy | hy <;>
      rcases boolVal (10 * x + 21 * y) with hz | hz <;>
      first
      | exact hy.trans h0.symm
      | exact (hx (hx'.trans h0.symm)).elim
      | rw [hz, hx', hy, h0] at h; exact (show ¬ _ by decide) h |>.elim
  intro x
  have h := sep x
  rw [hconstant, add_sub_cancel_right] at h
  by_cases hx : x ∈ W <;> by_cases hy : 10 * x ∈ W <;> simp [f, indicator, hx, hy] at h ⊢


/-- The two-element subsets used on each sheet of the bipartite Kneser graph. -/
abbrev Pair := D5.S3.Combinatorics.Graph.Kneser.Vertex 5 2

private instance : Fintype Pair :=
  Fintype.subtype ((univ : Finset (Fin 5)).powersetCard 2) (by simp)

private abbrev Petersen : SimpleGraph Pair :=
  D5.S3.Combinatorics.Graph.Kneser.graph (by decide : 0 < 2)

/-- The bipartite Kneser graph H(5,2), as identified in Proposition 4.11. -/
def desargues : SimpleGraph (Pair ⊕ Pair) := Petersen.bipartiteDoubleCover

private instance : DecidableRel Petersen.Adj := fun a b =>
  inferInstanceAs (Decidable (Disjoint a.val b.val))

private instance : DecidableRel desargues.Adj := inferInstanceAs
  (DecidableRel Petersen.bipartiteDoubleCover.Adj)

private theorem card_pair : Fintype.card Pair = 10 := by decide +kernel

private theorem desargues_order : Fintype.card (Pair ⊕ Pair) = 20 := by
  rw [Fintype.card_sum, card_pair]

private theorem desargues_degree : ∀ v, (univ.filter (desargues.Adj v)).card = 3 := by
  decide +kernel

private theorem petersen_degree : ∀ v, (univ.filter (Petersen.Adj v)).card = 3 := by
  decide +kernel

private def shareNeighbor (a b : Pair) : Prop := ∃ z, Petersen.Adj a z ∧ Petersen.Adj b z

private instance (a b : Pair) : Decidable (shareNeighbor a b) :=
  inferInstanceAs (Decidable (∃ z, Petersen.Adj a z ∧ Petersen.Adj b z))

private theorem part_paths : ∀ a b : Pair, ∃ m : Pair, shareNeighbor a m ∧ shareNeighbor m b := by
  decide +kernel

private theorem petersen_recovered : ∀ a b : Pair, Petersen.Adj a b ↔ a ≠ b ∧
    ¬ shareNeighbor a b := by decide +kernel

private theorem petersen_common_unique : ∀ a b : Pair, a ≠ b → ∀ z w : Pair,
    Petersen.Adj a z → Petersen.Adj b z → Petersen.Adj a w → Petersen.Adj b w → z = w := by
  decide +kernel

private theorem cayley_adj {A : Type*} [AddCommGroup A] (S : Finset A)
    (hzero : 0 ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (x y : A) :
    (SimpleGraph.addCayley (S : Set A)).Adj x y ↔ y - x ∈ S := by
  rw [SimpleGraph.addCayley_adj]
  simp only [← sub_eq_add_neg, add_comm (-x), add_comm (-y)]
  change (x ≠ y ∧ (y - x ∈ S ∨ x - y ∈ S)) ↔ y - x ∈ S
  refine ⟨fun h => h.2.elim id (fun hs => ?_), fun h => ⟨?_, Or.inl h⟩⟩
  · simpa only [neg_sub] using hneg _ hs
  · rintro rfl
    exact hzero (by simpa using h)

private theorem cyclic_equiv {A : Type*} [AddCommGroup A] [Finite A]
    (hA : Nat.card A = 30) : Nonempty (A ≃+ C) := by
  let := Fintype.ofFinite A
  have hcard : Fintype.card A = 30 := (Nat.card_eq_fintype_card).symm.trans hA
  let : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card (G := A) 2 (by rw [hcard]; decide)
  obtain ⟨b, hb⟩ := exists_prime_addOrderOf_dvd_card (G := A) 3 (by rw [hcard]; decide)
  obtain ⟨c, hc⟩ := exists_prime_addOrderOf_dvd_card (G := A) 5 (by rw [hcard]; decide)
  have hab : addOrderOf (a + b) = 6 := by
    simpa [ha, hb] using AddCommute.addOrderOf_add_eq_mul_addOrderOf_of_coprime (AddCommute.all a b)
      (by rw [ha, hb]; decide)
  have habc : addOrderOf (a + b + c) = 30 := by
    simpa [hab, hc] using AddCommute.addOrderOf_add_eq_mul_addOrderOf_of_coprime (AddCommute.all (a + b) c)
      (by rw [hab, hc]; decide)
  have cyclic := isAddCyclic_of_addOrderOf_eq_card _ (habc.trans hA.symm)
  change Nonempty (A ≃+ ZMod 30)
  rw [← hA]
  exact ⟨(zmodAddCyclicAddEquiv cyclic).symm⟩

private theorem constant_along_parts {B : Type*} (q : Pair ⊕ Pair → B)
    (two : ∀ u v w, desargues.Adj u v → desargues.Adj v w → q u = q w) :
    (∀ a b, q (.inl a) = q (.inl b)) ∧ (∀ a b, q (.inr a) = q (.inr b)) := by
  constructor <;> intro a b <;>
    obtain ⟨m, ⟨z, haz, hmz⟩, ⟨w, hmw, hbw⟩⟩ := part_paths a b
  · exact (two (.inl a) (.inr z) (.inl m) haz hmz.symm).trans
      (two (.inl m) (.inr w) (.inl b) hmw hbw.symm)
  · exact (two (.inr a) (.inl z) (.inr m) haz hmz.symm).trans
      (two (.inr m) (.inl w) (.inr b) hmw hbw.symm)

private def occupied (e : (Pair ⊕ Pair) ↪ C) : Finset C := univ.map e

private theorem mem_occupied (e : (Pair ⊕ Pair) ↪ C) (x : C) :
    x ∈ occupied e ↔ ∃ v, e v = x := by simp [occupied]

private theorem occupied_card (e : (Pair ⊕ Pair) ↪ C) : (occupied e).card = 20 := by
  unfold occupied
  rw [card_map, card_univ, desargues_order]

private theorem omitted_card (e : (Pair ⊕ Pair) ↪ C) : (occupied e)ᶜ.card = 10 := by
  rw [Finset.card_compl, occupied_card, ZMod.card]

private theorem omits_neighbors (S : Finset C) (hzero : 0 ∉ S)
    (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 6)
    (e : desargues ↪g SimpleGraph.addCayley (S : Set C)) :
    ∀ x, (∑ s ∈ S, indicator (occupied e.toEmbedding)ᶜ (x + s)) +
      3 * indicator (occupied e.toEmbedding)ᶜ x = 3 := by
  let U := occupied e.toEmbedding
  let W := Uᶜ
  let n (x : C) := ∑ s ∈ S, indicator W (x + s)
  have hnU (x : C) (hx : x ∈ U) : n x = 3 := by
    obtain ⟨v, rfl⟩ := (mem_occupied _ _).mp hx
    let T := S.filter fun s => e v + s ∈ U
    have hT : T.card = 3 := by
      rw [← desargues_degree v, eq_comm]
      apply card_bij (fun w _ => e w - e v)
      · intro w hw
        have hadj := (mem_filter.mp hw).2
        refine mem_filter.mpr ⟨(cayley_adj S hzero hneg _ _).mp (e.map_adj_iff.mpr hadj), ?_⟩
        rw [add_sub_cancel]
        exact (mem_occupied _ _).mpr ⟨w, rfl⟩
      · intro a _ b _ hab
        exact e.injective (sub_left_injective hab)
      · intro s hs
        obtain ⟨w, hw⟩ := (mem_occupied _ _).mp (mem_filter.mp hs).2
        change e w = e v + s at hw
        have hdiff : e w - e v = s := by rw [hw, add_comm, add_sub_cancel_right]
        exact ⟨w, mem_filter.mpr ⟨mem_univ _, e.map_adj_iff.mp
          ((cayley_adj S hzero hneg _ _).mpr (hdiff.symm ▸ (mem_filter.mp hs).1))⟩, hdiff⟩
    have hcount : n (e v) + T.card = S.card := by
      rw [card_eq_sum_ones T, Finset.sum_filter]
      change (∑ s ∈ S, indicator W (e v + s)) +
        (∑ s ∈ S, if e v + s ∈ U then 1 else 0) = S.card
      rw [← Finset.sum_add_distrib, card_eq_sum_ones S]
      apply sum_congr rfl
      intro s _
      by_cases hs : e v + s ∈ U <;> simp [indicator, W, hs]
    change n (e v) = 3
    omega
  have htotal : (∑ x : C, n x) = 60 := by
    change (∑ x : C, ∑ s ∈ S, indicator W (x + s)) = _
    rw [Finset.sum_comm]
    have shift (s : C) : (∑ x : C, indicator W (x + s)) = W.card :=
      (Equiv.sum_comp (Equiv.addRight s) (indicator W)).trans (indicator_sum W)
    simp only [shift]
    change (∑ _s ∈ S, (occupied e.toEmbedding)ᶜ.card) = _
    rw [omitted_card, sum_const, hS]
    decide
  have sumU : (∑ x ∈ U, n x) = 60 := by
    calc
      _ = ∑ _x ∈ U, 3 := sum_congr rfl hnU
      _ = 60 := by rw [sum_const, occupied_card]; decide
  have hnW (x : C) (hx : x ∈ W) : n x = 0 := by
    have hw : (∑ x ∈ W, n x) = 0 := by
      have hh := sum_add_sum_compl U n
      change (∑ x ∈ U, n x) + (∑ x ∈ W, n x) = _ at hh
      omega
    have hle : n x ≤ ∑ y ∈ W, n y := single_le_sum (fun _ _ => Nat.zero_le _) hx
    omega
  intro x
  change n x + 3 * indicator W x = 3
  by_cases h : x ∈ U
  · simp [hnU x h, indicator, W, h]
  · have hw : x ∈ W := mem_compl.mpr h
    simp [hnW x hw, indicator, hw]


private theorem neg_moves_upper : ∀ x : C, 0 < x.val → x.val < 15 → 15 < (-x).val := by
  decide +kernel

private theorem neg_moves_lower : ∀ x : C, 15 < x.val → 0 < (-x).val ∧ (-x).val < 15 := by
  decide +kernel

private theorem inverse_pairs (S : Finset C) (hzero : 0 ∉ S)
    (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 6) :
    ∃ a b c : C, (0 < a.val ∧ a.val < 15) ∧ (0 < b.val ∧ b.val < 15) ∧
      (0 < c.val ∧ c.val < 15) ∧
      S = ({a, b, c} : Finset C) ∪ ({a, b, c} : Finset C).map (Equiv.neg C).toEmbedding ∧
      ∀ g : C → K, (∑ s ∈ S, g s) = g a + g (-a) + (g b + g (-b)) + (g c + g (-c)) := by
  let P := S.filter fun s => s.val < 15
  let M := P.map (Equiv.neg C).toEmbedding
  let J := S.filter fun s => s.val = 15
  have lower (x : C) (hx : x ∈ P) : 0 < x.val ∧ x.val < 15 :=
    ⟨Nat.pos_of_ne_zero fun h => hzero (((ZMod.val_eq_zero x).mp h) ▸ (mem_filter.mp hx).1),
      (mem_filter.mp hx).2⟩
  have hM (x : C) (hx : x ∈ M) : x ∈ S ∧ 15 < x.val := by
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact ⟨hneg _ (mem_filter.mp hy).1, neg_moves_upper _ (lower _ hy).1 (lower _ hy).2⟩
  have partition : S = (P ∪ M) ∪ J := by
    ext x
    simp only [mem_union]
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun h => h.elim
      (fun hx => (mem_filter.mp hx).1) (fun hx => (hM _ hx).1)) (fun hx => (mem_filter.mp hx).1)⟩
    rcases lt_trichotomy x.val 15 with h | h | h
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hx, h⟩))
    · exact Or.inr (mem_filter.mpr ⟨hx, h⟩)
    · exact Or.inl (Or.inr (mem_map.mpr ⟨-x,
        mem_filter.mpr ⟨hneg _ hx, (neg_moves_lower _ h).2⟩, neg_neg _⟩))
  have hd : Disjoint P M := disjoint_left.mpr fun x hx hy =>
    (Nat.not_lt_of_ge (hM x hy).2.le) (lower x hx).2
  have hj : Disjoint (P ∪ M) J := disjoint_left.mpr fun x hx hy => by
    have he := (mem_filter.mp hy).2
    rcases mem_union.mp hx with h | h
    · exact (Nat.ne_of_lt (lower x h).2) he
    · exact (Nat.ne_of_gt (hM x h).2) he
  have hj' : J.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
    ZMod.val_injective _ ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hm : M.card = P.card := card_map _
  have ht := congrArg Finset.card partition
  rw [hS, card_union_of_disjoint hj, card_union_of_disjoint hd, hm] at ht
  have hJ : J = ∅ := card_eq_zero.mp (by omega)
  rw [hJ, union_empty] at partition
  obtain ⟨a, b, c, hab, hac, hbc, hP⟩ := card_eq_three.mp (show P.card = 3 by omega)
  refine ⟨a, b, c, lower _ (by simp [hP]), lower _ (by simp [hP]), lower _ (by simp [hP]),
    by simpa [M, hP] using partition, fun g => ?_⟩
  rw [partition, sum_union hd]
  change (∑ s ∈ P, g s) + ∑ s ∈ P.map (Equiv.neg C).toEmbedding, g s = _
  rw [sum_map, hP]
  simp [hab, hac, hbc]
  ac_rfl

private def modTwo : C →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 30) (ZMod 2)).toAddMonoidHom
private def modFive : C →+ ZMod 5 := (ZMod.castHom (by decide : 5 ∣ 30) (ZMod 5)).toAddMonoidHom
private def modThree : C →+ ZMod 3 := (ZMod.castHom (by decide : 3 ∣ 30) (ZMod 3)).toAddMonoidHom

private theorem fiber_two_small : ∀ r : ZMod 2,
    (univ.filter fun x : C => modTwo x = r).card < 20 := by decide +kernel

private theorem fiber_five_small : ∀ r : ZMod 5,
    (univ.filter fun x : C => modFive x = r).card < 20 := by decide +kernel

private theorem mod_two_zero : ∀ x : C, modTwo x = 0 ↔ x.val % 2 = 0 := by decide +kernel
private theorem mod_five_zero : ∀ x : C, modFive x = 0 ↔ x.val % 5 = 0 := by decide +kernel

private theorem constant_of_steps {B : Type*} [AddGroup B] (q : C →+ B) (S : Finset C)
    (hzero : 0 ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hkill : ∀ s ∈ S, q s = 0)
    (e : desargues ↪g SimpleGraph.addCayley (S : Set C)) :
    ∃ r, ∀ v, q (e v) = r := by
  have edge {v w} (h : desargues.Adj v w) : q (e v) = q (e w) := by
    have key := hkill _ ((cayley_adj S hzero hneg _ _).mp (e.map_adj_iff.mpr h))
    rw [map_sub, sub_eq_zero] at key
    exact key.symm
  obtain ⟨left, right⟩ := constant_along_parts (fun v => q (e v))
    (fun _ _ _ h h' => (edge h).trans (edge h'))
  let a : Pair := ⟨{0, 1}, by decide⟩
  let b : Pair := ⟨{2, 3}, by decide⟩
  have hab : desargues.Adj (.inl a) (.inr b) := by decide
  refine ⟨q (e (.inl a)), ?_⟩
  intro v
  cases v with
  | inl x => exact left x a
  | inr x => exact (right x b).trans (edge hab).symm

private theorem step_survives {B : Type*} [AddGroup B] [DecidableEq B] (q : C →+ B)
    (hsmall : ∀ r, (univ.filter fun x : C => q x = r).card < 20)
    (S : Finset C) (hzero : 0 ∉ S) (hneg : ∀ s ∈ S, -s ∈ S)
    (e : desargues ↪g SimpleGraph.addCayley (S : Set C)) : ∃ s ∈ S, q s ≠ 0 := by
  by_contra! h
  obtain ⟨r, hr⟩ := constant_of_steps q S hzero hneg h e
  have hb : occupied e.toEmbedding ⊆ univ.filter (fun x => q x = r) := by
    intro x hx
    obtain ⟨v, rfl⟩ := (mem_occupied _ _).mp hx
    exact mem_filter.mpr ⟨mem_univ _, hr v⟩
  have hc := card_le_card hb
  rw [occupied_card] at hc
  exact (hsmall r).not_ge hc

private theorem paired_generation {B : Type*} [AddGroup B] (q : C →+ B)
    (S : Finset C) (a b c : C)
    (hp : S = ({a, b, c} : Finset C) ∪ ({a, b, c} : Finset C).map (Equiv.neg C).toEmbedding)
    (hs : ∃ s ∈ S, q s ≠ 0) : q a ≠ 0 ∨ q b ≠ 0 ∨ q c ≠ 0 := by
  by_contra! h
  obtain ⟨s, hs, hne⟩ := hs
  rw [hp] at hs
  rcases mem_union.mp hs with hs | hs
  · simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> tauto
  · obtain ⟨t, ht, rfl⟩ := mem_map.mp hs
    change q (-t) ≠ 0 at hne
    rw [map_neg, neg_ne_zero] at hne
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> tauto


private theorem mod_three_fiber_card : ∀ r : ZMod 3,
    (univ.filter fun x : C => modThree x = r).card = 10 := by decide +kernel

private theorem mod_three_projection : ∀ x y : C, modThree x = modThree y ↔ 10 * x = 10 * y := by
  decide +kernel

private theorem omitted_fiber (W : Finset C) (hW : W.card = 10)
    (hperiod : ∀ x, indicator W x = indicator W (10 * x)) :
    ∃ w : C, w ∈ W ∧ ∀ x, x ∈ W ↔ modThree x = modThree w := by
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < W.card)
  let T := univ.filter fun x => modThree x = modThree w
  have hsub : T ⊆ W := by
    intro x hx
    have he := (mod_three_projection x w).mp (mem_filter.mp hx).2
    have hn := (hperiod x).trans (he ▸ (hperiod w).symm)
    by_contra hh
    simp [indicator, hh, hw] at hn
  have heq : T = W := eq_of_subset_of_card_le hsub (by rw [hW, mod_three_fiber_card])
  exact ⟨w, hw, fun x => by rw [← heq]; simp [T]⟩

private theorem avoid_same_coset : ∀ a b c r : ZMod 3,
    a ≠ r → b ≠ r → c ≠ r → a ≠ b → b ≠ c → a = c := by decide +kernel

private theorem occupied_petersen (S : Finset C) (hzero : 0 ∉ S)
    (hneg : ∀ s ∈ S, -s ∈ S)
    (e : desargues ↪g SimpleGraph.addCayley (S : Set C))
    (heq : ∀ x, (∑ s ∈ S, indicator (occupied e.toEmbedding)ᶜ (x + s)) +
      3 * indicator (occupied e.toEmbedding)ᶜ x = 3)
    (w : C) (hw : ∀ x, x ∈ (occupied e.toEmbedding)ᶜ ↔ modThree x = modThree w) :
    False := by
  let U := occupied e.toEmbedding
  let G := SimpleGraph.addCayley (S : Set C)
  have occ (x : C) : x ∈ U ↔ modThree x ≠ modThree w := by
    simpa [U, mem_compl] using not_congr (hw x)
  have steps (s : C) (hs : s ∈ S) : modThree s ≠ 0 := by
    intro h
    have hw' := heq w
    have hmem := (hw (w + s)).mpr (by rw [map_add, h, add_zero])
    have hle := single_le_sum (fun _ _ => Nat.zero_le _) hs
      (f := fun t => indicator (occupied e.toEmbedding)ᶜ (w + t))
    rw [show indicator (occupied e.toEmbedding)ᶜ (w + s) = 1 by simp [indicator, hmem]] at hle
    rw [show indicator (occupied e.toEmbedding)ᶜ w = 1 by simp [indicator, (hw w).mpr rfl]] at hw'
    omega
  have diff {a b : Pair ⊕ Pair} (h : desargues.Adj a b) : modThree (e a) ≠ modThree (e b) := by
    have hs := steps _ ((cayley_adj S hzero hneg _ _).mp (e.map_adj_iff.mpr h))
    rwa [map_sub, sub_ne_zero, ne_comm] at hs
  have avoid (a : Pair ⊕ Pair) : modThree (e a) ≠ modThree w :=
    (occ _).mp ((mem_occupied _ _).mpr ⟨a, rfl⟩)
  have parts := constant_along_parts (fun v => modThree (e v))
    (fun a b c hab hbc => avoid_same_coset _ _ _ _ (avoid a) (avoid b) (avoid c)
      (diff hab) (diff hbc))
  let root : Pair := ⟨{0, 1}, by decide⟩
  let E : Pair ↪ C := (Function.Embedding.inl : Pair ↪ Pair ⊕ Pair).trans e.toEmbedding
  let x := E root
  let L := (univ : Finset Pair).map E
  have leftFib : L = univ.filter (fun z => modThree z = modThree x) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a, _, rfl⟩ := mem_map.mp hz
      exact mem_filter.mpr ⟨mem_univ _, parts.1 a root⟩
    · rw [mod_three_fiber_card, card_map, card_univ, card_pair]
  have represent (z : C) (hz : modThree z = modThree x) : ∃ a : Pair, E a = z := by
    obtain ⟨a, _, ha⟩ := mem_map.mp (leftFib.symm ▸ mem_filter.mpr ⟨mem_univ z, hz⟩)
    exact ⟨a, ha⟩
  let R (v z : C) := v ≠ z ∧ ¬ ∃ u ∈ U, G.Adj v u ∧ G.Adj z u
  have recovered (a b : Pair) : R (E a) (E b) ↔ Petersen.Adj a b := by
    have hcommon : (∃ u ∈ U, G.Adj (E a) u ∧ G.Adj (E b) u) ↔ shareNeighbor a b := by
      constructor
      · rintro ⟨u, hu, hau, hbu⟩
        obtain ⟨v, rfl⟩ := (mem_occupied _ _).mp hu
        have ha : desargues.Adj (.inl a) v := e.map_adj_iff.mp hau
        have hb : desargues.Adj (.inl b) v := e.map_adj_iff.mp hbu
        cases v with
        | inl v => exact False.elim ha
        | inr v => exact ⟨v, ha, hb⟩
      · rintro ⟨v, ha, hb⟩
        exact ⟨e (.inr v), (mem_occupied _ _).mpr ⟨.inr v, rfl⟩, e.map_adj_iff.mpr ha,
          e.map_adj_iff.mpr hb⟩
    exact (show E a ≠ E b ∧ _ ↔ a ≠ b ∧ ¬ shareNeighbor a b by rw [hcommon, E.injective.ne_iff]).trans
      (petersen_recovered a b).symm
  have translate (v z t : C) (ht : modThree t = 0) (h : R v z) : R (v + t) (z + t) := by
    refine ⟨fun he => h.1 (add_right_cancel he), ?_⟩
    rintro ⟨u, hu, hv, hz⟩
    have du (y : C) : u - t - y = u - (y + t) := by ring
    have adj (y : C) (hy : G.Adj (y + t) u) : G.Adj y (u - t) := by
      rw [cayley_adj S hzero hneg] at hy ⊢
      rwa [du]
    have hu' : u - t ∈ U := by
      rw [occ, map_sub, ht, sub_zero]
      exact (occ _).mp hu
    exact h.2 ⟨u - t, hu', adj _ hv, adj _ hz⟩
  obtain ⟨a, b, c, hab, hac, hbc, hneigh⟩ := card_eq_three.mp (petersen_degree root)
  have neighbors (v : Pair) (hv : v ∈ ({a, b, c} : Finset Pair)) : R x (E v) :=
    (recovered root v).mpr (mem_filter.mp (hneigh.symm ▸ hv)).2
  have Ra := neighbors a (by simp)
  let s := E a - x
  have hselect : ∃ d : Pair, R x (E d) ∧ E d ≠ E a ∧ E d ≠ x - s := by
    by_cases hb : E b = x - s
    · exact ⟨c, neighbors c (by simp), E.injective.ne hac.symm,
        fun h => hbc (E.injective (hb.trans h.symm))⟩
    · exact ⟨b, neighbors b (by simp), E.injective.ne hab.symm, hb⟩
  obtain ⟨d, Rd, hda, hds⟩ := hselect
  let t := E d - x
  have hs0 : modThree s = 0 := by
    change modThree (E a - x) = 0
    rw [map_sub, sub_eq_zero]
    exact parts.1 a root
  have ht0 : modThree t = 0 := by
    change modThree (E d - x) = 0
    rw [map_sub, sub_eq_zero]
    exact parts.1 d root
  have hsa : x + s = E a := by dsimp [s]; abel
  have htd : x + t = E d := by dsimp [t]; abel
  let y := x + s + t
  have hy : modThree y = modThree x := by dsimp [y]; rw [map_add, map_add, hs0, ht0, add_zero, add_zero]
  obtain ⟨v, hv⟩ := represent y hy
  have hrv : R (E a) (E v) := by
    have h := translate x (E d) s hs0 Rd
    rwa [hsa, ← htd, show x + t + s = y by dsimp [y]; abel, ← hv] at h
  have hrd : R (E d) (E v) := by
    have h := translate x (E a) t ht0 Ra
    rw [htd, ← hsa] at h
    exact hv.symm ▸ h
  have hrvne : root ≠ v := by
    intro he
    have hy' : x + s + t = x := hv.symm.trans (congrArg E he.symm)
    apply hds
    rw [← htd]
    linear_combination hy'
  have he := petersen_common_unique root v hrvne a d
    ((recovered root a).mp Ra) ((recovered a v).mp hrv).symm
    ((recovered root d).mp Rd) ((recovered d v).mp hrd).symm
  exact hda (congrArg E he.symm)

private theorem cyclic_exclusion (S : Finset C) (hzero : 0 ∉ S)
    (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 6)
    (e : desargues ↪g SimpleGraph.addCayley (S : Set C)) : False := by
  obtain ⟨a, b, c, ha, hb, hc, hp, hsum⟩ := inverse_pairs S hzero hneg hS
  have h₂ := paired_generation modTwo S a b c hp
    (step_survives modTwo fiber_two_small S hzero hneg e)
  have h₅ := paired_generation modFive S a b c hp
    (step_survives modFive fiber_five_small S hzero hneg e)
  have hg : generatingTriple a b c := by
    change (modTwo a ≠ 0 ∨ modTwo b ≠ 0 ∨ modTwo c ≠ 0) at h₂
    change (modFive a ≠ 0 ∨ modFive b ≠ 0 ∨ modFive c ≠ 0) at h₅
    exact ⟨h₂.imp (mt (mod_two_zero a).mpr) (Or.imp (mt (mod_two_zero b).mpr)
      (mt (mod_two_zero c).mpr)), h₅.imp (mt (mod_five_zero a).mpr)
      (Or.imp (mt (mod_five_zero b).mpr) (mt (mod_five_zero c).mpr))⟩
  have heq := omits_neighbors S hzero hneg hS e
  have hperiod := paired_complement_periodic S _ (omitted_card e.toEmbedding)
    heq a b c ha hb hc hg hsum
  obtain ⟨w, _, hw⟩ := omitted_fiber _ (omitted_card e.toEmbedding) hperiod
  exact occupied_petersen S hzero hneg e heq w hw

/-- No order-30 abelian Cayley graph of degree six contains an induced Desargues graph. -/
theorem result (A : Type*) [AddCommGroup A] [Finite A] (hA : Nat.card A = 30)
    (S : Finset A) (hzero : 0 ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 6) :
    IsEmpty (desargues ↪g SimpleGraph.addCayley (S : Set A)) := by
  obtain ⟨φ⟩ := cyclic_equiv hA
  let T := S.map φ.toEquiv.toEmbedding
  have memT (v : A) : φ v ∈ T ↔ v ∈ S := by simp [T]
  have hTzero : 0 ∉ T := by simpa only [map_zero] using (mt (memT 0).mp hzero)
  have hTneg (t : C) (ht : t ∈ T) : -t ∈ T := by
    obtain ⟨v, hv, rfl⟩ := mem_map.mp ht
    change -(φ v) ∈ T
    exact (map_neg φ v) ▸ (memT (-v)).mpr (hneg v hv)
  have hTcard : T.card = 6 := by rw [card_map, hS]
  refine ⟨fun e => cyclic_exclusion T hTzero hTneg hTcard ?_⟩
  refine ⟨e.toEmbedding.trans φ.toEquiv.toEmbedding, ?_⟩
  intro v w
  change (SimpleGraph.addCayley (T : Set C)).Adj (φ (e v)) (φ (e w)) ↔ desargues.Adj v w
  rw [cayley_adj T hTzero hTneg, ← map_sub, memT, ← cayley_adj S hzero hneg, e.map_adj_iff]

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues
