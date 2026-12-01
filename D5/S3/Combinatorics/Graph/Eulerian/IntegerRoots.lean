/- GID: D5/S3/Combinatorics/Graph/Eulerian/IntegerRoots
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Eulerian/IntegerRoots
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset, mathlib/module/Mathlib.Data.Finset.Sort, mathlib/module/Mathlib.Data.Fintype.Perm, mathlib/module/Mathlib.GroupTheory.Perm.Basic, mathlib/module/Mathlib.NumberTheory.Padics.PadicVal.Basic]
   utility: none
   digest: Digraph Eulerian polynomials have no integer roots outside zero and minus one. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Integer roots of digraph Eulerian polynomials

This module is the canonical home of the answer to Question 6.5 of
Kyle Celano, Nicholas Sieger and Sam Spiro, *Eulerian polynomials for digraphs*.
The graph model and labeling sum are from §1 of arXiv:2309.07240v2.
https://arxiv.org/abs/2309.07240v2
https://doi.org/10.5070/C65165026

A paper digraph on n vertices can be transported along any bijection of its
vertices with `Fin n`. Transport of ordered arcs carries their labelings
bijectively by precomposition and preserves the descent count. The paper's
labels 1 through n correspond to `Fin n` by adding one to each label, which
preserves strict order. Thus the evaluation is exactly the paper's sum of
one monomial per labeling. The finite set of ordered arcs allows both
directions between distinct vertices and represents each ordered arc once.
The claim's inequality on the endpoints excludes loops.

The proof expands the sum around 1. For a subset of arcs, relative orders
on its incident vertices give the factorial identity used to bound the
valuation of every nonconstant term. The resulting factorial congruence
excludes all integer evaluations below −1, and the labeling sum is
positive at positive integers.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots

open Finset
open scoped BigOperators Nat

private theorem factorial_term_dvd (p n s r : ℕ) [Fact p.Prime]
    (hr : r ≠ 0) (hs : s ≤ 2 * r)
    (d c e : ℤ) (hcount : c * (s ! : ℤ) = (n ! : ℤ) * e)
    (hd : (3 ≤ p ∧ (p : ℤ) ∣ d) ∨ (p = 2 ∧ (p : ℤ) ^ 2 ∣ d)) :
    (p : ℤ) ^ (padicValNat p (n !) + 1) ∣ c * d ^ r := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hdz : d = 0
  · simp [hdz, hr]
  have hnf : (n ! : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hsf : (s ! : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have he : e ≠ 0 := by
    intro hz
    exact hc ((mul_eq_zero.mp (by simpa [hz] using hcount)).resolve_right hsf)
  have hcountVal := congrArg (padicValInt p) hcount
  rw [padicValInt.mul hc hsf, padicValInt.mul hnf he,
    padicValInt.of_nat, padicValInt.of_nat] at hcountVal
  have hbound : padicValNat p (s !) < r * padicValInt p d := by
    by_cases hsz : s = 0
    · subst s
      simp only [Nat.factorial_zero, ← padicValInt.of_nat, Nat.cast_one, padicValInt.one]
      apply Nat.mul_pos (Nat.pos_of_ne_zero hr)
      rcases hd with ⟨_, hp⟩ | ⟨_, hp⟩
      · have h := (padicValInt_dvd_iff (p := p) 1 d).mp (by simpa using hp)
        omega
      · have h := (padicValInt_dvd_iff (p := p) 2 d).mp hp
        omega
    have hfac := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hsz
    rcases hd with ⟨hp3, hp⟩ | ⟨hp2, hp⟩
    · have hv := (padicValInt_dvd_iff (p := p) 1 d).mp (by simpa using hp)
      have hvone : 1 ≤ padicValInt p d := by omega
      have htwice : 2 * padicValNat p (s !) ≤ (p - 1) * padicValNat p (s !) :=
        Nat.mul_le_mul_right _ (by omega)
      exact lt_of_lt_of_le (by omega : padicValNat p (s !) < r)
        (by simpa using Nat.mul_le_mul_left r hvone)
    · have hv := (padicValInt_dvd_iff (p := p) 2 d).mp hp
      have hvtwo : 2 ≤ padicValInt p d := by omega
      have hsmall : padicValNat p (s !) < 2 * r := by
        simpa [hp2] using lt_of_lt_of_le hfac hs
      exact hsmall.trans_le (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left r hvtwo)
  have hpow (j : ℕ) : padicValInt p (d ^ j) = j * padicValInt p d := by
    induction j with
    | zero => simp [padicValInt.one]
    | succ r ih =>
      rw [pow_succ, padicValInt.mul (pow_ne_zero r hdz) hdz, ih, Nat.succ_mul]
  apply (padicValInt_dvd_iff (p := p) _ _).mpr
  right
  rw [padicValInt.mul hc (pow_ne_zero _ hdz), hpow r]
  omega

private theorem exists_relevant_prime (k : ℕ) (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧
      ((3 ≤ p ∧ (p : ℤ) ∣ -(k : ℤ) - 1) ∨
       (p = 2 ∧ (p : ℤ) ^ 2 ∣ -(k : ℤ) - 1)) := by
  have hsign : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [hsign]
  by_cases hfour : 4 ∣ k + 1
  · refine ⟨2, Nat.prime_two, Or.inr ⟨rfl, ?_⟩⟩
    have hd : (4 : ℤ) ∣ ((k + 1 : ℕ) : ℤ) := by exact_mod_cast hfour
    have ht : ((2 : ℕ) : ℤ) ^ 2 = 4 := by decide
    rw [ht]
    exact dvd_neg.mpr hd
  let oddPart := if 2 ∣ k + 1 then (k + 1) / 2 else k + 1
  have hOdd : ¬ 2 ∣ oddPart := by
    dsimp [oddPart]
    split
    · intro h
      have hprod := Nat.mul_dvd_mul_left 2 h
      have hdiv := Nat.mul_div_cancel' ‹2 ∣ k + 1›
      exact hfour (by simpa [hdiv] using hprod)
    · assumption
  have hbig : 3 ≤ oddPart := by
    by_cases ht : 2 ∣ k + 1
    · simp only [oddPart, ite_eq_left ht] at hOdd ⊢
      omega
    · simpa [oddPart, ht] using (show 3 ≤ k + 1 by omega)
  have hdiv : oddPart ∣ k + 1 := by
    dsimp [oddPart]
    split
    · exact Nat.div_dvd_of_dvd (by assumption)
    · rfl
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := oddPart) (by omega)
  have hp2 := hp.two_le
  have hpne : p ≠ 2 := by
    rintro rfl
    exact hOdd hpd
  refine ⟨p, hp, Or.inl ⟨by omega, dvd_neg.mpr ?_⟩⟩
  exact_mod_cast hpd.trans hdiv

noncomputable section
open Classical

private abbrev Labeling (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

private theorem card_labelings (V : Type*) [Fintype V] :
    Fintype.card (Labeling V) = (Fintype.card V)! :=
  (Fintype.card_congr (Equiv.equivCongr (Equiv.refl V) (Fintype.equivFin V).symm)).trans
    Fintype.card_perm

private def endpoints {V : Type*} (E : Finset (V × V)) : Finset V :=
  E.image Prod.fst ∪ E.image Prod.snd

private theorem endpoints_card {V : Type*} (E : Finset (V × V)) :
    (endpoints E).card ≤ 2 * E.card := by
  unfold endpoints
  have h := card_union_le (E.image Prod.fst) (E.image Prod.snd)
  have h₁ := card_image_le (s := E) (f := Prod.fst)
  have h₂ := card_image_le (s := E) (f := Prod.snd)
  omega

private theorem tail_mem {V : Type*} {E : Finset (V × V)} {uv : V × V} (h : uv ∈ E) :
    uv.1 ∈ endpoints E := mem_union_left _ (mem_image_of_mem Prod.fst h)

private theorem head_mem {V : Type*} {E : Finset (V × V)} {uv : V × V} (h : uv ∈ E) :
    uv.2 ∈ endpoints E := mem_union_right _ (mem_image_of_mem Prod.snd h)

private def indicator {V W : Type*} [LT W] (E : Finset (V × V)) (label : V → W) : ℤ :=
  if ∀ uv ∈ E, label uv.2 < label uv.1 then 1 else 0

private def localIndicator {V : Type*} (E : Finset (V × V))
    (label : Labeling ↥(endpoints E)) : ℤ :=
  if ∀ (uv : V × V) (h : uv ∈ E),
    label ⟨uv.2, head_mem h⟩ < label ⟨uv.1, tail_mem h⟩ then 1 else 0

private def fullCount {V : Type*} [Fintype V] (E : Finset (V × V)) : ℤ :=
  ∑ σ : Labeling V, indicator E σ

private theorem factorial_count {V : Type*} [Fintype V] (E : Finset (V × V)) :
    fullCount E * ((endpoints E).card ! : ℤ) =
      ((Fintype.card V)! : ℤ) * ∑ ρ : Labeling ↥(endpoints E), localIndicator E ρ := by
  let s := endpoints E
  let extend (τ : Equiv.Perm ↥s) : Equiv.Perm V :=
    Equiv.Perm.ofSubtype (p := fun x => x ∈ s) τ
  have hcard : Fintype.card (Equiv.Perm ↥s) = s.card ! := by rw [Fintype.card_perm]; simp
  have inner (σ : Labeling V) :
      ∑ τ : Equiv.Perm ↥s, indicator E ((extend τ).trans σ) =
      ∑ ρ : Labeling ↥s, localIndicator E ρ := by
    let image := s.map σ.toEmbedding
    let increasing : Fin (Fintype.card ↥s) ≃o ↥image :=
      image.orderIsoOfFin (by simp [image])
    let ranks : ↥s ≃ Fin (Fintype.card ↥s) :=
      (s.equivMap σ.toEmbedding).trans increasing.symm.toEquiv
    let reindex : Equiv.Perm ↥s ≃ Labeling ↥s :=
      Equiv.equivCongr (Equiv.refl ↥s) ranks
    have hranks (x y : ↥s) : ranks x < ranks y ↔ σ x < σ y := by
      change increasing.symm (s.equivMap σ.toEmbedding x) <
        increasing.symm (s.equivMap σ.toEmbedding y) ↔ _
      rw [OrderIso.lt_iff_lt]
      change (↑(s.equivMap σ.toEmbedding x) : Fin (Fintype.card V)) <
        ↑(s.equivMap σ.toEmbedding y) ↔ _
      simp
    apply Fintype.sum_equiv reindex
    intro τ
    unfold indicator localIndicator
    congr 1
    apply propext
    apply forall_congr'
    intro uv
    apply forall_congr'
    intro huv
    change σ (extend τ uv.2) < σ (extend τ uv.1) ↔
      ranks (τ ⟨uv.2, head_mem huv⟩) < ranks (τ ⟨uv.1, tail_mem huv⟩)
    rw [hranks]
    change σ (Equiv.Perm.ofSubtype τ uv.2) < σ (Equiv.Perm.ofSubtype τ uv.1) ↔ _
    rw [Equiv.Perm.ofSubtype_apply_of_mem τ (head_mem huv),
      Equiv.Perm.ofSubtype_apply_of_mem τ (tail_mem huv)]
  have outer (τ : Equiv.Perm ↥s) :
      ∑ σ : Labeling V, indicator E σ =
      ∑ σ : Labeling V, indicator E ((extend τ).trans σ) := by
    apply Fintype.sum_equiv (Equiv.equivCongr (extend τ) (Equiv.refl _))
    intro σ
    congr 1
    funext v
    simp
  calc
    fullCount E * (s.card ! : ℤ) =
        ∑ τ : Equiv.Perm ↥s, ∑ σ : Labeling V, indicator E σ := by
      rw [← hcard]
      simp [fullCount, mul_comm]
    _ = ∑ τ : Equiv.Perm ↥s, ∑ σ : Labeling V, indicator E ((extend τ).trans σ) :=
      sum_congr rfl fun τ _ => outer τ
    _ = ∑ σ : Labeling V, ∑ τ : Equiv.Perm ↥s, indicator E ((extend τ).trans σ) :=
      sum_comm
    _ = ∑ _σ : Labeling V, ∑ ρ : Labeling ↥s, localIndicator E ρ :=
      sum_congr rfl fun σ _ => inner σ
    _ = ((Fintype.card V)! : ℤ) * ∑ ρ : Labeling ↥s, localIndicator E ρ := by
      simp [card_labelings]


/-- The Eulerian polynomial evaluated at an integer using the original bijective labelings. -/
def eulerianEval {V : Type*} [Fintype V] (E : Finset (V × V)) (t : ℤ) : ℤ :=
  ∑ σ : Labeling V, t ^ (E.filter fun uv => σ uv.2 < σ uv.1).card

private theorem expand {V : Type*} [Fintype V] (E : Finset (V × V)) (t : ℤ) :
    eulerianEval E t = ∑ F ∈ E.powerset, fullCount F * (t - 1) ^ F.card := by
  let weight (σ : Labeling V) (uv : V × V) : ℤ :=
    if σ uv.2 < σ uv.1 then t - 1 else 0
  have pointwise (σ : Labeling V) :
      t ^ (E.filter fun uv => σ uv.2 < σ uv.1).card =
        ∑ F ∈ E.powerset, indicator F σ * (t - 1) ^ F.card := by
    calc
      _ = ∏ uv ∈ E, (1 + weight σ uv) := by
        have hweight (uv : V × V) :
            1 + weight σ uv = if σ uv.2 < σ uv.1 then t else 1 := by
          by_cases h : σ uv.2 < σ uv.1 <;> simp [weight, h]
        simp_rw [hweight]
        simp [Finset.prod_ite]
      _ = ∑ F ∈ E.powerset, ∏ uv ∈ F, weight σ uv := Finset.prod_one_add E
      _ = _ := by
        apply sum_congr rfl
        intro F _
        by_cases h : ∀ uv ∈ F, σ uv.2 < σ uv.1
        · rw [indicator, ite_eq_left h, one_mul]
          exact prod_congr rfl (fun uv huv => by simp [weight, h uv huv]) |>.trans (prod_const _)
        · rw [indicator, ite_eq_right h, zero_mul]
          push Not at h
          obtain ⟨uv, huv, hlt⟩ := h
          exact prod_eq_zero huv (by simp [weight, hlt])
  unfold eulerianEval
  simp_rw [pointwise]
  rw [sum_comm]
  simp_rw [fullCount, sum_mul]

/-- At the indicated integers the Eulerian evaluation is congruent to the number
of labelings, modulo the next greater power of the prime. -/
private theorem dvd_eulerianEval_sub_factorial {V : Type*} [Fintype V]
    (E : Finset (V × V)) (t : ℤ) (p : ℕ) [Fact p.Prime]
    (hp : (3 ≤ p ∧ (p : ℤ) ∣ t - 1) ∨ (p = 2 ∧ (p : ℤ) ^ 2 ∣ t - 1)) :
    (p : ℤ) ^ (padicValNat p ((Fintype.card V)!) + 1) ∣
      eulerianEval E t - ((Fintype.card V)! : ℤ) := by
  have hEmpty : (∅ : Finset (V × V)) ∈ E.powerset := by simp
  have hCount : fullCount (∅ : Finset (V × V)) = ((Fintype.card V)! : ℤ) := by
    simp [fullCount, indicator, card_labelings]
  rw [expand, ← Finset.sum_erase_add _ _ hEmpty]
  simp only [card_empty, pow_zero, mul_one, hCount, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro F hF
  exact factorial_term_dvd p (Fintype.card V) (endpoints F).card F.card
    (fun h => (mem_erase.mp hF).1 (card_eq_zero.mp h)) (endpoints_card F)
    (t - 1) (fullCount F) _ (factorial_count F) hp

/-- Celano–Sieger–Spiro Question 6.5, negative integers below minus one. -/
private theorem eulerianEval_neg_ne_zero {V : Type*} [Fintype V]
    (E : Finset (V × V)) (k : ℕ) (hk : 2 ≤ k) :
    eulerianEval E (-(k : ℤ)) ≠ 0 := by
  obtain ⟨p, hp, hd⟩ := exists_relevant_prime k hk
  let : Fact p.Prime := ⟨hp⟩
  have h := dvd_eulerianEval_sub_factorial E (-(k : ℤ)) p hd
  intro hz
  rw [hz, zero_sub, dvd_neg] at h
  have hval := (padicValInt_dvd_iff (p := p) _ _).mp h
  rw [padicValInt.of_nat] at hval
  rcases hval with hzero | hle
  · exact Nat.factorial_ne_zero _ (by exact_mod_cast hzero)
  · omega

/-- Every integer root of the digraph Eulerian polynomial is zero or minus one. -/
private theorem eulerianEval_integer_root {V : Type*} [Fintype V]
    (E : Finset (V × V)) (t : ℤ) (ht : eulerianEval E t = 0) :
    t = 0 ∨ t = -1 := by
  by_cases hpos : 0 < t
  · have h : 0 < eulerianEval E t := by
      unfold eulerianEval
      apply Finset.sum_pos
      · intro σ _
        exact pow_pos hpos _
      · exact ⟨Fintype.equivFin V, mem_univ _⟩
    omega
  by_cases hsmall : t ≤ -2
  · have hneg : t = -(t.natAbs : ℤ) := by omega
    rw [hneg] at ht
    exact False.elim (eulerianEval_neg_ne_zero E t.natAbs (by omega) ht)
  omega

/-- Question 6.5 asks whether some finite loopless digraph has an integer
root outside zero and minus one. -/
def claim : Prop :=
  ∃ (n : ℕ) (E : Finset (Fin n × Fin n)) (t : ℤ),
    (∀ uv ∈ E, uv.1 ≠ uv.2) ∧ t ≠ 0 ∧ t ≠ -1 ∧ eulerianEval E t = 0

/-- The answer to Question 6.5 is negative at every finite order. -/
theorem result : ¬ claim := by
  rintro ⟨n, E, t, _, hzero, hnegOne, hroot⟩
  exact (eulerianEval_integer_root E t hroot).elim hzero hnegOne

end

end D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots

#print axioms D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots.result
