/- GID: D5/S3/Factorization/ArithmeticalCongruence/Lengths
   generality: G
   mirror-B: D5/B/S3/Factorization/ArithmeticalCongruence/Lengths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Atomic factorizations and attained length extrema of a singular arithmetical congruence monoid. -/

import D5.S3.Factorization.ArithmeticalCongruence.Coordinates
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic

/-! Factorizations in the original congruence monoid, with multiplicities. -/

set_option autoImplicit false

namespace D5.S3.Factorization.ArithmeticalCongruence.Lengths

open Coordinates
open scoped BigOperators

/-- An unordered factorization into atoms of the given congruence monoid. -/
def IsFactorization (a b y : ℕ) (f : Multiset ℕ) : Prop :=
  f.prod = y ∧ ∀ u ∈ f, Atom a b u

def supportLength (f : Multiset ℕ) : ℕ := f.toFinset.card

def ordinaryLength (f : Multiset ℕ) : ℕ := f.card

def maxMultiplicity (f : Multiset ℕ) : ℕ := f.toFinset.sup f.count

private def lengthValues (a b y : ℕ) (length : Multiset ℕ → ℕ) : Set ℕ :=
  {k | ∃ f, IsFactorization a b y f ∧ length f = k}

noncomputable def maxSupport (a b y : ℕ) : ℕ :=
  sSup (lengthValues a b y supportLength)

noncomputable def minLength (a b y : ℕ) : ℕ :=
  sInf (lengthValues a b y ordinaryLength)

noncomputable def minMaxMultiplicity (a b y : ℕ) : ℕ :=
  sInf (lengthValues a b y maxMultiplicity)

variable {a b y : ℕ}

theorem exists_factorization (hy : y = 1 ∨ Nonunit a b y) :
    ∃ f, IsFactorization a b y f := by
  classical
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rcases hy with rfl | hy
    · exact ⟨0, by simp [IsFactorization]⟩
    by_cases hat : Atom a b y
    · exact ⟨{y}, by simpa [IsFactorization] using hat⟩
    have split : ∃ v w, Nonunit a b v ∧ Nonunit a b w ∧ y = v * w := by
      by_contra h
      exact hat ⟨hy, h⟩
    obtain ⟨v, w, hv, hw, rfl⟩ := split
    have hvlt : v < v * w := by
      simpa using Nat.mul_lt_mul_of_pos_left hw.1 (by have := hv.1; omega)
    have hwlt : w < v * w := by
      simpa using Nat.mul_lt_mul_of_pos_right hv.1 (by have := hw.1; omega)
    obtain ⟨f, hprod, hf⟩ := ih v hvlt (Or.inr hv)
    obtain ⟨g, hprod', hg⟩ := ih w hwlt (Or.inr hw)
    exact ⟨f + g, by simp [hprod, hprod'], fun u hu =>
      (Multiset.mem_add.mp hu).elim (hf u) (hg u)⟩

private theorem prod_ne_zero {f : Multiset ℕ} (hf : ∀ u ∈ f, u ≠ 0) :
    f.prod ≠ 0 := by
  induction f using Multiset.induction_on with
  | empty => simp
  | cons u f ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (hf u (by simp)) (ih fun v hv => hf v (by simp [hv]))

theorem factorization_prime_budget {f : Multiset ℕ} {w : ℕ → ℕ}
    (hf : ∀ u ∈ f, u ≠ 0) (hone : w 1 = 0)
    (hmul : ∀ {u v}, u ≠ 0 → v ≠ 0 → w (u * v) = w u + w v) :
    w f.prod = (f.map w).sum := by
  induction f using Multiset.induction_on with
  | empty => simpa using hone
  | cons u f ih =>
    have ht : ∀ v ∈ f, v ≠ 0 := fun v hv => hf v (by simp [hv])
    rw [Multiset.prod_cons, hmul (hf u (by simp)) (prod_ne_zero ht), ih ht,
      Multiset.map_cons, Multiset.sum_cons]

theorem valuation_sum {f : Multiset ℕ} (hf : IsFactorization a b y f) (p : ℕ) :
    (∑ u ∈ f.toFinset, f.count u * u.factorization p) = y.factorization p := by
  rw [← hf.1]
  change (∑ u ∈ f.toFinset, f.count u • u.factorization p) = _
  rw [← Finset.sum_multiset_map_count]
  exact (factorization_prime_budget
    (fun u hu => Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hf.2 u hu).1.1))
    (by simp) (fun hu hv => by rw [Nat.factorization_mul hu hv, Finsupp.add_apply])).symm

theorem weight_sum {f : Multiset ℕ} (hf : IsFactorization a b y f) :
    (∑ u ∈ f.toFinset, f.count u * u.primeFactorsList.length) =
      y.primeFactorsList.length := by
  rw [← hf.1]
  change (∑ u ∈ f.toFinset, f.count u • u.primeFactorsList.length) = _
  rw [← Finset.sum_multiset_map_count]
  exact (factorization_prime_budget
    (fun u hu => Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hf.2 u hu).1.1))
    (by simp) (fun hu hv => by
      simpa using (Nat.perm_primeFactorsList_mul hu hv).length_eq)).symm

theorem weight_pow {x : ℕ} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).primeFactorsList.length = n * x.primeFactorsList.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, (Nat.perm_primeFactorsList_mul (pow_ne_zero _ hx) hx).length_eq,
      List.length_append, ih, Nat.succ_mul]

theorem atom_dvd {f : Multiset ℕ} (hf : IsFactorization a b y f) {u : ℕ}
    (hu : u ∈ f.toFinset) : u ∣ y := by
  rw [← hf.1]
  exact Multiset.dvd_prod (Multiset.mem_toFinset.mp hu)

theorem length_le_weight {f : Multiset ℕ} (hf : IsFactorization a b y f) :
    f.card ≤ y.primeFactorsList.length := by
  rw [← weight_sum hf, ← Multiset.toFinset_sum_count_eq f]
  apply Finset.sum_le_sum
  intro u hu
  have hne : u.primeFactorsList ≠ [] := by
    intro h
    have hp := Nat.prod_primeFactorsList (Nat.ne_of_gt
      (lt_trans Nat.zero_lt_one (hf.2 u (Multiset.mem_toFinset.mp hu)).1.1))
    simp [h] at hp
    have := (hf.2 u (Multiset.mem_toFinset.mp hu)).1.1
    omega
  have hpos : 1 ≤ u.primeFactorsList.length := List.length_pos_iff.mpr hne
  simpa using Nat.mul_le_mul_left (f.count u) hpos

theorem support_le_max {f : Multiset ℕ} (hf : IsFactorization a b y f) :
    supportLength f ≤ maxSupport a b y := by
  apply le_csSup
  · refine ⟨y.primeFactorsList.length, ?_⟩
    intro k hk
    obtain ⟨g, hg, rfl⟩ := hk
    exact g.toFinset_card_le.trans (length_le_weight hg)
  · exact ⟨f, hf, rfl⟩

theorem max_support_attained (hy : y = 1 ∨ Nonunit a b y) :
    ∃ f, IsFactorization a b y f ∧ supportLength f = maxSupport a b y := by
  change sSup (lengthValues a b y supportLength) ∈ lengthValues a b y supportLength
  apply Nat.sSup_mem
  · obtain ⟨f, hf⟩ := exists_factorization hy
    exact ⟨supportLength f, f, hf, rfl⟩
  · refine ⟨y.primeFactorsList.length, ?_⟩
    intro k hk
    obtain ⟨f, hf, rfl⟩ := hk
    exact f.toFinset_card_le.trans (length_le_weight hf)

theorem min_length_attained (hy : y = 1 ∨ Nonunit a b y) :
    ∃ f, IsFactorization a b y f ∧ ordinaryLength f = minLength a b y := by
  change sInf (lengthValues a b y ordinaryLength) ∈ lengthValues a b y ordinaryLength
  obtain ⟨f, hf⟩ := exists_factorization hy
  exact Nat.sInf_mem ⟨ordinaryLength f, f, hf, rfl⟩

theorem min_max_multiplicity_attained (hy : y = 1 ∨ Nonunit a b y) :
    ∃ f, IsFactorization a b y f ∧ maxMultiplicity f = minMaxMultiplicity a b y := by
  change sInf (lengthValues a b y maxMultiplicity) ∈ lengthValues a b y maxMultiplicity
  obtain ⟨f, hf⟩ := exists_factorization hy
  exact Nat.sInf_mem ⟨maxMultiplicity f, f, hf, rfl⟩

theorem min_length_le {f : Multiset ℕ} (hf : IsFactorization a b y f) :
    minLength a b y ≤ ordinaryLength f :=
  csInf_le (OrderBot.bddBelow _) ⟨f, hf, rfl⟩

theorem min_max_multiplicity_le_min_length (hy : y = 1 ∨ Nonunit a b y) :
    minMaxMultiplicity a b y ≤ minLength a b y := by
  obtain ⟨f, hf, hlength⟩ := min_length_attained hy
  have hmin : minMaxMultiplicity a b y ≤ maxMultiplicity f :=
    csInf_le (OrderBot.bddBelow _) ⟨f, hf, rfl⟩
  rw [← hlength]
  exact hmin.trans (Finset.sup_le fun u _ => Multiset.count_le_card u f)

theorem min_max_multiplicity_pos (hy : Nonunit a b y) :
    1 ≤ minMaxMultiplicity a b y := by
  obtain ⟨f, hf, hlength⟩ := min_max_multiplicity_attained (Or.inr hy)
  have hne : f ≠ 0 := by
    intro h
    have hp := hf.1
    simp [h] at hp
    have := hy.1
    omega
  obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hne
  rw [← hlength]
  exact (Multiset.count_pos.mpr hu).trans_le (Finset.le_sup
    (f := f.count) (Multiset.mem_toFinset.mpr hu))

end D5.S3.Factorization.ArithmeticalCongruence.Lengths
