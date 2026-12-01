/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/Sufficiency
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/Sufficiency
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Das Problem 7.1 sufficiency, conditional on the explicit arithmetic bridge. -/

import D5.S3.FiniteGroups.NormalSubgroupOrders.Construction
import D5.S3.FiniteGroups.NormalSubgroupOrders.ResidueAction
import Mathlib.GroupTheory.Nilpotent

namespace D5.S3.FiniteGroups.NormalSubgroupOrders

open D5.S3.FiniteGroups.SubgroupConjugacyRatio
open D5.S3.FiniteGroups.CyclicPrimePowerAction

set_option autoImplicit false

/-- The exact property-D conclusion in Das's Problem 7.1. -/
def DasConclusion (n : ℕ) : Prop :=
  ∃ G : FiniteGroup, Nat.card G.Carrier = n ∧
    ¬ IsCyclic G.Carrier ∧ PropertyD G.Carrier

/-- The exact antecedent in Problem 7.1. -/
def DasAntecedent (n : ℕ) : Prop :=
  ∃ H : FiniteGroup, Nat.card H.Carrier = n ∧ ¬ Group.IsNilpotent H.Carrier

/-- The arithmetic data delivered by the Pakianathan--Shankar criterion after
negating nilpotent factorization. The field order_eq is the unrestricted
order decomposition, including all extra prime factors in m. -/
structure PrimeWitness (n : ℕ) where
  p : ℕ
  q : ℕ
  k : ℕ
  f : ℕ
  r : ℕ
  b : ℕ
  m : ℕ
  hp : p.Prime
  hq : q.Prime
  hpq : p ≠ q
  residue_order : orderOf (p : ZMod q) = f
  hk : 0 < k
  hb : 0 < b
  hr : r < f
  hm : 0 < m
  hcop : (p ^ (f * k + r) * q ^ b).Coprime m
  order_eq : n = p ^ (f * k + r) * q ^ b * m

/-- The exact sufficiency target, with the arithmetic bridge displayed as a
premise. This prevents the prime witness from being silently assumed. -/
def PrimeWitnessBridge : Prop :=
  ∀ n : ℕ, 0 < n → DasAntecedent n → Nonempty (PrimeWitness n)

/-- An arithmetic witness yields the Das group at the exact, unrestricted order. -/
theorem sufficiency_of_prime_witness {n : ℕ} (w : PrimeWitness n) : DasConclusion n := by
  obtain ⟨data⟩ := exists_layer_action w.hp w.hq w.hpq w.hk
    (Nat.zero_lt_of_lt w.hr).ne' w.residue_order
  obtain ⟨G, hGcard, hGcyc, hGD⟩ := exists_group_of_layer_action
    w.hp w.hq w.hpq w.hb w.hr w.hm w.hcop data
  exact ⟨G, hGcard.trans w.order_eq.symm, hGcyc, hGD⟩

/-- The full Problem 7.1 sufficiency follows from the published arithmetic
bridge. -/
theorem sufficiency_of_prime_witness_bridge
    (hprime : PrimeWitnessBridge) :
    ∀ n : ℕ, 0 < n → DasAntecedent n → DasConclusion n := by
  intro n hn hnon
  obtain ⟨w⟩ := hprime n hn hnon
  exact sufficiency_of_prime_witness w

end D5.S3.FiniteGroups.NormalSubgroupOrders
