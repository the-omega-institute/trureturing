/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/Sufficiency
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/Sufficiency
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Das Problem 7.1 sufficiency, conditional only on explicit arithmetic and action bridges. -/

import D5.S3.FiniteGroups.NormalSubgroupOrders.Construction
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

/-- The separate action-lifting obligation. It asks for the order-q
fixed-point-free lift and the irreducible residue action required by the
construction. -/
def ActionBridge : Prop :=
  ∀ (n : ℕ), ∀ w : PrimeWitness n,
    Nonempty (LayerAction w.p w.q w.k w.f w.hk)

/-- Given the explicit prime witness and its genuine LayerAction, the
construction yields Das's conclusion at the exact unrestricted order. -/
theorem sufficiency_of_prime_witness
    {n : ℕ} (w : PrimeWitness n)
    (data : LayerAction w.p w.q w.k w.f w.hk) :
    DasConclusion n := by
  obtain ⟨G, hGcard, hGcyc, hGD⟩ := exists_group_of_layer_action
    w.hp w.hq w.hpq w.hb w.hr w.hm w.hcop data
  exact ⟨G, hGcard.trans w.order_eq.symm, hGcyc, hGD⟩

/-- The full Problem 7.1 sufficiency follows once the published arithmetic
bridge and the independent action-lifting bridge are both supplied. -/
theorem sufficiency_of_bridges
    (hprime : PrimeWitnessBridge)
    (haction : ActionBridge) :
    ∀ n : ℕ, 0 < n → DasAntecedent n → DasConclusion n := by
  intro n hn hnon
  obtain ⟨w⟩ := hprime n hn hnon
  obtain ⟨data⟩ := haction n w
  exact sufficiency_of_prime_witness w data

end D5.S3.FiniteGroups.NormalSubgroupOrders
