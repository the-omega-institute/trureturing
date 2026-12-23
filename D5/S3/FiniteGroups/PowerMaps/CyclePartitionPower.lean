/- GID: D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/PowerMaps/CyclePartitionPower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive powers split cycles by the gcd rule on the original support, including newly fixed points. -/

/-
admission_basis: escape-witness
Preregistration: #41510, Supporting Lean claims (positive powers on the original support).
escape_witness: cycleParts_pow_on_support
For a cycle of length l, cycleParts_pow_of_isCycle proves that its positive
d-th power has gcd(l,d) parts of length l / gcd(l,d) on the original support.
The identity-power case yields singleton parts. In the other case the powered
minimal periods fix the common part size and the support cardinality fixes
the multiplicity. Disjoint-cycle induction adds these multisets and tracks
the loss of support. parts_partition_pow uses that equality to add the
original fixed points and obtain the full partition.

proof_shape: content
  cycleParts_pow_of_isCycle → cycleParts_pow_on_support → parts_partition_pow
The Fin n adapter gcdPowerPartition_finPartition uses parts_partition_pow
by partition extensionality. Its equality supplies the power operation in
BouthatTripathiRandomPairLaw.fixedCount_eq_gcdFixedCount and
BouthatTripathiRandomPairLaw.uniformPairMass_gcdJoint.

proof_shape: bind-only (consumed helpers and adapters)
  gcd_mul_partSize → sum_gcdCycleParts, cycleParts_pow_of_isCycle
  div_gcd_pos → gcdPowerPartition, cycleParts_pow_of_isCycle
  sum_gcdCycleParts → sum_bind_gcdCycleParts → gcdPowerPartition
  minimalPeriod_eq_support_card → cycleParts_pow_of_isCycle
  bind_replicate_one → parts_partition_pow
  gcdPowerPartition_finPartition (partition extensionality using parts_partition_pow)
    → BouthatTripathiRandomPairLaw.fixedCount_eq_gcdFixedCount,
      BouthatTripathiRandomPairLaw.uniformPairMass_gcdJoint,
      BouthatTripathiRandomPairLaw.gcdFixedSubsetCount_endpoints
  parts_eq_nontrivial_add_ones → valid_nontrivialParts, partition_eq_iff_cycleType
  valid_nontrivialParts, partition_eq_iff_cycleType
    → card_partitionFiber_mul_centralizerFactor, finPartition_surjective
  finPartition_eq_iff, centralizerFactor_finPartition
    → BouthatTripathiRandomPairLaw.fixedCount_eq_partitionFixedCount
  nat_card_centralizer_eq_centralizerFactor
    → BouthatTripathiRandomPairLaw.nat_card_fixedPoints_translation_pow
  card_partitionFiber_mul_centralizerFactor
    → BouthatTripathiRandomPairLaw.card_partitionFiber_div_factorial
  finPartition_surjective → BouthatTripathiRandomPairLaw.partitionsOfPair_surjective
The class-size and realization adapters restore singleton information for
Mathlib's Equiv.Perm.card_of_cycleType_mul_eq and
Equiv.Perm.exists_with_cycleType_iff.

Direct frozen D5 dependencies: none.
Utility rationale. The gcd split and the class identities are uniform over
finite carriers, partitions and exponents. They supply symbolic identities
without finite-instance certificates, checkers or numerical premises.
-/

import Mathlib.Data.Multiset.Bind
import Mathlib.GroupTheory.Perm.Centralizer

set_option autoImplicit false

namespace D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower

open Equiv.Perm
open scoped BigOperators Classical

/-- The multiset of parts produced from one cycle of length `l` by the `d`-th power. -/
def gcdCycleParts (d l : ℕ) : Multiset ℕ :=
  Multiset.replicate (Nat.gcd l d) (l / Nat.gcd l d)

private theorem gcd_mul_partSize (d l : ℕ) :
    Nat.gcd l d * (l / Nat.gcd l d) = l := by
  rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left l d)]

private theorem div_gcd_pos {l : ℕ} (hl : 0 < l) (d : ℕ) :
    0 < l / Nat.gcd l d :=
  Nat.div_pos (Nat.gcd_le_left d hl) (Nat.gcd_pos_of_pos_left d hl)

private theorem sum_gcdCycleParts (d l : ℕ) : (gcdCycleParts d l).sum = l := by
  simpa only [gcdCycleParts, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] using
    gcd_mul_partSize d l

private theorem sum_bind_gcdCycleParts (s : Multiset ℕ) (d : ℕ) :
    (s.bind (gcdCycleParts d)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons l s ih =>
    rw [Multiset.cons_bind, Multiset.sum_add, Multiset.sum_cons, sum_gcdCycleParts, ih]

/-- Replace every part by its gcd number of equal parts. -/
def gcdPowerPartition {n : ℕ} (p : n.Partition) (d : ℕ) : n.Partition where
  parts := p.parts.bind (gcdCycleParts d)
  parts_pos := by
    intro k hk
    obtain ⟨l, hl, hk⟩ := Multiset.mem_bind.mp hk
    change k ∈ Multiset.replicate (Nat.gcd l d) (l / Nat.gcd l d) at hk
    rw [Multiset.eq_of_mem_replicate hk]
    exact div_gcd_pos (p.parts_pos hl) d
  parts_sum := (sum_bind_gcdCycleParts p.parts d).trans p.parts_sum

private theorem bind_replicate_one (k d : ℕ) :
    (Multiset.replicate k 1).bind (gcdCycleParts d) = Multiset.replicate k 1 := by
  have hone : gcdCycleParts d 1 = {1} := by simp [gcdCycleParts]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Multiset.replicate_succ, Multiset.cons_bind, hone, ih, Multiset.singleton_add]

section Permutation

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem minimalPeriod_eq_support_card {g : Equiv.Perm α} (hg : g.IsCycle)
    {x : α} (hx : x ∈ g.support) :
    Function.minimalPeriod (g : α → α) x = g.support.card := by
  rw [← hg.orderOf]
  change Function.minimalPeriod (g : α → α) x =
    Function.minimalPeriod (g * ·) (1 : Equiv.Perm α)
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  rw [isPeriodicPt_mul_iff_pow_eq_one]
  change (g : α → α)^[k] x = x ↔ g ^ k = 1
  rw [← Equiv.Perm.coe_pow]
  exact (hg.pow_eq_one_iff' (mem_support.mp hx)).symm

/-- On the support of a single cycle, record all cycles of the power, including singleton parts. -/
private theorem cycleParts_pow_of_isCycle {g : Equiv.Perm α} (hg : g.IsCycle)
    (d : ℕ) (hd : 0 < d) :
    (g ^ d).cycleType + Multiset.replicate (g.support.card - (g ^ d).support.card) 1 =
      gcdCycleParts d g.support.card := by
  have horder : orderOf (g ^ d) = g.support.card / Nat.gcd g.support.card d := by
    rw [orderOf_pow' g hd.ne', hg.orderOf]
  by_cases hsize : g.support.card / Nat.gcd g.support.card d = 1
  · have hpow : g ^ d = 1 := orderOf_eq_one_iff.mp (horder.trans hsize)
    have hgcd : Nat.gcd g.support.card d = g.support.card := by
      simpa only [hsize, Nat.mul_one] using gcd_mul_partSize d g.support.card
    rw [hpow, cycleType_one, support_one, Finset.card_empty, Nat.sub_zero, zero_add,
      gcdCycleParts, hsize, hgcd]
  · have hpow : g ^ d ≠ 1 := fun h => hsize (horder.symm.trans (orderOf_eq_one_iff.mpr h))
    have hsupport : (g ^ d).support = g.support :=
      hg.support_pow_eq_iff.mpr fun h => hpow (orderOf_dvd_iff_pow_eq_one.mp h)
    rw [hsupport, Nat.sub_self, Multiset.replicate_zero, add_zero]
    have hlen (l : ℕ) (hl : l ∈ (g ^ d).cycleType) :
        l = g.support.card / Nat.gcd g.support.card d := by
      rw [cycleType_def] at hl
      obtain ⟨c, hc, hcard⟩ := Multiset.mem_map.mp hl
      rw [← Finset.mem_def] at hc
      change c.support.card = l at hcard
      have hfactor := mem_cycleFactorsFinset_iff.mp hc
      obtain ⟨x, hx⟩ := hfactor.1.nonempty_support
      have hxp : x ∈ (g ^ d).support := mem_support.mpr <| by
        rw [← hfactor.2 x hx]
        exact mem_support.mp hx
      have hperiod : Function.minimalPeriod (c : α → α) x =
          Function.minimalPeriod ((g ^ d : Equiv.Perm α) : α → α) x := by
        apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
        intro k
        change (c : α → α)^[k] x = x ↔ ((g ^ d : Equiv.Perm α) : α → α)^[k] x = x
        rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, cycle_is_cycleOf hx hc,
          cycleOf_pow_apply_self]
      calc
        l = c.support.card := hcard.symm
        _ = Function.minimalPeriod (c : α → α) x :=
          (minimalPeriod_eq_support_card hfactor.1 hx).symm
        _ = Function.minimalPeriod ((g ^ d : Equiv.Perm α) : α → α) x := hperiod
        _ = g.support.card / Nat.gcd g.support.card d := by
          rw [Equiv.Perm.coe_pow, Function.minimalPeriod_iterate_eq_div_gcd hd.ne',
            minimalPeriod_eq_support_card hg (support_pow_le g d hxp)]
    have hrep := Multiset.eq_replicate_card.mpr hlen
    have hsum : g.support.card =
        (g ^ d).cycleType.card * (g.support.card / Nat.gcd g.support.card d) := by
      simpa only [sum_cycleType, hsupport, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
        using congrArg Multiset.sum hrep
    have hcount : (g ^ d).cycleType.card = Nat.gcd g.support.card d :=
      Nat.eq_of_mul_eq_mul_right
        (div_gcd_pos (lt_of_lt_of_le Nat.zero_lt_two hg.two_le_card_support) d)
        (hsum.symm.trans (gcd_mul_partSize d g.support.card).symm)
    rw [gcdCycleParts, hrep, hcount]

/-- The cycles of the power on the original support, with newly fixed points included. -/
theorem cycleParts_pow_on_support (g : Equiv.Perm α) (d : ℕ) (hd : 0 < d) :
    (g ^ d).cycleType + Multiset.replicate (g.support.card - (g ^ d).support.card) 1 =
      g.cycleType.bind (gcdCycleParts d) := by
  induction g using cycle_induction_on with
  | base_one => simp
  | base_cycles g hg =>
    rw [hg.cycleType, Multiset.singleton_bind]
    exact cycleParts_pow_of_isCycle hg d hd
  | induction_disjoint g h hdisj _ ihg ihh =>
    have hpow := hdisj.pow_disjoint_pow d d
    have hg := Finset.card_le_card (support_pow_le g d)
    have hh := Finset.card_le_card (support_pow_le h d)
    have hdiff :
        g.support.card + h.support.card - ((g ^ d).support.card + (h ^ d).support.card) =
          (g.support.card - (g ^ d).support.card) + (h.support.card - (h ^ d).support.card) := by
      omega
    rw [hdisj.commute.mul_pow, hpow.cycleType_mul, hdisj.cycleType_mul,
      hdisj.card_support_mul, hpow.card_support_mul, Multiset.add_bind, ← ihg, ← ihh,
      hdiff, Multiset.replicate_add]
    ac_rfl

/-- The full partition of the power is obtained by the gcd replacement on every part. -/
theorem parts_partition_pow (g : Equiv.Perm α) (d : ℕ) (hd : 0 < d) :
    (g ^ d).partition.parts = g.partition.parts.bind (gcdCycleParts d) := by
  have hcard := Finset.card_le_card (support_pow_le g d)
  have huniv := Finset.card_le_univ g.support
  have hfixed :
      g.support.card - (g ^ d).support.card + (Fintype.card α - g.support.card) =
        Fintype.card α - (g ^ d).support.card := by
    omega
  rw [parts_partition, parts_partition, Multiset.add_bind, bind_replicate_one,
    ← cycleParts_pow_on_support g d hd, add_assoc, ← Multiset.replicate_add, hfixed]

end Permutation

section FullPartition

variable {n : ℕ}

/-- The full cycle partition indexed by `n` via `Fintype.card_fin`. -/
def finPartition (g : Equiv.Perm (Fin n)) : n.Partition where
  parts := g.partition.parts
  parts_pos h := g.partition.parts_pos h
  parts_sum := g.partition.parts_sum.trans (Fintype.card_fin n)

theorem finPartition_eq_iff (g h : Equiv.Perm (Fin n)) :
    finPartition g = finPartition h ↔ g.partition = h.partition := by
  simp only [Nat.Partition.ext_iff, finPartition]

/-- The centralizer factor of a full partition. The factorial of the number of
one-cycles is split off, as in `Equiv.Perm.nat_card_centralizer`. -/
def centralizerFactor {n : ℕ} (p : n.Partition) : ℕ :=
  let cycles := p.parts.filter (fun j => 2 ≤ j)
  (n - cycles.sum).factorial * cycles.prod *
    (∏ j ∈ cycles.toFinset, (cycles.count j).factorial)

theorem centralizerFactor_finPartition (g : Equiv.Perm (Fin n)) :
    centralizerFactor (finPartition g) = centralizerFactor g.partition := by
  simp only [centralizerFactor, finPartition, Fintype.card_fin]

theorem nat_card_centralizer_eq_centralizerFactor {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) :
    Nat.card (Subgroup.centralizer ({g} : Set (Equiv.Perm α))) =
      centralizerFactor g.partition := by
  simpa only [centralizerFactor, Equiv.Perm.filter_parts_partition_eq_cycleType] using
    Equiv.Perm.nat_card_centralizer g

private def nontrivialParts (p : n.Partition) : Multiset ℕ :=
  p.parts.filter (fun j => 2 ≤ j)

private theorem parts_eq_nontrivial_add_ones (p : n.Partition) :
    p.parts =
      nontrivialParts p + Multiset.replicate (n - (nontrivialParts p).sum) 1 := by
  let ones := p.parts.filter (fun j => ¬ 2 ≤ j)
  have hsplit : nontrivialParts p + ones = p.parts :=
    Multiset.filter_add_not (fun j : ℕ => 2 ≤ j) p.parts
  have hones : ones = Multiset.replicate ones.card 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro j hj
    obtain ⟨hjpart, hjlt⟩ := Multiset.mem_filter.mp hj
    have hjpos := p.parts_pos hjpart
    omega
  have hsumOnes : ones.sum = ones.card := by
    calc
      ones.sum = (Multiset.replicate ones.card 1).sum := congrArg Multiset.sum hones
      _ = ones.card := by simp [Multiset.sum_replicate]
  have hsum : (nontrivialParts p).sum + ones.card = n := by
    rw [← hsumOnes, ← Multiset.sum_add, hsplit, p.parts_sum]
  have hcard : ones.card = n - (nontrivialParts p).sum := by omega
  calc
    p.parts = nontrivialParts p + ones := hsplit.symm
    _ = _ := congrArg (fun s => nontrivialParts p + s)
      (hones.trans (congrArg (fun k => Multiset.replicate k 1) hcard))

private theorem valid_nontrivialParts (p : n.Partition) :
    (nontrivialParts p).sum ≤ n ∧ ∀ j ∈ nontrivialParts p, 2 ≤ j := by
  have hsum := congrArg Multiset.sum (parts_eq_nontrivial_add_ones p)
  rw [p.parts_sum, Multiset.sum_add] at hsum
  refine ⟨(Nat.le_add_right _ _).trans_eq hsum.symm, ?_⟩
  intro j hj
  exact (Multiset.mem_filter.mp hj).2

private theorem partition_eq_iff_cycleType (g : Equiv.Perm (Fin n)) (p : n.Partition) :
    finPartition g = p ↔ g.cycleType = nontrivialParts p := by
  have hg : nontrivialParts (finPartition g) = g.cycleType :=
    Equiv.Perm.filter_parts_partition_eq_cycleType
  constructor
  · intro h
    exact hg.symm.trans (congrArg nontrivialParts h)
  · intro h
    apply Nat.Partition.ext
    rw [parts_eq_nontrivial_add_ones (finPartition g), parts_eq_nontrivial_add_ones p, hg, h]

noncomputable def partitionFiber (p : n.Partition) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun g => finPartition g = p

theorem card_partitionFiber_mul_centralizerFactor (p : n.Partition) :
    (partitionFiber p).card * centralizerFactor p = n.factorial := by
  have hfilter : partitionFiber p =
      Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g.cycleType = nontrivialParts p) := by
    ext g
    simp only [partitionFiber, Finset.mem_filter, partition_eq_iff_cycleType]
  have hcard := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) (nontrivialParts p)
  rw [Fintype.card_fin, ite_eq_left (valid_nontrivialParts p)] at hcard
  rw [hfilter]
  exact hcard

/-- Every full partition of n is realized by a permutation of Fin n. -/
theorem finPartition_surjective (n : ℕ) : Function.Surjective (@finPartition n) := by
  intro p
  have hvalid : (nontrivialParts p).sum ≤ Fintype.card (Fin n) ∧
      ∀ j ∈ nontrivialParts p, 2 ≤ j := by
    simpa only [Fintype.card_fin] using valid_nontrivialParts p
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr hvalid
  exact ⟨g, (partition_eq_iff_cycleType g p).mpr hg⟩

/-- The gcd operation agrees with powers of permutations of Fin n. -/
theorem gcdPowerPartition_finPartition {n : ℕ} (g : Equiv.Perm (Fin n)) (d : ℕ)
    (hd : 0 < d) :
    gcdPowerPartition (finPartition g) d = finPartition (g ^ d) := by
  apply Nat.Partition.ext
  exact (parts_partition_pow g d hd).symm

end FullPartition

end D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower
