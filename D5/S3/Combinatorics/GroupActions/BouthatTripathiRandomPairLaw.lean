/- GID: D5/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw
   generality: G
   mirror-B: D5/B/S3/Combinatorics/GroupActions/BouthatTripathiRandomPairLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The uniform ordered pair has an exact joint law for least-period counts and invariant-subset counts, with explicit marginals. -/

/-
admission_basis: open-problem-resolution (#41510, Tier 1, result)
Preregistration: issue #41510 for Bouthat–Tripathi, arXiv:2508.07463v1,
§5, Problem 1, p. 16 (Random Pair Statistics). The sample is uniform on actual ordered pairs in
S_n × S_n, with x ↦ g₁ x g₂. The result gives the full joint law, the
finite period-window laws and the fixed-k law for 0 ≤ k ≤ n!.

Known overlap. Theorem 2.1 gives the pointwise partition-binomial count of
fixed k-subsets. Section 2.3 and Corollary 2.3 give the pointwise Möbius
formula with summand μ(j/d) z_{λ^[d]} times the indicator λ^[d] = ν^[d].
They use class sizes n!/z_λ and compute the Burnside mean E[F_k].
Blackburn–Britnell–Wildon (arXiv:1102.3934) give the
conjugacy-collision probability, which here is P(A₁ > 0). The registered
target groups the class weights by joint outcome to give event probabilities.
The reviewed sources yielded no explicit cycle index for this two-sided
action or full joint law. Publication priority beyond that scope is unverified.

proof_shape: bind-only with the two supporting theorems supplied
The local translation and coset lemmas give the powered fixed-point table
by group cancellation, coset transport and Mathlib's conjugacy and
centralizer formulas. Product cardinality and finite fiberwise sums give
the weights and pushforward. The outcome equality applies the support
formulas componentwise. Specialization, projection and conjunction then
give the marginals, binomial forms and final statement. In the same
delivery the expanded proof reaches fixedSubsetsEquiv through the
coefficient theorem and cycleParts_pow_on_support through the gcd-power
partition theorem.
escape_witness: none local to this endpoint

Live consumers of the endpoint bindings:
  translation_apply → translation_pow, fixedPoints_translation_eq_leftCoset
  translation_fixed_iff_conj, fixedPoints_translation_eq_leftCoset
    → nat_card_fixedPoints_translation
  translation_pow, nat_card_fixedPoints_translation → nat_card_fixedPoints_translation_pow
  nat_card_fixedPoints_translation_pow → fixedCount_eq_partitionFixedCount
  factorial_cast_ne_zero → card_partitionFiber_div_factorial, sum_partitionPairWeight
  card_partitionFiber_div_factorial, card_pairPartitionFiber
    → card_pairPartitionFiber_div_factorial_sq → uniformPairMass_eq_partitionSum
  uniformPairMass_eq_partitionSum → uniformPairOutcome_eq_partitionSum, sum_partitionPairWeight
  fixedCount_eq_partitionFixedCount → jointStatistics_eq_partitionJointStatistics,
    fixedCount_eq_gcdFixedCount
  jointStatistics_eq_partitionJointStatistics, uniformPairOutcome_eq_partitionSum
    → uniformPairMass_joint_of_powerPartition → uniformPairMass_gcdJoint
  fixedCount_eq_gcdFixedCount → gcdPeriodInversion_eq_periodCount, gcdPeriodInversion_spec
  partitionsOfPair_surjective → gcdPeriodInversion_spec, gcdFixedSubsetCount_endpoints
  gcdPeriodInversion_eq_periodCount → uniformPairMass_periodWindow,
    periodCount_eq_zero_of_factorial_lt, nat_card_translation_fixedSizedSubsets_eq_partitionBinomial
  gcdPeriodInversion_spec → gcdCycleCount_eq_zero_of_factorial_lt,
    periodCount_eq_zero_of_factorial_lt
  gcdCycleCount_eq_zero_of_factorial_lt → gcdFixedSubsetCount_eq_partitionBinomial
  partitionPairWeight_eq_reciprocal → uniformPairMass_gcdJoint_point
  uniformPairMass_gcdJoint → uniformPairMass_gcdJoint_point, uniformPairMass_periodVector,
    uniformPairMass_fixedSubsetVector, uniformPairMass_fixedSubsetCount,
    sum_uniformPairMass_gcdJoint
  fixedSubsetCounts_endpoints → gcdFixedSubsetCount_endpoints
  result consumes the event law, atom and marginal laws, period support,
    both binomial formulas, subset endpoints and both normalizations.

Direct frozen dependency used through the statistics import:
  D5/S1/Descent/FiniteSelfMapConjugacy (cycleLengthMultiplicity)
    statement_id: sha256:c742b70f34e7a16ee1e3906e5ff91627a045b2a35b42ea0d3b3ce18822696ebf
The two support modules are supplied by this delivery.
Utility rationale. The laws, arithmetic tables and boundary identities hold
uniformly in n. Finite sums express the distribution symbolically and no
declaration supplies a bounded computation, checker or numerical reduction.
-/

import D5.S1.Dynamics.PeriodicOrbits.FinitePermutationStatistics
import D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.SetTheory.Cardinal.NatCard

set_option autoImplicit false

namespace D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw

open scoped BigOperators Classical Pointwise
open D5.S1.Dynamics.PeriodicOrbits.FinitePermutationStatistics
open D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower
open D5.S1.Descent.FiniteSelfMapConjugacy (cycleLengthMultiplicity)

section Group

variable {G : Type*} [Group G]

/-- Two-sided translation with the paper's right multiplication convention. -/
def translation (a b : G) : Equiv.Perm G :=
  (Equiv.mulLeft a).trans (Equiv.mulRight b)

private theorem translation_apply (a b x : G) : translation a b x = a * x * b :=
  rfl

/-- Each iterate raises the two translating elements to the same power. -/
theorem translation_pow (a b : G) (d : ℕ) :
    translation a b ^ d = translation (a ^ d) (b ^ d) := by
  induction d with
  | zero =>
      apply Equiv.Perm.ext
      intro x
      simp only [pow_zero, Equiv.Perm.one_apply, translation_apply, one_mul, mul_one]
  | succ d ih =>
      apply Equiv.Perm.ext
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ a, pow_succ' b]
      simp only [translation_apply, mul_assoc]

private theorem translation_fixed_iff_conj {a b x : G} :
    translation a b x = x ↔ x * b⁻¹ * x⁻¹ = a := by
  change a * x * b = x ↔ x * b⁻¹ * x⁻¹ = a
  calc
    a * x * b = x ↔ a * x = x * b⁻¹ := eq_mul_inv_iff_mul_eq.symm
    _ ↔ x * b⁻¹ = a * x := eq_comm
    _ ↔ _ := mul_inv_eq_iff_eq_mul.symm

/-- Left multiplication by a fixed point carries the centralizer onto the fixed set. -/
theorem fixedPoints_translation_eq_leftCoset {a b x₀ : G}
    (hx₀ : translation a b x₀ = x₀) :
    {x : G | translation a b x = x} =
      x₀ • (Subgroup.centralizer ({b} : Set G) : Set G) := by
  apply Set.ext
  intro x
  obtain ⟨c, rfl⟩ := (Equiv.mulLeft x₀).surjective x
  change a * (x₀ * c) * b = x₀ * c ↔
    x₀ * c ∈ x₀ • (Subgroup.centralizer ({b} : Set G) : Set G)
  rw [translation_apply] at hx₀
  have hx₀c : (a * x₀ * b) * c = x₀ * c := congrArg (fun y : G => y * c) hx₀
  rw [mem_leftCoset_iff, inv_mul_cancel_left]
  change a * (x₀ * c) * b = x₀ * c ↔ c ∈ Subgroup.centralizer ({b} : Set G)
  rw [← mul_assoc a x₀ c, mul_assoc (a * x₀) c b, ← hx₀c, mul_assoc (a * x₀) b c,
    mul_right_inj, Subgroup.mem_centralizer_singleton_iff]

open scoped Classical in
/-- The conjugacy test selects the `Nat.card` of the centralizer or zero. -/
theorem nat_card_fixedPoints_translation (a b : G) :
    Nat.card {x : G // translation a b x = x} =
      if IsConj b⁻¹ a then Nat.card (Subgroup.centralizer ({b} : Set G)) else 0 := by
  by_cases h : IsConj b⁻¹ a
  · rw [ite_eq_left h]
    obtain ⟨x₀, h₀⟩ := isConj_iff.mp h
    have hx₀ : translation a b x₀ = x₀ := translation_fixed_iff_conj.mpr h₀
    change Nat.card ↥({x : G | translation a b x = x} : Set G) = _
    rw [fixedPoints_translation_eq_leftCoset hx₀]
    exact Nat.card_congr
      (Subgroup.leftCosetEquivSubgroup (s := Subgroup.centralizer ({b} : Set G)) x₀)
  · rw [ite_eq_right h]
    let : IsEmpty {x : G // translation a b x = x} :=
      ⟨fun x => h (isConj_iff.mpr ⟨x.val, translation_fixed_iff_conj.mp x.property⟩)⟩
    exact Nat.card_of_isEmpty

end Group

noncomputable section

variable {n : ℕ}

abbrev PermutationPair (n : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
abbrev PartitionPair (n : ℕ) := n.Partition × n.Partition

/-- Record both full cycle partitions, in sample order. -/
def partitionsOfPair (g : PermutationPair n) : PartitionPair n :=
  (finPartition g.1, finPartition g.2)

/-- The uniform probability of an event on actual ordered pairs. -/
def uniformPairMass (event : PermutationPair n → Prop) : ℚ :=
  ((Finset.univ.filter event).card : ℚ) / (n.factorial : ℚ) ^ 2

/-- The reciprocal of the centralizer order associated with a full partition. -/
def partitionWeight (p : n.Partition) : ℚ :=
  1 / (centralizerFactor p : ℚ)

def partitionPairWeight (p : PartitionPair n) : ℚ :=
  partitionWeight p.1 * partitionWeight p.2

private theorem factorial_cast_ne_zero (n : ℕ) : (n.factorial : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private theorem card_partitionFiber_div_factorial (p : n.Partition) :
    ((partitionFiber p).card : ℚ) / (n.factorial : ℚ) = partitionWeight p := by
  have hcard := card_partitionFiber_mul_centralizerFactor p
  have hz : centralizerFactor p ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hcard
    exact Nat.factorial_ne_zero n hcard.symm
  unfold partitionWeight
  apply (div_eq_div_iff (factorial_cast_ne_zero n) (Nat.cast_ne_zero.mpr hz)).mpr
  simpa only [Nat.cast_mul, one_mul] using congrArg (fun k : ℕ => (k : ℚ)) hcard

private def pairPartitionFiber (p : PartitionPair n) : Finset (PermutationPair n) :=
  Finset.univ.filter fun g => partitionsOfPair g = p

private theorem card_pairPartitionFiber (p : PartitionPair n) :
    (pairPartitionFiber p).card = (partitionFiber p.1).card * (partitionFiber p.2).card := by
  have hfiber : pairPartitionFiber p = (partitionFiber p.1) ×ˢ (partitionFiber p.2) := by
    ext g
    simp only [pairPartitionFiber, partitionFiber, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product]
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun h => Prod.ext h.1 h.2⟩
  rw [hfiber, Finset.card_product]

private theorem card_pairPartitionFiber_div_factorial_sq (p : PartitionPair n) :
    ((pairPartitionFiber p).card : ℚ) / (n.factorial : ℚ) ^ 2 = partitionPairWeight p := by
  rw [card_pairPartitionFiber, Nat.cast_mul, pow_two, ← div_mul_div_comm]
  simp only [card_partitionFiber_div_factorial, partitionPairWeight]

/-- Group a uniform event by the two input partitions when the event is constant on each fiber. -/
theorem uniformPairMass_eq_partitionSum (event : PermutationPair n → Prop)
    (partitionEvent : PartitionPair n → Prop)
    (h : ∀ g, event g ↔ partitionEvent (partitionsOfPair g)) :
    uniformPairMass event =
      ∑ p ∈ Finset.univ.filter partitionEvent, partitionPairWeight p := by
  let types := Finset.univ.filter partitionEvent
  have hcard : (Finset.univ.filter event).card = ∑ p ∈ types, (pairPartitionFiber p).card := by
    symm
    calc
      _ = (Finset.univ.filter fun g => partitionsOfPair g ∈ types).card :=
        Finset.sum_card_fiberwise_eq_card_filter Finset.univ types partitionsOfPair
      _ = _ := by
        apply congrArg Finset.card
        ext g
        simp only [types, Finset.mem_filter, Finset.mem_univ, true_and, h g]
  rw [uniformPairMass, hcard, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ => card_pairPartitionFiber_div_factorial_sq p

/-- Apply the mixture to any predicate on a partition-determined pair outcome. -/
theorem uniformPairOutcome_eq_partitionSum {Outcome : Type*}
    (outcome : PermutationPair n → Outcome) (partitionOutcome : PartitionPair n → Outcome)
    (h : ∀ g, outcome g = partitionOutcome (partitionsOfPair g)) (event : Outcome → Prop) :
    uniformPairMass (fun g => event (outcome g)) =
      ∑ p ∈ Finset.univ.filter (fun p => event (partitionOutcome p)), partitionPairWeight p :=
  uniformPairMass_eq_partitionSum (fun g => event (outcome g))
    (fun p => event (partitionOutcome p)) (fun g => by rw [h g])

/-- All ordered partition pairs together carry unit mass. -/
theorem sum_partitionPairWeight (n : ℕ) : (∑ p : PartitionPair n, partitionPairWeight p) = 1 := by
  have hmass := uniformPairMass_eq_partitionSum
    (fun _ : PermutationPair n => True) (fun _ : PartitionPair n => True) (fun _ => Iff.rfl)
  have htotal : uniformPairMass (fun _ : PermutationPair n => True) = 1 := by
    simp only [uniformPairMass, Finset.filter_true, Finset.card_univ, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_fin, Nat.cast_mul, pow_two]
    exact div_self (mul_ne_zero (factorial_cast_ne_zero n) (factorial_cast_ne_zero n))
  simpa only [Finset.filter_true] using hmass.symm.trans htotal

/-- The fixed points of the `d`-th power of the paper's permutation of `Sₙ`.
The branch condition uses full cycle partitions, including one-cycles. -/
private theorem nat_card_fixedPoints_translation_pow {n : ℕ} (g₁ g₂ : Equiv.Perm (Fin n)) (d : ℕ) :
    Nat.card {x : Equiv.Perm (Fin n) // (translation g₁ g₂ ^ d) x = x} =
      if (g₁ ^ d).partition = (g₂ ^ d).partition then
        centralizerFactor (g₁ ^ d).partition
      else 0 := by
  have hconj : IsConj (g₂ ^ d)⁻¹ (g₁ ^ d) ↔
      (g₁ ^ d).partition = (g₂ ^ d).partition := by
    calc
      IsConj (g₂ ^ d)⁻¹ (g₁ ^ d) ↔ (g₂ ^ d).cycleType = (g₁ ^ d).cycleType := by
        rw [Equiv.Perm.isConj_iff_cycleType_eq, Equiv.Perm.cycleType_inv]
      _ ↔ IsConj (g₁ ^ d) (g₂ ^ d) :=
        eq_comm.trans Equiv.Perm.isConj_iff_cycleType_eq.symm
      _ ↔ _ := Equiv.Perm.partition_eq_of_isConj
  rw [translation_pow, nat_card_fixedPoints_translation, nat_card_centralizer_eq_centralizerFactor]
  by_cases h : (g₁ ^ d).partition = (g₂ ^ d).partition
  · rw [ite_eq_left (hconj.mpr h), ite_eq_left h, h]
  · rw [ite_eq_right (fun hc => h (hconj.mp hc)), ite_eq_right h]

/-- The arithmetic fixed-point table from two families of powered full partitions.
For input cycle types, the power-partition bridge must identify the partition
of each actual power with the arithmetic splitting of every original part. -/
noncomputable def partitionFixedCount {n : ℕ}
    (leftPowerPartition rightPowerPartition : ℕ → n.Partition) (d : ℕ) : ℕ :=
  if leftPowerPartition d = rightPowerPartition d then centralizerFactor (leftPowerPartition d) else 0

private theorem fixedCount_eq_partitionFixedCount
    (powerPartition : n.Partition → ℕ → n.Partition)
    (hpowers : ∀ (g : Equiv.Perm (Fin n)) (d : ℕ), 0 < d →
      powerPartition (finPartition g) d = finPartition (g ^ d))
    (g : PermutationPair n) (d : ℕ) (hd : 0 < d) :
    Nat.card {x : Equiv.Perm (Fin n) // (translation g.1 g.2 ^ d) x = x} =
      partitionFixedCount (powerPartition (finPartition g.1)) (powerPartition (finPartition g.2)) d := by
  simpa only [partitionFixedCount, hpowers g.1 d hd, hpowers g.2 d hd,
    finPartition_eq_iff, centralizerFactor_finPartition] using
    nat_card_fixedPoints_translation_pow g.1 g.2 d

abbrev JointOutcome (n : ℕ) :=
  (Fin n.factorial → ℕ) × (Fin (n.factorial + 1) → ℕ)

/-- Positive-period counts and fixed subset counts of the actual translation. -/
def jointStatistics (g : PermutationPair n) : JointOutcome n :=
  let φ := translation g.1 g.2
  (periodVector φ n.factorial, fun k => Nat.card (FixedSizedSubsets φ k.val))

/-- Read the joint statistics from a supplied operation on full partitions. -/
def partitionJointStatistics (powerPartition : n.Partition → ℕ → n.Partition)
    (p : PartitionPair n) : JointOutcome n :=
  let H := periodInversion (partitionFixedCount (powerPartition p.1) (powerPartition p.2))
  (fun i => (H (i.val + 1)).toNat,
    fun k => (∏ j ∈ Finset.Icc 1 n.factorial,
      ((1 : Polynomial ℕ) + Polynomial.X ^ j) ^ ((H j).toNat / j)).coeff k.val)

/-- A power operation agreeing with actual powers computes both observed vectors on each fiber. -/
theorem jointStatistics_eq_partitionJointStatistics
    (powerPartition : n.Partition → ℕ → n.Partition)
    (hpowers : ∀ (g : Equiv.Perm (Fin n)) (d : ℕ), 0 < d →
      powerPartition (finPartition g) d = finPartition (g ^ d)) (g : PermutationPair n) :
    jointStatistics g = partitionJointStatistics powerPartition (partitionsOfPair g) := by
  let φ := translation g.1 g.2
  let B := partitionFixedCount (powerPartition (finPartition g.1))
    (powerPartition (finPartition g.2))
  let H := periodInversion B
  have hB : ∀ d : ℕ, 0 < d → Nat.card {x : Equiv.Perm (Fin n) // (φ ^ d) x = x} = B d :=
    fixedCount_eq_partitionFixedCount powerPartition hpowers g
  have hperiod (j : ℕ) : (H j).toNat = periodCount φ j := by
    simpa only [Int.toNat_natCast] using
      congrArg Int.toNat (periodInversion_eq_periodCount φ B hB j)
  apply Prod.ext
  · funext i
    exact (hperiod (i.val + 1)).symm
  · funext k
    change Nat.card (FixedSizedSubsets φ k.val) =
      (∏ j ∈ Finset.Icc 1 n.factorial,
        ((1 : Polynomial ℕ) + Polynomial.X ^ j) ^ ((H j).toNat / j)).coeff k.val
    rw [nat_card_fixedSizedSubsets_eq_coeff, Fintype.card_perm, Fintype.card_fin]
    simp only [hperiod, cycleLengthMultiplicity_eq_periodCount_div]

/-- Any event of the joint outcome has a partition mixture with the supplied power operation. -/
theorem uniformPairMass_joint_of_powerPartition
    (powerPartition : n.Partition → ℕ → n.Partition)
    (hpowers : ∀ (g : Equiv.Perm (Fin n)) (d : ℕ), 0 < d →
      powerPartition (finPartition g) d = finPartition (g ^ d)) (event : JointOutcome n → Prop) :
    uniformPairMass (fun g => event (jointStatistics g)) =
      ∑ p ∈ Finset.univ.filter (fun p => event (partitionJointStatistics powerPartition p)),
        partitionPairWeight p :=
  uniformPairOutcome_eq_partitionSum jointStatistics (partitionJointStatistics powerPartition)
    (jointStatistics_eq_partitionJointStatistics powerPartition hpowers) event

/-- The fixed-point table `B` on an ordered pair of full cycle partitions. -/
def gcdFixedCount (p : PartitionPair n) : ℕ → ℕ :=
  partitionFixedCount (gcdPowerPartition p.1) (gcdPowerPartition p.2)

/-- The signed Möbius transform `H` of the gcd-powered fixed-point table. -/
def gcdPeriodInversion (p : PartitionPair n) : ℕ → ℤ :=
  periodInversion (gcdFixedCount p)

/-- The number of cycles at a given length, including zero above `n!`. -/
def gcdCycleCount (p : PartitionPair n) (j : ℕ) : ℕ :=
  (gcdPeriodInversion p j).toNat / j

/-- The period vector has coordinates for lengths one through `n!`. -/
def gcdPeriodVector (p : PartitionPair n) (i : Fin n.factorial) : ℕ :=
  (gcdPeriodInversion p (i.val + 1)).toNat

/-- The coefficient giving the number of invariant subsets of size `k`. -/
def gcdFixedSubsetCount (p : PartitionPair n) (k : ℕ) : ℕ :=
  (∏ j ∈ Finset.Icc 1 n.factorial,
    ((1 : Polynomial ℕ) + Polynomial.X ^ j) ^ gcdCycleCount p j).coeff k

/-- The two vectors in the partition mixture. -/
def gcdJointStatistics (p : PartitionPair n) : JointOutcome n :=
  (gcdPeriodVector p, fun k => gcdFixedSubsetCount p k.val)

private theorem partitionsOfPair_surjective (n : ℕ) :
    Function.Surjective (@partitionsOfPair n) := by
  rintro ⟨p, q⟩
  obtain ⟨g, hg⟩ := finPartition_surjective n p
  obtain ⟨h, hh⟩ := finPartition_surjective n q
  exact ⟨(g, h), Prod.ext hg hh⟩

private theorem fixedCount_eq_gcdFixedCount (g : PermutationPair n) (d : ℕ) (hd : 0 < d) :
    Nat.card {x : Equiv.Perm (Fin n) // (translation g.1 g.2 ^ d) x = x} =
      gcdFixedCount (partitionsOfPair g) d :=
  fixedCount_eq_partitionFixedCount gcdPowerPartition gcdPowerPartition_finPartition g d hd

/-- Every entry of the signed table agrees with the actual least-period count. -/
theorem gcdPeriodInversion_eq_periodCount (g : PermutationPair n) (j : ℕ) :
    gcdPeriodInversion (partitionsOfPair g) j = (periodCount (translation g.1 g.2) j : ℤ) :=
  periodInversion_eq_periodCount (translation g.1 g.2)
    (gcdFixedCount (partitionsOfPair g)) (fixedCount_eq_gcdFixedCount g) j

/-- The signed table is nonnegative, has the required divisibility, vanishes
above `n!`, and totals `n!` over the positive periods. -/
theorem gcdPeriodInversion_spec (p : PartitionPair n) :
    (∀ j : ℕ, 0 ≤ gcdPeriodInversion p j ∧ (j : ℤ) ∣ gcdPeriodInversion p j) ∧
    (∀ j : ℕ, n.factorial < j → gcdPeriodInversion p j = 0) ∧
    (∑ j ∈ Finset.Icc 1 n.factorial, gcdPeriodInversion p j) = (n.factorial : ℤ) := by
  obtain ⟨g, rfl⟩ := partitionsOfPair_surjective n p
  simpa only [gcdPeriodInversion, Fintype.card_perm, Fintype.card_fin] using
    periodInversion_spec (translation g.1 g.2)
      (gcdFixedCount (partitionsOfPair g)) (fixedCount_eq_gcdFixedCount g)

private theorem gcdCycleCount_eq_zero_of_factorial_lt (p : PartitionPair n) {j : ℕ}
    (hj : n.factorial < j) : gcdCycleCount p j = 0 := by
  simp only [gcdCycleCount, (gcdPeriodInversion_spec p).2.1 j hj, Int.toNat_zero, Nat.zero_div]

private theorem periodCount_eq_zero_of_factorial_lt (g : PermutationPair n) {j : ℕ}
    (hj : n.factorial < j) : periodCount (translation g.1 g.2) j = 0 := by
  have hzero := (gcdPeriodInversion_spec (partitionsOfPair g)).2.1 j hj
  have hcount := (gcdPeriodInversion_eq_periodCount g j).symm.trans hzero
  simpa only [Int.toNat_natCast, Int.toNat_zero] using congrArg Int.toNat hcount

/-- Ordered partition pairs contribute reciprocal products of centralizer orders. -/
private theorem partitionPairWeight_eq_reciprocal (p : PartitionPair n) :
    partitionPairWeight p =
      1 / ((centralizerFactor p.1 : ℚ) * (centralizerFactor p.2 : ℚ)) := by
  simp only [partitionPairWeight, partitionWeight, div_mul_div_comm, one_mul]

/-- The joint law for any event on the two observed vectors. -/
theorem uniformPairMass_gcdJoint (event : JointOutcome n → Prop) :
    uniformPairMass (fun g => event (jointStatistics g)) =
      ∑ p ∈ Finset.univ.filter (fun p => event (gcdJointStatistics p)),
        partitionPairWeight p :=
  uniformPairMass_joint_of_powerPartition gcdPowerPartition gcdPowerPartition_finPartition event

/-- Joint point masses for the full period and fixed-subset vectors. -/
private theorem uniformPairMass_gcdJoint_point (a : Fin n.factorial → ℕ)
    (t : Fin (n.factorial + 1) → ℕ) :
    uniformPairMass (fun g => jointStatistics g = (a, t)) =
      ∑ p ∈ Finset.univ.filter (fun p =>
          gcdPeriodVector p = a ∧ (fun k : Fin (n.factorial + 1) =>
            gcdFixedSubsetCount p k.val) = t),
        1 / ((centralizerFactor p.1 : ℚ) * (centralizerFactor p.2 : ℚ)) := by
  rw [uniformPairMass_gcdJoint (n := n) (fun outcome => outcome = (a, t))]
  apply Finset.sum_congr
  · refine Finset.ext fun p => ?_
    simp only [Finset.mem_filter, gcdJointStatistics, Prod.mk.injEq]
  · intro p _
    exact partitionPairWeight_eq_reciprocal p

/-- The marginal law for the full vector of positive-period counts. -/
private theorem uniformPairMass_periodVector (a : Fin n.factorial → ℕ) :
    uniformPairMass (fun g => (jointStatistics g).1 = a) =
      ∑ p ∈ Finset.univ.filter (fun p => gcdPeriodVector p = a), partitionPairWeight p := by
  refine (uniformPairMass_gcdJoint (fun outcome : JointOutcome n => outcome.1 = a)).trans ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  refine Finset.ext fun p => ?_
  simp only [Finset.mem_filter] <;> exact Iff.rfl

/-- A finite window may query any period lengths. Entries above `n!` are
zero on both the actual and the partition sides by the all-period theorem. -/
private theorem uniformPairMass_periodWindow {m : ℕ} (period : Fin m → ℕ) (a : Fin m → ℕ) :
    uniformPairMass (fun (g : PermutationPair n) =>
        (fun i => periodCount (translation g.1 g.2) (period i)) = a) =
      ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) =>
          (fun i => (gcdPeriodInversion p (period i)).toNat) = a),
        partitionPairWeight p := by
  have h (g : PermutationPair n) :
      (fun i => periodCount (translation g.1 g.2) (period i)) =
        (fun i => (gcdPeriodInversion (partitionsOfPair g) (period i)).toNat) := by
    funext i
    rw [gcdPeriodInversion_eq_periodCount, Int.toNat_natCast]
  refine (uniformPairOutcome_eq_partitionSum
    (fun (g : PermutationPair n) (i : Fin m) => periodCount (translation g.1 g.2) (period i))
    (fun (p : PartitionPair n) (i : Fin m) => (gcdPeriodInversion p (period i)).toNat)
    h (fun outcome : Fin m → ℕ => outcome = a)).trans ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  refine Finset.ext fun p => ?_
  simp only [Finset.mem_filter]

/-- The marginal law for the full vector of fixed-subset counts. -/
private theorem uniformPairMass_fixedSubsetVector (t : Fin (n.factorial + 1) → ℕ) :
    uniformPairMass (fun g => (jointStatistics g).2 = t) =
      ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) =>
          (fun k : Fin (n.factorial + 1) => gcdFixedSubsetCount p k.val) = t),
        partitionPairWeight p := by
  refine (uniformPairMass_gcdJoint (fun outcome : JointOutcome n => outcome.2 = t)).trans ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  refine Finset.ext fun p => ?_
  simp only [Finset.mem_filter] <;> exact Iff.rfl

/-- The fixed-point distribution of the induced action on `Ω(n,k)`. -/
private theorem uniformPairMass_fixedSubsetCount {k : ℕ} (hk : k ≤ n.factorial) (t : ℕ) :
    uniformPairMass (fun (g : PermutationPair n) =>
        Nat.card (FixedSizedSubsets (translation g.1 g.2) k) = t) =
      ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) => gcdFixedSubsetCount p k = t),
        partitionPairWeight p := by
  let index : Fin (n.factorial + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  change uniformPairMass (fun (g : PermutationPair n) => (jointStatistics g).2 index = t) = _
  refine (uniformPairMass_gcdJoint (fun outcome : JointOutcome n => outcome.2 index = t)).trans ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  refine Finset.ext fun p => ?_
  simp only [Finset.mem_filter] <;> exact Iff.rfl

/-- The joint law has unit total mass over its finite set of candidate outcomes. -/
private theorem sum_uniformPairMass_gcdJoint (n : ℕ) :
    (∑ outcome ∈ (Finset.univ : Finset (PartitionPair n)).image gcdJointStatistics,
      uniformPairMass (fun g => jointStatistics g = outcome)) = 1 := by
  have massAt (outcome : JointOutcome n) :
      uniformPairMass (fun (g : PermutationPair n) => jointStatistics g = outcome) =
        ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) => gcdJointStatistics p = outcome),
          partitionPairWeight p := by
    refine (uniformPairMass_gcdJoint (fun o : JointOutcome n => o = outcome)).trans ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    refine Finset.ext fun p => ?_
    simp only [Finset.mem_filter]
  calc
    _ = ∑ outcome ∈ (Finset.univ : Finset (PartitionPair n)).image gcdJointStatistics,
        ∑ p ∈ Finset.univ.filter (fun p => gcdJointStatistics p = outcome),
          partitionPairWeight p :=
      Finset.sum_congr rfl (fun (outcome : JointOutcome n) _ => massAt outcome)
    _ = ∑ p : PartitionPair n, partitionPairWeight p := by
      have h := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (PartitionPair n)))
        (t := (Finset.univ : Finset (PartitionPair n)).image gcdJointStatistics)
        (g := @gcdJointStatistics n)
        (fun p hp => Finset.mem_image_of_mem gcdJointStatistics hp) (@partitionPairWeight n)
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro outcome _
      refine Finset.sum_congr (Finset.filter_congr ?_) (fun _ _ => rfl)
      intro p _
      exact Iff.rfl
    _ = 1 := sum_partitionPairWeight n

/-- The empty subset and the entire underlying set are each uniquely fixed at their size. -/
private theorem fixedSubsetCounts_endpoints (g : PermutationPair n) :
    Nat.card (FixedSizedSubsets (translation g.1 g.2) 0) = 1 ∧
      Nat.card (FixedSizedSubsets (translation g.1 g.2) n.factorial) = 1 := by
  let φ := translation g.1 g.2
  have hgroup : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  constructor
  · apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩, ⟨⟨∅, Finset.map_empty φ.toEmbedding, rfl⟩⟩⟩
    intro s t
    exact Subtype.ext ((Finset.card_eq_zero.mp s.property.2).trans
      (Finset.card_eq_zero.mp t.property.2).symm)
  · apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩, ⟨⟨Finset.univ, Finset.map_univ_equiv φ, Finset.card_univ.trans hgroup⟩⟩⟩
    intro s t
    exact Subtype.ext ((Finset.eq_univ_of_card s.val (s.property.2.trans hgroup.symm)).trans
      (Finset.eq_univ_of_card t.val (t.property.2.trans hgroup.symm)).symm)

/-- The fixed-subset coefficients at the two endpoints both equal one. -/
private theorem gcdFixedSubsetCount_endpoints (p : PartitionPair n) :
    gcdFixedSubsetCount p 0 = 1 ∧ gcdFixedSubsetCount p n.factorial = 1 := by
  obtain ⟨g, rfl⟩ := partitionsOfPair_surjective n p
  have h (k : Fin (n.factorial + 1)) :
      Nat.card (FixedSizedSubsets (translation g.1 g.2) k.val) =
        gcdFixedSubsetCount (partitionsOfPair g) k.val :=
    congrArg (fun outcome : JointOutcome n => outcome.2 k)
      (jointStatistics_eq_partitionJointStatistics gcdPowerPartition
        gcdPowerPartition_finPartition g)
  exact ⟨(h ⟨0, Nat.zero_lt_succ _⟩).symm.trans (fixedSubsetCounts_endpoints g).1,
    (h ⟨n.factorial, Nat.lt_succ_self _⟩).symm.trans (fixedSubsetCounts_endpoints g).2⟩

/-- The coefficient in the partition-pair law equals its
partition-binomial expression, with the actual gcd-derived cycle counts. -/
private theorem gcdFixedSubsetCount_eq_partitionBinomial {n : ℕ} (p : PartitionPair n) (k : ℕ) :
    gcdFixedSubsetCount p k =
      ∑ ρ : Nat.Partition k, ∏ j ∈ Finset.Icc 1 k,
        (gcdCycleCount p j).choose (ρ.parts.count j) := by
  unfold gcdFixedSubsetCount
  exact coeff_cycleProduct_eq_partitionBinomial (gcdCycleCount p) n.factorial k
    (fun j hj => gcdCycleCount_eq_zero_of_factorial_lt p hj)

/-- For the actual ordered pair, the same expression uses the gcd-derived
cycle counts of its input cycle partitions at every subset size. -/
private theorem nat_card_translation_fixedSizedSubsets_eq_partitionBinomial {n : ℕ}
    (g : PermutationPair n) (k : ℕ) :
    Nat.card (FixedSizedSubsets (translation g.1 g.2) k) =
      ∑ ρ : Nat.Partition k, ∏ j ∈ Finset.Icc 1 k,
        (gcdCycleCount (partitionsOfPair g) j).choose (ρ.parts.count j) := by
  let φ := translation g.1 g.2
  have hcount (j : ℕ) :
      cycleLengthMultiplicity (φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) j =
        gcdCycleCount (partitionsOfPair g) j := by
    rw [gcdCycleCount, gcdPeriodInversion_eq_periodCount, Int.toNat_natCast]
    exact cycleLengthMultiplicity_eq_periodCount_div φ j
  change Nat.card (FixedSizedSubsets φ k) = _
  rw [nat_card_fixedSizedSubsets_eq_partitionBinomial]
  simp only [hcount]

/-- Bouthat–Tripathi Problem 1. The finite joint law gives every joint atom and
its period and invariant-subset marginals. Its coefficients also have a
partition-binomial formula at every subset size. -/
theorem result (n : ℕ) :
    (∀ event : JointOutcome n → Prop,
      uniformPairMass (fun g => event (jointStatistics g)) =
        ∑ p ∈ Finset.univ.filter (fun p => event (gcdJointStatistics p)),
          partitionPairWeight p) ∧
    (∀ (a : Fin n.factorial → ℕ) (t : Fin (n.factorial + 1) → ℕ),
      uniformPairMass (fun g => jointStatistics g = (a, t)) =
        ∑ p ∈ Finset.univ.filter (fun p =>
          gcdPeriodVector p = a ∧ (fun k : Fin (n.factorial + 1) =>
            gcdFixedSubsetCount p k.val) = t),
          1 / ((centralizerFactor p.1 : ℚ) * (centralizerFactor p.2 : ℚ))) ∧
    (∀ a : Fin n.factorial → ℕ,
      uniformPairMass (fun g => (jointStatistics g).1 = a) =
        ∑ p ∈ Finset.univ.filter (fun p => gcdPeriodVector p = a), partitionPairWeight p) ∧
    (∀ (m : ℕ) (period a : Fin m → ℕ),
      uniformPairMass (fun (g : PermutationPair n) =>
          (fun i => periodCount (translation g.1 g.2) (period i)) = a) =
        ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) =>
          (fun i => (gcdPeriodInversion p (period i)).toNat) = a),
          partitionPairWeight p) ∧
    (∀ t : Fin (n.factorial + 1) → ℕ,
      uniformPairMass (fun g => (jointStatistics g).2 = t) =
        ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) =>
          (fun k : Fin (n.factorial + 1) => gcdFixedSubsetCount p k.val) = t),
          partitionPairWeight p) ∧
    (∀ (k : ℕ), k ≤ n.factorial → ∀ t : ℕ,
      uniformPairMass (fun (g : PermutationPair n) =>
          Nat.card (FixedSizedSubsets (translation g.1 g.2) k) = t) =
        ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) => gcdFixedSubsetCount p k = t),
          partitionPairWeight p) ∧
    (∀ (g : PermutationPair n) (j : ℕ), n.factorial < j →
      periodCount (translation g.1 g.2) j = 0) ∧
    (∀ (p : PartitionPair n) (k : ℕ),
      gcdFixedSubsetCount p k =
        ∑ ρ : Nat.Partition k, ∏ j ∈ Finset.Icc 1 k,
          (gcdCycleCount p j).choose (ρ.parts.count j)) ∧
    (∀ (g : PermutationPair n) (k : ℕ),
      Nat.card (FixedSizedSubsets (translation g.1 g.2) k) =
        ∑ ρ : Nat.Partition k, ∏ j ∈ Finset.Icc 1 k,
          (gcdCycleCount (partitionsOfPair g) j).choose (ρ.parts.count j)) ∧
    (∀ p : PartitionPair n,
      gcdFixedSubsetCount p 0 = 1 ∧ gcdFixedSubsetCount p n.factorial = 1) ∧
    (∑ p : PartitionPair n, partitionPairWeight p) = 1 ∧
    (∑ outcome ∈ (Finset.univ : Finset (PartitionPair n)).image gcdJointStatistics,
      uniformPairMass (fun g => jointStatistics g = outcome)) = 1 := by
  exact ⟨uniformPairMass_gcdJoint, uniformPairMass_gcdJoint_point,
    uniformPairMass_periodVector, fun _ period a => uniformPairMass_periodWindow period a,
    uniformPairMass_fixedSubsetVector, fun _ hk t => uniformPairMass_fixedSubsetCount hk t,
    fun g _ hj => periodCount_eq_zero_of_factorial_lt g hj,
    gcdFixedSubsetCount_eq_partitionBinomial, nat_card_translation_fixedSizedSubsets_eq_partitionBinomial,
    gcdFixedSubsetCount_endpoints, sum_partitionPairWeight n, sum_uniformPairMass_gcdJoint n⟩

end

end D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw
