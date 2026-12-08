/- GID: D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics
   generality: G
   mirror-B: D5/B/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Invariant subsets correspond to whole-cycle selections, with size given by the sum of the selected cycle lengths. -/

/-
admission_basis: escape-witness
Preregistration: #41510, Supporting Lean claims (whole-cycle selection and cardinality).
escape_witness: fixedSubsetsEquiv
The image in the SameCycle quotient and its full preimage are inverse on
invariant finsets. The left inverse uses closure under powers to recover
every point of each selected cycle, including singleton cycles.
fixedSizedSubsetsEquiv uses this inverse and card_unionOfCycles to transfer
the cardinality restriction. nat_card_fixedSizedSubsets_eq_coeff uses that
equivalence to count the actual fixed-subset type. Its coefficient is used by
BouthatTripathiRandomPairLaw.jointStatistics_eq_partitionJointStatistics.
The binomial form is used by
BouthatTripathiRandomPairLaw.nat_card_translation_fixedSizedSubsets_eq_partitionBinomial.

proof_shape: content
  fixedSubsetsEquiv → fixedSizedSubsetsEquiv → nat_card_fixedSizedSubsets_eq_coeff
  cycleLength_cycleAt → card_cyclesOfLength → nat_card_fixedSizedSubsets_eq_coeff
The phase enumeration identifies the length of each quotient cycle with
the least period. The coefficient proof groups the resulting whole-cycle
selections by length.

proof_shape: bind-only (consumed helpers and corollaries)
  cycleAt_eq_iff, cycleAt_apply → fixedSubsetsEquiv
  cycleAt_surjective, mem_unionOfCycles → fixedSubsetsEquiv
  cycleAt_eq_iff, mem_cyclePoints → cycleLength_cycleAt
  mem_allCycles, card_unionOfCycles → fixedSizedSubsetsEquiv, card_cyclesOfLength
  cycleLengthMultiplicity_eq_periodCount_div → cycleLengthMultiplicity_eq_zero_of_card_lt
  cycleLengthMultiplicity_eq_periodCount_div
    → BouthatTripathiRandomPairLaw.jointStatistics_eq_partitionJointStatistics,
      BouthatTripathiRandomPairLaw.nat_card_translation_fixedSizedSubsets_eq_partitionBinomial
  periodCount_zero, fixedCount_eq_nat_card_pow → periodInversion_eq_periodCount
  periodInversion_eq_periodCount → BouthatTripathiRandomPairLaw.gcdPeriodInversion_eq_periodCount
  periodCount_eq_zero_of_card_lt, sum_periodCount, periodInversion_eq_periodCount
    → periodInversion_spec → BouthatTripathiRandomPairLaw.gcdPeriodInversion_spec
  binomialGenFunFactor → coeff_cycleProduct_eq_partitionBinomial
  coeff_cycleProduct_eq_partitionBinomial, cycleLengthMultiplicity_eq_zero_of_card_lt
    → nat_card_fixedSizedSubsets_eq_partitionBinomial
The positive-period inversion reuses OrbitCounting. The partition-binomial
expansion specializes Mathlib's partition generating series.

Direct frozen dependencies:
  D5/S1/Descent/FiniteSelfMapConjugacy (cycleLengthMultiplicity)
    statement_id: sha256:c742b70f34e7a16ee1e3906e5ff91627a045b2a35b42ea0d3b3ce18822696ebf
  D5/S1/Dynamics/PeriodicOrbits/OrbitCounting
    (Stratum, fixedCount, delta, delta_fixed_count, stratum_card, multiplicity_eq_orbit_card)
    statement_id: sha256:ce16b213cb0ab31b14738e2293eecac0b364fb7103a35dfc1d73dd14ea2261cf
Utility rationale. All declarations are uniform constructions or identities
for arbitrary finite permutations or coefficient data. The counts and bounds
are symbolic, with no finite-instance certificate, checker or numerical premise.
-/

import D5.S1.Descent.FiniteSelfMapConjugacy
import D5.S1.Dynamics.PeriodicOrbits.OrbitCounting
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Instances.Nat

set_option autoImplicit false

namespace D5.S1.Dynamics.PeriodicOrbits.FinitePermutationStatistics

open scoped BigOperators Classical PowerSeries.WithPiTopology
open Function
open D5.S1.Descent.FiniteSelfMapConjugacy (cycleLengthMultiplicity)
open D5.S1.Dynamics.PeriodicOrbits.OrbitCounting
  (Stratum fixedCount delta stratum_card multiplicity_eq_orbit_card delta_fixed_count)

section Permutation

variable {α : Type*} [Fintype α]

/-- The number of points whose least period under the actual permutation is `j`. -/
noncomputable def periodCount (σ : Equiv.Perm α) (j : ℕ) : ℕ :=
  Fintype.card (Stratum (σ : α → α) j)

/-- The finite period vector starts with period one. -/
noncomputable def periodVector (σ : Equiv.Perm α) (m : ℕ) : Fin m → ℕ :=
  fun i => periodCount σ (i.val + 1)

theorem cycleLengthMultiplicity_eq_periodCount_div {α : Type*} [Fintype α]
    (φ : Equiv.Perm α) (j : ℕ) :
    cycleLengthMultiplicity (φ : α → α) j = periodCount φ j / j := by
  have hcard :
      (Finset.univ.filter fun x => Function.minimalPeriod (φ : α → α) x = j).card =
        Fintype.card (Stratum (φ : α → α) j) :=
    (Fintype.card_subtype _).symm
  exact congrArg (fun count : ℕ => count / j) hcard

private theorem periodCount_zero (σ : Equiv.Perm α) : periodCount σ 0 = 0 := by
  unfold periodCount
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun x => ?_⟩
  have hx := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x.val)
  exact (ne_of_gt hx) x.property

private theorem periodCount_eq_zero_of_card_lt (σ : Equiv.Perm α) {j : ℕ}
    (hj : Fintype.card α < j) : periodCount σ j = 0 := by
  unfold periodCount
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun x => ?_⟩
  have hx : minimalPeriod (σ : α → α) x.val ≤ Fintype.card α :=
    minimalPeriod_le_card
  rw [x.property] at hx
  exact (not_le_of_gt hj) hx

private theorem sum_periodCount (σ : Equiv.Perm α) :
    (∑ j ∈ Finset.Icc 1 (Fintype.card α), periodCount σ j) = Fintype.card α := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset α)) (t := Finset.Icc 1 (Fintype.card α))
    (f := minimalPeriod (σ : α → α)) (by
      intro x _
      change minimalPeriod (σ : α → α) x ∈ Finset.Icc 1 (Fintype.card α)
      exact Finset.mem_Icc.mpr
        ⟨minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x),
          minimalPeriod_le_card⟩)
  calc
    (∑ j ∈ Finset.Icc 1 (Fintype.card α), periodCount σ j) =
        ∑ j ∈ Finset.Icc 1 (Fintype.card α),
          (Finset.univ.filter fun x : α => minimalPeriod (σ : α → α) x = j).card := by
      apply Finset.sum_congr rfl
      intro j _
      exact Fintype.card_subtype _
    _ = Fintype.card α := hcard.symm

private theorem fixedCount_eq_nat_card_pow (σ : Equiv.Perm α) (d : ℕ) :
    fixedCount (σ : α → α) d = Nat.card {x : α // (σ ^ d) x = x} := by
  classical
  change fixedCount (σ : α → α) d = Nat.card {x : α // (σ : α → α)^[d] x = x}
  calc
    fixedCount (σ : α → α) d = Fintype.card {x : α // (σ : α → α)^[d] x = x} :=
      (Fintype.card_subtype _).symm
    _ = _ := Nat.card_eq_fintype_card.symm

end Permutation

/-- The signed Möbius formula for `Hⱼ` from the fixed-point table `B`. -/
def periodInversion (B : ℕ → ℕ) (j : ℕ) : ℤ :=
  ∑ d ∈ j.divisors, (ArithmeticFunction.moebius (j / d) : ℤ) * (B d : ℤ)

section Inversion

variable {α : Type*} [Fintype α]

/-- Counts of fixed points of the positive powers feed the signed inversion. -/
theorem periodInversion_eq_periodCount (σ : Equiv.Perm α) (B : ℕ → ℕ)
    (hB : ∀ d : ℕ, 0 < d → Nat.card {x : α // (σ ^ d) x = x} = B d)
    (j : ℕ) : periodInversion B j = (periodCount σ j : ℤ) := by
  by_cases hj : j = 0
  · subst j
    simp [periodInversion, Nat.divisors_zero, periodCount_zero]
  · have hjpos := Nat.pos_of_ne_zero hj
    calc
      periodInversion B j = delta B j :=
        (Nat.sum_divisorsAntidiagonal'
          (fun m d => (ArithmeticFunction.moebius m : ℤ) * (B d : ℤ))).symm
      _ = delta (fixedCount (σ : α → α)) j := by
        unfold delta
        apply Finset.sum_congr rfl
        intro p hp
        rw [fixedCount_eq_nat_card_pow, hB p.2
          (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp))]
      _ = (j : ℤ) * (cycleLengthMultiplicity (σ : α → α) j : ℤ) :=
        delta_fixed_count (σ : α → α) hjpos
      _ = (periodCount σ j : ℤ) := by
        rw [multiplicity_eq_orbit_card (σ : α → α) hjpos]
        simpa only [periodCount, Nat.cast_mul] using
          congrArg (fun k : ℕ => (k : ℤ)) (stratum_card (σ : α → α) hjpos).symm

/-- The transform has the divisibility, support and total of the actual period counts. -/
theorem periodInversion_spec (σ : Equiv.Perm α) (B : ℕ → ℕ)
    (hB : ∀ d : ℕ, 0 < d → Nat.card {x : α // (σ ^ d) x = x} = B d) :
    (∀ j : ℕ, 0 ≤ periodInversion B j ∧ (j : ℤ) ∣ periodInversion B j) ∧
    (∀ j : ℕ, Fintype.card α < j → periodInversion B j = 0) ∧
    (∑ j ∈ Finset.Icc 1 (Fintype.card α), periodInversion B j) = (Fintype.card α : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [periodInversion_eq_periodCount σ B hB j]
    refine ⟨Int.natCast_nonneg _, ?_⟩
    by_cases hj : j = 0
    · subst j
      simpa only [periodCount_zero, Nat.cast_zero] using (dvd_zero (0 : ℤ))
    · unfold periodCount
      rw [stratum_card (σ : α → α) (Nat.pos_of_ne_zero hj), Nat.cast_mul]
      exact dvd_mul_right _ _
  · intro j hj
    simp only [periodInversion_eq_periodCount σ B hB j,
      periodCount_eq_zero_of_card_lt σ hj, Nat.cast_zero]
  · calc
      (∑ j ∈ Finset.Icc 1 (Fintype.card α), periodInversion B j) =
          ∑ j ∈ Finset.Icc 1 (Fintype.card α), (periodCount σ j : ℤ) :=
        Finset.sum_congr rfl fun j _ => periodInversion_eq_periodCount σ B hB j
      _ = (Fintype.card α : ℤ) := by
        simpa only [Nat.cast_sum] using
          congrArg (fun k : ℕ => (k : ℤ)) (sum_periodCount σ)

end Inversion

section InvariantSubsets

noncomputable section

variable {α : Type*}

/-- The cycles of a permutation, including its singleton fixed-point cycles. -/
abbrev PermCycle (φ : Equiv.Perm α) := Quotient (Equiv.Perm.SameCycle.setoid φ)

/-- The unique cycle containing the given point. -/
def cycleAt (φ : Equiv.Perm α) (x : α) : PermCycle φ :=
  Quotient.mk _ x

private theorem cycleAt_eq_iff {φ : Equiv.Perm α} {x y : α} :
    cycleAt φ x = cycleAt φ y ↔ φ.SameCycle x y :=
  Quotient.eq

private theorem cycleAt_apply (φ : Equiv.Perm α) (x : α) : cycleAt φ (φ x) = cycleAt φ x :=
  cycleAt_eq_iff.mpr (Equiv.Perm.SameCycle.refl φ x).apply_left

private theorem cycleAt_surjective (φ : Equiv.Perm α) : Function.Surjective (cycleAt φ) := by
  intro c
  exact Quotient.inductionOn c fun x => ⟨x, rfl⟩

/-- The actual subsets of size `k` fixed by the induced permutation on finsets. -/
abbrev FixedSizedSubsets (φ : Equiv.Perm α) (k : ℕ) :=
  {s : Finset α // s.map φ.toEmbedding = s ∧ s.card = k}

variable [Fintype α]

/-- The finite set of all distinct cycles. -/
def allCycles (φ : Equiv.Perm α) : Finset (PermCycle φ) :=
  Finset.univ.image (cycleAt φ)

private theorem mem_allCycles (φ : Equiv.Perm α) (c : PermCycle φ) : c ∈ allCycles φ := by
  obtain ⟨x, rfl⟩ := cycleAt_surjective φ c
  exact Finset.mem_image_of_mem (cycleAt φ) (Finset.mem_univ x)

/-- The points of a cycle. -/
def cyclePoints (φ : Equiv.Perm α) (c : PermCycle φ) : Finset α :=
  Finset.univ.filter fun x => cycleAt φ x = c

private theorem mem_cyclePoints {φ : Equiv.Perm α} {c : PermCycle φ} {x : α} :
    x ∈ cyclePoints φ c ↔ cycleAt φ x = c := by
  simp only [cyclePoints, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The length of a cycle is the cardinality of its point set. -/
def cycleLength (φ : Equiv.Perm α) (c : PermCycle φ) : ℕ :=
  (cyclePoints φ c).card

/-- The union of the complete cycles in a selection. -/
def unionOfCycles (φ : Equiv.Perm α) (t : Finset (PermCycle φ)) : Finset α :=
  Finset.univ.filter fun x => cycleAt φ x ∈ t

private theorem mem_unionOfCycles {φ : Equiv.Perm α} {t : Finset (PermCycle φ)} {x : α} :
    x ∈ unionOfCycles φ t ↔ cycleAt φ x ∈ t := by
  simp only [unionOfCycles, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The cycles of an invariant subset are selected by taking the image under `cycleAt`.
The inverse takes the union of the selected cycles. -/
def fixedSubsetsEquiv (φ : Equiv.Perm α) :
    {s : Finset α // s.map φ.toEmbedding = s} ≃ Finset (PermCycle φ) where
  toFun s := s.val.image (cycleAt φ)
  invFun t := ⟨unionOfCycles φ t, by
    apply Finset.ext
    intro x
    obtain ⟨y, rfl⟩ := φ.surjective x
    calc
      φ y ∈ (unionOfCycles φ t).map φ.toEmbedding ↔ y ∈ unionOfCycles φ t :=
        Finset.mem_map' φ.toEmbedding
      _ ↔ φ y ∈ unionOfCycles φ t := by
        simp only [mem_unionOfCycles, cycleAt_apply]⟩
  left_inv s := by
    apply Subtype.ext
    change unionOfCycles φ (s.val.image (cycleAt φ)) = s.val
    have hmaps : Set.MapsTo (φ : α → α) (s.val : Set α) (s.val : Set α) := by
      intro x hx
      rw [Finset.mem_coe, ← s.property]
      exact Finset.mem_map_of_mem φ.toEmbedding (Finset.mem_coe.mp hx)
    apply Finset.ext
    intro x
    rw [mem_unionOfCycles, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hcycle⟩
      obtain ⟨n, hn⟩ := (cycleAt_eq_iff.mp hcycle).exists_nat_pow_eq
      rw [← hn]
      exact hmaps.perm_pow n hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  right_inv t := by
    change (unionOfCycles φ t).image (cycleAt φ) = t
    apply Finset.ext
    intro c
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_unionOfCycles.mp hx
    · intro hc
      obtain ⟨x, rfl⟩ := cycleAt_surjective φ c
      exact ⟨x, mem_unionOfCycles.mpr hc, rfl⟩

/-- The union of selected cycles has size equal to the sum of their lengths. -/
theorem card_unionOfCycles (φ : Equiv.Perm α) (t : Finset (PermCycle φ)) :
    (unionOfCycles φ t).card = ∑ c ∈ t, cycleLength φ c :=
  (Finset.sum_card_fiberwise_eq_card_filter Finset.univ t (cycleAt φ)).symm

/-- The selections of distinct cycles whose lengths add up to `k`. -/
def cycleSelections (φ : Equiv.Perm α) (k : ℕ) : Finset (Finset (PermCycle φ)) :=
  (allCycles φ).powerset.filter fun t => (∑ c ∈ t, cycleLength φ c) = k

/-- Restrict the cycle selection bijection to the subsets of size `k`. -/
def fixedSizedSubsetsEquiv (φ : Equiv.Perm α) (k : ℕ) :
    FixedSizedSubsets φ k ≃ ↥(cycleSelections φ k) := by
  let e := fixedSubsetsEquiv φ
  have h (s : {s : Finset α // s.map φ.toEmbedding = s}) :
      s.val.card = k ↔ e s ∈ cycleSelections φ k := by
    rw [cycleSelections, Finset.mem_filter, Finset.mem_powerset]
    have hsubset : e s ⊆ allCycles φ := fun c _ => mem_allCycles φ c
    have hunion : unionOfCycles φ (e s) = s.val :=
      congrArg Subtype.val (e.symm_apply_apply s)
    rw [and_iff_right hsubset, ← card_unionOfCycles, hunion]
  exact (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun s : Finset α => s.map φ.toEmbedding = s) (fun s => s.card = k)).symm.trans
    (e.subtypeEquiv h)

/-- Iteration through the least period enumerates each cycle once. -/
theorem cycleLength_cycleAt (φ : Equiv.Perm α) (x : α) :
    cycleLength φ (cycleAt φ x) = Function.minimalPeriod (φ : α → α) x := by
  let p := Function.minimalPeriod (φ : α → α) x
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts x)
  let phase : Fin p → ↥(cyclePoints φ (cycleAt φ x)) := fun i =>
    ⟨(φ ^ i.val) x, mem_cyclePoints.mpr
      (cycleAt_eq_iff.mpr (Equiv.Perm.SameCycle.refl φ x).pow_left)⟩
  have hphase : Function.Bijective phase := by
    constructor
    · intro i j hij
      apply Fin.ext
      have hpoints : (φ ^ i.val) x = (φ ^ j.val) x := congrArg Subtype.val hij
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (f := (φ : α → α)) (x := x) i.isLt j.isLt).mp hpoints
    · intro y
      have hy := mem_cyclePoints.mp y.property
      obtain ⟨n, hn⟩ := (cycleAt_eq_iff.mp hy.symm).exists_nat_pow_eq
      refine ⟨⟨n % p, Nat.mod_lt n hp⟩, Subtype.ext ?_⟩
      change (φ ^ (n % p)) x = y.val
      exact (Function.iterate_mod_minimalPeriod_eq (f := (φ : α → α)) (x := x) (n := n)).trans hn
  calc
    cycleLength φ (cycleAt φ x) = Nat.card ↥(cyclePoints φ (cycleAt φ x)) :=
      (Nat.card_eq_finsetCard _).symm
    _ = Nat.card (Fin p) := (Nat.card_congr (Equiv.ofBijective phase hphase)).symm
    _ = p := Nat.card_fin p

/-- The multiplicity used by the periodic-orbit inversion counts these actual cycles. -/
theorem card_cyclesOfLength (φ : Equiv.Perm α) {j : ℕ} (hj : 0 < j) :
    ((allCycles φ).filter fun c => cycleLength φ c = j).card =
      cycleLengthMultiplicity (φ : α → α) j := by
  let t := (allCycles φ).filter fun c => cycleLength φ c = j
  have hunion : unionOfCycles φ t =
      Finset.univ.filter (fun x => Function.minimalPeriod (φ : α → α) x = j) := by
    apply Finset.ext
    intro x
    rw [mem_unionOfCycles]
    simp only [t, Finset.mem_filter, Finset.mem_univ, mem_allCycles, true_and, cycleLength_cycleAt]
  have hsum : (∑ c ∈ t, cycleLength φ c) = t.card * j :=
    Finset.sum_const_nat fun _ hc => (Finset.mem_filter.mp hc).2
  change t.card = ((Finset.univ.filter fun x => Function.minimalPeriod (φ : α → α) x = j).card) / j
  rw [← hunion, card_unionOfCycles, hsum, Nat.mul_comm t.card j, Nat.mul_div_cancel_left _ hj]

/-- The fixed `k`-subset count is the coefficient of the product over cycle lengths. -/
theorem nat_card_fixedSizedSubsets_eq_coeff (φ : Equiv.Perm α) (k : ℕ) :
    Nat.card (FixedSizedSubsets φ k) =
      (∏ j ∈ Finset.Icc 1 (Fintype.card α),
        ((1 : Polynomial ℕ) + Polynomial.X ^ j) ^
          cycleLengthMultiplicity (φ : α → α) j).coeff k := by
  have hbounds (c : PermCycle φ) :
      cycleLength φ c ∈ Finset.Icc 1 (Fintype.card α) := by
    obtain ⟨x, rfl⟩ := cycleAt_surjective φ c
    rw [cycleLength_cycleAt]
    exact Finset.mem_Icc.mpr
      ⟨Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts x),
        Function.minimalPeriod_le_card⟩
  have hprod :
      (∏ j ∈ Finset.Icc 1 (Fintype.card α),
        ((1 : Polynomial ℕ) + Polynomial.X ^ j) ^ cycleLengthMultiplicity (φ : α → α) j) =
      ∏ c ∈ allCycles φ, ((1 : Polynomial ℕ) + Polynomial.X ^ cycleLength φ c) := by
    calc
      _ = ∏ j ∈ Finset.Icc 1 (Fintype.card α),
          ∏ _c ∈ (allCycles φ).filter (fun c => cycleLength φ c = j),
            ((1 : Polynomial ℕ) + Polynomial.X ^ j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Finset.prod_const, card_cyclesOfLength φ (Finset.mem_Icc.mp hj).1]
      _ = _ :=
        Finset.prod_fiberwise_of_maps_to' (s := allCycles φ)
          (t := Finset.Icc 1 (Fintype.card α)) (g := cycleLength φ) (fun c _ => hbounds c)
          (fun j => (1 : Polynomial ℕ) + Polynomial.X ^ j)
  rw [Nat.card_congr (fixedSizedSubsetsEquiv φ k), Nat.card_eq_finsetCard, hprod,
    Finset.prod_one_add]
  simp only [Finset.prod_pow_eq_pow_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [cycleSelections, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro t _
  exact if_congr eq_comm rfl rfl

end
end InvariantSubsets

/-- Each factor in the partition generating series has the finite binomial expansion. -/
private theorem binomialGenFunFactor (C j : ℕ) :
    (1 + ∑' i : ℕ, C.choose (i + 1) • (PowerSeries.X : PowerSeries ℕ) ^ (j * (i + 1))) =
      (1 + (PowerSeries.X : PowerSeries ℕ) ^ j) ^ C := by
  rw [tsum_eq_sum (s := Finset.range C)]
  · rw [add_comm (1 : PowerSeries ℕ) (PowerSeries.X ^ j), add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_comm (1 : PowerSeries ℕ)]
    apply congrArg (· + 1)
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_mul, nsmul_eq_mul, mul_comm]
  · intro i hi
    have hlt : C < i + 1 := Nat.lt_succ_of_le (Nat.le_of_not_gt fun h =>
      hi (Finset.mem_range.mpr h))
    rw [Nat.choose_eq_zero_of_lt hlt, zero_smul]

/-- When positive cycle counts are supported through N, the coefficient at k is
the binomial sum over partitions of k. The statement includes sizes above N. -/
theorem coeff_cycleProduct_eq_partitionBinomial (C : ℕ → ℕ) (N k : ℕ)
    (hC : ∀ j : ℕ, N < j → C j = 0) :
    (∏ j ∈ Finset.Icc 1 N, ((1 : Polynomial ℕ) + Polynomial.X ^ j) ^ C j).coeff k =
      ∑ p : Nat.Partition k, ∏ j ∈ Finset.Icc 1 k, (C j).choose (p.parts.count j) := by
  classical
  have hseries : Nat.Partition.genFun (fun j i => (C j).choose i) =
      ∏ j ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℕ) ^ j) ^ C j := by
    calc
      _ = ∏' i : ℕ, (1 + (PowerSeries.X : PowerSeries ℕ) ^ (i + 1)) ^ C (i + 1) :=
        (Nat.Partition.genFun_eq_tprod _).trans
          (tprod_congr fun i => binomialGenFunFactor (C (i + 1)) (i + 1))
      _ = ∏ i ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℕ) ^ (i + 1)) ^ C (i + 1) := by
        apply tprod_eq_prod
        intro i hi
        have hlt : N < i + 1 := Nat.lt_succ_of_le (Nat.le_of_not_gt fun h =>
          hi (Finset.mem_range.mpr h))
        rw [hC _ hlt, pow_zero]
      _ = _ := by
        rw [Finset.range_eq_Ico,
          Finset.prod_Ico_add' (fun j : ℕ => (1 + (PowerSeries.X : PowerSeries ℕ) ^ j) ^ C j)
            0 N 1, zero_add, Finset.Ico_add_one_right_eq_Icc]
  rw [← Polynomial.coeff_coe]
  change PowerSeries.coeff k
    (Polynomial.coeToPowerSeries.ringHom
      (∏ j ∈ Finset.Icc 1 N, ((1 : Polynomial ℕ) + Polynomial.X ^ j) ^ C j)) = _
  simp only [map_prod, map_pow, map_add, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X]
  rw [← hseries, Nat.Partition.coeff_genFun]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp only [Multiset.toFinsupp_apply]
  apply Finset.prod_subset
  · intro j hj
    have h := Multiset.mem_toFinset.mp hj
    exact Finset.mem_Icc.mpr ⟨p.parts_pos h, p.le_of_mem_parts h⟩
  · intro j _ hj
    rw [Multiset.count_eq_zero_of_notMem (fun h => hj (Multiset.mem_toFinset.mpr h)),
      Nat.choose_zero_right]

/-- The actual cycle-count function vanishes at lengths larger than the
cardinality of the finite permutation's carrier. -/
theorem cycleLengthMultiplicity_eq_zero_of_card_lt {α : Type*} [Fintype α]
    (φ : Equiv.Perm α) {j : ℕ} (hj : Fintype.card α < j) :
    cycleLengthMultiplicity (φ : α → α) j = 0 := by
  rw [cycleLengthMultiplicity_eq_periodCount_div, periodCount_eq_zero_of_card_lt φ hj,
    Nat.zero_div]

/-- Invariant subsets of any size are counted by the binomial product over
the actual cycle multiplicities and the partitions of their size. -/
theorem nat_card_fixedSizedSubsets_eq_partitionBinomial {α : Type*} [Fintype α]
    (φ : Equiv.Perm α) (k : ℕ) :
    Nat.card (FixedSizedSubsets φ k) =
      ∑ p : Nat.Partition k, ∏ j ∈ Finset.Icc 1 k,
        (cycleLengthMultiplicity (φ : α → α) j).choose (p.parts.count j) := by
  rw [nat_card_fixedSizedSubsets_eq_coeff]
  exact coeff_cycleProduct_eq_partitionBinomial (cycleLengthMultiplicity (φ : α → α))
    (Fintype.card α) k (fun j hj => cycleLengthMultiplicity_eq_zero_of_card_lt φ hj)

end D5.S1.Dynamics.PeriodicOrbits.FinitePermutationStatistics
