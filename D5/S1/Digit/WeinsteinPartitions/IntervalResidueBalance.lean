/- GID: D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance
   generality: I
   mirror-B: D5/B/S1/Digit/WeinsteinPartitions/IntervalResidueBalance
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: [mathlib/module/Mathlib.Data.Nat.Fib.Zeckendorf]
   utility: none
   digest: Distinct-part partitions on any positive Fibonacci index interval have counts modulo three that differ by at most one. -/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import D5.S1.Digit.WeinsteinPartitions.WeightedRecognizer
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite

open scoped BigOperators

namespace WeinsteinShiftEquivalence

private def shiftedSum (a : ℕ) (s : Finset ℕ) : ℕ :=
  ∑ i ∈ s, Nat.fib (a + i + 2)

private def Nonadjacent (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, i + 1 ∉ s

private theorem exists_normalized (s : Finset ℕ) :
    ∃ t : Finset ℕ, Nonadjacent t ∧ ∀ a, shiftedSum a t = shiftedSum a s := by
  induction s using (measure Finset.card).wf.induction with
  | h s ih =>
    let starts := s.filter fun i => i + 1 ∈ s
    by_cases hstarts : starts.Nonempty
    · let i := starts.max' hstarts
      have hpair : i ∈ s ∧ i + 1 ∈ s :=
        Finset.mem_filter.mp (starts.max'_mem hstarts)
      -- Otherwise the pair starting at i + 1 would be farther to the right.
      have hfree : i + 2 ∉ s := by
        intro h
        have hmem : i + 1 ∈ starts :=
          Finset.mem_filter.mpr ⟨hpair.2, h⟩
        have hle : i + 1 ≤ i := starts.le_max' _ hmem
        omega
      let rest := (s.erase i).erase (i + 1)
      have hnext : i + 1 ∈ s.erase i :=
        Finset.mem_erase.mpr ⟨by omega, hpair.2⟩
      have hnew : i + 2 ∉ rest := fun h =>
        hfree (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hcard : rest.card + 1 = (s.erase i).card :=
        Finset.card_erase_add_one hnext
      have hlt : (insert (i + 2) rest).card < s.card := by
        rw [Finset.card_insert_of_notMem hnew, hcard]
        exact Finset.card_erase_lt_of_mem hpair.1
      have hmerge (a : ℕ) : shiftedSum a (insert (i + 2) rest) = shiftedSum a s := by
        let weight := fun j : ℕ => Nat.fib (a + j + 2)
        have hrec : weight (i + 2) = weight i + weight (i + 1) := by
          simpa only [weight, Nat.add_assoc, Nat.reduceAdd] using
            (Nat.fib_add_two (n := a + i + 2))
        change (∑ j ∈ insert (i + 2) rest, weight j) = ∑ j ∈ s, weight j
        rw [Finset.sum_insert hnew, hrec, add_assoc,
          Finset.add_sum_erase (s.erase i) weight hnext,
          Finset.add_sum_erase s weight hpair.1]
      obtain ⟨t, ht, hvalue⟩ := ih (insert (i + 2) rest) hlt
      exact ⟨t, ht, fun a => (hvalue a).trans (hmerge a)⟩
    · refine ⟨s, ?_, fun _ => rfl⟩
      intro i hi hnext
      exact hstarts ⟨i, Finset.mem_filter.mpr ⟨hi, hnext⟩⟩

private def shiftedIndices (a : ℕ) (s : Finset ℕ) : List ℕ :=
  (s.sort (· ≥ ·)).map fun i => a + i + 2

local instance : IsTrans ℕ (fun i j => j + 2 ≤ i) where
  trans _ _ _ hij hjk := by omega

private theorem shiftedIndices_isZeckendorfRep (a : ℕ) {s : Finset ℕ}
    (hs : Nonadjacent s) : (shiftedIndices a s).IsZeckendorfRep := by
  rw [shiftedIndices, List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.pairwise_map]
    exact (Finset.sortedGT_sort s).pairwise.imp_of_mem (by
      intro i j hi hj hij
      have hi' := (Finset.mem_sort (· ≥ ·)).mp hi
      have hj' := (Finset.mem_sort (· ≥ ·)).mp hj
      have hgap : i ≠ j + 1 := by
        intro h
        exact hs j hj' (by simpa only [h] using hi')
      omega)
  · intro i hi j hj
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
    have hj' : j = 0 := List.mem_singleton.mp hj
    omega

private theorem sum_shiftedIndices (a : ℕ) (s : Finset ℕ) :
    ((shiftedIndices a s).map Nat.fib).sum = shiftedSum a s := by
  simp only [shiftedIndices, shiftedSum, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe,
    Finset.sort_eq, Finset.sum_eq_multiset_sum, Function.comp_def]

private theorem normalized_eq {a : ℕ} {s t : Finset ℕ}
    (hs : Nonadjacent s) (ht : Nonadjacent t) (h : shiftedSum a s = shiftedSum a t) :
    s = t := by
  have hz (u : Finset ℕ) (hu : Nonadjacent u) :
      Nat.zeckendorf (shiftedSum a u) = shiftedIndices a u := by
    rw [← sum_shiftedIndices]
    exact Nat.zeckendorf_sum_fib (shiftedIndices_isZeckendorfRep a hu)
  have hindices : shiftedIndices a s = shiftedIndices a t :=
    (hz s hs).symm.trans ((congrArg Nat.zeckendorf h).trans (hz t ht))
  have hshift : Function.Injective (fun i : ℕ => a + i + 2) := by
    intro i j hij
    change a + i + 2 = a + j + 2 at hij
    omega
  have hsorted : s.sort (· ≥ ·) = t.sort (· ≥ ·) :=
    (List.map_injective_iff.mpr hshift) hindices
  simpa only [Finset.sort_toFinset] using congrArg (fun l : List ℕ => l.toFinset) hsorted

/-- Equality of finite Fibonacci subset sums is invariant under shifting all indices. -/
private theorem shifted_fib_sum_eq_iff (s t : Finset ℕ) (a : ℕ) :
    (∑ i ∈ s, Nat.fib (a + i + 2)) = (∑ i ∈ t, Nat.fib (a + i + 2)) ↔
      (∑ i ∈ s, Nat.fib (i + 2)) = (∑ i ∈ t, Nat.fib (i + 2)) := by
  obtain ⟨u, hu, hsu⟩ := exists_normalized s
  obtain ⟨v, hv, htv⟩ := exists_normalized t
  have heq (b : ℕ) : shiftedSum b s = shiftedSum b t ↔ u = v := by
    rw [← hsu b, ← htv b]
    exact ⟨fun h => normalized_eq hu hv h, fun h => congrArg (shiftedSum b) h⟩
  simpa only [shiftedSum, Nat.zero_add] using (heq a).trans (heq 0).symm

end WeinsteinShiftEquivalence

/-!
# Berstel recognition of bounded Fibonacci partitions

A position `i < L` has weight `Nat.fib (shift + i + 2)`. Words put the
highest position first. The canonical target has one extra position, where
the input has a forced zero.
-/

open scoped BigOperators

namespace WeinsteinPartitionTransport

open WeinsteinBerstel

/-- The weight of a finite set of positions at the given shift. -/
private def weight (shift : ℕ) (s : Finset ℕ) : ℕ :=
  ∑ i ∈ s, Nat.fib (shift + i + 2)

/-- Partitions of `target` using the `L` positions starting at Fibonacci index `shift + 2`. -/
private def Partition (shift L target : ℕ) :=
  {s : Finset ℕ // s ⊆ Finset.range L ∧ weight shift s = target}

/-- Read the occupied positions of a most-significant-bit-first word. -/
private def indices : List Bool → Finset ℕ
  | [] => ∅
  | false :: xs => indices xs
  | true :: xs => insert xs.length (indices xs)

/-- Write the membership bits of the first `L` positions, highest first. -/
private def encode (s : Finset ℕ) : ℕ → List Bool
  | 0 => []
  | L + 1 => decide (L ∈ s) :: encode s L

@[simp] private theorem length_encode (s : Finset ℕ) (L : ℕ) : (encode s L).length = L := by
  induction L with
  | zero => rfl
  | succ L ih => simp [encode, ih]

private theorem indices_subset_range (xs : List Bool) : indices xs ⊆ Finset.range xs.length := by
  induction xs with
  | nil => simp [indices]
  | cons b xs ih =>
    have htail := ih.trans (Finset.range_mono (Nat.le_succ xs.length))
    cases b
    · exact htail
    · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), htail⟩

private theorem length_notMem_indices (xs : List Bool) : xs.length ∉ indices xs :=
  fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (indices_subset_range xs h))

@[simp] private theorem indices_card (xs : List Bool) : (indices xs).card = xs.count true := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [indices, Finset.card_insert_of_notMem (length_notMem_indices xs), ih]

private theorem value_eq_weight (shift : ℕ) (xs : List Bool) :
    value shift xs = weight shift (indices xs) := by
  induction xs with
  | nil => simp [value, weight, indices]
  | cons b xs ih =>
    cases b
    · simpa [value, indices] using ih
    · change Nat.fib (shift + xs.length + 2) + value shift xs =
        weight shift (insert xs.length (indices xs))
      simp only [ih, weight, Finset.sum_insert (length_notMem_indices xs)]

private theorem mem_indices_encode (s : Finset ℕ) (L i : ℕ) :
    i ∈ indices (encode s L) ↔ i ∈ s ∧ i < L := by
  induction L with
  | zero => simp [encode, indices]
  | succ L ih =>
    by_cases hi : i = L
    · subst i
      by_cases h : L ∈ s <;> simp [encode, indices, ih, h]
    · by_cases h : L ∈ s <;> simp [encode, indices, ih, h, hi] <;> omega

private theorem indices_encode {s : Finset ℕ} {L : ℕ} (hs : s ⊆ Finset.range L) :
    indices (encode s L) = s := by
  ext i
  exact (mem_indices_encode s L i).trans
    ⟨And.left, fun hi => ⟨hi, Finset.mem_range.mp (hs hi)⟩⟩

private theorem encode_congr {s t : Finset ℕ} {L : ℕ}
    (h : ∀ i < L, i ∈ s ↔ i ∈ t) : encode s L = encode t L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [encode, h L (Nat.lt_succ_self L), ih (fun i hi => h i (by omega))]

@[simp] private theorem encode_indices (xs : List Bool) : encode (indices xs) xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · simp [encode, indices, length_notMem_indices xs, ih]
    · have htail : encode (insert xs.length (indices xs)) xs.length =
          encode (indices xs) xs.length :=
        encode_congr (fun i hi => by simp [ne_of_lt hi])
      simp [encode, indices, htail, ih]

private theorem weight_range_add_two (L : ℕ) :
    weight 0 (Finset.range L) + 2 = Nat.fib (L + 3) := by
  induction L with
  | zero => simp [weight, Nat.fib]
  | succ L ih =>
    simp only [weight, Nat.zero_add, Finset.sum_range_succ] at ih ⊢
    have hrec : Nat.fib (L + 1 + 3) = Nat.fib (L + 2) + Nat.fib (L + 3) :=
      Nat.fib_add_two (n := L + 2)
    omega

/-- The sum of any subset of the first `L` weights lies below `F_(L+3)`. -/
private theorem weight_zero_bound {s : Finset ℕ} {L : ℕ} (hs : s ⊆ Finset.range L) :
    weight 0 s ≤ Nat.fib (L + 3) - 2 ∧ weight 0 s < Nat.fib (L + 3) := by
  have hle : weight 0 s ≤ weight 0 (Finset.range L) :=
    Finset.sum_le_sum_of_subset hs
  have hsum := weight_range_add_two L
  omega

local instance : IsTrans ℕ (fun a b => b + 2 ≤ a) where
  trans _ _ _ hab hbc := by omega

private theorem zeckendorf_pairwise (target : ℕ) :
    (target.zeckendorf ++ [0]).Pairwise (fun a b => b + 2 ≤ a) :=
  List.isChain_iff_pairwise.mp (Nat.isZeckendorfRep_zeckendorf target)

private theorem two_le_of_mem_zeckendorf {target i : ℕ} (hi : i ∈ target.zeckendorf) :
    2 ≤ i :=
  (List.pairwise_append.mp (zeckendorf_pairwise target)).2.2 i hi 0 (by simp)

private theorem zeckendorf_nodup (target : ℕ) : target.zeckendorf.Nodup :=
  ((List.pairwise_append.mp (zeckendorf_pairwise target)).1).imp (by
    intro i j hgap
    omega)

private def zeckendorfIndices (target : ℕ) : Finset ℕ :=
  target.zeckendorf.toFinset.image (fun i => i - 2)

/-- The length-`L+1` word obtained by padding the Zeckendorf representation with zeros. -/
private def normalizedWord (L target : ℕ) : List Bool :=
  encode (zeckendorfIndices target) (L + 1)

private theorem zeckendorfIndices_subset_range {L target : ℕ} (ht : target < Nat.fib (L + 3)) :
    zeckendorfIndices target ⊆ Finset.range (L + 1) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  have hj' := List.mem_toFinset.mp hj
  have hjlo := two_le_of_mem_zeckendorf hj'
  have hweight : Nat.fib j ≤ target := by
    rw [← Nat.sum_zeckendorf_fib target]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨j, hj', rfl⟩)
  have hjhi : j < L + 3 :=
    lt_of_not_ge fun h => (not_le_of_gt ht) ((Nat.fib_mono h).trans hweight)
  exact Finset.mem_range.mpr (by omega)

private theorem weight_zeckendorfIndices (target : ℕ) : weight 0 (zeckendorfIndices target) = target := by
  unfold weight zeckendorfIndices
  have hinj : Set.InjOn (fun i : ℕ => i - 2) ↑target.zeckendorf.toFinset := by
    intro i hi j hj hij
    have hlo := two_le_of_mem_zeckendorf (List.mem_toFinset.mp hi)
    have hjlo := two_le_of_mem_zeckendorf (List.mem_toFinset.mp hj)
    change i - 2 = j - 2 at hij
    omega
  rw [Finset.sum_image hinj]
  calc
    (∑ i ∈ target.zeckendorf.toFinset, Nat.fib (0 + (i - 2) + 2)) =
        ∑ i ∈ target.zeckendorf.toFinset, Nat.fib i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.zero_add, Nat.sub_add_cancel (two_le_of_mem_zeckendorf (List.mem_toFinset.mp hi))]
    _ = target := by rw [List.sum_toFinset Nat.fib (zeckendorf_nodup target), Nat.sum_zeckendorf_fib]

private theorem zeckendorfIndices_nonadjacent (target : ℕ) :
    ∀ i ∈ zeckendorfIndices target, i + 1 ∉ zeckendorfIndices target := by
  intro i hi hnext
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
  obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hnext
  have hj' := List.mem_toFinset.mp hj
  have hk' := List.mem_toFinset.mp hk
  have hjlo := two_le_of_mem_zeckendorf hj'
  have hklo := two_le_of_mem_zeckendorf hk'
  let separated := fun a b : ℕ => a + 2 ≤ b ∨ b + 2 ≤ a
  let _ : Std.Symm separated := ⟨fun _ _ h => h.symm⟩
  have hpairwise : target.zeckendorf.Pairwise separated :=
    ((List.pairwise_append.mp (zeckendorf_pairwise target)).1).imp Or.inr
  have hgap := hpairwise.forall hj' hk' (by omega)
  dsimp [separated] at hgap
  omega

private theorem canonical_encode (s : Finset ℕ) (hs : ∀ i ∈ s, i + 1 ∉ s) (L : ℕ) :
    Canonical (encode s L) := by
  induction L with
  | zero => exact List.IsChain.nil
  | succ L ih =>
    cases L with
    | zero => exact List.IsChain.singleton _
    | succ L =>
      change (decide (L + 1 ∈ s) :: decide (L ∈ s) :: encode s L).IsChain _
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      by_cases hi : L ∈ s
      · exact Or.inl (by simp [hs L hi])
      · exact Or.inr (by simp [hi])

/-- A target below the cutoff has a canonical word of width `L+1` and exact unshifted value. -/
private theorem normalizedWord_spec {L target : ℕ} (ht : target < Nat.fib (L + 3)) :
    (normalizedWord L target).length = L + 1 ∧
      Canonical (normalizedWord L target) ∧ value 0 (normalizedWord L target) = target := by
  refine ⟨length_encode _ _, canonical_encode _ (zeckendorfIndices_nonadjacent target) _, ?_⟩
  rw [normalizedWord, value_eq_weight, indices_encode (zeckendorfIndices_subset_range ht)]
  exact weight_zeckendorfIndices target

/-- The canonical word for the witness's unshifted value also represents its shifted value. -/
private theorem normalizedWord_shifted_spec (shift : ℕ) {s : Finset ℕ} {L : ℕ}
    (hs : s ⊆ Finset.range L) :
    (normalizedWord L (weight 0 s)).length = L + 1 ∧
      Canonical (normalizedWord L (weight 0 s)) ∧
        value shift (normalizedWord L (weight 0 s)) = weight shift s := by
  obtain ⟨hlen, hcanonical, hvalue⟩ := normalizedWord_spec (weight_zero_bound hs).2
  refine ⟨hlen, hcanonical, ?_⟩
  rw [value_eq_weight]
  apply (WeinsteinShiftEquivalence.shifted_fib_sum_eq_iff _ s shift).mpr
  simpa only [value_eq_weight, weight, Nat.zero_add] using hvalue

/-- Peel the leading target bit against the forced zero and continue from the resulting state. -/
private def AcceptsTarget (xs : List Bool) : List Bool → Prop
  | [] => False
  | y :: ys => AcceptsFrom (if y then .B else .A) xs ys

private theorem acceptsTarget_iff_value_eq (shift : ℕ) {xs ys : List Bool}
    (hlen : ys.length = xs.length + 1) (hy : Canonical ys) :
    AcceptsTarget xs ys ↔ value shift xs = value shift ys := by
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    have h := accepts_iff_value_eq shift (xs := false :: xs) (ys := y :: ys)
      (by simpa using hlen.symm) hy
    cases y <;> simpa [AcceptsTarget, AcceptsFrom, step, value] using h

/-- Accepted input words with exactly the permitted number of positions. -/
private def AcceptedWord (L : ℕ) (ys : List Bool) :=
  {xs : List Bool // xs.length = L ∧ AcceptsTarget xs ys}

private def partitionEquivOfTarget (shift L target : ℕ) (ys : List Bool)
    (hlen : ys.length = L + 1) (hy : Canonical ys) (hvalue : value shift ys = target) :
    AcceptedWord L ys ≃ Partition shift L target := by
  have haccept {xs : List Bool} (hxs : xs.length = L) :
      AcceptsTarget xs ys ↔ weight shift (indices xs) = target := by
    rw [acceptsTarget_iff_value_eq shift (hlen.trans (congrArg (· + 1) hxs.symm)) hy,
      value_eq_weight shift xs, hvalue]
  exact {
    toFun := fun xs => ⟨indices xs.val, by simpa only [xs.property.1] using indices_subset_range xs.val,
      (haccept xs.property.1).mp xs.property.2⟩
    invFun := fun s => ⟨encode s.val L, length_encode s.val L,
      (haccept (length_encode s.val L)).mpr
        (by simpa only [indices_encode s.property.1] using s.property.2)⟩
    left_inv := fun xs => Subtype.ext
      ((congrArg (encode (indices xs.val)) xs.property.1.symm).trans (encode_indices xs.val))
    right_inv := fun s => Subtype.ext (indices_encode s.property.1) }

/-- A witness determines a canonical target for partitions at any shift. -/
private def partitionEquivShifted (shift L target : ℕ) (witness : Partition shift L target) :
    AcceptedWord L (normalizedWord L (weight 0 witness.val)) ≃ Partition shift L target :=
  let spec := normalizedWord_shifted_spec shift witness.property.1
  partitionEquivOfTarget shift L target _ spec.1 spec.2.1 (spec.2.2.trans witness.property.2)

@[simp] private theorem partitionEquivShifted_card (shift L target : ℕ) (witness : Partition shift L target)
    (xs : AcceptedWord L (normalizedWord L (weight 0 witness.val))) :
    ((partitionEquivShifted shift L target witness) xs).val.card = xs.val.count true :=
  indices_card xs.val

end WeinsteinPartitionTransport

namespace WeinsteinFullClaim

open WeinsteinBerstel (AcceptsFrom State)
open WeinsteinPartitionTransport
open WeinsteinWeightedTransducer

private def partitions (shift L target : ℕ) : Finset (Finset ℕ) :=
  (Finset.range L).powerset.filter (fun s => weight shift s = target)

/-- Count those partitions whose number of parts has the given remainder modulo three. -/
def residueCount (shift L target residue : ℕ) : ℕ :=
  ((partitions shift L target).filter (fun s => s.card % 3 = residue)).card

private theorem residueCount_eq_card (shift L target residue : ℕ) :
    residueCount shift L target residue =
      Nat.card {s : Partition shift L target // s.val.card % 3 = residue} := by
  let withinTarget (s : Finset ℕ) := s ⊆ Finset.range L ∧ weight shift s = target
  let hasResidue (s : Finset ℕ) := s.card % 3 = residue
  calc
    residueCount shift L target residue =
        Nat.card {s : Finset ℕ // withinTarget s ∧ hasResidue s} := by
      symm
      unfold residueCount
      apply Nat.subtype_card
      intro s
      simp only [partitions, Finset.mem_filter, Finset.mem_powerset,
        withinTarget, hasResidue]
    _ = Nat.card {s : Partition shift L target // s.val.card % 3 = residue} :=
      (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter withinTarget hasResidue)).symm

private theorem acceptsFrom_length {state : State} {input target : List Bool}
    (h : AcceptsFrom state input target) : input.length = target.length := by
  induction input generalizing state target with
  | nil =>
      cases target with
      | nil => rfl
      | cons y ys => simp [AcceptsFrom] at h
  | cons x xs ih =>
      cases target with
      | nil => simp [AcceptsFrom] at h
      | cons y ys =>
          cases hstep : WeinsteinBerstel.step state x y with
          | none => simp [AcceptsFrom, hstep] at h
          | some next =>
              have hrest : AcceptsFrom next xs ys := by
                simpa only [AcceptsFrom, hstep] using h
              exact congrArg (· + 1) (ih (state := next) (target := ys) hrest)

private def acceptedInputsEquiv (first : Bool) (tail : List Bool) (L : ℕ)
    (hlen : tail.length = L) :
    {xs : List Bool // xs ∈ acceptedInputs tail first} ≃ AcceptedWord L (first :: tail) :=
  Equiv.subtypeEquivRight fun xs => by
    rw [mem_acceptedInputs_iff]
    change AcceptsFrom (if first then .B else .A) xs tail ↔
      xs.length = L ∧ AcceptsFrom (if first then .B else .A) xs tail
    exact ⟨fun h => ⟨(acceptsFrom_length h).trans hlen, h⟩, And.right⟩

private theorem residueCount_eq_readout {shift L target : ℕ} {first : Bool} {tail : List Bool}
    (hlen : tail.length = L) (e : AcceptedWord L (first :: tail) ≃ Partition shift L target)
    (hcard : ∀ xs, (e xs).val.card = xs.val.count true) (residue : ℕ) :
    residueCount shift L target residue =
      WeinsteinResidueReadout.residueCount (acceptedInputs tail first) residue := by
  let inputs := acceptedInputs tail first
  let toAccepted := acceptedInputsEquiv first tail L hlen
  let hasResidue (xs : List Bool) := xs.count true % 3 = residue
  have restricted :
      {xs : {input : List Bool // input ∈ inputs} // hasResidue xs.val} ≃
        {s : Partition shift L target // s.val.card % 3 = residue} :=
    (toAccepted.trans e).subtypeEquiv fun xs => by
      change xs.val.count true % 3 = residue ↔ (e (toAccepted xs)).val.card % 3 = residue
      rw [hcard]
      rfl
  calc
    residueCount shift L target residue =
        Nat.card {s : Partition shift L target // s.val.card % 3 = residue} :=
      residueCount_eq_card shift L target residue
    _ = Nat.card {xs : {input : List Bool // input ∈ inputs} // hasResidue xs.val} :=
      (Nat.card_congr restricted).symm
    _ = Nat.card {xs : List Bool // xs ∈ inputs ∧ hasResidue xs} :=
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ inputs) hasResidue)
    _ = (inputs.toFinset.filter (fun xs => xs.count true % 3 = residue)).card :=
      Nat.subtype_card _ (fun _ => by simp only [Finset.mem_filter, List.mem_toFinset, hasResidue])
    _ = WeinsteinResidueReadout.residueCount (acceptedInputs tail first) residue := by
      simpa only [inputs, WeinsteinResidueReadout.residueCount, Bool.beq_eq_decide_eq] using
        (acceptedInputs_nodup tail first).card_eq_countP
          (P := fun xs => xs.count true % 3 = residue)

private theorem residueCounts_balanced (shift L target : ℕ) :
    let r := residueCount shift L target
    Int.natAbs ((r 0 : ℤ) - (r 1 : ℤ)) ≤ 1 ∧
      Int.natAbs ((r 0 : ℤ) - (r 2 : ℤ)) ≤ 1 ∧
      Int.natAbs ((r 1 : ℤ) - (r 2 : ℤ)) ≤ 1 ∧
      (r 0 = r 1 ∨ r 0 = r 2 ∨ r 1 = r 2) := by
  dsimp only
  by_cases h : Nonempty (Partition shift L target)
  · obtain ⟨witness⟩ := h
    have hlen : (normalizedWord L (weight 0 witness.val)).length = L + 1 :=
      (normalizedWord_shifted_spec shift witness.property.1).1
    have htransport :
        ∃ e : AcceptedWord L (normalizedWord L (weight 0 witness.val)) ≃ Partition shift L target,
          ∀ xs, (e xs).val.card = xs.val.count true :=
      ⟨partitionEquivShifted shift L target witness, partitionEquivShifted_card shift L target witness⟩
    generalize normalizedWord L (weight 0 witness.val) = word at hlen htransport
    cases word with
    | nil => simp at hlen
    | cons first tail =>
        have htail : tail.length = L := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨e, hcard⟩ := htransport
        rw [residueCount_eq_readout htail e hcard 0, residueCount_eq_readout htail e hcard 1,
          residueCount_eq_readout htail e hcard 2]
        exact WeinsteinResidueReadout.acceptedInputs_residueCounts_balanced tail first
  · have hempty : partitions shift L target = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      rw [partitions, Finset.mem_filter, Finset.mem_powerset] at hs
      exact h ⟨⟨s, hs⟩⟩
    simp [residueCount, hempty]

/-- Weinstein's Conjecture 3.3. The paper numbers its Fibonacci sequence by
`f_k = Nat.fib (k + 1)` for `k ≥ 1`. Position `i` at shift `a - 1` carries
`f_{a+i}`, so the `b - a + 1` positions give the distinct parts `f_a, …, f_b`. -/
theorem result (a b n : ℕ) (_ha : 0 < a) (_hab : a ≤ b) (_hn : 0 < n) :
    let r := residueCount (a - 1) (b - a + 1) n
    (∀ i j : ℕ, i < 3 → j < 3 → (r i : ℤ) - (r j : ℤ) ≤ 1) ∧
      ((r 0 : ℤ) - (r 1 : ℤ)) * ((r 0 : ℤ) - (r 2 : ℤ)) * ((r 1 : ℤ) - (r 2 : ℤ)) = 0 := by
  dsimp only
  obtain ⟨h01, h02, h12, heq⟩ := residueCounts_balanced (a - 1) (b - a + 1) n
  constructor
  · intro i j hi hj
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> omega
  · rcases heq with h | h | h <;> simp only [h, sub_self, zero_mul, mul_zero]

end WeinsteinFullClaim
