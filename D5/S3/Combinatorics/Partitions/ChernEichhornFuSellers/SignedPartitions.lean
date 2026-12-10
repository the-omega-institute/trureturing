/- GID: D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/ChernEichhornFuSellers/SignedPartitions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed labels and binary expansion on designated odd partitions. -/

import D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The signed encoding of each occupied odd size, followed by Glaisher's binary expansion. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedModel

open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.ChargeCancellation (Label)

/-- An occupied size carries the numbers of copies before and after its mark. -/
inductive Designated where
  | absent
  | marked (before after : ℕ) (label : Label)
  deriving DecidableEq

/-- An occupied size has a one-based mark in a positive multiplicity. -/
def MarkedRecord := {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1}

/-- The present case of the model agrees with the one-based record convention. -/
def markCoordinates : (ℕ × ℕ) ≃ MarkedRecord where
  toFun p := ⟨(p.1 + p.2 + 1, p.1 + 1), by omega⟩
  invFun p := (p.val.2 - 1, p.val.1 - p.val.2)
  left_inv := by
    rintro ⟨before, after⟩
    apply Prod.ext
    · rfl
    · change before + after + 1 - (before + 1) = after
      omega
  right_inv := by
    rintro ⟨⟨multiplicity, mark⟩, lower, upper⟩
    apply Subtype.ext
    apply Prod.ext
    · change (mark - 1) + (multiplicity - mark) + 1 = multiplicity
      omega
    · change (mark - 1) + 1 = mark
      omega

structure Signed where
  first : ℕ
  second : ℕ
  positive : Bool
  negative : Bool
  deriving DecidableEq

instance : Zero Designated := ⟨.absent⟩
instance : Zero Signed := ⟨⟨0, 0, false, false⟩⟩

private def encode : Designated → Signed
  | .absent => 0
  | .marked a b .plus => ⟨a, b, true, false⟩
  | .marked a b .minus => ⟨a, b, false, true⟩
  | .marked a b .left => ⟨a, b + 1, false, false⟩
  | .marked a 0 .right => ⟨a + 1, 0, false, false⟩
  | .marked a (b + 1) .right => ⟨a, b, true, true⟩

private def decode : Signed → Designated
  | ⟨a, b, true, true⟩ => .marked a (b + 1) .right
  | ⟨a, b, true, false⟩ => .marked a b .plus
  | ⟨a, b, false, true⟩ => .marked a b .minus
  | ⟨a, b + 1, false, false⟩ => .marked a b .left
  | ⟨a + 1, 0, false, false⟩ => .marked a 0 .right
  | ⟨0, 0, false, false⟩ => .absent

def sizeEquiv : Designated ≃ Signed where
  toFun := encode
  invFun := decode
  left_inv := by
    rintro (_ | ⟨a, _ | b, _ | _ | _ | _⟩) <;> rfl
  right_inv := by
    rintro ⟨_ | a, _ | b, _ | _, _ | _⟩ <;> rfl

@[simp] theorem sizeEquiv_zero : sizeEquiv 0 = 0 := rfl

def Designated.multiplicity : Designated → ℕ
  | .absent => 0
  | .marked a b _ => a + b + 1

def Designated.charge : Designated → ℤ
  | .absent => 0
  | .marked _ _ l => l.charge

def Signed.multiplicity (x : Signed) : ℕ :=
  x.first + x.second + x.positive.toNat + x.negative.toNat

def Signed.charge (x : Signed) : ℤ :=
  (x.positive.toNat : ℤ) - x.negative.toNat

@[simp] theorem sizeEquiv_multiplicity (x : Designated) :
    (sizeEquiv x).multiplicity = x.multiplicity := by
  rcases x with _ | ⟨a, _ | b, _ | _ | _ | _⟩
  · rfl
  all_goals
    simp [sizeEquiv, encode, Signed.multiplicity, Designated.multiplicity,
      Bool.toNat, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

@[simp] theorem sizeEquiv_charge (x : Designated) :
    (sizeEquiv x).charge = x.charge := by
  rcases x with _ | ⟨a, _ | b, _ | _ | _ | _⟩ <;> rfl

/-- Arbitrarily large positive odd sizes are allowed, with finite support. -/
abbrev OddSize := {d : ℕ // d % 2 = 1}
abbrev DesignatedOdd := OddSize →₀ Designated
abbrev SignedOdd := OddSize →₀ Signed

private noncomputable def partitionEquiv : DesignatedOdd ≃ SignedOdd :=
  Finsupp.mapRange.equiv sizeEquiv sizeEquiv_zero

private theorem partitionEquiv_apply (p : DesignatedOdd) (d : OddSize) :
    partitionEquiv p d = sizeEquiv (p d) := rfl

private theorem partitionEquiv_support (p : DesignatedOdd) :
    (partitionEquiv p).support = p.support := by
  ext d
  simp only [Finsupp.mem_support_iff]
  change sizeEquiv (p d) ≠ 0 ↔ p d ≠ 0
  rw [← sizeEquiv_zero, sizeEquiv.injective.ne_iff]

noncomputable def designatedWeight (p : DesignatedOdd) : ℕ :=
  ∑ d ∈ p.support, d.val * (p d).multiplicity

private noncomputable def signedWeight (p : SignedOdd) : ℕ :=
  ∑ d ∈ p.support, d.val * (p d).multiplicity

noncomputable def designatedCharge (p : DesignatedOdd) : ℤ :=
  ∑ d ∈ p.support, (p d).charge

private noncomputable def signedCharge (p : SignedOdd) : ℤ :=
  ∑ d ∈ p.support, (p d).charge

private theorem partitionEquiv_weight (p : DesignatedOdd) :
    signedWeight (partitionEquiv p) = designatedWeight p := by
  simp only [signedWeight, designatedWeight, partitionEquiv_support,
    partitionEquiv_apply, sizeEquiv_multiplicity]

private theorem partitionEquiv_charge (p : DesignatedOdd) :
    signedCharge (partitionEquiv p) = designatedCharge p := by
  simp only [signedCharge, designatedCharge, partitionEquiv_support,
    partitionEquiv_apply, sizeEquiv_charge]

/-- The signed statistic here counts the union of the four supports at the original odd sizes. -/
structure SignedColumns where
  first : OddSize →₀ ℕ
  second : OddSize →₀ ℕ
  positive : Finset OddSize
  negative : Finset OddSize

def SignedColumns.support (c : SignedColumns) : Finset OddSize :=
  c.first.support ∪ c.second.support ∪ c.positive ∪ c.negative

private theorem signed_eq_zero (x : Signed) :
    x = 0 ↔ x.first = 0 ∧ x.second = 0 ∧ x.positive = false ∧ x.negative = false := by
  cases x
  exact Iff.of_eq (Signed.mk.injEq _ _ _ _ _ _ _ _)

private def packColumns (c : SignedColumns) : SignedOdd where
  support := c.support
  toFun d := ⟨c.first d, c.second d, decide (d ∈ c.positive), decide (d ∈ c.negative)⟩
  mem_support_toFun d := by
    simp only [SignedColumns.support, Finset.mem_union, Finsupp.mem_support_iff, Ne,
      signed_eq_zero, decide_eq_false_iff_not]
    tauto

private noncomputable def unpackColumns (p : SignedOdd) : SignedColumns where
  first := p.mapRange Signed.first rfl
  second := p.mapRange Signed.second rfl
  positive := p.support.filter fun d => (p d).positive
  negative := p.support.filter fun d => (p d).negative

/-- The zero-packed representation and the four independent components are equivalent. -/
private noncomputable def columnEquiv : SignedOdd ≃ SignedColumns where
  toFun := unpackColumns
  invFun := packColumns
  left_inv p := by
    apply Finsupp.ext
    intro d
    have absent : d ∉ p.support → p d = 0 := fun h => Finsupp.notMem_support_iff.mp h
    by_cases hd : d ∈ p.support
    · change Signed.mk (p d).first (p d).second
        (decide (d ∈ (unpackColumns p).positive)) (decide (d ∈ (unpackColumns p).negative)) = p d
      simp [unpackColumns, hd]
    · change Signed.mk (p d).first (p d).second
        (decide (d ∈ (unpackColumns p).positive)) (decide (d ∈ (unpackColumns p).negative)) = p d
      simp [unpackColumns, hd, absent hd]
      rfl
  right_inv c := by
    have pos (d : OddSize) (h : d ∈ c.positive) : d ∈ c.support := by
      simp [SignedColumns.support, h]
    have neg (d : OddSize) (h : d ∈ c.negative) : d ∈ c.support := by
      simp [SignedColumns.support, h]
    cases c with
    | mk first second positive negative =>
      simp only [unpackColumns, SignedColumns.mk.injEq]
      refine ⟨Finsupp.ext (fun _ => rfl), Finsupp.ext (fun _ => rfl), ?_, ?_⟩
      · exact Finset.ext fun d => by
          change d ∈ (packColumns ⟨first, second, positive, negative⟩).support.filter
            (fun x => decide (x ∈ positive)) ↔ d ∈ positive
          simp only [Finset.mem_filter, decide_eq_true_eq]
          exact ⟨And.right, fun h => ⟨pos d h, h⟩⟩
      · exact Finset.ext fun d => by
          change d ∈ (packColumns ⟨first, second, positive, negative⟩).support.filter
            (fun x => decide (x ∈ negative)) ↔ d ∈ negative
          simp only [Finset.mem_filter, decide_eq_true_eq]
          exact ⟨And.right, fun h => ⟨neg d h, h⟩⟩

private theorem columnEquiv_support (p : SignedOdd) : (columnEquiv p).support = p.support := by
  have h := congrArg Finsupp.support (columnEquiv.symm_apply_apply p)
  exact h

noncomputable def signedColumnsEquiv : DesignatedOdd ≃ SignedColumns :=
  partitionEquiv.trans columnEquiv

noncomputable def SignedColumns.weight (c : SignedColumns) : ℕ :=
  (∑ d ∈ c.first.support, d.val * c.first d) + (∑ d ∈ c.second.support, d.val * c.second d) +
    (∑ d ∈ c.positive, d.val) + (∑ d ∈ c.negative, d.val)

def SignedColumns.charge (c : SignedColumns) : ℤ :=
  (c.positive.card : ℤ) - c.negative.card

private theorem packColumns_weight (c : SignedColumns) :
    signedWeight (packColumns c) = c.weight := by
  change (∑ d ∈ c.support, d.val *
    (c.first d + c.second d + (decide (d ∈ c.positive)).toNat +
      (decide (d ∈ c.negative)).toNat)) = _
  simp only [Nat.mul_add, Finset.sum_add_distrib, SignedColumns.weight]
  have first : c.first.support ⊆ c.support := fun d hd => by simp [SignedColumns.support, hd]
  have second : c.second.support ⊆ c.support := fun d hd => by simp [SignedColumns.support, hd]
  have positive : c.positive ⊆ c.support := fun d hd => by simp [SignedColumns.support, hd]
  have negative : c.negative ⊆ c.support := fun d hd => by simp [SignedColumns.support, hd]
  rw [← Finset.sum_subset first
    (fun d _ hd => show d.val * c.first d = 0 by rw [Finsupp.notMem_support_iff.mp hd, mul_zero])]
  rw [← Finset.sum_subset second
    (fun d _ hd => show d.val * c.second d = 0 by rw [Finsupp.notMem_support_iff.mp hd, mul_zero])]
  have signed (parts : Finset OddSize) (subset : parts ⊆ c.support) :
      (∑ d ∈ c.support, d.val * (decide (d ∈ parts)).toNat) = ∑ d ∈ parts, d.val := by
    rw [← Finset.sum_subset subset
      (fun d _ hd => show d.val * (decide (d ∈ parts)).toNat = 0 by simp [hd])]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]
  rw [signed _ positive, signed _ negative]

private theorem packColumns_charge (c : SignedColumns) :
    signedCharge (packColumns c) = c.charge := by
  change (∑ d ∈ c.support, (((decide (d ∈ c.positive)).toNat : ℤ) -
    ((decide (d ∈ c.negative)).toNat : ℤ))) = _
  have signed (parts : Finset OddSize) (subset : parts ⊆ c.support) :
      (∑ d ∈ c.support, ((decide (d ∈ parts)).toNat : ℤ)) = parts.card := by
    rw [← Finset.sum_subset subset
      (fun d _ hd => show ((decide (d ∈ parts)).toNat : ℤ) = 0 by simp [hd])]
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]
  rw [Finset.sum_sub_distrib, SignedColumns.charge]
  rw [signed c.positive (fun d hd => by simp [SignedColumns.support, hd]),
    signed c.negative (fun d hd => by simp [SignedColumns.support, hd])]

theorem signedColumnsEquiv_weight (p : DesignatedOdd) :
    (signedColumnsEquiv p).weight = designatedWeight p := by
  rw [← packColumns_weight]
  change signedWeight (columnEquiv.symm (columnEquiv (partitionEquiv p))) = _
  rw [columnEquiv.symm_apply_apply, partitionEquiv_weight]

theorem signedColumnsEquiv_charge (p : DesignatedOdd) :
    (signedColumnsEquiv p).charge = designatedCharge p := by
  rw [← packColumns_charge]
  change signedCharge (columnEquiv.symm (columnEquiv (partitionEquiv p))) = _
  rw [columnEquiv.symm_apply_apply, partitionEquiv_charge]

/-- The concrete product carries the exact occupied-size set as a union of supports. -/
theorem signedColumnsEquiv_support (p : DesignatedOdd) :
    (signedColumnsEquiv p).support = p.support := by
  change (columnEquiv (partitionEquiv p)).support = _
  rw [columnEquiv_support, partitionEquiv_support]

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedModel

namespace D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.BinaryExpansion

open D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.SignedModel

abbrev OddMultiplicities := OddSize →₀ ℕ
abbrev PositivePart := {n : ℕ // 0 < n}
abbrev DistinctParts := Finset PositivePart

private abbrev BinaryPart := Σ _ : OddSize, ℕ

private def partCoordinates : BinaryPart ≃ PositivePart where
  toFun x :=
    ⟨2 ^ x.2 * x.1.val, Nat.mul_pos (Nat.pow_pos (by decide)) (by have := x.1.property; omega)⟩
  invFun n := ⟨⟨ordCompl[2] n.val, by
    have h := Nat.not_dvd_ordCompl Nat.prime_two n.property.ne'
    omega⟩, n.val.factorization 2⟩
  left_inv := by
    rintro ⟨⟨d, hd⟩, k⟩
    have hnd : ¬ 2 ∣ d := by omega
    have hd0 : d ≠ 0 := by omega
    have hcore := Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two hnd
    have hexp : (2 ^ k * d).factorization 2 = k := by
      rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hd0, Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnd,
        add_zero]
    exact Sigma.ext (Subtype.ext hcore) (heq_of_eq hexp)
  right_inv n := Subtype.ext (Nat.ordProj_mul_ordCompl_eq_self n.val 2)

private def bits (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

private theorem sum_bits (n : ℕ) : ∑ k ∈ bits n, 2 ^ k = n := by
  rw [Finset.sum_eq_multiset_sum]
  change ((n.bitIndices.toFinset.val).map (fun k => 2 ^ k)).sum = n
  rw [← List.toFinset_eq (l := n.bitIndices) Nat.bitIndices_nodup,
    Multiset.map_coe, Multiset.sum_coe]
  exact Nat.sum_map_two_pow_bitIndices n

private theorem bits_sum (s : Finset ℕ) : bits (∑ k ∈ s, 2 ^ k) = s := by
  have hsum : ∑ k ∈ s, 2 ^ k = (s.sort.map (fun k => 2 ^ k)).sum := by
    rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq s (· ≤ ·),
      Multiset.map_coe, Multiset.sum_coe]
  rw [hsum, bits, Nat.bitIndices_sum_map_two_pow s.sortedLT_sort, Finset.sort_toFinset]

private def expandBits (m : OddMultiplicities) : Finset BinaryPart :=
  m.support.sigma fun d => bits (m d)

private theorem mem_expandBits (m : OddMultiplicities) (d : OddSize) (k : ℕ) :
    (⟨d, k⟩ : BinaryPart) ∈ expandBits m ↔ k ∈ bits (m d) := by
  rw [expandBits, Finset.mem_sigma]
  refine ⟨And.right, fun hk => ⟨Finsupp.mem_support_iff.mpr ?_, hk⟩⟩
  intro hz
  simp [bits, hz] at hk

private def fiber (s : Finset BinaryPart) (d : OddSize) : Finset ℕ :=
  (s.filter fun x => x.1 = d).image fun x => x.2

private theorem mem_fiber (s : Finset BinaryPart) (d : OddSize) (k : ℕ) :
    k ∈ fiber s d ↔ (⟨d, k⟩ : BinaryPart) ∈ s := by
  simp only [fiber, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨⟨d, k⟩, ⟨h, rfl⟩, rfl⟩

private def groupBits (s : Finset BinaryPart) : OddMultiplicities where
  support := s.image Sigma.fst
  toFun d := ∑ k ∈ fiber s d, 2 ^ k
  mem_support_toFun d := by
    constructor
    · rintro hd
      obtain ⟨⟨a, k⟩, ha, h⟩ := Finset.mem_image.mp hd
      change a = d at h
      subst a
      exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨k, (mem_fiber s d k).mpr ha, Nat.pow_pos (by decide)⟩).ne'
    · intro hd
      by_contra hn
      apply hd
      have hempty : fiber s d = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        exact hn (Finset.mem_image.mpr ⟨⟨d, k⟩, (mem_fiber s d k).mp hk, rfl⟩)
      simp [hempty]

private theorem group_expand (m : OddMultiplicities) : groupBits (expandBits m) = m := by
  ext d
  have hf : fiber (expandBits m) d = bits (m d) :=
    Finset.ext fun k => (mem_fiber _ _ _).trans (mem_expandBits _ _ _)
  change (∑ k ∈ fiber (expandBits m) d, 2 ^ k) = m d
  rw [hf, sum_bits]

private theorem expand_group (s : Finset BinaryPart) : expandBits (groupBits s) = s := by
  apply Finset.ext
  rintro ⟨d, k⟩
  rw [mem_expandBits]
  change k ∈ bits (∑ j ∈ fiber s d, 2 ^ j) ↔ _
  rw [bits_sum, mem_fiber]

private def bitEquiv : OddMultiplicities ≃ Finset BinaryPart where
  toFun := expandBits
  invFun := groupBits
  left_inv := group_expand
  right_inv := expand_group

/-- Each set bit at odd size `d` contributes the part `2^k * d`.
The inverse groups parts by odd core and sums their powers of two. -/
def glaisherEquiv : OddMultiplicities ≃ DistinctParts :=
  bitEquiv.trans partCoordinates.finsetCongr

/-- Membership in the image reads the bit of the multiplicity at the part's odd core. -/
theorem mem_glaisherEquiv (m : OddMultiplicities) (d : OddSize) (k : ℕ)
    (n : PositivePart) (hn : n.val = 2 ^ k * d.val) :
    n ∈ glaisherEquiv m ↔ (m d).testBit k = true := by
  have hp : partCoordinates ⟨d, k⟩ = n := Subtype.ext hn.symm
  rw [← hp]
  change partCoordinates ⟨d, k⟩ ∈ (expandBits m).map partCoordinates.toEmbedding ↔ _
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_expandBits]
  simp [bits]

noncomputable def oddWeight (m : OddMultiplicities) : ℕ :=
  ∑ d ∈ m.support, d.val * m d

noncomputable def distinctWeight (s : DistinctParts) : ℕ :=
  ∑ n ∈ s, n.val

theorem glaisherEquiv_weight (m : OddMultiplicities) :
    distinctWeight (glaisherEquiv m) = oddWeight m := by
  change ∑ n ∈ (expandBits m).map partCoordinates.toEmbedding, n.val = _
  rw [Finset.sum_map, expandBits, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro d _
  change (∑ k ∈ bits (m d), 2 ^ k * d.val) = d.val * m d
  rw [← Finset.sum_mul, sum_bits, mul_comm]

end D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers.BinaryExpansion
