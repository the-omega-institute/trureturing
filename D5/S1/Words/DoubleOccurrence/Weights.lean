/- GID: D5/S1/Words/DoubleOccurrence/Weights
   generality: G
   mirror-B: D5/B/S1/Words/DoubleOccurrence/Weights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Long-block weights at each size are counted by multichoose. -/

import D5.S1.Words.DoubleOccurrence.FiniteEnumeration
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace DoubleOccurrence.FiniteCount

noncomputable def TypedMate.longs (t : TypedMate k) : Finset (Fin k) :=
  t.toMate.firsts.filter fun i => t.kind i ≠ Kind.singleton

theorem TypedMate.longs_card (t : TypedMate k) : t.longs.card = t.longCount :=
  t.longCount_eq.symm

abbrev Allocation (t : TypedMate k) (n : ℕ) :=
  {f : (↑t.longs : Type) → ℕ // t.toMate.firsts.card + t.longCount + ∑ i, f i = n}

theorem firstOccurrence_mem (q : Mate k) (i : Fin k) : q.firstOccurrence i ∈ q.firsts :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem TypedMate.kind_firstOccurrence (t : TypedMate k) (i : Fin k) :
    t.kind (t.toMate.firstOccurrence i) = t.kind i := by
  rcases le_total i (t.toMate i) with h | h
  · rw [Mate.firstOccurrence, min_eq_left h]
  · rw [Mate.firstOccurrence, min_eq_right h, t.kind_mate]

def TypedMate.longFirst (t : TypedMate k) (i : Fin k) (h : t.kind i ≠ Kind.singleton) :
    (↑t.longs : Type) :=
  ⟨t.toMate.firstOccurrence i, Finset.mem_filter.mpr
    ⟨firstOccurrence_mem _ _, by rwa [t.kind_firstOccurrence]⟩⟩

@[simp] theorem TypedMate.longFirst_mate (t : TypedMate k) (i : Fin k)
    (h : t.kind (t.toMate i) ≠ Kind.singleton) :
    t.longFirst (t.toMate i) h = t.longFirst i (by simpa only [t.kind_mate] using h) := by
  apply Subtype.ext
  exact t.toMate.firstOccurrence_mate i

noncomputable def TypedMate.inflate (t : TypedMate k) (f : (↑t.longs : Type) → ℕ) : t.toMate.Expansion where
  length i := if hi : t.kind i ≠ Kind.singleton then 2 + f (t.longFirst i hi) else 1
  length_pos i := by split <;> omega
  length_mate i := by simp [t.kind_mate]
  reversed := t.expansion.reversed
  reversed_mate := t.expansion.reversed_mate
  singleton_forward i h := by
    by_cases hi : t.kind i ≠ Kind.singleton
    · simp only [dite_eq_left hi] at h
      omega
    · simp [TypedMate.expansion, not_ne_iff.mp hi, Kind.reversed]

@[simp] theorem typedOf_inflate (t : TypedMate k) (f : (↑t.longs : Type) → ℕ) :
    typedOf (t.inflate f) = t := by
  refine TypedMate.ext (fun i => ?_) (fun i => ?_)
  · rfl
  · change kindOf (t.inflate f) i = t.kind i
    cases h : t.kind i <;> simp [kindOf, TypedMate.inflate, TypedMate.expansion, h, Kind.reversed] <;> omega

theorem TypedMate.inflate_accepts (t : TypedMate k) (f : (↑t.longs : Type) → ℕ) :
    (t.inflate f).Accepts ↔ t.expansion.Accepts := by
  rw [← (t.inflate f).normalizeLengths_accepts, ← expansion_typedOf]
  exact Iff.of_eq (congrArg (fun u : TypedMate k => u.expansion.Accepts) (typedOf_inflate t f))

theorem TypedMate.inflate_sum (t : TypedMate k) (f : (↑t.longs : Type) → ℕ) :
    t.toMate.firsts.sum (t.inflate f).length =
      t.toMate.firsts.card + t.longCount + ∑ i, f i := by
  classical
  let g (i : Fin k) : ℕ := if hi : i ∈ t.longs then 1 + f ⟨i, hi⟩ else 0
  have step (i : Fin k) (hi : i ∈ t.toMate.firsts) :
      (t.inflate f).length i = 1 + g i := by
    by_cases h : t.kind i ≠ Kind.singleton
    · have hi' : i ∈ t.longs := Finset.mem_filter.mpr ⟨hi, h⟩
      have e : t.longFirst i h = ⟨i, hi'⟩ :=
        Subtype.ext (min_eq_left ((t.toMate.mem_firsts_iff i).mp hi).le)
      simp [TypedMate.inflate, h, g, hi', e]
      omega
    · have hi' : i ∉ t.longs := fun hh => h (Finset.mem_filter.mp hh).2
      simp [TypedMate.inflate, h, g, hi']
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.add_assoc]
  congr 1
  have sub : t.longs ⊆ t.toMate.firsts := Finset.filter_subset _ _
  have hg : ∑ i ∈ t.longs, g i = ∑ i ∈ t.toMate.firsts, g i :=
    Finset.sum_subset sub (fun i _ hi => by simp [g, hi])
  rw [← hg, ← Finset.sum_attach]
  have hsum : ∑ i ∈ t.longs.attach, g i.val = ∑ i ∈ t.longs.attach, (1 + f i) :=
    Finset.sum_congr rfl (fun i _ => by simp [g, i.property])
  rw [hsum, Finset.sum_add_distrib, Finset.attach_eq_univ]
  simp [← t.longs_card]

def deflate {q : Mate k} (d : q.Expansion) (i : (↑(typedOf d).longs : Type)) : ℕ :=
  d.length i.val - 2

theorem inflate_deflate {q : Mate k} (d : q.Expansion) :
    (typedOf d).inflate (deflate d) = d := by
  refine expansion_ext (funext fun i => ?_) (funext fun i => ?_)
  · change (if h : kindOf d i ≠ Kind.singleton then
      2 + (d.length (q.firstOccurrence i) - 2) else 1) = d.length i
    have hlen : d.length (q.firstOccurrence i) = d.length i := by
      rcases le_total i (q i) with h | h
      · rw [Mate.firstOccurrence, min_eq_left h]
      · rw [Mate.firstOccurrence, min_eq_right h, d.length_mate]
    rw [hlen]
    have hpos := d.length_pos i
    by_cases h : d.length i = 1
    · simp [kindOf, h]
    · cases r : d.reversed i <;> simp [kindOf, h, r] <;> omega
  · change (typedOf d).expansion.reversed i = d.reversed i
    rw [expansion_typedOf]
    rfl

/-- Natural-valued weights of fixed total are the multiplicities of a multiset. -/
noncomputable def weightEquiv (α : Type) [Fintype α] (s : ℕ) :
    {f : α → ℕ // ∑ i, f i = s} ≃ Sym α s := by
  classical
  let e : (α → ℕ) ≃ Multiset α :=
    Finsupp.equivFunOnFinite.symm.trans Multiset.toFinsupp.toEquiv.symm
  change _ ≃ {m : Multiset α // m.card = s}
  refine e.subtypeEquiv fun f => ?_
  have hm : (e f).card = ∑ i, f i := by
    change (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm f)).card = _
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  rw [hm]

def ways (n b l : ℕ) : ℕ :=
  if b + l ≤ n then Nat.multichoose l (n - (b + l)) else 0

noncomputable instance (t : TypedMate k) (n : ℕ) : Finite (Allocation t n) := by
  apply Finite.of_injective
    (fun f : Allocation t n => (fun i => (⟨f.val i, by
      have h := Finset.single_le_sum (f := f.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hf := f.property
      omega⟩ : Fin (n + 1))))
  intro f g h
  exact Subtype.ext (funext fun i => congrArg (fun x : (↑t.longs : Type) → Fin (n + 1) => (x i).val) h)

theorem allocation_card (t : TypedMate k) (n : ℕ) :
    Nat.card (Allocation t n) = ways n t.toMate.firsts.card t.longCount := by
  classical
  by_cases h : t.toMate.firsts.card + t.longCount ≤ n
  · rw [ways, ite_eq_left h]
    let e : Allocation t n ≃ {f : (↑t.longs : Type) → ℕ //
        ∑ i, f i = n - (t.toMate.firsts.card + t.longCount)} :=
      (Equiv.refl _).subtypeEquiv (fun f => by change (t.toMate.firsts.card + t.longCount + ∑ i, f i = n) ↔ (∑ i, f i) = n - (t.toMate.firsts.card + t.longCount); omega)
    rw [Nat.card_congr (e.trans (weightEquiv _ _)), Sym.natCard_sym_eq_multichoose,
      Nat.card_eq_fintype_card, Fintype.card_coe, t.longs_card]
  · rw [ways, ite_eq_right h]
    have : IsEmpty (Allocation t n) := ⟨fun f => by have hf := f.property; omega⟩
    exact Nat.card_of_isEmpty

end DoubleOccurrence.FiniteCount
