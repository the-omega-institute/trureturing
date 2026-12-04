/- GID: D5/S3/Combinatorics/Partitions/DeWittKeith/EvenRank
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/DeWittKeith/EvenRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counting the proposed even rank by conjugation and size doubling. -/

import D5.S3.Combinatorics.Partitions.DeWittKeith.Progressions
import Mathlib.Data.Fintype.Sum

/-!
# The even proposed rank of DeWitt–Keith

The parity classes use the order `(a,m,b,k)` of arXiv:2507.13566v1.
The product-residue split and the size-doubling map follow Lemmas 3 and 6.
-/

namespace D5.S3.Combinatorics.Partitions.DeWittKeith

abbrev ParityClassAt (N : ℕ) (a m b k : ℕ) :=
  {x : AtWeight N // x.val.parityClass = (a, m, b, k)}

/-- OEEO with the second size–multiplicity product equal to 2 modulo 4. -/
abbrev SecondProductClass (N : ℕ) :=
  {x : AtWeight N // x.val.parityClass = (1, 0, 0, 1) ∧ (x.val.b * x.val.k) % 4 = 2}

private abbrev FirstProductClass (N : ℕ) :=
  {x : AtWeight N // x.val.parityClass = (1, 0, 0, 1) ∧ (x.val.a * x.val.m) % 4 = 2}

private theorem parityClass_iff (x : Partition) (a m b k : ℕ) :
    x.parityClass = (a, m, b, k) ↔
      x.a % 2 = a ∧ x.m % 2 = m ∧ x.b % 2 = b ∧ x.k % 2 = k := by
  simp only [Partition.parityClass, Prod.mk.injEq]

/-- Multiplication by an odd number leaves the residue modulo four of an even number unchanged. -/
private theorem odd_mul_even_mod_four {a m : ℕ} (ha : a % 2 = 1) (hm : m % 2 = 0) :
    (a * m) % 4 = m % 4 := by
  have ha' : a % 4 % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  have hm' : m % 4 % 2 = 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  have hcases : m % 4 = 0 ∨ m % 4 = 2 := by omega
  rw [Nat.mul_mod]
  rcases hcases with h | h
  · simp [h]
  · rw [h]
    omega

/-- A distinguished pair `(a,m)` and the other pair `(b,k)`, before sorting by size. -/
@[ext] private structure DistinguishedPairs (N : ℕ) (P Q : ℕ → ℕ → Prop) where
  a : ℕ
  b : ℕ
  m : ℕ
  k : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  m_pos : 0 < m
  k_pos : 0 < k
  distinct : a ≠ b
  weight : a * m + b * k = N
  selected : P a m
  other : Q b k

private abbrev OrderedPairs (N : ℕ) (P Q : ℕ → ℕ → Prop) :=
  {x : AtWeight N // P x.val.a x.val.m ∧ Q x.val.b x.val.k}

private def sortPairs (N : ℕ) (P Q : ℕ → ℕ → Prop) :
    DistinguishedPairs N P Q ≃ OrderedPairs N P Q ⊕ OrderedPairs N Q P where
  toFun x :=
    if h : x.b < x.a then
      .inl ⟨⟨⟨x.a, x.b, x.m, x.k, h, x.b_pos, x.m_pos, x.k_pos⟩, x.weight⟩,
        x.selected, x.other⟩
    else
      .inr ⟨⟨⟨x.b, x.a, x.k, x.m, by have := x.distinct; omega, x.a_pos, x.k_pos, x.m_pos⟩,
        by simpa only [Partition.weight, add_comm] using x.weight⟩, x.other, x.selected⟩
  invFun
    | .inl ⟨⟨x, hw⟩, hp, hq⟩ =>
      ⟨x.a, x.b, x.m, x.k, x.b_pos.trans x.size_lt, x.b_pos, x.m_pos, x.k_pos,
        x.size_lt.ne', hw, hp, hq⟩
    | .inr ⟨⟨x, hw⟩, hq, hp⟩ =>
      ⟨x.b, x.a, x.k, x.m, x.b_pos, x.b_pos.trans x.size_lt, x.k_pos, x.m_pos,
        x.size_lt.ne, by simpa only [Partition.weight, add_comm] using hw, hp, hq⟩
  left_inv x := by
    dsimp
    by_cases h : x.b < x.a
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
  right_inv := by
    rintro (⟨⟨x, hw⟩, hp, hq⟩ | ⟨⟨x, hw⟩, hq, hp⟩)
    · simp only [dite_eq_left x.size_lt]
    · simp only [dite_eq_right x.size_lt.not_gt]

private abbrev SourcePair (a m : ℕ) := a % 2 = 1 ∧ m % 4 = 2
private abbrev OtherPair (b k : ℕ) := b % 2 = 1 ∧ k % 4 = 0
private abbrev DoubledPair (a m : ℕ) := a % 4 = 2 ∧ m % 2 = 1

private abbrev HalvingTarget (N : ℕ) :=
  {x : DistinguishedPairs N DoubledPair OtherPair // x.a / 2 ≠ x.b}

/-- Double the selected size and halve its multiplicity, preserving its product. -/
private def scalePair (N : ℕ) : DistinguishedPairs N SourcePair OtherPair ≃ HalvingTarget N where
  toFun x := by
    obtain ⟨ha, hm⟩ := x.selected
    have hmp := x.m_pos
    refine ⟨⟨2 * x.a, x.b, x.m / 2, x.k, by have := x.a_pos; omega, x.b_pos, by omega,
      x.k_pos, by have := x.other.1; omega, ?_, ⟨by omega, by omega⟩, x.other⟩,
      by simpa using x.distinct⟩
    have he : 2 * (x.m / 2) = x.m := by omega
    rw [mul_comm 2 x.a, mul_assoc, he, x.weight]
  invFun x := by
    obtain ⟨ha, hm⟩ := x.val.selected
    have hap := x.val.a_pos
    refine ⟨x.val.a / 2, x.val.b, 2 * x.val.m, x.val.k, by omega, x.val.b_pos,
      by have := x.val.m_pos; omega, x.val.k_pos, x.property, ?_,
      ⟨by omega, by omega⟩, x.val.other⟩
    have he : x.val.a / 2 * 2 = x.val.a := by omega
    rw [← mul_assoc, he, x.val.weight]
  left_inv x := by
    have hm := x.selected.2
    ext <;> dsimp <;> omega
  right_inv x := by
    have ha := x.val.selected.1
    apply Subtype.ext
    ext <;> dsimp <;> omega

private theorem pair_residue_split {N : ℕ} (hN : N % 4 = 2) (x : AtWeight N)
    (ha : x.val.a % 2 = 1) (hb : x.val.b % 2 = 1)
    (hm : x.val.m % 2 = 0) (hk : x.val.k % 2 = 0) :
    x.val.m % 4 = 2 ∧ x.val.k % 4 = 0 ∨ x.val.m % 4 = 0 ∧ x.val.k % 4 = 2 := by
  have hw : (x.val.a * x.val.m + x.val.b * x.val.k) % 4 = 2 := by
    change x.val.weight % 4 = 2
    rw [x.property, hN]
  rw [Nat.add_mod, odd_mul_even_mod_four ha hm, odd_mul_even_mod_four hb hk] at hw
  have hm' : x.val.m % 4 % 2 = 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  have hk' : x.val.k % 4 % 2 = 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  omega

private def splitSubtype {α : Type*} {p q r : α → Prop} [DecidablePred q]
    (cover : ∀ x, p x ↔ q x ∨ r x) (disjoint : ∀ x, q x → ¬r x) :
    {x // p x} ≃ {x // q x} ⊕ {x // r x} where
  toFun x := if h : q x.val then .inl ⟨x.val, h⟩ else
    .inr ⟨x.val, ((cover x.val).mp x.property).resolve_left h⟩
  invFun
    | .inl x => ⟨x.val, (cover _).mpr (Or.inl x.property)⟩
    | .inr x => ⟨x.val, (cover _).mpr (Or.inr x.property)⟩
  left_inv x := by
    dsimp
    by_cases h : q x.val
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
  right_inv := by
    rintro (x | x)
    · simp only [dite_eq_left x.property]
    · have h : ¬q x.val := fun h => disjoint _ h x.property
      simp only [dite_eq_right h]

private def sourceEquiv {N : ℕ} (hN : N % 4 = 2) :
    ParityClassAt N 1 0 1 0 ≃ DistinguishedPairs N SourcePair OtherPair :=
  (splitSubtype (q := fun x : AtWeight N => SourcePair x.val.a x.val.m ∧ OtherPair x.val.b x.val.k)
      (r := fun x => OtherPair x.val.a x.val.m ∧ SourcePair x.val.b x.val.k)
      (by
        intro x
        rw [parityClass_iff]
        constructor
        · rintro ⟨ha, hm, hb, hk⟩
          rcases pair_residue_split hN x ha hb hm hk with ⟨hm', hk'⟩ | ⟨hm', hk'⟩
          · exact Or.inl ⟨⟨ha, hm'⟩, hb, hk'⟩
          · exact Or.inr ⟨⟨ha, hm'⟩, hb, hk'⟩
        · rintro (⟨⟨ha, hm⟩, hb, hk⟩ | ⟨⟨ha, hm⟩, hb, hk⟩) <;>
            exact ⟨ha, by omega, hb, by omega⟩)
      (by rintro x ⟨⟨_, hm⟩, _⟩ ⟨⟨_, hm'⟩, _⟩; omega)).trans
    (sortPairs N SourcePair OtherPair).symm

private theorem other_residue {N u v : ℕ} (hN : N % 4 = 2) (hw : u + v = N)
    (hu : u % 4 = 2) : v % 4 = 0 := by
  have h := congrArg (· % 4) hw
  rw [Nat.add_mod, hu, hN] at h
  omega

private theorem left_target_iff {N : ℕ} (hN : N % 4 = 2) (x : AtWeight N) :
    (DoubledPair x.val.a x.val.m ∧ OtherPair x.val.b x.val.k ∧ x.val.a / 2 ≠ x.val.b) ↔
      x.val.parityClass = (0, 1, 1, 0) ∧ (x.val.a * x.val.m) % 4 = 2 ∧
        x.val.a ≠ 2 * x.val.b := by
  rw [parityClass_iff]
  constructor
  · rintro ⟨⟨ha, hm⟩, ⟨hb, hk⟩, hne⟩
    have ha' : x.val.a % 2 = 0 := by omega
    have hp : (x.val.a * x.val.m) % 4 = 2 := by
      rw [mul_comm, odd_mul_even_mod_four hm ha', ha]
    exact ⟨⟨ha', hm, hb, by omega⟩, hp, by omega⟩
  · rintro ⟨⟨ha, hm, hb, hk⟩, hp, hne⟩
    rw [mul_comm, odd_mul_even_mod_four hm ha] at hp
    have huv : (x.val.a * x.val.m) % 4 = 2 := by
      rw [mul_comm, odd_mul_even_mod_four hm ha, hp]
    have hbk := other_residue hN x.property huv
    rw [odd_mul_even_mod_four hb hk] at hbk
    exact ⟨⟨hp, hm⟩, ⟨hb, hbk⟩, by omega⟩

private theorem right_target_iff {N : ℕ} (hN : N % 4 = 2) (x : AtWeight N) :
    (OtherPair x.val.a x.val.m ∧ DoubledPair x.val.b x.val.k ∧ x.val.b / 2 ≠ x.val.a) ↔
      x.val.parityClass = (1, 0, 0, 1) ∧ (x.val.b * x.val.k) % 4 = 2 := by
  rw [parityClass_iff]
  constructor
  · rintro ⟨⟨ha, hm⟩, ⟨hb, hk⟩, _⟩
    have hb' : x.val.b % 2 = 0 := by omega
    have hp : (x.val.b * x.val.k) % 4 = 2 := by
      rw [mul_comm, odd_mul_even_mod_four hk hb', hb]
    exact ⟨⟨ha, by omega, hb', hk⟩, hp⟩
  · rintro ⟨⟨ha, hm, hb, hk⟩, hp⟩
    have hw : x.val.b * x.val.k + x.val.a * x.val.m = N := by
      simpa only [Partition.weight, add_comm] using x.property
    have ham := other_residue hN hw hp
    rw [odd_mul_even_mod_four ha hm] at ham
    rw [mul_comm, odd_mul_even_mod_four hk hb] at hp
    have hlt := x.val.size_lt
    exact ⟨⟨ha, ham⟩, ⟨hp, hk⟩, by omega⟩

private def targetEquiv {N : ℕ} (hN : N % 4 = 2) :
    HalvingTarget N ≃ DoublingTarget N ⊕ SecondProductClass N := by
  let e := sortPairs N DoubledPair OtherPair
  let good : OrderedPairs N DoubledPair OtherPair ⊕ OrderedPairs N OtherPair DoubledPair → Prop :=
    Sum.elim (fun x => x.val.val.a / 2 ≠ x.val.val.b) (fun x => x.val.val.b / 2 ≠ x.val.val.a)
  have h (x : DistinguishedPairs N DoubledPair OtherPair) : x.a / 2 ≠ x.b ↔ good (e x) := by
    dsimp [e, sortPairs]
    split <;> rfl
  let left : {x : OrderedPairs N DoubledPair OtherPair // x.val.val.a / 2 ≠ x.val.val.b} ≃
      DoublingTarget N := (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun x : AtWeight N => DoubledPair x.val.a x.val.m ∧ OtherPair x.val.b x.val.k)
    (fun x => x.val.a / 2 ≠ x.val.b)).trans
      (Equiv.subtypeEquivRight fun x => and_assoc.trans (left_target_iff hN x))
  let right : {x : OrderedPairs N OtherPair DoubledPair // x.val.val.b / 2 ≠ x.val.val.a} ≃
      SecondProductClass N := (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun x : AtWeight N => OtherPair x.val.a x.val.m ∧ DoubledPair x.val.b x.val.k)
    (fun x => x.val.b / 2 ≠ x.val.a)).trans
      (Equiv.subtypeEquivRight fun x => and_assoc.trans (right_target_iff hN x))
  exact (Equiv.subtypeEquiv e h).trans
    ((Equiv.subtypeSum (p := good)).trans (Equiv.sumCongr left right))

/-- The OEOE class splits into the two possible size orders after doubling. -/
def sizeDoublingEquiv {N : ℕ} (hN : N % 4 = 2) :
    ParityClassAt N 1 0 1 0 ≃ DoublingTarget N ⊕ SecondProductClass N :=
  (sourceEquiv hN).trans ((scalePair N).trans (targetEquiv hN))

private def conjugateAtWeight (N : ℕ) : AtWeight N ≃ AtWeight N where
  toFun x := ⟨x.val.conjugate, x.val.weight_conjugate.trans x.property⟩
  invFun x := ⟨x.val.conjugate, x.val.weight_conjugate.trans x.property⟩
  left_inv x := Subtype.ext (Partition.conjugate_involutive x.val)
  right_inv x := Subtype.ext (Partition.conjugate_involutive x.val)

private theorem conjugate_class_iff {N : ℕ} (x : AtWeight N) :
    x.val.parityClass = (0, 1, 0, 0) ↔
      ((conjugateAtWeight N) x).val.parityClass = (1, 0, 1, 0) := by
  change x.val.parityClass = (0, 1, 0, 0) ↔ x.val.conjugate.parityClass = (1, 0, 1, 0)
  simp only [parityClass_iff, Partition.conjugate]
  have h := x.val.size_lt
  omega

private theorem conjugate_products_iff {N : ℕ} (x : AtWeight N) :
    (x.val.parityClass = (1, 0, 0, 1) ∧ (x.val.a * x.val.m) % 4 = 2) ↔
      ((conjugateAtWeight N) x).val.parityClass = (1, 0, 0, 1) ∧
        (((conjugateAtWeight N) x).val.b * ((conjugateAtWeight N) x).val.k) % 4 = 2 := by
  have hlt := x.val.size_lt
  have hclass : x.val.parityClass = (1, 0, 0, 1) ↔
      x.val.conjugate.parityClass = (1, 0, 0, 1) := by
    simp only [parityClass_iff, Partition.conjugate]
    omega
  change (_ ∧ _) ↔ x.val.conjugate.parityClass = (1, 0, 0, 1) ∧
    (x.val.m * (x.val.a - x.val.b)) % 4 = 2
  rw [← hclass]
  refine and_congr_right fun hpar => ?_
  obtain ⟨ha, hm, hb, _⟩ := (parityClass_iff x.val 1 0 0 1).mp hpar
  have hab : (x.val.a - x.val.b) % 2 = 1 := by omega
  rw [odd_mul_even_mod_four ha hm, Nat.mul_comm x.val.m, odd_mul_even_mod_four hab hm]

private theorem mixed_products_split {N : ℕ} (hN : N % 4 = 2) {x : AtWeight N}
    (hc : x.val.parityClass = (1, 0, 0, 1)) :
    ((x.val.a * x.val.m) % 4 = 2 ↔ ¬ (x.val.b * x.val.k) % 4 = 2) := by
  obtain ⟨ha, hm, hb, hk⟩ := (parityClass_iff x.val 1 0 0 1).mp hc
  have hw : (x.val.a * x.val.m + x.val.b * x.val.k) % 4 = 2 := by
    change x.val.weight % 4 = 2
    rw [x.property, hN]
  rw [Nat.add_mod, odd_mul_even_mod_four ha hm, mul_comm x.val.b x.val.k,
    odd_mul_even_mod_four hk hb] at hw
  rw [odd_mul_even_mod_four ha hm, mul_comm x.val.b x.val.k, odd_mul_even_mod_four hk hb]
  have hm' : x.val.m % 4 % 2 = 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  have hb' : x.val.b % 4 % 2 = 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  omega

private def evenRankEquiv {N : ℕ} (hN : N % 4 = 2) :
    {x : AtWeight N // x.val.rankTwo % 2 = 0} ≃
      ParityClassAt N 0 1 0 0 ⊕ (ParityClassAt N 1 0 1 0 ⊕ ParityClassAt N 1 0 0 1) :=
  (splitSubtype
      (q := fun x : AtWeight N => x.val.parityClass = (0, 1, 0, 0))
      (r := fun x => x.val.parityClass = (1, 0, 1, 0) ∨ x.val.parityClass = (1, 0, 0, 1))
      (fun x => (x.val.even_rank_classes (by rw [x.property, hN])).1)
      (by
        intro x
        simp only [parityClass_iff]
        omega)).trans
    (Equiv.sumCongr (Equiv.refl _) (splitSubtype
      (fun _ => Iff.rfl)
      (by
        intro x
        simp only [parityClass_iff]
        omega)))

private def mixedClassEquiv {N : ℕ} (hN : N % 4 = 2) :
    ParityClassAt N 1 0 0 1 ≃ FirstProductClass N ⊕ SecondProductClass N :=
  splitSubtype
    (by
      intro x
      constructor
      · intro hpar
        by_cases h : (x.val.b * x.val.k) % 4 = 2
        · exact Or.inr ⟨hpar, h⟩
        · exact Or.inl ⟨hpar, (mixed_products_split hN hpar).mpr h⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h)
    (fun _ h h' => (mixed_products_split hN h.1).mp h.2 h'.2)

noncomputable instance (N : ℕ) : Fintype (DoublingTarget N) := by
  classical
  exact Fintype.ofInjective Subtype.val Subtype.val_injective

/-- Before doubling, conjugation pairs EOEE with OEOE and the two OEEO product classes. -/
theorem rankTwo_even_count_by_classes {N : ℕ} (hN : N % 4 = 2) :
    rankCount N Partition.rankTwo 0 =
      2 * (Fintype.card (ParityClassAt N 1 0 1 0) + Fintype.card (SecondProductClass N)) := by
  have heven := Fintype.card_congr (evenRankEquiv hN)
  have houter : Fintype.card (ParityClassAt N 0 1 0 0) =
      Fintype.card (ParityClassAt N 1 0 1 0) :=
    Fintype.card_congr (Equiv.subtypeEquiv (conjugateAtWeight N) conjugate_class_iff)
  have hmixed := Fintype.card_congr (mixedClassEquiv hN)
  have hinner : Fintype.card (FirstProductClass N) = Fintype.card (SecondProductClass N) :=
    Fintype.card_congr (Equiv.subtypeEquiv (conjugateAtWeight N) conjugate_products_iff)
  simp only [Fintype.card_sum] at heven hmixed
  change rankCount N Partition.rankTwo 0 = _ at heven
  rw [houter, hmixed, hinner] at heven
  omega

/-- The exact even-class count at every weight congruent to 2 modulo 4. -/
theorem rankTwo_even_count {N : ℕ} (hN : N % 4 = 2) :
    rankCount N Partition.rankTwo 0 =
      2 * Fintype.card (SwapDomain N) + 4 * Fintype.card (SecondProductClass N) := by
  have hscale := Fintype.card_congr (sizeDoublingEquiv hN)
  rw [Fintype.card_sum, Fintype.card_congr (doublingTargetEquivSwapDomain N)] at hscale
  rw [rankTwo_even_count_by_classes hN, hscale]
  omega

theorem rankTwo_even_count_mod_four {N : ℕ} (hN : N % 4 = 2) :
    rankCount N Partition.rankTwo 0 % 4 = (2 * Fintype.card (SwapDomain N)) % 4 := by
  rw [rankTwo_even_count hN]
  omega

/-- The even proposed-rank class in all five progressions of Conjecture 1. -/
theorem Progression.rankTwo_even_mod_four (p : Progression) (n : ℕ) :
    rankCount (p.weight n) Partition.rankTwo 0 % 4 = 0 := by
  have hN : p.weight n % 4 = 2 := by
    rw [p.weight_eq_twice_halfWeight]
    have hodd := p.halfWeight_odd n
    omega
  exact (rankTwo_even_count_mod_four hN).trans (p.swapContribution_mod_four n)

end D5.S3.Combinatorics.Partitions.DeWittKeith
