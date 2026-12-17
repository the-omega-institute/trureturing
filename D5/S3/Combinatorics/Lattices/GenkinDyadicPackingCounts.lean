/- GID: D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts
   mirror-E: none(waiver:noncomputational)
   anchors: []
   utility: none
   digest: Counting bounds and error estimates for Genkin dyadic-difference packings. -/

import D5.S3.Combinatorics.Lattices.GenkinDyadicPacking
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Module.Pi
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting bounds for Genkin’s dyadic packings

Repeated labels, binary balls and half-scale parity fibers give the counts used in the
finite packing argument. Weighted binomial sums control the resulting error as dimension grows.
-/

open scoped BigOperators

namespace GenkinPacking.Counts

/-- The labels attained by at least two elements. -/
def repeatedLabels {α β : Type*} [DecidableEq β] (P : Finset α) (label : α → β) :
    Finset β :=
  (P.image label).filter fun b => 1 < (P.filter fun x => label x = b).card

/-- An integer vector has a one-sided unit bound if it is bounded below by `-1`
or bounded above by `1`, with a single choice for all coordinates. -/
def OneSided {ι : Type*} (z : ι → ℤ) : Prop :=
  (∀ i, -1 ≤ z i) ∨ (∀ i, z i ≤ 1)

/-- A bounded collection with one-sided cross-label differences and two opposite
gaps in each repeated fiber has at most `|ι|² (w+1)²` repeated labels. Only the two
coordinates of the first point in each gap witness are needed in the record. -/
theorem card_repeatedLabels_le
    {α β ι : Type*} [DecidableEq β] [Fintype ι]
    (P : Finset α) (label : α → β) (coord : α → ι → ℤ)
    (lower : ι → ℤ) (w : ℕ)
    (hbox : ∀ x ∈ P, ∀ i, lower i ≤ coord x i ∧ coord x i ≤ lower i + w)
    (hcross : ∀ x ∈ P, ∀ y ∈ P, label x ≠ label y → OneSided (coord x - coord y))
    (hgap : ∀ b ∈ repeatedLabels P label, ∃ x ∈ P, ∃ y ∈ P,
      label x = b ∧ label y = b ∧ ∃ i j, 2 ≤ coord x i - coord y i ∧
        coord x j - coord y j ≤ -2) :
    (repeatedLabels P label).card ≤ Fintype.card ι ^ 2 * (w + 1) ^ 2 := by
  classical
  let labels := {b // b ∈ repeatedLabels P label}
  have certificate (b : labels) := hgap b.1 b.2
  choose x hx y hy hxb hyb i j hi hj using certificate
  let code (b : labels) :
      (ι × ι) × (Fin (w + 1) × Fin (w + 1)) :=
    ((i b, j b),
      ⟨(coord (x b) (i b) - lower (i b)).toNat, by
        obtain ⟨hl, hu⟩ := hbox (x b) (hx b) (i b)
        omega⟩,
      ⟨(coord (x b) (j b) - lower (j b)).toNat, by
        obtain ⟨hl, hu⟩ := hbox (x b) (hx b) (j b)
        omega⟩)
  have hinj : Function.Injective code := by
    intro b c heq
    apply Subtype.ext
    by_contra hne
    have heqi : i b = i c := congrArg (fun q => q.1.1) heq
    have heqj : j b = j c := congrArg (fun q => q.1.2) heq
    have hxi : coord (x b) (i c) = coord (x c) (i c) := by
      have hv := congrArg (fun q => q.2.1.val) heq
      change (coord (x b) (i b) - lower (i b)).toNat =
        (coord (x c) (i c) - lower (i c)).toNat at hv
      rw [heqi] at hv
      have hb := (hbox (x b) (hx b) (i c)).1
      have hc := (hbox (x c) (hx c) (i c)).1
      omega
    have hxj : coord (x b) (j c) = coord (x c) (j c) := by
      have hv := congrArg (fun q => q.2.2.val) heq
      change (coord (x b) (j b) - lower (j b)).toNat =
        (coord (x c) (j c) - lower (j c)).toNat at hv
      rw [heqj] at hv
      have hb := (hbox (x b) (hx b) (j c)).1
      have hc := (hbox (x c) (hx c) (j c)).1
      omega
    have hbc : label (x b) ≠ label (y c) := by
      rwa [hxb, hyb]
    rcases hcross (x b) (hx b) (y c) (hy c) hbc with h | h
    · have h' := h (j c)
      change -1 ≤ coord (x b) (j c) - coord (y c) (j c) at h'
      rw [hxj] at h'
      have := hj c
      omega
    · have h' := h (i c)
      change coord (x b) (i c) - coord (y c) (i c) ≤ 1 at h'
      rw [hxi] at h'
      have := hi c
      omega
  simpa [labels, pow_two, Fintype.card_prod] using Fintype.card_le_of_injective code hinj

/-- Counting by fibers incurs at most one charge per label plus the bounded
contribution of repeated labels. -/
theorem card_le_image_add_mul_repeatedLabels {α β : Type*} [DecidableEq β]
    (P : Finset α) (label : α → β) (cap : ℕ)
    (hcap : ∀ b ∈ repeatedLabels P label, (P.filter fun x => label x = b).card ≤ cap) :
    P.card ≤ (P.image label).card + (repeatedLabels P label).card * cap := by
  rw [Finset.card_eq_sum_card_image label P]
  calc
    _ ≤ ∑ b ∈ P.image label, (1 + if 1 < (P.filter fun x => label x = b).card then cap else 0) := by
      apply Finset.sum_le_sum
      intro b hb
      split
      · rename_i h
        exact (hcap b (Finset.mem_filter.mpr ⟨hb, h⟩)).trans (Nat.le_add_left _ _)
      · omega
    _ = _ := by
      simp [Finset.sum_add_distrib, ← Finset.sum_filter, repeatedLabels]

/-- An injective assignment of nonnegative coordinate vectors of total mass
at most `m` gives the stars-and-bars bound, using one slack coordinate. -/
private theorem card_le_choose_of_sum_le {α ι : Type*} [Fintype ι]
    (P : Finset α) (f : α → ι → ℕ) (m : ℕ)
    (hinj : Set.InjOn f P) (hsum : ∀ x ∈ P, ∑ i, f x i ≤ m) :
    P.card ≤ (Fintype.card ι + m).choose m := by
  classical
  let withSlack (x : {a // a ∈ P}) : Option ι → ℕ
    | none => m - ∑ i, f x.1 i
    | some i => f x.1 i
  have hmass (x : {a // a ∈ P}) : ∑ i, withSlack x i = m := by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel (hsum x.1 x.2)
  let code (x : {a // a ∈ P}) : Sym (Option ι) m :=
    (Sym.equivNatSumOfFintype (Option ι) m).symm ⟨withSlack x, hmass x⟩
  have h := Fintype.card_le_of_injective code (by
    intro x y hxy
    have hslack : withSlack x = withSlack y :=
      congrArg Subtype.val ((Sym.equivNatSumOfFintype (Option ι) m).symm.injective hxy)
    apply Subtype.ext
    exact hinj x.2 y.2 (funext fun i => congrFun hslack (some i)))
  simpa [Sym.card_sym_eq_choose, Nat.add_right_comm] using h

/-- Nonnegative integer vectors with one fixed parity word and total mass
at most `2*m+1` are counted by their half-quotients. -/
private theorem card_le_choose_of_fixed_parity {α ι : Type*} [Fintype ι]
    (P : Finset α) (v : α → ι → ℤ) (m : ℕ) (hinj : Set.InjOn v P)
    (hnonneg : ∀ x ∈ P, ∀ i, 0 ≤ v x i)
    (hmass : ∀ x ∈ P, ∑ i, v x i ≤ 2 * (m : ℤ) + 1)
    (hparity : ∀ x ∈ P, ∀ y ∈ P, ∀ i, v x i % 2 = v y i % 2) :
    P.card ≤ (Fintype.card ι + m).choose m := by
  let f (x : α) (i : ι) := (v x i / 2).toNat
  have hf (x) (hx : x ∈ P) (i : ι) : (f x i : ℤ) = v x i / 2 := by
    exact Int.toNat_of_nonneg (Int.ediv_nonneg (hnonneg x hx i) (by decide))
  apply card_le_choose_of_sum_le P f m
  · intro x hx y hy hxy
    apply hinj hx hy
    funext i
    have h := congrFun hxy i
    have hposx := hf x hx i
    have hposy := hf y hy i
    have hmod := hparity x hx y hy i
    omega
  · intro x hx
    have hle : ∑ i, 2 * (f x i : ℤ) ≤ ∑ i, v x i := by
      apply Finset.sum_le_sum
      intro i _
      have := hf x hx i
      omega
    rw [← Finset.mul_sum, ← Nat.cast_sum] at hle
    have := hmass x hx
    omega

/-- Count binary words whose restriction to `I` differs from a reference in
at most `r` positions. The reference can be any binary word. -/
private theorem card_binary_words_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset (ι → Fin 2)) (I : Finset ι) (ref : ι → Fin 2) (r : ℕ)
    (hnear : ∀ b ∈ B, (I.filter fun i => b i ≠ ref i).card ≤ r) :
    B.card ≤ 2^(Fintype.card ι - I.card) * ∑ k ∈ Finset.range (r+1), I.card.choose k := by
  let J := Finset.univ \ I
  let masks := (Finset.range (r+1)).biUnion (fun k => I.powersetCard k)
  let mismatch (b : ι → Fin 2) := I.filter fun i => b i ≠ ref i
  let code (b : ι → Fin 2) : (J → Fin 2) × Finset ι := (fun i => b i.1, mismatch b)
  let target : Finset ((J → Fin 2) × Finset ι) := Finset.univ ×ˢ masks
  have hmaps : Set.MapsTo code B target := by
    intro b hb
    change code b ∈ target
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨(mismatch b).card, ?_, ?_⟩⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hnear b hb))
    · exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩
  have hinj : Set.InjOn code B := by
    intro b _ c _ h
    funext i
    by_cases hi : i ∈ I
    · have hm : mismatch b = mismatch c := congrArg Prod.snd h
      have heq : b i ≠ ref i ↔ c i ≠ ref i := by
        have hm' := congrArg (fun s : Finset ι => i ∈ s) hm
        simpa [mismatch, hi] using hm'
      by_cases hb : b i = ref i
      · have hc : c i = ref i := by
          by_contra hn
          exact (heq.mpr hn) hb
        exact hb.trans hc.symm
      · have hc := heq.mp hb
        have hb' : (b i).val ≠ (ref i).val := fun eq => hb (Fin.ext eq)
        have hc' : (c i).val ≠ (ref i).val := fun eq => hc (Fin.ext eq)
        apply Fin.ext
        have hbi := (b i).isLt
        have hci := (c i).isLt
        have hri := (ref i).isLt
        omega
    · have hJ : i ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
      exact congrFun (congrArg Prod.fst h) ⟨i, hJ⟩
  have hJcard : J.card = Fintype.card ι - I.card := by
    simp [J, Finset.card_sdiff_of_subset (Finset.subset_univ I)]
  calc
    B.card ≤ target.card := Finset.card_le_card_of_injOn code hmaps hinj
    _ = 2^(Fintype.card ι - I.card) * masks.card := by
      rw [show target = Finset.univ ×ˢ masks from rfl, Finset.card_product]
      simp [hJcard]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      simpa [masks] using
        (Finset.card_biUnion_le (s := Finset.range (r+1)) (t := fun k => I.powersetCard k))

/-- If an integer vector is at unit distance from each of two centers outside
at most `r` and `s` exceptional coordinates, any coordinatewise binary encoding
of the vector is pinned by the midpoints on the differing coordinates of the
centers, with at most `r+s` exceptions. -/
theorem card_binary_image_le_of_two_centers {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset α) (coord : α → ι → ℤ) (encode : ι → ℤ → Fin 2)
    (a b : ι → ℤ) (I : Finset ι) (r s : ℕ)
    (hdiff : ∀ i ∈ I, a i ≠ b i)
    (ha : ∀ x ∈ P, ((Finset.univ : Finset ι).filter fun i => |coord x i - a i| ≠ 1).card ≤ r)
    (hb : ∀ x ∈ P, ((Finset.univ : Finset ι).filter fun i => |coord x i - b i| ≠ 1).card ≤ s) :
    (P.image (fun x i => encode i (coord x i))).card ≤
      2^(Fintype.card ι - I.card) * ∑ k ∈ Finset.range (r+s+1), I.card.choose k := by
  let ref (i : ι) := encode i ((a i + b i) / 2)
  apply card_binary_words_le _ I ref (r+s)
  intro word hword
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hword
  let badA := Finset.univ.filter fun i => |coord x i - a i| ≠ 1
  let badB := Finset.univ.filter fun i => |coord x i - b i| ≠ 1
  have hsub : (I.filter fun i => encode i (coord x i) ≠ ref i) ⊆ badA ∪ badB := by
    intro i hi
    obtain ⟨hi, hne⟩ := Finset.mem_filter.mp hi
    by_contra! hgood
    have hA : |coord x i - a i| = 1 := by simpa [badA] using (Finset.notMem_union.mp hgood).1
    have hB : |coord x i - b i| = 1 := by simpa [badB] using (Finset.notMem_union.mp hgood).2
    have hmid : coord x i = (a i + b i) / 2 := by
      have hd := hdiff i hi
      rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hA hB
      rcases hA with hA | hA <;> rcases hB with hB | hB <;> omega
    exact hne (congrArg (encode i) hmid)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le badA badB).trans (Nat.add_le_add (ha x hx) (hb x hx)))

/-- Coordinatewise residues modulo two, represented by binary words. -/
def parity {n : ℕ} (x : Coord n) (i : Fin n) : Fin 2 :=
  ⟨(x i % 2).toNat, by have := Int.emod_lt_of_pos (x i) (by decide : (0 : ℤ) < 2); omega⟩

theorem parity_eq_iff {n : ℕ} (x y : Coord n) :
    parity x = parity y ↔ ∀ i, x i % 2 = y i % 2 := by
  constructor
  · intro h i
    have hv := congrArg (fun p => (p i).val) h
    change (x i % 2).toNat = (y i % 2).toNat at hv
    omega
  · intro h
    funext i
    exact Fin.ext (by simp [parity, h i])

/-- In an affine half-scale packing, one secondary parity fiber has the stated
stars-and-bars bound if all its differences to a fixed point are in `Dₙ`. -/
theorem card_secondary_fiber_le {n : ℕ} (Q : Finset (Coord n)) (a y : Coord n)
    (hD : ∀ q ∈ Q, InD (a + (2 : ℤ) • q - y))
    (b : Fin n → Fin 2) :
    (Q.filter fun q => parity q = b).card ≤
      2 * (n + n / 4).choose (n / 4) := by
  classical
  let A := Q.filter fun q => parity q = b
  let z (q : Coord n) := a + (2 : ℤ) • q - y
  let s (i : Fin n) := (a i - y i) % 2
  let tPlus (q : Coord n) (i : Fin n) := (a i - y i + s i) / 2 + q i
  let tMinus (q : Coord n) (i : Fin n) := -((a i - y i - s i) / 2) - q i
  have hsign (q : Coord n) (i : Fin n) :
      z q i = 2 * tPlus q i - s i ∧ z q i = s i - 2 * tMinus q i := by
    change a i + 2 * q i - y i = 2 * ((a i - y i + (a i - y i) % 2) / 2 + q i) - (a i - y i) % 2 ∧
      a i + 2 * q i - y i = (a i - y i) % 2 - 2 * (-((a i - y i - (a i - y i) % 2) / 2) - q i)
    omega
  have hs (i : Fin n) : 0 ≤ s i ∧ s i ≤ 1 := by
    dsimp [s]
    omega
  have hsMass : ∑ i, s i ≤ (n : ℤ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hs i).2)
  have hmass (q) (hq : q ∈ Q) :
      (∑ i, tPlus q i) ≤ 2 * (↑(n / 4) : ℤ) + 1 ∧
      (∑ i, tMinus q i) ≤ 2 * (↑(n / 4) : ℤ) + 1 := by
    have hzero := (hD q hq).1
    change ∑ i, z q i = 0 at hzero
    have hp : ∑ i, z q i = 2 * ∑ i, tPlus q i - ∑ i, s i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (hsign q i).1
    have hn : ∑ i, z q i = ∑ i, s i - 2 * ∑ i, tMinus q i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (hsign q i).2
    omega
  let plus := A.filter fun q => ∀ i, -1 ≤ z q i
  let minus := A.filter fun q => ∀ i, z q i ≤ 1
  have hplus : plus.card ≤ (n + n / 4).choose (n / 4) := by
    refine (card_le_choose_of_fixed_parity plus tPlus (n / 4) ?_ ?_ ?_ ?_).trans ?_
    · intro q _ r _ h
      funext i
      have hi := congrFun h i
      change (a i - y i + s i) / 2 + q i = (a i - y i + s i) / 2 + r i at hi
      omega
    · intro q hq i
      have hl := (Finset.mem_filter.mp hq).2 i
      have he := (hsign q i).1
      have hsi := hs i
      omega
    · intro q hq
      exact (hmass q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
    · intro q hq r hr i
      have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hr' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have he := (parity_eq_iff q r).mp (hq'.trans hr'.symm) i
      change ((a i - y i + s i) / 2 + q i) % 2 =
        ((a i - y i + s i) / 2 + r i) % 2
      omega
    · rw [Fintype.card_fin]
  have hminus : minus.card ≤ (n + n / 4).choose (n / 4) := by
    refine (card_le_choose_of_fixed_parity minus tMinus (n / 4) ?_ ?_ ?_ ?_).trans ?_
    · intro q _ r _ h
      funext i
      have hi := congrFun h i
      change -((a i - y i - s i) / 2) - q i = -((a i - y i - s i) / 2) - r i at hi
      omega
    · intro q hq i
      have hl := (Finset.mem_filter.mp hq).2 i
      have he := (hsign q i).2
      have hsi := hs i
      omega
    · intro q hq
      exact (hmass q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
    · intro q hq r hr i
      have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hr' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have he := (parity_eq_iff q r).mp (hq'.trans hr'.symm) i
      change (-((a i - y i - s i) / 2) - q i) % 2 =
        (-((a i - y i - s i) / 2) - r i) % 2
      omega
    · rw [Fintype.card_fin]
  have hcover : A ⊆ plus ∪ minus := by
    intro q hq
    rcases (hD q (Finset.mem_filter.mp hq).1).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  have h := (Finset.card_le_card hcover).trans (Finset.card_union_le plus minus)
  change A.card ≤ _
  omega

/-- Number of words in a binary ball of radius `r` on `n` coordinates. -/
def binaryBallCount (n r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (r + 1), n.choose k

/-- Cardinality bound for repeated parity labels. -/
def repeatedBound (n : ℕ) : ℕ := n^2 * (2*(n-1)+1)^2

/-- Bound on the points charged to repeated secondary labels in a primary class. -/
def secondaryExcess (n : ℕ) : ℕ :=
  repeatedBound n * (2 * (n + n/4).choose (n/4))

/-- The coordinates on which two binary words differ. -/
def differingBits {n : ℕ} (b c : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => b i ≠ c i

theorem card_binary_ball {n : ℕ} (B : Finset (Fin n → Fin 2))
    (b : Fin n → Fin 2) (r : ℕ) (h : ∀ w ∈ B, (differingBits w b).card ≤ r) :
    B.card ≤ binaryBallCount n r := by
  simpa [binaryBallCount, differingBits] using card_binary_words_le B Finset.univ b r h

theorem binaryBallCount_mono {n m r s : ℕ} (hn : n ≤ m) (hr : r ≤ s) :
    binaryBallCount n r ≤ binaryBallCount m s := by
  unfold binaryBallCount
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1), m.choose k :=
      Finset.sum_le_sum fun k _ => Nat.choose_le_choose k hn
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- Uniform bound on the exceptional points for a fixed exterior center. -/
def exceptionBound (n : ℕ) : ℕ :=
  2 * (binaryBallCount n (63*n/128) + secondaryExcess n)

/-- Binary word count when two centers disagree on at least `3n/8` coordinates. -/
def midpointBound (n : ℕ) : ℕ :=
  2^(n - (3*n+7)/8) * binaryBallCount n (n/16)

/-- A class exceeding this threshold is the only such class in its packing. -/
def largeThreshold (n : ℕ) : ℕ :=
  (binaryBallCount n (3*n/8) + secondaryExcess n) +
    (2 * exceptionBound n + midpointBound n + secondaryExcess n)

/-- Dimension-dependent error in the global cardinality bound. -/
def packingError (n : ℕ) : ℕ :=
  secondaryExcess n + binaryBallCount n (n/32) + repeatedBound n * largeThreshold n

private theorem binaryBallCount_weighted (n r : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) (hr : r ≤ n) : (binaryBallCount n r : ℝ) * x^r ≤ (1+x)^n := by
  rw [binaryBallCount, Nat.cast_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1), (n.choose k : ℝ) * x^k := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hx hx1 (by have := Finset.mem_range.mp hk; omega)) (by positivity)
    _ ≤ ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * x^k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hr 1))
      · intro k _ _
        positivity
    _ = _ := by
      rw [add_comm (1 : ℝ) x, add_pow]
      apply Finset.sum_congr rfl
      intro i _
      rw [one_pow, mul_one, mul_comm]

private theorem binaryBallCount_rate {n r a b : ℕ} {x q : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hq : 0 ≤ q) (hb : b ≠ 0)
    (hr : b*r ≤ a*n) (hrn : r ≤ n) (hbase : (1+x)^b ≤ q^b * x^a) :
    (binaryBallCount n r : ℝ) ≤ q^n := by
  apply le_of_pow_le_pow_left₀ hb (pow_nonneg hq _)
  apply le_of_mul_le_mul_right (a := x^(a*n)) _ (by positivity)
  calc
    (binaryBallCount n r : ℝ)^b * x^(a*n) ≤
        (binaryBallCount n r : ℝ)^b * x^(r*b) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx1 (by rwa [Nat.mul_comm r b]))
        (by positivity)
    _ = ((binaryBallCount n r : ℝ) * x^r)^b := by rw [mul_pow, pow_mul]
    _ ≤ ((1+x)^n)^b := pow_le_pow_left₀ (by positivity) (binaryBallCount_weighted n r hx.le hx1 hrn) _
    _ = ((1+x)^b)^n := by rw [← pow_mul, Nat.mul_comm n b, pow_mul]
    _ ≤ (q^b * x^a)^n := pow_le_pow_left₀ (by positivity) hbase _
    _ = (q^n)^b * x^(a*n) := by rw [mul_pow, ← pow_mul, Nat.mul_comm b n, pow_mul, pow_mul]

/-- A rational exponential rate for the global error. -/
private noncomputable def packingRate : ℝ := 9999 / 5000

private theorem lowWeight_le_rate (n : ℕ) :
    (binaryBallCount n (63*n/128) : ℝ) ≤ packingRate^n := by
  apply binaryBallCount_rate (a := 63) (b := 128) (x := (63/65 : ℝ))
    (by norm_num) (by norm_num) (by norm_num [packingRate]) (by decide) (by omega) (by omega)
  norm_num [packingRate]

private theorem farBall_le_rate (n : ℕ) :
    (binaryBallCount n (3*n/8) : ℝ) ≤ packingRate^n := by
  apply binaryBallCount_rate (a := 3) (b := 8) (x := (3/5 : ℝ))
    (by norm_num) (by norm_num) (by norm_num [packingRate]) (by decide) (by omega) (by omega)
  norm_num [packingRate]

private theorem smallBall_le (n r : ℕ) (hr : r ≤ n/16) :
    (binaryBallCount n r : ℝ) ≤ (51/40 : ℝ)^n := by
  apply binaryBallCount_rate (a := 1) (b := 16) (x := (1/16 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega) (by omega)
  norm_num

private theorem exteriorBall_le_rate (n : ℕ) :
    (binaryBallCount n (n/32) : ℝ) ≤ packingRate^n :=
  (smallBall_le n _ (by omega)).trans (pow_le_pow_left₀ (by norm_num) (by norm_num [packingRate]) _)

private theorem midpointBound_le_rate (n : ℕ) : (midpointBound n : ℝ) ≤ packingRate^n := by
  let k := n - (3*n+7)/8
  have hk : 8*k ≤ 5*n := by dsimp [k]; omega
  have hmul : (2 : ℝ)^k * (51/40 : ℝ)^n ≤ packingRate^n := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by norm_num [packingRate])
    calc
      ((2 : ℝ)^k * (51/40 : ℝ)^n)^8 =
          (2 : ℝ)^(8*k) * ((51/40 : ℝ)^8)^n := by
        rw [mul_pow, ← pow_mul (2 : ℝ), Nat.mul_comm k 8,
          ← pow_mul (51/40 : ℝ), Nat.mul_comm n 8, pow_mul (51/40 : ℝ)]
      _ ≤ (2 : ℝ)^(5*n) * ((51/40 : ℝ)^8)^n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
      _ = ((2 : ℝ)^5 * (51/40 : ℝ)^8)^n := by rw [mul_pow, pow_mul]
      _ ≤ (packingRate^8)^n :=
        pow_le_pow_left₀ (by positivity) (by norm_num [packingRate]) _
      _ = (packingRate^n)^8 := by rw [← pow_mul, Nat.mul_comm 8 n, pow_mul]
  unfold midpointBound
  push_cast
  exact (mul_le_mul_of_nonneg_left (smallBall_le n _ le_rfl) (by positivity)).trans hmul

private theorem starsBars_le_rate (n : ℕ) : ((n + n/4).choose (n/4) : ℝ) ≤ packingRate^n := by
  let m := n/4
  have hm : 4*m ≤ n := by dsimp [m]; omega
  let C : ℝ := ((n+m).choose m : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm : C * (1/4 : ℝ)^m ≤ (5/4 : ℝ)^(n+m) := by
    have h := binaryBallCount_weighted (n+m) m (x := (1/4 : ℝ)) (by norm_num) (by norm_num) (by omega)
    have hchoose : (n+m).choose m ≤ binaryBallCount (n+m) m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hc : C ≤ (binaryBallCount (n+m) m : ℝ) := by
      dsimp [C]
      exact_mod_cast hchoose
    have h' := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1/4 : ℝ)^m)).trans h
    norm_num at h' ⊢
    exact h'
  change C ≤ packingRate^n
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num [packingRate])
  have hscaled : C^4 * (1/4 : ℝ)^(4*m) ≤ (5/4 : ℝ)^(4*(n+m)) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ C*(1/4 : ℝ)^m) hterm 4
    rwa [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m 4, Nat.mul_comm (n+m) 4] at h
  have hc : C^4 ≤ (5/4 : ℝ)^(4*(n+m)) * (4 : ℝ)^(4*m) := by
    apply le_of_mul_le_mul_right (a := (1/4 : ℝ)^(4*m)) _ (by positivity)
    have hcancel : (4 : ℝ)^(4*m) * (1/4 : ℝ)^(4*m) = 1 := by rw [← mul_pow]; norm_num
    rwa [mul_assoc, hcancel, mul_one]
  calc
    C^4 ≤ (5/4 : ℝ)^(4*(n+m)) * (4 : ℝ)^(4*m) := hc
    _ ≤ (5/4 : ℝ)^(5*n) * (4 : ℝ)^n := by
      apply mul_le_mul <;> try positivity
      · exact pow_le_pow_right₀ (by norm_num) (by omega)
      · exact pow_le_pow_right₀ (by norm_num) hm
    _ = ((5/4 : ℝ)^5 * 4)^n := by rw [mul_pow, pow_mul]
    _ ≤ (packingRate^4)^n := pow_le_pow_left₀ (by positivity) (by norm_num [packingRate]) _
    _ = (packingRate^n)^4 := by rw [← pow_mul, Nat.mul_comm 4 n, pow_mul]

/-- An explicit sub-`2^n` bound on the global error. -/
theorem packingError_le_polynomial_mul_pow (n : ℕ) (hn : 1 ≤ n) :
    (packingError n : ℝ) ≤ 225 * (n : ℝ)^8 * (9999 / 5000 : ℝ)^n := by
  change (packingError n : ℝ) ≤ 225 * (n : ℝ)^8 * packingRate^n
  let p : ℝ := (n : ℝ)^4
  let R := packingRate^n
  have hp : 1 ≤ p := one_le_pow₀ (by exact_mod_cast hn)
  have hp0 : 0 ≤ p := by positivity
  have hR0 : 0 ≤ R := by dsimp [R, packingRate]; positivity
  have hRp : R ≤ p*R := by simpa using mul_le_mul_of_nonneg_right hp hR0
  have hL : (repeatedBound n : ℝ) ≤ 4*p := by
    have hwidthNat : ((2*(n-1)+1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show 2*(n-1)+1 ≤ 2*n by omega)
    have hwidth : 2 * ((n-1 : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hwidthNat
    unfold repeatedBound
    push_cast
    calc
      _ ≤ (n : ℝ)^2 * (2 * (n : ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hwidth _) (by positivity)
      _ = 4*p := by dsimp [p]; ring
  have hE : (secondaryExcess n : ℝ) ≤ 8*p*R := by
    unfold secondaryExcess
    push_cast
    calc
      _ ≤ (4*p) * (2*R) := mul_le_mul hL
        (mul_le_mul_of_nonneg_left (starsBars_le_rate n) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hF : (exceptionBound n : ℝ) ≤ 18*p*R := by
    unfold exceptionBound
    push_cast
    have hb := (lowWeight_le_rate n).trans hRp
    linarith
  have hT : (largeThreshold n : ℝ) ≤ 54*p*R := by
    unfold largeThreshold
    push_cast
    have hf := (farBall_le_rate n).trans hRp
    have hm := (midpointBound_le_rate n).trans hRp
    linarith
  have hpR : p*R ≤ p^2*R := by
    have h := mul_le_mul_of_nonneg_right hp hp0
    rw [one_mul, ← pow_two] at h
    exact mul_le_mul_of_nonneg_right h hR0
  unfold packingError
  push_cast
  have hb := (exteriorBall_le_rate n).trans hRp
  calc
    _ ≤ 8*p*R + p*R + (4*p)*(54*p*R) :=
      add_le_add (add_le_add hE hb) (mul_le_mul hL hT (by positivity) (by positivity))
    _ ≤ 225*p^2*R := by linarith [hpR]
    _ = _ := by dsimp [p, R]; ring

end GenkinPacking.Counts
