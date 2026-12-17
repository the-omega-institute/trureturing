/- GID: D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic
   mirror-E: none(waiver:noncomputational)
   anchors: []
   utility: none
   digest: Uniform upper bounds for Genkin dyadic-difference packings. -/

import D5.S3.Combinatorics.Lattices.GenkinDyadicPacking
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform upper bounds for packings in Genkin’s zero-sum lattice. -/

open scoped BigOperators Topology
open Filter

namespace GenkinPacking

/-- The labels attained by at least two elements. -/
private def repeatedLabels {α β : Type*} [DecidableEq β] (P : Finset α) (label : α → β) :
    Finset β :=
  (P.image label).filter fun b => 1 < (P.filter fun x => label x = b).card

/-- An integer vector has a one-sided unit bound if it is bounded below by `-1`
or bounded above by `1`, with a single choice for all coordinates. -/
private def OneSided {ι : Type*} (z : ι → ℤ) : Prop :=
  (∀ i, -1 ≤ z i) ∨ (∀ i, z i ≤ 1)

/-- A bounded collection with one-sided cross-label differences and two opposite
gaps in each repeated fiber has at most `|ι|² (w+1)²` repeated labels. Only the two
coordinates of the first point in each gap witness are needed in the record. -/
private theorem card_repeatedLabels_le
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
private theorem card_le_image_add_mul_repeatedLabels {α β : Type*} [DecidableEq β]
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
private theorem card_binary_image_le_of_two_centers {α ι : Type*} [Fintype ι] [DecidableEq ι]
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
private def parity {n : ℕ} (x : Coord n) (i : Fin n) : Fin 2 :=
  ⟨(x i % 2).toNat, by have := Int.emod_lt_of_pos (x i) (by decide : (0 : ℤ) < 2); omega⟩

private theorem parity_eq_iff {n : ℕ} (x y : Coord n) :
    parity x = parity y ↔ ∀ i, x i % 2 = y i % 2 := by
  constructor
  · intro h i
    have hv := congrArg (fun p => (p i).val) h
    change (x i % 2).toNat = (y i % 2).toNat at hv
    omega
  · intro h
    funext i
    exact Fin.ext (by simp [parity, h i])

private theorem opposite_gaps {n : ℕ} {x y : Coord n} (hx : InA x) (hy : InA y)
    (hxy : x ≠ y) (hp : parity x = parity y) :
    ∃ i j, 2 ≤ x i - y i ∧ x j - y j ≤ -2 := by
  have hsum : ∑ i, (x i - y i) = 0 := by
    rw [Finset.sum_sub_distrib, hx, hy, sub_zero]
  have hnz : ∃ i ∈ (Finset.univ : Finset (Fin n)), x i - y i ≠ 0 := by
    by_contra! hnz
    exact hxy (funext fun i => sub_eq_zero.mp (hnz i (Finset.mem_univ i)))
  obtain ⟨i, _, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hsum hnz
  obtain ⟨j, _, hj⟩ := Finset.exists_neg_of_sum_zero_of_exists_nonzero _ hsum hnz
  have hpi := (parity_eq_iff x y).mp hp i
  have hpj := (parity_eq_iff x y).mp hp j
  exact ⟨i, j, by omega, by omega⟩

/-- A dyadic difference with an odd coordinate is already in the undilated difference set. -/
private theorem inD_of_parity_ne {n : ℕ} {x y : Coord n}
    (h : InDyadicD (x - y)) (hp : parity x ≠ parity y) : InD (x - y) := by
  obtain ⟨k, z, hz, heq⟩ := h
  cases k with
  | zero =>
    rw [heq]
    simpa using hz
  | succ k =>
    exfalso
    apply hp
    apply (parity_eq_iff x y).mpr
    intro i
    have hcoord := congrFun heq i
    change x i - y i = (2 : ℤ)^(k + 1) * z i at hcoord
    rw [pow_succ, mul_right_comm] at hcoord
    omega

private theorem inD_bounds {d : ℕ} {z : Coord (d + 1)} (hz : InD z) (i : Fin (d + 1)) :
    -(d : ℤ) ≤ z i ∧ z i ≤ d := by
  classical
  let other := (Finset.univ : Finset (Fin (d + 1))).erase i
  have hcard : other.card = d := by simp [other]
  have hsum : (∑ j ∈ other, z j) + z i = 0 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact hz.1
  rcases hz.2 with h | h
  · have hrest : -(d : ℤ) ≤ ∑ j ∈ other, z j := by
      simpa [hcard] using Finset.sum_le_sum (s := other) (fun j _ => h j)
    have hi := h i
    cases d with
    | zero =>
      have hzero : z i = 0 := by simpa [InA, Fin.eq_zero i] using hz.1
      simp [hzero]
    | succ d => constructor <;> omega
  · have hrest : (∑ j ∈ other, z j) ≤ d := by
      simpa [hcard] using Finset.sum_le_sum (s := other) (fun j _ => h j)
    have hi := h i
    cases d with
    | zero =>
      have hzero : z i = 0 := by simpa [InA, Fin.eq_zero i] using hz.1
      simp [hzero]
    | succ d => constructor <;> omega

/-- A subset of the zero-sum lattice with all differences in the dyadic union. -/
def Feasible {n : ℕ} (P : Set (Coord n)) : Prop :=
  (∀ x ∈ P, InA x) ∧ ∀ x ∈ P, ∀ y ∈ P, InDyadicD (x - y)

private theorem diameter_bound {d : ℕ} {P : Finset (Coord (d + 1))} (hP : Feasible (SetLike.coe P))
    {a b : Coord (d + 1)} (ha : a ∈ P) (hb : b ∈ P) (hab : parity a ≠ parity b)
    {x y : Coord (d + 1)} (hx : x ∈ P) (hy : y ∈ P) (i : Fin (d + 1)) :
    x i - y i ≤ 2 * (d : ℤ) := by
  by_cases hxy : parity x = parity y
  · obtain ⟨z, hz, h⟩ : ∃ z ∈ P, parity x ≠ parity z := by
      by_cases hxa : parity x = parity a
      · exact ⟨b, hb, hxa ▸ hab⟩
      · exact ⟨a, ha, hxa⟩
    have hh : parity y ≠ parity z := hxy ▸ h
    have hxz := inD_bounds (inD_of_parity_ne (hP.2 x hx z hz) h) i
    have hyz := inD_bounds (inD_of_parity_ne (hP.2 y hy z hz) hh) i
    change -(d : ℤ) ≤ x i - z i ∧ x i - z i ≤ d at hxz
    change -(d : ℤ) ≤ y i - z i ∧ y i - z i ≤ d at hyz
    omega
  · have h := (inD_bounds (inD_of_parity_ne (hP.2 x hx y hy) hxy) i).2
    change x i - y i ≤ d at h
    omega

/-- At most `(d+1)²(2d+1)²` parity classes have two or more points in any
feasible packing on `d+1` coordinates, including a packing in a single class. -/
private theorem card_repeated_parity_le {d : ℕ} (P : Finset (Coord (d + 1))) (hP : Feasible (SetLike.coe P)) :
    (repeatedLabels P parity).card ≤ (d+1)^2 * (2*d+1)^2 := by
  classical
  by_cases hclasses : ∃ a ∈ P, ∃ b ∈ P, parity a ≠ parity b
  · obtain ⟨a, ha, b, hb, hab⟩ := hclasses
    have hnonempty (i : Fin (d + 1)) : (P.image fun x => x i).Nonempty :=
      ⟨a i, Finset.mem_image_of_mem _ ha⟩
    let lower (i : Fin (d + 1)) := (P.image fun x => x i).min' (hnonempty i)
    have hbox : ∀ x ∈ P, ∀ i, lower i ≤ x i ∧ x i ≤ lower i + (↑(2*d) : ℤ) := by
      intro x hx i
      refine ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx), ?_⟩
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hnonempty i))
      change y i = lower i at heq
      have h := diameter_bound hP ha hb hab hx hy i
      omega
    have hcross (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hxy : parity x ≠ parity y) :=
      (inD_of_parity_ne (hP.2 x hx y hy) hxy).2
    have hgap : ∀ c ∈ repeatedLabels P parity, ∃ x ∈ P, ∃ y ∈ P,
        parity x = c ∧ parity y = c ∧ ∃ i j, 2 ≤ x i - y i ∧ x j - y j ≤ -2 := by
      intro c hc
      have hf := (Finset.mem_filter.mp hc).2
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hf
      obtain ⟨hx, hxc⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hyc⟩ := Finset.mem_filter.mp hy
      exact ⟨x, hx, y, hy, hxc, hyc, opposite_gaps (hP.1 x hx) (hP.1 y hy) hxy (hxc.trans hyc.symm)⟩
    simpa using card_repeatedLabels_le P parity id lower (2*d) hbox hcross hgap
  · have hsmall : (repeatedLabels P parity).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro c e hc he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
      by_contra hxy
      exact hclasses ⟨x, hx, y, hy, hxy⟩
    exact hsmall.trans (Nat.mul_pos (by positivity) (by positivity))

/-- A zero-sum vector's full parity word is determined by its tail. -/
private theorem card_parity_le {d : ℕ} (P : Finset (Coord (d + 1)))
    (hP : ∀ x ∈ P, InA x) : (P.image parity).card ≤ 2^d := by
  classical
  let tail (b : Fin (d + 1) → Fin 2) (i : Fin d) := b i.succ
  calc
    (P.image parity).card ≤ Fintype.card (Fin d → Fin 2) := by
      refine Finset.card_le_card_of_injOn tail (t := Finset.univ) (by simp [Set.MapsTo]) ?_
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have hsx : x 0 + ∑ i : Fin d, x i.succ = 0 :=
        (Fin.sum_univ_succ _).symm.trans (hP x hx)
      have hsy : y 0 + ∑ i : Fin d, y i.succ = 0 :=
        (Fin.sum_univ_succ _).symm.trans (hP y hy)
      have hsum : ∑ i : Fin d, (x i.succ - y i.succ) =
          2 * ∑ i : Fin d, ((x i.succ - y i.succ) / 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have h := congrArg (fun t : Fin d → Fin 2 => (t i).val) hab
        change (x i.succ % 2).toNat = (y i.succ % 2).toNat at h
        omega
      rw [Finset.sum_sub_distrib] at hsum
      apply (parity_eq_iff x y).mpr
      refine Fin.cases (by omega) (fun i => ?_)
      have h := congrArg (fun t : Fin d → Fin 2 => (t i).val) hab
      change (x i.succ % 2).toNat = (y i.succ % 2).toNat at h
      omega
    _ = 2^d := by simp

private theorem sum_zero_of_two_smul {n : ℕ} {z : Coord n} (hz : InA ((2 : ℤ) • z)) :
    InA z := by
  change ∑ i, 2 * z i = 0 at hz
  rw [← Finset.mul_sum] at hz
  change ∑ i, z i = 0
  omega

/-- Dividing a feasible difference by two preserves feasibility whenever the
coordinates are divisible by two. -/
private theorem inDyadicD_of_two_smul {n : ℕ} {z : Coord n} (h : InDyadicD ((2 : ℤ) • z)) :
    InDyadicD z := by
  by_cases hz : z = 0
  · subst z
    exact ⟨0, 0, ⟨by simp [InA], Or.inl fun _ => by simp⟩, by simp⟩
  obtain ⟨k, w, hw, heq⟩ := h
  cases k with
  | zero =>
    have hw' : InD ((2 : ℤ) • z) := by
      rw [heq]
      simpa using hw
    have hp : parity ((2 : ℤ) • z) = parity (0 : Coord n) := by
      apply (parity_eq_iff _ _).mpr
      intro i
      change (2 * z i) % 2 = 0 % 2
      omega
    have hn : (2 : ℤ) • z ≠ 0 := by
      intro hh
      apply hz
      funext i
      have hi := congrFun hh i
      change 2 * z i = 0 at hi
      change z i = 0
      omega
    have hzero : InA (0 : Coord n) := by simp [InA]
    obtain ⟨i, j, hi, hj⟩ := opposite_gaps hw'.1 hzero hn hp
    rcases hw'.2 with h | h
    · have h' := h j
      simp only [Pi.zero_apply, sub_zero] at hj
      omega
    · have h' := h i
      simp only [Pi.zero_apply, sub_zero] at hi
      omega
  | succ k =>
    refine ⟨k, w, hw, ?_⟩
    funext i
    have hi := congrFun heq i
    change 2 * z i = (2 : ℤ)^(k+1) * w i at hi
    rw [pow_succ', mul_assoc] at hi
    change z i = (2 : ℤ)^k * w i
    omega

/-- Translate by an anchor and take the coordinatewise quotient by two. -/
private def halfShift {n : ℕ} (a x : Coord n) : Coord n := fun i => (x i - a i) / 2

private theorem two_halfShift_eq_sub {n : ℕ} {x a : Coord n} (hx : parity x = parity a) :
    (2 : ℤ) • halfShift a x = x - a := by
  funext i
  have hi := (parity_eq_iff x a).mp hx i
  change 2 * ((x i - a i) / 2) = x i - a i
  omega

private theorem halfShift_image_feasible {n : ℕ} {P : Finset (Coord n)}
    (hP : Feasible (SetLike.coe P)) {a : Coord n} (ha : InA a)
    (hclass : ∀ x ∈ P, parity x = parity a) : Feasible (SetLike.coe (P.image (halfShift a))) := by
  have hlin (x) (hx : x ∈ P) := two_halfShift_eq_sub (hclass x hx)
  constructor
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    apply sum_zero_of_two_smul
    rw [hlin x hx]
    change ∑ i, (x i - a i) = 0
    rw [Finset.sum_sub_distrib, hP.1 x hx, ha, sub_zero]
  · intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    apply inDyadicD_of_two_smul
    rw [smul_sub, hlin x hx, hlin y hy, sub_sub_sub_cancel_right]
    exact hP.2 x hx y hy

private theorem card_halfShift_image {n : ℕ} (P : Finset (Coord n)) (a : Coord n)
    (hclass : ∀ x ∈ P, parity x = parity a) : (P.image (halfShift a)).card = P.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hsub : x - a = y - a := by
    rw [← two_halfShift_eq_sub (hclass x hx), ← two_halfShift_eq_sub (hclass y hy), hxy]
  exact sub_left_injective hsub

/-- In an affine half-scale packing, one secondary parity fiber has the stated
stars-and-bars bound if all its differences to a fixed point are in `Dₙ`. -/
private theorem card_secondary_fiber_le {n : ℕ} (Q : Finset (Coord n)) (a y : Coord n)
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

/-- The upper bound on a single primary parity class in a feasible packing
having a point in another class. -/
private theorem card_primary_fiber_le {d : ℕ} (P : Finset (Coord (d + 1))) (hP : Feasible (SetLike.coe P))
    {a y : Coord (d + 1)} (ha : a ∈ P) (hy : y ∈ P) (hay : parity a ≠ parity y) :
    (P.filter fun x => parity x = parity a).card ≤
      2^d + (d+1)^2 * (2*d+1)^2 * (2 * (d+1 + (d+1)/4).choose ((d+1)/4)) := by
  let C := P.filter fun x => parity x = parity a
  let Q := C.image (halfShift a)
  have hclass (x) (hx : x ∈ C) : parity x = parity a := (Finset.mem_filter.mp hx).2
  have hC : Feasible (SetLike.coe C) :=
    ⟨fun x hx => hP.1 x (Finset.mem_filter.mp hx).1,
      fun x hx y hy => hP.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1⟩
  have hQ := halfShift_image_feasible hC (hP.1 a ha) hclass
  have hD (q) (hq : q ∈ Q) : InD (a + (2 : ℤ) • q - y) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rw [two_halfShift_eq_sub (hclass x hx), add_sub_cancel]
    apply inD_of_parity_ne (hP.2 x (Finset.mem_filter.mp hx).1 y hy)
    rwa [hclass x hx]
  have hcount := card_le_image_add_mul_repeatedLabels Q parity _
    (fun b _ => card_secondary_fiber_le Q a y hD b)
  rw [card_halfShift_image C a hclass] at hcount
  exact hcount.trans (Nat.add_le_add (card_parity_le Q hQ.1)
    (Nat.mul_le_mul_right _ (card_repeated_parity_le Q hQ)))

/-- A feasible packing of at least two points has a cardinality-preserving
normalization that occupies at least two parity classes. -/
private theorem exists_normalized_feasible {n : ℕ} (P : Finset (Coord n)) (hP : Feasible (SetLike.coe P))
    (hcard : 1 < P.card) :
    ∃ Q : Finset (Coord n), Feasible (SetLike.coe Q) ∧ Q.card = P.card ∧
      ∃ x ∈ Q, ∃ y ∈ Q, parity x ≠ parity y := by
  have normalize (m : ℕ) (P : Finset (Coord n)) (hP : Feasible (SetLike.coe P))
      (x : Coord n) (hx : x ∈ P) (y : Coord n) (hy : y ∈ P)
      (i : Fin n) (hm : (x i - y i).natAbs = m) (hpos : 0 < m) :
      ∃ Q : Finset (Coord n), Feasible (SetLike.coe Q) ∧ Q.card = P.card ∧
        ∃ a ∈ Q, ∃ b ∈ Q, parity a ≠ parity b := by
    induction m using Nat.strong_induction_on generalizing P x y with
    | h m ih =>
      by_cases hclasses : ∃ a ∈ P, ∃ b ∈ P, parity a ≠ parity b
      · exact ⟨P, hP, rfl, hclasses⟩
      · have hclass (z) (hz : z ∈ P) : parity z = parity y := by
          by_contra hn
          exact hclasses ⟨z, hz, y, hy, hn⟩
        let Q := P.image (halfShift y)
        have hQ := halfShift_image_feasible hP (hP.1 y hy) hclass
        have hQcard := card_halfShift_image P y hclass
        have hgap : x i - y i =
            2 * (halfShift y x i - halfShift y y i) := by
          have hi := congrFun (two_halfShift_eq_sub (hclass x hx)) i
          change 2 * halfShift y x i = x i - y i at hi
          have hzero : halfShift y y i = 0 := by simp [halfShift]
          omega
        have hm2 : m = 2 * (halfShift y x i - halfShift y y i).natAbs := by
          rw [← hm, hgap, Int.natAbs_mul]
          rfl
        obtain ⟨R, hR, hRcard, hRclasses⟩ :=
          ih _ (by omega) Q hQ (halfShift y x) (Finset.mem_image_of_mem _ hx)
            (halfShift y y) (Finset.mem_image_of_mem _ hy) rfl (by omega)
        exact ⟨R, hR, hRcard.trans hQcard, hRclasses⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have hcoord : ∃ i, x i ≠ y i := by
    by_contra! heq
    exact hxy (funext heq)
  obtain ⟨i, hi⟩ := hcoord
  exact normalize _ P hP x hx y hy i rfl (by omega)

/-- A subset of one primary class lying near two centers has at most the
midpoint count of secondary labels plus the contribution of repeated labels. -/
private theorem card_primary_subset_near_two_centers_le {d : ℕ}
    {P C : Finset (Coord (d + 1))} (hP : Feasible (SetLike.coe P)) (hC : C ⊆ P)
    {a y z : Coord (d + 1)} (ha : a ∈ P) (hy : y ∈ P) (hay : parity a ≠ parity y)
    (hclass : ∀ x ∈ C, parity x = parity a)
    (I : Finset (Fin (d + 1))) (r s : ℕ) (hdiff : ∀ i ∈ I, y i ≠ z i)
    (hnearY : ∀ x ∈ C, (Finset.univ.filter fun i => |x i - y i| ≠ 1).card ≤ r)
    (hnearZ : ∀ x ∈ C, (Finset.univ.filter fun i => |x i - z i| ≠ 1).card ≤ s) :
    C.card ≤ (2^(d+1 - I.card) * ∑ k ∈ Finset.range (r+s+1), I.card.choose k) +
      (d+1)^2 * (2*d+1)^2 * (2 * (d+1 + (d+1)/4).choose ((d+1)/4)) := by
  let Q := C.image (halfShift a)
  have hCfeasible : Feasible (SetLike.coe C) :=
    ⟨fun x hx => hP.1 x (hC hx), fun x hx y hy => hP.2 x (hC hx) y (hC hy)⟩
  have hQ := halfShift_image_feasible hCfeasible (hP.1 a ha) hclass
  have hD (q) (hq : q ∈ Q) : InD (a + (2 : ℤ) • q - y) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rw [two_halfShift_eq_sub (hclass x hx), add_sub_cancel]
    exact inD_of_parity_ne (hP.2 x (hC hx) y hy) ((hclass x hx).trans_ne hay)
  have hlabels := card_binary_image_le_of_two_centers C id
    (fun i value => parity (fun j => (value - a j) / 2) i) y z I r s hdiff hnearY hnearZ
  change (C.image (parity ∘ halfShift a)).card ≤ _ at hlabels
  rw [← Finset.image_image, Fintype.card_fin] at hlabels
  have hcount := card_le_image_add_mul_repeatedLabels Q parity _
    (fun b _ => card_secondary_fiber_le Q a y hD b)
  rw [card_halfShift_image C a hclass] at hcount
  exact hcount.trans (Nat.add_le_add hlabels
    (Nat.mul_le_mul_right _ (card_repeated_parity_le Q hQ)))

/-- Number of words in a binary ball of radius `r` on `n` coordinates. -/
private def binaryBallCount (n r : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (r + 1), n.choose k

/-- Cardinality bound for repeated parity labels. -/
private def repeatedBound (n : ℕ) : ℕ := n^2 * (2*(n-1)+1)^2

/-- Bound on the points charged to repeated secondary labels in a primary class. -/
private def secondaryExcess (n : ℕ) : ℕ :=
  repeatedBound n * (2 * (n + n/4).choose (n/4))

/-- The secondary parity label of a point relative to the primary anchor. -/
private def secondaryLabel {n : ℕ} (a x : Coord n) : Fin n → Fin 2 := parity (halfShift a x)

/-- The coordinates on which two binary words differ. -/
private def differingBits {n : ℕ} (b c : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun i => b i ≠ c i

/-- The binary word obtained by changing every bit. -/
private def flipBits {n : ℕ} (b : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if b i = 0 then 1 else 0

/-- The coordinates at a distance other than one from a center. -/
private def nonunitCoords {n : ℕ} (x y : Coord n) : Finset (Fin n) :=
  Finset.univ.filter fun i => |x i - y i| ≠ 1

private theorem parity_at_eq_iff {n : ℕ} (x y : Coord n) (i : Fin n) :
    parity x i = parity y i ↔ x i % 2 = y i % 2 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change (x i % 2).toNat = (y i % 2).toNat at hv
    omega
  · intro h
    exact Fin.ext (by simp [parity, h])

/-- Any subset of a primary class with an exterior center has at most its
secondary label count plus the uniform excess for repeated labels. -/
private theorem card_le_secondary_image_add {d : ℕ}
    {P S : Finset (Coord (d + 1))} (hP : Feasible (SetLike.coe P)) (hS : S ⊆ P)
    {a y : Coord (d + 1)} (ha : a ∈ P) (hy : y ∈ P) (hay : parity a ≠ parity y)
    (hclass : ∀ x ∈ S, parity x = parity a) :
    S.card ≤ (S.image (secondaryLabel a)).card + secondaryExcess (d + 1) := by
  classical
  let Q := S.image (halfShift a)
  have hQ : Feasible (SetLike.coe Q) := by
    constructor
    · intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      have hsum : ∑ i, ((2 : ℤ) • halfShift a x) i = 0 := by
        rw [two_halfShift_eq_sub (hclass x hx)]
        change ∑ i, (x i - a i) = 0
        rw [Finset.sum_sub_distrib, hP.1 x (hS hx), hP.1 a ha, sub_zero]
      change (∑ i, 2 * halfShift a x i) = 0 at hsum
      rw [← Finset.mul_sum] at hsum
      change (∑ i, halfShift a x i) = 0
      omega
    · intro q hq r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
      apply inDyadicD_of_two_smul
      rw [smul_sub, two_halfShift_eq_sub (hclass x hx), two_halfShift_eq_sub (hclass z hz),
        sub_sub_sub_cancel_right]
      exact hP.2 x (hS hx) z (hS hz)
  have hcard : Q.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx z hz hxz
    have heq : x - a = z - a := by
      rw [← two_halfShift_eq_sub (hclass x hx), ← two_halfShift_eq_sub (hclass z hz), hxz]
    exact sub_left_injective heq
  have hD (q) (hq : q ∈ Q) : InD (a + (2 : ℤ) • q - y) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    rw [two_halfShift_eq_sub (hclass x hx), add_sub_cancel]
    exact inD_of_parity_ne (hP.2 x (hS hx) y hy) ((hclass x hx).trans_ne hay)
  have hcount := card_le_image_add_mul_repeatedLabels Q parity _
    (fun b _ => card_secondary_fiber_le Q a y hD b)
  rw [hcard] at hcount
  have hlabels : (Q.image parity).card = (S.image (secondaryLabel a)).card := by
    rw [show Q = S.image (halfShift a) from rfl, Finset.image_image]
    rfl
  rw [hlabels] at hcount
  exact hcount.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by simpa [repeatedBound] using card_repeated_parity_le Q hQ)) _)

private theorem sum_indicator {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (∑ i, if p i then (1 : ℤ) else 0) = ((Finset.univ.filter p).card : ℤ) := by
  rw [← Finset.sum_filter]
  simp

private theorem dist_flip_eq {n : ℕ} (a y : Coord n) :
    (differingBits (parity y) (flipBits (parity a))).card =
      (Finset.univ.filter fun i => (a i - y i) % 2 = 0).card := by
  congr 1
  ext i
  have hflip : ∀ b c : Fin 2, (c ≠ (if b = 0 then 1 else 0)) ↔ c = b := by decide
  simp only [differingBits, flipBits, Finset.mem_filter, Finset.mem_univ, true_and, hflip,
    parity_at_eq_iff]
  omega

private theorem good_of_large_weight {n : ℕ} (x y a t : Coord n)
    (s : Coord n) (hs : ∀ i, s i = (a i - y i) % 2)
    (e : ℤ) (he : e = 1 ∨ e = -1) (hyx : InA (x - y))
    (ht : ∀ i, 0 ≤ t i) (heq : ∀ i, e * (x i - y i) = 2 * t i - s i)
    (hweight : 63*n/128 < (Finset.univ.filter fun i => t i % 2 ≠ 0).card) :
    (nonunitCoords x y).card ≤ n/32 ∧
      (differingBits (parity y) (flipBits (parity a))).card ≤ n/32 := by
  have hs01 (i : Fin n) : 0 ≤ s i ∧ s i ≤ 1 := by rw [hs]; omega
  have hmass : 2 * (∑ i, t i) = ∑ i, s i := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => heq i
    change ∑ i, (x i - y i) = 0 at hyx
    rw [← Finset.mul_sum, hyx, mul_zero, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    omega
  have hbits : (∑ i, t i % 2) = ((Finset.univ.filter fun i => t i % 2 ≠ 0).card : ℤ) := by
    rw [← sum_indicator]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega
  have hbits_le : (∑ i, t i % 2) ≤ ∑ i, t i := by
    apply Finset.sum_le_sum
    intro i _
    have := ht i
    omega
  have hbad : (∑ i, 4 * (if |x i - y i| ≠ 1 then (1 : ℤ) else 0)) ≤
      ∑ i, (4 * (1 - s i) + 2 * (t i - t i % 2)) := by
    apply Finset.sum_le_sum
    intro i _
    have hsi := hs01 i
    have hti := ht i
    have hi := heq i
    have hnonneg : 0 ≤ 4 * (1 - s i) + 2 * (t i - t i % 2) := by omega
    split
    · rename_i hn
      have hunit : x i - y i ≠ 1 ∧ x i - y i ≠ -1 := by
        constructor
        · intro h
          exact hn (by rw [h]; decide)
        · intro h
          exact hn (by rw [h]; decide)
      rcases he with rfl | rfl <;> omega
    · omega
  rw [← Finset.mul_sum, sum_indicator, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hbad
  have hz : (∑ i, (1 - s i)) = ((Finset.univ.filter fun i => (a i - y i) % 2 = 0).card : ℤ) := by
    rw [← sum_indicator]
    apply Finset.sum_congr rfl
    intro i _
    have hsi := hs01 i
    rw [← hs]
    split <;> omega
  rw [Finset.sum_sub_distrib] at hz
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hbad hz
  rw [dist_flip_eq]
  change 4 * ((nonunitCoords x y).card : ℤ) ≤ _ at hbad
  omega

/-- For an exterior center, at most two low-weight binary balls plus twice the
secondary excess can fail the unit-distance or opposite-parity estimates. -/
private theorem card_primary_exceptions_le {d : ℕ}
    {P : Finset (Coord (d + 1))} (hP : Feasible (SetLike.coe P))
    {a y : Coord (d + 1)} (ha : a ∈ P) (hy : y ∈ P) (hay : parity a ≠ parity y) :
    (P.filter fun x => parity x = parity a ∧
      ((d+1)/32 < (nonunitCoords x y).card ∨
       (d+1)/32 < (differingBits (parity y) (flipBits (parity a))).card)).card ≤
      2 * (binaryBallCount (d+1) (63*(d+1)/128) + secondaryExcess (d+1)) := by
  classical
  let n := d + 1
  let s (i : Fin n) := (a i - y i) % 2
  let t (e : ℤ) (x : Coord n) (i : Fin n) := (e * (x i - y i) + s i) / 2
  let E := P.filter fun x => parity x = parity a ∧
    (n/32 < (nonunitCoords x y).card ∨
      n/32 < (differingBits (parity y) (flipBits (parity a))).card)
  let side (e : ℤ) := E.filter fun x => ∀ i, -1 ≤ e * (x i - y i)
  have hclass (x) (hx : x ∈ E) := (Finset.mem_filter.mp hx).2.1
  have hmem (x) (hx : x ∈ E) := (Finset.mem_filter.mp hx).1
  have hrewrite (x) (hx : x ∈ E) (e : ℤ) (he : e = 1 ∨ e = -1) (i : Fin n) :
      e * (x i - y i) = 2 * t e x i - s i ∧
        t e x i = t e a i + e * halfShift a x i := by
    have hp := (parity_at_eq_iff x a i).mp (congrFun (hclass x hx) i)
    rcases he with rfl | rfl <;> dsimp [t, s, halfShift] <;> omega
  have hside (e : ℤ) (he : e = 1 ∨ e = -1) :
      (side e).card ≤ binaryBallCount n (63*n/128) + secondaryExcess n := by
    have hlabel : ((side e).image (secondaryLabel a)).card ≤ binaryBallCount n (63*n/128) := by
      have h := card_binary_words_le ((side e).image (secondaryLabel a)) Finset.univ
        (parity (t e a)) (63*n/128) ?_
      · simpa [binaryBallCount, n] using h
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      have hx' := (Finset.mem_filter.mp hx).1
      have hD := inD_of_parity_ne (hP.2 x (hmem x hx') y hy) ((hclass x hx').trans_ne hay)
      have hnonneg (i : Fin n) : 0 ≤ t e x i := by
        have hi := (hrewrite x hx' e he i).1
        have hl := (Finset.mem_filter.mp hx).2 i
        dsimp [s] at hi
        omega
      have hweights :
          (Finset.univ.filter fun i => secondaryLabel a x i ≠ parity (t e a) i) =
            Finset.univ.filter fun i => t e x i % 2 ≠ 0 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, secondaryLabel, ne_eq,
          parity_at_eq_iff]
        have hi := (hrewrite x hx' e he i).2
        rcases he with rfl | rfl <;> omega
      rw [hweights]
      by_contra! hweight
      have hgood := good_of_large_weight x y a (t e x) s (fun _ => rfl) e he hD.1 hnonneg
        (fun i => (hrewrite x hx' e he i).1) hweight
      exact ((Finset.mem_filter.mp hx').2.2).elim
        (fun hbad => (not_lt_of_ge hgood.1) hbad) (fun hbad => (not_lt_of_ge hgood.2) hbad)
    exact (card_le_secondary_image_add hP (fun _ hx => hmem _ (Finset.mem_filter.mp hx).1)
      ha hy hay (fun x hx => hclass x (Finset.mem_filter.mp hx).1)).trans
      (Nat.add_le_add_right hlabel _)
  have hcover : E ⊆ side 1 ∪ side (-1) := by
    intro x hx
    have hD := inD_of_parity_ne (hP.2 x (hmem x hx) y hy) ((hclass x hx).trans_ne hay)
    rcases hD.2 with hp | hm
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, by simpa using hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by simpa [add_comm] using hm⟩)
  change E.card ≤ 2 * (binaryBallCount n (63*n/128) + secondaryExcess n)
  have h := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hp := hside 1 (Or.inl rfl)
  have hm := hside (-1) (Or.inr rfl)
  omega

/-- Uniform bound on the exceptional points for a fixed exterior center. -/
private def exceptionBound (n : ℕ) : ℕ :=
  2 * (binaryBallCount n (63*n/128) + secondaryExcess n)

/-- Binary word count when two centers disagree on at least `3n/8` coordinates. -/
private def midpointBound (n : ℕ) : ℕ :=
  2^(n - (3*n+7)/8) * binaryBallCount n (n/16)

/-- A class exceeding this threshold is the only such class in its packing. -/
private def largeThreshold (n : ℕ) : ℕ :=
  (binaryBallCount n (3*n/8) + secondaryExcess n) +
    (2 * exceptionBound n + midpointBound n + secondaryExcess n)

/-- Dimension-dependent error in the global cardinality bound. -/
private def packingError (n : ℕ) : ℕ :=
  secondaryExcess n + binaryBallCount n (n/32) + repeatedBound n * largeThreshold n

private theorem card_binary_ball {n : ℕ} (B : Finset (Fin n → Fin 2))
    (b : Fin n → Fin 2) (r : ℕ) (h : ∀ w ∈ B, (differingBits w b).card ≤ r) :
    B.card ≤ binaryBallCount n r := by
  simpa [binaryBallCount, differingBits] using card_binary_words_le B Finset.univ b r h

private theorem binaryBallCount_mono {n m r s : ℕ} (hn : n ≤ m) (hr : r ≤ s) :
    binaryBallCount n r ≤ binaryBallCount m s := by
  unfold binaryBallCount
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1), m.choose k :=
      Finset.sum_le_sum fun k _ => Nat.choose_le_choose k hn
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

private def primaryFiber {n : ℕ} (P : Finset (Coord n)) (a : Coord n) :
    Finset (Coord n) := P.filter fun x => parity x = parity a

private theorem class_eq_of_mem {n : ℕ} {P : Finset (Coord n)} {a x : Coord n}
    (hx : x ∈ primaryFiber P a) : parity x = parity a :=
  (Finset.mem_filter.mp hx).2

private theorem mem_of_class {n : ℕ} {P : Finset (Coord n)} {a x : Coord n}
    (hx : x ∈ primaryFiber P a) : x ∈ P :=
  (Finset.mem_filter.mp hx).1

private theorem exists_distant_centers {d : ℕ} {P : Finset (Coord (d+1))}
    (hP : Feasible (SetLike.coe P)) {a b : Coord (d+1)} (ha : a ∈ P) (hb : b ∈ P)
    (hab : parity a ≠ parity b)
    (hlarge : binaryBallCount (d+1) (3*(d+1)/8) + secondaryExcess (d+1) <
      (primaryFiber P a).card) :
    ∃ z ∈ primaryFiber P a, (3*(d+1)+7)/8 ≤
      (differingBits (secondaryLabel a z) (secondaryLabel a a)).card := by
  have hc := card_le_secondary_image_add hP (fun _ => mem_of_class) ha hb hab
    (fun _ => class_eq_of_mem)
  by_contra! h
  have hl := card_binary_ball ((primaryFiber P a).image (secondaryLabel a))
    (secondaryLabel a a) (3*(d+1)/8) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      have := h z hz
      omega)
  omega

/-- If one primary class exceeds the threshold, all other primary classes
are bounded by the threshold. -/
private theorem other_class_le {d : ℕ} {P : Finset (Coord (d+1))} (hP : Feasible (SetLike.coe P))
    {a b : Coord (d+1)} (ha : a ∈ P) (hb : b ∈ P) (hab : parity a ≠ parity b)
    (hlarge : largeThreshold (d+1) < (primaryFiber P a).card) :
    (primaryFiber P b).card ≤ largeThreshold (d+1) := by
  classical
  let n := d+1
  have hfar : binaryBallCount n (3*n/8) + secondaryExcess n < (primaryFiber P a).card :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hlarge
  obtain ⟨z, hz, hdist⟩ := exists_distant_centers hP ha hb hab hfar
  let I := differingBits (secondaryLabel a z) (secondaryLabel a a)
  let B := primaryFiber P b
  let Bad (y : Coord n) := P.filter fun x => parity x = parity b ∧
    (n/32 < (nonunitCoords x y).card ∨
      n/32 < (differingBits (parity y) (flipBits (parity b))).card)
  let Good := B.filter fun x =>
    (nonunitCoords x a).card ≤ n/32 ∧ (nonunitCoords x z).card ≤ n/32
  have hdiff (i) (hi : i ∈ I) : a i ≠ z i := by
    have hne := (Finset.mem_filter.mp hi).2
    intro heq
    apply hne
    simp [secondaryLabel, halfShift, parity, heq]
  have hGood := card_primary_subset_near_two_centers_le hP
    (C := Good) (fun _ hx => mem_of_class (Finset.mem_filter.mp hx).1)
    hb ha hab.symm (fun _ hx => class_eq_of_mem (Finset.mem_filter.mp hx).1)
    I (n/32) (n/32) hdiff (fun _ hx => (Finset.mem_filter.mp hx).2.1)
    (fun _ hx => (Finset.mem_filter.mp hx).2.2)
  have hcount : 2^(n-I.card) * binaryBallCount I.card (n/32+n/32) ≤ midpointBound n := by
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hdist n)
    · exact binaryBallCount_mono (by simpa using I.card_le_univ) (by omega)
  have hGood' : Good.card ≤ midpointBound n + secondaryExcess n :=
    hGood.trans (Nat.add_le_add_right hcount _)
  have hBadA : (Bad a).card ≤ exceptionBound n :=
    card_primary_exceptions_le hP hb ha hab.symm
  have hbz : parity b ≠ parity z := by simpa only [class_eq_of_mem hz] using hab.symm
  have hBadZ : (Bad z).card ≤ exceptionBound n :=
    card_primary_exceptions_le hP hb (mem_of_class hz) hbz
  have hcover : B ⊆ Good ∪ (Bad a ∪ Bad z) := by
    intro x hx
    by_cases hxa : (nonunitCoords x a).card ≤ n/32
    · by_cases hxz : (nonunitCoords x z).card ≤ n/32
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxa, hxz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨mem_of_class hx, class_eq_of_mem hx, Or.inl (Nat.lt_of_not_ge hxz)⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨mem_of_class hx, class_eq_of_mem hx, Or.inl (Nat.lt_of_not_ge hxa)⟩))
  have hB := (Finset.card_le_card hcover).trans (Finset.card_union_le Good (Bad a ∪ Bad z))
  have hbad := Finset.card_union_le (Bad a) (Bad z)
  change B.card ≤ largeThreshold n
  unfold largeThreshold
  omega

private theorem exterior_close_to_flip {d : ℕ} {P : Finset (Coord (d+1))} (hP : Feasible (SetLike.coe P))
    {a y : Coord (d+1)} (ha : a ∈ P) (hy : y ∈ P) (hay : parity a ≠ parity y)
    (hlarge : exceptionBound (d+1) < (primaryFiber P a).card) :
    (differingBits (parity y) (flipBits (parity a))).card ≤ (d+1)/32 := by
  by_contra! hfar
  have hsub : primaryFiber P a ⊆ P.filter (fun x => parity x = parity a ∧
      ((d+1)/32 < (nonunitCoords x y).card ∨
        (d+1)/32 < (differingBits (parity y) (flipBits (parity a))).card)) :=
    fun _ hx => Finset.mem_filter.mpr ⟨mem_of_class hx, class_eq_of_mem hx, Or.inr hfar⟩
  have h := (Finset.card_le_card hsub).trans (card_primary_exceptions_le hP ha hy hay)
  exact (not_le_of_gt hlarge) h

private theorem feasible_subset {n : ℕ} {P Q : Finset (Coord n)} (hP : Feasible (SetLike.coe P))
    (hQ : Q ⊆ P) : Feasible (SetLike.coe Q) :=
  ⟨fun x hx => hP.1 x (hQ hx), fun x hx y hy => hP.2 x (hQ hx) y (hQ hy)⟩

private theorem card_le_image_add_repeated {d : ℕ} (P : Finset (Coord (d+1)))
    (hP : Feasible (SetLike.coe P)) (cap : ℕ)
    (hcap : ∀ a ∈ P, (primaryFiber P a).card ≤ cap) :
    P.card ≤ (P.image parity).card + repeatedBound (d+1) * cap := by
  refine (card_le_image_add_mul_repeatedLabels P parity cap ?_).trans ?_
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
    exact hcap a ha
  · apply Nat.add_le_add_left
    exact Nat.mul_le_mul_right _ (by simpa [repeatedBound] using card_repeated_parity_le P hP)

/-- Global finite cardinality bound in Genkin's dyadic packing problem. -/
private theorem card_feasible_le_add_packingError {d : ℕ} (P : Finset (Coord (d+1)))
    (hP : Feasible (SetLike.coe P)) : P.card ≤ 2^d + packingError (d+1) := by
  classical
  by_cases hsmall : P.card ≤ 1
  · exact hsmall.trans ((Nat.one_le_pow _ _ (by decide)).trans (Nat.le_add_right _ _))
  obtain ⟨Q, hQ, hcard, u, hu, v, hv, huv⟩ := exists_normalized_feasible P hP (by omega)
  rw [← hcard]
  let n := d+1
  by_cases hex : ∃ a ∈ Q, largeThreshold n < (primaryFiber Q a).card
  · obtain ⟨a, ha, haLarge⟩ := hex
    let C := primaryFiber Q a
    let R := Q \ C
    have hRsub : R ⊆ Q := fun _ hx => (Finset.mem_sdiff.mp hx).1
    have hRpar (x) (hx : x ∈ R) : parity a ≠ parity x := by
      intro heq
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hRsub hx, heq.symm⟩)
    have hRcap (x) (hx : x ∈ R) : (primaryFiber R x).card ≤ largeThreshold n := by
      have hs : primaryFiber R x ⊆ primaryFiber Q x :=
        fun _ hy => Finset.mem_filter.mpr ⟨hRsub (mem_of_class hy), class_eq_of_mem hy⟩
      exact (Finset.card_le_card hs).trans (other_class_le hQ ha (hRsub hx) (hRpar x hx) haLarge)
    have hE : exceptionBound n < C.card :=
      lt_of_le_of_lt (by unfold largeThreshold; omega) haLarge
    have hlabels : (R.image parity).card ≤ binaryBallCount n (n/32) := by
      apply card_binary_ball _ (flipBits (parity a))
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact exterior_close_to_flip hQ ha (hRsub hx) (hRpar x hx) hE
    have hRcount := (card_le_image_add_repeated R (feasible_subset hQ hRsub) _ hRcap).trans
      (Nat.add_le_add_right hlabels _)
    change R.card ≤ binaryBallCount n (n/32) + repeatedBound n * largeThreshold n at hRcount
    have hCcount : C.card ≤ 2^d + secondaryExcess n := by
      by_cases hau : parity a = parity u
      · simpa [C, primaryFiber, secondaryExcess, repeatedBound, n] using
          card_primary_fiber_le Q hQ ha hv (hau.trans_ne huv)
      · simpa [C, primaryFiber, secondaryExcess, repeatedBound, n] using
          card_primary_fiber_le Q hQ ha hu hau
    have hcover : Q ⊆ C ∪ R := by
      intro x hx
      by_cases h : x ∈ C
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have h := (Finset.card_le_card hcover).trans (Finset.card_union_le C R)
    change Q.card ≤ 2^d + packingError n
    unfold packingError
    omega
  · have hcaps : ∀ a ∈ Q, (primaryFiber Q a).card ≤ largeThreshold n :=
      fun a ha => Nat.le_of_not_gt (fun h => hex ⟨a, ha, h⟩)
    have h := (card_le_image_add_repeated Q hQ _ hcaps).trans
      (Nat.add_le_add_right (card_parity_le Q hQ.1) _)
    change Q.card ≤ 2^d + repeatedBound n * largeThreshold n at h
    change Q.card ≤ 2^d + packingError n
    unfold packingError
    omega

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
private theorem packingError_le_polynomial_mul_pow (n : ℕ) (hn : 1 ≤ n) :
    (packingError n : ℝ) ≤ 225 * (n : ℝ)^8 * packingRate^n := by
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

/-- Every feasible set in positive dimension is finite and satisfies a uniform quantitative bound. -/
theorem finite_and_ncard_le {n : ℕ} (hn : 1 ≤ n) {P : Set (Coord n)} (hP : Feasible P) :
    P.Finite ∧ (P.ncard : ℝ) ≤ (2 : ℝ)^(n-1) + 225 * (n : ℝ)^8 * (9999 / 5000 : ℝ)^n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have bound_subset (Q : Finset (Coord (d + 1))) (hQ : (Q : Set _) ⊆ P) :
      Q.card ≤ 2^d + packingError (d+1) :=
    card_feasible_le_add_packingError Q
      ⟨fun x hx => hP.1 x (hQ hx), fun x hx y hy => hP.2 x (hQ hx) y (hQ hy)⟩
  have hfin : P.Finite := by
    by_contra h
    obtain ⟨S, hS, hSfin, hcard⟩ :=
      (show P.Infinite from h).exists_subset_ncard_eq (2^d + packingError (d+1) + 1)
    have hle := bound_subset hSfin.toFinset (by simpa only [Set.Finite.coe_toFinset] using hS)
    rw [← Set.ncard_eq_toFinset_card S hSfin, hcard] at hle
    omega
  have hle := bound_subset hfin.toFinset (by simp)
  rw [← Set.ncard_eq_toFinset_card P hfin] at hle
  refine ⟨hfin, ?_⟩
  have hcast : (P.ncard : ℝ) ≤ (2 : ℝ)^d + (packingError (d+1) : ℝ) := by
    exact_mod_cast hle
  exact hcast.trans (add_le_add_right (packingError_le_polynomial_mul_pow (d+1) hn) _)

private theorem eventually_polynomial_error_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      225 * (n : ℝ)^8 * packingRate^n < ε * (2 : ℝ)^(n-1) := by
  have hratio : |packingRate / 2| < 1 := by norm_num [packingRate]
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 8 hratio).const_mul (450 : ℝ)
  have hevent : ∀ᶠ n : ℕ in atTop, 450 * ((n : ℝ)^8 * (packingRate/2)^n) < ε :=
    hlim.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hNn := hN n (le_trans (le_max_left _ _) hn)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [div_pow, pow_succ (2 : ℝ) d] at hNn
  have h := (div_lt_iff₀ (show 0 < (2 : ℝ)^d * 2 by positivity)).mp
    (show (450 * ((↑(d+1) : ℝ)^8 * packingRate^(d+1))) / ((2 : ℝ)^d * 2) < ε by
      rw [mul_div_assoc, mul_div_assoc]
      exact hNn)
  change 225 * ((d+1 : ℕ) : ℝ)^8 * packingRate^(d+1) < ε * (2 : ℝ)^d
  linarith

/-- A single dimension threshold works for every feasible set. -/
theorem eventually_ncard_set_lt_mul (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ P : Set (Coord n), Feasible P →
      (P.ncard : ℝ) < (1 + ε) * (2 : ℝ)^(n-1) := by
  obtain ⟨N, hN, herror⟩ := eventually_polynomial_error_lt ε hε
  refine ⟨N, hN, ?_⟩
  intro n hn P hP
  rw [add_mul, one_mul]
  exact (finite_and_ncard_le (hN.trans hn) hP).2.trans_lt
    (add_lt_add_right (herror n hn) _)

/-- The uniform multiplicative improvement asked for in Genkin, §9. -/
def UniformPackingGain : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ P : Set (Coord n), Feasible P ∧ (1 + ε) * (2 : ℝ)^(n-1) ≤ (P.ncard : ℝ)

/-- Genkin’s §9 uniform multiplicative improvement is impossible. -/
theorem not_uniform_packing_gain : ¬ UniformPackingGain := by
  rintro ⟨ε, hε, hgain⟩
  obtain ⟨N, hN, herror⟩ := eventually_polynomial_error_lt ε hε
  obtain ⟨P, hP, hlower⟩ := hgain N hN
  have hupper := (finite_and_ncard_le hN hP).2.trans_lt
    (add_lt_add_right (herror N le_rfl) _)
  rw [add_mul, one_mul] at hlower
  exact (not_lt_of_ge hlower) hupper

end GenkinPacking
