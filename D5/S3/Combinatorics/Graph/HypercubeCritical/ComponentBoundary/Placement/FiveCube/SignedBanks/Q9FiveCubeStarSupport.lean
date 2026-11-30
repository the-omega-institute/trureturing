/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FiveCubeStarSupport
   generality: G
   mirror-B: none(waiver:covered-by-q9-antipodal-receiver-capacity-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed Huang transport maps a five-leaf star to a centre row and unequal-label pair rows. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression

/-! The signed modulo-three transform on the five neighbors of the all-ones word. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9FiveCubeStarSupport

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeGirth (flip_comm)
open BalancedCubeComponentBoundary (flip_injective)
open Q9IsotropicHuang (flipSign)
open Q9ModThreeTransverseCompression (freeAction freeSignAction)
open private freeAction_apply freeSignAction_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private freeSignInt from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
open private matrix_flip_prefix from
  D5.S3.Combinatorics.Graph.HypercubeCritical.GrayGridComponent

local notation "𝔽₃" => ZMod 3

/-- The all-ones word has positive Huang signs on all five incident edges. -/
def center : Q 5 := fun _ => true

def leaf (i : Fin 5) : Q 5 := flip center i

def pairWord (p : Fin 5 × Fin 5) : Q 5 := flip (leaf p.1) p.2

def support {ι : Type*} [Fintype ι] (f : ι → 𝔽₃) : Finset ι :=
  univ.filter fun i => f i ≠ 0

def indices (b : Fin 5 → 𝔽₃) (a : 𝔽₃) : Finset (Fin 5) :=
  univ.filter fun i => b i = a

private theorem flipSign_prod (x : Q 5) (i : Fin 5) :
    flipSign i x = ∏ k : Fin 5, if k < i ∧ x k = false then (-1 : ℤ) else 1 := by
  apply Int.cast_injective (α := ℝ)
  rw [flipSign_cast, matrix_flip_prefix, Int.cast_prod]
  apply prod_congr rfl
  intro k _
  split_ifs <;> norm_num

private theorem pairWord_apply (i j k : Fin 5) (hij : i ≠ j) :
    pairWord (i, j) k = (if k = i ∨ k = j then false else true) := by
  by_cases hki : k = i
  · subst k
    simp [pairWord, leaf, BalancedCriticalSpectrum.flip, center, hij]
  · by_cases hkj : k = j
    · subst k
      simp [pairWord, leaf, BalancedCriticalSpectrum.flip, center, hij.symm]
    · simp [pairWord, leaf, BalancedCriticalSpectrum.flip, center, hki, hkj]

private theorem pairWord_comm (i j : Fin 5) :
    pairWord (i, j) = pairWord (j, i) := flip_comm center i j

private theorem flip_pairWord_right (i j : Fin 5) :
    flip (pairWord (i, j)) j = leaf i := BalancedCriticalSpectrum.flip_flip (leaf i) j

private theorem flip_pairWord_left (i j : Fin 5) :
    flip (pairWord (i, j)) i = leaf j := by
  rw [pairWord_comm i j, flip_pairWord_right]

private theorem flip_pairWord_ne_leaf {i j k : Fin 5}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (l : Fin 5) :
    flip (pairWord (i, j)) k ≠ leaf l := by
  intro h
  have same (t : Fin 5) (ht : t = i ∨ t = j) (htk : t ≠ k) : t = l := by
    by_contra htl
    have hh := congrFun h t
    simpa [leaf, BalancedCriticalSpectrum.flip, center, htk, htl, pairWord_apply i j t hij, ht] using hh
  exact hij ((same i (Or.inl rfl) hki.symm).trans
    (same j (Or.inr rfl) hkj.symm).symm)

theorem freeAction_center (f : Q 5 → 𝔽₃) :
    freeAction f center = ∑ i : Fin 5, f (leaf i) := by
  rw [freeAction_apply]
  apply sum_congr rfl
  intro i _
  have hs : flipSign i center = 1 := by simp [flipSign_prod, center]
  simp [hs, leaf]

/-- At the double flip through axes `i < j`, the Huang row is `b j - b i`. -/
theorem freeAction_pair {f : Q 5 → 𝔽₃}
    (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0) {i j : Fin 5} (hij : i < j) :
    freeAction f (pairWord (i, j)) = f (leaf j) - f (leaf i) := by
  let x := pairWord (i, j)
  have lower : flipSign i x = 1 := by
    rw [flipSign_prod]
    apply prod_eq_one
    intro k _
    have h (hk : k < i) : k ≠ i ∧ k ≠ j :=
      ⟨ne_of_lt hk, ne_of_lt (hk.trans hij)⟩
    by_cases hk : k < i
    · simp [x, pairWord_apply i j k (ne_of_lt hij), hk, (h hk).1, (h hk).2]
    · simp [hk]
  have upper : flipSign j x = -1 := by
    rw [flipSign_prod]
    have h (k : Fin 5) : (k < j ∧ x k = false) ↔ k = i := by
      by_cases hk : k = i
      · subst k
        simp [x, pairWord_apply i j i (ne_of_lt hij), hij]
      · by_cases hkj : k = j
        · subst k
          simp [hk]
        · simp [x, pairWord_apply i j k (ne_of_lt hij), hk, hkj]
    simp only [h, Fintype.prod_ite_eq']
  change freeAction f x = _
  rw [freeAction_apply]
  calc
    _ = ∑ k ∈ ({i, j} : Finset (Fin 5)), (flipSign k x : 𝔽₃) * f (flip x k) := by
      symm
      apply sum_subset (subset_univ _)
      intro k _ hk
      have hki : k ≠ i := fun e => hk (by simp [e])
      have hkj : k ≠ j := fun e => hk (by simp [e])
      rw [hf _ (flip_pairWord_ne_leaf (ne_of_lt hij) hki hkj), mul_zero]
    _ = _ := by
      rw [sum_pair (ne_of_lt hij), lower, upper]
      simp [x, flip_pairWord_left, flip_pairWord_right, sub_eq_add_neg]

theorem freeAction_zero_off_rows {f : Q 5 → 𝔽₃}
    (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0) {x : Q 5} (hc : x ≠ center)
    (hp : ∀ i j, i ≠ j → x ≠ pairWord (i, j)) : freeAction f x = 0 := by
  rw [freeAction_apply]
  apply sum_eq_zero
  intro k _
  have h (i : Fin 5) (he : flip x k = leaf i) : False := by
    have hx : x = pairWord (i, k) := by
      simpa only [BalancedCriticalSpectrum.flip_flip, pairWord] using congrArg (fun y => flip y k) he
    by_cases hik : i = k
    · subst k
      exact hc (hx.trans (BalancedCriticalSpectrum.flip_flip center i))
    · exact hp i k hik hx
  rw [hf _ h, mul_zero]

private theorem freeAction_pair_ne_zero {f : Q 5 → 𝔽₃}
    (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0) {i j : Fin 5} (hij : i ≠ j) :
    freeAction f (pairWord (i, j)) ≠ 0 ↔ f (leaf i) ≠ f (leaf j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [freeAction_pair hf h]
    exact not_congr (sub_eq_zero.trans eq_comm)
  · rw [pairWord_comm i j, freeAction_pair hf h]
    exact not_congr sub_eq_zero

private theorem ternary_cases (a : 𝔽₃) : a = 0 ∨ a = 1 ∨ a = -1 := by
  have ha : a.val < 3 := ZMod.val_lt a
  have h : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (ZMod.val_injective 3 h)
  · exact Or.inr (Or.inl (ZMod.val_injective 3 h))
  · exact Or.inr (Or.inr (ZMod.val_injective 3 h))

private theorem one_ne_neg_one : (1 : 𝔽₃) ≠ -1 := by
  intro h
  have he := congrArg (ZMod.val : 𝔽₃ → ℕ) h
  change (1 : ℕ) = 2 at he
  omega

private theorem mem_palette (a : 𝔽₃) : a ∈ ({0, 1, -1} : Finset 𝔽₃) := by
  simpa only [mem_insert, mem_singleton] using ternary_cases a

private theorem occupancy_sum (b : Fin 5 → 𝔽₃) :
    (indices b 0).card + (indices b 1).card + (indices b (-1)).card = 5 := by
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin 5))
    ({0, 1, -1} : Finset 𝔽₃) b
  have hfull : (univ : Finset (Fin 5)).filter (fun i => b i ∈ ({0, 1, -1} : Finset 𝔽₃)) =
      univ := filter_eq_self.mpr fun i _ => mem_palette (b i)
  rw [hfull] at h
  simpa [indices, one_ne_neg_one, add_assoc] using h

private theorem leaf_sum (b : Fin 5 → 𝔽₃) :
    (∑ i, b i) = ((indices b 1).card : 𝔽₃) - ((indices b (-1)).card : 𝔽₃) := by
  have h : (∑ a ∈ ({0, 1, -1} : Finset 𝔽₃), ∑ _i ∈ indices b a, a) = ∑ i, b i :=
    sum_fiberwise_of_maps_to' (fun i _ => mem_palette (b i)) id
  simpa [one_ne_neg_one, sum_const, nsmul_eq_mul, sub_eq_add_neg] using h.symm

-- Orient each surviving unordered pair by its two distinct ternary values.
private def valuePairs (b : Fin 5 → 𝔽₃) : Finset (Fin 5 × Fin 5) :=
  univ.filter fun p => (b p.1).val < (b p.2).val

private theorem mem_valuePairs (b : Fin 5 → 𝔽₃) (p : Fin 5 × Fin 5) :
    p ∈ valuePairs b ↔ (b p.1).val < (b p.2).val := by simp [valuePairs]

private theorem valuePairs_card (b : Fin 5 → 𝔽₃) :
    (valuePairs b).card =
      (indices b 0).card * (indices b 1).card +
      (indices b 0).card * (indices b (-1)).card +
      (indices b 1).card * (indices b (-1)).card := by
  let s := (indices b 0).product (indices b 1)
  let t := (indices b 0).product (indices b (-1))
  let u := (indices b 1).product (indices b (-1))
  have hst : Disjoint s t := by
    rw [disjoint_left]
    intro x hx hy
    exact one_ne_neg_one ((mem_filter.mp (mem_product.mp hx).2).2.symm.trans
      (mem_filter.mp (mem_product.mp hy).2).2)
  have hsu : Disjoint s u := by
    rw [disjoint_left]
    intro x hx hy
    exact zero_ne_one ((mem_filter.mp (mem_product.mp hx).1).2.symm.trans
      (mem_filter.mp (mem_product.mp hy).1).2)
  have htu : Disjoint t u := by
    rw [disjoint_left]
    intro x hx hy
    exact zero_ne_one ((mem_filter.mp (mem_product.mp hx).1).2.symm.trans
      (mem_filter.mp (mem_product.mp hy).1).2)
  have h : valuePairs b = (s ∪ t) ∪ u := by
    ext p
    rw [mem_valuePairs]
    have h0 : (0 : 𝔽₃).val = 0 := rfl
    have h1 : (1 : 𝔽₃).val = 1 := rfl
    have hm : (-1 : 𝔽₃).val = 2 := rfl
    rcases ternary_cases (b p.1) with h | h | h <;>
      rcases ternary_cases (b p.2) with h' | h' | h' <;>
      simp [s, t, u, indices, h, h', h0, h1, hm, one_ne_neg_one, Ne.symm one_ne_neg_one]
  rw [h, card_union_of_disjoint (disjoint_union_left.mpr ⟨hsu, htu⟩),
    card_union_of_disjoint hst]
  simp only [s, t, u, product_eq_sprod, card_product]

private theorem pairWord_injOn (b : Fin 5 → 𝔽₃) : Set.InjOn pairWord (valuePairs b) := by
  intro p hp q hq he
  have hp' := (mem_valuePairs b p).mp hp
  have hq' := (mem_valuePairs b q).mp hq
  have hpne : p.1 ≠ p.2 := by
    intro h
    rw [h] at hp'
    exact (lt_irrefl _) hp'
  have hqne : q.1 ≠ q.2 := by
    intro h
    rw [h] at hq'
    exact (lt_irrefl _) hq'
  have hm (k : Fin 5) : (k = p.1 ∨ k = p.2) ↔ (k = q.1 ∨ k = q.2) := by
    have h := congrFun he k
    change pairWord (p.1, p.2) k = pairWord (q.1, q.2) k at h
    rw [pairWord_apply _ _ _ hpne, pairWord_apply _ _ _ hqne] at h
    by_cases hp : k = p.1 ∨ k = p.2 <;> by_cases hq : k = q.1 ∨ k = q.2 <;>
      simp_all
  rcases (hm p.1).mp (Or.inl rfl) with h₁ | h₁ <;>
    rcases (hm p.2).mp (Or.inr rfl) with h₂ | h₂
  · exact (hpne (h₁.trans h₂.symm)).elim
  · exact Prod.ext h₁ h₂
  · rw [h₁, h₂] at hp'
    exact (lt_asymm hp' hq').elim
  · exact (hpne (h₁.trans h₂.symm)).elim

private theorem pairWord_ne_center {i j : Fin 5} (hij : i ≠ j) :
    pairWord (i, j) ≠ center := by
  intro h
  have he := congrFun h i
  simp [pairWord_apply i j i hij, center] at he

/-- The center contributes one row precisely when the sum of labels is nonzero.
The ten double-flip rows contribute once per pair of different labels. -/
theorem freeAction_support_card {f : Q 5 → 𝔽₃}
    (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0) :
    let b := fun i => f (leaf i)
    let n₀ := (indices b 0).card
    let npos := (indices b 1).card
    let nneg := (indices b (-1)).card
    (support (freeAction f)).card =
      n₀ * npos + n₀ * nneg + npos * nneg + (if (npos : 𝔽₃) - (nneg : 𝔽₃) = 0 then 0 else 1) := by
  let b := fun i => f (leaf i)
  let C := ({center} : Finset (Q 5)).filter fun x => freeAction f x ≠ 0
  let R := (valuePairs b).image pairWord
  have hR (x : Q 5) (hx : x ∈ R) : x ≠ center ∧ freeAction f x ≠ 0 := by
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp hx
    have hv := (mem_valuePairs b (i, j)).mp hp
    have hne : b i ≠ b j := by
      intro h
      change (b i).val < (b j).val at hv
      rw [h] at hv
      exact (lt_irrefl _) hv
    have hij : i ≠ j := fun h => hne (congrArg b h)
    exact ⟨pairWord_ne_center hij, (freeAction_pair_ne_zero hf hij).mpr hne⟩
  have hCR : Disjoint C R := by
    rw [disjoint_left]
    intro x hx hy
    exact (hR x hy).1 (mem_singleton.mp (mem_filter.mp hx).1)
  have hs : support (freeAction f) = C ∪ R := by
    ext x
    have hmem : x ∈ support (freeAction f) ↔ freeAction f x ≠ 0 := by simp [support]
    rw [hmem, mem_union]
    constructor
    · intro hx
      by_cases hc : x = center
      · exact Or.inl (mem_filter.mpr ⟨mem_singleton.mpr hc, hx⟩)
      · right
        by_contra hn
        apply hx (freeAction_zero_off_rows hf hc ?_)
        intro i j hij he
        have hb : b i ≠ b j := (freeAction_pair_ne_zero hf hij).mp (he ▸ hx)
        have hv : (b i).val ≠ (b j).val := fun h => hb (ZMod.val_injective 3 h)
        rcases lt_or_gt_of_ne hv with h | h
        · exact hn (mem_image.mpr ⟨(i, j), (mem_valuePairs b (i, j)).mpr h, he.symm⟩)
        · exact hn (mem_image.mpr ⟨(j, i), (mem_valuePairs b (j, i)).mpr h,
            (pairWord_comm j i).trans he.symm⟩)
    · rintro (hx | hx)
      · exact (mem_filter.mp hx).2
      · exact (hR x hx).2
  have hC : C.card = if (∑ i, b i) = 0 then 0 else 1 := by
    have hc : freeAction f center = ∑ i, b i := freeAction_center f
    by_cases h : (∑ i, b i) = 0 <;>
      simp [C, filter_singleton, hc, h]
  have hcount : R.card = (valuePairs b).card := card_image_of_injOn (pairWord_injOn b)
  change (support (freeAction f)).card = _
  rw [hs, card_union_of_disjoint hCR, hC, hcount, valuePairs_card, leaf_sum]
  exact Nat.add_comm _ _

/-- The parity sign in `J₅ = P₅ H₅` does not change the support. -/
theorem signed_support (f : Q 5 → 𝔽₃) :
    support (freeSignAction (freeAction f)) = support (freeAction f) := by
  ext x
  have hs : (freeSignInt x : 𝔽₃) ≠ 0 := by
    rw [freeSignInt, Int.cast_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    cases x i <;> simp
  simp only [support, mem_filter, mem_univ, true_and]
  change (freeSignAction (freeAction f) x ≠ 0) ↔ _
  rw [freeSignAction_apply, mul_ne_zero_iff_left hs]

/-- The same count holds for the parity-signed operator used in compression. -/
theorem signed_support_card {f : Q 5 → 𝔽₃}
    (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0) :
    let b := fun i => f (leaf i)
    let n₀ := (indices b 0).card
    let npos := (indices b 1).card
    let nneg := (indices b (-1)).card
    (support (freeSignAction (freeAction f))).card =
      n₀ * npos + n₀ * nneg + npos * nneg + (if (npos : 𝔽₃) - (nneg : 𝔽₃) = 0 then 0 else 1) := by
  dsimp only
  rw [signed_support]
  exact freeAction_support_card hf

private theorem input_card {f : Q 5 → 𝔽₃}
    (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0) :
    (support f).card = (indices (fun i => f (leaf i)) 1).card +
      (indices (fun i => f (leaf i)) (-1)).card := by
  let b := fun i => f (leaf i)
  have h : support f = (support b).image leaf := by
    ext x
    simp only [support, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      by_contra hn
      apply hx (hf x (fun i he => hn ⟨i, ?_, he.symm⟩))
      exact fun h => hx (he.symm ▸ h)
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have hleafinj : Function.Injective leaf := flip_injective center
  rw [h, card_image_of_injective _ hleafinj]
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5)))
    (fun i => b i = 0)
  have htot := occupancy_sum b
  change (indices b 0).card + (support b).card = _ at hpart
  rw [card_univ, Fintype.card_fin] at hpart
  change (support b).card = (indices b 1).card + (indices b (-1)).card
  omega

private theorem small_occupancies :
    ∀ z p m : Fin 6, z.val + p.val + m.val = 5 → 0 < p.val + m.val →
      let k := z.val * p.val + z.val * m.val + p.val * m.val +
        (if (p.val : 𝔽₃) - (m.val : 𝔽₃) = 0 then 0 else 1)
      k ≤ 5 →
        (p.val + m.val, k) = (1, 5) ∨ (p.val + m.val, k) = (5, 1) ∨
        (p.val + m.val, k) = (4, 5) ∨ (p.val + m.val, k) = (5, 4) := by
  decide +kernel

/-- A nonzero star input whose signed transform has at most five nonzero
coefficients has one of the four indicated ordered pairs of support sizes. -/
theorem signed_support_sizes {f : Q 5 → 𝔽₃}
    (hf : ∀ x, (∀ i, x ≠ leaf i) → f x = 0) (hn : 0 < (support f).card)
    (hsmall : (support (freeSignAction (freeAction f))).card ≤ 5) :
    let sizes := ((support f).card, (support (freeSignAction (freeAction f))).card)
    sizes = (1, 5) ∨ sizes = (5, 1) ∨ sizes = (4, 5) ∨ sizes = (5, 4) := by
  let b := fun i => f (leaf i)
  have hle (a : 𝔽₃) : (indices b a).card < 6 := by
    have h := card_le_univ (indices b a)
    rw [Fintype.card_fin] at h
    omega
  let z : Fin 6 := ⟨(indices b 0).card, hle 0⟩
  let p : Fin 6 := ⟨(indices b 1).card, hle 1⟩
  let m : Fin 6 := ⟨(indices b (-1)).card, hle (-1)⟩
  have hin : (support f).card = p.val + m.val := input_card hf
  have hout : (support (freeSignAction (freeAction f))).card =
      z.val * p.val + z.val * m.val + p.val * m.val +
      (if (p.val : 𝔽₃) - (m.val : 𝔽₃) = 0 then 0 else 1) := signed_support_card hf
  rw [hin] at hn
  rw [hout] at hsmall
  dsimp only
  rw [hin, hout]
  exact small_occupancies z p m (occupancy_sum b) hn hsmall

#print axioms signed_support_card
#print axioms signed_support_sizes

end Q9FiveCubeStarSupport
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
