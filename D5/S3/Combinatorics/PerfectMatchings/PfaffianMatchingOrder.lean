/- GID: D5/S3/Combinatorics/PerfectMatchings/PfaffianMatchingOrder
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/PfaffianMatchingOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic reorientation, vertex scaling, deletion and uncrossing on the frozen matching board. -/

import D5.S0.Certificates.Combinatorics.NormalizedPfaffian
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Ordered moves on the frozen partner involutions and their Pfaffian crossing terms. -/

open scoped BigOperators

namespace D5.S3.Combinatorics.PerfectMatchings.PfaffianMatchingOrder

open D5.S0.Certificates.Combinatorics.DeformedJucysMurphyNoncommutation (P)
open D5.S0.Certificates.Combinatorics.NormalizedPfaffianCount
open D5.S0.Certificates.IshikawaKoutschanMotzkinPfaffianRefutation (pfaffian)
open CanonicalPairListing (listingEquiv)

noncomputable section

private theorem mem_lower {k : ℕ} {p : P k} {x : Pos k} :
    x ∈ lowerEndpoints p ↔ x < p.val x := by simp [lowerEndpoints]

private theorem mem_cross {k : ℕ} {p : P k} {x y : Pos k} :
    (x, y) ∈ crossingPairs p ↔ x < y ∧ y < p.val x ∧ p.val x < p.val y := by
  simp only [crossingPairs, Finset.mem_filter, Finset.mem_univ, true_and, mem_lower]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁.trans h₂, h₂.trans h₃, h₁, h₂, h₃⟩

/-- Each undirected edge is read once, from the lower endpoint. -/
def matchingProduct {k : ℕ} {R : Type*} [CommMonoid R]
    (w : Pos k → Pos k → R) (p : P k) : R :=
  ∏ x : lowerEndpoints p, w x.val (p.val x.val)

/-- The summand using the frozen crossing coefficient. -/
def signedProduct {k : ℕ} {R : Type*} [CommRing R]
    (w : Pos k → Pos k → R) (p : P k) : R :=
  crossingCoefficient p * matchingProduct w p

/-- The finite enumeration inherited from the frozen normalized listings. -/
@[instance_reducible] def matchingFintype (k : ℕ) : Fintype (P k) := Fintype.ofEquiv _ (listingEquiv k)

attribute [local instance] matchingFintype

/-- Reindex the frozen listing sum through the exact listing equivalence. -/
theorem pfaffian_eq_sum_signedProduct {k : ℕ} {R : Type*} [CommRing R]
    (w : Matrix (Pos k) (Pos k) R) :
    pfaffian w = ∑ p : P k, signedProduct w p := by
  rw [pfaffian_eq_crossing_sum, ← Finset.sum_attach]
  exact Fintype.sum_equiv (listingEquiv k) _ (signedProduct w) (fun _ => rfl)

/-- The frozen Pfaffian uses strictly upper entries. -/
theorem pfaffian_upper_congr {k : ℕ} {R : Type*} [CommRing R]
    (v w : Matrix (Pos k) (Pos k) R) (h : ∀ i j, i < j → v i j = w i j) :
    pfaffian v = pfaffian w := by
  rw [pfaffian_eq_sum_signedProduct, pfaffian_eq_sum_signedProduct]
  apply Finset.sum_congr rfl
  intro p _
  unfold signedProduct matchingProduct
  congr 1
  exact Finset.prod_congr rfl (fun x _ => h _ _ (mem_lower.mp x.property))

/-- Transport partner maps along a vertex permutation, mapping old labels to new labels. -/
def reindex {k : ℕ} (e : Equiv.Perm (Pos k)) (p : P k) : P k :=
  ⟨fun x => e (p.val (e.symm x)), by
    constructor
    · intro x
      change e (p.val (e.symm (e (p.val (e.symm x))))) = x
      have hp := p.property.1 (e.symm x)
      rw [Equiv.symm_apply_apply, hp, Equiv.apply_symm_apply]
    · intro x h
      change e (p.val (e.symm x)) = x at h
      exact p.property.2 _ (by simpa using congrArg e.symm h)⟩

@[simp] private theorem reindex_apply {k : ℕ} (e : Equiv.Perm (Pos k)) (p : P k) (x : Pos k) :
    (reindex e p).val (e x) = e (p.val x) := by simp [reindex]

/-- The inverse reindexing sends each new vertex back along the inverse permutation. -/
def reindexEquiv {k : ℕ} (e : Equiv.Perm (Pos k)) : P k ≃ P k where
  toFun := reindex e
  invFun := reindex e.symm
  left_inv p := by
    apply Subtype.ext
    funext x
    simp [reindex]
  right_inv p := by
    apply Subtype.ext
    funext x
    simp [reindex]

private def low {k : ℕ} (p : P k) (x : Pos k) : lowerEndpoints p :=
  ⟨min x (p.val x), mem_lower.mpr (by
    rcases lt_or_gt_of_ne (p.property.2 x) with h | h
    · rw [min_eq_right h.le, p.property.1 x]
      exact h
    · rwa [min_eq_left h.le])⟩

@[simp] private theorem low_mate {k : ℕ} (p : P k) (x : Pos k) :
    low p (p.val x) = low p x := by
  apply Subtype.ext
  change min (p.val x) (p.val (p.val x)) = min x (p.val x)
  rw [p.property.1 x, min_comm]

@[simp] private theorem low_lower {k : ℕ} (p : P k) (x : lowerEndpoints p) :
    low p x.val = x := Subtype.ext (min_eq_left (mem_lower.mp x.property).le)

private theorem low_cases {k : ℕ} (p : P k) (x : Pos k) :
    (low p x).val = x ∨ (low p x).val = p.val x :=
  (min_cases _ _).imp And.left And.left

/-- Reorient every transported edge by taking its lower endpoint in the new order. -/
def reindexLower {k : ℕ} (e : Equiv.Perm (Pos k)) (p : P k) :
    lowerEndpoints p ≃ lowerEndpoints (reindex e p) where
  toFun x := low (reindex e p) (e x.val)
  invFun x := low p (e.symm x.val)
  left_inv x := by
    change low p (e.symm (low (reindex e p) (e x.val)).val) = x
    rcases low_cases (reindex e p) (e x.val) with h | h
    · rw [h, Equiv.symm_apply_apply, low_lower]
    · rw [h, reindex_apply, Equiv.symm_apply_apply, low_mate, low_lower]
  right_inv x := by
    change low (reindex e p) (e (low p (e.symm x.val)).val) = x
    rcases low_cases p (e.symm x.val) with h | h
    · rw [h, Equiv.apply_symm_apply, low_lower]
    · rw [h, ← reindex_apply, Equiv.apply_symm_apply, low_mate, low_lower]

/-- Reindexing the products preserves unordered weights, including on the empty board. -/
private theorem matchingProduct_reindex {k : ℕ} {R : Type*} [CommMonoid R]
    (e : Equiv.Perm (Pos k)) (p : P k) (w : Pos k → Pos k → R)
    (hw : ∀ i j, w i j = w j i) :
    matchingProduct (fun i j => w (e.symm i) (e.symm j)) (reindex e p) =
      matchingProduct w p := by
  unfold matchingProduct
  symm
  apply Fintype.prod_equiv (reindexLower e p)
  intro x
  change w x.val (p.val x.val) =
    w (e.symm (low (reindex e p) (e x.val)).val)
      (e.symm ((reindex e p).val (low (reindex e p) (e x.val)).val))
  rcases low_cases (reindex e p) (e x.val) with h | h
  · rw [h, reindex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rw [h, (reindex e p).property.1, reindex_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, hw x.val]

private def endpointEquiv {k : ℕ} (p : P k) :
    lowerEndpoints p ⊕ lowerEndpoints p ≃ Pos k where
  toFun := Sum.elim Subtype.val (fun x => p.val x.val)
  invFun x := if x < p.val x then Sum.inl (low p x) else Sum.inr (low p x)
  left_inv := by
    rintro (x | x)
    · change (if x.val < p.val x.val then Sum.inl (low p x.val) else _) = _
      rw [ite_eq_left (mem_lower.mp x.property), low_lower]
    · have hx := mem_lower.mp x.property
      change (if p.val x.val < p.val (p.val x.val) then _ else Sum.inr (low p (p.val x.val))) = _
      rw [ite_eq_right (by simpa only [p.property.1 x.val] using not_lt_of_gt hx), low_mate,
        low_lower]
  right_inv x := by
    change Sum.elim _ _ (if x < p.val x then Sum.inl (low p x) else Sum.inr (low p x)) = x
    split
    · rename_i h
      exact min_eq_left h.le
    · rename_i h
      have hx : p.val x ≤ x := le_of_not_gt h
      change p.val (min x (p.val x)) = x
      rw [min_eq_right hx, p.property.1 x]

private theorem prod_endpoints {k : ℕ} {R : Type*} [CommMonoid R]
    (p : P k) (u : Pos k → R) :
    (∏ x : lowerEndpoints p, u x.val * u (p.val x.val)) = ∏ i, u i := by
  let e := endpointEquiv p
  rw [Finset.prod_mul_distrib, ← e.prod_comp u, Fintype.prod_sum_type]
  rfl

/-- Scaling a symmetric edge matrix by one factor per endpoint contributes each vertex once. -/
private theorem matchingProduct_scale {k : ℕ} {R : Type*} [CommMonoid R]
    (p : P k) (u : Pos k → R) (w : Pos k → Pos k → R) :
    matchingProduct (fun i j => u i * u j * w i j) p =
      (∏ i, u i) * matchingProduct w p := by
  unfold matchingProduct
  rw [Finset.prod_mul_distrib, prod_endpoints]

/-- Scaling both matrix coordinates contributes the product of the vertex factors. -/
theorem pfaffian_scale {k : ℕ} {R : Type*} [CommRing R]
    (u : Pos k → R) (w : Matrix (Pos k) (Pos k) R) :
    pfaffian (Matrix.of fun i j => u i * u j * w i j) = (∏ i, u i) * pfaffian w := by
  rw [pfaffian_eq_sum_signedProduct, pfaffian_eq_sum_signedProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold signedProduct
  rw [show matchingProduct (Matrix.of fun i j => u i * u j * w i j) p =
    (∏ i, u i) * matchingProduct w p from matchingProduct_scale p u w, mul_left_comm]


/-- Send old label `i` to `i-cut` on the suffix and to `i+n-cut` on the prefix.
The inverse sends a new label `j` to `j+cut` below the wrap and to
`j-(n-cut)` at or above the wrap. Cuts 0 and n include the empty board. -/
def rotate (n cut : ℕ) (hcut : cut ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨if cut ≤ i.val then i.val - cut else i.val + (n - cut), by
    have hi := i.isLt
    split <;> omega⟩
  invFun j := ⟨if j.val < n - cut then j.val + cut else j.val - (n - cut), by
    have hj := j.isLt
    split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt
    change (if (if cut ≤ i.val then i.val - cut else i.val + (n - cut)) < n - cut
      then (if cut ≤ i.val then i.val - cut else i.val + (n - cut)) + cut
      else (if cut ≤ i.val then i.val - cut else i.val + (n - cut)) - (n - cut)) = i.val
    split <;> split <;> omega
  right_inv j := by
    apply Fin.ext
    have hj := j.isLt
    change (if cut ≤ (if j.val < n - cut then j.val + cut else j.val - (n - cut))
      then (if j.val < n - cut then j.val + cut else j.val - (n - cut)) - cut
      else (if j.val < n - cut then j.val + cut else j.val - (n - cut)) + (n - cut)) = j.val
    split <;> split <;> omega

private def cyclicOrder {n : ℕ} (a b c : Fin n) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

private theorem cyclicOrder_rotate {n cut : ℕ} (hcut : cut ≤ n) (a b c : Fin n) :
    cyclicOrder (rotate n cut hcut a) (rotate n cut hcut b) (rotate n cut hcut c) ↔
      cyclicOrder a b c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [cyclicOrder, Fin.lt_def, rotate, Equiv.coe_fn_mk]
  by_cases h₁ : cut ≤ a.val <;> by_cases h₂ : cut ≤ b.val <;> by_cases h₃ : cut ≤ c.val <;>
    simp only [h₁, h₂, h₃, ite_true, ite_false] <;> omega

private def interleaves {n : ℕ} (a b c d : Fin n) : Prop :=
  (cyclicOrder a c b ∧ cyclicOrder a b d) ∨ (cyclicOrder a d b ∧ cyclicOrder a b c)

private theorem interleaves_flip_first {n : ℕ} (a b c d : Fin n) :
    interleaves b a c d ↔ interleaves a b c d := by
  simp only [interleaves, cyclicOrder]
  omega

private theorem interleaves_flip_second {n : ℕ} (a b c d : Fin n) :
    interleaves a b d c ↔ interleaves a b c d := by
  simp only [interleaves, or_comm]

private theorem interleaves_swap_edges {n : ℕ} (a b c d : Fin n) :
    interleaves c d a b ↔ interleaves a b c d := by
  simp only [interleaves, cyclicOrder]
  omega

private theorem interleaves_ordered {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hcd : c < d) (hac : a ≤ c) :
    interleaves a b c d ↔ a < c ∧ c < b ∧ b < d := by
  simp only [interleaves, cyclicOrder]
  omega

private theorem interleaves_lows {k : ℕ} (p : P k) (x y : Pos k) :
    interleaves (low p x).val (p.val (low p x).val) (low p y).val (p.val (low p y).val) ↔
      interleaves x (p.val x) y (p.val y) := by
  have hpx := p.property.1 x
  have hpy := p.property.1 y
  rcases low_cases p x with hx | hx <;> rcases low_cases p y with hy | hy <;>
    simp only [hx, hy, hpx, hpy, interleaves_flip_first, interleaves_flip_second]

private def crossOfLowers {k : ℕ} (p : P k) (x y : lowerEndpoints p)
    (h : interleaves x.val (p.val x.val) y.val (p.val y.val)) : CrossType p :=
  ⟨(min x.val y.val, max x.val y.val), mem_cross.mpr (by
    have hx := mem_lower.mp x.property
    have hy := mem_lower.mp y.property
    rcases le_total x.val y.val with hxy | hyx
    · simpa only [min_eq_left hxy, max_eq_right hxy] using
        (interleaves_ordered hx hy hxy).mp h
    · simpa only [min_eq_right hyx, max_eq_left hyx] using
        (interleaves_ordered hy hx hyx).mp ((interleaves_swap_edges _ _ _ _).mpr h))⟩

private theorem crossOfLowers_swap {k : ℕ} (p : P k) (x y : lowerEndpoints p)
    (h : interleaves x.val (p.val x.val) y.val (p.val y.val)) :
    crossOfLowers p y x ((interleaves_swap_edges _ _ _ _).mpr h) = crossOfLowers p x y h := by
  apply Subtype.ext
  exact Prod.ext (min_comm _ _) (max_comm _ _)

private theorem crossOfLowers_self {k : ℕ} (p : P k) (q : CrossType p)
    (hl : q.val.1 ∈ lowerEndpoints p) (hr : q.val.2 ∈ lowerEndpoints p)
    (h : interleaves q.val.1 (p.val q.val.1) q.val.2 (p.val q.val.2)) :
    crossOfLowers p ⟨q.val.1, hl⟩ ⟨q.val.2, hr⟩ h = q := by
  apply Subtype.ext
  have hq := (mem_cross.mp q.property).1.le
  exact Prod.ext (min_eq_left hq) (max_eq_right hq)

private theorem crosses_reindexLowers {k : ℕ} (e : Equiv.Perm (Pos k)) (p : P k)
    (he : ∀ a b c d, interleaves (e a) (e b) (e c) (e d) ↔ interleaves a b c d)
    (x y : lowerEndpoints p) :
    interleaves (reindexLower e p x).val ((reindex e p).val (reindexLower e p x).val)
      (reindexLower e p y).val ((reindex e p).val (reindexLower e p y).val) ↔
      interleaves x.val (p.val x.val) y.val (p.val y.val) := by
  change interleaves (low (reindex e p) (e x.val)).val
    ((reindex e p).val (low (reindex e p) (e x.val)).val)
    (low (reindex e p) (e y.val)).val ((reindex e p).val (low (reindex e p) (e y.val)).val) ↔ _
  rw [interleaves_lows, reindex_apply, reindex_apply, he]

private theorem mem_cross_left {k : ℕ} {p : P k} (q : CrossType p) :
    q.val.1 ∈ lowerEndpoints p := mem_lower.mpr
  ((mem_cross.mp q.property).1.trans (mem_cross.mp q.property).2.1)

private theorem mem_cross_right {k : ℕ} {p : P k} (q : CrossType p) :
    q.val.2 ∈ lowerEndpoints p := mem_lower.mpr
  ((mem_cross.mp q.property).2.1.trans (mem_cross.mp q.property).2.2)

private theorem mem_cross_interleaves {k : ℕ} {p : P k} (q : CrossType p) :
    interleaves q.val.1 (p.val q.val.1) q.val.2 (p.val q.val.2) :=
  (interleaves_ordered (mem_lower.mp (mem_cross_left q)) (mem_lower.mp (mem_cross_right q))
    (mem_cross.mp q.property).1.le).mpr (mem_cross.mp q.property)

private def mapCross {k : ℕ} {p q : P k}
    (f : lowerEndpoints p → lowerEndpoints q)
    (hf : ∀ x y, interleaves x.val (p.val x.val) y.val (p.val y.val) →
      interleaves (f x).val (q.val (f x).val) (f y).val (q.val (f y).val))
    (z : CrossType p) : CrossType q :=
  crossOfLowers q (f ⟨z.val.1, mem_cross_left z⟩) (f ⟨z.val.2, mem_cross_right z⟩)
    (hf _ _ (mem_cross_interleaves z))

private theorem mapCross_inverse {k : ℕ} {p q : P k}
    (f : lowerEndpoints p ≃ lowerEndpoints q)
    (hf : ∀ x y, interleaves (f x).val (q.val (f x).val) (f y).val (q.val (f y).val) ↔
      interleaves x.val (p.val x.val) y.val (p.val y.val))
    (hg : ∀ x y, interleaves (f.symm x).val (p.val (f.symm x).val)
      (f.symm y).val (p.val (f.symm y).val) ↔ interleaves x.val (q.val x.val) y.val (q.val y.val))
    (z : CrossType p) :
    mapCross f.symm (fun x y => (hg x y).mpr) (mapCross f (fun x y => (hf x y).mpr) z) = z := by
  let a : lowerEndpoints p := ⟨z.val.1, mem_cross_left z⟩
  let b : lowerEndpoints p := ⟨z.val.2, mem_cross_right z⟩
  have h := mem_cross_interleaves z
  let c := mapCross f (fun x y => (hf x y).mpr) z
  have h₁ : c.val.1 = min (f a).val (f b).val := rfl
  have h₂ : c.val.2 = max (f a).val (f b).val := rfl
  rcases le_total (f a).val (f b).val with hab | hba
  · have e₁ : (⟨c.val.1, mem_cross_left c⟩ : lowerEndpoints q) = f a :=
      Subtype.ext (h₁.trans (min_eq_left hab))
    have e₂ : (⟨c.val.2, mem_cross_right c⟩ : lowerEndpoints q) = f b :=
      Subtype.ext (h₂.trans (max_eq_right hab))
    unfold mapCross
    change crossOfLowers p (f.symm ⟨c.val.1, _⟩) (f.symm ⟨c.val.2, _⟩) _ = z
    simp only [e₁, e₂, Equiv.symm_apply_apply]
    exact crossOfLowers_self p z _ _ h
  · have e₁ : (⟨c.val.1, mem_cross_left c⟩ : lowerEndpoints q) = f b :=
      Subtype.ext (h₁.trans (min_eq_right hba))
    have e₂ : (⟨c.val.2, mem_cross_right c⟩ : lowerEndpoints q) = f a :=
      Subtype.ext (h₂.trans (max_eq_left hba))
    unfold mapCross
    change crossOfLowers p (f.symm ⟨c.val.1, _⟩) (f.symm ⟨c.val.2, _⟩) _ = z
    simp only [e₁, e₂, Equiv.symm_apply_apply]
    exact (crossOfLowers_swap p a b h).trans (crossOfLowers_self p z _ _ h)

private def crossEquiv {k : ℕ} {p q : P k}
    (f : lowerEndpoints p ≃ lowerEndpoints q)
    (hf : ∀ x y, interleaves (f x).val (q.val (f x).val) (f y).val (q.val (f y).val) ↔
      interleaves x.val (p.val x.val) y.val (p.val y.val)) : CrossType p ≃ CrossType q := by
  have hg : ∀ x y, interleaves (f.symm x).val (p.val (f.symm x).val)
      (f.symm y).val (p.val (f.symm y).val) ↔ interleaves x.val (q.val x.val) y.val (q.val y.val) := by
    intro x y
    simpa only [Equiv.apply_symm_apply] using (hf (f.symm x) (f.symm y)).symm
  exact ⟨mapCross f (fun x y => (hf x y).mpr), mapCross f.symm (fun x y => (hg x y).mpr),
    mapCross_inverse f hf hg, mapCross_inverse f.symm hg hf⟩

/-- Cyclic rotation with edge reorientation preserves the exact number of crossings. -/
private theorem crossing_card_rotate {k : ℕ} (cut : ℕ) (hcut : cut ≤ 2 * k) (p : P k) :
    Fintype.card (CrossType (reindex (rotate (2 * k) cut hcut) p)) =
      Fintype.card (CrossType p) := by
  let e := rotate (2 * k) cut hcut
  have h : ∀ a b c d, interleaves (e a) (e b) (e c) (e d) ↔ interleaves a b c d := by
    intro a b c d
    simp only [e, interleaves, cyclicOrder_rotate]
  exact (Fintype.card_congr (crossEquiv (reindexLower e p) (crosses_reindexLowers e p h))).symm

/-- A cyclic shift of the upper entries of an unordered weight matrix preserves its Pfaffian. -/
theorem pfaffian_rotate {k : ℕ} {R : Type*} [CommRing R]
    (cut : ℕ) (hcut : cut ≤ 2 * k) (w : Matrix (Pos k) (Pos k) R)
    (hw : ∀ i j, w i j = w j i) :
    pfaffian (Matrix.of fun i j => w ((rotate (2 * k) cut hcut).symm i) ((rotate (2 * k) cut hcut).symm j)) =
      pfaffian w := by
  let e := rotate (2 * k) cut hcut
  rw [pfaffian_eq_sum_signedProduct, pfaffian_eq_sum_signedProduct]
  symm
  apply Fintype.sum_equiv (reindexEquiv e)
  intro p
  have hc : crossingCoefficient (R := R) (reindex e p) = crossingCoefficient p := by
    unfold crossingCoefficient crossingUnit
    rw [crossing_card_rotate cut hcut p]
  change signedProduct w p = signedProduct (fun i j => w (e.symm i) (e.symm j)) (reindex e p)
  unfold signedProduct
  rw [hc, matchingProduct_reindex e p w hw]


/-- Increasing reindexing of the complement of a pair. Its inverse gives
the zero-based rank of a surviving vertex in the inherited order. -/
def deletionOrder {k : ℕ} (a b : Pos (k + 1)) (hab : a ≠ b) :
    Pos k ≃o {x : Pos (k + 1) // x ≠ a ∧ x ≠ b} :=
  Fintype.orderIsoFinOfCardEq _ (by
    rw [Fintype.card_of_subtype ((Finset.univ.erase a).erase b)
      (by intro x; simp [and_comm])]
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hab]), Finset.card_erase_of_mem (by simp)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega)

/-- The full-board index of a surviving vertex. -/
def survive {k : ℕ} (a b : Pos (k + 1)) (hab : a ≠ b) (i : Pos k) : Pos (k + 1) :=
  (deletionOrder a b hab i).val

theorem survive_lt_iff {k : ℕ} (a b : Pos (k + 1)) (hab : a ≠ b) {i j : Pos k} :
    survive a b hab i < survive a b hab j ↔ i < j :=
  (deletionOrder a b hab).lt_iff_lt

private theorem mate_right {k : ℕ} {p : P k} {a b : Pos k} (hp : p.val a = b) :
    p.val b = a := by rw [← hp, p.property.1]

private theorem mate_survives {k : ℕ} {p : P k} {a b : Pos k} (hp : p.val a = b)
    {x : Pos k} (hx : x ≠ a ∧ x ≠ b) : p.val x ≠ a ∧ p.val x ≠ b := by
  exact ⟨fun h => hx.2 (p.property.1.injective (h.trans (mate_right hp).symm)),
    fun h => hx.1 (p.property.1.injective (h.trans hp.symm))⟩

/-- Delete an existing edge and restrict the partner map to the increasingly enumerated
complement. -/
def removePair {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b) (p : P (k + 1))
    (hp : p.val a = b) : P k := by
  let e := deletionOrder a b hab
  let f : {x : Pos (k + 1) // x ≠ a ∧ x ≠ b} → {x : Pos (k + 1) // x ≠ a ∧ x ≠ b} :=
    fun x => ⟨p.val x.val, mate_survives hp x.property⟩
  have hff (x : {x : Pos (k + 1) // x ≠ a ∧ x ≠ b}) : f (f x) = x :=
    Subtype.ext (p.property.1 x.val)
  refine ⟨fun i => e.symm (f (e i)), ?_, ?_⟩
  · intro i
    simp only [OrderIso.apply_symm_apply, hff, OrderIso.symm_apply_apply]
  · intro i h
    have hh := congrArg (fun j => (e j).val) h
    simp only [OrderIso.apply_symm_apply] at hh
    exact p.property.2 _ hh

@[simp] private theorem removePair_mate {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b)
    (p : P (k + 1)) (hp : p.val a = b) (i : Pos k) :
    survive a b hab ((removePair hab p hp).val i) = p.val (survive a b hab i) := by
  unfold survive removePair
  simp

private def insertMate {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b) (p : P k)
    (x : Pos (k + 1)) : Pos (k + 1) :=
  if ha : x = a then b else if hb : x = b then a else
    survive a b hab (p.val ((deletionOrder a b hab).symm ⟨x, ha, hb⟩))

private theorem insertMate_left {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b) (p : P k) :
    insertMate hab p a = b := by simp [insertMate]

private theorem insertMate_right {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b) (p : P k) :
    insertMate hab p b = a := by simp [insertMate, Ne.symm hab]

private theorem insertMate_survive {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b)
    (p : P k) (i : Pos k) :
    insertMate hab p (survive a b hab i) = survive a b hab (p.val i) := by
  unfold insertMate
  have ha : survive a b hab i ≠ a := (deletionOrder a b hab i).property.1
  have hb : survive a b hab i ≠ b := (deletionOrder a b hab i).property.2
  rw [dite_eq_right ha, dite_eq_right hb]
  change survive a b hab (p.val ((deletionOrder a b hab).symm (deletionOrder a b hab i))) = _
  rw [OrderIso.symm_apply_apply]

private theorem survive_injective {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b) :
    Function.Injective (survive a b hab) := fun _ _ h =>
  (deletionOrder a b hab).injective (Subtype.ext h)

private theorem survive_rank {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b)
    {x : Pos (k + 1)} (hx : x ≠ a ∧ x ≠ b) :
    survive a b hab ((deletionOrder a b hab).symm ⟨x, hx⟩) = x := by
  unfold survive
  simp

/-- Insert the edge (a,b) and carry the old pairs across the increasing complement map. -/
def insertPair {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b) (p : P k) : P (k + 1) :=
  ⟨insertMate hab p, by
    have cases (x : Pos (k + 1)) : x = a ∨ x = b ∨ ∃ i, x = survive a b hab i := by
      by_cases ha : x = a
      · exact Or.inl ha
      by_cases hb : x = b
      · exact Or.inr (Or.inl hb)
      exact Or.inr (Or.inr ⟨_, (survive_rank hab ⟨ha, hb⟩).symm⟩)
    constructor
    · intro x
      rcases cases x with rfl | rfl | ⟨i, rfl⟩
      · rw [insertMate_left, insertMate_right]
      · rw [insertMate_right, insertMate_left]
      · rw [insertMate_survive, insertMate_survive, p.property.1]
    · intro x
      rcases cases x with rfl | rfl | ⟨i, rfl⟩
      · simpa only [insertMate_left] using Ne.symm hab
      · simpa only [insertMate_right] using hab
      · rw [insertMate_survive]
        exact fun h => p.property.2 i (survive_injective hab h)⟩

@[simp] private theorem insertPair_left {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b) (p : P k) :
    (insertPair hab p).val a = b := insertMate_left hab p

@[simp] private theorem insertPair_right {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b) (p : P k) :
    (insertPair hab p).val b = a := insertMate_right hab p

@[simp] private theorem insertPair_mate {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b)
    (p : P k) (i : Pos k) :
    (insertPair hab p).val (survive a b hab i) = survive a b hab (p.val i) :=
  insertMate_survive hab p i

/-- The increasing deletion and insertion operations are exact inverses. -/
def containingPairEquiv {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b) :
    P k ≃ {p : P (k + 1) // p.val a = b} where
  toFun p := ⟨insertPair hab p, insertPair_left hab p⟩
  invFun p := removePair hab p.val p.property
  left_inv p := by
    apply Subtype.ext
    funext i
    apply survive_injective hab
    rw [removePair_mate, insertPair_mate]
  right_inv := by
    rintro ⟨p, hp⟩
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases ha : i = a
    · subst i
      rw [insertPair_left, hp]
    by_cases hb : i = b
    · subst i
      rw [insertPair_right, mate_right hp]
    let j := (deletionOrder a b hab).symm ⟨i, ha, hb⟩
    have hj : survive a b hab j = i := survive_rank hab ⟨ha, hb⟩
    rw [← hj, insertPair_mate, removePair_mate]

private def insertLower {k : ℕ} {a b : Pos (k + 1)} (hab : a < b) (p : P k) :
    Unit ⊕ lowerEndpoints p ≃ lowerEndpoints (insertPair hab.ne p) := by
  let q := insertPair hab.ne p
  let e := deletionOrder a b hab.ne
  have lower_a : a ∈ lowerEndpoints q := mem_lower.mpr (by simpa only [q, insertPair_left])
  have lower_other (i : Pos k) :
      survive a b hab.ne i ∈ lowerEndpoints q ↔ i ∈ lowerEndpoints p := by
    simp only [mem_lower, q, insertPair_mate, survive_lt_iff]
  have rank_lower (x : lowerEndpoints q) (ha : x.val ≠ a) :
      x.val ≠ a ∧ x.val ≠ b := by
    refine ⟨ha, ?_⟩
    intro hb
    have hx := mem_lower.mp x.property
    change x.val < (insertPair hab.ne p).val x.val at hx
    rw [hb, insertPair_right] at hx
    exact hab.not_gt hx
  refine ⟨Sum.elim (fun _ => ⟨a, lower_a⟩) (fun i => ⟨_, (lower_other i.val).mpr i.property⟩),
    fun x => if ha : x.val = a then Sum.inl () else
      Sum.inr ⟨e.symm ⟨x.val, rank_lower x ha⟩,
        (lower_other _).mp (by simpa only [e, survive_rank] using x.property)⟩, ?_, ?_⟩
  · rintro (u | i)
    · cases u
      simp
    · have hi : survive a b hab.ne i.val ≠ a := (e i.val).property.1
      dsimp only [Sum.elim_inr]
      rw [dite_eq_right hi]
      congr 1
      apply Subtype.ext
      exact e.symm_apply_apply i.val
  · intro x
    dsimp only
    split
    · rename_i hx
      exact Subtype.ext hx.symm
    · exact Subtype.ext (survive_rank hab.ne _)

/-- Deleting an increasing edge factors its weight out of the matching product. -/
theorem matchingProduct_insertPair {k : ℕ} {R : Type*} [CommMonoid R]
    {a b : Pos (k + 1)} (hab : a < b) (p : P k) (w : Pos (k + 1) → Pos (k + 1) → R) :
    matchingProduct w (insertPair hab.ne p) =
      w a b * matchingProduct (fun i j => w (survive a b hab.ne i) (survive a b hab.ne j)) p := by
  unfold matchingProduct
  let e := insertLower hab p
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  change w a ((insertPair hab.ne p).val a) *
    (∏ x : lowerEndpoints p,
      w (survive a b hab.ne x.val) ((insertPair hab.ne p).val (survive a b hab.ne x.val))) = _
  simp only [insertPair_left, insertPair_mate]

/-- The integer measure used in uncrossing, summed once per edge. -/
def spanSum {k : ℕ} (p : P k) : ℕ :=
  ∑ x : lowerEndpoints p, ((p.val x.val).val - x.val.val)

private theorem product_erase₂ {ι R : Type*} [DecidableEq ι] [CommMonoid R] {s : Finset ι}
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (f : ι → R) :
    (∏ x ∈ s, f x) = (f a * f b) * ∏ x ∈ (s.erase a).erase b, f x := by
  have hbe : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  calc
    (∏ x ∈ s, f x) = f a * ∏ x ∈ s.erase a, f x :=
      (Finset.mul_prod_erase s f ha).symm
    _ = f a * (f b * ∏ x ∈ (s.erase a).erase b, f x) := by
      rw [Finset.mul_prod_erase _ _ hbe]
    _ = _ := by rw [mul_assoc]

private def uncross {k : ℕ} (p : P k) (b c : Pos k) : P k :=
  reindex (Equiv.swap b c) p

private theorem uncross_edges {k : ℕ} {a b c d : Pos k} (p : P k)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : p.val a = c) (hbd : p.val b = d) :
    (uncross p b c).val a = b ∧ (uncross p b c).val c = d := by
  let e := Equiv.swap b c
  have ha : e a = a := Equiv.swap_apply_of_ne_of_ne hab.ne (hab.trans hbc).ne
  have hd : e d = d := Equiv.swap_apply_of_ne_of_ne (hbc.trans hcd).ne' hcd.ne'
  change (reindex e p).val a = b ∧ (reindex e p).val c = d
  constructor
  · have he := reindex_apply e p a
    rw [ha, hac, show e c = b from Equiv.swap_apply_right _ _] at he
    exact he
  · have he := reindex_apply e p b
    rw [show e b = c from Equiv.swap_apply_left _ _, hbd, hd] at he
    exact he

private theorem uncross_outside {k : ℕ} {a b c d : Pos k} (p : P k)
    (hac : p.val a = c) (hbd : p.val b = d) (x : Pos k)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) :
    (uncross p b c).val x = p.val x := by
  have he : Equiv.swap b c x = x := Equiv.swap_apply_of_ne_of_ne hxb hxc
  have hmate := reindex_apply (Equiv.swap b c) p x
  rw [he, Equiv.swap_apply_of_ne_of_ne (mate_survives hbd ⟨hxb, hxd⟩).1
    (mate_survives hac ⟨hxa, hxc⟩).2] at hmate
  exact hmate

private theorem uncross_common {k : ℕ} {a b c d : Pos k} (p : P k)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : p.val a = c) (hbd : p.val b = d) :
    let q := uncross p b c
    let s := ((lowerEndpoints p).erase a).erase b
    s = ((lowerEndpoints q).erase a).erase c ∧ ∀ x ∈ s, q.val x = p.val x := by
  have hca := mate_right hac
  have hdb := mate_right hbd
  obtain ⟨hqab, hqcd⟩ := uncross_edges p hab hbc hcd hac hbd
  have hqba := mate_right hqab
  have hqdc := mate_right hqcd
  change ((lowerEndpoints p).erase a).erase b =
      ((lowerEndpoints (uncross p b c)).erase a).erase c ∧
    ∀ x ∈ ((lowerEndpoints p).erase a).erase b, (uncross p b c).val x = p.val x
  constructor
  · ext x
    simp only [Finset.mem_erase, mem_lower]
    by_cases ha : x = a
    · simp [ha]
    by_cases hb : x = b
    · subst x
      simp [hab.not_gt, hqba]
    by_cases hc : x = c
    · subst x
      simp [(hab.trans hbc).not_gt, hca]
    by_cases hd : x = d
    · subst x
      simp [(hbc.trans hcd).not_gt, hcd.not_gt, hdb, hqdc]
    rw [uncross_outside p hac hbd x ha hb hc hd]
    simp [ha, hb, hc]
  · intro x hx
    simp only [Finset.mem_erase, mem_lower] at hx
    obtain ⟨hxb, hxa, hxp⟩ := hx
    have hxc : x ≠ c := by
      rintro rfl
      rw [hca] at hxp
      exact (hab.trans hbc).not_gt hxp
    have hxd : x ≠ d := by
      rintro rfl
      rw [hdb] at hxp
      exact (hbc.trans hcd).not_gt hxp
    exact uncross_outside p hac hbd x hxa hxb hxc hxd

private theorem matchingProduct_finset {k : ℕ} {R : Type*} [CommMonoid R]
    (p : P k) (w : Pos k → Pos k → R) :
    matchingProduct w p = ∏ x ∈ lowerEndpoints p, w x (p.val x) := by
  rw [matchingProduct, Finset.prod_coe_sort_eq_attach]
  exact Finset.prod_attach _ (fun x => w x (p.val x))

private theorem uncross_factor {k : ℕ} {R : Type*} [CommMonoid R]
    {a b c d : Pos k} (p : P k) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : p.val a = c) (hbd : p.val b = d) (w : Pos k → Pos k → R) :
    let s := ((lowerEndpoints p).erase a).erase b
    let tail := ∏ x ∈ s, w x (p.val x)
    matchingProduct w p = (w a c * w b d) * tail ∧
      matchingProduct w (uncross p b c) = (w a b * w c d) * tail := by
  obtain ⟨hqab, hqcd⟩ := uncross_edges p hab hbc hcd hac hbd
  obtain ⟨hs, hmate⟩ := uncross_common p hab hbc hcd hac hbd
  simp only [matchingProduct_finset]
  constructor
  · rw [product_erase₂ (a := a) (b := b)
      (mem_lower.mpr (by rw [hac]; exact hab.trans hbc))
      (mem_lower.mpr (by rw [hbd]; exact hbc.trans hcd)) hab.ne, hac, hbd]
  · rw [product_erase₂ (a := a) (b := c)
      (mem_lower.mpr (by rwa [hqab])) (mem_lower.mpr (by rwa [hqcd]))
      (hab.trans hbc).ne, hqab, hqcd, ← hs]
    congr 1
    exact Finset.prod_congr rfl (fun x hx => by rw [hmate x hx])

/-- Replace (a,c) and (b,d) by (a,b) and (c,d). The total span decreases and
the product increases weakly under the adjacent four-point comparison. -/
private theorem uncrossing_step {k : ℕ} (p : P k) (w : Pos k → Pos k → ℝ)
    (hpos : ∀ i j, i < j → 0 ≤ w i j)
    (hdom : ∀ a b c d, a < b → b < c → c < d → w a c * w b d ≤ w a b * w c d)
    (q : CrossType p) :
    ∃ p' : P k, spanSum p' < spanSum p ∧ matchingProduct w p ≤ matchingProduct w p' := by
  let a := q.val.1
  let b := q.val.2
  let c := p.val a
  let d := p.val b
  obtain ⟨hab, hbc, hcd⟩ := mem_cross.mp q.property
  change a < b at hab
  change b < c at hbc
  change c < d at hcd
  let p' := uncross p b c
  have ⟨hw, hw'⟩ := uncross_factor p hab hbc hcd (show p.val a = c from rfl)
    (show p.val b = d from rfl) w
  have ⟨hm, hm'⟩ := uncross_factor p hab hbc hcd (show p.val a = c from rfl)
    (show p.val b = d from rfl) (fun i j => Multiplicative.ofAdd (j.val - i.val))
  refine ⟨p', ?_, ?_⟩
  · have hm := congrArg Multiplicative.toAdd hm
    have hm' := congrArg Multiplicative.toAdd hm'
    let s := ((lowerEndpoints p).erase a).erase b
    let tail := ∑ x ∈ s, ((p.val x).val - x.val)
    change spanSum p = (c.val - a.val + (d.val - b.val)) + tail at hm
    change spanSum p' = (b.val - a.val + (d.val - c.val)) + tail at hm'
    simp only [Fin.lt_def] at hab hbc hcd
    omega
  · change matchingProduct w p ≤ matchingProduct w (uncross p b c)
    rw [hw, hw']
    exact mul_le_mul_of_nonneg_right (hdom a b c d hab hbc hcd)
      (Finset.prod_nonneg (fun x hx => hpos _ _
        (mem_lower.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))))

/-- A nonempty noncrossing matching has an edge with no vertex between its endpoints. -/
theorem exists_adjacent_of_noncrossing {k : ℕ} (hk : 0 < k) (p : P k)
    (hn : crossingPairs p = ∅) :
    ∃ a : Pos k, a < p.val a ∧ ∀ x, a < x → x < p.val a → False := by
  classical
  let len := fun a : lowerEndpoints p => (p.val a.val).val - a.val.val
  have ex : ∃ n, ∃ a, len a = n := by
    let a := low p ⟨0, by omega⟩
    exact ⟨len a, a, rfl⟩
  obtain ⟨a, ha⟩ := Nat.find_spec ex
  have haa := mem_lower.mp a.property
  refine ⟨a.val, haa, ?_⟩
  intro x hax hxp
  have hleft : a.val < p.val x := by
    rcases lt_trichotomy (p.val x) a.val with h | h | h
    · have hm := p.property.1 x
      have hc : (p.val x, a.val) ∈ crossingPairs p :=
        mem_cross.mpr ⟨h, by rwa [hm], by rwa [hm]⟩
      rw [hn] at hc
      exact (Finset.notMem_empty _ hc).elim
    · have hmate := p.property.1 x
      rw [h] at hmate
      exact (ne_of_lt hxp hmate.symm).elim
    · exact h
  have hright : p.val x < p.val a.val := by
    rcases lt_trichotomy (p.val x) (p.val a.val) with h | h | h
    · exact h
    · exact (ne_of_gt hax (p.property.1.injective h)).elim
    · have hc : (a.val, x) ∈ crossingPairs p := mem_cross.mpr ⟨hax, hxp, h⟩
      rw [hn] at hc
      exact (Finset.notMem_empty _ hc).elim
  let b := low p x
  have hshort : len b < len a := by
    change (p.val (low p x).val).val - (low p x).val.val < (p.val a.val).val - a.val.val
    have hpb := mem_lower.mp b.property
    change (low p x).val < p.val (low p x).val at hpb
    simp only [Fin.lt_def] at hax hxp hleft hright haa hpb
    rcases low_cases p x with hx | hx
    · rw [hx] at hpb ⊢
      omega
    · rw [hx, p.property.1 x] at hpb ⊢
      omega
  exact (not_lt_of_ge (Nat.find_min' ex ⟨b, rfl⟩)) (ha ▸ hshort)

/-- Every matching is weakly dominated by a noncrossing matching under the
adjacent replacement inequality. A nonempty board supplies an adjacent edge
for the next deletion step. -/
theorem exists_noncrossing_dominating {k : ℕ} (p : P k) (w : Pos k → Pos k → ℝ)
    (hpos : ∀ i j, i < j → 0 ≤ w i j)
    (hdom : ∀ a b c d, a < b → b < c → c < d → w a c * w b d ≤ w a b * w c d) :
    ∃ q : P k, crossingPairs q = ∅ ∧ matchingProduct w p ≤ matchingProduct w q := by
  induction hm : spanSum p using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : crossingPairs p = ∅
    · exact ⟨p, hz, le_rfl⟩
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hz
    obtain ⟨p', hlt, hw⟩ := uncrossing_step p w hpos hdom ⟨q, hq⟩
    obtain ⟨r, hr, hwr⟩ := ih (spanSum p') (hm ▸ hlt) p' rfl
    exact ⟨r, hr, hw.trans hwr⟩


private theorem survive_eq_of_strictMono {k : ℕ} {a b : Pos (k + 1)} (hab : a ≠ b)
    (f : Pos k → Pos (k + 1)) (hf : StrictMono f)
    (hu : ∀ i, f i ≠ a ∧ f i ≠ b)
    (hr : ∀ x, x ≠ a → x ≠ b → ∃ i, f i = x) : f = survive a b hab := by
  have hs : StrictMono (survive a b hab) :=
    fun _ _ h => (survive_lt_iff a b hab).mpr h
  apply (hf.range_inj_of_wellFoundedLT hs).mp
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    let j := (deletionOrder a b hab).symm ⟨f i, hu i⟩
    exact ⟨j, congrArg Subtype.val ((deletionOrder a b hab).apply_symm_apply _)⟩
  · rintro ⟨i, rfl⟩
    have h := (deletionOrder a b hab i).property
    exact hr _ h.1 h.2

/-- The first vertex of a board of positive even order. -/
def outerFirst (k : ℕ) : Pos (k + 1) := ⟨0, by omega⟩

/-- The last vertex of a board of positive even order. -/
def outerLast (k : ℕ) : Pos (k + 1) := ⟨2 * k + 1, by omega⟩

theorem outerFirst_lt_outerLast (k : ℕ) : outerFirst k < outerLast k := by
  change 0 < 2 * k + 1
  omega

/-- Removing the two outer vertices places interior index `i` at full rank `i+1`. -/
theorem survive_outer_val {k : ℕ} (i : Pos k) :
    (survive (outerFirst k) (outerLast k) (outerFirst_lt_outerLast k).ne i).val = i.val + 1 := by
  let f : Pos k → Pos (k + 1) := fun j => ⟨j.val + 1, by have := j.isLt; omega⟩
  have hf : StrictMono f := by
    intro j l h
    change j.val + 1 < l.val + 1
    exact Nat.add_lt_add_right h 1
  have hu (j : Pos k) : f j ≠ outerFirst k ∧ f j ≠ outerLast k := by
    have hj := j.isLt
    constructor <;> intro h <;> have h' := congrArg Fin.val h
    · change j.val + 1 = 0 at h'
      omega
    · change j.val + 1 = 2*k + 1 at h'
      omega
  have hr (x : Pos (k + 1)) (hl : x ≠ outerFirst k) (hh : x ≠ outerLast k) :
      ∃ j, f j = x := by
    have hx := x.isLt
    have h₁ : x.val ≠ 0 := fun h => hl (Fin.ext h)
    have h₂ : x.val ≠ 2*k + 1 := fun h => hh (Fin.ext h)
    refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
    change x.val - 1 + 1 = x.val
    omega
  exact (congrArg Fin.val (congrFun
    (survive_eq_of_strictMono (outerFirst_lt_outerLast k).ne f hf hu hr) i)).symm

private theorem survive_adjacent_val {k : ℕ} {a b : Pos (k + 1)} (hab : a < b)
    (hadj : b.val = a.val + 1) (i : Pos k) :
    (survive a b hab.ne i).val = if i.val < a.val then i.val else i.val + 2 := by
  let f : Pos k → Pos (k + 1) :=
    fun j => ⟨if j.val < a.val then j.val else j.val + 2, by
      have := j.isLt
      split <;> omega⟩
  have hf : StrictMono f := by
    intro j l h
    change j.val < l.val at h
    change (if j.val < a.val then j.val else j.val + 2) <
      (if l.val < a.val then l.val else l.val + 2)
    by_cases hj : j.val < a.val <;> by_cases hl : l.val < a.val <;>
      simp only [hj, hl, ite_true, ite_false] <;> omega
  have hu (j : Pos k) : f j ≠ a ∧ f j ≠ b := by
    constructor
    · intro h
      have hx := congrArg Fin.val h
      change (if j.val < a.val then j.val else j.val + 2) = a.val at hx
      split at hx <;> omega
    · intro h
      have hx := congrArg Fin.val h
      change (if j.val < a.val then j.val else j.val + 2) = b.val at hx
      split at hx <;> omega
  have hr (x : Pos (k + 1)) (hl : x ≠ a) (hh : x ≠ b) : ∃ j, f j = x := by
    have hx := x.isLt
    have hb := b.isLt
    have h₁ : x.val ≠ a.val := fun h => hl (Fin.ext h)
    have h₂ : x.val ≠ b.val := fun h => hh (Fin.ext h)
    let j : Pos k := ⟨if x.val < a.val then x.val else x.val - 2, by split <;> omega⟩
    refine ⟨j, Fin.ext ?_⟩
    by_cases h : x.val < a.val
    · have hj : j.val = x.val := by simp [j, h]
      change (if j.val < a.val then j.val else j.val + 2) = x.val
      simp [hj, h]
    · have hj : j.val = x.val - 2 := by simp [j, h]
      have hj' : ¬j.val < a.val := by omega
      change (if j.val < a.val then j.val else j.val + 2) = x.val
      rw [ite_eq_right hj', hj]
      omega
  exact (congrArg Fin.val (congrFun (survive_eq_of_strictMono hab.ne f hf hu hr) i)).symm

private theorem rotate_val {n cut : ℕ} (hcut : cut ≤ n) (i : Fin n) :
    (rotate n cut hcut i).val = if cut ≤ i.val then i.val - cut else i.val + (n - cut) :=
  rfl

/-- Cutting at the larger endpoint of an adjacent edge sends that edge to the
two outer endpoints, reversing its orientation. -/
theorem rotate_adjacent_endpoints {k : ℕ} {a b : Pos (k + 1)} (hadj : b.val = a.val + 1) :
    let e := rotate (2 * (k + 1)) b.val b.isLt.le
    e b = outerFirst k ∧ e a = outerLast k := by
  dsimp only
  constructor <;> apply Fin.ext <;> rw [rotate_val]
  · simp [outerFirst]
  · have h : ¬ b.val ≤ a.val := by omega
    rw [ite_eq_right h]
    change a.val + (2 * (k + 1) - b.val) = 2 * k + 1
    have := b.isLt
    omega

/-- Deleting an adjacent edge commutes with rotating it to the two outer vertices.
The residual board is rotated at the old lower endpoint's zero-based rank. -/
theorem rotate_adjacent_survive {k : ℕ} {a b : Pos (k + 1)}
    (hab : a < b) (hadj : b.val = a.val + 1) (i : Pos k) :
    let e := rotate (2 * (k + 1)) b.val b.isLt.le
    let r := rotate (2*k) a.val (by have := b.isLt; omega)
    e (survive a b hab.ne i) =
      survive (outerFirst k) (outerLast k) (outerFirst_lt_outerLast k).ne (r i) := by
  dsimp only
  apply Fin.ext
  rw [rotate_val, survive_adjacent_val hab hadj, survive_outer_val, rotate_val]
  have ha := a.isLt
  have hb := b.isLt
  have hi := i.isLt
  by_cases h : i.val < a.val
  · have h' : ¬b.val ≤ i.val := by omega
    have h'' : ¬a.val ≤ i.val := by omega
    simp only [h, ite_true, h', h'', ite_false]
    omega
  · have h' : b.val ≤ i.val + 2 := by omega
    have h'' : a.val ≤ i.val := by omega
    simp only [h, ite_false, h', h'', ite_true]
    omega

end
end D5.S3.Combinatorics.PerfectMatchings.PfaffianMatchingOrder
