/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveCompression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Simultaneous ternary coordinate compression preserves sizes and bounds the directional losses. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
import D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.AxisCompression
import Mathlib.Data.Finset.Piecewise

section

open Finset
open scoped BigOperators

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open TwentyFourToTwentySeven.FiberOccupancy

open Transverse23 (interval mem_interval line_facts card_inter_le_interval)

variable {n : ℕ}

private abbrev Base (i : Fin n) := {j : Fin n // j ≠ i} → F

private def point (i : Fin n) (a : Base i) (t : F) : Ambient n :=
  (Equiv.funSplitAt i F).symm (t, a)

@[simp] private theorem point_same (i : Fin n) (a : Base i) (t : F) :
    point i a t i = t := by simp [point, Equiv.funSplitAt]

@[simp] private theorem point_other (i : Fin n) (a : Base i) (t : F) (j : Fin n)
    (h : j ≠ i) : point i a t j = a ⟨j, h⟩ := by simp [point, Equiv.funSplitAt, h]

@[simp] private theorem point_split (i : Fin n) (x : Ambient n) :
    point i (fun j => x j) (x i) = x :=
  (Equiv.funSplitAt i F).symm_apply_apply x

private theorem axis_point_same (i : Fin n) (a : Base i) (t : F) :
    coordinateAxis i + point i a t = point i a (1 + t) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [coordinateAxis]
  · simp [coordinateAxis, h]

private theorem axis_point_other (i j : Fin n) (h : i ≠ j) (a : Base i) (t : F) :
    coordinateAxis j + point i a t = point i (fun k => coordinateAxis j k + a k) t := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [coordinateAxis, Pi.single_apply, h]
  · simp [hk]

private def line (i : Fin n) (X : Finset (Ambient n)) (a : Base i) : Finset F :=
  univ.filter fun t => point i a t ∈ X

@[simp] private theorem mem_line (i : Fin n) (X : Finset (Ambient n)) (a : Base i) (t : F) :
    t ∈ line i X a ↔ point i a t ∈ X := by simp [line]

/-- Replace each line parallel to the chosen axis by its initial interval. -/
private def compress (i : Fin n) (X : Finset (Ambient n)) : Finset (Ambient n) :=
  univ.filter fun x => (x i).val < (line i X fun j => x j).card

@[simp] private theorem line_compress (i : Fin n) (X : Finset (Ambient n)) (a : Base i) :
    line i (compress i X) a = interval (line i X a).card := by
  ext t
  have ha : (fun j : {j : Fin n // j ≠ i} => point i a t j) = a := by
    funext j
    exact point_other i a t j j.property
  simp [compress, ha, mem_interval]

private theorem sum_lines (i : Fin n) (X : Finset (Ambient n)) (f : Ambient n → ℕ) :
    (∑ x ∈ X, f x) = ∑ a : Base i, ∑ t ∈ line i X a, f (point i a t) := by
  classical
  conv_lhs => rw [show X = univ.filter (fun x => x ∈ X) by ext; simp]
  simp only [line, Finset.sum_filter]
  rw [← Equiv.sum_comp (Equiv.funSplitAt i F).symm
    (fun x : Ambient n => if x ∈ X then f x else 0), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

@[simp] private theorem card_compress (i : Fin n) (X : Finset (Ambient n)) :
    (compress i X).card = X.card := by
  simp only [card_eq_sum_ones, sum_lines i (compress i X), sum_lines i X, line_compress]
  apply sum_congr rfl
  intro a _
  simpa only [← card_eq_sum_ones] using (line_facts (line i X a)).1

private theorem shiftCount_axis_same (i : Fin n) (X : Finset (Ambient n)) :
    shiftCount X (coordinateAxis i) = ∑ a : Base i, shiftCount (line i X a) 1 := by
  rw [shiftCount, card_eq_sum_ones, sum_lines i]
  apply sum_congr rfl
  intro a _
  rw [shiftCount, card_eq_sum_ones]
  congr 1
  ext t
  simp [axis_point_same]

private theorem shiftCount_axis_other (i j : Fin n) (h : i ≠ j) (X : Finset (Ambient n)) :
    shiftCount X (coordinateAxis j) =
      ∑ a : Base i, (line i X a ∩ line i X (fun k => coordinateAxis j k + a k)).card := by
  rw [shiftCount, card_eq_sum_ones, sum_lines i]
  apply sum_congr rfl
  intro a _
  rw [card_eq_sum_ones]
  congr 1
  ext t
  simp [axis_point_other i j h]

private theorem shiftCount_compress_same (i : Fin n) (X : Finset (Ambient n)) :
    shiftCount (compress i X) (coordinateAxis i) = shiftCount X (coordinateAxis i) := by
  simp only [shiftCount_axis_same, line_compress]
  apply sum_congr rfl
  intro a _
  rw [(line_facts (interval (line i X a).card)).2.1, (line_facts (line i X a)).1,
    (line_facts (line i X a)).2.1]

private theorem shiftCount_le_compress (i j : Fin n) (X : Finset (Ambient n)) :
    shiftCount X (coordinateAxis j) ≤ shiftCount (compress i X) (coordinateAxis j) := by
  rcases eq_or_ne i j with rfl | h
  · rw [shiftCount_compress_same]
  · simp only [shiftCount_axis_other i j h, line_compress]
    exact sum_le_sum fun a _ => card_inter_le_interval _ _

def axisLoss (X : Finset (Ambient n)) (j : Fin n) : ℕ :=
  X.card - shiftCount X (coordinateAxis j)

private theorem axisLoss_compress_le (i j : Fin n) (X : Finset (Ambient n)) :
    axisLoss (compress i X) j ≤ axisLoss X j := by
  simp only [axisLoss, card_compress]
  exact Nat.sub_le_sub_left (shiftCount_le_compress i j X) _

theorem basisLoss_eq_sum_axes (X : Finset (Ambient n)) :
    basisLoss X coordinateAxis = ∑ j, axisLoss X j := rfl

private theorem card_inter_eq_sum_lines (i : Fin n) (X Y : Finset (Ambient n)) :
    (X ∩ Y).card = ∑ a : Base i, (line i X a ∩ line i Y a).card := by
  have h (a : Base i) : line i (X ∩ Y) a = line i X a ∩ line i Y a := by
    ext t
    simp
  simp only [card_eq_sum_ones, sum_lines i (X ∩ Y), h]

private theorem card_inter_le_compress (i : Fin n) (X Y : Finset (Ambient n)) :
    (X ∩ Y).card ≤ (compress i X ∩ compress i Y).card := by
  rw [card_inter_eq_sum_lines i, card_inter_eq_sum_lines i]
  simp only [line_compress]
  exact sum_le_sum fun a _ => card_inter_le_interval _ _

abbrev Sections (n : ℕ) := Fin 3 → Finset (Ambient n)

def compressSections (T : Sections n) (i : Fin n) : Sections n :=
  fun s => compress i (T s)

def cyclicOverlap (T : Sections n) : ℕ :=
  (T 0 ∩ T 1).card + (T 1 ∩ T 2).card + (T 2 ∩ T 0).card

def transverseLoss (T : Sections n) : ℕ :=
  (∑ s, (T s).card) - cyclicOverlap T

private theorem cyclicOverlap_le_compress (T : Sections n) (i : Fin n) :
    cyclicOverlap T ≤ cyclicOverlap (compressSections T i) := by
  exact Nat.add_le_add
    (Nat.add_le_add (card_inter_le_compress i _ _) (card_inter_le_compress i _ _))
    (card_inter_le_compress i _ _)

private theorem transverseLoss_compress_le (T : Sections n) (i : Fin n) :
    transverseLoss (compressSections T i) ≤ transverseLoss T := by
  have hm : (∑ s, (compressSections T i s).card) = ∑ s, (T s).card := by
    simp [compressSections]
  unfold transverseLoss
  rw [hm]
  exact Nat.sub_le_sub_left (cyclicOverlap_le_compress T i) _

/-- The product order uses the representatives 0, 1, 2 of each coordinate. -/
def CoordinateDownset (X : Finset (Ambient n)) : Prop :=
  ∀ ⦃x y : Ambient n⦄, x ∈ X → (∀ i, (y i).val ≤ (x i).val) → y ∈ X

private def coordinateWeight (X : Finset (Ambient n)) : ℕ :=
  ∑ x ∈ X, ∑ i : Fin n, (x i).val

private theorem weight_sum_lines (i : Fin n) (X : Finset (Ambient n)) :
    coordinateWeight X = ∑ a : Base i,
      ((line i X a).card * (∑ j : {j : Fin n // j ≠ i}, (a j).val) +
        ∑ t ∈ line i X a, t.val) := by
  unfold coordinateWeight
  rw [sum_lines i]
  apply sum_congr rfl
  intro a _
  have hs (t : F) : (∑ j : Fin n, (point i a t j).val) =
      (∑ j : {j : Fin n // j ≠ i}, (a j).val) + t.val := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [point_same, add_left_inj]
    have he : ∀ j : Fin n, j ∈ univ.erase i ↔ j ≠ i := by simp
    rw [Finset.sum_subtype (univ.erase i) he]
    exact sum_congr rfl fun j _ => by rw [point_other i a t j j.property]
  simp only [hs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

private theorem weight_compress_lt (i : Fin n) (X : Finset (Ambient n)) (h : compress i X ≠ X) :
    coordinateWeight (compress i X) < coordinateWeight X := by
  rw [weight_sum_lines i, weight_sum_lines i]
  simp only [line_compress]
  have hex : ∃ a : Base i, interval (line i X a).card ≠ line i X a := by
    by_contra! he
    apply h
    ext x
    have hm := Finset.ext_iff.mp (he (fun j => x j)) (x i)
    simpa [compress, mem_interval] using hm
  obtain ⟨a, ha⟩ := hex
  refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ _, ?_⟩
  · rw [(line_facts (line i X b)).1]
    exact Nat.add_le_add_left (line_facts (line i X b)).2.2.1 _
  · rw [(line_facts (line i X a)).1]
    exact Nat.add_lt_add_left ((line_facts (line i X a)).2.2.2 ha) _

private theorem downset_of_fixed (X : Finset (Ambient n)) (h : ∀ i, compress i X = X) :
    CoordinateDownset X := by
  have hupdate (x : Ambient n) (hx : x ∈ X) (i : Fin n) (t : F)
      (ht : t.val ≤ (x i).val) : Function.update x i t ∈ X := by
    have hs : (x i).val < (line i X fun j => x j).card := by
      have hm : x ∈ compress i X := (h i).symm ▸ hx
      simpa [compress] using hm
    have he : (fun j : {j : Fin n // j ≠ i} => Function.update x i t j) =
        (fun j : {j : Fin n // j ≠ i} => x j) := by
      funext j
      exact Function.update_of_ne j.property t x
    rw [← h i]
    simpa [compress, he] using ht.trans_lt hs
  intro x y hx hxy
  have hp (s : Finset (Fin n)) : s.piecewise y x ∈ X := by
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | @insert i s hi ih =>
      rw [Finset.piecewise_insert]
      exact hupdate _ ih i (y i) (by simpa [Finset.piecewise, hi] using hxy i)
  simpa using hp univ

private def totalWeight (T : Sections n) : ℕ := ∑ s, coordinateWeight (T s)

private theorem totalWeight_compress_lt (T : Sections n) (i : Fin n) (h : compressSections T i ≠ T) :
    totalWeight (compressSections T i) < totalWeight T := by
  have hex : ∃ s, compress i (T s) ≠ T s := by
    by_contra! he
    exact h (funext he)
  obtain ⟨s, hs⟩ := hex
  refine sum_lt_sum (fun t _ => ?_) ⟨s, mem_univ _, weight_compress_lt i (T s) hs⟩
  change coordinateWeight (compress i (T t)) ≤ coordinateWeight (T t)
  by_cases ht : compress i (T t) = T t
  · rw [ht]
  · exact (weight_compress_lt i _ ht).le

private theorem foldl_compressSections_bounds (steps : List (Fin n)) (T : Sections n) :
    let U := steps.foldl compressSections T
    (∀ s, (U s).card = (T s).card) ∧
    (∀ s j, axisLoss (U s) j ≤ axisLoss (T s) j) ∧
    (∀ s t, (T s ∩ T t).card ≤ (U s ∩ U t).card) ∧
    transverseLoss U ≤ transverseLoss T := by
  induction steps generalizing T with
  | nil => exact ⟨fun _ => rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, le_rfl⟩
  | cons i steps ih =>
    obtain ⟨hcard, haxis, hoverlap, htrans⟩ := ih (compressSections T i)
    exact ⟨fun s => (hcard s).trans (card_compress i _),
      fun s j => (haxis s j).trans (axisLoss_compress_le i j _),
      fun s t => (card_inter_le_compress i _ _).trans (hoverlap s t),
      htrans.trans (transverseLoss_compress_le T i)⟩

/-- A common sequence of compressions gives three aligned downsets at minimum
coordinate weight among reachable triples. It preserves every mass and improves
each pairwise overlap and each directional loss weakly. -/
theorem exists_coordinateDownsets (T : Sections n) :
    ∃ steps : List (Fin n),
      let U := steps.foldl compressSections T
      (∀ s, CoordinateDownset (U s)) ∧
      (∀ s, (U s).card = (T s).card) ∧
      (∀ s j, axisLoss (U s) j ≤ axisLoss (T s) j) ∧
      (∀ s t, (T s ∩ T t).card ≤ (U s ∩ U t).card) ∧
      transverseLoss U ≤ transverseLoss T ∧
      ∀ other : List (Fin n), totalWeight U ≤ totalWeight (other.foldl compressSections T) := by
  classical
  let P (w : ℕ) : Prop :=
    ∃ steps : List (Fin n), totalWeight (steps.foldl compressSections T) = w
  have hex : ∃ w, P w := ⟨totalWeight T, [], rfl⟩
  obtain ⟨steps, hweight⟩ := Nat.find_spec hex
  let U := steps.foldl compressSections T
  have hmin (other : List (Fin n)) : totalWeight U ≤ totalWeight (other.foldl compressSections T) := by
    change totalWeight (steps.foldl compressSections T) ≤ _
    rw [hweight]
    exact Nat.find_min' hex ⟨other, rfl⟩
  have hfixed (i : Fin n) : compressSections U i = U := by
    by_contra hi
    have hm := hmin (steps ++ [i])
    rw [List.foldl_append] at hm
    exact (not_lt_of_ge hm) (totalWeight_compress_lt U i hi)
  obtain ⟨hcard, haxis, hoverlap, htrans⟩ := foldl_compressSections_bounds steps T
  exact ⟨steps, fun s => downset_of_fixed _ fun i => congrFun (hfixed i) s,
    hcard, haxis, hoverlap, htrans, hmin⟩

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

end

section

open Finset
open scoped BigOperators

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open TwentyFourToTwentySeven.FiberOccupancy

variable {n : ℕ}

noncomputable def productSections (B : Finset (Ambient n × F)) : Sections n :=
  fun s => productFiber (AddEquiv.refl _) B (s.val : F)

private abbrev splitProduct : (Ambient n × F) ≃+ (Ambient n × F) := AddEquiv.refl _

private noncomputable abbrev productSlice (B : Finset (Ambient n × F)) (z : F) :
    Finset (Ambient n) :=
  productFiber splitProduct B z

private theorem fiber_filter_transverse (B : Finset (Ambient n × F)) (z : F) :
    productSlice (B.filter fun x => ((0 : Ambient n), (1 : F)) + x ∈ B) z =
      productSlice B z ∩ productSlice B (1 + z) := by
  ext x
  simp only [productSlice, mem_productFiber, splitProduct, AddEquiv.refl_symm, AddEquiv.refl_apply,
    mem_filter, mem_inter, Prod.mk_add_mk, zero_add]

private theorem shiftCount_eq_sum_product_inter (B : Finset (Ambient n × F)) :
    shiftCount B (0, 1) = ∑ z : F, (productSlice B z ∩ productSlice B (1 + z)).card := by
  unfold shiftCount
  rw [card_eq_sum_productFibers (splitProduct (n := n))]
  apply sum_congr rfl
  intro z _
  change (productSlice _ z).card = _
  rw [fiber_filter_transverse]

private theorem sum_productSections (B : Finset (Ambient n × F))
    (f : Finset (Ambient n) → ℕ) :
    (∑ s, f (productSections B s)) = ∑ z : F, f (productSlice B z) := by
  rw [Fin.sum_univ_three, ternary_sum]
  have hc0 : ((0 : Fin 3).val : F) = 0 := by decide
  have hc1 : ((1 : Fin 3).val : F) = 1 := by decide
  have hc2 : ((2 : Fin 3).val : F) = 2 := by decide
  simp only [productSections, hc0, hc1, hc2, productSlice, splitProduct]

/-- The horizontal shift loss on the product is the sum of the three section losses. -/
theorem sum_axisLoss_productSections (B : Finset (Ambient n × F)) (i : Fin n) :
    (∑ s, axisLoss (productSections B s) i) = B.card - shiftCount B (coordinateAxis i, 0) := by
  rw [sum_productSections B (fun X => axisLoss X i)]
  rw [card_eq_sum_productFibers (splitProduct (n := n)) B,
    shiftCount_eq_sum_productFibers (splitProduct (n := n)) B (coordinateAxis i, 0)
      (coordinateAxis i) rfl]
  exact sum_tsub_distrib _ (fun z _ => shiftCount_le_card (productSlice B z) _)

/-- The cyclic loss is the actual loss for the +1 shift in the transverse factor. -/
theorem transverseLoss_productSections (B : Finset (Ambient n × F)) :
    transverseLoss (productSections B) = B.card - shiftCount B (0, 1) := by
  have hB : B.card = ∑ z : F, (productSlice B z).card :=
    card_eq_sum_productFibers (splitProduct (n := n)) B
  rw [hB, shiftCount_eq_sum_product_inter, ternary_sum, ternary_sum, transverseLoss,
    Fin.sum_univ_three]
  rw [show (1 + 0 : F) = 1 by decide, show (1 + 1 : F) = 2 by decide,
    show (1 + 2 : F) = 0 by decide]
  have hc0 : ((0 : Fin 3).val : F) = 0 := by decide
  have hc1 : ((1 : Fin 3).val : F) = 1 := by decide
  have hc2 : ((2 : Fin 3).val : F) = 2 := by decide
  simp only [productSections, cyclicOverlap, hc0, hc1, hc2, productSlice, splitProduct]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

end
