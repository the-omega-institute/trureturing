/- GID: D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ProductShadow
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Geometry/OrderPolytopeCopies/ProductShadow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A weighted layer inequality for products of triangles. -/

import D5.S3.Combinatorics.Geometry.OrderPolytopeCopies.PlanarShadow

/-! A weighted layer inequality for products of triangles. -/

namespace MouOrderPolytope
open scoped Pointwise

def layerWeight (i : ℕ) : ℕ := planarCount (i + 1) - planarCount i

private theorem planarCount_mono_step (i : ℕ) (hi : i < 7) :
    planarCount i ≤ planarCount (i + 1) := by
  interval_cases i <;> decide

private theorem layer_weight_sum_le (r k : ℕ) (P : ℕ → Prop) [DecidablePred P] (hk : k ≤ 7)
    (h : ∀ i < k, P i → planarCount (i + 1) ≤ r) :
    (∑ i ∈ Finset.range k, if P i then layerWeight i else 0) ≤ r ∧
    (∑ i ∈ Finset.range k, if P i then layerWeight i else 0) ≤ planarCount k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega) (fun i hi => h i (by omega))
    have hmono := planarCount_mono_step k (by omega)
    rw [Finset.sum_range_succ]
    by_cases hp : P k
    · rw [ite_eq_left hp]
      have hr := h k (Nat.lt_succ_self k) hp
      have hw : layerWeight k = planarCount (k + 1) - planarCount k := rfl
      omega
    · rw [ite_eq_right hp, add_zero]
      exact ⟨hprev.1, hprev.2.trans hmono⟩

open scoped Classical in
/-- Each nested input layer contributes a disjoint range of ranks to the output fiber count. -/
theorem weighted_layers_le_product_shadow {Y : Type*} [DecidableEq Y] [Add Y]
    (D : Finset Plane) (E : Finset Y) (A : Finset (Plane × Y))
    (hD : ∀ F : Finset Plane, F.card ≤ 7 → planarCount F.card ≤ (F + D).card) :
    (∑ i ∈ Finset.range 7, layerWeight i * (rows A i + E).card) ≤
      (A + D.product E).card := by
  let B := A + D.product E
  let S := B.image Prod.snd
  have hsub (i : ℕ) (hi : i < 7) {y : Y} (hy : y ∈ rows A i + E) :
      planarCount (i + 1) ≤ (fiber B y).card := by
    obtain ⟨a, ha, e, he, rfl⟩ := Finset.mem_add.mp hy
    obtain ⟨F, hF, hcard⟩ := Finset.exists_subset_card_eq
      (Nat.succ_le_of_lt (mem_rows.mp ha))
    have hmono : F + D ⊆ fiber B (a + e) := by
      intro x hx
      obtain ⟨u, hu, d, hd, rfl⟩ := Finset.mem_add.mp hx
      exact mem_fiber.mpr (Finset.mem_add.mpr
        ⟨(u, a), mem_fiber.mp (hF hu), (d, e), Finset.mem_product.mpr ⟨hd, he⟩, rfl⟩)
    have hl := hD F (by omega : F.card ≤ 7)
    rw [hcard] at hl
    exact hl.trans (Finset.card_le_card hmono)
  have hmaps (i : ℕ) (hi : i < 7) : rows A i + E ⊆ S := by
    intro y hy
    have hpos : 0 < planarCount (i + 1) := by interval_cases i <;> decide
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hpos.trans_le (hsub i hi hy))
    exact Finset.mem_image.mpr ⟨(x, y), mem_fiber.mp hx, rfl⟩
  have heq (i : ℕ) (hi : i ∈ Finset.range 7) :
      layerWeight i * (rows A i + E).card =
        ∑ y ∈ S, if y ∈ rows A i + E then layerWeight i else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hmaps i (Finset.mem_range.mp hi))]
    simp [Nat.mul_comm]
  change _ ≤ B.card
  rw [Finset.sum_congr rfl heq, Finset.sum_comm, card_eq_sum_fiber B S
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  exact Finset.sum_le_sum fun y _ =>
    (layer_weight_sum_le (fiber B y).card 7 (fun i => y ∈ rows A i + E)
      (by decide) (fun i hi hy => hsub i hi hy)).1

/-- Nonincreasing sequences of a given sum, padded to the prescribed length with zeros. -/
def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, total, _ => if total = 0 then [[]] else []
  | k + 1, total, cap =>
    (List.range (min total cap + 1)).flatMap fun a =>
      (partitions k (total - a) a).map (a :: ·)

private def rowSizes : ℕ → (ℕ → ℕ) → List ℕ
  | 0, _ => []
  | k + 1, f => f 0 :: rowSizes k (fun i => f (i + 1))

private theorem rowSizes_mem_partitions (k : ℕ) (f : ℕ → ℕ) (hf : Antitone f)
    (cap : ℕ) (hcap : f 0 ≤ cap) :
    rowSizes k f ∈ partitions k (∑ i ∈ Finset.range k, f i) cap := by
  induction k generalizing f cap with
  | zero => simp [rowSizes, partitions]
  | succ k ih =>
    rw [rowSizes, partitions, List.mem_flatMap, Finset.sum_range_succ']
    refine ⟨f 0, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    rw [Nat.add_sub_cancel]
    exact ih (fun i => f (i + 1)) (fun _ _ h => hf (by omega)) _ (hf (by omega))

/-- The weight of the nested slices with those cardinalities. -/
def weighted (g : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, a :: tail => layerWeight i * g a + weighted g (i + 1) tail

private theorem weighted_rowSizes (g f : ℕ → ℕ) (k offset : ℕ) :
    weighted g offset (rowSizes k f) =
      ∑ i ∈ Finset.range k, layerWeight (offset + i) * g (f i) := by
  induction k generalizing f offset with
  | zero => simp [rowSizes, weighted]
  | succ k ih =>
    rw [rowSizes, weighted, ih, Finset.sum_range_succ', Nat.add_zero, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_right_comm, Nat.add_assoc]

def doubleCount (m : ℕ) : ℕ :=
  ([0, 9, 15, 18, 24, 27, 30, 33] : List ℕ)[m]?.getD 0

open scoped Classical in
private theorem product_shadow_of_certificate {Y : Type*} [DecidableEq Y] [Add Y]
    (D : Finset Plane) (E : Finset Y) (A : Finset (Plane × Y))
    (g b : ℕ → ℕ) (hA : A.card ≤ 7)
    (hD : ∀ F : Finset Plane, F.card ≤ 7 → planarCount F.card ≤ (F + D).card)
    (hE : ∀ F : Finset Y, F.card ≤ 7 → g F.card ≤ (F + E).card)
    (hc : ∀ L ∈ partitions 7 A.card 7, b A.card ≤ weighted g 0 L) :
    b A.card ≤ (A + D.product E).card := by
  let f := fun i => (rows A i).card
  have hr (i : ℕ) : f i ≤ A.card := by
    unfold f rows
    exact (Finset.card_filter_le _ _).trans
      (@Finset.card_image_le _ _ A Prod.snd (fun _ _ => Classical.propDecidable _))
  have hp := rowSizes_mem_partitions 7 f (fun _ _ hij =>
    Finset.card_le_card (rows_antitone A hij)) 7 ((hr 0).trans hA)
  rw [← card_eq_sum_rows A 7 hA] at hp
  have hw := hc _ hp
  rw [weighted_rowSizes] at hw
  simp only [Nat.zero_add] at hw
  apply hw.trans
  apply le_trans _ (weighted_layers_le_product_shadow D E A hD)
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hE _ ((hr i).trans hA))

open scoped Classical in
/-- The two- and three-factor inequalities use the weighted partition recurrence. -/
theorem product_shadow_bound (D : Finset Plane)
    (hD : ∀ F : Finset Plane, F.card ≤ 7 → planarCount F.card ≤ (F + D).card)
    (A : Finset Space) (hA : A.card ≤ 7) :
    threshold A.card ≤ (A + D.product (D.product D)).card := by
  have partitionCertificate (m : Fin 8) :
      (partitions 7 m 7).all (fun L =>
        decide (doubleCount m ≤ weighted planarCount 0 L) &&
        decide (threshold m ≤ weighted doubleCount 0 L)) = true := by
    fin_cases m <;> decide
  have h₂ (C : Finset (Plane × Plane)) (hC : C.card ≤ 7) :
      doubleCount C.card ≤ (C + D.product D).card := by
    apply product_shadow_of_certificate D D C planarCount doubleCount hC hD hD
    intro L hL
    have h := List.all_eq_true.mp (partitionCertificate ⟨C.card, by omega⟩) L hL
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  apply product_shadow_of_certificate D (D.product D) A doubleCount threshold hA hD h₂
  intro L hL
  have h := List.all_eq_true.mp (partitionCertificate ⟨A.card, by omega⟩) L hL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

end MouOrderPolytope
