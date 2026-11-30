/- GID: D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.FiniteDimensional.Lemmas]
   utility: none
   digest: Two disjoint affine flats have five classes of ordered difference weights. -/

import D5.S3.Combinatorics.AdditiveTripleSpectrum.DifferenceWeights
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Ordered differences of two disjoint affine flats

The two orders of cross differences are supported on opposite cosets of the sum of the
directions. The five rows in the weight table describe sets of shifts. Rows with equal
weights contribute separately to the multiplicity of that numerical weight.
-/

namespace D5.S3.Combinatorics.AdditiveTripleSpectrum

open scoped BigOperators

variable {n : ℕ}

/-- The points of the translate of the linear subspace `U` by `b`. -/
noncomputable def twoFlatCoset (b : Fin n → ZMod 3)
    (U : Submodule (ZMod 3) (Fin n → ZMod 3)) : Finset (Fin n → ZMod 3) := by
  classical
  exact Finset.univ.filter (fun x => x - b ∈ U)

@[simp] theorem mem_twoFlatCoset {b x : Fin n → ZMod 3}
    {U : Submodule (ZMod 3) (Fin n → ZMod 3)} :
    x ∈ twoFlatCoset b U ↔ x - b ∈ U := by
  classical
  simp [twoFlatCoset]

private theorem card_twoFlatCoset (b : Fin n → ZMod 3)
    (U : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    (twoFlatCoset b U).card = Nat.card U := by
  classical
  let e : ↥(twoFlatCoset b U) ≃ U :=
    { toFun := fun x => ⟨x.1 - b, mem_twoFlatCoset.mp x.2⟩
      invFun := fun x => ⟨x.1 + b, mem_twoFlatCoset.mpr (by simp)⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.1 b)
      right_inv := fun x => Subtype.ext (add_sub_cancel_right x.1 b) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private def flatDifferencePairs (X Y : Finset (Fin n → ZMod 3))
    (a : Fin n → ZMod 3) : Finset ((Fin n → ZMod 3) × (Fin n → ZMod 3)) :=
  (X ×ˢ Y).filter (fun xy => xy.2 - xy.1 = a)

private theorem mem_flatDifferencePairs {X Y : Finset (Fin n → ZMod 3)}
    {a : Fin n → ZMod 3} {xy : (Fin n → ZMod 3) × (Fin n → ZMod 3)} :
    xy ∈ flatDifferencePairs X Y a ↔ xy.1 ∈ X ∧ xy.2 ∈ Y ∧ xy.2 - xy.1 = a := by
  simp [flatDifferencePairs, and_assoc]

private theorem disjoint_cosets_of_sub_not_mem_sup
    {b c : Fin n → ZMod 3} {U W : Submodule (ZMod 3) (Fin n → ZMod 3)}
    (h : c - b ∉ U ⊔ W) : Disjoint (twoFlatCoset b U) (twoFlatCoset c W) := by
  refine Finset.disjoint_left.mpr fun x hx hy => h ?_
  have hx' := (le_sup_left (a := U) (b := W)) (mem_twoFlatCoset.mp hx)
  have hy' := (le_sup_right (a := U) (b := W)) (mem_twoFlatCoset.mp hy)
  convert (U ⊔ W).sub_mem hx' hy' using 1
  abel

private theorem difference_mem_sup_of_pair
    {b c a : Fin n → ZMod 3} {U W : Submodule (ZMod 3) (Fin n → ZMod 3)}
    {xy : (Fin n → ZMod 3) × (Fin n → ZMod 3)}
    (hxy : xy ∈ flatDifferencePairs (twoFlatCoset b U) (twoFlatCoset c W) a) :
    a - (c - b) ∈ U ⊔ W := by
  obtain ⟨hx, hy, hdiff⟩ := mem_flatDifferencePairs.mp hxy
  rw [← hdiff]
  have hx' := (le_sup_left (a := U) (b := W)) (mem_twoFlatCoset.mp hx)
  have hy' := (le_sup_right (a := U) (b := W)) (mem_twoFlatCoset.mp hy)
  convert (U ⊔ W).sub_mem hy' hx' using 1
  abel

private theorem card_flatDifferencePairs
    (b c a : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    (flatDifferencePairs (twoFlatCoset b U) (twoFlatCoset c W) a).card =
      if a ∈ twoFlatCoset (c - b) (U ⊔ W) then Nat.card ↥(U ⊓ W) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp (mem_twoFlatCoset.mp h)
    let x := b - u
    let y := c + w
    have hx : x - b ∈ U := by simpa [x, sub_sub_cancel_left] using U.neg_mem hu
    have hy : y - c ∈ W := by simpa [y, add_comm c w] using hw
    have hdiff : y - x = a := by
      dsimp [x, y]
      rw [← sub_add_cancel a (c - b), ← heq]
      abel
    let e : ↥(flatDifferencePairs (twoFlatCoset b U) (twoFlatCoset c W) a) ≃ ↥(U ⊓ W) :=
      { toFun := fun xy => by
          obtain ⟨hx', hy', hdiff'⟩ := mem_flatDifferencePairs.mp xy.2
          have hsame : (xy.1).1 - x = (xy.1).2 - y := by
            calc
              (xy.1).1 - x = (xy.1).2 - ((xy.1).2 - (xy.1).1) - x := by abel
              _ = (xy.1).2 - (y - x) - x := by rw [hdiff'.trans hdiff.symm]
              _ = (xy.1).2 - y := by abel
          refine ⟨(xy.1).1 - x, Submodule.mem_inf.mpr ⟨?_, ?_⟩⟩
          · convert U.sub_mem (mem_twoFlatCoset.mp hx') hx using 1
            abel
          · rw [hsame]
            convert W.sub_mem (mem_twoFlatCoset.mp hy') hy using 1
            abel
        invFun := fun v => by
          obtain ⟨hvU, hvW⟩ := Submodule.mem_inf.mp v.2
          refine ⟨(x + v.1, y + v.1), mem_flatDifferencePairs.mpr ⟨?_, ?_, ?_⟩⟩
          · apply mem_twoFlatCoset.mpr
            have he : x + v.1 - b = (x - b) + v.1 := by abel
            rw [he]
            exact U.add_mem hx hvU
          · apply mem_twoFlatCoset.mpr
            have he : y + v.1 - c = (y - c) + v.1 := by abel
            rw [he]
            exact W.add_mem hy hvW
          · change y + v.1 - (x + v.1) = a
            rw [← hdiff]
            abel
        left_inv := fun xy => by
          apply Subtype.ext
          apply Prod.ext
          · change x + ((xy.1).1 - x) = (xy.1).1
            abel
          · change y + ((xy.1).1 - x) = (xy.1).2
            have he := (mem_flatDifferencePairs.mp xy.2).2.2
            calc
              _ = (y - x) + (xy.1).1 := by abel
              _ = ((xy.1).2 - (xy.1).1) + (xy.1).1 := by rw [he.trans hdiff.symm]
              _ = (xy.1).2 := sub_add_cancel _ _
        right_inv := fun v => by
          apply Subtype.ext
          change x + v.1 - x = v.1
          abel }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  · apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr fun _ hxy =>
      h (mem_twoFlatCoset.mpr (difference_mem_sup_of_pair hxy))

/-- Disjointness of two affine flats is equivalent to separation of their offsets
modulo the sum of their direction subspaces. -/
theorem twoFlatCoset_disjoint_iff
    (b c : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Disjoint (twoFlatCoset b U) (twoFlatCoset c W) ↔ c - b ∉ U ⊔ W := by
  constructor
  · intro hd h
    obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp h
    have hleft : b + u - b ∈ U := by simpa [add_comm b u] using hu
    have hright : b + u - c ∈ W := by
      have hsub : b + u - c = -w := by
        calc
          b + u - c = u - (c - b) := by abel
          _ = -w := by rw [← he]; abel
      rw [hsub]
      exact W.neg_mem hw
    exact Finset.disjoint_left.mp hd (mem_twoFlatCoset.mpr hleft) (mem_twoFlatCoset.mpr hright)
  · exact disjoint_cosets_of_sub_not_mem_sup

/-- The two oriented cross-difference cosets are disjoint in characteristic three. -/
theorem twoFlat_cross_cosets_disjoint
    (b : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hb : b ∉ U ⊔ W) :
    Disjoint (twoFlatCoset b (U ⊔ W)) (twoFlatCoset (-b) (U ⊔ W)) := by
  have hchar : -b - b = b := by
    ext i
    change -(b i) - b i = b i
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc
      -(b i) - b i = b i - 3 * b i := by ring
      _ = b i := by rw [h3, zero_mul, sub_zero]
  apply disjoint_cosets_of_sub_not_mem_sup
  simpa only [sup_idem, hchar] using hb

/-- The union of the direction subspace `U` and the affine flat `b + W`. -/
noncomputable def twoFlatUnion (b : Fin n → ZMod 3)
    (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) : Finset (Fin n → ZMod 3) :=
  twoFlatCoset 0 U ∪ twoFlatCoset b W

private theorem card_differencePairs_union
    (X Y : Finset (Fin n → ZMod 3)) (hXY : Disjoint X Y) (a : Fin n → ZMod 3) :
    differenceWeight (X ∪ Y) a =
      (flatDifferencePairs X X a).card + (flatDifferencePairs X Y a).card +
      ((flatDifferencePairs Y X a).card + (flatDifferencePairs Y Y a).card) := by
  have leftSplit (P Q R : Finset (Fin n → ZMod 3)) (hQR : Disjoint Q R) :
      (flatDifferencePairs P (Q ∪ R) a).card =
        (flatDifferencePairs P Q a).card + (flatDifferencePairs P R a).card := by
    unfold flatDifferencePairs
    rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
    exact (Finset.disjoint_product.mpr (Or.inr hQR)).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold differenceWeight
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  · change (flatDifferencePairs X (X ∪ Y) a).card +
        (flatDifferencePairs Y (X ∪ Y) a).card = _
    rw [leftSplit _ _ _ hXY, leftSplit _ _ _ hXY]
  · exact (Finset.disjoint_product.mpr (Or.inl hXY)).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem disjoint_zeroCoset_cross
    (b : Fin n → ZMod 3) {R S : Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hRS : R ≤ S) (hb : b ∉ S) :
    Disjoint (twoFlatCoset 0 R) (twoFlatCoset b S) := by
  apply disjoint_cosets_of_sub_not_mem_sup
  simpa only [sub_zero, sup_eq_right.mpr hRS] using hb

open scoped Classical in
/-- The actual ordered difference weight is the sum of the two self and two
oriented cross contributions. -/
theorem twoFlat_differenceWeight
    (b a : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hb : b ∉ U ⊔ W) :
    differenceWeight (twoFlatUnion b U W) a =
      (if a ∈ U then Nat.card U else 0) +
      (if a ∈ W then Nat.card W else 0) +
      (if a ∈ twoFlatCoset b (U ⊔ W) then Nat.card ↥(U ⊓ W) else 0) +
      (if a ∈ twoFlatCoset (-b) (U ⊔ W) then Nat.card ↥(U ⊓ W) else 0) := by
  classical
  have hdisj : Disjoint (twoFlatCoset 0 U) (twoFlatCoset b W) :=
    disjoint_cosets_of_sub_not_mem_sup (by simpa using hb)
  rw [twoFlatUnion, card_differencePairs_union _ _ hdisj]
  simp only [card_flatDifferencePairs, sub_zero, zero_sub, sub_self, sup_idem, inf_idem,
    sup_comm W U, inf_comm W U]
  have hU : a ∈ twoFlatCoset 0 U ↔ a ∈ U := by simp
  have hW : a ∈ twoFlatCoset 0 W ↔ a ∈ W := by simp
  simp only [hU, hW]
  ac_rfl

/-- Translating the first flat to the origin preserves every ordered difference
weight of the union. -/
theorem twoFlat_differenceWeight_normalize
    (d c a : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hd : Disjoint (twoFlatCoset d U) (twoFlatCoset c W)) :
    differenceWeight (twoFlatCoset d U ∪ twoFlatCoset c W) a =
      differenceWeight (twoFlatUnion (c - d) U W) a := by
  have hb := (twoFlatCoset_disjoint_iff d c U W).mp hd
  have hnorm : Disjoint (twoFlatCoset 0 U) (twoFlatCoset (c - d) W) :=
    (twoFlatCoset_disjoint_iff 0 _ U W).mpr (by simpa using hb)
  rw [card_differencePairs_union _ _ hd, twoFlatUnion, card_differencePairs_union _ _ hnorm]
  simp only [card_flatDifferencePairs, sub_self, sub_zero, zero_sub, neg_sub]

/-- A partition of the shift space into the common direction, the two exclusive
directions, the two cross cosets taken together, and the complementary zero row. -/
noncomputable def twoFlatClass (b : Fin n → ZMod 3)
    (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) : Fin 5 → Finset (Fin n → ZMod 3) :=
  ![twoFlatCoset 0 (U ⊓ W), twoFlatCoset 0 U \ twoFlatCoset 0 W,
    twoFlatCoset 0 W \ twoFlatCoset 0 U,
    twoFlatCoset b (U ⊔ W) ∪ twoFlatCoset (-b) (U ⊔ W),
    Finset.univ \ ((twoFlatCoset 0 U ∪ twoFlatCoset 0 W) ∪
      (twoFlatCoset b (U ⊔ W) ∪ twoFlatCoset (-b) (U ⊔ W)))]

/-- The class weight is attached to its row even when two numerical values agree. -/
noncomputable def twoFlatClassWeight (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Fin 5 → ℕ :=
  ![Nat.card U + Nat.card W, Nat.card U, Nat.card W, Nat.card ↥(U ⊓ W), 0]

/-- The actual count has the stated weight on every member of each row. -/
theorem twoFlatClass_differenceWeight
    (b : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hb : b ∉ U ⊔ W) {i : Fin 5} {a : Fin n → ZMod 3}
    (ha : a ∈ twoFlatClass b U W i) :
    differenceWeight (twoFlatUnion b U W) a = twoFlatClassWeight U W i := by
  classical
  have hneg : -b ∉ U ⊔ W := fun h => hb (by simpa using (U ⊔ W).neg_mem h)
  have disjU (c : Fin n → ZMod 3) (hc : c ∉ U ⊔ W) :=
    Finset.disjoint_left.mp (disjoint_zeroCoset_cross c le_sup_left hc)
  have disjW (c : Fin n → ZMod 3) (hc : c ∉ U ⊔ W) :=
    Finset.disjoint_left.mp (disjoint_zeroCoset_cross c le_sup_right hc)
  have hcross := Finset.disjoint_left.mp (twoFlat_cross_cosets_disjoint b U W hb)
  rw [twoFlat_differenceWeight b a U W hb]
  fin_cases i
  · have h : a ∈ U ∧ a ∈ W := by simpa [twoFlatClass] using ha
    have h₁ := disjU b hb (mem_twoFlatCoset.mpr (by simpa using h.1))
    have h₂ := disjU (-b) hneg (mem_twoFlatCoset.mpr (by simpa using h.1))
    simp [twoFlatClassWeight, h.1, h.2, h₁, h₂]
  · have h : a ∈ U ∧ a ∉ W := by simpa [twoFlatClass] using ha
    have h₁ := disjU b hb (mem_twoFlatCoset.mpr (by simpa using h.1))
    have h₂ := disjU (-b) hneg (mem_twoFlatCoset.mpr (by simpa using h.1))
    simp [twoFlatClassWeight, h.1, h.2, h₁, h₂]
  · have h : a ∈ W ∧ a ∉ U := by simpa [twoFlatClass] using ha
    have h₁ := disjW b hb (mem_twoFlatCoset.mpr (by simpa using h.1))
    have h₂ := disjW (-b) hneg (mem_twoFlatCoset.mpr (by simpa using h.1))
    simp [twoFlatClassWeight, h.1, h.2, h₁, h₂]
  · have h : a ∈ twoFlatCoset b (U ⊔ W) ∨ a ∈ twoFlatCoset (-b) (U ⊔ W) := by
      exact Finset.mem_union.mp ha
    rcases h with h | h
    · have hU : a ∉ U := fun hU => disjU b hb (mem_twoFlatCoset.mpr (by simpa using hU)) h
      have hW : a ∉ W := fun hW => disjW b hb (mem_twoFlatCoset.mpr (by simpa using hW)) h
      simp [twoFlatClassWeight, hU, hW, h, show a ∉ twoFlatCoset (-b) (U ⊔ W) from hcross h]
    · have hU : a ∉ U := fun hU => disjU (-b) hneg (mem_twoFlatCoset.mpr (by simpa using hU)) h
      have hW : a ∉ W := fun hW => disjW (-b) hneg (mem_twoFlatCoset.mpr (by simpa using hW)) h
      simp [twoFlatClassWeight, hU, hW, h,
        show a ∉ twoFlatCoset b (U ⊔ W) from fun h' => hcross h' h]
  · have h := Finset.mem_sdiff.mp ha
    have h₁ : a ∉ U := fun hU => h.2 (Finset.mem_union_left _
      (Finset.mem_union_left _ (mem_twoFlatCoset.mpr (by simpa using hU))))
    have h₂ : a ∉ W := fun hW => h.2 (Finset.mem_union_left _
      (Finset.mem_union_right _ (mem_twoFlatCoset.mpr (by simpa using hW))))
    have h₃ : a ∉ twoFlatCoset b (U ⊔ W) := fun h₃ =>
      h.2 (Finset.mem_union_right _ (Finset.mem_union_left _ h₃))
    have h₄ : a ∉ twoFlatCoset (-b) (U ⊔ W) := fun h₄ =>
      h.2 (Finset.mem_union_right _ (Finset.mem_union_right _ h₄))
    simp [twoFlatClassWeight, h₁, h₂, h₃, h₄]

private theorem twoFlat_supportDisjoint
    (b : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hb : b ∉ U ⊔ W) :
    Disjoint (twoFlatCoset 0 U ∪ twoFlatCoset 0 W)
      (twoFlatCoset b (U ⊔ W) ∪ twoFlatCoset (-b) (U ⊔ W)) := by
  have hneg : -b ∉ U ⊔ W := fun h => hb (by simpa using (U ⊔ W).neg_mem h)
  have hu : U ≤ U ⊔ W := le_sup_left
  have hw : W ≤ U ⊔ W := le_sup_right
  refine Finset.disjoint_left.mpr fun a ha hc => ?_
  rcases Finset.mem_union.mp ha with hU | hW
  · rcases Finset.mem_union.mp hc with hp | hm
    · exact Finset.disjoint_left.mp (disjoint_zeroCoset_cross b hu hb) hU hp
    · exact Finset.disjoint_left.mp (disjoint_zeroCoset_cross (-b) hu hneg) hU hm
  · rcases Finset.mem_union.mp hc with hp | hm
    · exact Finset.disjoint_left.mp (disjoint_zeroCoset_cross b hw hb) hW hp
    · exact Finset.disjoint_left.mp (disjoint_zeroCoset_cross (-b) hw hneg) hW hm

private theorem twoFlat_inf_inter (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    twoFlatCoset 0 U ∩ twoFlatCoset 0 W = twoFlatCoset 0 (U ⊓ W) := by
  ext a
  simp

/-- The number of shifts in the direction sum is the product of the direction
cardinalities divided by the size of their intersection. -/
theorem twoFlat_sum_card (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Nat.card ↥(U ⊔ W) =
      Nat.card U * Nat.card W / Nat.card ↥(U ⊓ W) := by
  have h : Nat.card ↥(U ⊔ W) * Nat.card ↥(U ⊓ W) = Nat.card U * Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3) (V := ↥(U ⊔ W)),
      Module.natCard_eq_pow_finrank (K := ZMod 3) (V := ↥(U ⊓ W)),
      Module.natCard_eq_pow_finrank (K := ZMod 3) (V := U),
      Module.natCard_eq_pow_finrank (K := ZMod 3) (V := W),
      ← pow_add, ← pow_add, Submodule.finrank_sup_add_finrank_inf_eq]
  have hpos : 0 < Nat.card ↥(U ⊓ W) := Nat.card_pos
  exact (Nat.div_eq_of_eq_mul_left hpos (by simpa [Nat.mul_comm] using h.symm)).symm

private theorem twoFlatCardAmbient (n : ℕ) : Fintype.card (Fin n → ZMod 3) = 3 ^ n := by
  simp

private theorem twoFlat_card_union
    (b : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hb : b ∉ U ⊔ W) :
    ((twoFlatCoset 0 U ∪ twoFlatCoset 0 W) ∪
      (twoFlatCoset b (U ⊔ W) ∪ twoFlatCoset (-b) (U ⊔ W))).card =
    Nat.card U + Nat.card W - Nat.card ↥(U ⊓ W) + 2 * Nat.card ↥(U ⊔ W) := by
  rw [Finset.card_union_of_disjoint (twoFlat_supportDisjoint b U W hb),
    Finset.card_union_of_disjoint (twoFlat_cross_cosets_disjoint b U W hb)]
  have huv := Finset.card_union_add_card_inter (twoFlatCoset 0 U) (twoFlatCoset 0 W)
  rw [twoFlat_inf_inter] at huv
  simp only [card_twoFlatCoset] at huv ⊢
  omega

/-- The five rows have the stated cardinalities, even when their weights agree
or their sets of shifts are empty. -/
theorem twoFlatClass_card
    (b : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hb : b ∉ U ⊔ W) (i : Fin 5) :
    (twoFlatClass b U W i).card =
      (![Nat.card ↥(U ⊓ W), Nat.card U - Nat.card ↥(U ⊓ W),
        Nat.card W - Nat.card ↥(U ⊓ W), 2 * Nat.card ↥(U ⊔ W),
        3 ^ n - (Nat.card U + Nat.card W - Nat.card ↥(U ⊓ W) +
          2 * Nat.card ↥(U ⊔ W))] : Fin 5 → ℕ) i := by
  fin_cases i
  · exact card_twoFlatCoset _ _
  · change (twoFlatCoset 0 U \ twoFlatCoset 0 W).card = _
    rw [Finset.card_sdiff, Finset.inter_comm, twoFlat_inf_inter]
    simp [card_twoFlatCoset]
  · change (twoFlatCoset 0 W \ twoFlatCoset 0 U).card = _
    rw [Finset.card_sdiff, twoFlat_inf_inter]
    simp [card_twoFlatCoset]
  · change (twoFlatCoset b (U ⊔ W) ∪ twoFlatCoset (-b) (U ⊔ W)).card = _
    rw [Finset.card_union_of_disjoint (twoFlat_cross_cosets_disjoint b U W hb)]
    simp [card_twoFlatCoset, two_mul]
  · change (Finset.univ \ _).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      twoFlatCardAmbient, twoFlat_card_union b U W hb]
    rfl

/-- The sharp support size counts shifts with a positive number of ordered
difference representations. -/
theorem twoFlat_differenceSupport_card
    (b : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hb : b ∉ U ⊔ W) :
    (Finset.univ.filter (fun a => 0 < differenceWeight (twoFlatUnion b U W) a)).card =
      Nat.card U + Nat.card W - Nat.card ↥(U ⊓ W) + 2 * Nat.card ↥(U ⊔ W) := by
  classical
  rw [← twoFlat_card_union b U W hb]
  congr 1
  ext a
  rw [Finset.mem_filter, twoFlat_differenceWeight b a U W hb]
  have hu : 0 < Nat.card U := Nat.card_pos
  have hw : 0 < Nat.card W := Nat.card_pos
  have hh : 0 < Nat.card ↥(U ⊓ W) := Nat.card_pos
  have haU : a ∈ twoFlatCoset 0 U ↔ a ∈ U := by simp
  have haW : a ∈ twoFlatCoset 0 W ↔ a ∈ W := by simp
  simp only [Finset.mem_univ, true_and, Finset.mem_union, haU, haW]
  split_ifs <;> simp_all

private noncomputable def twoFlatLabel (b : Fin n → ZMod 3)
    (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) (a : Fin n → ZMod 3) : Fin 5 := by
  classical
  exact if a ∈ U then (if a ∈ W then 0 else 1)
    else if a ∈ W then 2
    else if a ∈ twoFlatClass b U W 3 then 3 else 4

private theorem twoFlatLabel_eq_iff (b a : Fin n → ZMod 3)
    (U W : Submodule (ZMod 3) (Fin n → ZMod 3)) (hb : b ∉ U ⊔ W) (i : Fin 5) :
    twoFlatLabel b U W a = i ↔ a ∈ twoFlatClass b U W i := by
  classical
  have hU : a ∈ twoFlatCoset 0 U ↔ a ∈ U := by simp
  have hW : a ∈ twoFlatCoset 0 W ↔ a ∈ W := by simp
  have hd := Finset.disjoint_left.mp (twoFlat_supportDisjoint b U W hb)
  have hc : (a ∈ U ∨ a ∈ W) → a ∉ twoFlatClass b U W 3 := by
    intro h
    exact hd (Finset.mem_union.mpr (h.imp hU.mpr hW.mpr))
  have h4 : a ∈ twoFlatClass b U W 4 ↔
      ¬ ((a ∈ U ∨ a ∈ W) ∨ a ∈ twoFlatClass b U W 3) := by
    change a ∈ Finset.univ \ ((twoFlatCoset 0 U ∪ twoFlatCoset 0 W) ∪
      twoFlatClass b U W 3) ↔ _
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, hU, hW]
  fin_cases i
  · unfold twoFlatLabel
    split_ifs <;> simp [twoFlatClass, *]
  · unfold twoFlatLabel
    split_ifs <;> simp [twoFlatClass, *]
  · unfold twoFlatLabel
    split_ifs <;> simp [twoFlatClass, *]
  · by_cases h₁ : a ∈ U <;> by_cases h₂ : a ∈ W <;>
      simp [twoFlatLabel, h₁, h₂, hc]
  · change twoFlatLabel b U W a = 4 ↔ a ∈ twoFlatClass b U W 4
    rw [h4]
    by_cases h₁ : a ∈ U <;> by_cases h₂ : a ∈ W <;>
      simp [twoFlatLabel, h₁, h₂, hc]

/-- Choose a bounded number of shifts from each row to obtain exactly the
attainable ordered triple counts for a fixed two-flat union. -/
theorem twoFlat_tripleCount_iff
    (b : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hb : b ∉ U ⊔ W) (s k : ℕ) :
    (∃ A : Finset (Fin n → ZMod 3), A.card = s ∧ tripleCount A (twoFlatUnion b U W) = k) ↔
    ∃ c : Fin 5 → ℕ, (∀ i, c i ≤ (twoFlatClass b U W i).card) ∧
      (∑ i, c i) = s ∧ (∑ i, c i * twoFlatClassWeight U W i) = k := by
  classical
  let label := twoFlatLabel b U W
  have hweight (a : Fin n → ZMod 3) :
      twoFlatClassWeight U W (label a) = differenceWeight (twoFlatUnion b U W) a :=
    (twoFlatClass_differenceWeight b U W hb ((twoFlatLabel_eq_iff b a U W hb _).mp rfl)).symm
  have hcard (i : Fin 5) :
      fiberCard Finset.univ label i = (twoFlatClass b U W i).card := by
    unfold fiberCard
    congr 1
    ext a
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      twoFlatLabel_eq_iff b a U W hb i
  simpa only [Finset.subset_univ, true_and, hweight, hcard, Finset.mem_univ,
    forall_const, tripleCount_eq_sum_differenceWeight] using
    exists_subset_card_sum_iff_fiberCounts Finset.univ Finset.univ label
      (twoFlatClassWeight U W) (fun _ _ => Finset.mem_univ _) s k

/-- The two flats have total size equal to the sum of the direction sizes. -/
theorem twoFlatUnion_card
    (b : Fin n → ZMod 3) (U W : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hb : b ∉ U ⊔ W) :
    (twoFlatUnion b U W).card = Nat.card U + Nat.card W := by
  have hd : Disjoint (twoFlatCoset 0 U) (twoFlatCoset b W) :=
    disjoint_cosets_of_sub_not_mem_sup (by simpa using hb)
  rw [twoFlatUnion, Finset.card_union_of_disjoint hd, card_twoFlatCoset, card_twoFlatCoset]

private theorem direction_card_pow (U : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Nat.card U = 3 ^ Module.finrank (ZMod 3) U := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_eq_fintype_card, ZMod.card]

private theorem rank_le_one_of_pow_three_le_six (r : ℕ) (hr : 3 ^ r ≤ 6) : r ≤ 1 := by
  by_contra! hn
  have hle : 3 ^ 2 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hle
  omega

private theorem twoFlat_directions_card_three
    {U W : Submodule (ZMod 3) (Fin n → ZMod 3)}
    (h : Nat.card U + Nat.card W = 6) : Nat.card U = 3 ∧ Nat.card W = 3 := by
  rw [direction_card_pow U, direction_card_pow W] at h ⊢
  have hu := rank_le_one_of_pow_three_le_six _ ((Nat.le_add_right _ _).trans_eq h)
  have hw := rank_le_one_of_pow_three_le_six _ ((Nat.le_add_left _ _).trans_eq h)
  interval_cases Module.finrank (ZMod 3) U <;>
    interval_cases Module.finrank (ZMod 3) W <;> norm_num at h
  decide

private theorem inf_card_one_or_three
    {U W : Submodule (ZMod 3) (Fin n → ZMod 3)} (hu : Nat.card U = 3) :
    Nat.card ↥(U ⊓ W) = 1 ∨ Nat.card ↥(U ⊓ W) = 3 := by
  let S : Submodule (ZMod 3) (Fin n → ZMod 3) := U ⊓ W
  change Nat.card S = 1 ∨ Nat.card S = 3
  have hi : Nat.card S ≤ Nat.card U := Nat.card_le_card_of_injective
    (fun x : S => (⟨x.1, (Submodule.mem_inf.mp x.2).1⟩ : U))
    (fun _ _ h => Subtype.ext (congrArg (fun y : U => (y : Fin n → ZMod 3)) h))
  have hle := hi.trans_eq hu
  rw [direction_card_pow S] at hle ⊢
  have hr := rank_le_one_of_pow_three_le_six _ (hle.trans (by decide : 3 ≤ 6))
  interval_cases Module.finrank (ZMod 3) S <;> decide

private def twoShiftTotals (cap weight : Fin 5 → ℕ) : Finset ℕ :=
  (Finset.univ.filter fun c : Fin 5 → Fin 3 =>
    (∀ i, (c i : ℕ) ≤ cap i) ∧ (∑ i, (c i : ℕ)) = 2).image
    (fun c => ∑ i, (c i : ℕ) * weight i)

private theorem mem_twoShiftTotals (cap weight : Fin 5 → ℕ) (k : ℕ) :
    k ∈ twoShiftTotals cap weight ↔
    ∃ c : Fin 5 → ℕ, (∀ i, c i ≤ cap i) ∧
      (∑ i, c i) = 2 ∧ (∑ i, c i * weight i) = k := by
  simp only [twoShiftTotals, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, ⟨hc, hs⟩, hk⟩
    exact ⟨fun i => c i, hc, hs, hk⟩
  · rintro ⟨c, hc, hs, hk⟩
    have hle (i : Fin 5) : c i ≤ 2 := hs ▸ Finset.single_le_sum
      (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact ⟨fun i => ⟨c i, by have := hle i; omega⟩, ⟨hc, hs⟩, hk⟩

private def coordinateLine (i : Fin 3) : Submodule (ZMod 3) (Fin 3 → ZMod 3) :=
  (LinearMap.single (ZMod 3) (fun _ : Fin 3 => ZMod 3) i).range

private theorem coordinateLine_card (i : Fin 3) : Nat.card ↥(coordinateLine i) = 3 := by
  let f := LinearMap.single (ZMod 3) (fun _ : Fin 3 => ZMod 3) i
  have hf : Function.Injective f := by
    intro a b hab
    simpa [f] using congrFun hab i
  change Nat.card ↥f.range = 3
  rw [← Nat.card_congr (LinearEquiv.ofInjective f hf).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

private theorem coordinateLine_zero_off {i j : Fin 3}
    (hij : j ≠ i) {x : Fin 3 → ZMod 3} (hx : x ∈ coordinateLine i) : x j = 0 := by
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
  simp [Pi.single_eq_of_ne hij]

private theorem sample_offset_outside {i j : Fin 3} (hi : 2 ≠ i) (hj : 2 ≠ j) :
    (Pi.single (2 : Fin 3) (1 : ZMod 3) : Fin 3 → ZMod 3) ∉
      coordinateLine i ⊔ coordinateLine j := by
  intro hb
  obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp hb
  have h := congrFun he (2 : Fin 3)
  simp [Pi.add_apply, coordinateLine_zero_off hi hu, coordinateLine_zero_off hj hw] at h

private theorem sample_skew_inf :
    Nat.card ↥(coordinateLine 0 ⊓ coordinateLine 1) = 1 := by
  have he : coordinateLine 0 ⊓ coordinateLine 1 = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    obtain ⟨hu, hw⟩ := Submodule.mem_inf.mp hx
    ext i
    fin_cases i
    · exact coordinateLine_zero_off (by decide : (0 : Fin 3) ≠ 1) hw
    · exact coordinateLine_zero_off (by decide : (1 : Fin 3) ≠ 0) hu
    · exact coordinateLine_zero_off (by decide : (2 : Fin 3) ≠ 0) hu
  rw [he]
  simp

private theorem twoFlat_example_fixed
    (b : Fin 3 → ZMod 3) (U W : Submodule (ZMod 3) (Fin 3 → ZMod 3))
    (hb : b ∉ U ⊔ W) (hu : Nat.card U = 3) (hw : Nat.card W = 3) (k : ℕ) :
    (∃ A : Finset (Fin 3 → ZMod 3), A.card = 2 ∧ tripleCount A (twoFlatUnion b U W) = k) ↔
      k ∈ twoShiftTotals
        (if Nat.card ↥(U ⊓ W) = 1 then ![1, 2, 2, 18, 4] else ![3, 0, 0, 6, 18])
        ![6, 3, 3, Nat.card ↥(U ⊓ W), 0] := by
  rw [twoFlat_tripleCount_iff b U W hb, mem_twoShiftTotals]
  have hcard (i : Fin 5) : (twoFlatClass b U W i).card =
      (if Nat.card ↥(U ⊓ W) = 1 then ![1, 2, 2, 18, 4] else ![3, 0, 0, 6, 18]) i := by
    rw [twoFlatClass_card b U W hb, twoFlat_sum_card, hu, hw]
    rcases inf_card_one_or_three hu (W := W) with hh | hh <;> rw [hh] <;> rfl
  simp only [twoFlatClassWeight, hu, hw, hcard]

set_option maxRecDepth 4096 in
private theorem twoShiftTotals_sample_union :
    twoShiftTotals ![1, 2, 2, 18, 4] ![6, 3, 3, 1, 0] ∪
      twoShiftTotals ![3, 0, 0, 6, 18] ![6, 3, 3, 3, 0] =
      ({0, 1, 2, 3, 4, 6, 7, 9, 12} : Finset ℕ) := by
  decide +kernel

/-- At `n = 3`, two disjoint affine flats with six points have exactly these
ordered triple counts as the two-element set of shifts varies and the flats vary. -/
private theorem twoFlat_example_spectrum (k : ℕ) :
    (∃ (b : Fin 3 → ZMod 3) (U W : Submodule (ZMod 3) (Fin 3 → ZMod 3))
      (A : Finset (Fin 3 → ZMod 3)), b ∉ U ⊔ W ∧
      (twoFlatUnion b U W).card = 6 ∧ A.card = 2 ∧ tripleCount A (twoFlatUnion b U W) = k) ↔
      k ∈ ({0, 1, 2, 3, 4, 6, 7, 9, 12} : Finset ℕ) := by
  rw [← twoShiftTotals_sample_union, Finset.mem_union]
  constructor
  · rintro ⟨b, U, W, A, hb, hc, ha, hk⟩
    obtain ⟨hu, hw⟩ := twoFlat_directions_card_three ((twoFlatUnion_card b U W hb).symm.trans hc)
    have hm := (twoFlat_example_fixed b U W hb hu hw k).mp ⟨A, ha, hk⟩
    rcases inf_card_one_or_three hu (W := W) with h | h
    · rw [h] at hm
      exact Or.inl hm
    · rw [h] at hm
      exact Or.inr hm
  · intro hm
    let b : Fin 3 → ZMod 3 := Pi.single (2 : Fin 3) (1 : ZMod 3)
    have h0 := coordinateLine_card 0
    rcases hm with h | h
    · have hb : b ∉ coordinateLine 0 ⊔ coordinateLine 1 :=
        sample_offset_outside (by decide) (by decide)
      have h1 := coordinateLine_card 1
      obtain ⟨A, hA, hk⟩ := (twoFlat_example_fixed b _ _ hb h0 h1 k).mpr
        (by rw [sample_skew_inf]; exact h)
      exact ⟨b, _, _, A, hb, by rw [twoFlatUnion_card b _ _ hb, h0, h1], hA, hk⟩
    · have hb : b ∉ coordinateLine 0 ⊔ coordinateLine 0 :=
        sample_offset_outside (by decide) (by decide)
      obtain ⟨A, hA, hk⟩ := (twoFlat_example_fixed b _ _ hb h0 h0 k).mpr
        (by simpa [h0] using h)
      exact ⟨b, _, _, A, hb, by rw [twoFlatUnion_card b _ _ hb, h0], hA, hk⟩

/-- The nine values for (n=3), (|A|=2), and (|B|=6) hold for arbitrary offsets
of the two disjoint flats. -/
private theorem twoAffineFlats_example_spectrum (k : ℕ) :
    (∃ (d c : Fin 3 → ZMod 3) (U W : Submodule (ZMod 3) (Fin 3 → ZMod 3))
      (A : Finset (Fin 3 → ZMod 3)),
      Disjoint (twoFlatCoset d U) (twoFlatCoset c W) ∧
      (twoFlatCoset d U ∪ twoFlatCoset c W).card = 6 ∧ A.card = 2 ∧
      tripleCount A (twoFlatCoset d U ∪ twoFlatCoset c W) = k) ↔
      k ∈ ({0, 1, 2, 3, 4, 6, 7, 9, 12} : Finset ℕ) := by
  rw [← twoFlat_example_spectrum]
  constructor
  · rintro ⟨d, c, U, W, A, hd, hc, ha, hk⟩
    have hb := (twoFlatCoset_disjoint_iff d c U W).mp hd
    refine ⟨c - d, U, W, A, hb, ?_, ha, ?_⟩
    · rwa [Finset.card_union_of_disjoint hd, card_twoFlatCoset, card_twoFlatCoset,
        ← twoFlatUnion_card (c - d) U W hb] at hc
    · simpa only [tripleCount_eq_sum_differenceWeight,
        twoFlat_differenceWeight_normalize d c _ U W hd] using hk
  · rintro ⟨b, U, W, A, hb, hc, ha, hk⟩
    have hd := (twoFlatCoset_disjoint_iff 0 b U W).mpr (by simpa using hb)
    exact ⟨0, b, U, W, A, hd, hc, ha, hk⟩

/-- The spectrum at `n = 3`, `s = 2`, `t = 6`, and `k = 2` in Problem 7.6.
Here the two alternatives for `B` express the one-flat and two-disjoint-flat cases. -/
theorem atMostTwoAffineFlats_example_spectrum (r : ℕ) :
    (∃ A B : Finset (Fin 3 → ZMod 3), A.card = 2 ∧ B.card = 6 ∧ tripleCount A B = r ∧
      ((∃ b U, B = twoFlatCoset b U) ∨
        ∃ b c U W, Disjoint (twoFlatCoset b U) (twoFlatCoset c W) ∧
          B = twoFlatCoset b U ∪ twoFlatCoset c W)) ↔
    r ∈ ({0, 1, 2, 3, 4, 6, 7, 9, 12} : Finset ℕ) := by
  rw [← twoAffineFlats_example_spectrum]
  constructor
  · rintro ⟨A, B, ha, hc, hr, hflats⟩
    rcases hflats with ⟨b, U, rfl⟩ | ⟨b, c, U, W, hd, rfl⟩
    · rw [card_twoFlatCoset, direction_card_pow] at hc
      have hbound := rank_le_one_of_pow_three_le_six _ hc.le
      interval_cases Module.finrank (ZMod 3) U <;> norm_num at hc
    · exact ⟨b, c, U, W, A, hd, hc, ha, hr⟩
  · rintro ⟨b, c, U, W, A, hd, hc, ha, hr⟩
    exact ⟨A, _, ha, hc, hr, Or.inr ⟨b, c, U, W, hd, rfl⟩⟩

end D5.S3.Combinatorics.AdditiveTripleSpectrum
