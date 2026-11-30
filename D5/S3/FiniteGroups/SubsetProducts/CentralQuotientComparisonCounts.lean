/- GID: D5/S3/FiniteGroups/SubsetProducts/CentralQuotientComparisonCounts
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/SubsetProducts/CentralQuotientComparisonCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=none
   digest: Central translations give congruences for each subset-product comparison count. -/

import D5.S3.FiniteGroups.SubsetProducts.DicyclicSubsetParityRefutation
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Nat.Factorization.Basic

/-! Central quotient congruences for the comparison counts in Mandal–Neetu,
arXiv:2602.09073v1, Definition 1.1 and Question 6.3. The recurrence statements
are from requests 910 and 912. The odd-size consequence is request 914.
-/

noncomputable section

namespace D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts

open DicyclicSubsetParityRefutation Finset
attribute [local instance] Classical.propDecidable

variable {G H : Type*} [Group G] [Group H]

private def translate (c : G) (A : Finset G) : Finset G :=
  A.map (mulLeftEmbedding c)

private theorem mem_translate {c x : G} {A : Finset G} :
    x ∈ translate c A ↔ ∃ y ∈ A, c * y = x := Finset.mem_map

variable [DecidableEq G] [DecidableEq H]

private theorem product_translate (c : G) (hc : ∀ x : G, x * c = c * x)
    (A : Finset G) :
    productSet (translate c A) = translate (c * c) (productSet A) := by
  have h (x y : G) : (c * x) * (c * y) = (c * c) * (x * y) :=
    (show Commute x c from hc x).mul_mul_mul_comm c y
  ext z
  simp only [productSet, product_eq_sprod, mem_image, Prod.exists, mem_product, mem_translate]
  constructor
  · rintro ⟨_, _, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
    exact ⟨x * y, ⟨x, y, ⟨hx, hy⟩, rfl⟩, (h x y).symm⟩
  · rintro ⟨_, ⟨x, y, ⟨hx, hy⟩, rfl⟩, rfl⟩
    exact ⟨c * x, c * y, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, h x y⟩

private theorem quotient_translate (c : G) (hc : ∀ x : G, x * c = c * x)
    (A : Finset G) : rightQuotientSet (translate c A) = rightQuotientSet A := by
  have h (x y : G) : (c * x) * (c * y)⁻¹ = x * y⁻¹ := by
    rw [mul_inv_rev, mul_assoc, ← mul_assoc x, ← mul_assoc c, ← hc (x * y⁻¹)]
    simp
  ext z
  simp only [rightQuotientSet, product_eq_sprod, mem_image, Prod.exists, mem_product, mem_translate]
  constructor
  · rintro ⟨_, _, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, (h x y).symm⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨c * x, c * y, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, h x y⟩

private def comparisonClass (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (m : ℕ) (R : ℕ → ℕ → Prop) : Finset (Finset G) :=
  ((univ : Finset G).powersetCard m).filter
    (fun A => R (productSet A).card (rightQuotientSet A).card)

variable [Fintype G]

private theorem mem_comparisonClass {m : ℕ} {R : ℕ → ℕ → Prop} {A : Finset G} :
    A ∈ comparisonClass G m R ↔
      A.card = m ∧ R (productSet A).card (rightQuotientSet A).card := by
  simp [comparisonClass]

private theorem comparisonClass_card_gt (m : ℕ) :
    (comparisonClass G m (fun a b => b < a)).card = sumDominantCount G m := by
  unfold comparisonClass sumDominantCount
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter]

private theorem comparisonClass_card_lt (m : ℕ) :
    (comparisonClass G m (· < ·)).card = differenceDominantCount G m := by
  unfold comparisonClass differenceDominantCount
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter]

private theorem comparisonClass_card_eq (m : ℕ) :
    (comparisonClass G m (· = ·)).card = balancedCount G m := by
  unfold comparisonClass balancedCount
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter]

private abbrev comparisonAction (C : Subgroup G) (hC : C ≤ Subgroup.center G)
    (m : ℕ) (R : ℕ → ℕ → Prop) : MulAction C ↑(comparisonClass G m R) where
  smul c A := ⟨translate c A, by
    have h := Subgroup.mem_center_iff.mp (hC c.property)
    rw [mem_comparisonClass, product_translate _ h, quotient_translate _ h]
    simpa only [translate, card_map] using mem_comparisonClass.mp A.property⟩
  one_smul A := by
    apply Subtype.ext
    ext x
    change x ∈ translate (1 : G) A.val ↔ x ∈ A.val
    simp [mem_translate]
  mul_smul c d A := by
    apply Subtype.ext
    ext x
    change x ∈ translate ((c : G) * (d : G)) A.val ↔
      x ∈ translate (c : G) (translate (d : G) A.val)
    simp only [mem_translate]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨d * y, ⟨y, hy, rfl⟩, (mul_assoc _ _ _).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, mul_assoc _ _ _⟩

private def liftSubset (π : G →* H) (B : Finset H) : Finset G :=
  univ.filter (fun x => π x ∈ B)

omit [DecidableEq G] in
private theorem mem_liftSubset {π : G →* H} {B : Finset H} {x : G} :
    x ∈ liftSubset π B ↔ π x ∈ B := by simp [liftSubset]

omit [DecidableEq G] in
private theorem image_liftSubset (π : G →* H) (hπ : Function.Surjective π) (B : Finset H) :
    (liftSubset π B).image π = B := by
  ext b
  simp only [mem_image, mem_liftSubset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hb
    obtain ⟨x, rfl⟩ := hπ b
    exact ⟨x, hb, rfl⟩

omit [DecidableEq G] in
private theorem card_liftSubset (π : G →* H) (hπ : Function.Surjective π) (B : Finset H) :
    (liftSubset π B).card = Nat.card π.ker * B.card := by
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let T : Set (G ⧸ π.ker) := e ⁻¹' (B : Set H)
  have e₁ : ↑(liftSubset π B) ≃ (QuotientGroup.mk ⁻¹' T : Set G) :=
    Equiv.subtypeEquivRight (fun x => mem_liftSubset)
  have e₂ : T ≃ ↑B :=
    e.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
  have h := Nat.card_congr (e₁.trans
    ((QuotientGroup.preimageMkEquivSubgroupProdSet π.ker T).trans
      (Equiv.prodCongr (Equiv.refl _) e₂)))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe] using h

private theorem product_liftSubset (π : G →* H) (hπ : Function.Surjective π) (B : Finset H) :
    productSet (liftSubset π B) = liftSubset π (productSet B) := by
  ext z
  simp only [productSet, product_eq_sprod, mem_liftSubset, mem_image, Prod.exists, mem_product]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨π x, π y, ⟨hx, hy⟩, (map_mul π x y).symm⟩
  · rintro ⟨u, v, ⟨hu, hv⟩, huv⟩
    obtain ⟨x, rfl⟩ := hπ u
    exact ⟨x, x⁻¹ * z, ⟨hu, by simpa [← huv] using hv⟩, by simp⟩

private theorem quotient_liftSubset (π : G →* H) (hπ : Function.Surjective π) (B : Finset H) :
    rightQuotientSet (liftSubset π B) = liftSubset π (rightQuotientSet B) := by
  ext z
  simp only [rightQuotientSet, product_eq_sprod, mem_liftSubset, mem_image,
    Prod.exists, mem_product]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨π x, π y, ⟨hx, hy⟩, by simp⟩
  · rintro ⟨u, v, ⟨hu, hv⟩, huv⟩
    obtain ⟨y, rfl⟩ := hπ v
    exact ⟨z * y, y, ⟨by simpa [← huv] using hu, hv⟩, by simp⟩

omit [DecidableEq G] in
private theorem fibreFixed (π : G →* H) (A : Finset G) :
    (∀ c : π.ker, translate (c : G) A = A) ↔ liftSubset π (A.image π) = A := by
  constructor
  · intro h
    ext x
    simp only [mem_liftSubset, mem_image]
    constructor
    · rintro ⟨y, hy, heq⟩
      let c : π.ker := ⟨x * y⁻¹, by simp [heq]⟩
      rw [← h c, mem_translate]
      exact ⟨y, hy, by simp [c]⟩
    · intro hx
      exact ⟨x, hx, rfl⟩
  · intro h c
    rw [← h]
    ext x
    simp only [mem_translate, mem_liftSubset]
    have hc : π (c : G) = 1 := c.property
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [hc] using hy
    · intro hx
      exact ⟨(c : G)⁻¹ * x, by simpa [hc] using hx, by simp⟩

variable [Fintype H]

private theorem comparisonCount_modEq (π : G →* H) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime) (hcard : Nat.card π.ker = p)
    (m : ℕ) (R : ℕ → ℕ → Prop)
    (scale : ∀ a b, R (p * a) (p * b) ↔ R a b) :
    (comparisonClass G m R).card ≡
      (if p ∣ m then (comparisonClass H (m / p) R).card else 0) [MOD p] := by
  let := comparisonAction π.ker hc m R
  let X := ↑(comparisonClass G m R)
  let Y := MulAction.fixedPoints π.ker X
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p π.ker := IsPGroup.of_card (n := 1) (by simpa using hcard)
  have fixed := hpg.card_modEq_card_fixedPoints X
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at fixed
  have lift_card (B : Finset H) : (liftSubset π B).card = p * B.card := by
    rw [card_liftSubset π hπ, hcard]
  have lift_comparison (B : Finset H) :
      R (productSet (liftSubset π B)).card (rightQuotientSet (liftSubset π B)).card ↔
        R (productSet B).card (rightQuotientSet B).card := by
    rw [product_liftSubset π hπ, quotient_liftSubset π hπ, lift_card, lift_card, scale]
  have saturated (A : Y) : liftSubset π ((A : X).val.image π) = (A : X).val :=
    (fibreFixed π _).mp (fun c =>
      congrArg Subtype.val ((MulAction.mem_fixedPoints.mp A.property) c))
  have size (A : Y) : m = p * ((A : X).val.image π).card := by
    rw [← lift_card, saturated A, (mem_comparisonClass.mp (A : X).property).1]
  by_cases hd : p ∣ m
  · rw [ite_eq_left hd]
    let e : Y ≃ ↑(comparisonClass H (m / p) R) :=
      { toFun := fun A => ⟨(A : X).val.image π, mem_comparisonClass.mpr ⟨by
          rw [size A, Nat.mul_comm, Nat.mul_div_cancel _ hp.pos],
          (lift_comparison _).mp (by
            rw [saturated A]
            exact (mem_comparisonClass.mp (A : X).property).2)⟩⟩
        invFun := fun B => ⟨⟨liftSubset π B, mem_comparisonClass.mpr ⟨by
          rw [lift_card, (mem_comparisonClass.mp B.property).1, Nat.mul_div_cancel' hd],
          (lift_comparison _).mpr (mem_comparisonClass.mp B.property).2⟩⟩,
          MulAction.mem_fixedPoints.mpr (fun c => Subtype.ext
            ((fibreFixed π (liftSubset π B.val)).mpr (by rw [image_liftSubset π hπ]) c))⟩
        left_inv := fun A => Subtype.ext (Subtype.ext (saturated A))
        right_inv := fun B => Subtype.ext (image_liftSubset π hπ B) }
    have he := Nat.card_congr e
    rw [Nat.card_eq_fintype_card (α := ↑(comparisonClass H (m / p) R)), Fintype.card_coe] at he
    exact fixed.trans (he ▸ Nat.ModEq.refl _)
  · rw [ite_eq_right hd]
    have : IsEmpty Y := ⟨fun A => hd ⟨_, size A⟩⟩
    change _ ≡ Nat.card Y [MOD p] at fixed
    simpa only [Nat.card_of_isEmpty] using fixed

/-- A central subgroup of prime order gives a congruence for each of the three counts. -/
theorem central_quotient_comparison_counts (C : Subgroup G)
    (hc : C ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime) (hcard : Nat.card C = p)
    (m : ℕ) :
    letI : C.Normal := Subgroup.normal_of_le_center hc
    letI : DecidableEq (G ⧸ C) := Classical.decEq _
    (sumDominantCount G m ≡
      (if p ∣ m then sumDominantCount (G ⧸ C) (m / p) else 0) [MOD p]) ∧
    (differenceDominantCount G m ≡
      (if p ∣ m then differenceDominantCount (G ⧸ C) (m / p) else 0) [MOD p]) ∧
    (balancedCount G m ≡
      (if p ∣ m then balancedCount (G ⧸ C) (m / p) else 0) [MOD p]) := by
  have : C.Normal := Subgroup.normal_of_le_center hc
  let : DecidableEq (G ⧸ C) := Classical.decEq _
  let π := QuotientGroup.mk' C
  have hker : π.ker = C := QuotientGroup.ker_mk' C
  have h (R : ℕ → ℕ → Prop) (scale : ∀ a b, R (p * a) (p * b) ↔ R a b) :=
    comparisonCount_modEq π (QuotientGroup.mk'_surjective C)
      (hker.symm ▸ hc) hp (hker.symm ▸ hcard) m R scale
  simpa only [comparisonClass_card_gt, comparisonClass_card_lt, comparisonClass_card_eq] using
    And.intro (h (fun a b => b < a) (fun _ _ => Nat.mul_lt_mul_left hp.pos))
      (And.intro (h (· < ·) (fun _ _ => Nat.mul_lt_mul_left hp.pos))
        (h (· = ·) (fun _ _ => mul_left_cancel_iff_of_pos hp.pos)))

private abbrev reduceExponent (n : ℕ) : ZMod (2 * n) →+* ZMod n :=
  ZMod.castHom (dvd_mul_left n 2) (ZMod n)

private theorem reduceExponent_surjective (n : ℕ) :
    Function.Surjective (reduceExponent n) :=
  ZMod.castHom_surjective _

private theorem neg_eq_of_reduceExponent_eq_zero {n : ℕ} [NeZero n]
    (i : ZMod (2 * n)) (hi : reduceExponent n i = 0) : -i = i := by
  have hd : n ∣ i.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [← map_natCast (reduceExponent n), ZMod.natCast_zmod_val, hi])
  apply neg_eq_iff_add_eq_zero.mpr
  rw [← ZMod.natCast_zmod_val i, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul]
  obtain ⟨k, hk⟩ := hd
  exact ⟨k, by rw [hk, mul_assoc]⟩

open QuaternionGroup DihedralGroup in
private def dicyclicReduction (n : ℕ) : QuaternionGroup n →* DihedralGroup n where
  toFun
    | a i => r (reduceExponent n i)
    | xa i => sr (reduceExponent n i)
  map_one' := by
    change r (reduceExponent n 0) = 1
    rw [map_zero, r_zero]
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp [map_add, map_sub]

open DihedralGroup in
private def dihedralReduction (n : ℕ) : DihedralGroup (2 * n) →* DihedralGroup n where
  toFun
    | r i => r (reduceExponent n i)
    | sr i => sr (reduceExponent n i)
  map_one' := by
    change r (reduceExponent n 0) = 1
    rw [map_zero, r_zero]
  map_mul' := by
    rintro (i | i) (j | j) <;> simp [map_add, map_sub]

private theorem dicyclicReduction_surjective (n : ℕ) :
    Function.Surjective (dicyclicReduction n) := by
  rintro (i | i) <;> obtain ⟨j, rfl⟩ := reduceExponent_surjective n i
  · exact ⟨.a j, rfl⟩
  · exact ⟨.xa j, rfl⟩

private theorem dihedralReduction_surjective (n : ℕ) :
    Function.Surjective (dihedralReduction n) := by
  rintro (i | i) <;> obtain ⟨j, rfl⟩ := reduceExponent_surjective n i
  · exact ⟨.r j, rfl⟩
  · exact ⟨.sr j, rfl⟩

open QuaternionGroup in
private theorem dicyclicReduction_central (n : ℕ) [NeZero n] :
    (dicyclicReduction n).ker ≤ Subgroup.center (QuaternionGroup n) := by
  rintro (i | i) hi
  · have hz : reduceExponent n i = 0 := DihedralGroup.r.inj hi
    have hneg := neg_eq_of_reduceExponent_eq_zero i hz
    apply Subgroup.mem_center_iff.mpr
    rintro (j | j)
    · rw [a_mul_a, a_mul_a, add_comm]
    · rw [xa_mul_a, a_mul_xa, sub_eq_add_neg, hneg]
  · change DihedralGroup.sr (reduceExponent n i) = DihedralGroup.r 0 at hi
    cases hi

open DihedralGroup in
private theorem dihedralReduction_central (n : ℕ) [NeZero n] :
    (dihedralReduction n).ker ≤ Subgroup.center (DihedralGroup (2 * n)) := by
  rintro (i | i) hi
  · have hz : reduceExponent n i = 0 := r.inj hi
    have hneg := neg_eq_of_reduceExponent_eq_zero i hz
    apply Subgroup.mem_center_iff.mpr
    rintro (j | j)
    · rw [r_mul_r, r_mul_r, add_comm]
    · rw [sr_mul_r, r_mul_sr, sub_eq_add_neg, hneg]
  · change DihedralGroup.sr (reduceExponent n i) = DihedralGroup.r 0 at hi
    cases hi

private theorem dicyclicReduction_card (n : ℕ) [NeZero n] :
    Nat.card (dicyclicReduction n).ker = 2 := by
  have h := Subgroup.card_ker_mul_card_of_surjective (dicyclicReduction_surjective n)
  rw [Nat.card_eq_fintype_card (α := DihedralGroup n), DihedralGroup.card,
    Nat.card_eq_fintype_card (α := QuaternionGroup n), QuaternionGroup.card,
    show 4 * n = 2 * (2 * n) by omega] at h
  exact Nat.eq_of_mul_eq_mul_right (by have := NeZero.ne n; omega) h

private theorem dihedralReduction_card (n : ℕ) [NeZero n] :
    Nat.card (dihedralReduction n).ker = 2 := by
  have h := Subgroup.card_ker_mul_card_of_surjective (dihedralReduction_surjective n)
  rw [DihedralGroup.nat_card, DihedralGroup.nat_card] at h
  exact Nat.eq_of_mul_eq_mul_right (by have := NeZero.ne n; omega) h

private theorem comparisonCount_modEq_two (π : G →* H) (hπ : Function.Surjective π)
    (hc : π.ker ≤ Subgroup.center G) (hcard : Nat.card π.ker = 2)
    (m : ℕ) (R : ℕ → ℕ → Prop) (scale : ∀ a b, R (2 * a) (2 * b) ↔ R a b) :
    (comparisonClass G m R).card ≡
      (if 2 ∣ m then (comparisonClass H (m / 2) R).card else 0) [MOD 2] :=
  comparisonCount_modEq π hπ hc Nat.prime_two hcard m R scale

private theorem modEq_two_power_step {a b : ℕ} (f : ℕ → ℕ) (r m : ℕ)
    (first : a ≡ (if 2 ∣ m then b else 0) [MOD 2])
    (rest : b ≡ (if 2 ^ r ∣ m / 2 then f ((m / 2) / 2 ^ r) else 0) [MOD 2]) :
    a ≡ (if 2 ^ (r + 1) ∣ m then f (m / 2 ^ (r + 1)) else 0) [MOD 2] := by
  by_cases hd : 2 ∣ m
  · rw [ite_eq_left hd] at first
    have dvd_iff : 2 ^ r ∣ m / 2 ↔ 2 ^ (r + 1) ∣ m := by
      rw [Nat.dvd_div_iff_mul_dvd hd, pow_succ, mul_comm 2]
    have heq : (m / 2) / 2 ^ r = m / 2 ^ (r + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm 2]
    exact first.trans (by simpa only [dvd_iff, heq] using rest)
  · have hn : ¬ 2 ^ (r + 1) ∣ m := fun h => hd ((dvd_mul_left 2 (2 ^ r)).trans (pow_succ 2 r ▸ h))
    simpa only [ite_eq_right hd, ite_eq_right hn] using first

private theorem dihedralClass_congr {n k : ℕ} [NeZero n] [NeZero k]
    (heq : n = k) (m : ℕ) (R : ℕ → ℕ → Prop) :
    (comparisonClass (DihedralGroup n) m R).card =
      (comparisonClass (DihedralGroup k) m R).card := by
  subst k
  rfl

private theorem dihedral_comparisonCount_modEq (q : ℕ) [NeZero q]
    (r m : ℕ) (R : ℕ → ℕ → Prop) (scale : ∀ a b, R (2 * a) (2 * b) ↔ R a b) :
    (comparisonClass (DihedralGroup (2 ^ r * q)) m R).card ≡
      (if 2 ^ r ∣ m then (comparisonClass (DihedralGroup q) (m / 2 ^ r) R).card else 0) [MOD 2] := by
  induction r generalizing m with
  | zero =>
    rw [dihedralClass_congr (show 2 ^ 0 * q = q by simp) m R]
    simp [Nat.ModEq.refl]
  | succ r ih =>
    have heq : 2 ^ (r + 1) * q = 2 * (2 ^ r * q) := by rw [pow_succ', mul_assoc]
    rw [dihedralClass_congr heq m R]
    exact modEq_two_power_step (fun k => (comparisonClass (DihedralGroup q) k R).card) r m
      (comparisonCount_modEq_two (dihedralReduction (2 ^ r * q))
        (dihedralReduction_surjective _) (dihedralReduction_central _)
        (dihedralReduction_card _) m R scale)
      (ih (m / 2))

/-- The three dicyclic residues are given by reduction to the dihedral group on the odd part. -/
theorem dicyclic_comparison_counts (q r m : ℕ) (hq : Odd q) :
    letI : NeZero q := ⟨by rw [Nat.odd_iff] at hq; omega⟩
    (sumDominantCount (QuaternionGroup (2 ^ r * q)) m ≡
      (if 2 ^ (r + 1) ∣ m then sumDominantCount (DihedralGroup q) (m / 2 ^ (r + 1))
        else 0) [MOD 2]) ∧
    (differenceDominantCount (QuaternionGroup (2 ^ r * q)) m ≡
      (if 2 ^ (r + 1) ∣ m then differenceDominantCount (DihedralGroup q) (m / 2 ^ (r + 1))
        else 0) [MOD 2]) ∧
    (balancedCount (QuaternionGroup (2 ^ r * q)) m ≡
      (if 2 ^ (r + 1) ∣ m then balancedCount (DihedralGroup q) (m / 2 ^ (r + 1))
        else 0) [MOD 2]) := by
  have : NeZero q := ⟨by rw [Nat.odd_iff] at hq; omega⟩
  have h (R : ℕ → ℕ → Prop) (scale : ∀ a b, R (2 * a) (2 * b) ↔ R a b) :=
    modEq_two_power_step (fun k => (comparisonClass (DihedralGroup q) k R).card) r m
      (comparisonCount_modEq_two (dicyclicReduction (2 ^ r * q))
        (dicyclicReduction_surjective _) (dicyclicReduction_central _)
        (dicyclicReduction_card _) m R scale)
      (dihedral_comparisonCount_modEq q r (m / 2) R scale)
  simpa only [comparisonClass_card_gt, comparisonClass_card_lt, comparisonClass_card_eq] using
    And.intro (h (fun a b => b < a) (fun _ _ => Nat.mul_lt_mul_left (by decide)))
      (And.intro (h (· < ·) (fun _ _ => Nat.mul_lt_mul_left (by decide)))
        (h (· = ·) (fun _ _ => mul_left_cancel_iff_of_pos (by decide))))

end D5.S3.FiniteGroups.SubsetProducts.CentralQuotientComparisonCounts
