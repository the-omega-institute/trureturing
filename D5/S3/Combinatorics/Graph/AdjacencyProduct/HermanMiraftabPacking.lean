/- GID: D5/S3/Combinatorics/Graph/AdjacencyProduct/HermanMiraftabPacking
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/AdjacencyProduct/HermanMiraftabPacking
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Sharp bounds for prescribed-size subset products in finite groups. -/

module

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.ULift
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The arbitrary-subset display of Herman and Miraftab, arXiv:2512.17110v1,
Section 5, Open Problem 6, and the variant with each size bounded by the group order.
The packing construction uses the classical covering argument with right translates.
Section 2 assumes inverse-closed factors, a separate reading of the problem. -/

set_option autoImplicit false

open scoped Pointwise

namespace D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking

universe u

section

variable {G : Type*} [Group G]

/-- Inverse products from diagonal pairs contribute at most one element. -/
private theorem card_inv_mul_self_le [DecidableEq G] (A : Finset G) :
    (A⁻¹ * A).card ≤ A.card * (A.card - 1) + 1 := by
  let f : G × G → G := fun p => p.1⁻¹ * p.2
  have hsub : A⁻¹ * A ⊆ insert 1 (A.offDiag.image f) := by
    intro g hg
    obtain ⟨u', hu', v, hv, rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_inv.mp hu'
    by_cases huv : u = v
    · subst v
      simp
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩)
  calc
    (A⁻¹ * A).card ≤ (insert 1 (A.offDiag.image f)).card := Finset.card_le_card hsub
    _ ≤ (A.offDiag.image f).card + 1 := Finset.card_insert_le _ _
    _ ≤ A.offDiag.card + 1 := Nat.add_le_add_right Finset.card_image_le _
    _ = A.card * (A.card - 1) + 1 := by rw [Finset.offDiag_card, Nat.mul_sub_one]

variable [Fintype G]

/-- Every nonempty finite subset admits disjoint right translates whose number
times `A.card * (A.card - 1) + 1` is at least the group order. -/
private theorem exists_right_packing (A : Finset G) (hA : A.Nonempty) :
    ∃ B : Finset G, Set.InjOn (fun p : G × G => p.1 * p.2)
      ((↑A : Set G) ×ˢ (↑B : Set G)) ∧
      Fintype.card G ≤ (A.card * (A.card - 1) + 1) * B.card := by
  classical
  let translate : G → Finset G := fun b => A.image (· * b)
  let C := (Finset.univ : Finset G).powerset.filter
    (fun B : Finset G => (↑B : Set G).PairwiseDisjoint translate)
  have hC : C.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨B, hBmax⟩ := C.exists_maximal hC
  have hB : (↑B : Set G).PairwiseDisjoint translate := (Finset.mem_filter.mp hBmax.1).2
  have hcover : (Finset.univ : Finset G) ⊆ (A⁻¹ * A) * B := by
    intro x _
    by_contra hx
    have hxB : x ∉ B := by
      intro hxB
      obtain ⟨a, ha⟩ := hA
      have hone : (1 : G) ∈ A⁻¹ * A := by
        simpa using Finset.mul_mem_mul (Finset.inv_mem_inv ha) ha
      exact hx (by simpa using Finset.mul_mem_mul hone hxB)
    have hdisj : ∀ b ∈ B, Disjoint (translate x) (translate b) := by
      intro b hb
      refine Finset.disjoint_left.mpr ?_
      intro z hzx hzb
      obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hzx
      obtain ⟨v, hv, hvb⟩ := Finset.mem_image.mp hzb
      have hcollision : u * x = v * b := hux.trans hvb.symm
      have hxeq : (u⁻¹ * v) * b = x := by
        rw [mul_assoc, ← hcollision, inv_mul_cancel_left]
      exact hx (Finset.mem_mul.mpr ⟨_, Finset.mul_mem_mul (Finset.inv_mem_inv hu) hv, b, hb, hxeq⟩)
    have hinsert : insert x B ∈ C := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by
        rw [Finset.coe_insert]
        exact hB.insert_of_notMem hxB hdisj⟩
    exact hBmax.not_gt hinsert (Finset.ssubset_insert hxB)
  refine ⟨B, ?_, ?_⟩
  · intro ⟨u, x⟩ hp ⟨v, y⟩ hq hmul
    change u * x = v * y at hmul
    by_cases hxy : x = y
    · subst y
      exact Prod.ext (mul_right_cancel hmul) rfl
    · exact ((Finset.disjoint_left.mp (hB hp.2 hq.2 hxy))
        (Finset.mem_image.mpr ⟨u, hp.1, rfl⟩)
        (Finset.mem_image.mpr ⟨v, hq.1, hmul.symm⟩)).elim
  · calc
      Fintype.card G = (Finset.univ : Finset G).card := Finset.card_univ.symm
      _ ≤ ((A⁻¹ * A) * B).card := Finset.card_le_card hcover
      _ ≤ (A⁻¹ * A).card * B.card := Finset.card_mul_le
      _ ≤ (A.card * (A.card - 1) + 1) * B.card :=
        Nat.mul_le_mul_right _ (card_inv_mul_self_le A)

/-- A strict bound against `b - 1` permits a right packing of exactly `b`
translates of the prescribed set `A`. -/
private theorem exists_right_packing_card (A : Finset G) (hA : A.Nonempty) (b : ℕ)
    (h : (b - 1) * (A.card * (A.card - 1) + 1) < Fintype.card G) :
    ∃ B : Finset G, B.card = b ∧ Set.InjOn (fun p : G × G => p.1 * p.2)
      ((↑A : Set G) ×ˢ (↑B : Set G)) := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_right_packing A hA
  have hb : b ≤ C.card := by
    by_contra! hlt
    have hle : C.card ≤ b - 1 := by omega
    exact h.not_ge (hbound.trans (by
      rw [Nat.mul_comm (b - 1)]
      exact Nat.mul_le_mul_left _ hle))
  obtain ⟨B, hBC, hB⟩ := Finset.exists_subset_card_eq hb
  refine ⟨B, hB, hC.mono ?_⟩
  exact Set.prod_mono le_rfl (Finset.coe_subset.mpr hBC)

end

/-- The integer estimate used to compare the packing threshold with the size cutoff. -/
private theorem uniformIntegerBound {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    16 * (b - 1) * (a ^ 2 - a + 1) ≤ 3 * a ^ 2 * b ^ 2 := by
  by_cases hb : 4 ≤ b
  · have hsub : a ^ 2 - a + a = a ^ 2 :=
      Nat.sub_add_cancel (by simpa [pow_two] using Nat.le_mul_self a)
    have ha' : a ^ 2 - a + 1 ≤ a ^ 2 := by omega
    have hb' : 16 * (b - 1) ≤ 3 * b ^ 2 := by
      have hbInt : (4 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
      have h : 16 * ((b : ℤ) - 1) ≤ 3 * (b : ℤ) ^ 2 := by
        nlinarith [sq_nonneg ((b : ℤ) - 4)]
      have hcast : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 :=
        Nat.cast_sub (by omega)
      rw [← hcast] at h
      exact_mod_cast h
    calc
      _ ≤ (16 * (b - 1)) * a ^ 2 := Nat.mul_le_mul_left _ ha'
      _ ≤ (3 * b ^ 2) * a ^ 2 := Nat.mul_le_mul_right _ hb'
      _ = 3 * a ^ 2 * b ^ 2 := by ring
  · have h : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 3) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Below 2, rounding the product to a natural number gives the necessary size bound. -/
private theorem productLeOrderOfLtTwo {a b n : ℕ} {c : ℝ}
    (hc : c < 2) (hsize : (a : ℝ) * b ≤ c * Real.sqrt (n : ℝ)) :
    a * b ≤ n := by
  by_cases hn : n = 0
  · subst n
    have h : ((a * b : ℕ) : ℝ) ≤ 0 := by simpa using hsize
    exact_mod_cast h
  · have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by positivity)
    have htwo : 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
      nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 1), Real.sq_sqrt (x := (n : ℝ)) (by positivity)]
    have hlt : (a : ℝ) * b < (n : ℝ) + 1 :=
      hsize.trans_lt ((mul_lt_mul_of_pos_right hc hs).trans_le htwo)
    have hnat : a * b < n + 1 := by exact_mod_cast hlt
    omega

/-- Below the square-root cutoff, the squared size bound is strict. -/
private theorem scaledOrderGtOfLtFourDivSqrtThree {a b n : ℕ} {c : ℝ}
    (hn : 0 < n) (hc : c < 4 / Real.sqrt 3)
    (hsize : (a : ℝ) * b ≤ c * Real.sqrt (n : ℝ)) :
    3 * a ^ 2 * b ^ 2 < 16 * n := by
  have ht : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hlt : (a : ℝ) * b < (4 / Real.sqrt 3) * Real.sqrt (n : ℝ) :=
    hsize.trans_lt (mul_lt_mul_of_pos_right hc hs)
  rw [div_mul_eq_mul_div] at hlt
  have hmul := (lt_div_iff₀ ht).mp hlt
  have hsq : ((a : ℝ) * b * Real.sqrt 3) ^ 2 < (4 * Real.sqrt (n : ℝ)) ^ 2 := by
    simpa only [pow_two] using mul_self_lt_mul_self (by positivity) hmul
  simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
    Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity)] at hsq
  have hreal : (3 : ℝ) * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 < 16 * (n : ℝ) := by
    convert hsq using 1 <;> ring
  exact_mod_cast hreal

/-- Multiplication restricted to the Cartesian product of the two finsets. -/
private def MulInjective {G : Type u} [Group G] (A B : Finset G) : Prop :=
  Function.Injective (fun p : ↥A × ↥B => (p.1 : G) * (p.2 : G))

/-- There are two finsets with the specified cardinalities and injective multiplication. -/
private def HasInjectiveProduct (G : Type u) [Group G] (a b : ℕ) : Prop :=
  ∃ A B : Finset G, A.card = a ∧ B.card = b ∧ MulInjective A B

/-- Injectivity on the product of the finset subtypes agrees with set-restricted injectivity. -/
private theorem mulInjective_iff_injOn {G : Type u} [Group G] (A B : Finset G) :
    MulInjective A B ↔
      Set.InjOn (fun p : G × G => p.1 * p.2) ((A : Set G) ×ˢ (B : Set G)) := by
  constructor
  · intro h p hp q hq hpq
    let p' : ↥A × ↥B := (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
    let q' : ↥A × ↥B := (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
    have heq : p' = q' := h hpq
    exact congrArg (fun r : ↥A × ↥B => ((r.1 : G), (r.2 : G))) heq
  · intro h p q hpq
    have heq : ((p.1 : G), (p.2 : G)) = ((q.1 : G), (q.2 : G)) :=
      h ⟨p.1.property, p.2.property⟩ ⟨q.1.property, q.2.property⟩ hpq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst heq))
      (Subtype.ext (congrArg Prod.snd heq))

private theorem HasInjectiveProduct.swap {G : Type u} [Group G] {a b : ℕ}
    (h : HasInjectiveProduct G a b) : HasInjectiveProduct G b a := by
  obtain ⟨A, B, hA, hB, hmul⟩ := h
  let invert := (Equiv.inv G).toEmbedding
  let e : ↥A × ↥B ≃ ↥(B.map invert) × ↥(A.map invert) :=
    (Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Finset.equivMap invert B) (Finset.equivMap invert A))
  refine ⟨B.map invert, A.map invert, by simpa using hB, by simpa using hA, ?_⟩
  intro p q hpq
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  apply congrArg e
  apply hmul
  change (p.2 : G)⁻¹ * (p.1 : G)⁻¹ = (q.2 : G)⁻¹ * (q.1 : G)⁻¹ at hpq
  simpa only [mul_inv_rev, inv_inv] using congrArg (fun g : G => g⁻¹) hpq

private theorem HasInjectiveProduct.product_le_card {G : Type u} [Group G] [Fintype G]
    {a b : ℕ} (h : HasInjectiveProduct G a b) : a * b ≤ Fintype.card G := by
  obtain ⟨A, B, hA, hB, hmul⟩ := h
  have hcard := Fintype.card_le_of_injective _ hmul
  simpa only [Fintype.card_prod, Fintype.card_coe, hA, hB] using hcard

private theorem singletonLeft {G : Type u} [Group G] [Fintype G]
    {b : ℕ} (hb : b ≤ Fintype.card G) : HasInjectiveProduct G 1 b := by
  classical
  obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset G))
    (by simpa using hb)
  refine ⟨{1}, B, Finset.card_singleton _, hB, ?_⟩
  intro p q hpq
  have hp : (p.1 : G) = 1 := Finset.mem_singleton.mp p.1.property
  have hq : (q.1 : G) = 1 := Finset.mem_singleton.mp q.1.property
  change (p.1 : G) * (p.2 : G) = (q.1 : G) * (q.2 : G) at hpq
  rw [hp, hq, one_mul, one_mul] at hpq
  exact Prod.ext (Subtype.ext (hp.trans hq.symm)) (Subtype.ext hpq)

private theorem productOfSortedSizes {G : Type u} [Group G] [Fintype G]
    {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Fintype.card G) (hstrict : 3 * a ^ 2 * b ^ 2 < 16 * Fintype.card G) :
    HasInjectiveProduct G a b := by
  by_cases hone : a = 1
  · subst a
    exact singletonLeft hb
  · classical
    have hpack : (b - 1) * (a * (a - 1) + 1) < Fintype.card G := by
      have h := (uniformIntegerBound (show 2 ≤ a by omega) hab).trans_lt hstrict
      rw [show a ^ 2 - a + 1 = a * (a - 1) + 1 by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, pow_two], Nat.mul_assoc 16] at h
      exact lt_of_not_ge fun hle => (not_lt_of_ge (Nat.mul_le_mul_left 16 hle)) h
    obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset G))
      (by simpa using hab.trans hb)
    have hAne : A.Nonempty := Finset.card_pos.mp (hA.symm ▸ ha)
    obtain ⟨B, hB, hmul⟩ := exists_right_packing_card A hAne b
      (by simpa only [hA] using hpack)
    exact ⟨A, B, hA, hB, (mulInjective_iff_injOn A B).mpr hmul⟩

/-- The sufficient range when the two sizes are individually bounded by the group order. -/
private theorem productOfBoundedSizes {G : Type u} [Group G] [Fintype G]
    {a b : ℕ} {c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haOrder : a ≤ Fintype.card G) (hbOrder : b ≤ Fintype.card G)
    (hc : c < 4 / Real.sqrt 3)
    (hsize : (a : ℝ) * b ≤ c * Real.sqrt (Fintype.card G : ℝ)) :
    HasInjectiveProduct G a b := by
  have hstrict := scaledOrderGtOfLtFourDivSqrtThree (Fintype.card_pos (α := G)) hc hsize
  rcases le_total a b with hab | hba
  · exact productOfSortedSizes ha hab hbOrder hstrict
  · apply HasInjectiveProduct.swap
    exact productOfSortedSizes hb hba haOrder
      (by simpa only [mul_right_comm 3] using hstrict)

private theorem two_lt_cutoff : (2 : ℝ) < 4 / Real.sqrt 3 := by
  have hs : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact (lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 (by linarith)

/-- The sufficient range for arbitrary positive requested sizes. -/
private theorem productOfPositiveSizes {G : Type u} [Group G] [Fintype G]
    {a b : ℕ} {c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c < 2)
    (hsize : (a : ℝ) * b ≤ c * Real.sqrt (Fintype.card G : ℝ)) :
    HasInjectiveProduct G a b := by
  have hab := productLeOrderOfLtTwo hc hsize
  have haProd : a ≤ a * b := by simpa using Nat.mul_le_mul_left a hb
  have hbProd : b ≤ a * b := by simpa using Nat.mul_le_mul_right b ha
  have haOrder := haProd.trans hab
  have hbOrder := hbProd.trans hab
  exact productOfBoundedSizes ha hb haOrder hbOrder (hc.trans two_lt_cutoff) hsize

/-- The trivial group at requested sizes 1 and 2 excludes every constant at least 2. -/
private theorem orderOneObstruction {c : ℝ} (hc : 2 ≤ c) :
    (1 : ℝ) * 2 ≤ c * Real.sqrt (Fintype.card (ULift.{u} (Multiplicative (ZMod 1))) : ℝ) ∧
    ¬ HasInjectiveProduct (ULift.{u} (Multiplicative (ZMod 1))) 1 2 := by
  have hcard : Fintype.card (ULift.{u} (Multiplicative (ZMod 1))) = 1 := by
    rw [Fintype.card_ulift, Fintype.card_multiplicative, ZMod.card]
  refine ⟨by simpa [hcard] using hc, ?_⟩
  intro h
  have hle := h.product_le_card
  rw [hcard] at hle
  omega

/-- The cyclic group of order three at sizes 2 and 2 excludes the bounded-size endpoint. -/
private theorem cyclicThreeObstruction {c : ℝ} (hc : 4 / Real.sqrt 3 ≤ c) :
    2 ≤ Fintype.card (ULift.{u} (Multiplicative (ZMod 3))) ∧
    (2 : ℝ) * 2 ≤ c * Real.sqrt (Fintype.card (ULift.{u} (Multiplicative (ZMod 3))) : ℝ) ∧
    ¬ HasInjectiveProduct (ULift.{u} (Multiplicative (ZMod 3))) 2 2 := by
  have hcard : Fintype.card (ULift.{u} (Multiplicative (ZMod 3))) = 3 := by
    rw [Fintype.card_ulift, Fintype.card_multiplicative, ZMod.card]
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsize := (div_le_iff₀ hs).mp hc
  refine ⟨by rw [hcard]; decide, ?_, ?_⟩
  · simpa [hcard, show (2 : ℝ) * 2 = 4 by norm_num] using hsize
  · intro h
    have hle := h.product_le_card
    rw [hcard] at hle
    omega

/-- The representation fibers of multiplication have size at most one exactly when
multiplication is injective on the Cartesian product. -/
private theorem atMostOneRepresentation_iff_injOn {G : Type u} [Group G] [Finite G]
    (S T : Set G) :
    (∀ z : G, {p : G × G | p ∈ S ×ˢ T ∧ p.1 * p.2 = z}.ncard ≤ 1) ↔
      Set.InjOn (fun p : G × G => p.1 * p.2) (S ×ˢ T) := by
  constructor
  · intro h p hp q hq hpq
    exact (Set.ncard_le_one (Set.toFinite _)).mp (h (q.1 * q.2))
      p ⟨hp, hpq⟩ q ⟨hq, rfl⟩
  · intro h z
    apply (Set.ncard_le_one (Set.toFinite _)).mpr
    intro p hp q hq
    exact h hp.1 hq.1 (hp.2.trans hq.2.symm)

/-- Finset witnesses and arbitrary subset witnesses express the same cardinality and
representation conditions in a finite group. -/
private theorem hasInjectiveProduct_iff {G : Type u} [Group G] [Finite G] (a b : ℕ) :
    HasInjectiveProduct G a b ↔
      ∃ S T : Set G, S.ncard = a ∧ T.ncard = b ∧
        ∀ z : G, {p : G × G | p ∈ S ×ˢ T ∧ p.1 * p.2 = z}.ncard ≤ 1 := by
  constructor
  · rintro ⟨A, B, hA, hB, hmul⟩
    refine ⟨(A : Set G), (B : Set G), ?_, ?_, ?_⟩
    · simpa only [Set.ncard_coe_finset] using hA
    · simpa only [Set.ncard_coe_finset] using hB
    · exact (atMostOneRepresentation_iff_injOn _ _).mpr
        ((mulInjective_iff_injOn A B).mp hmul)
  · rintro ⟨S, T, hS, hT, hfiber⟩
    let A := S.toFinite.toFinset
    let B := T.toFinite.toFinset
    refine ⟨A, B, ?_, ?_, (mulInjective_iff_injOn A B).mpr ?_⟩
    · exact (Set.ncard_eq_toFinset_card S S.toFinite).symm.trans hS
    · exact (Set.ncard_eq_toFinset_card T T.toFinite).symm.trans hT
    · rw [show (A : Set G) = S from S.toFinite.coe_toFinset,
        show (B : Set G) = T from T.toFinite.coe_toFinset]
      exact (atMostOneRepresentation_iff_injOn S T).mp hfiber

/-- The admissible positive constants in the displayed arbitrary-subset statement. -/
public theorem admissible_iff (c : ℝ) :
    (0 < c ∧
      ∀ (G : Type u) [Group G] [Finite G] (a b : ℕ), 0 < a → 0 < b →
        (a : ℝ) * b ≤ c * Real.sqrt (Nat.card G : ℝ) →
        ∃ S T : Set G, S.ncard = a ∧ T.ncard = b ∧
          ∀ z : G, {p : G × G | p ∈ S ×ˢ T ∧ p.1 * p.2 = z}.ncard ≤ 1) ↔
      0 < c ∧ c < 2 := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, lt_of_not_ge ?_⟩
    intro htwo
    obtain ⟨hsize, hfail⟩ := orderOneObstruction.{u} htwo
    exact hfail ((hasInjectiveProduct_iff 1 2).mpr
      (h (ULift.{u} (Multiplicative (ZMod 1))) 1 2 (by decide) (by decide)
        (by simpa only [Nat.card_eq_fintype_card, Nat.cast_one, Nat.cast_ofNat] using hsize)))
  · rintro ⟨hc, htwo⟩
    refine ⟨hc, ?_⟩
    intro G _ _ a b ha hb hsize
    let _ := Fintype.ofFinite G
    exact (hasInjectiveProduct_iff a b).mp
      (productOfPositiveSizes ha hb htwo (by simpa only [Nat.card_eq_fintype_card] using hsize))

/-- The admissible positive constants with both requested sizes bounded by the group order. -/
public theorem admissibleBounded_iff (c : ℝ) :
    (0 < c ∧
      ∀ (G : Type u) [Group G] [Finite G] (a b : ℕ), 0 < a → 0 < b →
        a ≤ Nat.card G → b ≤ Nat.card G →
        (a : ℝ) * b ≤ c * Real.sqrt (Nat.card G : ℝ) →
        ∃ S T : Set G, S.ncard = a ∧ T.ncard = b ∧
          ∀ z : G, {p : G × G | p ∈ S ×ˢ T ∧ p.1 * p.2 = z}.ncard ≤ 1) ↔
      0 < c ∧ c < 4 / Real.sqrt 3 := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, lt_of_not_ge ?_⟩
    intro hcutoff
    obtain ⟨hbound, hsize, hfail⟩ := cyclicThreeObstruction.{u} hcutoff
    have hbound' : 2 ≤ Nat.card (ULift.{u} (Multiplicative (ZMod 3))) := by
      simpa only [Nat.card_eq_fintype_card] using hbound
    exact hfail ((hasInjectiveProduct_iff 2 2).mpr
      (h (ULift.{u} (Multiplicative (ZMod 3))) 2 2 (by decide) (by decide) hbound' hbound'
        (by simpa only [Nat.card_eq_fintype_card, Nat.cast_one, Nat.cast_ofNat] using hsize)))
  · rintro ⟨hc, hcutoff⟩
    refine ⟨hc, ?_⟩
    intro G _ _ a b ha hb haOrder hbOrder hsize
    let _ := Fintype.ofFinite G
    exact (hasInjectiveProduct_iff a b).mp
      (productOfBoundedSizes ha hb
        (by simpa only [Nat.card_eq_fintype_card] using haOrder)
        (by simpa only [Nat.card_eq_fintype_card] using hbOrder)
        hcutoff (by simpa only [Nat.card_eq_fintype_card] using hsize))

end D5.S3.Combinatorics.Graph.AdjacencyProduct.HermanMiraftabPacking
