/- GID: D5/S3/Arith/ResidueRings/BasePowerValuationEscape
   generality: G
   mirror-B: D5/B/S3/Arith/ResidueRings/BasePowerValuationEscape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nested divisibility cuts split exactly one low-digit fiber at each depth. -/

import D5.S3.Arith.ResidueRings.DivisibilityEscape

/-! At the first differing power, one state is in the exact depth layer and
the other is in the next multiple set. Both orders contribute to capture. -/

set_option autoImplicit false
noncomputable section

namespace D5.S3.Arith.ResidueRings.BasePowerValuationEscape

open D5.S3.Arith.ResidueRings.DivisibilityEscape (arena)
open D5.S3.ConceptDynamics.InformationEscape
open D5.S3.ConceptDynamics.CIRPT
open Finset

/-- The j-th cut tests divisibility by the next power above exponent j. -/
abbrev valuationTower (b k : ℕ) [NeZero b] : Catalog.{0, 0, 0} (arena (b ^ k)) :=
  ⟨Fin k, inferInstance, inferInstance, fun j =>
    ⟨⟨Unit, inferInstance, inferInstance, fun _ =>
      ⟨.cut, cutKernel fun x => decide (b ^ (j.val + 1) ∣ x.val)⟩⟩,
      ∀ x : ZMod (b ^ k), (x.val : ZMod (b ^ (j.val + 1))) = 0 ↔ b ^ (j.val + 1) ∣ x.val,
      fun _ => ZMod.natCast_eq_zero_iff _ _⟩⟩

/-- False retains the low digits. True retains all tower bits as one readout. -/
abbrev carryMixed (b k r : ℕ) [NeZero b] : Catalog.{0, 0, 0} (arena (b ^ k)) :=
  ⟨Bool, inferInstance, inferInstance, fun
    | false => ⟨⟨Unit, inferInstance, inferInstance, fun _ =>
        ⟨.cut, cutKernel fun x => (x.val : ZMod (b ^ r))⟩⟩,
        ∀ x : ZMod (b ^ k), (x.val : ZMod (b ^ r)).val = x.val % b ^ r,
        fun _ => ZMod.val_natCast _ _⟩
    | true => ⟨⟨Unit, inferInstance, inferInstance, fun _ =>
        ⟨.cut, cutKernel fun x (j : Fin k) => decide (b ^ (j.val + 1) ∣ x.val)⟩⟩,
        ∀ (x : ZMod (b ^ k)) (j : Fin k),
          (x.val : ZMod (b ^ (j.val + 1))) = 0 ↔ b ^ (j.val + 1) ∣ x.val,
        fun _ _ => ZMod.natCast_eq_zero_iff _ _⟩⟩

variable {b k r j : ℕ} [NeZero b]

private theorem largeModulus (hr : k ≤ r) (x y : ZMod (b ^ k))
    (e : x.val ≡ y.val [MOD b ^ r]) : x = y := by
  have le := Nat.pow_le_pow_right (NeZero.pos b) hr
  apply ZMod.val_injective
  exact (Nat.mod_eq_of_lt (x.val_lt.trans_le le)).symm.trans
    (Eq.trans e (Nat.mod_eq_of_lt (y.val_lt.trans_le le)))

private theorem residueSize (b r : ℕ) [NeZero b] (x : ZMod (b ^ k)) :
    (univ.filter fun y : ZMod (b ^ k) => x.val ≡ y.val [MOD b ^ r]).card =
      b ^ (k - r) := by
  rcases le_total r k with hr | hr
  case inr =>
    rw [Nat.sub_eq_zero_of_le hr, pow_zero]
    apply card_eq_one.mpr
    refine ⟨x, ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => (largeModulus hr x y h).symm, by rintro rfl; exact Nat.ModEq.refl _⟩
  let q := b ^ r
  have hq : 0 < q := NeZero.pos _
  have hs := Nat.mod_lt x.val hq
  have eq : b ^ k = q * b ^ (k - r) := by rw [← pow_add, Nat.add_sub_of_le hr]
  rw [← card_range (b ^ (k - r))]
  symm
  let f (i : ℕ) := x.val % q + q * i
  have val (i) (hi : i ∈ range (b ^ (k - r))) : (f i : ZMod (b ^ k)).val = f i := by
    apply ZMod.val_natCast_of_lt
    have hh := Nat.mul_le_mul_left q (mem_range.mp hi)
    rw [Nat.mul_succ, ← eq] at hh
    unfold f
    omega
  apply card_bij (fun i _ => (f i : ZMod (b ^ k)))
  · intro i hi
    rw [mem_filter, val i hi]
    exact ⟨mem_univ _, show x.val % q = f i % q by simp [f]⟩
  · intro i hi l hl e
    have h := congrArg ZMod.val e
    rw [val i hi, val l hl] at h
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)
  · intro y hy
    have h : x.val % q = y.val % q := (mem_filter.mp hy).2
    refine ⟨y.val / q, mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr ?_), ?_⟩
    · rw [mul_comm, ← eq]
      exact y.val_lt
    · unfold f
      rw [h, Nat.mod_add_div, ZMod.natCast_zmod_val]

private theorem multipleSize (b k j : ℕ) [NeZero b] :
    (univ.filter fun x : ZMod (b ^ k) => b ^ j ∣ x.val).card = b ^ (k - j) := by
  simpa only [ZMod.val_zero, Nat.modEq_zero_iff_dvd, Nat.ModEq.comm (a := 0)]
    using residueSize b j (0 : ZMod (b ^ k))

private theorem layerSize (b : ℕ) [NeZero b] (hj : j < k) :
    (univ.filter fun x : ZMod (b ^ k) =>
      b ^ j ∣ x.val ∧ ¬ b ^ (j + 1) ∣ x.val).card = (b - 1) * b ^ (k - 1 - j) := by
  let S := univ.filter fun x : ZMod (b ^ k) => b ^ j ∣ x.val
  have h := card_filter_add_card_filter_not (s := S) (fun x => b ^ (j + 1) ∣ x.val)
  have sub (x : ZMod (b ^ k)) (hx : b ^ (j + 1) ∣ x.val) : b ^ j ∣ x.val :=
    (pow_dvd_pow b (Nat.le_succ j)).trans hx
  unfold S at h
  simp only [filter_filter, and_iff_right_of_imp (sub _), multipleSize] at h
  rw [Nat.mul_sub_right_distrib, one_mul, ← pow_succ',
    show k - 1 - j + 1 = k - j by omega, show k - 1 - j = k - (j + 1) by omega]
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact h)

private def same (b j x y : ℕ) : Prop := ∀ i ≤ j, b ^ i ∣ x ↔ b ^ i ∣ y

omit [NeZero b] in
private theorem initial {x y : ℕ} (h : x ≡ y [MOD b ^ r]) : same b r x y :=
  fun _ hi => h.dvd_iff (pow_dvd_pow b hi)

private def surviving (b k r j : ℕ) [NeZero b] : Finset (ZMod (b ^ k) × ZMod (b ^ k)) := by
  classical
  exact univ.filter fun z => z.1 ≠ z.2 ∧ z.1.val ≡ z.2.val [MOD b ^ r] ∧
    same b j z.1.val z.2.val

private theorem memSurviving (x y : ZMod (b ^ k)) :
    (x, y) ∈ surviving b k r j ↔ x ≠ y ∧ x.val ≡ y.val [MOD b ^ r] ∧
      same b j x.val y.val := by simp [surviving]

private theorem startSize (b k r : ℕ) [NeZero b] :
    (surviving b k r r).card = b ^ k * (b ^ (k - r) - 1) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  have row (x : ZMod (b ^ k)) :
      ((surviving b k r r).filter fun z => z.1 = x).card = b ^ (k - r) - 1 := by
    rw [← residueSize b r x, ← card_erase_of_mem (mem_filter.mpr
      ⟨mem_univ x, Nat.ModEq.refl x.val⟩)]
    symm
    apply card_bij (fun y _ => (x, y))
    · intro y hy
      obtain ⟨ne, h⟩ := mem_erase.mp hy
      have e := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨(memSurviving x y).mpr ⟨Ne.symm ne, e, initial e⟩, rfl⟩
    · exact fun _ _ _ _ h => (Prod.mk.inj h).2
    · rintro ⟨a, y⟩ h
      obtain ⟨hh, rfl⟩ := mem_filter.mp h
      obtain ⟨ne, e, _⟩ := (memSurviving a y).mp hh
      exact ⟨y, mem_erase.mpr ⟨Ne.symm ne, mem_filter.mpr ⟨mem_univ _, e⟩⟩, rfl⟩
  simp only [row, sum_const, card_univ, ZMod.card, smul_eq_mul]

/-- The new cut removes the two orientations of one rectangle. -/
private theorem splitCount (b : ℕ) [NeZero b] (hr : r ≤ j) (hj : j < k) :
    (surviving b k r j).card = (surviving b k r (j + 1)).card +
      2 * (b - 1) * (b ^ (k - (j + 1))) ^ 2 := by
  let A := univ.filter fun x : ZMod (b ^ k) => b ^ (j + 1) ∣ x.val
  let L := univ.filter fun x : ZMod (b ^ k) =>
    b ^ j ∣ x.val ∧ ¬ b ^ (j + 1) ∣ x.val
  let P := surviving b k r j
  let Q := surviving b k r (j + 1)
  have ma (x : ZMod (b ^ k)) : x ∈ A ↔ b ^ (j + 1) ∣ x.val := by simp [A]
  have ml (x : ZMod (b ^ k)) : x ∈ L ↔ b ^ j ∣ x.val ∧ ¬ b ^ (j + 1) ∣ x.val := by
    simp [L]
  have prev {x : ZMod (b ^ k)} (hx : x ∈ A) : b ^ j ∣ x.val :=
    (pow_dvd_pow b (Nat.le_succ j)).trans ((ma x).mp hx)
  have diff {x y : ZMod (b ^ k)} (hx : x ∈ A) (hy : y ∈ L) : x ≠ y :=
    fun e => ((ml y).mp hy).2 ((ma y).mp (e ▸ hx))
  have keep {x y : ZMod (b ^ k)} (ne : x ≠ y) (hx : b ^ j ∣ x.val) (hy : b ^ j ∣ y.val)
      (hn : ¬ (b ^ (j + 1) ∣ x.val ↔ b ^ (j + 1) ∣ y.val)) : (x, y) ∈ P \ Q := by
    have e := hx.modEq_zero_nat.trans hy.zero_modEq_nat
    refine mem_sdiff.mpr ⟨(memSurviving x y).mpr
      ⟨ne, e.of_dvd (pow_dvd_pow b hr), initial e⟩, ?_⟩
    exact fun h => hn (((memSurviving x y).mp h).2.2 _ le_rfl)
  have sub : Q ⊆ P := by
    rintro ⟨x, y⟩ h
    obtain ⟨ne, e, s⟩ := (memSurviving x y).mp h
    exact (memSurviving x y).mpr ⟨ne, e, fun i hi => s i (by omega)⟩
  have rect : P \ Q = A ×ˢ L ∪ L ×ˢ A := by
    ext ⟨x, y⟩
    rw [mem_union, mem_product, mem_product]
    constructor
    · intro h
      obtain ⟨hp, hq⟩ := mem_sdiff.mp h
      obtain ⟨ne, e, s⟩ := (memSurviving x y).mp hp
      have ns : ¬ (x ∈ A ↔ y ∈ A) := by
        intro h
        apply hq
        refine (memSurviving x y).mpr ⟨ne, e, fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · exact (ma x).symm.trans (h.trans (ma y))
        · exact s _ (Nat.le_of_lt_succ hi)
      by_cases hx : x ∈ A
      · exact Or.inl ⟨hx, (ml y).mpr ⟨(s _ le_rfl).mp (prev hx),
          fun t => ns (iff_of_true hx ((ma y).mpr t))⟩⟩
      · have hy : y ∈ A := Classical.byContradiction fun ny => ns (iff_of_false hx ny)
        exact Or.inr ⟨(ml x).mpr ⟨(s _ le_rfl).mpr (prev hy), mt (ma x).mpr hx⟩, hy⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact keep (diff hx hy) (prev hx) ((ml y).mp hy).1
          (fun h => ((ml y).mp hy).2 (h.mp ((ma x).mp hx)))
      · exact keep (diff hy hx).symm ((ml x).mp hx).1 (prev hy)
          (fun h => ((ml x).mp hx).2 (h.mpr ((ma y).mp hy)))
  have dis : Disjoint (A ×ˢ L) (L ×ˢ A) := by
    apply disjoint_left.mpr
    rintro ⟨x, y⟩ h g
    exact diff (mem_product.mp h).1 (mem_product.mp g).1 rfl
  have count := card_sdiff_add_card_eq_card sub
  rw [rect, card_union_of_disjoint dis, card_product, card_product,
    show A.card = _ from multipleSize b k (j + 1), show L.card = _ from layerSize b hj,
    show k - 1 - j = k - (j + 1) by omega] at count
  change P.card = Q.card + _
  rw [← count]
  ring

private theorem balance (b k r : ℕ) [NeZero b] :
    (b + 1) * (surviving b k r k).card + 2 * (b ^ (k - r)) ^ 2 =
      (b + 1) * (b ^ k * (b ^ (k - r) - 1)) + 2 := by
  rcases le_total r k with hr | hr
  case inr =>
    have emp : surviving b k r k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x, y⟩ h
      obtain ⟨ne, e, _⟩ := (memSurviving x y).mp h
      exact ne (largeModulus hr x y e)
    simp [emp, Nat.sub_eq_zero_of_le hr]
  have aux (j : ℕ) (lo : r ≤ j) (hi : j ≤ k) :
      (b + 1) * (surviving b k r j).card + 2 * (b ^ (k - r)) ^ 2 =
        (b + 1) * (surviving b k r r).card + 2 * (b ^ (k - j)) ^ 2 := by
    induction j, lo using Nat.le_induction with
    | base => rfl
    | succ j lo ih =>
      specialize ih (by omega)
      rw [splitCount b lo hi, mul_add,
        show k - j = k - (j + 1) + 1 by omega, pow_succ' b (k - (j + 1))] at ih
      have h : (b + 1) * (2 * (b - 1) * (b ^ (k - (j + 1))) ^ 2) +
          2 * (b ^ (k - (j + 1))) ^ 2 = 2 * (b * b ^ (k - (j + 1))) ^ 2 := by
        generalize b ^ (k - (j + 1)) = m
        rw [← Nat.sub_add_cancel (NeZero.pos b), Nat.add_sub_cancel]
        ring
      omega
  simpa only [startSize b k r, Nat.sub_self, pow_zero, one_pow, mul_one] using aux k hr le_rfl

omit [NeZero b] in
private theorem bits (b k x y : ℕ) :
    (fun i : Fin k => decide (b ^ (i.val + 1) ∣ x)) =
      (fun i : Fin k => decide (b ^ (i.val + 1) ∣ y)) ↔ same b k x y := by
  rw [funext_iff]
  simp only [decide_eq_decide]
  constructor
  · rintro h (_ | i) hi
    · simp
    · exact h ⟨i, hi⟩
  · exact fun h i => h _ i.isLt

private theorem towerSize (b k : ℕ) [NeZero b] :
    let C := valuationTower b k
    C.escapeNumerator C.fullIndexSet = (surviving b k 0 k).card := by
  let C := valuationTower b k
  apply congrArg Finset.card
  ext ⟨x, y⟩
  rw [memSurviving]
  simp only [Catalog.escapePairs, offDiagonalPairs, mem_filter, mem_univ, true_and,
    pow_zero, Nat.modEq_one, Catalog.indistinguishable_iff_forall]
  apply and_congr_right
  intro _
  rw [← bits]
  exact ⟨fun h => funext fun i => h i (mem_univ _) (),
    fun h i _ _ => congrFun h i⟩

private theorem towerBalance (b k : ℕ) [NeZero b] :
    let C := valuationTower b k
    (b + 1) * C.escapeNumerator C.fullIndexSet + 2 * (b ^ k) ^ 2 =
      (b + 1) * (b ^ k * (b ^ k - 1)) + 2 := by
  dsimp only
  rw [towerSize]
  exact balance b k 0


/-- Ordered escape, the arithmetic divisibility certificate, and every depth stratum. -/
theorem valuation_tower_escape (b k : ℕ) [NeZero b] :
    let C := valuationTower b k
    C.escapeNumerator C.fullIndexSet =
      (b ^ k - 1) * ((b - 1) * b ^ k - 2) / (b + 1) ∧
    (b + 1) * C.escapeNumerator C.fullIndexSet =
      (b ^ k - 1) * ((b - 1) * b ^ k - 2) ∧
    b + 1 ∣ (b ^ k - 1) * ((b - 1) * b ^ k - 2) ∧
    (C.escapeNumerator C.fullIndexSet = 0 ↔ b = 1 ∨ k = 0 ∨ (k = 1 ∧ b = 2)) ∧
    (∀ j < k, (univ.filter fun x : ZMod (b ^ k) =>
      b ^ j ∣ x.val ∧ ¬ b ^ (j + 1) ∣ x.val).card = (b - 1) * b ^ (k - 1 - j)) ∧
    (univ.filter fun x : ZMod (b ^ k) => x = 0).card = 1 := by
  let C := valuationTower b k
  have hb := NeZero.pos b
  have hn := NeZero.pos (b ^ k)
  have h := towerBalance b k
  change (b + 1) * C.escapeNumerator C.fullIndexSet + 2 * (b ^ k) ^ 2 = _ at h
  have eq : (b + 1) * C.escapeNumerator C.fullIndexSet =
      (b ^ k - 1) * ((b - 1) * b ^ k - 2) := by
    have poly (n : ℕ) (hp : 0 < n) :
        (b + 1) * (n * (n - 1)) + 2 + (n - 1) * 2 =
          (n - 1) * ((b - 1) * n) + 2 * n ^ 2 := by
      rw [← Nat.sub_add_cancel hp, ← Nat.sub_add_cancel hb]
      simp only [Nat.add_sub_cancel]
      ring
    rw [Nat.mul_sub]
    have := poly _ hn
    omega
  refine ⟨?_, eq, ⟨_, eq.symm⟩, ?_, fun _ hj => layerSize b hj, ?_⟩
  · change C.escapeNumerator C.fullIndexSet = _
    rw [← eq, Nat.mul_div_cancel_left _ (Nat.succ_pos b)]
  · change C.escapeNumerator C.fullIndexSet = 0 ↔ _
    rw [← mul_right_inj' (Nat.succ_pos b).ne', eq, mul_zero, Nat.mul_eq_zero,
      Nat.sub_eq_zero_iff_le, Nat.sub_eq_zero_iff_le]
    constructor
    · intro e
      by_cases h1 : b = 1
      · exact Or.inl h1
      by_cases h0 : k = 0
      · exact Or.inr (Or.inl h0)
      have le := Nat.le_self_pow h0 b
      have small := Nat.le_mul_of_pos_left (b ^ k) (show 0 < b - 1 by omega)
      have hb2 : b = 2 := by omega
      have hk : k = 1 := by
        by_contra hk
        have ge := Nat.pow_le_pow_right hb (show 2 ≤ k by omega)
        subst b
        norm_num at ge
        omega
      exact Or.inr (Or.inr ⟨hk, hb2⟩)
    · rintro (rfl | rfl | ⟨rfl, rfl⟩) <;> simp
  · apply card_eq_one.mpr
    exact ⟨0, by ext x; simp⟩

#print axioms valuation_tower_escape

private theorem mixedPairs (b k r : ℕ) [NeZero b] :
    let C := carryMixed b k r
    C.escapePairs (C.without true) = surviving b k r r ∧
    C.escapePairs C.fullIndexSet = surviving b k r k ∧
    C.escapePairs (C.without false) = surviving b k 0 k := by
  let C := carryMixed b k r
  have low (x y : ZMod (b ^ k)) :
      (C.theoremAt false).primitives.agrees x y ↔ x.val ≡ y.val [MOD b ^ r] :=
    ⟨fun h => (ZMod.natCast_eq_natCast_iff _ _ _).mp (h ()),
      fun h _ => (ZMod.natCast_eq_natCast_iff _ _ _).mpr h⟩
  have high (x y : ZMod (b ^ k)) :
      (C.theoremAt true).primitives.agrees x y ↔ same b k x.val y.val :=
    ⟨fun h => (bits _ _ _ _).mp (h ()), fun h _ => (bits _ _ _ _).mpr h⟩
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext ⟨x, y⟩
    rw [memSurviving]
    simp only [Catalog.escapePairs, offDiagonalPairs, mem_filter, mem_univ, true_and,
      Catalog.indistinguishable_iff_forall]
    apply and_congr_right
    intro _
  · refine ⟨fun h => ?_, fun h i hi => ?_⟩
    · have e := (low x y).mp (h false ((C.mem_without_iff _ _).mpr Bool.false_ne_true))
      exact ⟨e, initial e⟩
    · cases i
      · exact (low x y).mpr h.1
      · exact ((C.mem_without_iff _ _).mp hi rfl).elim
  · refine ⟨fun h => ⟨(low x y).mp (h false (mem_univ _)),
        (high x y).mp (h true (mem_univ _))⟩, fun h i _ => ?_⟩
    cases i
    · exact (low x y).mpr h.1
    · exact (high x y).mpr h.2
  · refine ⟨fun h => ⟨by simp [Nat.modEq_one], (high x y).mp
        (h true ((C.mem_without_iff _ _).mpr (Ne.symm Bool.false_ne_true)))⟩, fun h i hi => ?_⟩
    cases i
    · exact ((C.mem_without_iff _ _).mp hi rfl).elim
    · exact (high x y).mpr h.2


universe v

/-- Joint escape, marginal gains, sharp thresholds, and the remaining separation task. -/
theorem carry_valuation_tradeoff (b k r : ℕ) [NeZero b] (hr : r ≤ k) :
    let C := carryMixed b k r
    let V := fun m => (valuationTower b m).escapeNumerator (valuationTower b m).fullIndexSet
    C.escapeNumerator C.fullIndexSet =
      (b ^ r - 1) * b ^ (k - r) * (b ^ (k - r) - 1) +
        (b ^ (k - r) - 1) * ((b - 1) * b ^ (k - r) - 2) / (b + 1) ∧
    C.escapeNumerator (C.without true) = b ^ k * (b ^ (k - r) - 1) ∧
    C.escapeNumerator C.fullIndexSet =
      (b ^ r - 1) * b ^ (k - r) * (b ^ (k - r) - 1) + V (k - r) ∧
    (b + 1) * C.uniqueCaptureCount true = 2 * (b ^ (2 * (k - r)) - 1) ∧
    C.uniqueCaptureCount false = b ^ (2 * (k - r)) * V r ∧
    (C.escapeNumerator C.fullIndexSet = 0 ↔
      b = 1 ∨ r = k ∨ (k = r + 1 ∧ r = 0 ∧ b = 2)) ∧
    (CatalogIrredundant C ↔ 1 < b ∧ 0 < r ∧ r < k ∧ (1 < r ∨ 2 < b)) ∧
    ∀ B : PrimitiveBundle.{0, v} (ZMod (b ^ k)),
      ((C.escapePairs C.fullIndexSet).filter (fun z => B.agrees z.1 z.2)).card = 0 ↔
        (∀ x y : ZMod (b ^ k), x.val ≡ y.val [MOD b ^ r] → ¬ b ^ r ∣ x.val →
          B.agrees x y → x = y) ∧
        (∀ x y : ZMod (b ^ k), b ^ r ∣ x.val → b ^ r ∣ y.val →
          (∀ i, r < i → i ≤ k → (b ^ i ∣ x.val ↔ b ^ i ∣ y.val)) → B.agrees x y → x = y) := by
  let C := carryMixed b k r
  let V := fun m => (valuationTower b m).escapeNumerator (valuationTower b m).fullIndexSet
  have hb := NeZero.pos b
  have hp : 0 < b + 1 := Nat.succ_pos b
  have hq := NeZero.pos (b ^ r)
  have hm := NeZero.pos (b ^ (k - r))
  have prod : b ^ k = b ^ r * b ^ (k - r) := by rw [← pow_add, Nat.add_sub_of_le hr]
  obtain ⟨hL, hC, hT⟩ := mixedPairs b k r
  have left : C.escapeNumerator (C.without true) = b ^ k * (b ^ (k - r) - 1) :=
    (congrArg Finset.card hL).trans (startSize b k r)
  have right : C.escapeNumerator (C.without false) = V k :=
    (congrArg Finset.card hT).trans (towerSize b k).symm
  have mix : (b + 1) * C.escapeNumerator C.fullIndexSet + 2 * (b ^ (k - r)) ^ 2 =
      (b + 1) * (b ^ k * (b ^ (k - r) - 1)) + 2 := by
    rw [Catalog.escapeNumerator, hC]
    exact balance b k r
  have tv (n : ℕ) : (b + 1) * V n + 2 * (b ^ n) ^ 2 =
      (b + 1) * (b ^ n * (b ^ n - 1)) + 2 := towerBalance b n
  have full : C.escapeNumerator C.fullIndexSet =
      (b ^ r - 1) * b ^ (k - r) * (b ^ (k - r) - 1) + V (k - r) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [mul_add]
    have e : b ^ k * (b ^ (k - r) - 1) =
        (b ^ r - 1) * b ^ (k - r) * (b ^ (k - r) - 1) +
          b ^ (k - r) * (b ^ (k - r) - 1) := by
      rw [prod]
      rw [← Nat.sub_add_cancel hq, Nat.add_sub_cancel]
      ring
    rw [e, mul_add (b + 1)] at mix
    have := tv (k - r)
    omega
  have pow : b ^ (2 * (k - r)) = (b ^ (k - r)) ^ 2 := by rw [mul_comm, pow_mul]
  have ut : (b + 1) * C.uniqueCaptureCount true = 2 * (b ^ (2 * (k - r)) - 1) := by
    rw [← left, C.escapeNumerator_without_eq, mul_add] at mix
    rw [pow, Nat.mul_sub, mul_one]
    omega
  have uf : C.uniqueCaptureCount false = b ^ (2 * (k - r)) * V r := by
    apply Nat.eq_of_mul_eq_mul_left hp
    have hk := tv k
    rw [← right, C.escapeNumerator_without_eq, mul_add] at hk
    have e : b ^ k * (b ^ k - 1) =
        b ^ k * (b ^ (k - r) - 1) + (b ^ (k - r)) ^ 2 * (b ^ r * (b ^ r - 1)) := by
      rw [prod]
      have s : b ^ r * b ^ (k - r) - 1 =
          (b ^ (k - r) - 1) + (b ^ r - 1) * b ^ (k - r) := by
        have hqmul : b ^ r * b ^ (k - r) =
            (b ^ r - 1) * b ^ (k - r) + b ^ (k - r) := by
          rw [← Nat.sub_add_cancel hq, Nat.add_sub_cancel]
          ring
        omega
      rw [s]
      ring
    have sqprod : (b ^ k) ^ 2 = (b ^ r) ^ 2 * (b ^ (k - r)) ^ 2 := by
      rw [prod, mul_pow]
    rw [e, mul_add (b + 1), sqprod] at hk
    rw [pow]
    have scaled := congrArg (fun z => (b ^ (k - r)) ^ 2 * z) (tv r)
    ring_nf at hk mix scaled ⊢
    omega
  have vz (n : ℕ) : V n = 0 ↔ b = 1 ∨ n = 0 ∨ (n = 1 ∧ b = 2) :=
    (valuation_tower_escape b n).2.2.2.1
  have one (n : ℕ) : b ^ n ≤ 1 ↔ b = 1 ∨ n = 0 := by
    constructor
    · intro h
      by_cases hz : n = 0
      · exact Or.inr hz
      · have := Nat.le_self_pow hz b
        omega
    · rintro (h | h) <;> simp [h]
  refine ⟨full.trans (congrArg (_ + ·) (valuation_tower_escape b (k - r)).1),
    left, full, ut, uf, ?_, ?_, ?_⟩
  · change C.escapeNumerator C.fullIndexSet = 0 ↔ _
    rw [full, Nat.add_eq_zero_iff, vz]
    simp only [Nat.mul_eq_zero, hm.ne', or_false, Nat.sub_eq_zero_iff_le, one]
    omega
  · change CatalogIrredundant C ↔ _
    have t : 0 < C.uniqueCaptureCount true ↔ 1 < b ∧ r < k := by
      rw [← mul_pos_iff_of_pos_left hp, ut, mul_pos_iff_of_pos_left (by decide : 0 < 2),
        Nat.sub_pos_iff_lt, ← not_le, one]
      omega
    have f : 0 < C.uniqueCaptureCount false ↔
        1 < b ∧ 0 < r ∧ (1 < r ∨ 2 < b) := by
      rw [uf, mul_pos_iff_of_pos_left (pow_pos hb _), Nat.pos_iff_ne_zero, ne_eq, vz]
      omega
    rw [catalogIrredundant_iff_forall_pos]
    constructor
    · intro h
      have := t.mp (h true)
      have := f.mp (h false)
      omega
    · intro h i
      cases i
      · exact f.mpr (by omega)
      · exact t.mpr (by omega)
  · intro B
    rw [hC, card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro h
      constructor
      · intro x y e nx a
        by_contra ne
        apply @h (x, y) ((memSurviving x y).mpr ⟨ne, e, ?_⟩) a
        intro i hi
        rcases le_total i r with l | l
        · exact initial e i l
        · have ny := mt (e.dvd_iff (dvd_refl _)).mpr nx
          exact iff_of_false (mt (dvd_trans (pow_dvd_pow b l)) nx)
            (mt (dvd_trans (pow_dvd_pow b l)) ny)
      · intro x y dx dy s a
        by_contra ne
        exact @h (x, y) ((memSurviving x y).mpr
          ⟨ne, dx.modEq_zero_nat.trans dy.zero_modEq_nat, fun i hi => by
            rcases le_or_gt i r with l | l
            · exact initial (dx.modEq_zero_nat.trans dy.zero_modEq_nat) i l
            · exact s i l hi⟩) a
    · rintro ⟨l, z⟩ ⟨x, y⟩ h a
      obtain ⟨ne, e, s⟩ := (memSurviving x y).mp h
      by_cases dx : b ^ r ∣ x.val
      · exact ne (z x y dx ((s r hr).mp dx) (fun i _ => s i) a)
      · exact ne (l x y e dx a)

/-- The high quotient together with the low digits reconstructs the representative. -/
example (b k r : ℕ) [NeZero b] :
    let C := carryMixed b k r
    let B : PrimitiveBundle.{0, 0} (ZMod (b ^ k)) :=
      ⟨Unit, inferInstance, inferInstance, fun _ => ⟨.cut, cutKernel fun x => x.val / b ^ r⟩⟩
    ((C.escapePairs C.fullIndexSet).filter (fun z => B.agrees z.1 z.2)).card = 0 := by
  dsimp only
  rw [(mixedPairs b k r).2.1, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨x, y⟩ h a
  obtain ⟨ne, e, _⟩ := (memSurviving x y).mp h
  have he : x.val % b ^ r = y.val % b ^ r := e
  have hd : x.val / b ^ r = y.val / b ^ r := a ()
  apply ne
  apply ZMod.val_injective
  exact (Nat.mod_add_div x.val (b ^ r)).symm.trans
    (by rw [he, hd, Nat.mod_add_div])

#print axioms carry_valuation_tradeoff

end D5.S3.Arith.ResidueRings.BasePowerValuationEscape
