/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/FiniteGrid
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Integer rounding preserves the order type and the radix decodes its maximum score. -/

import D5.S3.Geometry.Polygons.WeightedReflexivity.SimpleCycles
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Integer rounding preserves the order type and the radix decodes its maximum score. -/

section

namespace ReflexivityWalk

abbrev PointFamily (n : ℕ) := Fin n → Pt66

noncomputable def roundCoord (R : ℕ) (x : ℝ) : ℕ :=
  ⌊(64 * (R : ℝ)) * (x + R)⌋₊

theorem roundCoord_le (R : ℕ) (x : ℝ) (hx : |x| ≤ (R : ℝ)) :
    roundCoord R x ≤ 128 * R ^ 2 := by
  apply (Nat.cast_le (α := ℝ)).mp
  unfold roundCoord
  have h := abs_le.mp hx
  have hR : 0 ≤ (R : ℝ) := by positivity
  have hb := mul_nonneg (show 0 ≤ 64 * (R : ℝ) by positivity)
    (show 0 ≤ x + R by linarith)
  apply (Nat.floor_le hb).trans
  push_cast
  nlinarith [mul_nonneg hR (show 0 ≤ (R : ℝ) - x by linarith [h.2])]

noncomputable def roundGrid (R : ℕ) (x : Pt66)
    (hx : |x.1| ≤ (R : ℝ) ∧ |x.2| ≤ (R : ℝ)) : Grid66 (128 * R ^ 2) :=
  (⟨roundCoord R x.1, Nat.lt_succ_of_le (roundCoord_le R x.1 hx.1)⟩,
   ⟨roundCoord R x.2, Nat.lt_succ_of_le (roundCoord_le R x.2 hx.2)⟩)

noncomputable def unroundCoord (R : ℕ) (x : ℝ) : ℝ :=
  (roundCoord R x : ℝ) / (64 * (R : ℝ)) - R

noncomputable def unroundPoint (R : ℕ) (x : Pt66) : Pt66 :=
  (unroundCoord R x.1, unroundCoord R x.2)

theorem unroundCoord_error {R : ℕ} (hR : 1 ≤ R) (x : ℝ) (hx : |x| ≤ (R : ℝ)) :
    |unroundCoord R x - x| ≤ 1 / (64 * (R : ℝ)) := by
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hScale : 0 < 64 * (R : ℝ) := by positivity
  have ht : 0 ≤ (64 * (R : ℝ)) * (x+R) :=
    mul_nonneg hScale.le (by linarith [(abs_le.mp hx).1])
  have hlo := Nat.floor_le ht
  have hhi := Nat.lt_floor_add_one ((64 * (R : ℝ)) * (x + R))
  apply abs_le.mpr
  constructor
  · unfold unroundCoord roundCoord
    have hq : x + R - 1 / (64 * (R : ℝ)) ≤
        (⌊64 * (R : ℝ) * (x + R)⌋₊ : ℝ) / (64 * (R : ℝ)) := by
      apply (le_div_iff₀ hScale).mpr
      have hmul : (x + R - 1 / (64 * (R : ℝ))) * (64 * (R : ℝ)) =
          (64 * (R : ℝ)) * (x + R) - 1 := by field_simp
      rw [hmul]
      linarith
    linarith
  · unfold unroundCoord roundCoord
    have hq : (⌊64 * (R : ℝ) * (x + R)⌋₊ : ℝ) / (64 * (R : ℝ)) ≤ x + R :=
      (div_le_iff₀ hScale).2 (by simpa [mul_comm] using hlo)
    linarith [show 0 ≤ 1 / (64 * (R : ℝ)) from by positivity]

theorem unroundPoint_error {R : ℕ} (hR : 1 ≤ R) (x : Pt66)
    (hx : |x.1| ≤ (R : ℝ) ∧ |x.2| ≤ (R : ℝ)) :
    |(unroundPoint R x).1 - x.1| ≤ 1 / (64 * (R : ℝ)) ∧
    |(unroundPoint R x).2 - x.2| ≤ 1 / (64 * (R : ℝ)) :=
  ⟨unroundCoord_error hR x.1 hx.1,unroundCoord_error hR x.2 hx.2⟩

theorem turn_roundGrid {R : ℕ} (hR : 1 ≤ R) (a b c : Pt66)
    (ha : |a.1| ≤ (R : ℝ) ∧ |a.2| ≤ (R : ℝ))
    (hb : |b.1| ≤ (R : ℝ) ∧ |b.2| ≤ (R : ℝ))
    (hc : |c.1| ≤ (R : ℝ) ∧ |c.2| ≤ (R : ℝ)) :
    (orient66 (roundGrid R a ha) (roundGrid R b hb) (roundGrid R c hc) : ℝ) =
      (64 * (R : ℝ)) ^ 2 * turn66 (unroundPoint R a) (unroundPoint R b) (unroundPoint R c) := by
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  rw [← grid_turn]
  unfold turn66
  dsimp [gridInReal, roundGrid, unroundPoint, unroundCoord]
  field_simp
  ring


end ReflexivityWalk

end

section

namespace ReflexivityWalk

theorem abs_sub_of_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a-b| ≤ A+B := by
  simpa only [sub_eq_add_neg,abs_neg] using
    (abs_add_le a (-b)).trans (add_le_add ha (by simpa only [abs_neg] using hb))

theorem difference_error {R : ℕ} (hR : 1 ≤ R) (x y : ℝ)
    (hx : |x| ≤ (R : ℝ)) (hy : |y| ≤ (R : ℝ)) :
    |(unroundCoord R x - unroundCoord R y) - (x-y)| ≤ 2 / (64 * (R : ℝ)) := by
  rw [show (unroundCoord R x - unroundCoord R y) - (x-y) =
    (unroundCoord R x - x) - (unroundCoord R y - y) by ring]
  convert abs_sub_of_abs_le (unroundCoord_error hR x hx) (unroundCoord_error hR y hy) using 1
  ring

theorem local_product_error (R δ x y u v : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hx : |x| ≤ 2*R) (hy : |y| ≤ 2*R) (hu : |u-x| ≤ δ) (hv : |v-y| ≤ δ) :
    |u*v - x*y| ≤ (4*R + δ)*δ := by
  have huv : |v| ≤ 2*R + δ := by
    have h := abs_add_le y (v-y)
    rw [show y + (v-y) = v by ring] at h
    exact h.trans (add_le_add hy hv)
  rw [show u*v-x*y = (u-x)*v + x*(v-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hu huv (abs_nonneg _) hδ
  have h2 := mul_le_mul hx hv (abs_nonneg _) (by positivity : 0 ≤ 2*R)
  nlinarith only [h1,h2]

theorem turn_rounding_error {R : ℕ} (hR : 1 ≤ R) (a b c : Pt66)
    (ha : |a.1| ≤ (R : ℝ) ∧ |a.2| ≤ (R : ℝ))
    (hb : |b.1| ≤ (R : ℝ) ∧ |b.2| ≤ (R : ℝ))
    (hc : |c.1| ≤ (R : ℝ) ∧ |c.2| ≤ (R : ℝ)) :
    |turn66 (unroundPoint R a) (unroundPoint R b) (unroundPoint R c) - turn66 a b c| ≤ 1/2 := by
  let u := 2 / (64 * (R : ℝ))
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hrp : 0 < (R : ℝ) := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu32 : u ≤ 1/32 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity : 0 < 64 * (R : ℝ))).mpr
    linarith
  have hmul : (R : ℝ)*u = 1/32 := by dsimp [u]; field_simp; norm_num
  have husq : u*u ≤ (1/32:ℝ)*(1/32) := mul_le_mul hu32 hu32 hu (by norm_num)
  have hb' (x y : ℝ) (hx : |x| ≤ (R : ℝ)) (hy : |y| ≤ (R : ℝ)) : |x-y| ≤ 2*(R : ℝ) := by
    simpa [two_mul] using abs_sub_of_abs_le hx hy
  have h₁ := local_product_error (R : ℝ) u (b.1-a.1) (c.2-a.2) _ _ hrp.le hu
    (hb' _ _ hb.1 ha.1) (hb' _ _ hc.2 ha.2)
    (difference_error hR _ _ hb.1 ha.1) (difference_error hR _ _ hc.2 ha.2)
  have h₂ := local_product_error (R : ℝ) u (b.2-a.2) (c.1-a.1) _ _ hrp.le hu
    (hb' _ _ hb.2 ha.2) (hb' _ _ hc.1 ha.1)
    (difference_error hR _ _ hb.2 ha.2) (difference_error hR _ _ hc.1 ha.1)
  have hsum := abs_sub_of_abs_le h₁ h₂
  have he : turn66 (unroundPoint R a) (unroundPoint R b) (unroundPoint R c) - turn66 a b c =
      ((unroundCoord R b.1-unroundCoord R a.1)*(unroundCoord R c.2-unroundCoord R a.2)
        -(b.1-a.1)*(c.2-a.2)) -
      ((unroundCoord R b.2-unroundCoord R a.2)*(unroundCoord R c.1-unroundCoord R a.1)
        -(b.2-a.2)*(c.1-a.1)) := by
    unfold turn66 unroundPoint
    dsimp
    ring
  rw [he]
  refine hsum.trans ?_
  nlinarith only [hmul, husq]


end ReflexivityWalk

namespace ReflexivityWalk

theorem rounded_order {R : ℕ} (hR : 1 ≤ R) {x y : Pt66}
    (hx : |x.1| ≤ (R : ℝ) ∧ |x.2| ≤ (R : ℝ))
    (hy : |y.1| ≤ (R : ℝ) ∧ |y.2| ≤ (R : ℝ))
    (hxy : x.1 + 1 ≤ y.1) :
    (roundGrid R x hx).1.val < (roundGrid R y hy).1.val := by
  have h := abs_le.mp (difference_error hR y.1 x.1 hy.1 hx.1)
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hscale : 0 < 64 * (R : ℝ) := by positivity
  have he : 2 / (64 * (R : ℝ)) ≤ 1/2 := by
    apply (div_le_iff₀ hscale).mpr
    linarith
  have hlt : unroundCoord R x.1 < unroundCoord R y.1 := by linarith [h.1]
  unfold unroundCoord at hlt
  have hlt' : (roundCoord R x.1 : ℝ) < (roundCoord R y.1 : ℝ) :=
    (div_lt_div_iff_of_pos_right hscale).mp (by linarith)
  exact_mod_cast hlt'

theorem rounded_turn_sign {R : ℕ} (hR : 1 ≤ R) (a b c : Pt66)
    (ha : |a.1| ≤ (R : ℝ) ∧ |a.2| ≤ (R : ℝ))
    (hb : |b.1| ≤ (R : ℝ) ∧ |b.2| ≤ (R : ℝ))
    (hc : |c.1| ≤ (R : ℝ) ∧ |c.2| ≤ (R : ℝ))
    (hm : 1 ≤ |turn66 a b c|) :
    let d := orient66 (roundGrid R a ha) (roundGrid R b hb) (roundGrid R c hc)
    d ≠ 0 ∧ (0 < d ↔ 0 < turn66 a b c) := by
  dsimp
  have hz : 0 < (64 * (R : ℝ)) ^ 2 := by positivity
  have hx := abs_le.mp (turn_rounding_error hR a b c ha hb hc)
  have hcast := turn_roundGrid hR a b c ha hb hc
  by_cases h : 0 < turn66 a b c
  · rw [abs_of_pos h] at hm
    have ht : 0 < turn66 (unroundPoint R a) (unroundPoint R b) (unroundPoint R c) := by
      linarith [hx.1]
    have hdp := mul_pos hz ht
    rw [← hcast] at hdp
    have hd : 0 < orient66 (roundGrid R a ha) (roundGrid R b hb) (roundGrid R c hc) := by
      exact_mod_cast hdp
    exact ⟨hd.ne', iff_of_true hd h⟩
  · rw [abs_of_nonpos (le_of_not_gt h)] at hm
    have ht : turn66 (unroundPoint R a) (unroundPoint R b) (unroundPoint R c) < 0 := by
      linarith [hx.2]
    have hdn := mul_neg_of_pos_of_neg hz ht
    rw [← hcast] at hdn
    have hd : orient66 (roundGrid R a ha) (roundGrid R b hb) (roundGrid R c hc) < 0 := by
      exact_mod_cast hdn
    exact ⟨hd.ne, iff_of_false (not_lt_of_gt hd) h⟩

theorem valid_roundGrid {n R : ℕ} (hR : 1 ≤ R)
    (p : PointFamily n) (hbounded : ∀ i, |(p i).1| ≤ (R : ℝ) ∧ |(p i).2| ≤ (R : ℝ))
    (hx : ∀ i j, i.val = 0 → j.val ≠ 0 → (p i).1 + 1 ≤ (p j).1)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1 ≤ |turn66 (p i) (p j) (p k)|) :
    let q := fun i => roundGrid R (p i) (hbounded i)
    valid66 q = true ∧ signs66 q = realSigns p := by
  dsimp
  constructor
  · rw [valid66, decide_eq_true_eq]
    exact ⟨fun i j hi hj => rounded_order hR (hbounded i) (hbounded j) (hx i j hi hj),
      fun i j k hij hik hjk =>
        (rounded_turn_sign hR _ _ _ (hbounded i) (hbounded j) (hbounded k)
          (ht i j k hij hik hjk)).1⟩
  · funext i j k
    unfold signs66 realSigns
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    by_cases hij : i = j
    · subst j
      simp [turn66, orient66]
    by_cases hik : i = k
    · subst k
      simp [turn66, orient66]
    by_cases hjk : j = k
    · subst k
      simp [turn66, orient66, mul_comm]
    exact (rounded_turn_sign hR _ _ _ (hbounded i) (hbounded j) (hbounded k)
      (ht i j k hij hik hjk)).2


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

open Finset

theorem scan_eq_of_weight_brackets (n w k : ℕ) (score : (Fin n → Grid66 w) → ℕ)
    (hmax : ∀ q, valid66 q = true → score q ≤ k)
    (hattain : ∃ q, valid66 q = true ∧ score q = k)
    (hscore : ∀ q, valid66 q = true → score q ≤ n)
    (hweights : ∀ q, valid66 q = true →
      let b := radix66 n w
      b^(2*(n-score q)) ≤ weight66 b (signs66 q) ∧
      weight66 b (signs66 q) ≤ b^(2*(n-score q)+1)) :
    scan66 n w = k := by
  classical
  let b := radix66 n w
  have hb : 0 < b := by unfold b radix66; omega
  have hcards : Fintype.card (Fin n → Grid66 w) < b := radix_gt_placement_count n w
  let quotient (q : Fin n → Grid66 w) :=
    if valid66 q = true then b^(2*n+1) / weight66 b (signs66 q) else 0
  change Nat.log (b^2) (∑ q, quotient q) = k
  have mulExp (s : ℕ) (hs : s ≤ n) (a c : ℕ) :
      b^(2*s+a) * b^(2*(n-s)+c) = b ^ (2*n+a+c) := by
    rw [← pow_add]
    congr 1
    omega
  have brackets (q : Fin n → Grid66 w) (hq : valid66 q = true) :
      b^(2*score q) ≤ quotient q ∧ quotient q ≤ b^(2*score q+1) := by
    have hs := hscore q hq
    obtain ⟨hl,hu⟩ := hweights q hq
    change b^(2*(n-score q)) ≤ weight66 b (signs66 q) at hl
    change weight66 b (signs66 q) ≤ b^(2*(n-score q)+1) at hu
    have hwp := (pow_pos hb _).trans_le hl
    unfold quotient
    rw [ite_eq_left hq]
    constructor
    · apply (Nat.le_div_iff_mul_le hwp).mpr
      calc
        _ ≤ b^(2*score q) * b^(2*(n-score q)+1) := Nat.mul_le_mul_left _ hu
        _ = _ := by simpa using mulExp (score q) hs 0 1
    · apply Nat.div_le_of_le_mul
      calc
        b^(2*n+1) = b^(2*score q+1) * b^(2*(n-score q)) := by
          simpa using (mulExp (score q) hs 1 0).symm
        _ ≤ _ := (Nat.mul_le_mul_left _ hl).trans (by rw [mul_comm])
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← pow_mul]
    obtain ⟨q,hq,he⟩ := hattain
    have h := (brackets q hq).1
    rw [he] at h
    exact h.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ q))
  · rw [← pow_mul]
    have upper (q : Fin n → Grid66 w) : quotient q ≤ b^(2*k+1) := by
      by_cases hq : valid66 q = true
      · exact (brackets q hq).2.trans (Nat.pow_le_pow_right hb (by have := hmax q hq; omega))
      · simp [quotient, hq]
    calc
      _ ≤ ∑ _q : Fin n → Grid66 w, b^(2*k+1) := Finset.sum_le_sum fun q _ => upper q
      _ = Fintype.card (Fin n → Grid66 w) * b^(2*k+1) := by simp
      _ < b * b^(2*k+1) := Nat.mul_lt_mul_of_pos_right hcards (pow_pos hb _)
      _ = b^(2*(k+1)) := by
        rw [← pow_succ']
        congr 1


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

open Finset

def isMinimum {n : ℕ} (p : Fin n → Pt66) (k : ℕ) : Prop :=
  (∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) ∧ reflex66 (p ∘ σ) = k) ∧
  (∀ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) → k ≤ reflex66 (p ∘ σ))

theorem reflex_le {n : ℕ} (q : Fin n → Pt66) : reflex66 q ≤ n := by
  classical
  unfold reflex66
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem minimum_exists {n : ℕ} (p : Fin n → Pt66)
    (hex : ∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ)) : ∃ k, isMinimum p k := by
  classical
  let f (k : ℕ) := ∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) ∧ reflex66 (p ∘ σ) = k
  have h : ∃ k, f k := by
    obtain ⟨σ,hs⟩ := hex
    exact ⟨reflex66 (p ∘ σ),σ,hs,rfl⟩
  refine ⟨Nat.find h, Nat.find_spec h, fun σ hs => ?_⟩
  exact Nat.find_min' h ⟨σ,hs,rfl⟩

theorem minimum_unique {n k l : ℕ} {p : Fin n → Pt66}
    (hk : isMinimum p k) (hl : isMinimum p l) : k = l := by
  obtain ⟨σ,hσ,hk'⟩ := hk.1
  obtain ⟨τ,hτ,hl'⟩ := hl.1
  exact le_antisymm (hl' ▸ hk.2 τ hτ) (hk' ▸ hl.2 σ hσ)

theorem minimum_le {n k : ℕ} {p : Fin n → Pt66} (hk : isMinimum p k) : k ≤ n := by
  obtain ⟨σ,_,h⟩ := hk.1
  rw [← h]
  exact reflex_le _

theorem minimum_reindex {n k : ℕ} (p : Fin n → Pt66) (ρ : Equiv.Perm (Fin n)) :
    isMinimum (p ∘ ρ) k ↔ isMinimum p k := by
  constructor
  · rintro ⟨⟨σ,hs,hk⟩,hmin⟩
    refine ⟨⟨σ.trans ρ,hs,hk⟩, fun τ ht => ?_⟩
    let ν := τ.trans ρ.symm
    have he : (p ∘ ρ) ∘ ν = p ∘ τ := by funext i; simp [ν]
    have h := hmin ν (he.symm ▸ ht)
    rwa [he] at h
  · rintro ⟨⟨σ,hs,hk⟩,hmin⟩
    let ν := σ.trans ρ.symm
    have he : (p ∘ ρ) ∘ ν = p ∘ σ := by funext i; simp [ν]
    refine ⟨⟨ν,he.symm ▸ hs,he.symm ▸ hk⟩, fun τ ht => ?_⟩
    exact hmin (τ.trans ρ) ht

theorem grid_general {n w : ℕ} (hn : 3 ≤ n) (q : Fin n → Grid66 w)
    (hq : valid66 q = true) : general66 (gridInReal ∘ q) := by
  have h := (decide_eq_true_eq.mp hq).2
  have hturn (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      turn66 ((gridInReal ∘ q) i) ((gridInReal ∘ q) j) ((gridInReal ∘ q) k) ≠ 0 := by
    change turn66 (gridInReal (q i)) (gridInReal (q j)) (gridInReal (q k)) ≠ 0
    rw [grid_turn]
    exact_mod_cast h i j k hij hik hjk
  refine ⟨?_, hturn⟩
  intro i j he
  by_contra hnij
  have hncard : Finset.card ({i,j} : Finset (Fin n)) = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hnij), Finset.card_singleton]
  have hnonempty : (Finset.univ \ ({i,j} : Finset (Fin n))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    intro hsubset
    have hcard := Finset.card_le_card hsubset
    simp only [Finset.card_univ, Fintype.card_fin, hncard] at hcard
    omega
  obtain ⟨k,hk⟩ := hnonempty
  have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
  exact hturn i j k hnij (Ne.symm hk'.1) (Ne.symm hk'.2) (by rw [he]; simp [turn66])


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open Finset

theorem simple_under_same_signs {n : ℕ} (hn : 3 ≤ n) (p q : Fin n → Pt66)
    (hp : general66 p) (hq : general66 q) (h : realSigns p = realSigns q)
    (σ : Equiv.Perm (Fin n)) : simple66 (p ∘ σ) ↔ simple66 (q ∘ σ) := by
  constructor
  · intro hs
    have hg := plane_cycleGraph hn p hp σ hs
    rw [h] at hg
    exact simple_of_plane_arcs hn q hq _ hg σ (mem_cycleGraph σ)
  · intro hs
    have hg := plane_cycleGraph hn q hq σ hs
    rw [← h] at hg
    exact simple_of_plane_arcs hn p hp _ hg σ (mem_cycleGraph σ)

theorem minimum_under_same_signs {n k : ℕ} (hn : 3 ≤ n) (p q : Fin n → Pt66)
    (hp : general66 p) (hq : general66 q) (h : realSigns p = realSigns q)
    (orientation : ∀ r : Fin n → Pt66, (r = p ∨ r = q) →
      ∀ σ : Equiv.Perm (Fin n), simple66 (r ∘ σ) →
        twiceArea66 (r ∘ σ) ≠ 0 ∧
          (atLeftTurnsPositive (realSigns r) σ ↔ 0 < twiceArea66 (r ∘ σ)))
    (existsSimple : ∃ σ : Equiv.Perm (Fin n), simple66 (q ∘ σ))
    (hm : isMinimum p k) :
    isMinimum q k := by
  obtain ⟨l,hl⟩ := minimum_exists q existsSimple
  have sEq := simple_under_same_signs hn p q hp hq h
  have commute (σ : Equiv.Perm (Fin n)) (hs : simple66 (p ∘ σ))
      (hpos : 0 < twiceArea66 (p ∘ σ)) :
      0 < twiceArea66 (q ∘ σ) ∧ reflex66 (p ∘ σ) = reflex66 (q ∘ σ) := by
    have hleft := (orientation p (Or.inl rfl) σ hs).2.mpr hpos
    rw [h] at hleft
    have hqpos := (orientation q (Or.inr rfl) σ ((sEq σ).1 hs)).2.mp hleft
    have h1 := leftTurns_add_reflex hn p hp σ hpos
    have h2 := leftTurns_add_reflex hn q hq σ hqpos
    rw [h] at h1
    exact ⟨hqpos,by omega⟩
  have hnonzero (r) (hr : r = p ∨ r = q) (σ : Equiv.Perm (Fin n))
      (hs : simple66 (r ∘ σ)) := (orientation r hr σ hs).1
  obtain ⟨σ,hs,hσpos,hσ⟩ := exists_positive_minimizer p k (hnonzero p (Or.inl rfl)) hm.1
  obtain ⟨τ,ht,hτpos,hτ⟩ := exists_positive_minimizer q l (hnonzero q (Or.inr rfl)) hl.1
  have hτp := (sEq τ).2 ht
  have hτpPos : 0 < twiceArea66 (p ∘ τ) := by
    apply (orientation p (Or.inl rfl) τ hτp).2.mp
    rw [h]
    exact (orientation q (Or.inr rfl) τ ht).2.mpr hτpos
  have hkl := hm.2 τ hτp
  have hlk := hl.2 σ ((sEq σ).1 hs)
  rw [(commute τ hτp hτpPos).2,hτ] at hkl
  rw [← (commute σ hs hσpos).2,hσ] at hlk
  exact (le_antisymm hkl hlk) ▸ hl


end ReflexivityWalk

end

section

namespace ReflexivityWalk

theorem scan_achieves_grid_max (m w : ℕ) (hn : 3 ≤ m+1) (k : ℕ)
    (hex : ∀ q : Fin (m+1) → Grid66 w, valid66 q = true →
      ∃ σ : Equiv.Perm (Fin (m+1)), simple66 ((gridInReal ∘ q) ∘ σ))
    (orientation : ∀ q : Fin (m+1) → Grid66 w, valid66 q = true →
      ∀ σ : Equiv.Perm (Fin (m+1)), simple66 ((gridInReal ∘ q) ∘ σ) →
        twiceArea66 ((gridInReal ∘ q) ∘ σ) ≠ 0 ∧
          (atLeftTurnsPositive (realSigns (gridInReal ∘ q)) σ ↔
            0 < twiceArea66 ((gridInReal ∘ q) ∘ σ)))
    (hasMax : ∀ q : Fin (m+1) → Grid66 w, valid66 q = true →
      ∀ l, isMinimum (gridInReal ∘ q) l → l ≤ k)
    (attains : ∃ q : Fin (m+1) → Grid66 w, valid66 q = true ∧
      isMinimum (gridInReal ∘ q) k) :
    scan66 (m+1) w = k := by
  classical
  let score (q : Fin (m+1) → Grid66 w) : ℕ :=
    if hq : valid66 q = true then Classical.choose (minimum_exists _ (hex q hq)) else 0
  have hm (q : Fin (m+1) → Grid66 w) (hq : valid66 q = true) :
      isMinimum (gridInReal ∘ q) (score q) := by
    simpa only [score, dite_eq_left hq] using Classical.choose_spec (minimum_exists _ (hex q hq))
  apply scan_eq_of_weight_brackets (m+1) w k score
  · exact fun q hq => hasMax q hq _ (hm q hq)
  · obtain ⟨q,hq,hk⟩ := attains
    exact ⟨q,hq,minimum_unique (hm q hq) hk⟩
  · exact fun q hq => minimum_le (hm q hq)
  · intro q hq
    have ho := orientation q hq
    have hpos := exists_positive_minimizer _ _ (fun σ hs => (ho σ hs).1) (hm q hq).1
    have hw := weight_bounds_of_positive_cycles m w hn (gridInReal ∘ q)
      (grid_general hn q hq) (score q) (fun σ hs => (ho σ hs).2) hpos (hm q hq).2
    rw [gridInReal_signs] at hw
    exact ⟨hw.1,hw.2.le⟩

theorem bounds_of_grid_max {n w k : ℕ}
    (represent : ∀ p : Fin n → Pt66, general66 p → ∃ q : Fin n → Grid66 w,
      valid66 q = true ∧ ∀ l, isMinimum (gridInReal ∘ q) l → isMinimum p l)
    (hasMax : ∀ q : Fin n → Grid66 w, valid66 q = true →
      ∃ l ≤ k, isMinimum (gridInReal ∘ q) l)
    (attains : ∃ q : Fin n → Grid66 w, valid66 q = true ∧
      general66 (gridInReal ∘ q) ∧ isMinimum (gridInReal ∘ q) k) :
    upper66 n k ∧ lower66 n k := by
  constructor
  · intro p hp
    obtain ⟨q,hq,transfer⟩ := represent p hp
    obtain ⟨l,hle,hm⟩ := hasMax q hq
    obtain ⟨σ,hs,hr⟩ := (transfer l hm).1
    exact ⟨σ,hs,hr ▸ hle⟩
  · obtain ⟨q,_,hg,hm⟩ := attains
    obtain ⟨σ,hs,_⟩ := hm.1
    exact ⟨gridInReal ∘ q,hg,σ,hs,hm.2⟩


end ReflexivityWalk

end
