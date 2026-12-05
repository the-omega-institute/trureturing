/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerFamily
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeBalancedLowerFamily
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral flow costs for the family attaining the worst case. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.ZeroCyclicEqualization.KawabeResidualPotential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open Finset IntegralResidual IntegralResidual.Graph
open D5.S1.Words.AssociatedMersenne.CircularWords (cycAdd cycAdd_val cycAdd_zero cycAdd_assoc cycAdd_bijective)
open scoped BigOperators

namespace Kawabe.CyclicGapOrder.LowerFamily

/-- The word `0^(p−1)101^(w−1)`. -/
def leftWord (p w : ℕ) (t : Fin (p + w)) : Bool :=
  decide (t.val = p - 1 ∨ p < t.val)

/-- The word `0^p1^w`. -/
def rightWord (p w : ℕ) (t : Fin (p + w)) : Bool :=
  decide (p ≤ t.val)

/-- Count original zeros assigned to a gap by the inclusive-prefix convention. -/
def zeroProfile {n w : ℕ} [NeZero w] (u : Fin n → Bool) (i : Fin w) : ℕ :=
  (univ.filter fun t => u t = false ∧ gapIndex w u t = i).card

variable {p w : ℕ} [NeZero w]

private def cut (p : ℕ) (w : ℕ) [NeZero w] : Fin (p + w) :=
  ⟨p, by have := NeZero.pos w; omega⟩

def lastGap (w : ℕ) [NeZero w] : Fin w :=
  ⟨w - 1, by have := NeZero.pos w; omega⟩

private theorem prefix_right (t : Fin (p + w)) :
    prefixCount (rightWord p w) t = t.val + 1 - p := by
  classical
  have h : (Iic t).filter (fun x => rightWord p w x = true) = Icc (cut p w) t := by
    ext x
    simp only [mem_filter, mem_Iic, mem_Icc, rightWord, decide_eq_true_eq,
      Fin.le_def, cut, and_comm]
  change ((Iic t).filter _).card = _
  rw [h, Fin.card_Icc]
  rfl

private theorem prefix_left (hp : 2 ≤ p) (t : Fin (p + w)) :
    prefixCount (leftWord p w) t =
      (if p - 1 ≤ t.val then 1 else 0) + (t.val - p) := by
  classical
  let a : Fin (p + w) := ⟨p - 1, by omega⟩
  let b : Fin (p + w) := cut p w
  have h : (Iic t).filter (fun x => leftWord p w x = true) =
      (if a ≤ t then {a} else ∅) ∪ Ioc b t := by
    ext x
    simp only [mem_filter, mem_Iic, mem_union, mem_Ioc, leftWord, decide_eq_true_eq]
    by_cases ha : a ≤ t
    · simp only [ha, ite_true, mem_singleton, Fin.ext_iff, Fin.le_def, Fin.lt_def, a, b, cut]
      change p - 1 ≤ t.val at ha
      omega
    · simp only [ha, ite_false, notMem_empty, false_or, Fin.le_def, Fin.lt_def, a, b, cut]
      change ¬ p - 1 ≤ t.val at ha
      omega
  have hd : Disjoint (if a ≤ t then {a} else ∅) (Ioc b t) := by
    by_cases ha : a ≤ t
    · simp [ha, Fin.lt_def, a, b, cut]
    · simp [ha]
  change ((Iic t).filter _).card = _
  rw [h, card_union_of_disjoint hd, Fin.card_Ioc]
  change ((if a ≤ t then {a} else ∅ : Finset (Fin (p + w))).card) + (t.val - p) = _
  by_cases ha : a ≤ t
  · simp [ha, show p - 1 ≤ t.val from ha]
  · simp [ha, show ¬ p - 1 ≤ t.val from ha]

theorem weight_left (hp : 2 ≤ p) : weight (leftWord p w) = w := by
  classical
  have hw := NeZero.pos w
  let t : Fin (p + w) := ⟨p + w - 1, by omega⟩
  have h : Iic t = univ := by
    ext a
    simp only [mem_Iic, mem_univ, iff_true, Fin.le_def, t]
    have := a.isLt
    omega
  have ht := prefix_left hp t
  change ((Iic t).filter _).card = _ at ht
  rw [h] at ht
  change weight (leftWord p w) = _ at ht
  simp [t, show p - 1 ≤ p + w - 1 by omega] at ht
  omega

theorem weight_right : weight (rightWord p w) = w := by
  classical
  have hw := NeZero.pos w
  let t : Fin (p + w) := ⟨p + w - 1, by omega⟩
  have h : Iic t = univ := by
    ext a
    simp only [mem_Iic, mem_univ, iff_true, Fin.le_def, t]
    have := a.isLt
    omega
  have ht := prefix_right t
  change ((Iic t).filter _).card = _ at ht
  rw [h] at ht
  change weight (rightWord p w) = _ at ht
  dsimp [t] at ht
  omega

private theorem gap_of_prefix_zero {u : Fin (p + w) → Bool} {t : Fin (p + w)}
    (h : prefixCount u t = 0) : gapIndex w u t = lastGap w := by
  simp only [gapIndex, h, lastGap]
  apply Fin.ext
  rw [cycAdd_val, Nat.add_zero, Nat.mod_eq_of_lt]
  exact (lastGap w).isLt

private theorem gap_of_prefix_succ {u : Fin (p + w) → Bool} {t : Fin (p + w)}
    {k : ℕ} (hk : k < w) (h : prefixCount u t = k + 1) :
    gapIndex w u t = ⟨k, hk⟩ := by
  apply Fin.ext
  have hw := NeZero.pos w
  simp only [gapIndex, cycAdd_val, h]
  rw [show w - 1 + (k + 1) = k + w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

theorem gap_left (hp : 2 ≤ p) (t : Fin (p + w)) :
    gapIndex w (leftWord p w) t =
      if t.val < p - 1 then lastGap w
      else ⟨t.val - p, by have := t.isLt; have := NeZero.pos w; omega⟩ := by
  have ht := prefix_left hp t
  split_ifs with h
  · apply gap_of_prefix_zero
    rw [ite_eq_right (by omega)] at ht
    omega
  · apply gap_of_prefix_succ
    simpa [show p - 1 ≤ t.val by omega, Nat.add_comm] using ht

theorem gap_right (t : Fin (p + w)) :
    gapIndex w (rightWord p w) t =
      if t.val < p then lastGap w
      else ⟨t.val - p, by have := t.isLt; have := NeZero.pos w; omega⟩ := by
  have ht := prefix_right t
  split_ifs with h
  · apply gap_of_prefix_zero
    omega
  · apply gap_of_prefix_succ
    omega


theorem profile_left (hp : 2 ≤ p) (hw : 2 ≤ w) (i : Fin w) :
    zeroProfile (leftWord p w) i = (if i = 0 then 1 else 0) +
      (if i = lastGap w then p - 1 else 0) := by
  classical
  have : NeZero (p + w) := ⟨by omega⟩
  let a : Fin (p + w) := ⟨p - 1, by omega⟩
  let b : Fin (p + w) := cut p w
  let front := if i = lastGap w then Iio a else ∅
  let middle := if i = 0 then ({b} : Finset (Fin (p + w))) else ∅
  have h : univ.filter (fun (t : Fin (p + w)) =>
      leftWord p w t = false ∧ gapIndex w (leftWord p w) t = i) = front ∪ middle := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_union, front, middle,
      leftWord, decide_eq_false_iff_not, gap_left hp]
    by_cases ht : t.val < p - 1
    · have hz : ¬ (t.val = p - 1 ∨ p < t.val) := by omega
      have ha : t < a := ht
      have hb : t ≠ b := fun he => by
        have hval := congrArg Fin.val he
        change t.val = p at hval
        omega
      simp only [hz, ht, ite_true]
      split_ifs <;> simp_all [eq_comm]
    · have ha : ¬ t < a := ht
      have hz : (¬ (t.val = p - 1 ∨ p < t.val)) ↔ t = b := by
        rw [Fin.ext_iff]
        change (¬ (t.val = p - 1 ∨ p < t.val)) ↔ t.val = p
        omega
      simp only [ht, ite_false, hz]
      by_cases hb : t = b
      · have hval : t.val - p = 0 := by simp [hb, b, cut]
        have hgap : (⟨t.val - p, by have := t.isLt; omega⟩ : Fin w) = 0 := by
          exact Fin.ext hval
        rw [hgap]
        split_ifs <;> simp_all [eq_comm]
      · split_ifs <;> simp_all
  have hd : Disjoint front middle := by
    have hb : ¬ b < a := by change ¬ p < p - 1; omega
    dsimp [front, middle]
    split_ifs <;> simp_all
  have hfront : front.card = (if i = lastGap w then p - 1 else 0) := by
    by_cases hi : i = lastGap w <;> simp [front, hi, a, Fin.card_Iio]
  have hmiddle : middle.card = (if i = 0 then 1 else 0) := by
    by_cases hi : i = 0 <;> simp [middle, hi]
  rw [zeroProfile, h, card_union_of_disjoint hd, hfront, hmiddle, add_comm]

theorem profile_right (i : Fin w) :
    zeroProfile (rightWord p w) i = if i = lastGap w then p else 0 := by
  classical
  have h : univ.filter (fun (t : Fin (p + w)) =>
      rightWord p w t = false ∧ gapIndex w (rightWord p w) t = i) =
      if i = lastGap w then Iio (cut p w) else ∅ := by
    ext t
    simp only [mem_filter, mem_univ, true_and, rightWord, decide_eq_false_iff_not,
      not_le, gap_right]
    by_cases ht : t.val < p
    · have hcut : t < cut p w := ht
      split_ifs <;> simp_all [eq_comm]
    · have hcut : ¬ t < cut p w := ht
      simp only [ht, false_and, ite_false, false_iff]
      split_ifs <;> simp [hcut]
  rw [zeroProfile, h]
  split_ifs <;> simp [Fin.card_Iio, cut]

private noncomputable def shiftEquiv (w : ℕ) [NeZero w] (shift : ℕ) : Fin w ≃ Fin w :=
  Equiv.ofBijective (fun j => cycAdd j shift) (by
    let s : Fin w := ⟨shift % w, Nat.mod_lt _ (NeZero.pos w)⟩
    convert cycAdd_bijective s using 1
    funext j
    apply Fin.ext
    simp only [cycAdd_val, s]
    rw [Nat.add_comm (shift % w), Nat.add_mod_mod])

/-- Offset `shift` reads the right profile at `i - shift` in the left coordinates. -/
noncomputable def offsetDemand (p w : ℕ) [NeZero w] (shift : ℕ) (i : Fin w) : ℤ :=
  (zeroProfile (rightWord p w) ((shiftEquiv w shift).symm i) : ℤ) -
    zeroProfile (leftWord p w) i

theorem offsetDemand_at_shifted (shift : ℕ) (j : Fin w) :
    offsetDemand p w shift (cycAdd j shift) =
      (zeroProfile (rightWord p w) j : ℤ) - zeroProfile (leftWord p w) (cycAdd j shift) := by
  unfold offsetDemand
  have h : (shiftEquiv w shift).symm (cycAdd j shift) = j :=
    (shiftEquiv w shift).symm_apply_apply j
  rw [h]

def shiftedLast (w : ℕ) [NeZero w] (shift : ℕ) : Fin w := cycAdd (lastGap w) shift

theorem exact_demand (hp : 2 ≤ p) (hw : 2 ≤ w) (shift : ℕ) (i : Fin w) :
    offsetDemand p w shift i =
      (p : ℤ) * unitAt (shiftedLast w shift) i - (p - 1 : ℤ) * unitAt (lastGap w) i -
        unitAt (0 : Fin w) i := by
  let equiv := shiftEquiv w shift
  have he : equiv.symm i = lastGap w ↔ i = shiftedLast w shift := equiv.symm_apply_eq
  have hp' : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  change (zeroProfile (rightWord p w) (equiv.symm i) : ℤ) -
    zeroProfile (leftWord p w) i = _
  simp only [profile_right, profile_left hp hw, he, Nat.cast_add]
  by_cases hk : i = shiftedLast w shift <;>
    by_cases hl : i = lastGap w <;>
    by_cases hz : i = 0 <;>
    simp [unitAt, hk, hl, hz, hp', eq_comm] <;> omega

/-- The fixed position-labelled graph, with the second word read at the given shift. -/
abbrev graph (p w : ℕ) [NeZero w] (shift : ℕ) :=
  positionGraph w (leftWord p w) (rightWord p w) shift

theorem edges (hp : 2 ≤ p) (shift : ℕ) (t : Fin (p + w)) :
    let G := graph p w shift
    if t.val = p - 1 then
      G.tail t = shiftedLast w shift ∧ G.head t = 0
    else
      G.tail t = cycAdd (G.head t) shift := by
  change (if t.val = p - 1 then cycAdd (gapIndex w (rightWord p w) t) shift =
    shiftedLast w shift ∧ gapIndex w (leftWord p w) t = 0 else
      cycAdd (gapIndex w (rightWord p w) t) shift =
        cycAdd (gapIndex w (leftWord p w) t) shift)
  rw [gap_left hp, gap_right]
  split_ifs <;> simp_all [shiftedLast] <;> omega


theorem demand_pairing (hp : 2 ≤ p) (hw : 2 ≤ w) (shift : ℕ) (φ : Fin w → ℤ) :
    ∑ i, offsetDemand p w shift i * φ i =
      (p : ℤ) * φ (shiftedLast w shift) - (p - 1 : ℤ) * φ (lastGap w) - φ 0 := by
  simp_rw [exact_demand hp hw, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  have eval (i : Fin w) : ∑ j, unitAt i j * φ j = φ i := by
    simp [unitAt, ite_mul]
  rw [eval, eval, eval]

/-- No edge enters the residue class of the last gap from outside it at a noncoprime shift. -/
theorem noncoprime_residue (hp : 2 ≤ p) (hw : 2 ≤ w) {shift : ℕ}
    (h : ¬ Nat.Coprime shift w) :
    let C := fun i : Fin w => i.val % Nat.gcd shift w = (w - 1) % Nat.gcd shift w
    C (shiftedLast w shift) ∧ C (lastGap w) ∧ ¬ C 0 ∧
      ∀ t, C ((graph p w shift).head t) → C ((graph p w shift).tail t) := by
  let g := Nat.gcd shift w
  have hgw : g ∣ w := Nat.gcd_dvd_right shift w
  have hgs : g ∣ shift := Nat.gcd_dvd_left shift w
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right shift (by omega)
  have hg : 1 < g := by
    change g ≠ 1 at h
    omega
  have hmod (i : Fin w) : (cycAdd i shift).val % g = i.val % g := by
    rw [cycAdd_val, Nat.mod_mod_of_dvd _ hgw, Nat.add_mod, Nat.mod_eq_zero_of_dvd hgs,
      Nat.add_zero, Nat.mod_mod]
  have hlast : (w - 1) % g ≠ 0 := by
    intro hz
    have hd : g ∣ w - 1 := Nat.dvd_of_mod_eq_zero hz
    have hd' := Nat.dvd_sub hgw hd
    rw [show w - (w - 1) = 1 by omega, Nat.dvd_one] at hd'
    omega
  have hκ : (shiftedLast w shift).val % g = (w - 1) % g := hmod (lastGap w)
  refine ⟨hκ, rfl, ?_, ?_⟩
  · simpa using hlast.symm
  · intro t ht
    have he := edges hp shift t
    split_ifs at he
    · simpa [he.1] using hκ
    · rw [he]
      exact (hmod _).trans ht

/-- The balance summed on the residue class equals one, but only flow out is possible. -/
theorem noncoprime_infeasible (hp : 2 ≤ p) (hw : 2 ≤ w) {shift : ℕ}
    (h : ¬ Nat.Coprime shift w) :
    ¬ ∃ f, (graph p w shift).Feasible (offsetDemand p w shift) f := by
  rintro ⟨f, hf⟩
  obtain ⟨hκ, hl, hz, he⟩ := noncoprime_residue hp hw h
  let φ (i : Fin w) : ℤ := if i.val % Nat.gcd shift w = (w - 1) % Nat.gcd shift w then 1 else 0
  have hsum : ∑ i, offsetDemand p w shift i * φ i = 1 := by
    rw [demand_pairing hp hw]
    have hz' : φ 0 = 0 := ite_eq_right hz
    rw [hz']
    simp [φ, hκ, hl]
  rw [← hf.2, Graph.sum_balance_mul] at hsum
  have hn (t : Fin (p + w)) : φ ((graph p w shift).head t) -
      φ ((graph p w shift).tail t) ≤ 0 := by
    have ht := he t
    dsimp [φ]
    split_ifs <;> omega
  have hcontr : (∑ t, f t * (φ ((graph p w shift).head t) -
      φ ((graph p w shift).tail t))) ≤ 0 :=
    sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (hf.1 t) (hn t)
  omega

omit [NeZero w] in
private theorem cast_cycAdd (i : Fin w) (shift : ℕ) :
    (((cycAdd i shift).val : ℕ) : ZMod w) = (i.val : ZMod w) + (shift : ZMod w) := by
  rw [cycAdd_val, ZMod.natCast_mod, Nat.cast_add]

/-- Coordinates count regular steps remaining to the exceptional tail. -/
def distance (shift : ℕ) (i : Fin w) : ℕ :=
  (((i.val : ZMod w) - ((shiftedLast w shift).val : ZMod w)) *
    (shift : ZMod w)⁻¹).val

theorem distance_at_tail (shift : ℕ) : distance shift (shiftedLast w shift) = 0 := by
  simp [distance]

theorem distance_at_last {shift : ℕ} (h : Nat.Coprime shift w) :
    distance shift (lastGap w) = w - 1 := by
  have hval : (-1 : ZMod w).val = w - 1 := by
    cases w with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ w => simpa only [Nat.add_sub_cancel] using ZMod.val_neg_one w
  unfold distance shiftedLast
  rw [cast_cycAdd, sub_add_cancel_left, neg_mul, ZMod.coe_mul_inv_eq_one _ h, hval]

theorem distance_regular (hw : 2 ≤ w) {shift : ℕ} (h : Nat.Coprime shift w) (i : Fin w) :
    distance shift (cycAdd i shift) ≤ distance shift i + 1 := by
  unfold distance
  rw [cast_cycAdd, add_sub_right_comm, add_mul, ZMod.coe_mul_inv_eq_one _ h]
  simpa [ZMod.val_one'' (by omega : w ≠ 1)] using ZMod.val_add_le
    (((i.val : ZMod w) - ((shiftedLast w shift).val : ZMod w)) * (shift : ZMod w)⁻¹) 1

/-- Negated distance is a unit potential on the actual position graph. -/
theorem coprime_unitPotential (hp : 2 ≤ p) (hw : 2 ≤ w) {shift : ℕ} (h : Nat.Coprime shift w) :
    (graph p w shift).UnitPotential (fun i => -(distance shift i : ℤ)) := by
  intro t
  have he := edges hp shift t
  split_ifs at he
  · simp [he.1, he.2, distance_at_tail]
  · have hd := distance_regular hw h ((graph p w shift).head t)
    rw [← he] at hd
    dsimp only
    omega

theorem coprime_cost_bound (hp : 2 ≤ p) (hw : 2 ≤ w) {shift : ℕ}
    (h : Nat.Coprime shift w) {f : Fin (p + w) → ℤ}
    (hf : (graph p w shift).Feasible (offsetDemand p w shift) f) :
    (p - 1 : ℤ) * (w - 1 : ℤ) ≤ Graph.cost f := by
  have hsum := (graph p w shift).potential_lower_bound hf (fun i => -(distance shift i : ℤ))
    (coprime_unitPotential hp hw h)
  rw [demand_pairing hp hw, distance_at_tail, distance_at_last h,
    show ((w - 1 : ℕ) : ℤ) = (w - 1 : ℤ) by omega] at hsum
  have hn : (0 : ℤ) ≤ distance shift (0 : Fin w) := Int.natCast_nonneg _
  simp only [Nat.cast_zero, neg_zero, mul_zero, zero_sub] at hsum
  linarith


/-- The original position vector from Lemma 6.1, read as an integral flow. -/
def attainingVector (p w : ℕ) (t : Fin (p + w)) : ℤ :=
  if p ≤ t.val ∧ t.val + 1 < p + w then (p - 1 : ℤ) else 0

def regularLabel (p w : ℕ) (i : Fin w) : Fin (p + w) :=
  ⟨p + i.val, by have := i.isLt; omega⟩

theorem regular_label_endpoints (hp : 2 ≤ p) (shift : ℕ) (i : Fin w) :
    (graph p w shift).head (regularLabel p w i) = i ∧
    (graph p w shift).tail (regularLabel p w i) = cycAdd i shift := by
  change gapIndex w (leftWord p w) (regularLabel p w i) = i ∧
    cycAdd (gapIndex w (rightWord p w) (regularLabel p w i)) shift = cycAdd i shift
  have hl : (regularLabel p w i).val = p + i.val := rfl
  simp [gap_left hp, gap_right, hl, show ¬ p + i.val < p - 1 by omega]

private theorem regular_walk (hp : 2 ≤ p) (shift : ℕ) (b : Fin w) (k : ℕ) :
    ∃ q : @Quiver.Path (Fin w) (graph p w shift).forward (cycAdd b (k * shift)) b,
      @Quiver.Path.length _ (graph p w shift).forward _ _ q = k := by
  let _ : Quiver (Fin w) := (graph p w shift).forward
  induction k with
  | zero =>
    rw [Nat.zero_mul, cycAdd_zero]
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    let j := cycAdd b (k * shift)
    have he := regular_label_endpoints hp shift j
    have ht : cycAdd j shift = cycAdd b ((k + 1) * shift) := by
      rw [Nat.succ_mul, ← cycAdd_assoc]
    let e : @Quiver.Hom (Fin w) (graph p w shift).forward (cycAdd b ((k + 1) * shift)) j :=
      ⟨regularLabel p w j, he.2.trans ht, he.1⟩
    exact ⟨e.toPath.comp q, by rw [Quiver.Path.length_comp, Quiver.Path.length_toPath, hq, Nat.add_comm]⟩

private theorem coprime_regular_walk (hp : 2 ≤ p) {shift : ℕ} (h : Nat.Coprime shift w)
    (a b : Fin w) :
    ∃ q : @Quiver.Path (Fin w) (graph p w shift).forward a b,
      @Quiver.Path.length _ (graph p w shift).forward _ _ q = (((a.val : ZMod w) - (b.val : ZMod w)) * (shift : ZMod w)⁻¹).val := by
  let c := ((a.val : ZMod w) - (b.val : ZMod w)) * (shift : ZMod w)⁻¹
  have hmul' : ((c.val * shift : ℕ) : ZMod w) = (a.val : ZMod w) - (b.val : ZMod w) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    dsimp [c]
    rw [mul_assoc, mul_comm ((shift : ZMod w)⁻¹), ZMod.coe_mul_inv_eq_one _ h, mul_one]
  have hstart : cycAdd b (c.val * shift) = a := by
    have hcast : (((cycAdd b (c.val * shift)).val : ℕ) : ZMod w) = (a.val : ZMod w) := by
      rw [cast_cycAdd, hmul']
      ring
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (cycAdd b (c.val * shift)).isLt,
      ZMod.val_natCast_of_lt a.isLt] using congrArg ZMod.val hcast
  change ∃ q : @Quiver.Path (Fin w) (graph p w shift).forward a b,
    @Quiver.Path.length _ (graph p w shift).forward _ _ q = c.val
  rw [← hstart]
  exact regular_walk hp shift b c.val

private theorem path_potential_bound {V E : Type*} {G : Graph V E} {φ : V → ℤ}
    (hφ : G.UnitPotential φ) {a b : V} (q : @Quiver.Path V G.forward a b) :
    φ b - φ a ≤ (@Quiver.Path.length V G.forward _ _ q : ℤ) := by
  let _ : Quiver V := G.forward
  induction q with
  | nil => simp
  | @cons c d q e ih =>
    have he := hφ e.val
    rw [e.property.1, e.property.2] at he
    simp only [Quiver.Path.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem shift_one_succ {m : ℕ} (i : Fin m) :
    cycAdd i.castSucc 1 = i.succ := by
  apply Fin.ext
  rw [cycAdd_val, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt]
  exact i.succ.isLt

omit [NeZero w] in
private theorem shiftedLast_one : shiftedLast (w + 1) 1 = 0 := by
  apply Fin.ext
  simp [shiftedLast, lastGap, cycAdd_val]

private theorem sum_attaining {m : ℕ} (a : Fin (p + (m + 1)) → ℤ) :
    ∑ t, attainingVector p (m + 1) t * a t =
      (p - 1 : ℤ) * ∑ i : Fin m, a (regularLabel p (m + 1) i.castSucc) := by
  classical
  let s := univ.filter (fun t : Fin (p + (m + 1)) =>
    p ≤ t.val ∧ t.val + 1 < p + (m + 1))
  let l (i : Fin m) := regularLabel p (m + 1) i.castSucc
  have hl (i : Fin m) : (l i).val = p + i.val := rfl
  have hinj : Function.Injective l := by
    intro i j hij
    have hv := congrArg Fin.val hij
    rw [hl, hl] at hv
    exact Fin.ext (by omega)
  have hs : s = univ.image l := by
    ext t
    simp only [s, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨ht₁, ht₂⟩
      let i : Fin m := ⟨t.val - p, by omega⟩
      exact ⟨i, Fin.ext (by rw [hl]; dsimp [i]; omega)⟩
    · rintro ⟨i, rfl⟩
      rw [hl]
      have := i.isLt
      omega
  simp only [attainingVector, ite_mul, zero_mul, ← sum_filter]
  change (∑ t ∈ s, (p - 1 : ℤ) * a t) = _
  rw [← mul_sum, hs, sum_image hinj.injOn]

theorem attaining_cost :
    Graph.cost (attainingVector p w) = (p - 1 : ℤ) * (w - 1 : ℤ) := by
  cases w with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    dsimp only [Graph.cost]
    have h := sum_attaining (p := p) (m := m) (fun _ => 1)
    simpa using h

private theorem attaining_feasible_succ {m : ℕ} (hp : 2 ≤ p) (hw : 2 ≤ m + 1) :
    (graph p (m + 1) 1).Feasible (offsetDemand p (m + 1) 1) (attainingVector p (m + 1)) := by
  refine ⟨fun t => ?_, ?_⟩
  · unfold attainingVector
    split_ifs <;> omega
  · ext i
    let G := graph p (m + 1) 1
    let f := attainingVector p (m + 1)
    let φ (j : Fin (m + 1)) := unitAt i j
    have eval (b : Fin (m + 1) → ℤ) : ∑ j, b j * φ j = b i := by
      simp [φ, unitAt, mul_ite]
    have hφ :
        (∑ j : Fin m, (φ j.castSucc - φ j.succ)) = φ 0 - φ (Fin.last m) := by
      have h₀ := Fin.sum_univ_succ φ
      have h₁ := Fin.sum_univ_castSucc φ
      rw [sum_sub_distrib]
      linarith only [h₀, h₁]
    have hsum := G.sum_balance_mul f φ
    rw [eval] at hsum
    change G.balance f i = _
    rw [hsum]
    change (∑ t, attainingVector p (m + 1) t *
      (φ ((graph p (m + 1) 1).head t) - φ ((graph p (m + 1) 1).tail t))) = _
    rw [sum_attaining]
    simp_rw [(regular_label_endpoints hp 1 _).1, (regular_label_endpoints hp 1 _).2,
      shift_one_succ]
    rw [hφ, exact_demand hp hw, shiftedLast_one, show lastGap (m + 1) = Fin.last m from
      Fin.ext (by simp [lastGap])]
    have hsym (j : Fin (m + 1)) : φ j = unitAt j i := by simp [φ, unitAt, eq_comm]
    rw [hsym, hsym]
    ring

theorem attaining_feasible (hp : 2 ≤ p) (hw : 2 ≤ w) :
    (graph p w 1).Feasible (offsetDemand p w 1) (attainingVector p w) := by
  cases w with
  | zero => omega
  | succ m => exact attaining_feasible_succ hp hw

/-- Minimum across all offsets, expressed by a uniform lower bound and a feasible witness. -/
theorem exact_minimum (hp : 2 ≤ p) (hw : 2 ≤ w) :
    (∀ (shift : ℕ) (f : Fin (p + w) → ℤ),
      (graph p w shift).Feasible (offsetDemand p w shift) f →
        (p - 1 : ℤ) * (w - 1 : ℤ) ≤ Graph.cost f) ∧
    (graph p w 1).Feasible (offsetDemand p w 1) (attainingVector p w) ∧
    Graph.cost (attainingVector p w) = (p - 1 : ℤ) * (w - 1 : ℤ) ∧
    0 < (p - 1 : ℤ) * (w - 1 : ℤ) := by
  refine ⟨?_, attaining_feasible hp hw, attaining_cost, mul_pos (by omega) (by omega)⟩
  intro shift f hf
  by_cases hc : Nat.Coprime shift w
  · exact coprime_cost_bound hp hw hc hf
  · exact ((noncoprime_infeasible hp hw hc) ⟨f, hf⟩).elim

end Kawabe.CyclicGapOrder.LowerFamily
