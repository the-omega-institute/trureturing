/- GID: D5/S3/Combinatorics/GroupWords/IdentityProductBracelets
   generality: G
   mirror-B: D5/B/S3/Combinatorics/GroupWords/IdentityProductBracelets
   mirror-E: none(waiver:audit-open-39511)
   anchors: []
   utility: none
   digest: The dihedral group order times the identity-product orbit count equals a totient divisor sum plus the reflection contribution. -/

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Dihedral orbits of identity-product words

Grinberg and Mao ask for this orbit count in arXiv:2405.08937v1 §9 and
arXiv:2405.08937v4 §11. The rotation count uses their repeated-block argument.
The reflections reverse the order and invert every entry.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.GroupWords.IdentityProductBracelets

open Function
open scoped BigOperators

universe u
variable {G : Type u} [Group G]

/-- Length-`n` words with ordered product one. -/
abbrev Word (G : Type u) [Group G] (n : ℕ) :=
  { l : List G // l.length = n ∧ l.prod = 1 }

private def revInv (l : List G) : List G := (l.map Inv.inv).reverse

@[simp] private theorem length_revInv (l : List G) : (revInv l).length = l.length := by
  simp [revInv]

@[simp] private theorem prod_revInv (l : List G) : (revInv l).prod = l.prod⁻¹ :=
  (List.prod_inv_reverse l).symm

@[simp] private theorem revInv_revInv (l : List G) : revInv (revInv l) = l := by
  simp [revInv, List.map_reverse]

private theorem revInv_rotate (l : List G) (k : ℕ) :
    revInv (l.rotate k) = (revInv l).rotate (l.length - k % l.length) := by
  simp [revInv, List.map_rotate, List.reverse_rotate]

private theorem prod_rotate_eq_one (l : List G) (h : l.prod = 1) (k : ℕ) :
    (l.rotate k).prod = 1 := by
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append]
  have aux : (l.take (k % l.length)).prod * (l.drop (k % l.length)).prod = 1 := by
    rw [← List.prod_append, List.take_append_drop, h]
  rw [eq_inv_of_mul_eq_one_left aux, mul_inv_cancel]

private def rotate {n : ℕ} (k : ℕ) (w : Word G n) : Word G n :=
  ⟨w.val.rotate k, by simp [w.property.1], prod_rotate_eq_one w.val w.property.2 k⟩

private def reflect {n : ℕ} (w : Word G n) : Word G n :=
  ⟨revInv w.val, by simp [w.property.1], by simp [w.property.2]⟩

@[simp] private theorem rotate_zero {n : ℕ} (w : Word G n) : rotate 0 w = w := by
  apply Subtype.ext
  exact List.rotate_zero _

@[simp] private theorem reflect_reflect {n : ℕ} (w : Word G n) :
    reflect (reflect w) = w := Subtype.ext (revInv_revInv _)

private theorem rotate_rotate {n : ℕ} (a b : ℕ) (w : Word G n) :
    rotate a (rotate b w) = rotate (b + a) w := Subtype.ext (List.rotate_rotate ..)

private theorem rotate_mod {n : ℕ} (a : ℕ) (w : Word G n) :
    rotate (a % n) w = rotate a w := by
  apply Subtype.ext
  simpa only [rotate, w.property.1] using List.rotate_mod w.val a

private theorem reflect_rotate {n : ℕ} [NeZero n] (a : ZMod n) (w : Word G n) :
    reflect (rotate a.val w) = rotate (-a).val (reflect w) := by
  apply Subtype.ext
  change revInv (w.val.rotate a.val) = (revInv w.val).rotate (-a).val
  rw [revInv_rotate, w.property.1, Nat.mod_eq_of_lt (ZMod.val_lt a)]
  by_cases ha : a = 0
  · subst a
    have hlen : (revInv w.val).length = n := (length_revInv _).trans w.property.1
    simpa only [neg_zero, ZMod.val_zero, Nat.sub_zero, List.rotate_zero, hlen] using
      List.rotate_length (revInv w.val)
  · let : NeZero a := ⟨ha⟩
    rw [ZMod.val_neg_of_ne_zero]

private theorem rotate_zmod_add {n : ℕ} [NeZero n] (a b : ZMod n) (w : Word G n) :
    rotate a.val (rotate b.val w) = rotate (a + b).val w := by
  rw [rotate_rotate, ZMod.val_add, rotate_mod, Nat.add_comm]

/-- Rotations and reverse-and-invert reflections on identity-product words. -/
instance {n : ℕ} [NeZero n] : MulAction (DihedralGroup n) (Word G n) where
  smul g w := match g with
    | .r k => rotate k.val w
    | .sr k => rotate (-k).val (reflect w)
  one_smul w := by
    change rotate (0 : ZMod n).val w = w
    simp
  mul_smul g h w := by
    cases g <;> cases h <;> simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    · exact (rotate_zmod_add ..).symm
    · change rotate (-( _ - _ : ZMod n)).val (reflect w) =
        rotate _ (rotate _ (reflect w))
      rw [rotate_zmod_add]
      congr 2
      abel
    · change rotate (-( _ + _ : ZMod n)).val (reflect w) =
        rotate _ (reflect (rotate _ w))
      rw [reflect_rotate, rotate_zmod_add]
      congr 2
      abel
    · change rotate (_ - _ : ZMod n).val w =
        rotate _ (reflect (rotate _ (reflect w)))
      rw [reflect_rotate, reflect_reflect, rotate_zmod_add]
      congr 2
      abel

private def listOfLengthEquiv (G : Type u) (n : ℕ) :
    { l : List G // l.length = n } ≃ (Fin n → G) where
  toFun l i := l.val[i.val]'(by simpa only [l.property] using i.isLt)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv l := by
    apply Subtype.ext
    exact List.ext_getElem (by simp [l.property]) (by simp)
  right_inv f := by
    funext i
    simp

instance [Finite G] (n : ℕ) : Finite (Word G n) :=
  Finite.of_injective
    (fun w => listOfLengthEquiv G n ⟨w.val, w.property.1⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun l : { l : List G // l.length = n } => l.val)
      ((listOfLengthEquiv G n).injective h)))

omit [Group G] in
private theorem iterate_rotate (k : ℕ) (l : List G) :
    (fun l : List G => l.rotate 1)^[k] l = l.rotate k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, List.rotate_rotate]

omit [Group G] in
private theorem rotate_gcd_iff (l : List G) (k : ℕ) :
    l.rotate k = l ↔ l.rotate (l.length.gcd k) = l := by
  have period (j : ℕ) : IsPeriodicPt (fun l : List G => l.rotate 1) j l ↔ l.rotate j = l := by
    simp only [IsPeriodicPt, IsFixedPt, iterate_rotate]
  rw [← period, ← period]
  rw [isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_iff_minimalPeriod_dvd, Nat.dvd_gcd_iff]
  simp [(period l.length).mpr (List.rotate_length l) |>.minimalPeriod_dvd]

private def repeatBlock (u : List G) : ℕ → List G
  | 0 => []
  | m + 1 => u ++ repeatBlock u m

omit [Group G] in
@[simp] private theorem repeatBlock_length (u : List G) (m : ℕ) :
    (repeatBlock u m).length = u.length * m := by
  induction m with
  | zero => simp [repeatBlock]
  | succ m ih => simp [repeatBlock, ih, Nat.mul_succ, Nat.add_comm]

@[simp] private theorem repeatBlock_prod (u : List G) (m : ℕ) :
    (repeatBlock u m).prod = u.prod ^ m := by
  induction m with
  | zero => simp [repeatBlock]
  | succ m ih => simp [repeatBlock, ih, pow_succ']

omit [Group G] in
private theorem index_congr (l : List G) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (e : i = j) : l[i] = l[j] := by
  subst j
  rfl

omit [Group G] in
private theorem repeatBlock_get (u : List G) (m i : ℕ) (h : i < (repeatBlock u m).length)
    (hu : 0 < u.length) :
    (repeatBlock u m)[i] = u[i % u.length]'(Nat.mod_lt _ hu) := by
  induction m generalizing i with
  | zero => simp [repeatBlock] at h
  | succ m ih =>
    simp only [repeatBlock] at h ⊢
    by_cases hi : i < u.length
    · rw [List.getElem_append_left hi]
      exact index_congr u hi _ (Nat.mod_eq_of_lt hi).symm
    · rw [List.getElem_append_right (Nat.le_of_not_gt hi), ih]
      have eq : (i - u.length) % u.length = i % u.length := by
        conv_rhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_gt hi)]
        simp
      exact index_congr u _ _ eq

omit [Group G] in
private theorem rotate_period_get (l : List G) (d : ℕ) (hd : 0 < d)
    (h : l.rotate d = l) (i : ℕ) (hi : i < l.length) :
    l[i] = l[i % d]'(lt_of_le_of_lt (Nat.mod_le _ _) hi) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hid : i < d
    · simp [Nat.mod_eq_of_lt hid]
    · have hdi : d ≤ i := by omega
      have hlt : i - d < l.length := by omega
      have hidx : (i - d + d) % l.length = i := by rw [Nat.sub_add_cancel hdi, Nat.mod_eq_of_lt hi]
      have hr : (l.rotate d)[i-d]'(by simpa using hlt) = l[i] := by
        rw [List.getElem_rotate]
        exact index_congr l _ _ hidx
      have hsame : l[i-d]'hlt = l[i] := by simpa only [h] using hr
      rw [← hsame, ih (i-d) (by omega) hlt]
      apply index_congr l
      conv_rhs => rw [← Nat.sub_add_cancel hdi]
      simp

omit [Group G] in
private theorem rotate_period_repeatBlock (l : List G) (d m : ℕ)
    (hd : 0 < d) (hlen : l.length = d * m) (hm : 0 < m) (h : l.rotate d = l) :
    repeatBlock (l.take d) m = l := by
  have hsize : (l.take d).length = d := by
    rw [List.length_take, min_eq_left]
    exact hlen ▸ Nat.le_mul_of_pos_right _ hm
  apply List.ext_getElem
  · simp [hsize, hlen]
  · intro i hi hit
    rw [repeatBlock_get _ _ _ hi (by simpa [hsize]), List.getElem_take]
    exact (index_congr l _ _ (by rw [hsize])).trans (rotate_period_get l d hd h i hit).symm

omit [Group G] in
private theorem rotate_repeatBlock (u : List G) (m : ℕ) :
    (repeatBlock u m).rotate u.length = repeatBlock u m := by
  induction m with
  | zero => simp [repeatBlock]
  | succ m ih =>
    rw [repeatBlock, List.rotate_append_length_eq]
    clear ih
    induction m with
    | zero => simp [repeatBlock]
    | succ m ih => simpa [repeatBlock, List.append_assoc] using congrArg (u ++ ·) ih

/-- The set of group elements whose given power is one. -/
abbrev Torsion (G : Type u) [Group G] (e : ℕ) := { g : G // g ^ e = 1 }

private def rotationBlockEquiv {n : ℕ} [NeZero n] (k : ZMod n) :
    MulAction.fixedBy (Word G n) (DihedralGroup.r k) ≃
      { u : List G // u.length = n.gcd k.val ∧ u.prod ^ (n / n.gcd k.val) = 1 } := by
  let d := n.gcd k.val
  let m := n / d
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hn' : d * m = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm : 0 < m := Nat.div_pos (Nat.gcd_le_left _ hn) hd
  have period (w : Word G n) : (DihedralGroup.r k) • w = w ↔ w.val.rotate d = w.val := by
    change rotate k.val w = w ↔ w.val.rotate d = w.val
    rw [Subtype.ext_iff]
    simpa only [rotate, w.property.1] using rotate_gcd_iff w.val k.val
  have reconstruct (w : MulAction.fixedBy (Word G n) (DihedralGroup.r k)) :
      repeatBlock (w.val.val.take d) m = w.val.val :=
    rotate_period_repeatBlock _ d m hd (w.val.property.1.trans hn'.symm) hm
      ((period _).mp w.property)
  have take_repeat (u : List G) (hu : u.length = d) :
      (repeatBlock u m).take d = u := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [hj, repeatBlock, ← hu, List.take_left]
  refine
    { toFun := fun w => ⟨w.val.val.take d, ?_, ?_⟩
      invFun := fun u => ⟨⟨repeatBlock u.val m, ?_, ?_⟩, ?_⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (reconstruct w))
      right_inv := fun u => Subtype.ext (take_repeat u.val u.property.1) }
  · rw [List.length_take, w.val.property.1, min_eq_left (Nat.gcd_le_left _ hn)]
  · change (w.val.val.take d).prod ^ m = 1
    rw [← repeatBlock_prod, reconstruct, w.val.property.2]
  · rw [repeatBlock_length, u.property.1, hn']
  · exact (repeatBlock_prod _ _).trans u.property.2
  · apply (period _).mpr
    change (repeatBlock u.val m).rotate d = repeatBlock u.val m
    simpa only [u.property.1] using rotate_repeatBlock u.val m

private def blockProductEquiv (d e : ℕ) (hd : 0 < d) :
    { u : List G // u.length = d ∧ u.prod ^ e = 1 } ≃
      { l : List G // l.length = d - 1 } × Torsion G e := by
  have hsplit (u : List G) (hu : u.length = d) :
      u.take (d - 1) ++ [u.getLast (List.length_pos_iff.mp (hu ▸ hd))] = u := by
    have h := List.dropLast_append_getLast (List.length_pos_iff.mp (hu ▸ hd))
    rw [List.dropLast_eq_take] at h
    have e : u.length - 1 = d - 1 := congrArg (· - 1) hu
    rwa [e] at h
  have length_take (u : List G) (hu : u.length = d) :
      (u.take (d - 1)).length = d - 1 := by simp [hu]
  refine
    { toFun := fun u => (⟨u.val.take (d - 1), length_take _ u.property.1⟩,
        ⟨u.val.prod, u.property.2⟩)
      invFun := fun x => ⟨x.1.val ++ [x.1.val.prod⁻¹ * x.2.val], ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · simp only [List.length_append, List.length_singleton]
    have hx := x.1.property
    omega
  · simpa [List.prod_append, ← mul_assoc] using x.2.property
  · intro u
    apply Subtype.ext
    change u.val.take (d - 1) ++ [(u.val.take (d - 1)).prod⁻¹ * u.val.prod] = u.val
    have hs := hsplit u.val u.property.1
    have hp := congrArg List.prod hs
    simp only [List.prod_append, List.prod_singleton] at hp
    rw [← hp, inv_mul_cancel_left, hs]
  · intro x
    apply Prod.ext
    · apply Subtype.ext
      change (x.1.val ++ [_]).take (d - 1) = x.1.val
      simpa only [x.1.property] using
        (List.take_left (l₁ := x.1.val) (l₂ := [x.1.val.prod⁻¹ * x.2.val]))
    · apply Subtype.ext
      simp [List.prod_append, ← mul_assoc]

private theorem card_rotation {n : ℕ} [NeZero n] [Finite G] (k : ZMod n) :
    Nat.card (MulAction.fixedBy (Word G n) (DihedralGroup.r k)) =
      Nat.card (Torsion G (n / n.gcd k.val)) * Nat.card G ^ (n.gcd k.val - 1) := by
  have hd : 0 < n.gcd k.val := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [Nat.card_congr ((rotationBlockEquiv (G := G) k).trans (blockProductEquiv _ _ hd)),
    Nat.card_prod, Nat.card_congr (listOfLengthEquiv G _), Nat.card_fun, Nat.card_fin, Nat.mul_comm]

@[simp] private theorem revInv_append (l r : List G) :
    revInv (l ++ r) = revInv r ++ revInv l := by simp [revInv]

omit [Group G] in
private theorem split_even (l : List G) (m : ℕ) (h : l.length = 2 * m) :
    ∃ u v : List G, u.length = m ∧ v.length = m ∧ l = u ++ v := by
  exact ⟨l.take m, l.drop m, by simp [h]; omega, by simp [h]; omega,
    (List.take_append_drop m l).symm⟩

omit [Group G] in
private theorem split_odd (l : List G) (m : ℕ) (h : l.length = 2 * m + 1) :
    ∃ (u : List G) (a : G) (v : List G), u.length = m ∧ v.length = m ∧
      l = u ++ [a] ++ v := by
  have hd : (l.drop m).length = m + 1 := by simp [h]; omega
  have ht : (l.take m).length = m := by simp [h]; omega
  have hs := List.take_append_drop m l
  cases he : l.drop m with
  | nil => simp [he] at hd
  | cons a v =>
    exact ⟨l.take m, a, v, ht, by simpa only [he, List.length_cons, Nat.add_right_cancel_iff]
      using hd, by simpa only [he, List.append_assoc, List.singleton_append] using hs.symm⟩

private theorem reflect_even_shape (l : List G) (m : ℕ) (hl : l.length = 2 * m)
    (h : revInv l = l) :
    l = l.take m ++ revInv (l.take m) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := split_even l m hl
  rw [revInv_append] at h
  have hv' := List.append_inj_right h (by simp [hu, hv])
  simpa only [← hu, List.take_left] using congrArg (u ++ ·) hv'.symm

private theorem reflect_odd_shape (l : List G) (m : ℕ) (hl : l.length = 2 * m + 1)
    (h : revInv l = l) :
    ∃ a : G, a⁻¹ = a ∧ l = l.take m ++ [a] ++ revInv (l.take m) := by
  obtain ⟨u, a, v, hu, hv, rfl⟩ := split_odd l m hl
  simp only [revInv_append, (show ∀ a : G, revInv [a] = [a⁻¹] from fun _ => rfl),
    ← List.append_assoc] at h
  obtain ⟨hprefix, hsuffix⟩ := List.append_inj h (by simp [hu, hv])
  obtain ⟨_, ha⟩ := List.append_inj hprefix (by simp [hu, hv])
  have ht : List.take m (u ++ [a] ++ v) = u := by
    simpa only [hu, List.append_assoc] using (List.take_left (l₁ := u) (l₂ := [a] ++ v))
  exact ⟨a, List.singleton_inj.mp ha, by rw [ht, hsuffix]⟩

private theorem sr_zero_eq {n : ℕ} [NeZero n] (w : Word G n) :
    DihedralGroup.sr (0 : ZMod n) • w = reflect w := by
  change rotate (- (0 : ZMod n)).val (reflect w) = reflect w
  simp

private theorem card_reflect_even (m : ℕ) [NeZero (2 * m)] [Finite G] :
    Nat.card (MulAction.fixedBy (Word G (2 * m)) (DihedralGroup.sr (0 : ZMod (2 * m)))) =
      Nat.card G ^ m := by
  let E : MulAction.fixedBy (Word G (2 * m)) (DihedralGroup.sr (0 : ZMod (2 * m))) ≃
      { u : List G // u.length = m } :=
    { toFun := fun w => ⟨w.val.val.take m, by simp [w.val.property.1]; omega⟩
      invFun := fun u => ⟨⟨u.val ++ revInv u.val, by simp [u.property, two_mul], by simp⟩,
        by
          rw [MulAction.mem_fixedBy, sr_zero_eq]
          apply Subtype.ext
          simp [reflect]⟩
      left_inv := fun w => by
        have h := MulAction.mem_fixedBy.mp w.property
        rw [sr_zero_eq] at h
        exact Subtype.ext (Subtype.ext (reflect_even_shape _ _ w.val.property.1
          (congrArg Subtype.val h)).symm)
      right_inv := fun u => Subtype.ext (by
        simpa only [u.property] using (List.take_left (l₁ := u.val) (l₂ := revInv u.val))) }
  rw [Nat.card_congr (E.trans (listOfLengthEquiv G m)), Nat.card_fun, Nat.card_fin]

private theorem card_reflect_odd (m : ℕ) [NeZero (2 * m + 1)] [Finite G] :
    Nat.card (MulAction.fixedBy (Word G (2 * m + 1)) (DihedralGroup.sr (0 : ZMod (2 * m + 1)))) =
      Nat.card G ^ m := by
  let E : MulAction.fixedBy (Word G (2 * m + 1)) (DihedralGroup.sr (0 : ZMod (2 * m + 1))) ≃
      { u : List G // u.length = m } :=
    { toFun := fun w => ⟨w.val.val.take m, by simp [w.val.property.1]; omega⟩
      invFun := fun u => ⟨⟨u.val ++ [1] ++ revInv u.val, by simp [u.property]; omega,
          by simp⟩,
        by
          rw [MulAction.mem_fixedBy, sr_zero_eq]
          apply Subtype.ext
          simp only [reflect, revInv_append, (show ∀ a : G, revInv [a] = [a⁻¹] from fun _ => rfl),
            inv_one, revInv_revInv, List.append_assoc]⟩
      left_inv := fun w => by
        have h := MulAction.mem_fixedBy.mp w.property
        rw [sr_zero_eq] at h
        obtain ⟨a, _, ha⟩ := reflect_odd_shape _ _ w.val.property.1 (congrArg Subtype.val h)
        have hp := w.val.property.2
        rw [ha] at hp
        simp only [List.prod_append, List.prod_singleton, prod_revInv] at hp
        have : a = 1 := by
          have e := congrArg (fun x => (w.val.val.take m).prod⁻¹ * x *
            (w.val.val.take m).prod) hp
          simpa [mul_assoc] using e
        subst a
        exact Subtype.ext (Subtype.ext ha.symm)
      right_inv := fun u => Subtype.ext (by
        simpa only [u.property, List.append_assoc] using
          (List.take_left (l₁ := u.val) (l₂ := [1] ++ revInv u.val))) }
  rw [Nat.card_congr (E.trans (listOfLengthEquiv G m)), Nat.card_fun, Nat.card_fin]

private theorem reflect_one_iff {n : ℕ} [NeZero n] (hn : 1 < n) (w : Word G n) :
    DihedralGroup.sr (1 : ZMod n) • w = w ↔ revInv w.val = w.val.rotate 1 := by
  have hval : (1 : ZMod n).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt hn
  have h : DihedralGroup.sr (1 : ZMod n) • w = w ↔
      reflect w = rotate (1 : ZMod n).val w := by
    change rotate (-(1 : ZMod n)).val (reflect w) = w ↔ _
    constructor
    · intro he
      have e := congrArg (rotate (1 : ZMod n).val) he
      rwa [rotate_zmod_add, add_neg_cancel, ZMod.val_zero, rotate_zero] at e
    · intro he
      rw [he, rotate_zmod_add, neg_add_cancel, ZMod.val_zero, rotate_zero]
  simpa only [hval, Subtype.ext_iff, reflect, rotate] using h

private theorem revInv_cons (a : G) (v : List G) :
    revInv (a :: v) = revInv v ++ [a⁻¹] :=
  revInv_append [a] v

private theorem reflect_cons_iff (a : G) (v : List G) :
    revInv (a :: v) = (a :: v).rotate 1 ↔ revInv v = v ∧ a⁻¹ = a := by
  simp only [revInv_cons, List.rotate_cons_succ, List.rotate_zero]
  constructor
  · intro h
    obtain ⟨hv, ha⟩ := List.append_inj h (length_revInv _)
    exact ⟨hv, List.singleton_inj.mp ha⟩
  · rintro ⟨hv, ha⟩
    rw [hv, ha]

private theorem square_eq_one_of_inv_eq (a : G) (h : a⁻¹ = a) : a ^ 2 = 1 := by
  calc
    a ^ 2 = a⁻¹ * a := by rw [pow_two, h]
    _ = 1 := inv_mul_cancel _

/-- Fixed points of the reflection with two fixed positions in length `2 * (j + 1)`. -/
private theorem card_reflect_two_fixed (j : ℕ) [NeZero (2 * (j + 1))] [Finite G] :
    Nat.card (MulAction.fixedBy (Word G (2 * (j + 1)))
      (DihedralGroup.sr (1 : ZMod (2 * (j + 1))))) =
      Nat.card (Torsion G 2) * Nat.card G ^ j := by
  let n := 2 * (j + 1)
  have hn : 1 < n := by dsimp [n]; omega
  let Fixed := MulAction.fixedBy (Word G n) (DihedralGroup.sr (1 : ZMod n))
  let out (a : G) (u : List G) : List G :=
    a :: (u ++ [u.prod⁻¹ * a⁻¹ * u.prod] ++ revInv u)
  have out_tail (a : G) (u : List G) (hu : u.length = j) :
      (out a u).tail.take j = u := by
    simpa only [out, List.tail_cons, hu, List.append_assoc] using
      (List.take_left (l₁ := u) (l₂ := [u.prod⁻¹ * a⁻¹ * u.prod] ++ revInv u))
  have head_inv (a : G) (ha : a ^ 2 = 1) : a⁻¹ = a :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using ha)
  have out_member (a : Torsion G 2) (u : { u : List G // u.length = j }) :
      ∃ w : Fixed, w.val.val = out a.val u.val := by
    have hlen : (out a.val u.val).length = n := by simp [out, n, u.property]; omega
    have hprod : (out a.val u.val).prod = 1 := by
      simp [out, List.prod_append, mul_assoc]
    refine ⟨⟨⟨out a.val u.val, hlen, hprod⟩, ?_⟩, rfl⟩
    apply (reflect_one_iff hn _).mpr
    apply (reflect_cons_iff _ _).mpr
    refine ⟨?_, head_inv a.val a.property⟩
    have ha := head_inv a.val a.property
    simp only [revInv_append, (show ∀ a : G, revInv [a] = [a⁻¹] from fun _ => rfl),
      revInv_revInv, List.append_assoc, mul_inv_rev, inv_inv]
    rw [ha, mul_assoc]
  have hnonempty (l : List G) (hlen : l.length = n) : l ≠ [] := by
    apply List.length_pos_iff.mp
    rw [hlen]
    omega
  have reconstruct (l : List G) (hlen : l.length = n) (hprod : l.prod = 1)
      (hf : revInv l = l.rotate 1) :
      (l.head (hnonempty l hlen)) ^ 2 = 1 ∧
      out (l.head (hnonempty l hlen)) (l.tail.take j) = l := by
    cases l with
    | nil => simp [n] at hlen
    | cons a v =>
      have hvlen : v.length = 2 * j + 1 := by simp only [List.length_cons, n] at hlen; omega
      obtain ⟨hv, ha⟩ := (reflect_cons_iff a v).mp hf
      obtain ⟨b, _, hb⟩ := reflect_odd_shape v j hvlen hv
      let u := v.take j
      have hp : a * (u.prod * b * u.prod⁻¹) = 1 := by
        have h := congrArg (fun t => (a :: t).prod) hb
        rw [hprod] at h
        simpa only [List.prod_cons, List.prod_append, List.prod_singleton, prod_revInv, List.prod_nil, mul_one]
          using h.symm
      have he : b = u.prod⁻¹ * a⁻¹ * u.prod := by
        have h := congrArg (fun x => u.prod⁻¹ * (a⁻¹ * x) * u.prod) hp
        simpa [mul_assoc] using h
      exact ⟨square_eq_one_of_inv_eq a ha, congrArg (a :: ·) ((congrArg
        (fun x => u ++ [x] ++ revInv u) he.symm).trans hb.symm)⟩
  have reconstruct_fixed (w : Fixed) :=
    reconstruct w.val.val w.val.property.1 w.val.property.2
      ((reflect_one_iff hn w.val).mp w.property)
  let E : Fixed ≃ Torsion G 2 × { u : List G // u.length = j } :=
    { toFun := fun w => (⟨w.val.val.head (hnonempty _ w.val.property.1), (reconstruct_fixed w).1⟩,
        ⟨w.val.val.tail.take j, by
          have hlen := w.val.property.1
          simp [n, hlen]
          omega⟩)
      invFun := fun x => (out_member x.1 x.2).choose
      left_inv := fun w => Subtype.ext (Subtype.ext
        (((out_member _ _).choose_spec).trans (reconstruct_fixed w).2))
      right_inv := fun x => by
        apply Prod.ext <;> apply Subtype.ext
        · have h := (out_member x.1 x.2).choose_spec
          change List.head _ _ = x.1.val
          simp only [h, out, List.head_cons]
        · exact (congrArg (fun l : List G => l.tail.take j)
            (out_member x.1 x.2).choose_spec).trans (out_tail _ _ x.2.property) }
  rw [Nat.card_congr E, Nat.card_prod, Nat.card_congr (listOfLengthEquiv G _),
    Nat.card_fun, Nat.card_fin]

private def zmodIndices (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun k := ⟨k.val, k.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv := ZMod.natCast_zmod_val

open scoped Pointwise in
private theorem card_fixed_conj {n : ℕ} [NeZero n] (g h : DihedralGroup n) :
    Nat.card (MulAction.fixedBy (Word G n) (h * g * h⁻¹)) =
      Nat.card (MulAction.fixedBy (Word G n) g) := by
  rw [← MulAction.smul_fixedBy]
  exact (Nat.card_congr (Equiv.Set.image (fun w : Word G n => h • w) _
    (MulAction.toPerm h).injective)).symm

private theorem card_sr_add_double {n : ℕ} [NeZero n] (b c : ZMod n) :
    Nat.card (MulAction.fixedBy (Word G n) (DihedralGroup.sr (b + 2 * c))) =
      Nat.card (MulAction.fixedBy (Word G n) (DihedralGroup.sr b)) := by
  have he : DihedralGroup.r (-c) * DihedralGroup.sr b * (DihedralGroup.r (-c))⁻¹ =
      DihedralGroup.sr (b + 2 * c) := by
    rw [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r]
    congr 1
    rw [two_mul]
    abel
  rw [← he, card_fixed_conj]

private theorem sum_reflect_odd (m : ℕ) [NeZero (2 * m + 1)] [Finite G] :
    (∑ k : ZMod (2 * m + 1),
      Nat.card (MulAction.fixedBy (Word G (2 * m + 1)) (DihedralGroup.sr k))) =
      (2 * m + 1) * Nat.card G ^ m := by
  let n := 2 * m + 1
  have ho : Odd n := ⟨m, rfl⟩
  let u := ZMod.unitOfCoprime 2
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat)
  have hc : ∀ k : ZMod n, Nat.card (MulAction.fixedBy (Word G n) (DihedralGroup.sr k)) =
      Nat.card G ^ m := by
    intro k
    have e : (0 : ZMod n) + 2 * (↑u⁻¹ * k) = k := by
      rw [zero_add, ← show (↑u : ZMod n) = 2 from ZMod.coe_unitOfCoprime 2 _,
        Units.mul_inv_cancel_left]
    rw [← e, card_sr_add_double, card_reflect_odd]
  calc
    (∑ k : ZMod n, Nat.card (MulAction.fixedBy (Word G n) (DihedralGroup.sr k))) =
        ∑ _ : ZMod n, Nat.card G ^ m :=
      Finset.sum_congr rfl (fun k _ => hc k)
    _ = n * Nat.card G ^ m := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, Nat.nsmul_eq_mul]

private theorem sum_reflect_even (j : ℕ) [NeZero (2 * (j + 1))] [Finite G] :
    (∑ k : ZMod (2 * (j + 1)),
      Nat.card (MulAction.fixedBy (Word G (2 * (j + 1))) (DihedralGroup.sr k))) =
      (j + 1) * (Nat.card G ^ (j + 1) + Nat.card (Torsion G 2) * Nat.card G ^ j) := by
  let n := 2 * (j + 1)
  let f (k : ZMod n) := Nat.card (MulAction.fixedBy (Word G n) (DihedralGroup.sr k))
  let e : Fin (j + 1) × Fin 2 ≃ ZMod n :=
    finProdFinEquiv.trans ((finCongr (Nat.mul_comm (j + 1) 2)).trans (zmodIndices n))
  have he (i : Fin (j + 1)) (b : Fin 2) : e (i, b) = (b.val : ZMod n) + 2 * i.val := by
    change ((b.val + 2 * i.val : ℕ) : ZMod n) = _
    push_cast
    rfl
  change (∑ k, f k) = _
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  simp only [he, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, f,
    card_sr_add_double, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  rw [card_reflect_even (G := G) (j + 1), card_reflect_two_fixed (G := G) j]

/-- The rotation contribution to Burnside's numerator, indexed by the shift amount. -/
noncomputable def rotationContribution (G : Type u) [Group G] (n : ℕ) : ℕ :=
  ∑ k : Fin n, Nat.card (Torsion G (n / n.gcd k.val)) * Nat.card G ^ (n.gcd k.val - 1)

/-- The reflection contribution to Burnside's numerator, evaluated by parity. -/
noncomputable def reflectionContribution (G : Type u) [Group G] (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    (n / 2) * (Nat.card G ^ (n / 2) + Nat.card (Torsion G 2) * Nat.card G ^ (n / 2 - 1))
  else
    n * Nat.card G ^ ((n - 1) / 2)

private theorem sum_reflect {n : ℕ} [NeZero n] [Finite G] :
    (∑ k : ZMod n, Nat.card (MulAction.fixedBy (Word G n) (DihedralGroup.sr k))) =
      reflectionContribution G n := by
  have hn : n ≠ 0 := NeZero.ne n
  by_cases h : n % 2 = 0
  · have he : ∃ j, n = 2 * (j + 1) := ⟨n / 2 - 1, by omega⟩
    obtain ⟨j, rfl⟩ := he
    simpa [reflectionContribution] using sum_reflect_even (G := G) j
  · have he : n = 2 * (n / 2) + 1 := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, he⟩
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    have hhalf : (2 * m + 1 - 1) / 2 = m := by omega
    simpa only [reflectionContribution, hmod, ite_false, hhalf] using sum_reflect_odd (G := G) m

/-- The orbit count times the order of the dihedral group is the evaluated Burnside numerator. -/
private theorem card_orbits_mul {n : ℕ} [NeZero n] [Finite G] :
    Nat.card (Quotient (MulAction.orbitRel (DihedralGroup n) (Word G n))) * (2 * n) =
      rotationContribution G n + reflectionContribution G n := by
  let (g : DihedralGroup n) : Fintype (MulAction.fixedBy (Word G n) g) := Fintype.ofFinite _
  let : Fintype (Quotient (MulAction.orbitRel (DihedralGroup n) (Word G n))) := Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (DihedralGroup n) (Word G n)
  simp_rw [← Nat.card_eq_fintype_card] at h
  rw [DihedralGroup.nat_card] at h
  rw [← h, ← Equiv.sum_comp DihedralGroup.equivSum.symm, Fintype.sum_sum_type]
  change (∑ k : ZMod n, Nat.card (MulAction.fixedBy (Word G n) (DihedralGroup.r k))) +
    (∑ k : ZMod n, Nat.card (MulAction.fixedBy (Word G n) (DihedralGroup.sr k))) = _
  rw [sum_reflect, ← Equiv.sum_comp (zmodIndices n)]
  simp only [zmodIndices, Equiv.coe_fn_mk, card_rotation,
    ZMod.val_natCast_of_lt (Fin.isLt _), rotationContribution]

section DivisorNumerator

variable {n : ℕ} [NeZero n]

private theorem rotationRegroup (f : ℕ → ℕ) :
    (∑ t : ZMod n, f (addOrderOf t)) = ∑ d ∈ n.divisors, d.totient * f d := by
  classical
  have hm : ∀ x ∈ (Finset.univ : Finset (ZMod n)), addOrderOf x ∈ n.divisors := by
    intro x _
    exact Nat.mem_divisors.mpr
      ⟨by simpa only [ZMod.card] using (addOrderOf_dvd_card (x := x)), NeZero.ne n⟩
  refine (Finset.sum_fiberwise_of_maps_to hm (fun t => f (addOrderOf t))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : d ∣ Fintype.card (ZMod n) := by
    rw [ZMod.card]
    exact (Nat.mem_divisors.mp hd).1
  calc
    _ = ∑ _t ∈ ({t : ZMod n | addOrderOf t = d} : Finset (ZMod n)), f d := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    _ = _ := by simp [IsAddCyclic.card_addOrderOf_eq_totient hd']

private theorem rotationDivisors :
    rotationContribution G n =
      ∑ d ∈ n.divisors, d.totient *
        (Nat.card (Torsion G d) * Nat.card G ^ (n / d - 1)) := by
  classical
  let f (d : ℕ) := Nat.card (Torsion G d) * Nat.card G ^ (n / d - 1)
  rw [← rotationRegroup (n := n) f, ← (ZMod.finEquiv n).toEquiv.sum_comp]
  unfold rotationContribution
  apply Finset.sum_congr rfl
  intro k _
  have hcast : ZMod.finEquiv n k = (k.val : ZMod n) := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) k)]
      rfl
  change _ = f (addOrderOf (ZMod.finEquiv n k))
  rw [hcast, ZMod.addOrderOf_coe _ (NeZero.ne n)]
  unfold f
  rw [Nat.div_div_self (Nat.gcd_dvd_left n k.val) (NeZero.ne n)]

/-- The exact totient-divisor numerator for the identity-product bracelet count. -/
theorem card_orbits [Finite G] :
    (2 * n) * Nat.card (Quotient (MulAction.orbitRel (DihedralGroup n) (Word G n))) =
      (∑ d ∈ n.divisors, d.totient *
        (Nat.card (Torsion G d) * Nat.card G ^ (n / d - 1))) +
        reflectionContribution G n := by
  rw [Nat.mul_comm (2 * n), card_orbits_mul, rotationDivisors]

end DivisorNumerator

end D5.S3.Combinatorics.GroupWords.IdentityProductBracelets
