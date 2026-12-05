/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/TwoHeightCardinality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/TwoHeightCardinality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic]
   utility: none
   digest: Finite abelian groups with two heights satisfying the opposite-height support identity have order at most fourteen times one plus the upper height count. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic

namespace D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality

open Finset
open scoped BigOperators

noncomputable section

variable {G : Type*} [Fintype G] [AddCommGroup G]

private def mass (w : G → ℤ) : ℤ := ∑ x, w x

private def form (f w v : G → ℤ) : ℤ :=
  ∑ x, ∑ y, w x * (f (y - x) * v y)

private theorem form_add_left (f w v t : G → ℤ) :
    form f (fun x => w x + v x) t = form f w t + form f v t := by
  simp only [form, add_mul, sum_add_distrib]

private theorem form_add_right (f w v t : G → ℤ) :
    form f w (fun x => v x + t x) = form f w v + form f w t := by
  simp only [form, mul_add, sum_add_distrib]

private theorem form_scale_left (f w v : G → ℤ) (a : ℤ) :
    form f (fun x => a * w x) v = a * form f w v := by
  simp only [form, mul_assoc, Finset.mul_sum]

private theorem form_scale_right (f w v : G → ℤ) (a : ℤ) :
    form f w (fun x => a * v x) = a * form f w v := by
  simp only [form, ← mul_assoc, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

private theorem form_sub_kernel (f g w v : G → ℤ) :
    form (fun x => f x - g x) w v = form f w v - form g w v := by
  simp only [form, sub_mul, mul_sub, sum_sub_distrib]

private theorem form_symm (f w v : G → ℤ) (hf : ∀ z, f (-z) = f z) :
    form f w v = form f v w := by
  unfold form
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [← hf (y - x), neg_sub]
  ring

private theorem form_nonneg (f w v : G → ℤ) (hf : ∀ x, 0 ≤ f x)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x) : 0 ≤ form f w v :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hw x) (mul_nonneg (hf _) (hv y))

private theorem form_const_right (f w : G → ℤ) :
    form f w (fun _ => 1) = mass w * mass f := by
  classical
  unfold form
  simp only [mul_one, ← mul_sum]
  have hrow (x : G) : ∑ y, f (y - x) = mass f := by
    simp only [sub_eq_add_neg, mass]
    exact Equiv.sum_comp (Equiv.addRight (-x)) f
  simp_rw [hrow, ← sum_mul, mass]

private theorem form_const (w v : G → ℤ) :
    form (fun _ => 1) w v = mass w * mass v := by
  simp [form, mass, ← mul_sum, ← sum_mul]

private def delta (a x : G) : ℤ :=
  open Classical in if x = a then 1 else 0

private theorem form_delta_left (f v : G → ℤ) (a : G) :
    form f (delta a) v = ∑ y, f (y - a) * v y := by
  classical
  simp [form, delta, ite_mul]

private theorem form_delta_right (f w : G → ℤ) (a : G) :
    form f w (delta a) = ∑ x, w x * f (a - x) := by
  classical
  simp [form, delta, mul_ite]

private theorem form_delta (f : G → ℤ) (a c : G) :
    form f (delta a) (delta c) = f (c - a) := by
  classical
  simp [form_delta_right, delta, ite_mul]

omit [AddCommGroup G] in
private theorem mass_delta (a : G) : mass (delta a) = 1 := by
  classical
  simp [mass, delta]

private theorem form_diag (w v : G → ℤ) :
    form (delta 0) w v = ∑ x, w x * v x := by
  classical
  simp [form, delta, sub_eq_zero, ite_mul, mul_ite]

private theorem equality_form_nonneg {A : Type*} [AddGroup A] (p : G →+ A)
    (w : G → ℤ) : 0 ≤ form (fun z => delta 0 (p z)) w w := by
  classical
  let image := (univ : Finset G).image p
  let fiber (a : A) := ∑ x ∈ (univ : Finset G).filter (fun x => p x = a), w x
  have heq (x : G) :
      ∑ y, w x * (delta 0 (p (y - x)) * w y) = w x * fiber (p x) := by
    simp [fiber, delta, map_sub, sub_eq_zero, sum_filter, mul_sum, ite_mul, mul_ite]
  unfold form
  simp_rw [heq]
  rw [← sum_fiberwise_of_maps_to (t := image) (g := p)
    (fun x hx => mem_image_of_mem p hx)]
  apply sum_nonneg
  intro a _
  calc
    _ = fiber a * fiber a := by
      rw [show fiber a * fiber a =
        ∑ x ∈ univ.filter (fun x => p x = a), w x * fiber a by simp [fiber, sum_mul]]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ ≥ 0 := mul_self_nonneg _

private theorem form_sum_kernel {I : Type*} [Fintype I]
    (f : I → G → ℤ) (w v : G → ℤ) :
    form (fun x => ∑ i, f i x) w v = ∑ i, form (f i) w v := by
  unfold form
  simp only [sum_mul, mul_sum]
  calc
    _ = ∑ x, ∑ i, ∑ y, w x * (f i (y - x) * v y) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

private theorem form_scale_kernel (f w v : G → ℤ) (a : ℤ) :
    form (fun x => a * f x) w v = a * form f w v := by
  rw [← form_scale_left]
  unfold form
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

private theorem zero_mass_form {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, AddGroup (A i)] (p : ∀ i, G →+ A i) (f w : G → ℤ) (k : ℤ)
    (hk : 0 < k) (hw : mass w = 0)
    (hs : ∀ z, k * f z = (∑ i, (1 - delta 0 (p i z))) - 2 * k) :
    form f w w ≤ 0 := by
  classical
  have hcut (i : I) : form (fun z => 1 - delta 0 (p i z)) w w ≤ 0 := by
    rw [form_sub_kernel, form_const, hw, zero_mul]
    exact sub_nonpos.mpr (equality_form_nonneg (p i) w)
  have h : k * form f w w ≤ 0 := by
    rw [← form_scale_kernel]
    simp_rw [hs]
    rw [form_sub_kernel, form_sum_kernel]
    rw [show (fun _ : G => 2 * k) = (fun _ => (2 * k) * 1) by simp]
    rw [form_scale_kernel]
    rw [form_const, hw]
    simpa using (sum_nonpos fun i (_ : i ∈ univ) => hcut i)
  exact nonpos_of_mul_nonpos_right h hk

private theorem centered_form (f w : G → ℤ) (hf : ∀ z, f (-z) = f z)
    (hzero : ∀ u : G → ℤ, mass u = 0 → form f u u ≤ 0) :
    (Fintype.card G : ℤ) * form f w w ≤ mass f * (mass w)^2 := by
  let N : ℤ := Fintype.card G
  let T := mass w
  let u (x : G) := N * w x + (-T) * 1
  have hu : mass u = 0 := by
    simp only [mass, u, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    change N * T + N * (-T) = 0
    ring
  have hconst : mass (fun _ : G => 1) = N := by
    simp [mass, N]
  have hrow := form_const_right f w
  have hcol : form f (fun _ => 1) w = T * mass f :=
    (form_symm f _ _ hf).trans hrow
  have h := hzero u hu
  change form f (fun x => N * w x + (-T) * 1)
    (fun x => N * w x + (-T) * 1) ≤ 0 at h
  rw [form_add_left, form_add_right, form_add_right] at h
  simp only [form_scale_left, form_scale_right, hrow, hcol] at h
  rw [form_const_right, hconst] at h
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (show 0 < Fintype.card G from Fintype.card_pos)
  have hexp : N * (N * form f w w - mass f * T^2) ≤ 0 := by
    convert h using 1
    ring
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hexp hN)

private def normSq (w : G → ℤ) : ℤ := ∑ x, (w x)^2

private def flag (S : Finset G) (x : G) : ℤ :=
  open Classical in if x ∈ S then 1 else 0

private def addAt (w : G → ℤ) (a : G) (c : ℤ) : G → ℤ :=
  fun x => w x + c * delta a x

omit [AddCommGroup G] in
private theorem mass_addAt (w : G → ℤ) (a : G) (c : ℤ) :
    mass (addAt w a c) = mass w + c := by
  have hd := mass_delta a
  simp only [mass, addAt, sum_add_distrib, ← mul_sum] at *
  rw [hd, mul_one]

omit [AddCommGroup G] in
private theorem normSq_addAt (w : G → ℤ) (a : G) (c : ℤ) :
    normSq (addAt w a c) = normSq w + 2 * c * w a + c^2 := by
  classical
  have h : ∀ x, (addAt w a c x)^2 =
      (w x)^2 + if x = a then 2 * c * w a + c^2 else 0 := by
    intro x
    by_cases hx : x = a
    · subst x
      simp [addAt, delta]
      ring
    · simp [addAt, delta, hx]
  simp only [normSq, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

omit [AddCommGroup G] in
private theorem mass_flag (S : Finset G) : mass (flag S) = S.card := by
  classical
  simp [mass, flag]

omit [AddCommGroup G] in
private theorem normSq_flag (S : Finset G) : normSq (flag S) = S.card := by
  have h (x : G) : (flag S x)^2 = flag S x := by
    classical
    by_cases hx : x ∈ S <;> simp [flag, hx]
  simp only [normSq, h]
  exact mass_flag S

private theorem form_addAt (f w : G → ℤ) (a : G) (c : ℤ)
    (hf : ∀ x, f (-x) = f x) (h0 : f 0 = 0) :
    form f (addAt w a c) (addAt w a c) =
      form f w w + 2 * c * form f (delta a) w := by
  unfold addAt
  rw [form_add_left, form_add_right, form_add_right]
  simp only [form_scale_right, form_scale_left, form_delta, sub_self, h0, mul_zero,
    add_zero, form_symm f w (delta a) hf]
  ring

private theorem form_delta_flag (f : G → ℤ) (S : Finset G)
    (hS : ∀ z, z ∉ S → f z = 0) : form f (delta 0) (flag S) = mass f := by
  rw [form_delta_left]
  unfold mass
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S
  · simp [flag, hx]
  · simp [flag, hx, hS x hx]

omit [Fintype G] [AddCommGroup G] in
private theorem flag_nonneg (S : Finset G) (x : G) : 0 ≤ flag S x := by
  classical
  by_cases hx : x ∈ S <;> simp [flag, hx]

omit [Fintype G] [AddCommGroup G] in
private theorem addAt_nonneg (w : G → ℤ) (a : G) (c : ℤ)
    (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ c) (x : G) : 0 ≤ addAt w a c x := by
  classical
  by_cases hx : x = a
  · simpa [addAt, delta, hx] using add_nonneg (hw a) hc
  · simpa [addAt, delta, hx] using hw x

private theorem form_pair_lower (f w : G → ℤ) (u v : G) (huv : u ≠ v)
    (hf : ∀ x, 0 ≤ f x) (hsym : ∀ x, f (-x) = f x) (hw : ∀ x, 0 ≤ w x) :
    2 * (w u * (f (v - u) * w v)) ≤ form f w w := by
  classical
  let q (xy : G × G) := w xy.1 * (f (xy.2 - xy.1) * w xy.2)
  have h := sum_le_sum_of_subset_of_nonneg
    (s := ({(u,v), (v,u)} : Finset (G × G))) (t := univ ×ˢ univ)
    (f := q) (by simp) (fun xy _ _ => mul_nonneg (hw _) (mul_nonneg (hf _) (hw _)))
  have hpair : (u, v) ≠ (v, u) := fun e => huv (congrArg Prod.fst e)
  rw [sum_product, sum_insert (by simpa using hpair), sum_singleton] at h
  have hs : f (u - v) = f (v - u) := by simpa only [neg_sub] using hsym (v - u)
  dsimp only [q] at h
  rw [hs] at h
  unfold form
  convert h using 1
  ring

private theorem form_delta_pair_lower (f w : G → ℤ) (x u v : G) (huv : u ≠ v)
    (hf : ∀ z, 0 ≤ f z) (hw : ∀ z, 0 ≤ w z) :
    f (u - x) * w u + f (v - x) * w v ≤ form f (delta x) w := by
  classical
  rw [form_delta_left]
  have h := sum_le_sum_of_subset_of_nonneg (s := ({u,v} : Finset G)) (t := univ)
    (f := fun y => f (y - x) * w y) (subset_univ _) (fun y _ _ => mul_nonneg (hf _) (hw _))
  simpa [sum_insert, huv] using h

private theorem diagonal_difference (f w : G → ℤ) :
    form (fun x => f x - 2 * delta 0 x) w w = form f w w - 2 * normSq w := by
  rw [form_sub_kernel, form_scale_kernel, form_diag]
  simp only [normSq, pow_two]

private theorem star_witness (f : G → ℤ) (S : Finset G) (b : ℤ)
    (hf : ∀ z, f (-z) = f z) (h0 : f 0 = 0) (hS0 : 0 ∉ S)
    (hS : ∀ z, z ∉ S → f z = 0) :
    let w := addAt (flag S) 0 b
    mass w = S.card + b ∧
      form f w w - 2 * normSq w =
        form f (flag S) (flag S) + 2 * b * mass f - 2 * (S.card + b^2) := by
  dsimp only
  rw [mass_addAt, mass_flag, normSq_addAt, normSq_flag, form_addAt _ _ _ _ hf h0,
    form_delta_flag f S hS]
  simp [flag, hS0]

private theorem large_b_bound (N b r : ℤ) (hN : 0 ≤ N) (hb : 3 ≤ b)
    (hr : 0 ≤ r) (hr' : r ≤ 2*b)
    (h : N * (4*b^2 - 2*(r+b^2)) ≤ 2*(b-1)*(r+b)^2) :
    N ≤ 14*(b+1) := by
  have hl : N * (2*b*(b-2)) ≤ N * (4*b^2 - 2*(r+b^2)) := by
    apply mul_le_mul_of_nonneg_left _ hN
    linarith
  have ht : (r+b)^2 ≤ (3*b)^2 := by
    have hdiff : 0 ≤ (3*b - (r+b)) * (3*b + (r+b)) := mul_nonneg (by omega) (by omega)
    nlinarith
  have hu : 2*(b-1)*(r+b)^2 ≤ 2*(b-1)*(3*b)^2 :=
    mul_le_mul_of_nonneg_left ht (mul_nonneg (by decide) (by omega))
  have hp : 0 < 2*b*(b-2) := mul_pos (by omega) (by omega)
  have hc : 9*b*(b-1) ≤ 14*(b+1)*(b-2) := by
    by_cases he : b = 3
    · norm_num [he]
    · have h4 : 4 ≤ b := by omega
      nlinarith [mul_nonneg (show 0 ≤ b-4 by omega) (show 0 ≤ b+3 by omega)]
  have hub : 2*(b-1)*(3*b)^2 ≤ 14*(b+1)*(2*b*(b-2)) := by
    calc
      _ = 2*b*(9*b*(b-1)) := by ring
      _ ≤ 2*b*(14*(b+1)*(b-2)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right (hl.trans (h.trans (hu.trans hub))) hp

private theorem small_support_bound (N r : ℤ) (hN : 0 ≤ N) (hr : 0 ≤ r) (hr' : r ≤ 3)
    (h : N * (16 - 2*(r+4)) ≤ 2*(r+2)^2) : N ≤ 25 := by
  have hl := mul_le_mul_of_nonneg_left (show 2 ≤ 16 - 2*(r+4) by omega) hN
  have hu : (r+2)^2 ≤ 25 := by
    nlinarith [mul_nonneg (show 0 ≤ 3-r by omega) (show 0 ≤ r+7 by omega)]
  linarith [hl.trans h]

private theorem exterior_star (f : G → ℤ) (S : Finset G) (u v x : G)
    (hfu : 1 ≤ f u) (hfv : 1 ≤ f v) (hux : u - x = -v) (hvx : v - x = -u)
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hx : x ∉ S)
    (h0 : 0 ∉ S) (hx0 : x ≠ 0) (hr : S.card = 4)
    (hf0 : f 0 = 0) (hf : ∀ z, 0 ≤ f z) (hfs : ∀ z, f (-z) = f z)
    (hS : ∀ z, z ∉ S → f z = 0) (hfm : mass f = 4) :
    ∃ w : G → ℤ, mass w = 11 ∧ 6 ≤ form f w w - 2 * normSq w := by
  classical
  have hu0 : u ≠ 0 := fun e => h0 (e ▸ hu)
  have hv0 : v ≠ 0 := fun e => h0 (e ▸ hv)
  have hxu : x ≠ u := fun e => hx (e ▸ hu)
  have hxv : x ≠ v := fun e => hx (e ▸ hv)
  let leaves := addAt (addAt (flag S) u 1) v 1
  let star := addAt leaves 0 3
  have hl0 : leaves 0 = 0 := by simp [leaves, addAt, flag, delta, h0, Ne.symm hu0, Ne.symm hv0]
  have hlu : leaves u = 2 := by norm_num [leaves, addAt, flag, delta, hu, huv]
  have hlv : leaves v = 2 := by norm_num [leaves, addAt, flag, delta, hv, Ne.symm huv]
  have hsu : star u = 2 := by simpa [star, addAt, delta, hu0] using hlu
  have hsv : star v = 2 := by simpa [star, addAt, delta, hv0] using hlv
  have hsx : star x = 0 := by simp [star, leaves, addAt, flag, delta, hx, hx0, hxu, hxv]
  have hln : ∀ z, 0 ≤ leaves z :=
    addAt_nonneg _ _ _ (addAt_nonneg _ _ _ (flag_nonneg S) (by decide)) (by decide)
  have hsn : ∀ z, 0 ≤ star z := addAt_nonneg _ _ _ hln (by decide)
  have hls : normSq leaves = 10 := by
    norm_num [leaves, normSq_addAt, normSq_flag, flag, hu, hv, addAt, delta, Ne.symm huv, hr]
  have hstar : 36 ≤ form f star star := by
    rw [show form f star star = form f leaves leaves + 2*3*form f (delta 0) leaves
      from form_addAt _ _ _ _ hfs hf0]
    have hz : 0 ≤ form f leaves leaves := form_nonneg _ _ _ hf hln hln
    have hc : form f (delta 0) leaves = 4 + f u + f v := by
      unfold leaves addAt
      simp only [form_add_right, form_delta, sub_zero, one_mul,
        form_delta_flag f S hS, hfm]
    rw [hc]
    linarith
  have hside := form_delta_pair_lower f star x u v huv hf hsn
  rw [hsu, hsv, hux, hvx, hfs, hfs] at hside
  refine ⟨addAt star x 2, ?_, ?_⟩
  · norm_num [star, leaves, mass_addAt, mass_flag, hr]
  · rw [form_addAt _ _ _ _ hfs hf0, normSq_addAt, hsx]
    norm_num [star, normSq_addAt, hl0, hls] at *
    linarith

private def edgeWeight (B : Finset G) (z : G) : ℤ := flag B z + flag B (-z)

private theorem edgeWeight_sum (B : Finset G) : mass (edgeWeight B) = 2 * B.card := by
  have hn : (∑ z, flag B (-z)) = mass (flag B) :=
    Equiv.sum_comp (Equiv.neg G) (flag B)
  rw [show mass (edgeWeight B) = mass (flag B) + (∑ z, flag B (-z)) by
    simp only [mass, edgeWeight, sum_add_distrib], hn, mass_flag]
  ring

private theorem star_bound (B : Finset G) (hB0 : 0 ∉ B) (hb : 2 ≤ B.card)
    (hquad : ∀ w : G → ℤ,
      (Fintype.card G : ℤ) * (form (edgeWeight B) w w - 2 * normSq w) ≤
        2 * ((B.card : ℤ)-1) * (mass w)^2) :
    Fintype.card G ≤ 14 * (B.card + 1) := by
  classical
  let f := edgeWeight B
  let S := B ∪ B.image Neg.neg
  let b : ℤ := B.card
  let N : ℤ := Fintype.card G
  have hN : 0 ≤ N := Int.natCast_nonneg _
  have hb' : 2 ≤ b := by
    dsimp only [b]
    exact_mod_cast hb
  have h0 : 0 ∉ S := by simp [S, hB0]
  have hf0 : f 0 = 0 := by simp [f, edgeWeight, flag, hB0]
  have hf (z : G) : 0 ≤ f z := add_nonneg (flag_nonneg B z) (flag_nonneg B (-z))
  have hsym (z : G) : f (-z) = f z := by simp [f, edgeWeight, add_comm]
  have hfm : mass f = 2*b := edgeWeight_sum B
  have hS (z : G) (hz : z ∉ S) : f z = 0 := by
    have h1 : z ∉ B := fun h => hz (mem_union_left _ h)
    have h2 : -z ∉ B := fun h => hz
      (mem_union_right _ (mem_image.mpr ⟨-z, h, neg_neg z⟩))
    simp [f, edgeWeight, flag, h1, h2]
  have hr : 0 ≤ (S.card : ℤ) := Int.natCast_nonneg _
  have hr' : (S.card : ℤ) ≤ 2*b := by
    have h : S.card ≤ 2 * B.card := by
      calc
        S.card ≤ B.card + (B.image Neg.neg).card := card_union_le _ _
        _ ≤ 2 * B.card := by linarith [card_image_le (s := B) (f := Neg.neg)]
    dsimp only [b]
    exact_mod_cast h
  let w := addAt (flag S) 0 b
  obtain ⟨hm, hstar⟩ := star_witness f S b hsym hf0 h0 hS
  have h := hquad w
  change N * (form f w w - 2 * normSq w) ≤ 2*(b-1)*(mass w)^2 at h
  change mass w = _ at hm
  change form f w w - 2 * normSq w = _ at hstar
  rw [hm, hstar, hfm] at h
  have hleaves : 0 ≤ form f (flag S) (flag S) :=
    form_nonneg _ _ _ hf (flag_nonneg S) (flag_nonneg S)
  have hbasic : N * (4*b^2 - 2*((S.card : ℤ)+b^2)) ≤
      2*(b-1)*((S.card : ℤ)+b)^2 := by
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ hN
    linarith
  have hresult : N ≤ 14*(b+1) := by
    by_cases hbig : 3 ≤ b
    · exact large_b_bound N b S.card hN hbig hr hr' hbasic
    · have h2 : b = 2 := by omega
      have hB : B.card = 2 := by
        dsimp only [b] at h2
        exact_mod_cast h2
      by_cases hsmall : (S.card : ℤ) ≤ 3
      · have h25 := small_support_bound N S.card hN hr hsmall (by simpa [h2] using hbasic)
        omega
      · have hr4 : S.card = 4 := by omega
        obtain ⟨u, v, huv, hBuv⟩ := card_eq_two.mp hB
        have huB : u ∈ B := by simp [hBuv]
        have hvB : v ∈ B := by simp [hBuv]
        have huS : u ∈ S := mem_union_left _ huB
        have hvS : v ∈ S := mem_union_left _ hvB
        have hu0 : u ≠ 0 := fun e => h0 (e ▸ huS)
        have hv0 : v ≠ 0 := fun e => h0 (e ▸ hvS)
        have hfu : 1 ≤ f u := by
          simpa [f, edgeWeight, flag, huB] using flag_nonneg B (-u)
        have hfv : 1 ≤ f v := by
          simpa [f, edgeWeight, flag, hvB] using flag_nonneg B (-v)
        let x := u + v
        have hxu : x ≠ u := by simpa [x]
        have hx0 : x ≠ 0 := by
          intro e
          have hvu : v = -u := by simpa [x, add_comm, eq_neg_iff_add_eq_zero] using e
          have hh : S = ({u,v} : Finset G) := by
            ext z
            simp [S, hBuv, ← hvu, show -v = u by rw [hvu, neg_neg], or_comm]
          rw [hh, ← hBuv, hB] at hr4
          contradiction
        by_cases hxS : x ∈ S
        · have he := form_pair_lower f (flag S) u x hxu.symm hf hsym (flag_nonneg S)
          have hxv : x - u = v := by simp [x]
          rw [hxv] at he
          norm_num [flag, huS, hxS] at he
          norm_num [h2, hr4] at h ⊢
          have hl := mul_le_mul_of_nonneg_left
            (show 2 ≤ form f (flag S) (flag S) by omega) hN
          linarith [hl.trans h]
        · have hux : u - x = -v := by simp [x]
          have hvx : v - x = -u := by simp [x, add_comm u v]
          obtain ⟨w', hw', hD⟩ := exterior_star f S u v x hfu hfv hux hvx huS hvS huv hxS
            h0 hx0 hr4 hf0 hf hsym hS (by omega)
          have hq := hquad w'
          change N * (form f w' w' - 2 * normSq w') ≤ 2*(b-1)*(mass w')^2 at hq
          rw [hw', h2] at hq
          rw [h2]
          have hn := (mul_le_mul_of_nonneg_left hD hN).trans hq
          omega
  dsimp only [N, b] at hresult
  exact_mod_cast hresult

/-- A finite abelian group with two positive heights has order at most
(14(b+1)) when support equals the sum of opposite heights and at least two
elements have the higher height. -/
theorem card_le_fourteen_of_two_heights {I : Type*} [Fintype I]
    {A : I → Type*} [∀ i, AddGroup (A i)] (p : ∀ i, G →+ A i)
    (height : G → ℕ) (k : ℕ) (hk : 0 < k) (hzero : height 0 = 0)
    (htwo : ∀ z ≠ 0, height z = k ∨ height z = 2*k)
    (hsupport : ∀ z,
      height z + height (-z) = Nat.card {i : I // p i z ≠ 0})
    (hb : 2 ≤ (univ.filter fun z => height z = 2*k).card) :
    Fintype.card G ≤ 14 * ((univ.filter fun z => height z = 2*k).card + 1) := by
  classical
  let B := univ.filter fun z => height z = 2*k
  let f := edgeWeight B
  let C (z : G) := f z - 2 * delta 0 z
  have hB0 : 0 ∉ B := by simp [B, hzero, hk.ne']
  have hC (z : G) : C (-z) = C z := by
    simp [C, f, edgeWeight, delta, add_comm]
  have hk' : 0 < (k : ℤ) := by exact_mod_cast hk
  have hheight (z : G) : (height z : ℤ) =
      k * (1 - delta 0 z + flag B z) := by
    by_cases hz : z = 0
    · subst z
      simp [hzero, flag, delta, hB0]
    · rcases htwo z hz with hl | hh
      · simp [hl, delta, hz, flag, B, hk.ne']
      · simp [hh, delta, hz, flag, B, Nat.cast_mul, mul_comm]
  have hsupport' (z : G) :
      (height z : ℤ) + height (-z) = ∑ i, (1 - delta 0 (p i z)) := by
    rw [← Nat.cast_add, hsupport, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : p i z = 0 <;> simp [delta, hi]
  have hs (z : G) : (k : ℤ) * C z = (∑ i, (1 - delta 0 (p i z))) - 2*k := by
    rw [← hsupport', hheight z, hheight (-z)]
    simp only [C, f, edgeWeight]
    have hd : delta 0 (-z) = delta 0 z := by simp [delta]
    rw [hd]
    ring
  have hmass : mass C = 2 * ((B.card : ℤ)-1) := by
    have he : mass C = mass f - 2 * mass (delta (0 : G)) := by
      simp only [mass, C, sum_sub_distrib, mul_sum]
    rw [he, mass_delta, edgeWeight_sum]
    ring
  apply star_bound B hB0 hb
  intro w
  have h := centered_form C w hC (fun u hu => zero_mass_form p C u k hk' hu hs)
  rw [hmass, diagonal_difference] at h
  exact h


end

end D5.S3.Combinatorics.Geometry.Ehrhart.TwoHeightCardinality
