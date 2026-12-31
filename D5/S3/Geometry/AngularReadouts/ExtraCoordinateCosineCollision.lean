/- GID: D5/S3/Geometry/AngularReadouts/ExtraCoordinateCosineCollision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExtraCoordinateCosineCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two projective cosine-gate pairs can agree on signed coordinate probes and one additional query. -/

import D5.S3.Geometry.AngularReadouts.FixedQueryCosineCollision
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Omega original.

Three pairs of two-dimensional rotations supply collisions on the coordinate
and signed-pair probes. Every extra query falls in a region where one of
the three pairs still agrees. -/

namespace D5.S3.Geometry.AngularReadouts.ExtraCoordinateCosineCollision

open ProjectiveCosineGates (gate gate_excess)
open FixedQueryCosineCollision (LatticePoint embed ray)
open scoped BigOperators LinearAlgebra.Projectivization RealInnerProductSpace

noncomputable section

private theorem cover (a b c d : ℝ) (hd : 0 ≤ d) (hdc : d ≤ c)
    (hcb : c ≤ b) (hba : b ≤ a) (hn : a^2+b^2+c^2+d^2 = 1) :
    (177/100 ≤ 3*a-4*d) ∨ (5/2 ≤ 3*(a+c)-4*(b-d)) ∨
      (4*(a-b)+3*(c-d) ≤ 5/2 ∧ 3*(a-b)+4*(c-d) ≤ 5/2) := by
  by_cases h₁ : 177/100 ≤ 3*a-4*d
  · exact Or.inl h₁
  by_cases h₂ : 5/2 ≤ 3*(a+c)-4*(b-d)
  · exact Or.inr (Or.inl h₂)
  have hcomb : 21*(a-b)+20*(c-d) < 328/25 := by linarith
  refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
  by_cases hc : c-d ≤ 27/50
  · linarith
  have hc0 : 0 ≤ c-d := sub_nonneg.mpr hdc
  have hbc : (c-d)^2 ≤ b^2 := by
    exact pow_le_pow_left₀ hc0 (by linarith) _
  have hcc : (c-d)^2 ≤ c^2 := by
    exact pow_le_pow_left₀ hc0 (by linarith) _
  have hbound : a^2 + 2*(c-d)^2 ≤ 1 := by nlinarith [sq_nonneg d]
  have hcd1 : c-d ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < c-d+1), sq_nonneg a]
  by_contra! hb
  have hlin : 5/2-(c-d) < 3*a := by linarith
  have hs : (5/2-(c-d))^2 < (3*a)^2 :=
    pow_lt_pow_left₀ hlin (by linarith) (by decide)
  have hpoly : 0 < 19*(c-d)^2-5*(c-d)-11/4 := by
    have h : 0 ≤ (c-d-27/50)*(19*(c-d)+263/50) := by
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  nlinarith

private def clipped (T z : ℝ) : ℝ := max 0 (z^2-T)

private def ReadsEqual (T X Y : ℝ) : Prop :=
  clipped T (4*X+3*Y)+clipped T (3*X-4*Y) =
    clipped T (4*X-3*Y)+clipped T (3*X+4*Y)

private theorem active {T X Y : ℝ} (hy : 0 ≤ Y) (hd : 0 ≤ 3*X-4*Y)
    (hT : T ≤ (3*X-4*Y)^2) : ReadsEqual T X Y := by
  have hx : 0 ≤ X := by linarith
  have hs (v : ℝ) (hv : 3*X-4*Y ≤ v) : T ≤ v^2 :=
    hT.trans (pow_le_pow_left₀ hd hv _)
  have h₁ : T ≤ (4*X+3*Y)^2 := hs _ (by linarith)
  have h₂ : T ≤ (4*X-3*Y)^2 := hs _ (by linarith)
  have h₃ : T ≤ (3*X+4*Y)^2 := hs _ (by linarith)
  simp only [ReadsEqual, clipped, max_eq_right (sub_nonneg.mpr hT),
    max_eq_right (sub_nonneg.mpr h₁), max_eq_right (sub_nonneg.mpr h₂),
    max_eq_right (sub_nonneg.mpr h₃)]
  ring

private theorem inactive {T X Y H : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hm : 4*X+3*Y ≤ H) (hn : 3*X+4*Y ≤ H) (ht : H^2 ≤ T) :
    ReadsEqual T X Y := by
  have hz (x : ℝ) (h : |x| ≤ H) : clipped T x = 0 := by
    apply max_eq_left
    apply sub_nonpos.mpr
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) h 2).trans ht
  have h₁ : |4*X+3*Y| ≤ H := by rw [abs_of_nonneg (by linarith)]; exact hm
  have h₂ : |3*X-4*Y| ≤ H := (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h₃ : |4*X-3*Y| ≤ H := (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h₄ : |3*X+4*Y| ≤ H := by rw [abs_of_nonneg (by linarith)]; exact hn
  simp only [ReadsEqual, hz _ h₁, hz _ h₂, hz _ h₃, hz _ h₄]

private theorem region (a b c d : ℝ) (hd : 0 ≤ d) (hdc : d ≤ c)
    (hcb : c ≤ b) (hba : b ≤ a) (hn : a^2+b^2+c^2+d^2 = 1) :
    ReadsEqual (25/4) (a-b) (c-d) ∨
      ReadsEqual (25/8) a d ∨ ReadsEqual (25/4) (a+c) (b-d) := by
  rcases cover a b c d hd hdc hcb hba hn with hh | hh | ⟨h₁, h₂⟩
  · refine Or.inr (Or.inl (active hd (by linarith) ?_))
    exact (by norm_num : (25/8 : ℝ) ≤ (177/100)^2).trans
      (pow_le_pow_left₀ (by norm_num) hh _)
  · refine Or.inr (Or.inr (active (by linarith) (by linarith) ?_))
    exact (by norm_num : (25/4 : ℝ) ≤ (5/2)^2).trans
      (pow_le_pow_left₀ (by norm_num) hh _)
  · exact Or.inl (inactive (sub_nonneg.mpr hba) (sub_nonneg.mpr hdc) h₁ h₂ (by norm_num))

private abbrev V := EuclideanSpace ℝ (Fin 4)

private def prod (q k : Fin 4 → ℝ) : ℝ := ∑ i, q i*k i
private def n2 (q : Fin 4 → ℝ) : ℝ := ∑ i, q i^2

private def cast (k : Fin 4 → ℤ) (i : Fin 4) : ℝ := k i

private def key (u v : Fin 4 → ℤ) (i : Fin 4) : Fin 4 → ℤ :=
  match i.val with
  | 0 => fun k => 4*u k+3*v k
  | 1 => fun k => 3*u k-4*v k
  | 2 => fun k => 4*u k-3*v k
  | _ => fun k => 3*u k+4*v k

private def U (m : Fin 3) : Fin 4 → ℤ :=
  if m = 0 then ![1,-1,0,0] else if m = 1 then ![1,0,0,0] else ![1,0,1,0]

private def W (m : Fin 3) : Fin 4 → ℤ :=
  if m = 0 then ![0,0,1,-1] else if m = 1 then ![0,0,0,1] else ![0,1,0,-1]

private def len (m : Fin 3) : ℝ := if m = 1 then 25 else 50

private theorem len_keys (m i : _) : n2 (cast (key (U m) (W m) i)) = len m := by
  fin_cases m <;> fin_cases i <;>
    norm_num [U, W, len, n2, cast, key, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_succ]

private theorem len_pos (m : Fin 3) : 0 < len m := by
  unfold len
  split <;> norm_num

/-- The coordinate probe with two specified coefficients. A zero second
coefficient represents an axis probe. -/
def probe (i j : Fin 4) (s t : ℝ) (l : Fin 4) : ℝ :=
  (if l = i then s else 0) + (if l = j then t else 0)

private theorem zero_preserved {T X Y : ℝ}
    (h : X = 0 ∨ Y = 0 ∨ X = Y ∨ X = -Y) : ReadsEqual T X Y := by
  rcases h with rfl | rfl | rfl | rfl <;> simp only [ReadsEqual, clipped] <;> ring_nf

private theorem probe_checks (m : Fin 3) (i j : Fin 4) (_ : i ≠ j) (s t : ℝ)
    (hs : s = 1 ∨ s = -1) (ht : t = 0 ∨ t = 1 ∨ t = -1) :
    let X := prod (probe i j s t) (cast (U m))
    let Y := prod (probe i j s t) (cast (W m))
    X = 0 ∨ Y = 0 ∨ X = Y ∨ X = -Y := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
    fin_cases m <;> fin_cases i <;> fin_cases j <;>
    norm_num [probe, U, W, prod, cast, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at *

private theorem dot_keys (m : Fin 3) (q : Fin 4 → ℝ) :
    let X := prod q (cast (U m))
    let Y := prod q (cast (W m))
    prod q (cast (key (U m) (W m) 0)) = 4*X+3*Y ∧
    prod q (cast (key (U m) (W m) 1)) = 3*X-4*Y ∧
    prod q (cast (key (U m) (W m) 2)) = 4*X-3*Y ∧
    prod q (cast (key (U m) (W m) 3)) = 3*X+4*Y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [prod, cast, key, Fin.sum_univ_four] <;> ring

private def keyMove (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (k : Fin 4 → ℤ) (j : Fin 4) : ℤ :=
  s (p.symm j)*k (p.symm j)

private def queryMove (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (s i : ℝ)*q (p i)

private theorem moved_prod (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (q : Fin 4 → ℝ)
    (k : Fin 4 → ℤ) :
    prod q (cast (keyMove p s k)) = prod (queryMove p s q) (cast k) := by
  unfold prod
  rw [← Equiv.sum_comp p]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cast, keyMove, queryMove, Equiv.symm_apply_apply, Int.cast_mul]
  ring

private theorem moved_n2 (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (k : Fin 4 → ℤ) :
    n2 (cast (keyMove p s k)) = n2 (cast k) := by
  unfold n2
  rw [← Equiv.sum_comp p]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cast, keyMove, Equiv.symm_apply_apply, Int.cast_mul]
  rcases hs i with hh | hh <;> simp [hh]

private theorem moved_probe (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (i j : Fin 4)
    (x y : ℝ) :
    queryMove p s (probe i j x y) =
      probe (p.symm i) (p.symm j) ((s (p.symm i) : ℝ)*x) ((s (p.symm j) : ℝ)*y) := by
  funext z
  simp only [queryMove, probe, ← p.eq_symm_apply, mul_add]
  split_ifs <;> simp_all


/-- Signed axis and signed pair probes. The two possible global signs give
the same gate values, so there are sixteen probe directions. -/
def CoordinateProbe (q : V) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ ∃ s t : ℝ,
    (s = 1 ∨ s = -1) ∧ (t = 0 ∨ t = 1 ∨ t = -1) ∧
    (fun l => q l) = probe i j s t

private def sign (q : V) (p : Equiv.Perm (Fin 4)) (i : Fin 4) : ℤ :=
  if q (p i) < 0 then -1 else 1

private theorem sign_values (q : V) (p : Equiv.Perm (Fin 4)) (i : Fin 4) :
    sign q p i = 1 ∨ sign q p i = -1 := by
  unfold sign
  split <;> simp

private theorem sign_abs (q : V) (p : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (sign q p i : ℝ)*q (p i) = |q (p i)| := by
  unfold sign
  split
  next h => simp [abs_of_neg h]
  next h => simp [abs_of_nonneg (le_of_not_gt h)]

private def sample (q : V) (p : Equiv.Perm (Fin 4)) (i : Fin 4) : ℝ :=
  |q (p i)| / ‖q‖

private theorem sample_sq (q : V) (hq : q ≠ 0) (p : Equiv.Perm (Fin 4)) :
    n2 (sample q p) = 1 := by
  unfold n2 sample
  simp only [div_pow, sq_abs, ← Finset.sum_div]
  rw [Equiv.sum_comp p (fun i => q i ^ 2), ← EuclideanSpace.real_norm_sq_eq]
  exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hq))

private theorem sample_mul (q : V) (hq : q ≠ 0) (p : Equiv.Perm (Fin 4))
    (v : Fin 4 → ℝ) :
    prod (queryMove p (sign q p) q) v = ‖q‖ * prod (sample q p) v := by
  unfold prod
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [queryMove, sign_abs, sample]
  field_simp [norm_ne_zero_iff.mpr hq]

private theorem reads_scale {T X Y : ℝ} (s : ℝ) (h : ReadsEqual T X Y) :
    ReadsEqual (s^2*T) (s*X) (s*Y) := by
  have hc (a b : ℝ) :
      clipped (s^2*T) (a*(s*X)+b*(s*Y)) = s^2 * clipped T (a*X+b*Y) := by
    unfold clipped
    rw [mul_max_of_nonneg _ _ (sq_nonneg s), mul_zero]
    congr 1
    ring
  have hd (a b : ℝ) :
      clipped (s^2*T) (a*(s*X)-b*(s*Y)) = s^2 * clipped T (a*X-b*Y) := by
    simpa only [neg_mul, sub_eq_add_neg] using hc a (-b)
  unfold ReadsEqual at h ⊢
  rw [hc, hd, hd, hc, ← mul_add, ← mul_add, h]

private theorem chosen_mode (q : V) (hq : q ≠ 0) :
    ∃ p : Equiv.Perm (Fin 4), ∃ m : Fin 3,
      ReadsEqual (n2 q * len m / 8)
        (prod (queryMove p (sign q p) q) (cast (U m)))
        (prod (queryMove p (sign q p) q) (cast (W m))) := by
  let p := Tuple.sort (fun i => -|q i|)
  have hsorted : Antitone (sample q p) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun k => -|q k|) hij
    change -|q (p i)| ≤ -|q (p j)| at h
    exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)
  have hin := sample_sq q hq p
  have hnon : 0 ≤ sample q p 3 := div_nonneg (abs_nonneg _) (norm_nonneg _)
  have h32 := hsorted (show (2 : Fin 4) ≤ 3 by decide)
  have h21 := hsorted (show (1 : Fin 4) ≤ 2 by decide)
  have h10 := hsorted (show (0 : Fin 4) ≤ 1 by decide)
  have hsum : (sample q p 0)^2+(sample q p 1)^2+(sample q p 2)^2+(sample q p 3)^2 = 1 :=
    by simpa [n2, Fin.sum_univ_four] using hin
  rcases region _ _ _ _ hnon h32 h21 h10 hsum with h | h | h
  · refine ⟨p, 0, ?_⟩
    rw [sample_mul q hq p, sample_mul q hq p]
    rw [show n2 q = ‖q‖^2 from (EuclideanSpace.real_norm_sq_eq q).symm]
    have hh := reads_scale ‖q‖ h
    norm_num [len, prod, Fin.sum_univ_four, U, W, cast, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at hh ⊢
    convert hh using 1
    ring
  · refine ⟨p, 1, ?_⟩
    rw [sample_mul q hq p, sample_mul q hq p]
    rw [show n2 q = ‖q‖^2 from (EuclideanSpace.real_norm_sq_eq q).symm]
    have hh := reads_scale ‖q‖ h
    norm_num [len, prod, Fin.sum_univ_four, U, W, cast, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at hh ⊢
    convert hh using 1
    ring
  · refine ⟨p, 2, ?_⟩
    rw [sample_mul q hq p, sample_mul q hq p]
    rw [show n2 q = ‖q‖^2 from (EuclideanSpace.real_norm_sq_eq q).symm]
    have hh := reads_scale ‖q‖ h
    norm_num [len, prod, Fin.sum_univ_four, U, W, cast, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at hh ⊢
    convert hh using 1
    ring

private theorem grid_mode (q : V) (hq : CoordinateProbe q) (p : Equiv.Perm (Fin 4))
    (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (m : Fin 3) :
    ReadsEqual (n2 q * len m / 8)
      (prod (queryMove p s q) (cast (U m))) (prod (queryMove p s q) (cast (W m))) := by
  obtain ⟨i,j,hij,x,y,hx,hy,he⟩ := hq
  have hq' : (fun i => q i) = probe i j x y := he
  change ReadsEqual _ (prod (queryMove p s (fun i => q i)) _) (prod (queryMove p s (fun i => q i)) _)
  rw [hq', moved_probe]
  apply zero_preserved
  apply probe_checks _ _ _ (fun h => hij (p.symm.injective h))
  · rcases hx with h | h <;> rcases hs (p.symm i) with h' | h' <;> norm_num [h,h']
  · rcases hy with h | h | h <;> rcases hs (p.symm j) with h' | h' <;> norm_num [h,h']

private def keys (m : Fin 3) (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (i : Fin 4) : LatticePoint :=
  ⟨keyMove p s (key (U m) (W m) i), by
    intro e
    have h := moved_n2 p s hs (key (U m) (W m) i)
    rw [e, len_keys] at h
    simp [n2, cast] at h
    exact (len_pos m).ne' h.symm⟩

private theorem keys_small (m : Fin 3) (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (i j : Fin 4) :
    |(keys m p s hs i).val j| ≤ 4 := by
  change |keyMove p s (key (U m) (W m) i) j| ≤ 4
  have h : ∀ m i j, |key (U m) (W m) i j| ≤ 4 := by decide
  have step := h m i (p.symm j)
  rcases hs (p.symm j) with hsign | hsign
  · simpa [keyMove, hsign] using step
  · simpa [keyMove, hsign] using step

private theorem key_minor (m : Fin 3) (i j : Fin 4) (hne : i ≠ j) :
    ∃ l r, key (U m) (W m) i l * key (U m) (W m) j r ≠
      key (U m) (W m) i r * key (U m) (W m) j l := by
  have h : ∀ m i j, i ≠ j →
      ∃ l r, key (U m) (W m) i l * key (U m) (W m) j r ≠
        key (U m) (W m) i r * key (U m) (W m) j l := by decide
  exact h m i j hne

private theorem keys_distinct (m : Fin 3) (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Function.Injective (ray ∘ keys m p s hs) := by
  intro i j he
  by_contra hij
  obtain ⟨l,r,hn⟩ := key_minor m i j hij
  have hsne (k : Fin 4) : (s k : ℝ) ≠ 0 := by
    rcases hs k with h | h <;> norm_num [h]
  change ray (keys m p s hs i) = ray (keys m p s hs j) at he
  unfold ray at he
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp he
  have coord (k : Fin 4) : cast (key (U m) (W m) i) k =
      a * cast (key (U m) (W m) j) k := by
    have h := congrArg (fun x : V => x (p k)) ha.symm
    change cast (keyMove p s (key (U m) (W m) i)) (p k) =
      a * cast (keyMove p s (key (U m) (W m) j)) (p k) at h
    simp only [cast, keyMove, Equiv.symm_apply_apply, Int.cast_mul] at h
    apply mul_left_cancel₀ (hsne k)
    calc
      (s k : ℝ) * cast (key (U m) (W m) i) k = _ := h
      _ = _ := by unfold cast; ring
  apply hn
  have hh : cast (key (U m) (W m) i) l * cast (key (U m) (W m) j) r =
      cast (key (U m) (W m) i) r * cast (key (U m) (W m) j) l := by
    rw [coord l, coord r]
    ring
  unfold cast at hh
  exact_mod_cast hh

/-- Agreement of the first pair and second pair at the given query. -/
def Agrees (K : Fin 4 → LatticePoint) (q : {q : V // q ≠ 0}) : Prop :=
  gate (1/8) (ray (K 0)) q + gate (1/8) (ray (K 1)) q =
    gate (1/8) (ray (K 2)) q + gate (1/8) (ray (K 3)) q

private theorem weighted (k : LatticePoint) (hk0 : 0 < n2 (cast k.val))
    (q : {q : V // q ≠ 0}) :
    (n2 (q : V) * n2 (cast k.val)) * gate (1/8) (ray k) q =
      clipped (n2 (q : V) * n2 (cast k.val) / 8) (prod (q : V) (cast k.val)) := by
  have hk : n2 (cast k.val) = ‖embed k‖^2 := (EuclideanSpace.real_norm_sq_eq (embed k)).symm
  have hq : n2 (q : V) = ‖(q : V)‖^2 := (EuclideanSpace.real_norm_sq_eq _).symm
  have hkpos : 0 < ‖embed k‖ := by
    rw [hk] at hk0
    have hn := norm_nonneg (embed k)
    by_contra! hh
    have hzero : ‖embed k‖ = 0 := le_antisymm hh hn
    simp [hzero] at hk0
  have inner : prod (q : V) (cast k.val) = ⟪embed k,(q : V)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, prod]
    apply Finset.sum_congr rfl
    intro i _
    change (q : V) i * cast k.val i = (q : V) i * star (embed k i)
    rw [star_trivial]
    rfl
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (embed k)
    (norm_pos_iff.mp hkpos)
  rw [hk, hq, inner, mul_comm (‖(q : V)‖^2), mul_assoc, gate_excess]
  change ‖embed k‖^2 * max 0
    (⟪‖(ray k).rep‖⁻¹ • (ray k).rep,(q : V)⟫^2 - (1/8)*‖(q : V)‖^2) = _
  rw [show (ray k).rep = (a : ℝ) • embed k from ha.symm, norm_smul, real_inner_smul_left,
    real_inner_smul_left, clipped, mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
  congr 1
  rw [Real.norm_eq_abs]
  field_simp [hkpos.ne', abs_ne_zero.mpr a.ne_zero]
  nlinarith only [sq_abs (a : ℝ)]

private theorem mode_agrees (m : Fin 3) (p : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (q : {q : V // q ≠ 0})
    (h : ReadsEqual (n2 (q : V) * len m / 8)
      (prod (queryMove p s q) (cast (U m))) (prod (queryMove p s q) (cast (W m)))) :
    Agrees (keys m p s hs) q := by
  have hq : 0 < n2 (q : V) := by
    rw [show n2 (q : V) = ‖(q : V)‖^2 from (EuclideanSpace.real_norm_sq_eq _).symm]
    exact pow_pos (norm_pos_iff.mpr q.property) _
  apply mul_left_cancel₀ (mul_ne_zero hq.ne' (len_pos m).ne')
  have he (i : Fin 4) :
      (n2 (q : V) * len m) * gate (1/8) (ray (keys m p s hs i)) q =
        clipped (n2 (q : V) * len m / 8)
          (prod (queryMove p s q) (cast (key (U m) (W m) i))) := by
    have hkLen : n2 (cast (keys m p s hs i).val) = len m :=
      (moved_n2 p s hs (key (U m) (W m) i)).trans (len_keys m i)
    have hw := weighted (keys m p s hs i) (hkLen.symm ▸ len_pos m) q
    change (n2 (q : V) * n2 (cast (keyMove p s (key (U m) (W m) i)))) *
      gate (1/8) (ray (keys m p s hs i)) q =
        clipped (n2 (q : V) * n2 (cast (keyMove p s (key (U m) (W m) i))) / 8)
          (prod (q : V) (cast (keyMove p s (key (U m) (W m) i)))) at hw
    rwa [moved_n2 p s hs, len_keys, moved_prod] at hw
  obtain ⟨h₀,h₁,h₂,h₃⟩ := dot_keys m (queryMove p s q)
  simp only [mul_add, he, h₀, h₁, h₂, h₃]
  exact h

/-- One arbitrarily chosen extra query cannot resolve every pair collision
on the coordinate probes. The four directions can all have integer keys
and can be taken pairwise distinct. -/
theorem extra_query_collides (q : {q : V // q ≠ 0}) :
    ∃ K : Fin 4 → LatticePoint, Function.Injective (ray ∘ K) ∧
      (∀ i j, |(K i).val j| ≤ 4) ∧ ∀ p : {p : V // p ≠ 0}, CoordinateProbe p ∨ p = q → Agrees K p := by
  obtain ⟨p,m,h⟩ := chosen_mode q q.property
  let s := sign (q : V) p
  have hs := sign_values (q : V) p
  refine ⟨keys m p s hs, keys_distinct m p s hs, keys_small m p s hs, ?_⟩
  rintro r (hr | rfl)
  · exact mode_agrees m p s hs r (grid_mode r hr p s hs m)
  · exact mode_agrees m p s hs r h

end

end D5.S3.Geometry.AngularReadouts.ExtraCoordinateCosineCollision
