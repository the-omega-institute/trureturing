/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/FrameMatching
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Supporting functionals and conservation control scalar-track matching. -/

import OmegaBuild.Commands
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

compile_only_with_mathlib

namespace KLLChordalGap

open Finset
open scoped BigOperators

/-- Supporting functionals bound the mass on outside frame lines at both
ends of every term. Good outgoing labels attain their tail functional's
support, and each outside label stays a distance `1 - a` below it. -/
theorem outside_incidence_bound {E V L : Type*} [Fintype E]
    (tail head : E → V) (label : E → L) (mass : E → ℝ)
    (support : V → L → ℝ) (inside : V → L → Bool) (bad : E → Bool)
    (hm : ∀ e, 0 ≤ mass e)
    (hcap : ∀ e, |support (tail e) (label e)| ≤ 1 ∧ |support (head e) (label e)| ≤ 1)
    (discrepancy : ℝ)
    (hbalanced : (∑ e, mass e * support (tail e) (label e)) ≤
      (∑ e, mass e * support (head e) (label e)) + discrepancy)
    (hgood : ∀ e, bad e = false →
      inside (tail e) (label e) = true ∧ support (tail e) (label e) = 1)
    {a : ℝ}
    (hout : ∀ e, (inside (tail e) (label e) = false → |support (tail e) (label e)| ≤ a) ∧
      (inside (head e) (label e) = false → |support (head e) (label e)| ≤ a)) :
    (1 - a) * ((∑ e, if inside (tail e) (label e) then 0 else mass e) +
      (∑ e, if inside (head e) (label e) then 0 else mass e)) ≤
      2 * (∑ e, if bad e then mass e else 0) + discrepancy := by
  let outgoing (e : E) := support (tail e) (label e)
  let incoming (e : E) := support (head e) (label e)
  let outTerm (e : E) := if inside (tail e) (label e) then 0 else mass e * (1 + outgoing e)
  let inTerm (e : E) := if inside (head e) (label e) then 0 else mass e * (1 - incoming e)
  have hboundOut (e : E) :
      (1 - a) * (if inside (tail e) (label e) then 0 else mass e) ≤ outTerm e := by
    cases hs : inside (tail e) (label e)
    · have h := (abs_le.mp ((hout e).1 hs)).1
      simp only [outTerm, hs, Bool.false_eq_true, ite_false]
      rw [mul_comm (1 - a)]
      exact mul_le_mul_of_nonneg_left (by dsimp [outgoing]; linarith) (hm e)
    · simp [outTerm, hs]
  have hboundIn (e : E) :
      (1 - a) * (if inside (head e) (label e) then 0 else mass e) ≤ inTerm e := by
    cases hs : inside (head e) (label e)
    · have h := (abs_le.mp ((hout e).2 hs)).2
      simp only [inTerm, hs, Bool.false_eq_true, ite_false]
      rw [mul_comm (1 - a)]
      exact mul_le_mul_of_nonneg_left (by dsimp [incoming]; linarith) (hm e)
    · simp [inTerm, hs]
  have hreserve (e : E) : inTerm e ≤ mass e * (1 - incoming e) := by
    have h := (abs_le.mp (hcap e).2).2
    unfold inTerm
    split_ifs
    · exact mul_nonneg (hm e) (by dsimp [incoming]; linarith)
    · exact le_rfl
  have hcost (e : E) : outTerm e + mass e * (1 - outgoing e) ≤
      2 * (if bad e then mass e else 0) := by
    cases hb : bad e
    · obtain ⟨hi, hs⟩ := hgood e hb
      simp [outTerm, outgoing, hi, hs]
    cases hi : inside (tail e) (label e)
    · simp only [outTerm, hi, Bool.false_eq_true, ite_false, ite_true]
      ring_nf
      rfl
    · have h := (abs_le.mp (hcap e).1).1
      simp only [outTerm, hi, ite_true, zero_add]
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by dsimp [outgoing]; linarith) (hm e)
  have heq : (∑ e, mass e * (1 - incoming e)) ≤
      (∑ e, mass e * (1 - outgoing e)) + discrepancy := by
    simp only [mul_sub, mul_one, sum_sub_distrib, incoming, outgoing]
    linarith only [hbalanced]
  calc
    _ ≤ (∑ e, outTerm e) + ∑ e, inTerm e := by
      rw [mul_add]
      simp only [mul_sum]
      exact add_le_add (sum_le_sum fun e _ => hboundOut e)
        (sum_le_sum fun e _ => hboundIn e)
    _ ≤ ((∑ e, outTerm e) + ∑ e, mass e * (1 - outgoing e)) + discrepancy := by
      rw [add_assoc]
      exact add_le_add_right ((sum_le_sum fun e _ => hreserve e).trans heq) _
    _ ≤ _ := by
      rw [← sum_add_distrib, mul_sum]
      exact add_le_add_left (sum_le_sum fun e _ => hcost e) _

#print axioms outside_incidence_bound

/-- A coordinate left inverse for each inside label controls the signed
line imbalance at a vertex by the outside incidence. The bound is uniform
in the number of edge occurrences. -/
theorem inside_line_balance_bound {L A : Type*} [Fintype L] [Fintype A]
    (z : L → A → ℝ) (balance : L → ℝ) (B : Finset L) [DecidableEq L]
    (coord : L → A → ℝ) (C : ℝ)
    (error : A → ℝ) (hbalance : ∀ a, ∑ l, balance l * z l a = error a)
    (hleft : ∀ i ∈ B, ∀ j ∈ B, (∑ a, coord i a * z j a) =
      if i = j then 1 else 0)
    (houtside : ∀ j ∈ (univ \ B), ∑ i ∈ B, |∑ a, coord i a * z j a| ≤ C) :
    (∑ l, |balance l|) ≤
      (1 + C) * (∑ j ∈ (univ \ B), |balance j|) +
        ∑ i ∈ B, |∑ a, coord i a * error a| := by
  classical
  let R := univ \ B
  have hsum (f : L → ℝ) : (∑ j ∈ B, f j) + (∑ j ∈ R, f j) = ∑ j, f j := by
    unfold R
    rw [add_comm]
    exact sum_sdiff (subset_univ _)
  have hcoordinate (i : L) (hi : i ∈ B) : balance i =
      (∑ a, coord i a * error a) - ∑ j ∈ R, balance j * (∑ a, coord i a * z j a) := by
    have hh : (∑ j, balance j * (∑ a, coord i a * z j a)) =
        ∑ a, coord i a * error a := by
      simp only [mul_sum]
      rw [sum_comm]
      calc
        _ = ∑ a, coord i a * (∑ j, balance j * z j a) := by
          apply sum_congr rfl
          intro a _
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
        _ = _ := by simp [hbalance]
    have hB :
        (∑ j ∈ B, balance j * (∑ a, coord i a * z j a)) = balance i := by
      have hrow : (∑ j ∈ B, balance j * (∑ a, coord i a * z j a)) =
          ∑ j ∈ B, if i = j then balance i else 0 := by
        apply sum_congr rfl
        intro j hj
        rw [hleft i hi j hj]
        by_cases h : i = j <;> simp [h]
      rw [hrow, sum_ite_eq, ite_eq_left hi]
    rw [← hsum, hB] at hh
    linarith
  have hinside : (∑ i ∈ B, |balance i|) ≤
      C * (∑ j ∈ R, |balance j|) + ∑ i ∈ B, |∑ a, coord i a * error a| := by
    calc
      _ ≤ ∑ i ∈ B, ((∑ j ∈ R, |balance j| * |∑ a, coord i a * z j a|) +
          |∑ a, coord i a * error a|) := by
        apply sum_le_sum
        intro i hi
        rw [hcoordinate i hi]
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        rw [add_comm]
        exact add_le_add_left (by
          simpa only [abs_mul] using
            abs_sum_le_sum_abs (fun j => balance j * (∑ a, coord i a * z j a)) R) _
      _ = (∑ j ∈ R, |balance j| * ∑ i ∈ B, |∑ a, coord i a * z j a|) +
          ∑ i ∈ B, |∑ a, coord i a * error a| := by
        rw [sum_add_distrib, sum_comm (s := B) (t := R)]
        congr 1
        exact sum_congr rfl (fun j _ => (mul_sum ..).symm)
      _ ≤ _ := by
        apply add_le_add_left
        rw [mul_comm, sum_mul]
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (houtside j hj) (abs_nonneg _)
  rw [← hsum (fun j => |balance j|), add_mul, one_mul]
  linarith only [hinside]

#print axioms inside_line_balance_bound

section Transport

variable {L : Type*} [Fintype L]

/-- Two finite label distributions of equal mass can retain all their common
mass on the diagonal. The cost off the diagonal is at most half the absolute
label imbalance. -/
theorem exists_label_matching (a b : L → ℝ)
    (ha : ∀ l, 0 ≤ a l) (hb : ∀ l, 0 ≤ b l) (hab : ∑ l, a l = ∑ l, b l) :
    ∃ w : L → L → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = a i) ∧ (∀ j, ∑ i, w i j = b j) ∧
      (∀ i, min (a i) (b i) ≤ w i i) := by
  classical
  let c (i : L) := min (a i) (b i)
  let ra (i : L) := a i - c i
  let rb (i : L) := b i - c i
  have hra (i : L) : 0 ≤ ra i := sub_nonneg.mpr (min_le_left _ _)
  have hrb (i : L) : 0 ≤ rb i := sub_nonneg.mpr (min_le_right _ _)
  have hc (i : L) : 0 ≤ c i := le_min (ha i) (hb i)
  let R : ℝ := ∑ i, ra i
  have hRab : R = ∑ i, rb i := by simp only [R, ra, rb, sum_sub_distrib, hab]
  let p (i j : L) := ra i * rb j / R
  have hp (i j : L) : 0 ≤ p i j :=
    div_nonneg (mul_nonneg (hra i) (hrb j)) (sum_nonneg fun i _ => hra i)
  have hra' (i : L) : (∑ j, p i j) = ra i := by
    by_cases hR : R = 0
    · have hi : ra i ≤ R := single_le_sum (fun j _ => hra j) (mem_univ i)
      have hzero : ra i = 0 := by linarith only [hi, hR, hra i]
      simp [p, hzero]
    · simp only [p, div_eq_mul_inv, ← sum_mul, ← mul_sum, ← hRab]
      rw [mul_assoc, mul_inv_cancel₀ hR, mul_one]
  have hrb' (j : L) : (∑ i, p i j) = rb j := by
    by_cases hR : R = 0
    · have hi : rb j ≤ R := hRab ▸ single_le_sum (fun i _ => hrb i) (mem_univ j)
      have hzero : rb j = 0 := by linarith only [hi, hR, hrb j]
      simp [p, hzero]
    · simp only [p, div_eq_mul_inv, ← sum_mul]
      change (R * rb j) * R⁻¹ = rb j
      rw [mul_comm R (rb j), mul_assoc, mul_inv_cancel₀ hR, mul_one]
  let w (i j : L) := (if i = j then c i else 0) + p i j
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact add_nonneg (by split_ifs <;> first | exact hc i | exact le_rfl) (hp i j)
  · intro i
    simp only [w, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, hra']
    dsimp [ra]
    ring
  · intro j
    have he : (∑ i, if i = j then c i else 0) = c j := by simp
    simp only [w, sum_add_distrib, he, hrb']
    dsimp [rb]
    ring
  · intro i
    simpa only [w, ite_true] using (le_add_of_nonneg_right (hp i i) : c i ≤ c i + p i i)

/-- The total mass allocated away from matching labels is bounded by half
the absolute imbalance whenever the available diagonal minimum is retained. -/
theorem off_label_mass_le {a b : L → ℝ} (w : L → L → ℝ)
    (ha : ∀ i, ∑ j, w i j = a i) (hab : ∑ i, a i = ∑ i, b i)
    (hdiag : ∀ i, min (a i) (b i) ≤ w i i) [DecidableEq L] :
    (∑ i, ∑ j, if i = j then 0 else w i j) ≤ (∑ i, |a i - b i|) / 2 := by
  have hrow (i : L) : (∑ j, if i = j then 0 else w i j) = a i - w i i := by
    have hs : (∑ j, w i j) =
        (∑ j, if i = j then 0 else w i j) + w i i := by
      have he : (∑ j, if i = j then w i i else 0) = w i i := by simp
      rw [← he, ← sum_add_distrib]
      exact sum_congr rfl (fun j _ => by by_cases h : i = j <;> simp [h])
    rw [ha i] at hs
    linarith only [hs]
  have hsum : (∑ i, (a i - min (a i) (b i))) = (∑ i, |a i - b i|) / 2 := by
    have he (i : L) : a i - min (a i) (b i) = (a i - b i + |a i - b i|) / 2 := by
      rcases le_total (a i) (b i) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    simp only [he, div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_sub_distrib,
      hab, sub_self, zero_add]
  rw [← hsum]
  exact sum_le_sum fun i _ => by rw [hrow]; exact sub_le_sub_left (hdiag i) (a i)

noncomputable def fiberMass {I : Type*} [Fintype I] (f : I → L) (a : I → ℝ)
    (l : L) : ℝ := by
  classical
  exact ∑ i, if f i = l then a i else 0

theorem total_fiberMass {I : Type*} [Fintype I] (f : I → L) (a : I → ℝ) :
    (∑ l, fiberMass f a l) = ∑ i, a i := by
  classical
  unfold fiberMass
  rw [sum_comm]
  simp

omit [Fintype L] in
private theorem normalized_fiberMass {I : Type*} [Fintype I]
    (f : I → L) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (l : L) :
    0 ≤ fiberMass f a l ∧
      ∀ i : I, f i = l → a i ≤ fiberMass f a l := by
  classical
  have h (i : I) : 0 ≤ if f i = l then a i else 0 := by split_ifs <;> simp [ha]
  unfold fiberMass
  refine ⟨sum_nonneg fun i _ => h i, fun i hi => ?_⟩
  simpa only [hi, ite_true] using single_le_sum (fun j _ => h j) (mem_univ i)

private theorem lift_label_marginal {I : Type*} [Fintype I]
    (f : I → L) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (b : L → ℝ) (w : L → L → ℝ) (hw : ∀ k l, 0 ≤ w k l)
    (hrow : ∀ k, ∑ l, w k l = fiberMass f a k)
    (hcol : ∀ l, ∑ k, w k l = b l) (i : I) :
    (∑ l, (a i / fiberMass f a (f i)) * w (f i) l *
        (b l / b l)) = a i := by
  have hterm (l : L) : w (f i) l * (b l / b l) = w (f i) l := by
    by_cases hl : b l = 0
    · have hle := single_le_sum (fun j _ => hw j l) (mem_univ (f i))
      rw [hcol l, hl] at hle
      rw [le_antisymm hle (hw _ _), zero_mul]
    · rw [div_self hl, mul_one]
  simp_rw [mul_assoc, hterm]
  rw [← mul_sum, hrow]
  by_cases hi : fiberMass f a (f i) = 0
  · have hle := (normalized_fiberMass f a ha (f i)).2 i rfl
    rw [hi] at hle
    rw [hi, mul_zero, le_antisymm hle (ha i)]
  · exact div_mul_cancel₀ _ hi

private theorem sum_fiberMass_normalized {K : Type*} [Fintype K]
    (k : K → L) (c : K → ℝ) (H : L → ℝ) :
    (∑ t, H (k t) * (c t / fiberMass k c (k t))) =
      ∑ l, H l * (fiberMass k c l / fiberMass k c l) := by
  classical
  let F (l : L) (t : K) := if k t = l then c t else 0
  have hF (l : L) : fiberMass k c l = ∑ t, F l t := rfl
  have hrow (l : L) : H l * (fiberMass k c l / fiberMass k c l) =
      ∑ t, H l * (F l t / fiberMass k c l) := by
    nth_rw 1 [hF l]
    simp only [div_eq_mul_inv, sum_mul, mul_sum]
  simp only [hrow]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have ht (l : L) : H l * (F l t / fiberMass k c l) =
      if l = k t then H (k t) * (c t / fiberMass k c (k t)) else 0 := by
    by_cases he : l = k t
    · subst l
      simp [F]
    · simp [F, he, Ne.symm he]
  simp only [ht, sum_ite_eq', mem_univ, ite_true]

/-- A label matching lifts to a transport between individual tracks with the
prescribed masses. Splitting by label does not increase the mass of label
changes. -/
theorem exists_track_matching {I J : Type*} [Fintype I] [Fintype J]
    (f : I → L) (g : J → L) (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hab : ∑ i, a i = ∑ j, b j) :
    ∃ w : I → J → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = a i) ∧ (∀ j, ∑ i, w i j = b j) ∧
      (∑ i, ∑ j, @ite ℝ (f i = g j) (Classical.propDecidable _) 0 (w i j)) ≤
        (∑ l, |fiberMass f a l - fiberMass g b l|) / 2 := by
  classical
  let A := fiberMass f a
  let B := fiberMass g b
  have hA : ∀ l, 0 ≤ A l := fun l => (normalized_fiberMass f a ha l).1
  have hB : ∀ l, 0 ≤ B l := fun l => (normalized_fiberMass g b hb l).1
  have hAB : ∑ l, A l = ∑ l, B l := by
    dsimp only [A, B]
    rw [total_fiberMass, total_fiberMass, hab]
  obtain ⟨w, hw, hrow, hcol, hdiag⟩ := exists_label_matching A B hA hB hAB
  let lift (i : I) (j : J) := a i / A (f i) * w (f i) (g j) * (b j / B (g j))
  refine ⟨lift, fun i j => mul_nonneg
    (mul_nonneg (div_nonneg (ha i) (hA _)) (hw _ _)) (div_nonneg (hb j) (hB _)), ?_, ?_, ?_⟩
  · intro i
    unfold lift B
    rw [sum_fiberMass_normalized g b (fun l => a i / A (f i) * w (f i) l)]
    exact lift_label_marginal f a ha B w hw hrow hcol i
  · intro j
    have hr (i : I) : lift i j = (b j / B (g j) * w (f i) (g j)) * (a i / A (f i)) := by
      unfold lift
      ring
    simp only [hr]
    unfold A
    rw [sum_fiberMass_normalized f a (fun l => b j / B (g j) * w l (g j))]
    exact lift_label_marginal g b hb A (fun k l => w l k) (fun k l => hw l k) hcol hrow j
  · have hle := off_label_mass_le w hrow hAB hdiag
    apply le_trans _ hle
    let n (k l : L) := if k = l then 0 else w k l
    have hrewrite (i : I) (j : J) :
        @ite ℝ (f i = g j) (Classical.propDecidable _) 0 (lift i j) =
        a i / A (f i) * n (f i) (g j) * (b j / B (g j)) := by
      by_cases he : f i = g j <;> simp [he, n, lift]
    have hrow (i : I) : (∑ j, a i / A (f i) * n (f i) (g j) * (b j / B (g j))) ≤
        ∑ l, a i / A (f i) * n (f i) l := by
      unfold B
      rw [sum_fiberMass_normalized g b (fun l => a i / A (f i) * n (f i) l)]
      apply sum_le_sum
      intro l _
      by_cases hl : B l = 0
      · change (a i / A (f i) * n (f i) l) * (B l / B l) ≤ _
        rw [hl, zero_div, mul_zero]
        apply mul_nonneg (div_nonneg (ha i) (hA _))
        unfold n
        split_ifs <;> simp [hw]
      · change (a i / A (f i) * n (f i) l) * (B l / B l) ≤ _
        rw [div_self hl, mul_one]
    have hn : ∀ k l, 0 ≤ n k l := by intro k l; unfold n; split_ifs <;> simp [hw]
    simp_rw [hrewrite]
    calc
      _ ≤ ∑ i, ∑ l, a i / A (f i) * n (f i) l := sum_le_sum fun i _ => hrow i
      _ = ∑ l, ∑ i, n (f i) l * (a i / A (f i)) := by
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => mul_comm _ _
      _ ≤ ∑ k, ∑ l, n k l := by
        conv_rhs => rw [sum_comm]
        apply sum_le_sum
        intro l _
        unfold A
        rw [sum_fiberMass_normalized f a (fun k => n k l)]
        apply sum_le_sum
        intro k _
        change n k l * (A k / A k) ≤ n k l
        by_cases hk : A k = 0
        · simpa [hk] using hn k l
        · rw [div_self hk, mul_one]

/-- At every vertex, match incoming tracks to outgoing tracks of equal
total mass. The matching matrices assemble into a conserved weighted
transition graph on all tracks. -/
theorem exists_endpoint_track_matching {I V : Type*} [Fintype I] [Fintype V]
    [DecidableEq V] (tail head : I → V) (label : I → L) (mass : I → ℝ)
    (hm : ∀ i, 0 ≤ mass i)
    (hbal : ∀ v, (∑ i : {i : I // head i = v}, mass i) =
      ∑ j : {j : I // tail j = v}, mass j) :
    ∃ w : I × I → ℝ, (∀ e, 0 ≤ w e) ∧
      (∀ i j, w (i,j) ≠ 0 → head i = tail j) ∧
      (∀ i, ∑ j, w (i,j) = mass i) ∧
      (∀ j, ∑ i, w (i,j) = mass j) ∧
      (∑ i, ∑ j, @ite ℝ (label i = label j) (Classical.propDecidable _) 0 (w (i,j))) ≤
        ∑ v, (∑ l, |fiberMass (fun i : {i : I // head i = v} => label i) (fun i => mass i) l -
          fiberMass (fun j : {j : I // tail j = v} => label j) (fun j => mass j) l|) / 2 := by
  classical
  let Incoming (v : V) := {i : I // head i = v}
  let Outgoing (v : V) := {j : I // tail j = v}
  choose w hw hrow hcol hcost using fun v => exists_track_matching
    (fun i : Incoming v => label i) (fun j : Outgoing v => label j)
    (fun i => mass i) (fun j => mass j) (fun i => hm i) (fun j => hm j) (hbal v)
  let glue (e : I × I) : ℝ :=
    if h : head e.1 = tail e.2 then
      w (head e.1) ⟨e.1, rfl⟩ ⟨e.2, h.symm⟩ else 0
  have hg (i : I) (j : I) (h : head i = tail j) :
      glue (i,j) = w (head i) ⟨i, rfl⟩ ⟨j, h.symm⟩ := by simp [glue, h]
  have hz (i : I) (j : I) (h : head i ≠ tail j) : glue (i,j) = 0 := by simp [glue, h]
  have hrow' (i : I) : (∑ j, glue (i,j)) = mass i := by
    have hsum : (∑ j, glue (i,j)) = ∑ j : Outgoing (head i), glue (i, j) := by
      exact (Fintype.sum_subtype_add_sum_subtype
        (fun j => tail j = head i) (fun j => glue (i,j))).symm.trans (by
          have he : (∑ j : {j : I // ¬ tail j = head i}, glue (i,j)) = 0 :=
            Finset.sum_eq_zero fun j _ => hz i j (Ne.symm j.property)
          rw [he, add_zero])
    rw [hsum]
    exact (sum_congr rfl fun (j : Outgoing (head i)) _ => hg i j j.property.symm).trans
      (hrow (head i) ⟨i, rfl⟩)
  have hcol' (j : I) : (∑ i, glue (i,j)) = mass j := by
    have hsum : (∑ i, glue (i,j)) = ∑ i : Incoming (tail j), glue (i,j) := by
      exact (Fintype.sum_subtype_add_sum_subtype
        (fun i => head i = tail j) (fun i => glue (i,j))).symm.trans (by
          have he : (∑ i : {i : I // ¬ head i = tail j}, glue (i,j)) = 0 :=
            Finset.sum_eq_zero fun i _ => hz i j i.property
          rw [he, add_zero])
    rw [hsum]
    calc
      _ = ∑ i : Incoming (tail j), w (tail j) i ⟨j, rfl⟩ := by
        apply sum_congr rfl
        intro i _
        rcases i with ⟨i, hi⟩
        have hg' : ∀ x (hx : head i = x) (hy : tail j = x),
            glue (i,j) = w x ⟨i, hx⟩ ⟨j, hy⟩ := by
          rintro _ rfl h
          exact hg i j h.symm
        exact hg' (tail j) hi rfl
      _ = _ := hcol (tail j) ⟨j, rfl⟩
  refine ⟨glue, ?_, ?_, hrow', hcol', ?_⟩
  · rintro ⟨i,j⟩
    by_cases h : head i = tail j
    · rw [hg i j h]
      exact hw _ _ _
    · simp [hz i j h]
  · intro i j hn
    by_contra h
    exact hn (hz i j h)
  · let loss (i j : I) : ℝ := if label i = label j then 0 else glue (i,j)
    change (∑ i, ∑ j, loss i j) ≤ _
    have hrowloss (i : I) : (∑ j, loss i j) = ∑ j : Outgoing (head i), loss i j := by
      exact (Fintype.sum_subtype_add_sum_subtype
        (fun j => tail j = head i) (loss i)).symm.trans (by
          have he : (∑ j : {j : I // ¬ tail j = head i}, loss i j) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [loss, hz i j (Ne.symm j.property)]
          rw [he, add_zero])
    simp only [hrowloss]
    let key : I ≃ (Σ v, Incoming v) :=
      { toFun := fun i => ⟨head i, i, rfl⟩
        invFun := fun x => x.2
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨v,i,hi⟩; subst v; rfl }
    have hreindex := key.sum_comp (fun vi : Σ v, Incoming v =>
      ∑ j : Outgoing vi.1, loss vi.2 j)
    rw [Fintype.sum_sigma] at hreindex
    change (∑ i, ∑ j : Outgoing (head i), loss i j) = _ at hreindex
    rw [hreindex]
    apply sum_le_sum
    intro v _
    calc
      _ = ∑ i : Incoming v, ∑ j : Outgoing v,
          @ite ℝ (label i = label j) (Classical.propDecidable _) 0 (w v i j) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        rcases i with ⟨i, hi⟩
        rcases j with ⟨j, hj⟩
        have hg' : ∀ x (hx : head i = x) (hy : tail j = x),
            glue (i,j) = w x ⟨i, hx⟩ ⟨j, hy⟩ := by
          rintro _ rfl h
          exact hg i j h.symm
        change loss i j = _
        simp only [loss, hg' v hi hj]
      _ ≤ _ := hcost v

end Transport

#print axioms exists_label_matching
#print axioms off_label_mass_le
#print axioms exists_track_matching
#print axioms exists_endpoint_track_matching

section WeightedLineBalance

variable {L : Type*} [Fintype L] [DecidableEq L]

private theorem inside_balance_le_outside (B : Finset L) (c : L → L → ℝ)
    (b : L → ℝ)
    (hleft : ∀ i ∈ B, ∀ j ∈ B, c i j = if i = j then 1 else 0)
    (hcancel : ∀ i ∈ B, ∑ j, c i j * b j = 0) :
    (∑ i, |b i|) ≤ ∑ j, if j ∈ B then 0 else (1 + ∑ i ∈ B, |c i j|) * |b j| := by
  classical
  let O := univ \ B
  have hsplit (f : L → ℝ) : (∑ i, f i) = (∑ i ∈ B, f i) + ∑ i ∈ O, f i := by
    rw [add_comm]
    exact (sum_sdiff (subset_univ _) : (∑ i ∈ O, f i) + ∑ i ∈ B, f i = _).symm
  have hb (i : L) (hi : i ∈ B) : b i = -(∑ j ∈ O, c i j * b j) := by
    have h := hcancel i hi
    rw [hsplit] at h
    have hi' : (∑ j ∈ B, c i j * b j) = b i := by
      have hs : (∑ j ∈ B, c i j * b j) = ∑ j ∈ B, if i = j then b j else 0 := by
        exact sum_congr rfl fun j hj => by rw [hleft i hi j hj]; split_ifs <;> simp
      rw [hs, sum_ite_eq, ite_eq_left hi]
    rw [hi'] at h
    linarith only [h]
  have hins : (∑ i ∈ B, |b i|) ≤ ∑ j ∈ O, (∑ i ∈ B, |c i j|) * |b j| := by
    calc
      _ ≤ ∑ i ∈ B, ∑ j ∈ O, |c i j| * |b j| := by
        apply sum_le_sum
        intro i hi
        rw [hb i hi, abs_neg]
        simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => c i j * b j) O
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun j _ => (sum_mul ..).symm
  rw [hsplit]
  calc
    _ ≤ ∑ j ∈ O, (1 + ∑ i ∈ B, |c i j|) * |b j| := by
      simpa only [add_mul, one_mul, sum_add_distrib, add_comm] using
        add_le_add_right hins (∑ i ∈ O, |b i|)
    _ = _ := by
      have hfilter : O = univ.filter (fun j => j ∉ B) := by ext j; simp [O]
      rw [hfilter, sum_filter]
      exact sum_congr rfl fun j _ => by by_cases h : j ∈ B <;> simp [h]

/-- Supporting functionals that expose the outgoing good labels control
the total signed line imbalance by twice the corresponding outside bound times the bad outgoing mass. -/
theorem weighted_line_imbalance_le_of_bound {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (tail head : I → V) (line : I → L) (sgn mass : I → ℝ) (bad : I → Bool)
    (hm : ∀ i, 0 ≤ mass i) (hs : ∀ i, |sgn i| = 1)
    (B : V → Finset L) (c : V → L → L → ℝ) (support : V → L → ℝ)
    (hcap : ∀ v l, |support v l| ≤ 1)
    (hleft : ∀ v i, i ∈ B v → ∀ j ∈ B v, c v i j = if i = j then 1 else 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hout : ∀ v j, j ∉ B v → 1 + ∑ i ∈ B v, |c v i j| ≤ M * (1 - |support v j|))
    (hgood : ∀ i, bad i = false →
      line i ∈ B (tail i) ∧ sgn i * support (tail i) (line i) = 1)
    (hexpose : (∑ i, mass i * (sgn i * support (head i) (line i))) =
      ∑ i, mass i * (sgn i * support (tail i) (line i))) :
    let b := fun v l => ∑ i, if line i = l then mass i * sgn i *
      ((if head i = v then 1 else 0) - (if tail i = v then 1 else 0)) else 0
    (∀ v i, i ∈ B v → ∑ j, c v i j * b v j = 0) →
    (∑ v, ∑ l, |b v l|) ≤ (2 * M) * ∑ i, if bad i then mass i else 0 := by
  dsimp only
  intro hcancel
  let b (v : V) (l : L) : ℝ := ∑ i, if line i = l then mass i * sgn i *
      ((if head i = v then 1 else 0) - (if tail i = v then 1 else 0)) else 0
  let C (v : V) (l : L) : ℝ := if l ∈ B v then 0 else 1 + ∑ i ∈ B v, |c v i l|
  have hC (v : V) (l : L) : 0 ≤ C v l := by
    unfold C
    split_ifs
    · rfl
    · exact add_nonneg zero_le_one (sum_nonneg fun j _ => abs_nonneg _)
  have hbnd : (∑ v, ∑ l, |b v l|) ≤ ∑ v, ∑ l, C v l * |b v l| := by
    apply sum_le_sum
    intro v _
    have h := inside_balance_le_outside (B v) (c v) (b v) (hleft v) (hcancel v)
    exact h.trans (le_of_eq (sum_congr rfl fun l _ => by
      by_cases hl : l ∈ B v <;> simp [C, hl]))
  let weightedIncidence (v : V) (l : L) (i : I) : ℝ :=
    if line i = l then mass i * ((if head i = v then 1 else 0) +
      (if tail i = v then 1 else 0)) else 0
  have hbudget (v : V) (l : L) : |b v l| ≤ ∑ i, weightedIncidence v l i := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    by_cases hl : line i = l
    · simp only [hl, ite_true, abs_mul, abs_of_nonneg (hm i), hs, mul_one, weightedIncidence]
      apply mul_le_mul_of_nonneg_left _ (hm i)
      by_cases hh : head i = v <;> by_cases ht : tail i = v <;> norm_num [hh, ht]
    · simp [weightedIncidence, hl]
  have hswap (i : I) (v : V) : (∑ l, C v l * weightedIncidence v l i) =
      (if head i = v then mass i * C v (line i) else 0) +
      (if tail i = v then mass i * C v (line i) else 0) := by
    unfold weightedIncidence
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    by_cases hh : head i = v <;> by_cases ht : tail i = v <;> simp [hh, ht] <;> ring
  have hcharge : (∑ v, ∑ l, C v l * |b v l|) ≤
      ∑ i, (mass i * C (head i) (line i) + mass i * C (tail i) (line i)) := by
    calc
      _ ≤ ∑ v, ∑ l, C v l * ∑ i, weightedIncidence v l i := by
        exact sum_le_sum fun v _ => sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hbudget v l) (hC v l)
      _ = _ := by
        simp_rw [mul_sum, sum_comm (s := (univ : Finset L)) (t := (univ : Finset I))]
        rw [sum_comm]
        simp_rw [hswap, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  let out (i : I) := sgn i * support (tail i) (line i)
  let inc (i : I) := sgn i * support (head i) (line i)
  have houtcap (i : I) : |out i| ≤ 1 := by simpa only [out, abs_mul, hs, one_mul] using
    (hcap (tail i) (line i))
  have hinccap (i : I) : |inc i| ≤ 1 := by simpa only [inc, abs_mul, hs, one_mul] using
    (hcap (head i) (line i))
  have hcout (i : I) : C (tail i) (line i) + M * (1 - out i) ≤
      (2 * M) * (if bad i then (1 : ℝ) else 0) := by
    by_cases hb : bad i = true
    · simp only [hb, ite_true]
      by_cases hmem : line i ∈ B (tail i)
      · simp only [C, hmem, ite_true]
        have hl := (abs_le.mp (houtcap i)).1
        nlinarith only [mul_nonneg hM (show 0 ≤ out i + 1 by linarith only [hl])]
      · have h := hout (tail i) (line i) hmem
        have hh : -out i ≤ |support (tail i) (line i)| := by
          simpa only [out, abs_mul, hs, one_mul, abs_neg] using le_abs_self (-(out i))
        simp only [C, hmem, ite_false]
        nlinarith only [h, mul_le_mul_of_nonneg_left hh hM]
    · have hb' := Bool.eq_false_of_not_eq_true hb
      have hh := hgood i hb'
      simp [hb', C, hh.1, out, hh.2]
  have hcin (i : I) : C (head i) (line i) ≤ M * (1 - inc i) := by
    by_cases hmem : line i ∈ B (head i)
    · simp only [C, hmem, ite_true]
      have hh := (abs_le.mp (hinccap i)).2
      exact mul_nonneg hM (sub_nonneg.mpr hh)
    · have h := hout (head i) (line i) hmem
      have hh : inc i ≤ |support (head i) (line i)| := by
        simpa only [inc, abs_mul, hs, one_mul] using le_abs_self (inc i)
      simp only [C, hmem, ite_false]
      exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) hM)
  have hdef : (∑ i, mass i * (1 - inc i)) = ∑ i, mass i * (1 - out i) := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
    exact congrArg ((∑ i, mass i) - ·) hexpose
  have htotal :
      (∑ i, mass i * C (tail i) (line i)) + M * (∑ i, mass i * (1 - out i)) ≤
      (2 * M) * (∑ i, if bad i then mass i else 0) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (hcout i) (hm i)
    cases hp : bad i <;> simp only [hp, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
      linarith only [h]
  have hin : (∑ i, mass i * C (head i) (line i)) ≤
      M * ∑ i, mass i * (1 - inc i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      simpa only [← mul_left_comm] using mul_le_mul_of_nonneg_left (hcin i) (hm i)
  apply hbnd.trans (hcharge.trans _)
  rw [hdef] at hin
  rw [sum_add_distrib]
  linarith only [htotal, hin]

theorem weighted_line_imbalance_le {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (tail head : I → V) (line : I → L) (sgn mass : I → ℝ) (bad : I → Bool)
    (hm : ∀ i, 0 ≤ mass i) (hs : ∀ i, |sgn i| = 1)
    (B : V → Finset L) (c : V → L → L → ℝ) (support : V → L → ℝ)
    (hcap : ∀ v l, |support v l| ≤ 1)
    (hleft : ∀ v i, i ∈ B v → ∀ j ∈ B v, c v i j = if i = j then 1 else 0)
    (hout : ∀ v j, j ∉ B v → 1 + ∑ i ∈ B v, |c v i j| ≤ 6 * (1 - |support v j|))
    (hgood : ∀ i, bad i = false →
      line i ∈ B (tail i) ∧ sgn i * support (tail i) (line i) = 1)
    (hexpose : (∑ i, mass i * (sgn i * support (head i) (line i))) =
      ∑ i, mass i * (sgn i * support (tail i) (line i))) :
    let b := fun v l => ∑ i, if line i = l then mass i * sgn i *
      ((if head i = v then 1 else 0) - (if tail i = v then 1 else 0)) else 0
    (∀ v i, i ∈ B v → ∑ j, c v i j * b v j = 0) →
    (∑ v, ∑ l, |b v l|) ≤ 12 * ∑ i, if bad i then mass i else 0 := by
  simpa only [show (2 : ℝ) * 6 = 12 by norm_num] using
    weighted_line_imbalance_le_of_bound tail head line sgn mass bad hm hs
    B c support hcap hleft 6 (by norm_num) hout hgood hexpose

#print axioms weighted_line_imbalance_le

end WeightedLineBalance

end KLLChordalGap
