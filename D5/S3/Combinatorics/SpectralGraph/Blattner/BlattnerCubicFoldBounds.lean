/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicFoldBounds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicFoldBounds
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Cubic Fold Bounds for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerWordEndpoint
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSquareRowBounds

section

open Polynomial Matrix BlattnerContinuants BlattnerDecimation BlattnerBounds
open BlattnerDefects BlattnerOrdered

namespace BlattnerAffine

theorem ordinary_fold_trace_data (s : ℕ → ℤ) (q : ℕ) (hq : q%2=1)
    (hs : ∀ i, s i=1 ∨ s i=-1)
    (hcenter : diagonalWeight s (2*q+1)=0)
    (hglobal : ∀ i < 2*q+1, diagonalWeight s (4*q+2-i) =
      if i%2=0 then -diagonalWeight s i else diagonalWeight s i)
    (hf : ∀ e < 2*q, s (4*q+1-e)=s e)
    (hp : ∀ j < q, edgeProduct s (2*j)+edgeProduct s (2*j+1)=0)
    (hO : ∃ j < q+1, diagonalWeight s (2*j) ≠ 0) :
    ∃ t : ℤ, (decimated (pathWeight s) (4*q+3)).trace = (t:ℂ) ∧ (8:ℤ) ∣ t ∧
      2 ≤ defectCount s (2*q+1) ∧ defectCount s (2*q+1)%2=0 ∧
      (t ≠ 0 → 4 ≤ defectCount s (2*q+1)) ∧
      (defectCount s (2*q+1)=2 → ∀ i < 4*q+3, i%2=1 → diagonalWeight s i=0) := by
  obtain ⟨hleft, hleftc⟩ := square_left_diagonals s q hq hs false (by simpa using hf) hp
  simp only [Bool.false_eq_true, ite_false] at hleft hleftc
  have hc0 : diagonalWeight s q=0 := by
    unfold diagonalWeight
    rw [hleftc, sub_neg_eq_add, neg_add_cancel]
  have hcount := defectCount_left_reflect s q
    (fun i hi => by rw [hleft i hi])
  rw [ite_eq_right (not_not.mpr hc0), add_zero] at hcount
  let S := ∑ i ∈ Finset.range q, if i%2=1 then diagonalWeight s i else 0
  have hS : (2 : ℤ) ∣ S := by
    apply Finset.dvd_sum
    intro i _
    by_cases h : i%2=1
    · rw [ite_eq_left h]
      rcases diagonal_sign_cases s hs i with h | h | h <;> rw [h] <;> decide
    · rw [ite_eq_right h]
      exact dvd_zero _
  have htrace := square_trace s hs q hq hcenter hglobal false (by simpa using hleft)
  have htr : (decimated (pathWeight s) (4*q+3)).trace = ((4*S : ℤ):ℂ) := by
    simpa [S, hc0] using htrace
  obtain ⟨j, hj, hnj⟩ := hO
  have hej : ∃ e < q, e%2=0 ∧ diagonalWeight s e ≠ 0 := by
    by_cases hl : 2*j < q
    · exact ⟨2*j, hl, by omega, hnj⟩
    · let e := 2*q-2*j
      have he : e < q := by dsimp [e]; omega
      refine ⟨e, he, by dsimp [e]; omega, ?_⟩
      have h := hleft e he
      rw [show 2*q-e=2*j by dsimp [e]; omega] at h
      exact fun hz => hnj (h.trans hz)
  obtain ⟨e, he, hepar, hne⟩ := hej
  have hemem : e ∈ (Finset.range q).filter (fun i => diagonalWeight s i ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he, hne⟩
  have hpos : 0 < defectCount s q := Finset.card_pos.mpr ⟨e, hemem⟩
  have htwo (i : ℕ) (hi : i < q) (hodd : i%2=1) (hni : diagonalWeight s i ≠ 0) :
      1 < defectCount s q :=
    Finset.one_lt_card_iff.mpr ⟨e, i, hemem,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hni⟩, by omega⟩
  refine ⟨4*S, htr, by omega, by omega, by omega, ?_, ?_⟩
  · intro hn
    by_contra! hlt
    apply hn
    have hzero : S = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hp : i%2=1
      · rw [ite_eq_left hp]
        by_contra hni
        have h := htwo i (Finset.mem_range.mp hi) hp hni
        omega
      · exact ite_eq_right hp
    rw [hzero, mul_zero]
  · intro h2 i hi hpar
    have hz₁ (x : ℕ) (hx : x < q) (hxpar : x%2=1) : diagonalWeight s x=0 := by
      by_contra hn
      have h := htwo x hx hxpar hn
      omega
    have hz₂ (x : ℕ) (hx : x < 2*q+1) (hxpar : x%2=1) : diagonalWeight s x=0 := by
      rcases lt_trichotomy x q with hl | rfl | hr
      · exact hz₁ x hl hxpar
      · exact hc0
      · have h := hleft (2*q-x) (by omega)
        have hz := hz₁ (2*q-x) (by omega) (by omega)
        simpa only [show 2*q-(2*q-x)=x by omega, hz] using h
    rcases lt_trichotomy i (2*q+1) with hl | heq | hgt
    · exact hz₂ i hl hpar
    · rwa [heq]
    · have h := hglobal (4*q+2-i) (by omega)
      have hz := hz₂ (4*q+2-i) (by omega) (by omega)
      simpa only [show 4*q+2-(4*q+2-i)=i by omega, hz, neg_zero, ite_self] using h

end BlattnerAffine

end

section

open Polynomial BlattnerBounds BlattnerDefects BlattnerDecimation

namespace BlattnerOrdered

local macro "reduce_fold_link " h:ident : tactic =>
  `(tactic| first | rw [ite_eq_left $h] | rw [ite_eq_right $h])

private noncomputable def rowWeight (c : ℝ) (i : ℕ) : ℝ :=
  if i%2=0 then 1 else c

private theorem rowWeight_pos (c : ℝ) (hc : 0 < c) (i : ℕ) : 0 < rowWeight c i := by
  unfold rowWeight
  split <;> norm_num [hc]

private theorem signed_diagonal_bounds (d : ℤ) (hd : d=0 ∨ d=2 ∨ d=-2) (a : Bool) :
    (if a then -(d : ℝ) else (d : ℝ)) ≤ 2 := by
  cases a <;> rcases hd with h | h | h <;> norm_num [h]

private noncomputable def centerRowWeight (q i : ℕ) : ℝ :=
  if i=2*q+1 then 2/3 else rowWeight (1/3) i

private theorem centerRowWeight_pos (q i : ℕ) : 0 < centerRowWeight q i := by
  unfold centerRowWeight
  split
  · norm_num
  · exact rowWeight_pos _ (by norm_num) i

theorem fold_root_bound_three (s : ℕ → ℤ) (hs : ∀ i, s i=1 ∨ s i=-1) (q : ℕ)
    (hp : ∀ j ≤ 2*q, j ≠ q → edgeProduct s (2*j)+edgeProduct s (2*j+1)=0)
    (hd : ∀ i, diagonalWeight s i=0 ∨ diagonalWeight s i=2 ∨ diagonalWeight s i=-2)
    (hzero : ∀ i < 4*q+3, i%2=1 → diagonalWeight s i=0)
    (a : Bool) (z : ℂ) (hz : (decimated (pathWeight s) (4*q+3)).charpoly.IsRoot z) :
    (if a then -z.re else z.re) ≤ 3 := by
  apply decimated_root_signed_real_le_of_rows s hs a (4*q+3) (centerRowWeight q)
    (fun i _ => centerRowWeight_pos q i) 3 _ z hz
  intro i hi
  let D : ℝ := if a then -((diagonalWeight s i : ℤ) : ℝ) else ((diagonalWeight s i : ℤ) : ℝ)
  change D +
    (if rightLink (edgeProduct s) (4*q+3) i then centerRowWeight q (i+1)/centerRowWeight q i else 0) +
    (if leftLink (edgeProduct s) i then centerRowWeight q (i-1)/centerRowWeight q i else 0) ≤ _
  have hdi : D ≤ 2 := signed_diagonal_bounds _ (hd i) a
  by_cases he : i%2=0
  · have hn : i≠2*q+1 := by omega
    have hr : ¬ (i+1)%2=0 := by omega
    have hw : centerRowWeight q i = 1 := by
      unfold centerRowWeight rowWeight
      rw [ite_eq_right hn, ite_eq_left he]
    have hwR : centerRowWeight q (i+1) = if i=2*q then 2/3 else 1/3 := by
      unfold centerRowWeight rowWeight
      rw [ite_eq_right hr]
      by_cases h : i=2*q
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    rw [hw, hwR]
    by_cases hl : leftLink (edgeProduct s) i <;> reduce_fold_link hl
    · have hm : 0 < i := hl.1
      have hprev : ¬ (i-1)%2=0 := by omega
      have hwL : centerRowWeight q (i-1) = if i=2*q+2 then 2/3 else 1/3 := by
        unfold centerRowWeight rowWeight
        rw [ite_eq_right hprev]
        by_cases h : i=2*q+2
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [hwL]
      by_cases h₁ : i=2*q <;> by_cases h₂ : i=2*q+2
      · omega
      all_goals
        by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_fold_link hr' <;>
          norm_num [h₁, h₂] at hdi ⊢ <;> linarith
    · by_cases h₁ : i=2*q <;>
        by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_fold_link hr' <;>
        norm_num [h₁] at hdi ⊢ <;> linarith
  · have hD : D = 0 := by simp [D, hzero i hi (by omega)]
    rw [hD]
    have hr : (i+1)%2=0 := by omega
    have hr' : i+1≠2*q+1 := by omega
    have hwR : centerRowWeight q (i+1) = 1 := by
      unfold centerRowWeight rowWeight
      rw [ite_eq_right hr', ite_eq_left hr]
    rw [hwR]
    by_cases hl : leftLink (edgeProduct s) i <;> reduce_fold_link hl
    · have hm : 0 < i := hl.1
      have hp₁ : (i-1)%2=0 := by omega
      have hp₂ : i-1≠2*q+1 := by omega
      have hwL : centerRowWeight q (i-1) = 1 := by
        unfold centerRowWeight rowWeight
        rw [ite_eq_right hp₂, ite_eq_left hp₁]
      rw [hwL]
      by_cases hr'' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_fold_link hr''
      · have h := odd_double_link_at_center _ q i hi (by omega) hp hr'' hl
        norm_num [centerRowWeight, h]
      · by_cases hc : i=2*q+1 <;> norm_num [centerRowWeight, rowWeight, hc, he]
    · by_cases hc : i=2*q+1 <;>
        by_cases hr'' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_fold_link hr'' <;>
        norm_num [centerRowWeight, rowWeight, hc, he]

theorem fold_root_bound_eleven_fourths (s : ℕ → ℤ) (hs : ∀ i, s i=1 ∨ s i=-1) (q : ℕ)
    (hp : ∀ j ≤ 2*q, j ≠ q → edgeProduct s (2*j)+edgeProduct s (2*j+1)=0)
    (hb : edgeProduct s (2*q) = -1)
    (hd : ∀ i, diagonalWeight s i=0 ∨ diagonalWeight s i=2 ∨ diagonalWeight s i=-2)
    (hzero : ∀ i < 4*q+3, i%2=1 → diagonalWeight s i=0)
    (a : Bool) (z : ℂ) (hz : (decimated (pathWeight s) (4*q+3)).charpoly.IsRoot z) :
    (if a then -z.re else z.re) ≤ 11/4 := by
  apply decimated_root_signed_real_le_of_rows s hs a (4*q+3) (rowWeight (3/8))
    (fun i _ => rowWeight_pos _ (by norm_num) i) (11/4) _ z hz
  intro i hi
  let D : ℝ := if a then -((diagonalWeight s i : ℤ) : ℝ) else ((diagonalWeight s i : ℤ) : ℝ)
  change D +
    (if rightLink (edgeProduct s) (4*q+3) i then rowWeight (3/8) (i+1)/rowWeight (3/8) i else 0) +
    (if leftLink (edgeProduct s) i then rowWeight (3/8) (i-1)/rowWeight (3/8) i else 0) ≤ _
  have hdi : D ≤ 2 := signed_diagonal_bounds _ (hd i) a
  by_cases he : i%2=0
  · have hr : (i+1)%2≠0 := by omega
    by_cases hl : leftLink (edgeProduct s) i <;> reduce_fold_link hl
    · have hprev : (i-1)%2≠0 := by have := hl.1; omega
      by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_fold_link hr' <;>
        norm_num [rowWeight, he, hr, hprev] <;> linarith
    · by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_fold_link hr' <;>
        norm_num [rowWeight, he, hr] <;> linarith
  · have hD : D = 0 := by simp [D, hzero i hi (by omega)]
    rw [hD]
    have hr : (i+1)%2=0 := by omega
    by_cases hl : leftLink (edgeProduct s) i <;> reduce_fold_link hl
    · have hprev : (i-1)%2=0 := by have := hl.1; omega
      have hn : ¬ rightLink (edgeProduct s) (4*q+3) i := by
        intro ht
        have h := odd_double_link_at_center _ q i hi (by omega) hp ht hl
        have h' := hl.2
        rw [h, show 2*q+1-1=2*q by omega, hb] at h'
        omega
      reduce_fold_link hn
      norm_num [rowWeight, he, hprev]
    · by_cases hr' : rightLink (edgeProduct s) (4*q+3) i <;> reduce_fold_link hr' <;>
        norm_num [rowWeight, he, hr]

end BlattnerOrdered

end

section

open Matrix Polynomial
open scoped BigOperators

namespace BlattnerAffine


local notation "recipFactors" => BlattnerTrace.reciprocalFactors

private theorem recip_factors_filter (rs : Multiset ℂ) :
    recipFactors (rs.filter (· ≠ 0)) = recipFactors rs := by
  have hcons (z : ℂ) (r : Multiset ℂ) :
      recipFactors (z ::ₘ r) = (1 - C z * X) * recipFactors r := by
    change (Multiset.map (fun a : ℂ => 1 - C a * X) (z ::ₘ r)).prod =
      (1 - C z * X) * (Multiset.map (fun a : ℂ => 1 - C a * X) r).prod
    rw [Multiset.map_cons, Multiset.prod_cons]
  induction rs using Multiset.induction_on with
  | empty => simp only [Multiset.filter_zero]
  | cons z r ih =>
    by_cases hz : z = 0
    · subst z
      simp [hcons, ih]
    · simp [hcons, ih, hz]

private theorem expansion_coeff (z v w : ℂ) :
    (1 - C z * X) * ((1 - C v * X) * (1 - C w * X)) =
      1 + C (-(z+v+w))*X + C (z*v+z*w+v*w)*X^2 + C (-(z*v*w))*X^3 := by
  simp only [map_add, map_mul, map_neg]
  ring

theorem cubic_root_data {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ)
    (hd : E.charpolyRev.natDegree = 3) :
    ∃ z v w : ℂ, E.charpoly.IsRoot z ∧ E.charpoly.IsRoot v ∧ E.charpoly.IsRoot w ∧
      z+v+w = -E.charpolyRev.coeff 1 ∧
      z*v+z*w+v*w = E.charpolyRev.coeff 2 ∧
      -(z*v*w) = E.charpolyRev.coeff 3 ∧
      z^2+v^2+w^2 = (E^2).trace ∧
      (∀ x : ℂ, x^3 + E.charpolyRev.coeff 1*x^2 + E.charpolyRev.coeff 2*x +
        E.charpolyRev.coeff 3 = 0 → x = z ∨ x = v ∨ x = w) := by
  let rs := E.charpoly.roots.filter (· ≠ 0)
  have hcard : rs.card = 3 := (BlattnerTrace.card_nonzero_roots E).trans hd
  obtain ⟨z, v, w, hset⟩ := Multiset.card_eq_three.mp hcard
  have hlist : rs = z ::ₘ v ::ₘ w ::ₘ 0 := hset
  have hroot (x : ℂ) (hx : x ∈ rs) : E.charpoly.IsRoot x :=
    isRoot_of_mem_roots (Multiset.mem_filter.mp hx).1
  have hz := hroot z (by rw [hlist]; simp)
  have hv := hroot v (by rw [hlist]; simp)
  have hw := hroot w (by rw [hlist]; simp)
  have heq : E.charpolyRev = recipFactors E.charpoly.roots := by
    rw [← E.reverse_charpoly]
    exact (congrArg Polynomial.reverse
      ((IsAlgClosed.splits _).eq_prod_roots_of_monic E.charpoly_monic)).trans
        (BlattnerTrace.reverse_root_factors _)
  rw [← recip_factors_filter] at heq
  change E.charpolyRev = recipFactors rs at heq
  rw [hlist] at heq
  have hpoly : E.charpolyRev =
      1 + C (-(z+v+w))*X + C (z*v+z*w+v*w)*X^2 + C (-(z*v*w))*X^3 :=
    heq.trans (by
      change (Multiset.map (fun a : ℂ => 1 - C a * X) (z ::ₘ v ::ₘ w ::ₘ 0)).prod = _
      simpa only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_zero, Multiset.prod_zero,
        mul_one] using expansion_coeff z v w)
  have hcoeff (d : ℕ) := congrArg (fun P : ℂ[X] => P.coeff d) hpoly
  have h1 : E.charpolyRev.coeff 1 = -(z+v+w) := by
    have h := hcoeff 1
    norm_num only [coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow] at h
    simpa only [ite_true, ite_false, add_zero, zero_add] using h
  have h2 : E.charpolyRev.coeff 2 = z*v+z*w+v*w := by
    have h := hcoeff 2
    norm_num only [coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow] at h
    simpa only [ite_true, ite_false, add_zero, zero_add] using h
  have h3 : E.charpolyRev.coeff 3 = -(z*v*w) := by
    have h := hcoeff 3
    norm_num only [coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow] at h
    simpa only [ite_true, ite_false, add_zero, zero_add] using h
  refine ⟨z, v, w, hz, hv, hw, by rw [h1, neg_neg], h2.symm, h3.symm, ?_, ?_⟩
  · rw [BlattnerTrace.trace_sq_eq_sum_nonzero_roots]
    change _ = (rs.map (· ^ 2)).sum
    rw [hlist]
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero, add_zero]
    abel
  · intro x hx
    rw [h1, h2, h3, show x^3 + -(z+v+w)*x^2 + (z*v+z*w+v*w)*x + -(z*v*w) =
      (x-z)*(x-v)*(x-w) by ring] at hx
    rcases mul_eq_zero.mp hx with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))

end BlattnerAffine

end
