/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSquareCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSquareCount
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Spectral bounds force the cancellation needed for the quadratic count. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSquareRowBounds
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticCancellation

section

open BlattnerBounds BlattnerDefects

namespace BlattnerOrdered

theorem left_defect_pair (s : ℕ → ℤ) (q i : ℕ) (hq : q%2=1)
    (hleft : ∀ j < q, diagonalWeight s (2*q-j) = diagonalWeight s j)
    (hN : defectCount s (2*q+1) = 2)
    (hi : i < 2*q+1) (he : i%2=0) (hd : diagonalWeight s i ≠ 0) :
    ∀ j < 2*q+1, diagonalWeight s j ≠ 0 → j=i ∨ j=2*q-i := by
  classical
  have hne : i ≠ 2*q-i := by omega
  have ho : diagonalWeight s (2*q-i) = diagonalWeight s i := by
    by_cases h : i < q
    · exact hleft i h
    · have h' := hleft (2*q-i) (by omega)
      rwa [show 2*q-(2*q-i)=i by omega, eq_comm] at h'
  let S := (Finset.range (2*q+1)).filter fun j => diagonalWeight s j ≠ 0
  have hsub : {i, 2*q-i} ⊆ S := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hd⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ho ▸ hd⟩
  have hcard : ({i, 2*q-i} : Finset ℕ).card = 2 := Finset.card_pair_eq_two_iff.mpr hne
  have hS : S = {i, 2*q-i} := (Finset.eq_of_subset_of_card_le hsub (hN.trans hcard.symm).le).symm
  intro j hj h
  have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩
  simpa [hS] using hmem

theorem square_two_defects_one_sign (s : ℕ → ℤ) (q i : ℕ) (hq : q%2=1)
    (hcen : diagonalWeight s (2*q+1)=0)
    (hglobal : ∀ j < 2*q+1, diagonalWeight s (4*q+2-j) =
      if j%2=0 then -diagonalWeight s j else diagonalWeight s j)
    (hedge : ∀ j < 2*q, edgeProduct s (4*q+1-j) = -edgeProduct s j)
    (hb : edgeProduct s (2*q) = -1)
    (hbc : edgeProduct s (2*q+1) = edgeProduct s (2*q))
    (hleft : ∀ j < q, diagonalWeight s (2*q-j) = diagonalWeight s j)
    (hleftb : ∀ j < 2*q, j ≠ q-1 → j ≠ q → edgeProduct s (2*q-1-j) = edgeProduct s j)
    (hi : i < 2*q+1) (he : i%2=0) (hd : diagonalWeight s i ≠ 0)
    (hN : defectCount s (2*q+1) = 2) :
    ∃ a : Bool, ∀ j < 4*q+3, rightLink (edgeProduct s) (4*q+3) j → leftLink (edgeProduct s) j →
      (if a then -diagonalWeight s j else diagonalWeight s j) ≤ 0 := by
  let d := diagonalWeight s
  let b := edgeProduct s
  have hsupport := left_defect_pair s q i hq hleft hN hi he hd
  have href (j : ℕ) (hj : j ≤ 2*q) : d (2*q-j) = d j := by
    by_cases h : j < q
    · exact hleft j h
    · by_cases hc : j=q
      · rw [hc, show 2*q-q=q by omega]
      · have hh := hleft (2*q-j) (by omega)
        rw [show 2*q-(2*q-j)=j by omega] at hh
        exact hh.symm
  have hloc (j : ℕ) (hj : j < 2*q+1) (h : d j ≠ 0) : d j = d i ∧ j%2=0 := by
    rcases hsupport j hj h with rfl | rfl
    · exact ⟨rfl, he⟩
    · exact ⟨href i (by omega), by omega⟩
  have hpattern (x : ℕ) (hx : x < 4*q+3) (hr : rightLink b (4*q+3) x)
      (hl : leftLink b x) (hn : d x ≠ 0) :
      ∃ j, 0 < j ∧ j < 2*q ∧ j%2=0 ∧ d j ≠ 0 ∧
        ((d x = d i ∧ b j=1 ∧ b (j-1)=1) ∨ (d x = -d i ∧ b j= -1 ∧ b (j-1)= -1)) := by
    by_cases h : x < 2*q+1
    · have h' := hloc x h hn
      have hne : x ≠ 2*q := by
        intro hc
        have hh := hr.2
        change edgeProduct s x = 1 at hh
        rw [hc, hb] at hh
        omega
      exact ⟨x, hl.1, by omega, h'.2, hn, Or.inl ⟨h'.1, hr.2, hl.2⟩⟩
    · have hcen' : x ≠ 2*q+1 := by
        intro hc
        exact hn (hc ▸ hcen)
      let j := 4*q+2-x
      have hj : j < 2*q+1 := by dsimp [j]; omega
      have hj₀ : 0 < j := by have := hr.1; dsimp [j]; omega
      have hrev : 4*q+2-j=x := by dsimp [j]; omega
      have hdiag := hglobal j hj
      rw [hrev] at hdiag
      have hne : d j ≠ 0 := by
        intro hz
        change diagonalWeight s j = 0 at hz
        simp [hz] at hdiag
        exact hn hdiag
      have hj₂ : j < 2*q := by
        have he' := hl.2
        change edgeProduct s (x-1) = 1 at he'
        by_contra! hh
        have hx' : x-1=2*q+1 := by dsimp [j] at hh; omega
        rw [hx', hbc, hb] at he'
        omega
      have hbj := hedge j hj₂
      have hbj' := hedge (j-1) (by omega)
      rw [show 4*q+1-j=x-1 by dsimp [j]; omega] at hbj
      rw [show 4*q+1-(j-1)=x by dsimp [j]; omega] at hbj'
      have hloc' := hloc j hj hne
      rw [ite_eq_left hloc'.2] at hdiag
      exact ⟨j, hj₀, hj₂, hloc'.2, hne, Or.inr
        ⟨by
           change diagonalWeight s x = -diagonalWeight s i
           have hh : diagonalWeight s j = diagonalWeight s i := hloc'.1
           rw [hdiag, hh],
          by
            have hh : b (x-1) = 1 := hl.2
            change b (x-1) = -b j at hbj
            omega,
          by
            have hh : b x = 1 := hr.2
            change b x = -b (j-1) at hbj'
            omega⟩⟩
  have himpossible :
      ¬ ∃ j k, 0 < j ∧ j < 2*q ∧ 0 < k ∧ k < 2*q ∧ d j ≠ 0 ∧ d k ≠ 0 ∧
        b j=1 ∧ b (j-1)=1 ∧ b k= -1 ∧ b (k-1)= -1 := by
    rintro ⟨j, k, hj, hj', hk, hk', hDj, hDk, hbj, hbj', hbk, hbk'⟩
    have hjk : k = 2*q-j := by
      rcases hsupport j (by omega) hDj with h | h <;>
        rcases hsupport k (by omega) hDk with h' | h'
      · rw [h] at hbj
        rw [h'] at hbk
        omega
      · omega
      · omega
      · rw [h] at hbj
        rw [h'] at hbk
        omega
    have hjpar := (hloc j (by omega) hDj).2
    by_cases hh : j=q-1
    · have h₁ := hleftb (j-1) (by omega) (by omega) (by omega)
      rw [show 2*q-1-(j-1)=k by omega] at h₁
      change b k = b (j-1) at h₁
      omega
    · have h₁ := hleftb j hj' hh (by omega)
      rw [show 2*q-1-j=k-1 by omega] at h₁
      change b (k-1) = b j at h₁
      omega
  by_cases H : ∃ j, j < 4*q+3 ∧ rightLink b (4*q+3) j ∧ leftLink b j ∧ 0 < d j
  · obtain ⟨x, hx, hr, hl, hD⟩ := H
    refine ⟨true, ?_⟩
    intro y hy hyr hyl
    simp only [ite_true]
    by_contra! h
    change 0 < -d y at h
    have hp := hpattern x hx hr hl (by omega)
    have hn := hpattern y hy hyr hyl (by omega)
    obtain ⟨j, hj, hj', _, hDj, hJ⟩ := hp
    obtain ⟨k, hk, hk', _, hDk, hK⟩ := hn
    rcases hJ with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
      rcases hK with ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩
    · omega
    · exact himpossible ⟨j, k, hj, hj', hk, hk', hDj, hDk, h₂, h₃, h₅, h₆⟩
    · exact himpossible ⟨k, j, hk, hk', hj, hj', hDk, hDj, h₅, h₆, h₂, h₃⟩
    · omega
  · refine ⟨false, ?_⟩
    intro j hj hr hl
    simp only [Bool.false_eq_true, ite_false]
    exact le_of_not_gt (fun h => H ⟨j, hj, hr, hl, h⟩)

end BlattnerOrdered

end

section

open Complex Polynomial Matrix BlattnerContinuants BlattnerDecimation BlattnerBounds
open BlattnerDefects BlattnerAffine BlattnerFoldCount
open scoped BigOperators

namespace BlattnerOrdered

private theorem square_label_odd_normalized (s : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k)
    (hs : ∀ i, s i=1 ∨ s i=-1) (hl : ModFourLabel s (k+3) false true false)
    (hd : (matchingPolynomial s (k+3)).natDegree=2)
    (hc : s (halfSize (k+3)-2)=1) :
    ∀ i < 2^k, diagonalWeight s (2*i)=0 := by
  let G := 2^k
  let q := G-1
  have hG : 2 ≤ G := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hk
  have hGev : G%2=0 := by
    dsimp [G]
    rw [show k=(k-1)+1 by omega, pow_succ]
    omega
  have hq : q%2=1 := by dsimp [q]; omega
  have hqG : G=q+1 := by dsimp [q]; omega
  have hq₀ : 0 < q := by dsimp [q]; omega
  have hpow : 2^(k+3)=8*G := by rw [Nat.pow_add]; simp [G, Nat.mul_comm]
  have hdeg : (signed s 0 (8*G-1)).natDegree=2 := by
    simpa only [matchingPolynomial, hpow] using hd
  obtain ⟨hm, hmcen⟩ := quadratic_label_mirror s (k+3) false (by omega) (fun i _ => hs i) hl
  rw [show 2^(k+3-3)=G by simp [G]] at hm hmcen
  have hDef := four_defects_at_most_of_quadratic_mirror s hs G false (by omega) hm hmcen hdeg
  have ht₂ := trace_sq_of_quadratic_mirror s hs G false (by omega) hm hmcen
  obtain ⟨hcen, hglobal, hedge, hbc⟩ := quadratic_reduced_reflection s G false (by omega) hm hmcen
  have hsizes : 4*G-1=4*q+3 ∧ 2*G-1=2*q+1 ∧ 2*G-2=2*q ∧ 4*G-2=4*q+2 ∧ 4*G-3=4*q+1 := by omega
  rcases hsizes with ⟨e₁, e₂, e₃, e₄, e₅⟩
  rw [e₁] at ht₂
  simp only [e₂, e₃, e₄, e₅, Bool.false_eq_true, Bool.false_xor,
    decide_eq_true_eq, ite_false, bit, Nat.cast_zero, zero_add] at hDef ht₂ hcen hglobal hedge hbc
  have hleftp : ∀ j < q, edgeProduct s (2*j)+edgeProduct s (2*j+1)=0 :=
    square_label_left_products_normalized s k hs hl hd hc
  have hpairs : ∀ j ≤ 2*q, j ≠ q → edgeProduct s (2*j)+edgeProduct s (2*j+1)=0 := by
    intro j hj hn
    by_cases h : j < q
    · exact hleftp j h
    · let t := 2*q-j
      have h₀ := hedge (2*t) (by dsimp [t]; omega)
      have h₁ := hedge (2*t+1) (by dsimp [t]; omega)
      rw [show 4*q+1-2*t=2*j+1 by dsimp [t]; omega] at h₀
      rw [show 4*q+1-(2*t+1)=2*j by dsimp [t]; omega] at h₁
      linarith [hleftp t (by dsimp [t]; omega)]
  obtain ⟨a, hraw⟩ := square_label_left_reflection_normalized s k hk hs hl hd hc
  have hraw' (e : ℕ) (he : e < 2*q) : s (4*q+1-e) = if a then -s e else s e := by
    have h := hraw e (by change e < 2*G-2; omega)
    change s (4*G-3-e) = _ at h
    rwa [show 4*G-3=4*q+1 by omega] at h
  obtain ⟨hleft, hleftc⟩ := square_left_diagonals s q hq hs a hraw' hleftp
  have hsym (i : ℕ) (hi : i < q) : diagonalWeight s (2*q-i)=0 ↔ diagonalWeight s i=0 := by
    rw [hleft i hi]
    cases a <;> simp
  have hcount := defectCount_left_reflect s q hsym
  let E := decimated (pathWeight s) (4*q+3)
  have hE : E.charpolyRev.natDegree=2 := by
    dsimp [E]
    rw [← signed_int_eq_charpolyRev s hs, natDegree_map_eq_of_injective Int.cast_injective,
      show 2*(4*q+3)+1=8*G-1 by omega]
    exact hdeg
  obtain ⟨z, v, hz, hv, hsum, hsquares⟩ := roots_of_degree_two E hE
  have zn := decimated_root_norm_lt_four _ (pathWeight_norm s) _ z hz
  have vn := decimated_root_norm_lt_four _ (pathWeight_norm s) _ v hv
  have hsquaresR : (z^2+v^2).re =
      8 * (defectCount s (2*q+1) : ℝ) + 4 * ((edgeProduct s (2*q) : ℤ) : ℝ) := by
    rw [hsquares]
    simpa [E, Complex.mul_re] using congrArg Complex.re ht₂
  have htrace := square_trace s hs q hq hcen hglobal a hleft
  intro j hj
  by_contra hne
  change j < G at hj
  have hi : 2*j < 2*q+1 := by omega
  have hnotc : 2*j ≠ q := by omega
  have hpos : 0 < defectCount s q := by
    unfold defectCount
    apply Finset.card_pos.mpr
    by_cases hj' : 2*j < q
    · exact ⟨2*j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj', hne⟩⟩
    · let i := 2*q-2*j
      have hi' : i < q := by dsimp [i]; omega
      have hr := hsym i hi'
      rw [show 2*q-i=2*j by dsimp [i]; omega] at hr
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', fun h => hne (hr.mpr h)⟩⟩
  cases a
  · have hc0 : diagonalWeight s q=0 := by
      unfold diagonalWeight
      rw [hleftc]
      simp
    rw [ite_eq_right (not_not.mpr hc0), add_zero] at hcount
    simp only [Bool.false_eq_true, ite_false] at htrace hleft hraw'
    let S := ∑ i ∈ Finset.range q, if i%2=1 then diagonalWeight s i else 0
    have hS : (2 : ℤ) ∣ S := by
      apply Finset.dvd_sum
      intro i _
      by_cases h : i%2=1
      · rw [ite_eq_left h]
        rcases diagonal_sign_cases s hs i with h | h | h <;> rw [h] <;> decide
      · rw [ite_eq_right h]
        exact dvd_zero _
    obtain ⟨t, ht⟩ := hS
    have hsum' : z+v = ((8*t : ℤ) : ℂ) := by
      rw [hsum, htrace, hc0]
      change ((2*0+4*S : ℤ) : ℂ) = _
      rw [ht]
      norm_num
      ring
    have hsmall := (norm_add_le z v).trans_lt (show ‖z‖+‖v‖ < 8 by linarith)
    rw [hsum', Complex.norm_intCast] at hsmall
    have ht0 : t=0 := by
      have h : |8*t| < (8:ℤ) := by exact_mod_cast hsmall
      have := abs_lt.mp h
      omega
    rw [ht0] at hsum'
    norm_num at hsum'
    have hvz : v = -z := eq_neg_of_add_eq_zero_right hsum'
    have hN : defectCount s (2*q+1)=2 ∨ defectCount s (2*q+1)=4 := by
      have := hDef.1
      omega
    have hre (B : ℝ) (hB : 0 ≤ B) (a : Bool)
        (hzB : (if a then -z.re else z.re) ≤ B) (hvB : (if a then -v.re else v.re) ≤ B) :
        (z^2+v^2).re ≤ 2*B^2 := by
      rw [hvz, Complex.neg_re] at hvB
      have hzr : |z.re| ≤ B := by
        apply abs_le.mpr
        cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hzB hvB
        · exact ⟨by linarith, hzB⟩
        · exact ⟨by linarith, by simpa using hvB⟩
      have hsq := mul_le_mul hzr hzr (abs_nonneg _) hB
      rw [← pow_two, sq_abs, ← pow_two] at hsq
      rw [hvz, neg_sq, Complex.add_re, pow_two, Complex.mul_re]
      nlinarith [sq_nonneg z.im]
    rcases hN with hN | hN
    · have hsupport := left_defect_pair s q (2*j) hq hleft hN hi (by omega) hne
      have hzero (i : ℕ) (hI : i < 4*q+3) (ho : i%2=1) : diagonalWeight s i=0 := by
        have hZ (l : ℕ) (hl : l < 2*q+1) (ho : l%2=1) : diagonalWeight s l=0 := by
          by_contra h
          rcases hsupport l hl h with h | h <;> omega
        by_cases h : i < 2*q+1
        · exact hZ i h ho
        · by_cases he : i=2*q+1
          · rwa [he]
          · let l := 4*q+2-i
            have hl' : l < 2*q+1 := by dsimp [l]; omega
            have hl'' : 4*q+2-l=i := by dsimp [l]; omega
            have hR := hglobal l hl'
            rw [hl'', hZ l hl' (by dsimp [l]; omega)] at hR
            simp at hR
            exact hR
      rcases product_sign_cases s hs (2*q) with hb | hb
      · have h := hre 3 (by norm_num) false
          (square_root_bound_two_positive s hs q hpairs (diagonal_sign_cases s hs) hzero z hz)
          (square_root_bound_two_positive s hs q hpairs (diagonal_sign_cases s hs) hzero v hv)
        rw [hsquaresR, hN, hb] at h
        norm_num at h
      · obtain ⟨a, ha⟩ := square_two_defects_one_sign s q (2*j) hq hcen hglobal hedge hb hbc hleft
          (square_left_edges s q hq₀ hraw') hi (by omega) hne hN
        have h := hre (29/12) (by norm_num) a
          (square_root_bound_two_negative s hs q hpairs hb (diagonal_sign_cases s hs) hzero a ha z hz)
          (square_root_bound_two_negative s hs q hpairs hb (diagonal_sign_cases s hs) hzero a ha v hv)
        rw [hsquaresR, hN, hb] at h
        norm_num at h
    · have hb := (hDef.2 hN).2
      have h := hre (7/2) (by norm_num) false
        (square_root_bound_four s hs q hpairs hb (diagonal_sign_cases s hs) z hz)
        (square_root_bound_four s hs q hpairs hb (diagonal_sign_cases s hs) v hv)
      rw [hsquaresR, hN, hb] at h
      norm_num at h
  · have hcz : diagonalWeight s q = 2 ∨ diagonalWeight s q = -2 := by
      unfold diagonalWeight
      rw [hleftc, ite_eq_left rfl]
      rcases hs (2*q) with h | h <;> norm_num [h]
    have hN : 3 ≤ defectCount s (2*q+1) := by
      rw [ite_eq_left (by rcases hcz with h | h <;> omega)] at hcount
      omega
    have hreal : (z+v).re=4 ∨ (z+v).re= -4 := by
      rw [hsum, htrace]
      rcases hcz with h | h <;> norm_num [h]
    have h := trace_sq_real_lt_of_re_sum_four z v zn vn hreal
    rw [hsquaresR] at h
    have hN' : (3:ℝ) ≤ (defectCount s (2*q+1) : ℝ) := by exact_mod_cast hN
    rcases product_sign_cases s hs (2*q) with hb | hb <;> rw [hb] at h <;> norm_num at h <;> linarith

theorem degree_two_odd_diagonals_zero (k : ℕ) (hk : 1 ≤ k) (a : Bool)
    (w : LabelWords (k+3) a true false) :
    ∀ j < 2^k, diagonalWeight (edgeSign w.1) (2*j)=0 := by
  cases a
  · let s := edgeSign w.1
    have hs : ∀ i, s i=1 ∨ s i=-1 := edgeSign_sign w.1
    rcases hs (halfSize (k+3)-2) with hp | hn
    · exact square_label_odd_normalized s k hk hs w.2.1 w.2.2 hp
    · have hs' (i : ℕ) : -s i=1 ∨ -s i=-1 := by
        rcases hs i with h | h <;> simp [h]
      have hd' := (matchingPolynomial_negate_degree s (k+3)).trans w.2.2
      have h := square_label_odd_normalized (fun i => -s i) k hk hs'
        (mod_four_label_negate w.2.1) hd' (by simp [hn])
      intro j hj
      have h' := h j hj
      unfold diagonalWeight at h' ⊢
      change -(-s (2*(2*j))) - -s (2*(2*j)+1) = 0 at h'
      change -s (2*(2*j)) - s (2*(2*j)+1) = 0
      linarith
  · intro j hj
    have h := pairCancellation_true_of_degree_two k hk w (2*j) (by rw [leftPairs_add_three]; omega)
    unfold diagonalWeight
    change edgeSign w.1 (2*(2*j)+1) = -edgeSign w.1 (2*(2*j)) at h
    rw [h, sub_self]

theorem card_degree_two_unconditional (K : ℕ) (hK : 4 ≤ K) :
    Nat.card {w : Fin (2^K-2) → Bool // (polynomial w).natDegree = 2} = 3*2^(K-1) :=
  card_degree_two_of_odd_diagonals_zero K hK (fun k hk w => degree_two_odd_diagonals_zero k hk false w)

end BlattnerOrdered

end
