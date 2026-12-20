/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicUniform
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicUniform
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Cubic Uniform for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicBaseTail
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicBaseTransfer
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicCoordinateRows
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerOrderedWords
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSmallBoundary

section

open Polynomial

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace BlattnerAffine.Cubic

private theorem advance_periodic_add (a b : Bool) (m n : ℕ) (v : Series8 × Series8)
    (h : m % 8 = 0) :
    advance (periodicSign a b) 0 (m + n) v =
      advance (periodicSign a b) 0 n (advance (periodicSign a b) 0 m v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, advance, advance, ih]
    have hs : periodicSign a b (0 + (m + n)) = periodicSign a b (0 + n) := by
      unfold periodicSign
      rw [← period_mod a b true (0 + (m + n) + 1), ← period_mod a b true (0+n+1)]
      rw [show (0 + (m + n) + 1) % 8 = (0 + n + 1) % 8 by omega]
    rw [hs]

private noncomputable def combine (x y : Series8) (v w : Series8 × Series8) : Series8 × Series8 :=
  (x*v.1 + y*w.1, x*v.2 + y*w.2)

private theorem advance_combine (s : ℕ → ℤ) (i n : ℕ) (x y : Series8) (v w : Series8 × Series8) :
    advance s i n (combine x y v w) =
      combine x y (advance s i n v) (advance s i n w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [advance, ih]
    apply Prod.ext
    · simp only [combine, advanceStep]
      ring
    · rfl

private def coeffStep (z : ℤ) (v : Dense.Coeffs × Dense.Coeffs) : Dense.Coeffs × Dense.Coeffs :=
  (Dense.add (Dense.mul [1, -1] v.1) (0 :: Dense.scale (z : R8) v.2), v.1)

private def coeffAdvance (a b : Bool) : ℕ → Dense.Coeffs × Dense.Coeffs →
    Dense.Coeffs × Dense.Coeffs
  | 0, v => v
  | n+1, v => coeffStep (periodicSign a b n) (coeffAdvance a b n v)

private theorem eval_coeffStep (z : ℤ) (v : Dense.Coeffs × Dense.Coeffs) :
    Prod.map Dense.eval Dense.eval (coeffStep z v) =
      advanceStep z (Prod.map Dense.eval Dense.eval v) := by
  apply Prod.ext
  · simp [Prod.map, coeffStep, advanceStep, Dense.eval_add, Dense.eval_mul, Dense.eval_scale,
      Dense.eval]
    ring
  · rfl

private theorem eval_coeffAdvance (a b : Bool) (n : ℕ) (v : Dense.Coeffs × Dense.Coeffs) :
    Prod.map Dense.eval Dense.eval (coeffAdvance a b n v) =
      advance (periodicSign a b) 0 n (Prod.map Dense.eval Dense.eval v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coeffAdvance, eval_coeffStep, ih, advance, Nat.zero_add]

attribute [local irreducible] advance coeffAdvance Dense.eval

private def charRemainder (a b : Bool) (v : Dense.Coeffs × Dense.Coeffs)
    (coordinate : (Dense.Coeffs × Dense.Coeffs) → Dense.Coeffs) : Dense.Coeffs :=
  Dense.sub (Dense.sub (coordinate (coeffAdvance a b 64 v))
    (Dense.mul (Dense.add [1] (Dense.xp 32)) (coordinate (coeffAdvance a b 32 v))))
    (Dense.mul (Dense.scale (-1) (Dense.xp 32)) (coordinate v))

private theorem char_basis (a b : Bool) (e : Bool) :
    advance (periodicSign a b) 0 64 (if e then (1,0) else (0,1)) =
      combine (1+t8^32) (-(t8^32))
        (advance (periodicSign a b) 0 32 (if e then (1,0) else (0,1)))
        (if e then (1,0) else (0,1)) := by
  let v : Dense.Coeffs × Dense.Coeffs := if e then ([1],[]) else ([],[1])
  have hv : Prod.map Dense.eval Dense.eval v = (if e then (1,0) else (0,1)) := by
    cases e <;> simp [v, Prod.map, Dense.eval]
  rw [← hv, ← eval_coeffAdvance, ← eval_coeffAdvance]
  apply Prod.ext
  · have h : (charRemainder a b v Prod.fst).all (· == 0) = true := by
      cases a <;> cases b <;> cases e <;> decide +kernel
    have hz := Dense.eval_eq_zero _ h
    simp only [charRemainder, Dense.eval_sub, Dense.eval_mul, Dense.eval_scale, Dense.eval_add,
      Dense.eval_xp, Dense.eval_one, map_neg, map_one, neg_one_mul] at hz
    simpa only [combine, Prod.map_fst, sub_eq_zero, sub_eq_iff_eq_add, zero_add, add_comm] using hz
  · have h : (charRemainder a b v Prod.snd).all (· == 0) = true := by
      cases a <;> cases b <;> cases e <;> decide +kernel
    have hz := Dense.eval_eq_zero _ h
    simp only [charRemainder, Dense.eval_sub, Dense.eval_mul, Dense.eval_scale, Dense.eval_add,
      Dense.eval_xp, Dense.eval_one, map_neg, map_one, neg_one_mul] at hz
    simpa only [combine, Prod.map_snd, sub_eq_zero, sub_eq_iff_eq_add, zero_add, add_comm] using hz

private theorem char_block (a b : Bool) (v : Series8 × Series8) :
    advance (periodicSign a b) 0 64 v =
      combine (1+t8^32) (-(t8^32)) (advance (periodicSign a b) 0 32 v) v := by
  have hv : combine v.1 v.2 (1,0) (0,1) = v := by simp [combine]
  conv_lhs => rw [← hv, advance_combine]
  conv_rhs => rw [← hv, advance_combine]
  have h₁ := char_basis a b true
  have h₂ := char_basis a b false
  simp only [ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
  rw [h₁, h₂]
  apply Prod.ext <;> simp only [combine] <;> ring

theorem cubic_block_recurrence : CubicBlockRecurrence := by
  intro a b n
  let s := periodicSign a b
  let v := advanceStep (centerSign a) (1,1)
  let w := advance s 0 (32*n) v
  have h0 : blockOutput a b n = (advance s 0 30 w).1 :=
    congrArg Prod.fst (advance_periodic_add a b (32*n) 30 v (by omega))
  have h1 : blockOutput a b (n+1) = (advance s 0 30 (advance s 0 32 w)).1 := by
    unfold blockOutput
    rw [show 32*(n+1) = 32*n+32 by omega,
      advance_periodic_add a b (32*n+32) 30 v (by omega),
      advance_periodic_add a b (32*n) 32 v (by omega)]
  have h2 : blockOutput a b (n+2) = (advance s 0 30 (advance s 0 64 w)).1 := by
    unfold blockOutput
    rw [show 32*(n+2) = 32*n+64 by omega,
      advance_periodic_add a b (32*n+64) 30 v (by omega),
      advance_periodic_add a b (32*n) 64 v (by omega)]
  rw [h0, h1, h2]
  change (advance (periodicSign a b) 0 30 (advance (periodicSign a b) 0 64 w)).1 = _
  rw [char_block, advance_combine]
  simp [combine, s, sub_eq_add_neg]

private def outputCoeffs (a b : Bool) (n : ℕ) : Dense.Coeffs :=
  (coeffAdvance a b (32*n+30) (coeffStep (centerSign a) ([1],[1]))).1

private theorem eval_outputCoeffs (a b : Bool) (n : ℕ) :
    Dense.eval (outputCoeffs a b n) = blockOutput a b n := by
  have h := congrArg Prod.fst (eval_coeffAdvance a b (32*n+30) (coeffStep (centerSign a) ([1],[1])))
  rw [eval_coeffStep] at h
  simp only [Prod.map, Dense.eval_one] at h
  exact h

theorem cubic_block_cutoff : CubicBlockCutoff := by
  intro a b
  rw [← eval_outputCoeffs, ← eval_outputCoeffs, ← Dense.eval_sub]
  apply Dense.eval_dvd
  cases a <;> cases b <;> decide +kernel

private def periodCoeffs (a b : Bool) : Dense.Coeffs :=
  List.ofFn (fun i : Fin 32 => lift4 (ind (i.val % 16 ∈ baseSupport a b)))

private theorem eval_periodCoeffs (a b : Bool) :
    Dense.eval (periodCoeffs a b) = (1 - t8^32) * periodicBase a b := by
  ext (u : ℕ)
  rw [Dense.eval_coeff]
  simp only [periodCoeffs, List.getElem?_ofFn, sub_mul, one_mul, map_sub,
    PowerSeries.coeff_X_pow_mul', periodicBase, PowerSeries.coeff_mk]
  by_cases hu : u < 32
  · simp [hu, show ¬ 32 ≤ u by omega]
  · have hmod : (u - 32) % 16 = u % 16 := by omega
    simp [hu, show 32 ≤ u by omega, hmod]

private def pCoeffs : Dense.Coeffs := [1,-1]

private theorem eval_pCoeffs : Dense.eval pCoeffs = p8 := by
  simp [pCoeffs, Dense.eval, sub_eq_add_neg]

private def labelCoeffs (a b : Bool) : Dense.Coeffs :=
  Dense.add (Dense.pow pCoeffs 6)
    (Dense.add (Dense.scale (if a then 2 else 0) (Dense.mul (Dense.xp 1) (Dense.pow pCoeffs 4)))
      (Dense.add (Dense.scale (if b then 2 else 0) (Dense.mul (Dense.xp 2) (Dense.pow pCoeffs 2)))
        (Dense.scale 2 (Dense.xp 3))))

private theorem eval_labelCoeffs (a b : Bool) :
    Dense.eval (labelCoeffs a b) = p8^6 * subst8 (labelPolynomial a b true) := by
  have hC (z : ℤ) : subst8 (C z) = PowerSeries.C (z : R8) := Polynomial.eval₂_C _ _
  have hX : subst8 X = psi8 := Polynomial.eval₂_X _ _
  have h2 : (p8 * inv8)^2 = 1 := by rw [p8_mul_inv8, one_pow]
  have h4 : (p8 * inv8)^4 = 1 := by rw [p8_mul_inv8, one_pow]
  have h6 : (p8 * inv8)^6 = 1 := by rw [p8_mul_inv8, one_pow]
  have hbit (d : Bool) :
      PowerSeries.C (if d then 2 else 0 : R8) = 2 * PowerSeries.C ((bit d : ℤ) : R8) := by
    cases d <;> simp [bit, map_ofNat]
  simp only [labelCoeffs, Dense.eval_add, Dense.eval_scale, Dense.eval_mul,
    Dense.eval_xp, Dense.eval_pow, eval_pCoeffs, hbit, map_ofNat]
  have htrue : PowerSeries.C ((bit true : ℤ) : R8) = 1 := by simp [bit]
  simp only [labelPolynomial, map_add, map_mul, map_one, map_ofNat, map_pow, hC, hX, htrue, one_mul]
  linear_combination
    -2 * PowerSeries.C ((bit a : ℤ) : R8) * t8 * p8^4 * h2 -
    2 * PowerSeries.C ((bit b : ℤ) : R8) * t8^2 * p8^2 * h4 - 2 * t8^3 * h6

private def readoutRemainder (a b : Bool) : Dense.Coeffs :=
  Dense.sub
    (Dense.mul (Dense.pow pCoeffs 7)
      (Dense.sub (outputCoeffs a b 1) (Dense.mul (Dense.xp 32) (outputCoeffs a b 0))))
    (Dense.mul [1,1]
      (Dense.add (Dense.mul (Dense.sub [1] (Dense.xp 32)) (labelCoeffs a b))
        (Dense.mul (Dense.pow pCoeffs 6) (periodCoeffs a b))))

theorem cubic_block_readout : CubicBlockReadout := by
  intro a b
  have h : (readoutRemainder a b).all (· == 0) = true := by
    cases a <;> cases b <;> decide +kernel
  have hz := Dense.eval_eq_zero _ h
  simp only [readoutRemainder, Dense.eval_sub, Dense.eval_mul, Dense.eval_pow, eval_pCoeffs,
    Dense.eval_xp, eval_outputCoeffs, Dense.eval_add, Dense.eval_one,
    eval_labelCoeffs, eval_periodCoeffs] at hz
  have he : Dense.eval [1,1] = 1 + t8 := by simp [Dense.eval]
  rw [he] at hz
  have hp : IsUnit p8 := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp
  apply (hp.pow 6).mul_left_cancel
  unfold baseTarget
  linear_combination hz

theorem cubic_base_transfer8 : CubicBaseTransfer8 :=
  cubic_transfer8_of_normalized_base
    (cubic_normalized_base_of_periodic_tail
      (cubic_periodic_tail_of_blocks cubic_block_recurrence cubic_block_cutoff cubic_block_readout))

end BlattnerAffine.Cubic

end

section

open Polynomial

namespace BlattnerAffine

theorem cubic_label_exclusion (s : ℕ → ℤ) (K : ℕ) (a b : Bool) (hK : 6 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K a b true) :
    3 < (matchingPolynomial s K).natDegree :=
  cubic_label_exclusion_of_six_le
    (Cubic.cubic_base_row_of_transfer8 Cubic.cubic_base_transfer8) s K a b hK hs hl

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine

private theorem matching_eq_signed_word (s : ℕ → ℤ) (n : ℕ)
    (hs : ∀ e < n, s e = 1 ∨ s e = -1) :
    let w : BlattnerFoldCount.Word n := fun e => decide (s e = 1)
    BlattnerFoldCount.matching w = signed s 0 (n + 1) := by
  dsimp only [BlattnerFoldCount.matching]
  apply signed_congr_edges
  intro e he
  have he' : e < n := by omega
  rcases hs e he' with h | h <;> simp [BlattnerFoldCount.edgeSign, BlattnerFoldCount.sign, he', h]

private theorem constant_label_symmetry (s : ℕ → ℤ) (K : ℕ) (a : Bool)
    (hK : 2 ≤ K) (hs : EdgeSigns s K) (hl : ModFourLabel s K a false false) :
    let m := halfSize K - 2
    (∀ i < m, s (m + 2 + (m - 1 - i)) = if a then -s i else s i) ∧
      s (m + 1) = if a then s m else -s m := by
  let m := halfSize K - 2
  have hsize := dyadicSize K (by omega)
  have hmin : 2 ≤ halfSize K :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ K - 1)
  have h := correctedMismatch_eq_defectBit_of_mod_four_label s K a false false (by omega) hs hl
  change (∀ i < m, s (m + 2 + (m - 1 - i)) = if a then -s i else s i) ∧
    s (m + 1) = if a then s m else -s m
  constructor
  · intro i hi
    have H := h i (by omega)
    rw [correctedMismatch, defectBit,
      show 2 ^ K - 3 - i = m + 2 + (m - 1 - i) by omega,
      ite_eq_right (by omega : i + 1 ≠ halfSize K - 1)] at H
    have hleft := hs i (by omega)
    have hright := hs (m + 2 + (m - 1 - i)) (by omega)
    cases a <;> rcases hleft with hl' | hl' <;> rcases hright with hr' | hr' <;>
      simp [bit, hl', hr'] at H ⊢
  · have H := h m (by omega)
    rw [correctedMismatch, defectBit, show 2 ^ K - 3 - m = m + 1 by omega,
      ite_eq_left (by omega : m + 1 = halfSize K - 1)] at H
    have hleft := hs m (by omega)
    have hright := hs (m + 1) (by omega)
    cases a <;> rcases hleft with hl' | hl' <;> rcases hright with hr' | hr' <;>
      simp [bit, hl', hr'] at H ⊢

private theorem word_eq_fold (s : ℕ → ℤ) (m : ℕ) (a : Bool)
    (hs : ∀ e < 2 * m + 2, s e = 1 ∨ s e = -1)
    (hm : ∀ i < m, s (m + 2 + (m - 1 - i)) = if a then -s i else s i)
    (hc : s (m + 1) = if a then s m else -s m) :
    (fun e : Fin (2 * m + 2) => decide (s e = 1)) =
      BlattnerFoldCount.fold a (fun e : Fin m => decide (s e = 1)) (decide (s m = 1)) := by
  funext e
  unfold BlattnerFoldCount.fold
  have flip (x : ℤ) (hx : x = 1 ∨ x = -1) :
      decide (-x = 1) = !(decide (x = 1)) := by rcases hx with rfl | rfl <;> decide
  split
  · rfl
  split
  · rename_i he
    rw [he]
  split
  · rename_i he
    rw [he, hc]
    cases a <;> simp [flip, hs m (by omega)]
  · rename_i hl h₀ h₁
    let i := 2 * m + 1 - e.val
    have hi : i < m := by dsimp [i]; omega
    change decide (s e.val = 1) = if a then !decide (s i = 1) else decide (s i = 1)
    have hr : s e.val = if a then -s i else s i := (congrArg s
      (show e.val = m + 2 + (m - 1 - i) by dsimp [i]; omega)).trans (hm i hi)
    rw [hr]
    cases a
    · rfl
    · exact flip (s i) (hs i (by omega))

private theorem nilpotentFamily_of_matching_eq_one (k : ℕ) (w : BlattnerFoldCount.Word
    (BlattnerFoldCount.edges k)) (hw : BlattnerFoldCount.matching w = 1) :
    w ∈ BlattnerFoldCount.nilpotentFamily k := by
  induction k with
  | zero => trivial
  | succ k ih =>
      let m := BlattnerFoldCount.edges k
      let s := BlattnerFoldCount.edgeSign w
      have hsize := BlattnerFoldCount.edges_add_two (k + 1)
      have hsize' : 2 ^ (k + 2) - 2 = 2 * m + 2 := by
        rw [← hsize, BlattnerFoldCount.edges]
        dsimp [m]
        omega
      have hhalf : halfSize (k + 2) - 2 = m := by
        have := BlattnerFoldCount.edges_add_two k
        unfold halfSize
        rw [show k + 2 - 1 = k + 1 by omega]
        dsimp [m]
        omega
      have hs : EdgeSigns s (k + 2) := by
        intro e he
        rw [hsize'] at he
        have hbound : e < BlattnerFoldCount.edges (k + 1) := he
        simp only [s, BlattnerFoldCount.edgeSign, dite_eq_left hbound]
        cases w ⟨e, hbound⟩ <;> decide
      have hD : matchingPolynomial s (k + 2) = 1 := by
        unfold matchingPolynomial
        rw [show 2 ^ (k + 2) - 1 = BlattnerFoldCount.edges (k + 1) + 1 by
          rw [BlattnerFoldCount.edges]; omega]
        exact hw
      have hlabel : ModFourLabel s (k + 2) false false false := by
        simp [ModFourLabel, hD, labelPolynomial, bit]
      have H := constant_label_symmetry s (k + 2) false (by omega) hs hlabel
      dsimp only at H
      rw [hhalf] at H
      have wf := word_eq_fold s m false (fun e he => hs e (by omega)) H.1 H.2
      have hsrepr : (fun e : Fin (2 * m + 2) => decide (s e = 1)) = w := by
        funext e
        have he : e.val < BlattnerFoldCount.edges (k + 1) := e.isLt
        simp only [s, BlattnerFoldCount.edgeSign, dite_eq_left he]
        change decide (BlattnerFoldCount.sign (w e) = 1) = w e
        cases w e <;> decide
      let u : BlattnerFoldCount.Word m := fun e => decide (s e = 1)
      have heq : w = BlattnerFoldCount.fold false u (decide (s m = 1)) := hsrepr.symm.trans wf
      have heqMatch := congrArg (BlattnerFoldCount.matching (n := 2 * m + 2)) heq
      rw [BlattnerFoldCount.matching_fold] at heqMatch
      have hw' : BlattnerFoldCount.matching u ^ 2 = 1 := heqMatch.symm.trans hw
      have hu : BlattnerFoldCount.matching u = 1 := by
        have hdeg := congrArg Polynomial.natDegree hw'
        rw [natDegree_pow, natDegree_one] at hdeg
        rw [eq_C_of_natDegree_eq_zero (by omega : (BlattnerFoldCount.matching u).natDegree = 0)]
        simp [BlattnerFoldCount.matching]
      exact ⟨_, u, ih u hu, heq.symm⟩

private theorem constant_antilabel_degree_le_two (s : ℕ → ℤ) (K : ℕ) (hK : 4 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K true false false)
    (hd : (matchingPolynomial s K).natDegree ≤ 3) :
    (matchingPolynomial s K).natDegree ≤ 2 := by
  let m := halfSize K - 2
  let P := signed s 0 (m + 1)
  let Q := signed s 0 m
  have hsize := dyadicSize K (by omega)
  have hmin : 8 ≤ halfSize K :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ K - 1)
  have hm : 2 ^ K - 1 = m + 2 + (m + 1) := by dsimp [m]; omega
  obtain ⟨hrefl, hcenter⟩ := constant_label_symmetry s K true (by omega) hs hl
  have hr (i : ℕ) (hi : i < m) : -s (0+i) = s (0+m+2+(m-1-i)) :=
    by simpa only [Nat.zero_add, ite_true] using (hrefl i hi).symm
  have hc : s (0 + m + 1) = s (0 + m) := by
    simpa only [Nat.zero_add, ite_true] using hcenter
  have hanti : matchingPolynomial s K = P * P.comp (-X) +
    C (s m) * X * (Q * P.comp (-X) + P * Q.comp (-X)) := by
    rw [matchingPolynomial, hm]
    simpa only [Nat.zero_add] using signed_antifold s 0 m hr hc
  have hP0 : P.coeff 0 = 1 := signed_coeff_zero _ _ _
  have hP : P ≠ 0 := by intro hp; simp [hp] at hP0
  have hPc : P.comp (-X) ≠ 0 := by
    intro hp
    have hh := congrArg (fun f : ℤ[X] => f.comp (-X)) hp
    apply hP
    simpa [comp_assoc, neg_comp] using hh
  have hpdeg : (P * P.comp (-X)).natDegree = 2 * P.natDegree := by
    rw [natDegree_mul hP hPc, natDegree_comp]
    simp
    omega
  have hPsmall : P.natDegree ≤ 1 := by
    by_contra! hp
    have heven :
        (matchingPolynomial s K).coeff (2 * P.natDegree) =
          (P * P.comp (-X)).coeff (2 * P.natDegree) := by
      rw [matchingPolynomial, hm]
      exact signed_antifold_coeff_even s 0 m P.natDegree hr hc
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (matchingPolynomial s K).natDegree <
      2 * P.natDegree), ← hpdeg, coeff_natDegree] at heven
    exact (leadingCoeff_ne_zero.mpr (mul_ne_zero hP hPc)) heven.symm
  by_cases hflat : P.natDegree = 0
  · have hconst : P = 1 := by rw [eq_C_of_natDegree_eq_zero hflat, hP0, map_one]
    let k := K - 2
    have hk : k + 2 = K := by dsimp [k]; omega
    have he : BlattnerFoldCount.edges k = m := by
      have he := BlattnerFoldCount.edges_add_two k
      have hp : k + 1 = K - 1 := by omega
      rw [hp] at he
      dsimp [m, halfSize]
      omega
    let u : BlattnerFoldCount.Word (BlattnerFoldCount.edges k) := fun i => decide (s i = 1)
    have hu : BlattnerFoldCount.matching u = 1 := by
      subst m
      unfold u
      rw [matching_eq_signed_word _ _ (fun e h => hs e (by omega)), he]
      exact hconst
    have hfamily := nilpotentFamily_of_matching_eq_one k u hu
    let w := BlattnerFoldCount.fold true u (decide (s m = 1))
    have hw : w ∈ BlattnerFoldCount.antiFoldFamily k (decide (s m = 1)) := ⟨u, hfamily, rfl⟩
    have hpol := BlattnerFoldCount.matching_antiFoldFamily k (decide (s m = 1)) hw
    have hword := word_eq_fold s m true (fun e h => hs e (by omega)) hrefl hcenter
    have hmatch : BlattnerFoldCount.matching w = matchingPolynomial s K := by
      calc
        BlattnerFoldCount.matching w = signed s 0 (2 * BlattnerFoldCount.edges k + 2 + 1) := by
          have hfold (n : ℕ) (hn : n = m) :
              BlattnerFoldCount.matching (BlattnerFoldCount.fold true
                (fun e : Fin n => decide (s e = 1)) (decide (s m = 1))) =
                signed s 0 (2 * n + 2 + 1) := by
            cases hn
            rw [← hword, matching_eq_signed_word _ _ (fun e h => hs e (by omega))]
          exact hfold _ he
        _ = matchingPolynomial s K := by
          rw [he, matchingPolynomial, hm]
          congr 1
          omega
    have hpol' := hmatch.symm.trans hpol
    rw [hpol']
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_add, coeff_one, coeff_C_mul, coeff_X]
    simp [show n ≠ 0 by omega, show 1 ≠ n by omega]
  · let β := P.coeff 1
    have hpβ : P = 1 + C β * X := by
      calc
        P = C (P.coeff 1) * X + C (P.coeff 0) := eq_X_add_C_of_natDegree_le_one hPsmall
        _ = _ := by simp [β, hP0, add_comm]
    have hβ : β ≠ 0 := by
      intro h
      apply hflat
      simp [hpβ, h]
    obtain ⟨d, hdodd, hmd, hdmin⟩ : ∃ d, d % 2 = 1 ∧ m = 2 * d ∧ 3 ≤ d := by
      have h4 : halfSize K = 4 * 2 ^ (K - 3) := by
        unfold halfSize
        rw [show K - 1 = 2 + (K - 3) by omega, pow_add]
        rfl
      refine ⟨halfSize K / 2 - 1, ?_, ?_, ?_⟩
      · rw [h4]
        omega
      · dsimp [m]
        rw [h4]
        omega
      · omega
    have hdl : 3 < d + 2 := by omega
    have hQd : Q.coeff d ≠ 0 := by
      rw [show Q = signed s 0 (2 * d) by rw [← hmd], signed_coeff_perfect]
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rcases hs (2 * i) (by omega) with hz | hz <;> simp [hz]
    have hQabove : Q.coeff (d + 1) = 0 := signed_coeff_above _ _ _ _ (by omega)
    have hQcomp (n : ℕ) : (Q.comp (-X)).coeff n = (-1 : ℤ) ^ n * Q.coeff n := by
      rw [show Q = signed s 0 m by rfl, signed_comp_neg_X]
      exact signed_coeff_negate s m n
    have hneg : (-1 : ℤ)^d = -1 := by
      rw [show d = 2 * (d / 2) + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hform : matchingPolynomial s K = (1 - (C β * X)^2) +
      C (s m) * X * (Q + Q.comp (-X) + C β * (X * Q.comp (-X) - X * Q)) := by
      rw [hanti, hpβ, add_comp, mul_comp, one_comp, C_comp, X_comp]
      ring
    have hlow : (1 - (C β * X)^2 : ℤ[X]).coeff (d+2) = 0 := by
      rw [mul_pow, ← map_pow, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow]
      simp [show d ≠ 0 by omega]
    have hzero : (matchingPolynomial s K).coeff (d+2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hform, coeff_add, hlow, zero_add, mul_assoc, coeff_C_mul,
      show d+2 = (d+1)+1 by omega, coeff_X_mul, coeff_add, coeff_add, coeff_C_mul,
      coeff_sub, coeff_X_mul, coeff_X_mul, hQcomp (d+1), hQcomp d, hQabove, hneg] at hzero
    have hsign : s m ≠ 0 := by rcases hs m (by omega) with h | h <;> simp [h]
    have hnonzero : s m * (β * (-2 * Q.coeff d)) ≠ 0 :=
      mul_ne_zero hsign (mul_ne_zero hβ (mul_ne_zero (by decide) hQd))
    exact False.elim (hnonzero (by linear_combination hzero))

/-- Both constant mismatch labels exclude degree three over the integers. -/
theorem constant_label_degree_le_two (s : ℕ → ℤ) (K : ℕ) (a : Bool) (hK : 4 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K a false false)
    (hd : (matchingPolynomial s K).natDegree ≤ 3) :
    (matchingPolynomial s K).natDegree ≤ 2 := by
  cases a
  · let m := halfSize K - 2
    have hsize := dyadicSize K (by omega)
    have hmin : 2 ≤ halfSize K :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ K - 1)
    have hm : 2 ^ K - 1 = m + 2 + (m + 1) := by dsimp [m]; omega
    obtain ⟨hrefl, hcenter⟩ := constant_label_symmetry s K false (by omega) hs hl
    have hD : matchingPolynomial s K = signed s 0 (m + 1) ^ 2 := by
      rw [matchingPolynomial, hm]
      apply signed_fold_square
      · intro i hi
        simpa only [Nat.zero_add, Bool.false_eq_true, ite_false] using (hrefl i hi).symm
      · simp only [Nat.zero_add]
        rw [show s (m+1) = -s m from hcenter, add_neg_cancel]
    rw [hD, natDegree_pow] at hd ⊢
    omega
  · exact constant_antilabel_degree_le_two s K hK hs hl hd

end BlattnerAffine

end

section

open Polynomial

namespace BlattnerAffine

/-- Any remaining degree-three word belongs to a quadratic residue class.
The cubic coefficient in these two classes is divisible by four. -/
theorem quadratic_label_of_degree_three (s : ℕ → ℤ) (K : ℕ) (hK : 4 ≤ K)
    (hs : EdgeSigns s K) (hd : (matchingPolynomial s K).natDegree = 3) :
    6 ≤ K ∧ ∃ a : Bool, ModFourLabel s K a true false ∧
      (4 : ℤ) ∣ (matchingPolynomial s K).coeff 3 := by
  have hd' : (matchingPolynomial s K).natDegree ≤ 3 := hd.le
  have hlarge : 6 ≤ K := by
    by_contra! h
    have hsmall : K = 4 ∨ K = 5 := by omega
    have ht := degree_le_two_at_four_or_five s K hsmall hs hd'
    omega
  obtain ⟨a, b, c, hl, _⟩ := eight_residue_partition s K hK hs hd'
  cases c
  · cases b
    · have ht := constant_label_degree_le_two s K a hK hs hl hd'
      omega
    · refine ⟨hlarge, a, hl, ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      have hc := congrArg (fun P : (ZMod 4)[X] => P.coeff 3) hl
      rw [coeff_map, coeff_map] at hc
      have hz : (labelPolynomial a true false).coeff 3 = 0 := by
        have h : labelPolynomial a true false = 1 + C (2 : ℤ) * (C (bit a : ℤ) * X + X^2) := by
          simp only [labelPolynomial, bit, Bool.false_eq_true, ite_true, ite_false,
            Nat.cast_one, Nat.cast_zero, map_one, map_zero, one_mul, zero_mul, add_zero]
          rfl
        rw [h, coeff_add, coeff_C_mul, coeff_add, coeff_C_mul, coeff_X_pow]
        simp [coeff_one, coeff_X]
      rw [hz, map_zero] at hc
      exact hc
  · have ht := cubic_label_exclusion s K a b hlarge hs hl
    omega

end BlattnerAffine

end
