/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerOrderedFold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerOrderedFold
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Ordered Fold for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSmallBoundary
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicCoordinateRows
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerOrderedWords
import Mathlib.Data.Nat.Choose.Lucas

section

open Polynomial BlattnerContinuants BlattnerAffine

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

namespace BlattnerFoldCount

theorem edges_eq_pow_sub (k : ℕ) : edges k = 2 ^ (k + 1) - 2 := by
  have hp : 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ k + 1 by omega)
  have h := edges_add_two k
  omega

@[simp] theorem edgeSign_sign {n : ℕ} (w : Word n) (e : ℕ) :
    edgeSign w e = 1 ∨ edgeSign w e = -1 := by
  unfold edgeSign
  split
  · rename_i h
    cases w ⟨e, h⟩ <;> simp [sign]
  · exact Or.inl rfl

theorem matching_eq_matchingPolynomial (k : ℕ) (w : Word (edges k)) :
    matching w = matchingPolynomial (edgeSign w) (k + 1) := by
  unfold matching matchingPolynomial
  have he := edges_eq_pow_sub k
  have hp : 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ k + 1 by omega)
  rw [show edges k + 1 = 2 ^ (k + 1) - 1 by omega]

set_option backward.isDefEq.respectTransparency false in
theorem fold_of_label (k : ℕ) (w : Word (edges (k + 1))) (a : Bool)
    (hl : ModFourLabel (edgeSign w) (k + 2) a false false) :
    fold a (leftWord w) (connector w) = w := by
  let n := edges k
  have hn : halfSize (k + 2) = n + 2 := by
    simpa [halfSize, n, show k + 2 - 1 = k + 1 by omega] using (edges_add_two k).symm
  have hpow := dyadicSize (k + 2) (by omega)
  have hrelation (i : ℕ) (hi : i < n + 1) :
      edgeSign w (2 * n + 1 - i) =
        (if a ^^ decide (i = n) then -edgeSign w i else edgeSign w i) := by
    have H := correctedMismatch_eq_defectBit_of_mod_four_label (edgeSign w) (k + 2)
      a false false (by omega) (fun e _ => edgeSign_sign w e) hl i (by omega)
    unfold correctedMismatch at H
    rw [show 2 ^ (k + 2) - 3 - i = 2 * n + 1 - i by omega, hn] at H
    simp only [show n + 2 - 1 = n + 1 by omega, Nat.add_right_cancel_iff] at H
    rcases edgeSign_sign w i with h₁ | h₁ <;>
      rcases edgeSign_sign w (2 * n + 1 - i) with h₂ | h₂ <;>
      cases a <;> by_cases hc : i = n <;>
      simp_all [defectBit, bit]
  funext i
  apply sign_injective
  have hi : i.val < 2 * n + 2 := i.isLt
  have he : edges (k + 1) = 2 * n + 2 := rfl
  by_cases h₁ : i.val < n
  · have h : i.val < edges k := h₁
    simp [fold, leftWord, h]
  by_cases h₂ : i.val = n
  · have heq : i = ⟨edges k, by omega⟩ := Fin.ext h₂
    simp [fold, connector, h₁, h₂, heq]
  have hw : edgeSign w i.val = sign (w i) := by
    unfold edgeSign
    rw [dite_eq_left (show i.val < edges (k+1) by omega)]
    rfl
  by_cases h₃ : i.val = n + 1
  · have h := hrelation n (by omega)
    rw [show 2 * n + 1 - n = i.val by omega, hw] at h
    have hconn : edgeSign w n = sign (connector w) := by
      unfold edgeSign connector
      rw [dite_eq_left (show n < edges (k+1) by omega)]
    rw [hconn] at h
    dsimp only [n] at h₁ h₂ h₃
    cases a <;> simpa [fold, h₁, h₂, h₃, sign_not] using h.symm
  · let j := 2 * n + 1 - i.val
    have hj : j < n := by dsimp [j]; omega
    have h := hrelation j (by omega)
    have hrefl : 2 * n + 1 - j = i.val := by dsimp [j]; omega
    rw [hrefl, hw] at h
    have hj' : j < edges (k+1) := by omega
    rw [edgeSign, dite_eq_left hj'] at h
    dsimp only [n] at h₁ h₂ h₃
    cases a <;> simpa [fold, leftWord, h₁, h₂, h₃, j, n, show j ≠ n by omega] using h.symm

theorem label_form (a b c : Bool) :
    (labelPolynomial a b c).map (Int.castRingHom (ZMod 4)) =
      1 + C (2 * (bit a : ZMod 4)) * X + C (2 * (bit b : ZMod 4)) * X^2 +
      C (2 * (bit c : ZMod 4)) * X^3 := by
  have htwo : (2 : (ZMod 4)[X]) = C 2 := (C_ofNat 2).symm
  simp only [labelPolynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_C, map_X, map_natCast, Polynomial.map_natCast]
  simp only [← C_eq_natCast]
  rw [htwo, mul_add, mul_add]
  simp only [Polynomial.C_mul]
  ring

private theorem label_false_false (k : ℕ) (w : Word (edges k))
    (h : (matching w).natDegree ≤ 1) :
    ∃ a : Bool, ModFourLabel (edgeSign w) (k + 1) a false false := by
  obtain ⟨a, b, c, hl⟩ := exists_mod_four_label (edgeSign w) (k + 1)
    (fun e _ => edgeSign_sign w e) (by rw [← matching_eq_matchingPolynomial]; omega)
  have hl' := hl
  unfold ModFourLabel at hl'
  rw [← matching_eq_matchingPolynomial, label_form] at hl'
  have h₂ := congrArg (fun p : (ZMod 4)[X] => p.coeff 2) hl'
  have h₃ := congrArg (fun p : (ZMod 4)[X] => p.coeff 3) hl'
  have hz₂ := coeff_eq_zero_of_natDegree_lt (p := matching w) (n := 2) (by omega)
  have hz₃ := coeff_eq_zero_of_natDegree_lt (p := matching w) (n := 3) (by omega)
  change ((matching w).map _).coeff 2 = _ at h₂
  change ((matching w).map _).coeff 3 = _ at h₃
  rw [coeff_map, hz₂, map_zero] at h₂
  rw [coeff_map, hz₃, map_zero] at h₃
  simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow] at h₂ h₃
  have hb : b = false := by
    cases b
    · rfl
    · exfalso
      exact (by decide : (0 : ZMod 4) ≠ 2) (by simpa [bit] using h₂)
  have hc : c = false := by
    cases c
    · rfl
    · exfalso
      exact (by decide : (0 : ZMod 4) ≠ 2) (by simpa [bit] using h₃)
  subst b
  subst c
  exact ⟨a, hl⟩

private theorem signed_prefix_antifold {n : ℕ} (u : Word n) (b : Bool) (m : ℕ)
    (hm : m ≤ n+1) : signed (edgeSign (fold true u b)) 0 m = signed (edgeSign u) 0 m := by
  ext d
  rw [signed_coeff_eq_sum_matchings, signed_coeff_eq_sum_matchings]
  exact Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun i hi => by
    have he := ((mem_matchings _ _ _).mp hM).2.1 i hi
    simp [edgeSign, fold, show i < n by omega, show i < 2*n+2 by omega]

private theorem anti_rel {n : ℕ} (u : Word n) (b : Bool) :
    (∀ i < n, -edgeSign (fold true u b) (0+i) =
      edgeSign (fold true u b) (0+n+2+(n-1-i))) ∧
    edgeSign (fold true u b) (0+n+1) = edgeSign (fold true u b) (0+n) := by
  constructor
  · intro i hi
    have he : n+2+(n-1-i) < 2*n+2 := by omega
    simp [edgeSign, fold, hi, he, show i < 2*n+2 by omega,
      show ¬ n+2+(n-1-i)<n by omega, show n+2+(n-1-i) ≠ n by omega,
      show n+2+(n-1-i) ≠ n+1 by omega, show 2*n+1-(n+2+(n-1-i)) = i by omega]
  · simp [edgeSign, fold, show n < 2*n+2 by omega, show n+1 < 2*n+2 by omega]

private theorem matching_antifold_even {n : ℕ} (u : Word n) (b : Bool) (j : ℕ) :
    (matching (fold true u b)).coeff (2*j) =
      (matching u * (matching u).comp (-X)).coeff (2*j) := by
  obtain ⟨hr, hc⟩ := anti_rel u b
  have hv := signed_antifold_coeff_even (edgeSign (fold true u b)) 0 n j hr hc
  rw [signed_prefix_antifold u b (n+1) le_rfl,
    show n+2+(n+1)=2*n+2+1 by omega] at hv
  exact hv

private theorem matching_ne_zero {n : ℕ} (u : Word n) : matching u ≠ 0 := by
  intro hu
  have h := congrArg (fun p : ℤ[X] => p.coeff 0) hu
  simp [matching] at h

theorem antifold_degree_bound {n : ℕ} (u : Word n) (b : Bool) :
    2 * (matching u).natDegree ≤ (matching (fold true u b)).natDegree := by
  let P := matching u
  let Q := P * P.comp (-X)
  have hneg : ((-X : ℤ[X])).natDegree = 1 := by simp
  have hcD : (P.comp (-X)).natDegree = P.natDegree := by rw [natDegree_comp, hneg, mul_one]
  have hc₀ : P.comp (-X) ≠ 0 := by
    intro hc
    have hh := congrArg (fun p : ℤ[X] => p.eval 0) hc
    simp [eval_comp, ← coeff_zero_eq_eval_zero, P, matching] at hh
  have hQ : Q.natDegree = 2 * P.natDegree := by
    dsimp only [Q]
    rw [natDegree_mul (matching_ne_zero u) hc₀, hcD]
    change P.natDegree + P.natDegree = 2 * P.natDegree
    omega
  have hv := matching_antifold_even u b P.natDegree
  change _ = Q.coeff (2 * P.natDegree) at hv
  by_contra! hbad
  rw [coeff_eq_zero_of_natDegree_lt hbad, ← hQ, coeff_natDegree] at hv
  exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (matching_ne_zero u) hc₀)) hv.symm

theorem nilpotentFamily_iff_matching_eq_one (k : ℕ) (w : Word (edges k)) :
    w ∈ nilpotentFamily k ↔ matching w = 1 := by
  refine ⟨matching_nilpotentFamily k, ?_⟩
  induction k with
  | zero => exact fun _ => trivial
  | succ k ih =>
    intro hw
    have hl : ModFourLabel (edgeSign w) (k + 2) false false false := by
      unfold ModFourLabel
      rw [← matching_eq_matchingPolynomial, hw]
      simp [labelPolynomial, bit]
    have hf := fold_of_label k w false hl
    have hp : (matching (leftWord w)).natDegree = 0 := by
      have hh := congrArg (fun p : ℤ[X] => p.natDegree)
        ((matching_fold (leftWord w) (connector w)).symm.trans
          ((congrArg (fun v : Word (edges (k+1)) => matching v) hf).trans hw))
      simp only [natDegree_pow, natDegree_one] at hh
      omega
    have hu : matching (leftWord w) = 1 := by
      rw [eq_C_of_natDegree_le_zero (by omega : (matching (leftWord w)).natDegree ≤ 0)]
      simp [matching]
    exact ⟨connector w, leftWord w, ih _ hu, hf⟩

private theorem matching_eq_one_of_natDegree_zero {n : ℕ} (w : Word n)
    (hd : (matching w).natDegree = 0) : matching w = 1 := by
  rw [eq_C_of_natDegree_le_zero hd.le]
  simp [matching]

theorem degreeOneClassification (k : ℕ) : DegreeOneClassification k := by
  intro w hd
  obtain ⟨a, hl⟩ := label_false_false (k+1) w (by omega)
  have hf := fold_of_label k w a hl
  let u := leftWord w
  let b := connector w
  have hd' : (@matching (2*edges k+2) (fold a u b)).natDegree = 1 :=
    (congrArg (fun v : Word (edges (k+1)) => (matching v).natDegree) hf).trans hd
  cases a
  · rw [matching_fold, natDegree_pow] at hd'
    omega
  · have hu := antifold_degree_bound u b
    rw [hd'] at hu
    have hnil := (nilpotentFamily_iff_matching_eq_one k u).2
      (matching_eq_one_of_natDegree_zero u (by omega))
    exact ⟨b, u, hnil, hf⟩

theorem card_matchingPolynomial_zero_residue_degree_two (k : ℕ) :
    Nat.card {w : Word (edges (k+2)) // ModFourLabel (edgeSign w) (k+3) false false false ∧
      (matchingPolynomial (edgeSign w) (k+3)).natDegree = 2} = 2^(k+2) := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight (fun w => ?_))).trans
    (card_zeroResidue_degree_two k (degreeOneClassification k) (fun w h => ?_))
  · rw [← matching_eq_matchingPolynomial]
    simp [ModFourLabel, ZeroResidue, labelPolynomial, bit, ← matching_eq_matchingPolynomial]
  · have hl : ModFourLabel (edgeSign w) (k+3) false false false := by
      simpa [ZeroResidue, ModFourLabel, labelPolynomial, bit, ← matching_eq_matchingPolynomial] using h
    exact ⟨connector w, leftWord w, fold_of_label (k+1) w false hl⟩



set_option backward.isDefEq.respectTransparency false in
private theorem antifold_degree_one_of_le_three (k : ℕ) (hk : 1 ≤ k)
    (u : Word (edges (k+1))) (b : Bool)
    (hd : (matching (fold true u b)).natDegree ≤ 3) :
    (matching (fold true u b)).natDegree = 1 := by
  let n := edges (k+1)
  let s := edgeSign (fold true u b)
  let D := matching (fold true u b)
  let P := matching u
  let Q := signed (edgeSign u) 0 n
  have hd' : D.natDegree ≤ 3 := hd
  have hp : P.natDegree ≤ 1 := by
    have h : 2*P.natDegree ≤ D.natDegree := antifold_degree_bound u b
    omega
  have he (i : ℕ) : s i = 1 ∨ s i = -1 := edgeSign_sign _ i
  obtain ⟨hr, hc⟩ := anti_rel u b
  have hD : D = P * P.comp (-X) +
      C (s n) * X * (Q * P.comp (-X) + P * Q.comp (-X)) := by
    have H := signed_antifold s 0 n hr hc
    have hP : signed s 0 (n+1) = P := signed_prefix_antifold u b (n+1) le_rfl
    have hQ : signed s 0 n = Q := signed_prefix_antifold u b n (by omega)
    rw [hP, hQ, show n+2+(n+1)=2*n+2+1 by omega, Nat.zero_add] at H
    exact H
  by_cases hflat : P.natDegree = 0
  · have hP : P = 1 := matching_eq_one_of_natDegree_zero u hflat
    have hf : fold true u b ∈ antiFoldFamily (k+1) b :=
      ⟨u, (nilpotentFamily_iff_matching_eq_one _ _).2 hP, rfl⟩
    change (matching (fold true u b)).natDegree = 1
    have hform : (@matching (2 * edges (k+1) + 2) (fold true u b)) =
        1 + C (2 * sign b) * X := matching_antiFoldFamily (k+1) b hf
    rw [hform, add_comm (1 : ℤ[X]), natDegree_add_one,
      natDegree_C_mul_X _ (by cases b <;> decide)]
  · let β := P.coeff 1
    have hpβ : P = 1 + C β * X := by
      calc
        P = C (P.coeff 1) * X + C (P.coeff 0) := eq_X_add_C_of_natDegree_le_one hp
        _ = _ := by simp [β, P, matching, add_comm]
    have hβ : β ≠ 0 := by
      intro h
      apply hflat
      simp [hpβ, h]
    let d := edges k + 1
    have hn : n = 2*d := by dsimp only [n, d]; rw [edges]; omega
    have hodd : d % 2 = 1 := by
      cases k with
      | zero => decide
      | succ k => simp only [d, edges]; omega
    have hdl : 3 < d + 2 := by
      cases k with
      | zero => omega
      | succ k => simp only [d, edges]; omega
    have hQd : Q.coeff d ≠ 0 := by
      dsimp only [Q]
      rw [hn, signed_coeff_perfect]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by
        rcases edgeSign_sign u (2*i) with h | h <;> simp [h]
    have hQabove : Q.coeff (d + 1) = 0 := signed_coeff_above _ _ _ _ (by omega)
    have hQcomp (j : ℕ) : (Q.comp (-X)).coeff j = (-1 : ℤ) ^ j * Q.coeff j := by
      dsimp only [Q]
      rw [signed_comp_neg_X]
      exact signed_coeff_negate _ _ _
    have hneg : (-1 : ℤ)^d = -1 := by
      rw [show d = 2 * (d / 2) + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hform : D = (1 - (C β * X)^2) +
      C (s n) * X * (Q + Q.comp (-X) + C β * (X * Q.comp (-X) - X * Q)) := by
      rw [hD, hpβ, add_comp, mul_comp, one_comp, C_comp, X_comp]
      ring
    have hlow : (1 - (C β * X)^2 : ℤ[X]).coeff (d+2) = 0 := by
      rw [mul_pow, ← map_pow, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow]
      simp [show d ≠ 0 by omega]
    have hzero : D.coeff (d+2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hform, coeff_add, hlow, zero_add, mul_assoc, coeff_C_mul,
      show d+2 = (d+1)+1 by omega, coeff_X_mul, coeff_add, coeff_add, coeff_C_mul,
      coeff_sub, coeff_X_mul, coeff_X_mul, hQcomp (d+1), hQcomp d, hQabove, hneg] at hzero
    have hsign : s n ≠ 0 := by rcases he n with h | h <;> simp [h]
    have hnonzero : s n * (β * (-2 * Q.coeff d)) ≠ 0 :=
      mul_ne_zero hsign (mul_ne_zero hβ (mul_ne_zero (by decide) hQd))
    exact False.elim (hnonzero (by linear_combination hzero))

theorem degree_one_of_linear_label (k : ℕ) (hk : 1 ≤ k) (w : Word (edges (k+2)))
    (hl : ModFourLabel (edgeSign w) (k+3) true false false)
    (hd : (matching w).natDegree ≤ 3) : (matching w).natDegree = 1 := by
  have hf := fold_of_label (k+1) w true hl
  have h := congrArg (fun v : Word (edges (k+2)) => (matching v).natDegree) hf
  exact h.symm.trans (antifold_degree_one_of_le_three k hk (leftWord w) (connector w) (h.trans_le hd))

end BlattnerFoldCount

end

section

open Polynomial BlattnerContinuants


namespace BlattnerAffine.Cubic

abbrev F := ZMod 2
abbrev Series := PowerSeries F
noncomputable abbrev T : Series := PowerSeries.X
noncomputable abbrev P : Series := 1 + T
noncomputable abbrev V : Series :=
  BlattnerAffine.invPi
noncomputable abbrev subst : F[X] →+* Series :=
  BlattnerAffine.substitution

theorem unsigned_subst (n : ℕ) :
    P ^ (n + 1) * subst (unsigned n) = 1 + T ^ (n + 1) :=
  BlattnerAffine.unsignedSubstitution n

theorem P_dyadic (K : ℕ) : P ^ (2 ^ K) = 1 + T ^ (2 ^ K) :=
  BlattnerAffine.pi_dyadic K

theorem P_V : P * V = 1 :=
  BlattnerAffine.pi_invPi

theorem V_coeff (k n : ℕ) :
    PowerSeries.coeff n (V ^ (k + 1)) = ((k + n).choose k : F) :=
  BlattnerAffine.invPi_coeff k n

@[simp] theorem subst_C (a : F) : subst (C a) = PowerSeries.C a :=
  BlattnerAffine.substitution_C a

@[simp] theorem subst_X : subst X = T * V ^ 2 :=
  BlattnerAffine.substitution_X

theorem add_self_binary {A : Type*} [Ring A] [CharP A 2] (x : A) : x + x = 0 := by
  rw [← two_mul, show (2 : A) = 0 from CharP.cast_eq_zero A 2, zero_mul]

def period (a b c : Bool) (r : ℕ) : Bool :=
  match a, b, c with
  | false, false, false => false
  | true, false, false => true
  | false, true, false => (0x66 : ℕ).testBit (r % 8)
  | true, true, false => (0x99 : ℕ).testBit (r % 8)
  | false, false, true => (0x3c : ℕ).testBit (r % 8)
  | true, false, true => (0xc3 : ℕ).testBit (r % 8)
  | false, true, true => (0x5a : ℕ).testBit (r % 8)
  | true, true, true => (0xa5 : ℕ).testBit (r % 8)

theorem period_mod (a b c : Bool) (r : ℕ) :
    period a b c (r % 8) = period a b c r := by
  cases a <;> cases b <;> cases c <;> simp [period]

theorem choose_cast_period {n d k : ℕ} (hd : d < 2 ^ k) :
    (n.choose d : F) = ((n % 2 ^ k).choose d : F) := by
  have h := Choose.choose_modEq_choose_mul_prod_range_choose (p := 2) (n := n) (k := d) k
  have h' := Choose.choose_modEq_choose_mul_prod_range_choose (p := 2)
    (n := n % 2 ^ k) (k := d) k
  have fact (j : ℕ) (hj : j ∈ Finset.range k) :
      ((n % 2 ^ k) / 2 ^ j % 2) = n / 2 ^ j % 2 := by
    have hj' := Finset.mem_range.mp hj
    have hdiv : 2 ^ j * 2 ^ (k - j) = 2 ^ k := by rw [← pow_add, show j + (k-j) = k by omega]
    rw [← hdiv, Nat.mod_mul_right_div_self]
    have h₂ : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
    exact Nat.mod_mod_of_dvd _ h₂
  simp only [Nat.div_eq_of_lt hd, Nat.choose_zero_right, Nat.cast_one, one_mul] at h h'
  rw [Finset.prod_congr rfl (fun j hj => by rw [fact j hj])] at h'
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (Int.natCast_modEq_iff.mp (h.trans h'.symm))

theorem defectBit_eq_period (a b c : Bool) (i : ℕ) :
    defectBit a b c i = (bit (period a b c i) : F) := by
  have h₂ := choose_cast_period (n := i + 1) (d := 2) (k := 3) (by decide)
  have h₄ := choose_cast_period (n := i + 2) (d := 4) (k := 3) (by decide)
  change _ = (((i + 1) % 8).choose 2 : F) at h₂
  change _ = (((i + 2) % 8).choose 4 : F) at h₄
  rw [defectBit, h₂, h₄, ← period_mod a b c i,
    show (i+1)%8 = (i%8+1)%8 by omega,
    show (i+2)%8 = (i%8+2)%8 by omega]
  have h : ∀ (r : Fin 8) (a b c : Bool),
    (bit a : F) + (bit b : F) * (((r.val+1)%8).choose 2 : F) +
      (bit c : F) * (((r.val+2)%8).choose 4 : F) = (bit (period a b c r) : F) := by decide
  exact h ⟨i%8, Nat.mod_lt _ (by decide)⟩ a b c

theorem labelMismatch_period (h : ℕ) (a b c : Bool) (e : ℕ) :
    (bit (labelMismatch h a b c e) : F) =
      (bit (period a b c (e + 1)) : F) + (if e + 1 = h then 1 else 0) := by
  unfold labelMismatch
  rw [defectBit_eq_period]
  cases period a b c (e+1) <;> by_cases he : e + 1 = h <;>
    simp [he, bit, show (1 : F) + 1 = 0 by decide]

end BlattnerAffine.Cubic

end
