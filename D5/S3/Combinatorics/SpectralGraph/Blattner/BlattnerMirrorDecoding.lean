/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerMirrorDecoding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerMirrorDecoding
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Mirror Decoding for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerModFourLabels
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.CharP.Lemmas

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine

def halfSize (K : ℕ) : ℕ := 2 ^ (K - 1)

/-- The reflection of zero-based edge `e` is `2^K - 3 - e`.
The ordinary fold has opposite signs at the central pair. -/
def correctedMismatch (s : ℕ → ℤ) (K e : ℕ) : ZMod 2 :=
  (if s e = s (2 ^ K - 3 - e) then 0 else 1) +
    (if e + 1 = halfSize K - 1 then 1 else 0)

noncomputable def binaryLabel (a b c : Bool) : (ZMod 2)[X] :=
  C (bit a : ZMod 2) * X + C (bit b : ZMod 2) * X ^ 2 + C (bit c : ZMod 2) * X ^ 3

private def reduce84 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide) _
private def reduce42 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _

private theorem unsigned_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) : (unsigned n).map f = unsigned n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [unsigned, signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | one => simp [unsigned]
  | more n ih₀ ih₁ =>
      unfold unsigned at *
      rw [signed_step, signed_step]
      simp [ih₀, ih₁]

private theorem modFourExpansion (s : ℕ → ℤ) (n : ℕ)
    (hs : ∀ e, e + 1 < n → s e = 1 ∨ s e = -1) :
    (signed s 0 n).map (Int.castRingHom (ZMod 4)) =
      unsigned n - 2 * ∑ e ∈ Finset.range (n - 1),
        C (negativeEdge s e : ZMod 4) * singleDeletion n e := by
  let F := Polynomial.mapRingHom reduce84
  have h := congrArg F (signed_map_mod8_deletion_expansion s n hs)
  have h4 : F 4 = 0 := by
    rw [map_ofNat, ← map_ofNat (C : ZMod 4 →+* (ZMod 4)[X]),
      show (4 : ZMod 4) = 0 by decide, map_zero]
  rw [map_add, map_sub, map_mul, map_mul, h4, zero_mul, add_zero, map_sum] at h
  simpa [F, unsigned_map, singleDeletion, map_map,
    RingHom.ext_int (reduce84.comp (Int.castRingHom (ZMod 8))) (Int.castRingHom (ZMod 4))] using h

private theorem standardFold (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : ℕ → ℤ,
      (∀ e, f e = 1 ∨ f e = -1) ∧
      signed f 0 (2 ^ k - 1) = 1 ∧
      ∀ e < halfSize k - 1,
        if e + 1 = halfSize k - 1 then
          f (2 ^ k - 3 - e) = -f e
        else f (2 ^ k - 3 - e) = f e := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases h : k = 0
      · subst k
        exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp, by simp [halfSize]⟩
      · obtain ⟨v, hv, hvpoly, _⟩ := ih (by omega)
        let m := 2 ^ k - 2
        have hpow : 2 ≤ 2 ^ k := by
          calc
            2 = 2 ^ (1 : ℕ) := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have hm : m + 1 = 2 ^ k - 1 := by dsimp [m]; omega
        have hn : 2 ^ (k + 1) = 2 * m + 4 := by rw [pow_succ]; omega
        let f (e : ℕ) : ℤ :=
          if e < m then v e else if e = m then 1 else if e = m + 1 then -1
          else v (2 * m + 1 - e)
        have hmirror (e : ℕ) (he : e < m) : f (2 * m + 1 - e) = f e := by
          simp [f, he, show ¬ 2 * m + 1 - e < m by omega,
            show 2 * m + 1 - e ≠ m by omega, show 2 * m + 1 - e ≠ m + 1 by omega,
            show 2 * m + 1 - (2 * m + 1 - e) = e by omega]
        refine ⟨f, fun e => ?_, ?_, ?_⟩
        · dsimp [f]
          split_ifs <;> first | exact hv _ | exact Or.inl rfl | exact Or.inr rfl
        · rw [show 2 ^ (k + 1) - 1 = m + 2 + (m + 1) by omega,
            signed_fold_square f 0 m (fun i hi => by
              simpa [show m + 2 + (m - 1 - i) = 2 * m + 1 - i by omega] using
                (hmirror i hi).symm) (by simp [f]),
            hm]
          have hleft : signed f 0 (2 ^ k - 1) = signed v 0 (2 ^ k - 1) := by
            ext i
            rw [signed_coeff_eq_sum_matchings, signed_coeff_eq_sum_matchings]
            refine Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun e he => ?_
            have hedge := ((mem_matchings _ _ _).mp hM).2.1 e he
            simp [f, show e < m by omega]
          rw [hleft, hvpoly, one_pow]
        · intro e he
          have hhalf : halfSize (k + 1) - 1 = m + 1 := by simpa [halfSize] using hm.symm
          rw [hhalf] at he ⊢
          rw [hn, show 2 * m + 4 - 3 - e = 2 * m + 1 - e by omega]
          by_cases hc : e = m
          · subst e
            rw [ite_eq_left rfl, show 2 * m + 1 - m = m + 1 by omega]
            simp [f]
          · rw [ite_eq_right (by omega)]
            exact hmirror e (by omega)

private theorem mirrorDeletion {R : Type*} [CommRing R] (h e : ℕ) (he : e < h) :
    (singleDeletion (2 * h + 1) (2 * h - 1 - e) : R[X]) =
      singleDeletion (2 * h + 1) e := by
  unfold singleDeletion
  rw [show 2 * h + 1 - (2 * h - 1 - e) - 2 = e by omega,
    show 2 * h + 1 - e - 2 = 2 * h - 1 - e by omega]
  ac_rfl

private theorem pairSum {A : Type*} [AddCommMonoid A] (F : ℕ → A) (h : ℕ) :
    ∑ e ∈ Finset.range (2 * h), F e =
      ∑ e ∈ Finset.range h, (F e + F (2 * h - 1 - e)) := by
  rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => F (h + i)) h]
  exact Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.mp hi
    congr 1
    omega

private def doubleResidue : ZMod 2 →+ ZMod 4 where
  toFun z := if z = 0 then 0 else 2
  map_zero' := rfl
  map_add' := by decide

private theorem doubleResidue_injective : Function.Injective doubleResidue := by
  decide

private theorem doubleResidue_mul (u v : ZMod 4) :
    doubleResidue (reduce42 u * reduce42 v) = 2 * u * v := by
  revert u v
  decide

private theorem pairResidue (u v p q : ℤ)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (center : Bool)
    (h : q = if center then -p else p) :
    reduce42 (((if u = -1 then 1 else 0) : ZMod 4) +
      (if v = -1 then 1 else 0) -
      ((if p = -1 then 1 else 0) + (if q = -1 then 1 else 0))) =
      (if u = v then 0 else 1) + (if center then 1 else 0) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    cases center <;> first | contradiction | decide

theorem dyadicSize (K : ℕ) (hK : 1 ≤ K) :
    2 ^ K = 2 * halfSize K := by
  conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
  simp [halfSize, Nat.mul_comm]

/-- Equation (18) for a full mod-four polynomial label. The map
`doubleResidue` transports the even residues without ring division. -/
theorem equation18_of_mod_four_label (s : ℕ → ℤ) (K : ℕ) (a b c : Bool)
    (hK : 1 ≤ K) (hs : EdgeSigns s K) (hl : ModFourLabel s K a b c) :
    binaryLabel a b c =
      ∑ e ∈ Finset.range (halfSize K - 1),
        C (correctedMismatch s K e) * singleDeletion (2 ^ K - 1) e := by
  let h := halfSize K - 1
  have hpos : 0 < halfSize K := pow_pos (by decide) _
  have hn : 2 ^ K = 2 * h + 2 := by
    have := dyadicSize K hK
    dsimp [h]
    omega
  obtain ⟨f, hf, hfpoly, hfmirror⟩ := standardFold K hK
  let D : ℕ → (ZMod 4)[X] := fun e => singleDeletion (2 * h + 1) e
  let N : (ℕ → ℤ) → ℕ → ZMod 4 := fun w e => (negativeEdge w e : ZMod 4)
  let B : ℕ → ZMod 4 := fun e =>
    (N s e + N s (2 * h - 1 - e)) - (N f e + N f (2 * h - 1 - e))
  let R : (ZMod 4)[X] :=
    C (bit a : ZMod 4) * X + C (bit b : ZMod 4) * X ^ 2 + C (bit c : ZMod 4) * X ^ 3
  have hs' : ∀ e, e + 1 < 2 ^ K - 1 → s e = 1 ∨ s e = -1 :=
    fun e he => hs e (by omega)
  have hlabel : (signed s 0 (2 ^ K - 1)).map (Int.castRingHom (ZMod 4)) = 1 + 2 * R := by
    unfold ModFourLabel at hl
    simpa [matchingPolynomial, labelPolynomial, R] using hl
  have hfold : (signed f 0 (2 ^ K - 1)).map (Int.castRingHom (ZMod 4)) = 1 := by simp [hfpoly]
  rw [modFourExpansion s _ hs', hn, show 2 * h + 2 - 1 = 2 * h + 1 by omega,
    show 2 * h + 1 - 1 = 2 * h by omega] at hlabel
  rw [modFourExpansion f _ (fun e _ => hf e), hn, show 2 * h + 2 - 1 = 2 * h + 1 by omega,
    show 2 * h + 1 - 1 = 2 * h by omega] at hfold
  have hsum (w : ℕ → ℤ) :
      ∑ e ∈ Finset.range (2 * h), C (N w e) * D e =
        ∑ e ∈ Finset.range h, C (N w e + N w (2 * h - 1 - e)) * D e := by
    rw [pairSum]
    exact Finset.sum_congr rfl fun e he => by
      rw [show D (2 * h - 1 - e) = D e from mirrorDeletion h e (Finset.mem_range.mp he),
        map_add, add_mul]
  rw [show (∑ e ∈ Finset.range (2 * h), C (negativeEdge s e : ZMod 4) *
      singleDeletion (2 * h + 1) e) = _ from hsum s] at hlabel
  rw [show (∑ e ∈ Finset.range (2 * h), C (negativeEdge f e : ZMod 4) *
      singleDeletion (2 * h + 1) e) = _ from hsum f] at hfold
  have htwo : (2 : (ZMod 4)[X]) * R =
      2 * (∑ e ∈ Finset.range h, C (B e) * D e) := by
    have hneg (P : (ZMod 4)[X]) : -(2 * P) = 2 * P := by
      rw [← neg_mul]
      congr 1
      change -C (2 : ZMod 4) = C (2 : ZMod 4)
      rw [← map_neg, show -(2 : ZMod 4) = 2 by decide]
    calc
      2 * R = (1 + 2 * R) - 1 := by ring
      _ = 2 * ((∑ e ∈ Finset.range h, C (N s e + N s (2 * h - 1 - e)) * D e) -
             (∑ e ∈ Finset.range h, C (N f e + N f (2 * h - 1 - e)) * D e)) := by
        rw [← hlabel, ← hfold]
        rw [sub_sub_sub_cancel_left, ← neg_sub, ← mul_sub, hneg]
      _ = _ := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => by simp [B, sub_mul]
  have hreduce (e : ℕ) (he : e ∈ Finset.range h) :
      reduce42 (B e) = correctedMismatch s K e := by
    have he' := Finset.mem_range.mp he
    have hm : 2 ^ K - 3 - e = 2 * h - 1 - e := by omega
    have hmir := hfmirror e he'
    rw [hm] at hmir
    unfold B N correctedMismatch negativeEdge
    have hh : f (2 * h - 1 - e) = if decide (e + 1 = h) then -f e else f e := by
      by_cases hc : e + 1 = h <;> simpa [h, hc] using hmir
    rw [hm]
    push_cast
    simpa [h, Bool.decide_coe] using pairResidue (s e) (s (2 * h - 1 - e)) (f e)
      (f (2 * h - 1 - e)) (hs e (by omega)) (hs _ (by omega)) (hf _) (hf _)
      (decide (e + 1 = h)) hh
  have hmap : R.map reduce42 = binaryLabel a b c := by
    simp [R, binaryLabel]
  have hD (e : ℕ) : (D e).map reduce42 = singleDeletion (2 ^ K - 1) e := by
    simp [D, singleDeletion, unsigned_map, hn, show 2 * h + 2 - 1 = 2 * h + 1 by omega]
  ext i
  apply doubleResidue_injective
  have hi := congrArg (fun P : (ZMod 4)[X] => P.coeff i) htwo
  change (C (2 : ZMod 4) * R).coeff i =
    (C (2 : ZMod 4) * ∑ e ∈ Finset.range h, C (B e) * D e).coeff i at hi
  simp only [coeff_C_mul, finsetSum_coeff, Finset.mul_sum] at hi
  rw [← hmap, coeff_map, ← one_mul (reduce42 (R.coeff i)),
    show (1 : ZMod 2) = reduce42 1 by decide, doubleResidue_mul, mul_one, hi]
  simp only [finsetSum_coeff, coeff_C_mul, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← hreduce e he, ← hD e, coeff_map, doubleResidue_mul, mul_assoc]

end BlattnerAffine

#check BlattnerAffine.equation18_of_mod_four_label

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine

def defectBit (a b c : Bool) (i : ℕ) : ZMod 2 :=
  (bit a : ZMod 2) + (bit b : ZMod 2) * ((i + 1).choose 2 : ZMod 2) +
    (bit c : ZMod 2) * ((i + 2).choose 4 : ZMod 2)

private abbrev F := ZMod 2
private abbrev Series := PowerSeries F
private noncomputable abbrev T : Series := PowerSeries.X
private noncomputable abbrev pi : Series := 1 + T
noncomputable def invPi : Series := (PowerSeries.invOneSubPow F 1).val

private theorem series_two : (2 : Series) = 0 := by
  rw [← map_ofNat (PowerSeries.C : F →+* Series), show (2 : F) = 0 by decide, map_zero]

private theorem one_sub_T : (1 : Series) - T = pi := by
  unfold pi
  have h : T + T = 0 := by rw [← two_mul, series_two, zero_mul]
  linear_combination -h

theorem pi_invPi : pi * invPi = 1 := by
  rw [← one_sub_T, invPi, ← pow_one (1 - T),
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
  exact (PowerSeries.invOneSubPow F 1).inv_val

noncomputable def substitution : F[X] →+* Series :=
  Polynomial.eval₂RingHom PowerSeries.C (T * invPi ^ 2)

@[simp] theorem substitution_C (z : F) : substitution (C z) = PowerSeries.C z :=
  Polynomial.eval₂_C _ _

@[simp] theorem substitution_X : substitution X = T * invPi ^ 2 :=
  Polynomial.eval₂_X _ _

theorem unsignedSubstitution (n : ℕ) :
    pi ^ (n + 1) * substitution (unsigned n) = 1 + T ^ (n + 1) := by
  have hpi : pi ^ 2 * invPi ^ 2 = 1 := by rw [← mul_pow, pi_invPi, one_pow]
  have hsq : pi ^ 2 = 1 + T ^ 2 := by
    change (1 + T) ^ 2 = _
    rw [add_sq, series_two]
    ring
  induction n using Nat.twoStepInduction with
  | zero => simp [unsigned, signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont, pi]
  | one => simpa [unsigned] using hsq
  | more n ih₀ ih₁ =>
      have hstep : (unsigned (n + 2) : F[X]) = unsigned (n + 1) + X * unsigned n := by
        simp [unsigned, signed_step]
      rw [hstep, map_add, map_mul, substitution_X]
      calc
        _ = pi * (pi ^ (n + 1 + 1) * substitution (unsigned (n + 1))) +
            T * (pi ^ 2 * invPi ^ 2) * (pi ^ (n + 1) * substitution (unsigned n)) := by
          rw [show n + 2 + 1 = (n + 1) + 2 by omega, pow_add, pow_two pi]
          simp only [pow_succ]
          ring
        _ = 1 + T ^ (n + 2 + 1) := by
          rw [hpi, mul_one, ih₀, ih₁]
          change (1 + T) * (1 + T ^ (n + 1 + 1)) + T * (1 + T ^ (n + 1)) = _
          rw [show n + 2 + 1 = n + 1 + 1 + 1 by omega,
            pow_succ T (n + 1 + 1), pow_succ T (n + 1)]
          linear_combination (T + T ^ (n + 1) * T) * series_two

theorem pi_dyadic (K : ℕ) : pi ^ (2 ^ K) = 1 + T ^ (2 ^ K) := by
  induction K with
  | zero => simp [pi]
  | succ K ih =>
      rw [pow_succ (2 : ℕ), pow_mul, pow_mul, ih, add_sq, series_two]
      ring

theorem invPi_coeff (k n : ℕ) :
    PowerSeries.coeff n (invPi ^ (k + 1)) = ((k + n).choose k : F) := by
  have h (j : ℕ) : invPi ^ j = (PowerSeries.invOneSubPow F j).val := by
    induction j with
    | zero => rw [pow_zero, PowerSeries.invOneSubPow_zero, Units.val_one]
    | succ j ih =>
        rw [pow_succ, ih, PowerSeries.invOneSubPow_add, Units.val_mul, invPi]
  rw [h, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]

private theorem coeff_mul_one_add_pow (P : Series) (i j : ℕ) (hi : i < j) :
    PowerSeries.coeff i (P * (1 + T ^ j)) = PowerSeries.coeff i P := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega), add_zero]

private theorem factoredEquation18 (K : ℕ) (ρ : ℕ → F) (A B C₀ : F)
    (h : (C A * X + C B * X ^ 2 + C C₀ * X ^ 3 : F[X]) =
      ∑ e ∈ Finset.range (halfSize K - 1), C (ρ e) * singleDeletion (2 ^ K - 1) e) :
    (C A + C B * X + C C₀ * X ^ 2 : F[X]) =
      ∑ e ∈ Finset.range (halfSize K - 1),
        C (ρ e) * unsigned e * unsigned (2 ^ K - 1 - e - 2) := by
  have hx : X * (C A + C B * X + C C₀ * X ^ 2) =
      X * ∑ e ∈ Finset.range (halfSize K - 1),
        C (ρ e) * unsigned e * unsigned (2 ^ K - 1 - e - 2) := by
    convert h using 1
    · ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by unfold singleDeletion; ring
  ext i
  simpa only [coeff_X_mul] using congrArg (fun P : F[X] => P.coeff (i + 1)) hx

/-- The substitution in equation (18), with the common `X` removed first.
The untruncated identity retains the right-hand mirror powers. -/
private theorem normalizedEquation18 (K : ℕ) (hK : 1 ≤ K) (ρ : ℕ → F) (A B C₀ : F)
    (h : (C A * X + C B * X ^ 2 + C C₀ * X ^ 3 : F[X]) =
      ∑ e ∈ Finset.range (halfSize K - 1), C (ρ e) * singleDeletion (2 ^ K - 1) e) :
    (PowerSeries.C A * invPi + PowerSeries.C B * T * invPi ^ 3 +
      PowerSeries.C C₀ * T ^ 2 * invPi ^ 5) * (1 + T ^ (2 ^ K)) =
      ∑ e ∈ Finset.range (halfSize K - 1),
        PowerSeries.C (ρ e) * ((1 + T ^ (e + 1)) * (1 + T ^ (2 ^ K - 2 - e))) := by
  have hm : 2 ^ K = 2 * halfSize K := dyadicSize K hK
  have hpos : 0 < halfSize K := pow_pos (by decide) _
  have hscale : pi ^ (2 ^ K - 1) = (1 + T ^ (2 ^ K)) * invPi := by
    have hpow : pi ^ (2 ^ K) = pi ^ (2 ^ K - 1) * pi := by
      conv_lhs => rw [show 2 ^ K = (2 ^ K - 1) + 1 by omega, pow_succ]
    rw [← pi_dyadic, hpow, mul_assoc, pi_invPi, mul_one]
  have hsub := congrArg (fun P : F[X] => pi ^ (2 ^ K - 1) * substitution P)
    (factoredEquation18 K ρ A B C₀ h)
  simp only [map_add, map_mul, map_pow, map_sum, substitution_C, substitution_X] at hsub
  rw [Finset.mul_sum] at hsub
  calc
    _ = pi ^ (2 ^ K - 1) * (PowerSeries.C A + PowerSeries.C B * (T * invPi ^ 2) +
          PowerSeries.C C₀ * (T * invPi ^ 2) ^ 2) := by rw [hscale]; ring
    _ = _ := hsub
    _ = _ := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he' := Finset.mem_range.mp he
      let j := 2 ^ K - 1 - e - 2
      have hj : 2 ^ K - 2 - e = j + 1 := by dsimp [j]; omega
      have hn : 2 ^ K - 1 = (e + 1) + (j + 1) := by dsimp [j]; omega
      change pi ^ (2 ^ K - 1) *
        (PowerSeries.C (ρ e) * substitution (unsigned e) * substitution (unsigned j)) = _
      rw [hj, ← unsignedSubstitution e, ← unsignedSubstitution j, hn, pow_add]
      ring

private theorem coeff_label_series (A B C₀ : F) (i : ℕ) :
    PowerSeries.coeff i (PowerSeries.C A * invPi + PowerSeries.C B * T * invPi ^ 3 +
      PowerSeries.C C₀ * T ^ 2 * invPi ^ 5) =
      A + B * ((i + 1).choose 2 : F) + C₀ * ((i + 2).choose 4 : F) := by
  have h₁ : PowerSeries.coeff i invPi = 1 := by
    simpa using invPi_coeff 0 i
  have shift (j k : ℕ) (hk : j ≤ k) :
      PowerSeries.coeff i (T ^ j * invPi ^ (k + 1)) = ((i + k - j).choose k : F) := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hi
    · rw [invPi_coeff, show k + (i - j) = i + k - j by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have h₂ : PowerSeries.coeff i (T * invPi ^ 3) = ((i + 1).choose 2 : F) := by
    simpa [show i + 2 - 1 = i + 1 by omega] using shift 1 2 (by decide)
  have h₃ : PowerSeries.coeff i (T ^ 2 * invPi ^ 5) = ((i + 2).choose 4 : F) := by
    simpa [show i + 4 - 2 = i + 2 by omega] using shift 2 4 (by decide)
  simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, h₁, h₂, h₃, mul_one]

/-- Each left mirror pair is decoded by its positive coefficient below the
half-size cutoff. In particular no degree bound is needed once the full
mod-four label has been supplied. -/
theorem correctedMismatch_eq_defectBit_of_mod_four_label (s : ℕ → ℤ) (K : ℕ)
    (a b c : Bool) (hK : 1 ≤ K) (hs : EdgeSigns s K)
    (hl : ModFourLabel s K a b c) (e : ℕ) (he : e < halfSize K - 1) :
    correctedMismatch s K e = defectBit a b c (e + 1) := by
  have hm := dyadicSize K hK
  have H := normalizedEquation18 K hK (correctedMismatch s K) (bit a) (bit b) (bit c)
    (equation18_of_mod_four_label s K a b c hK hs hl)
  have Hcoeff := congrArg (PowerSeries.coeff (R := F) (e + 1)) H
  rw [coeff_mul_one_add_pow _ _ _ (by omega), coeff_label_series, map_sum] at Hcoeff
  have hterm (j : ℕ) (hj : j ∈ Finset.range (halfSize K - 1)) :
      PowerSeries.coeff (e + 1)
        (PowerSeries.C (correctedMismatch s K j) *
          ((1 + T ^ (j + 1)) * (1 + T ^ (2 ^ K - 2 - j)))) =
          if e = j then correctedMismatch s K j else 0 := by
    have hj' := Finset.mem_range.mp hj
    rw [← mul_assoc, coeff_mul_one_add_pow _ _ _ (by omega), PowerSeries.coeff_C_mul,
      map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    by_cases h : e = j <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr he)
    (fun j _ hj => ite_eq_right (Ne.symm hj)), ite_eq_left rfl] at Hcoeff
  exact Hcoeff.symm

/-- The degree-at-most-three partition of Remark 5.4, with every mirror pair
given by the unique label's binomial formula. -/
theorem eight_residue_partition (s : ℕ → ℤ) (K : ℕ) (hK : 4 ≤ K)
    (hs : EdgeSigns s K) (hd : (matchingPolynomial s K).natDegree ≤ 3) :
    ∃ a b c : Bool, ModFourLabel s K a b c ∧
      ∀ e < halfSize K - 1, correctedMismatch s K e = defectBit a b c (e + 1) := by
  obtain ⟨a, b, c, hl⟩ := exists_mod_four_label s K hs hd
  exact ⟨a, b, c, hl, correctedMismatch_eq_defectBit_of_mod_four_label s K a b c
    (by omega) hs hl⟩

end BlattnerAffine

#check BlattnerAffine.correctedMismatch_eq_defectBit_of_mod_four_label
#check BlattnerAffine.eight_residue_partition

end
