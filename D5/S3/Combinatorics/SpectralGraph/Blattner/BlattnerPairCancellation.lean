/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerPairCancellation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerPairCancellation
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Pair Cancellation for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSpectralDecimation
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerOrderedFold

section

open Polynomial
open BlattnerContinuants (interval interval_right signed)
open BlattnerBounds (diagonalWeight edgeProduct)

namespace BlattnerUnitDecimation

/-- Eliminate the zero-based even sites of an odd-length continuant when
their diagonal entries are all one. Edge weights include the determinant
sign, so a new edge has weight minus the product of its two old weights. -/
theorem interval_unit_decimation {R : Type*} [CommRing R] (d u : ℕ → R) (h : ℕ)
    (hd : ∀ j ≤ h, d (2 * j) = 1) :
    interval d u 0 (2 * h + 1) =
      interval (fun j => d (2 * j + 1) + u (2 * j) + u (2 * j + 1))
        (fun j => -(u (2 * j + 1) * u (2 * j + 2))) 0 h := by
  let K := interval d u 0
  change K (2 * h + 1) = _
  induction h using Nat.twoStepInduction with
  | zero => simpa [K] using hd 0 (by omega)
  | one =>
      have h₀ : d 0 = 1 := hd 0 (by omega)
      have h₂ : d 2 = 1 := hd 1 (by omega)
      simp [K, interval_right d u 0 1, interval_right d u 0 0, h₀, h₂]
  | more n ih₀ ih₁ =>
      have h₂ : d (2 * n + 2) = 1 := by simpa [Nat.mul_add] using hd (n + 1) (by omega)
      have h₄ : d (2 * n + 4) = 1 := by simpa [Nat.mul_add] using hd (n + 2) (by omega)
      have hprev :
          K (2 * (n + 1) + 1) = K (2 * n + 2) + u (2 * n + 1) * K (2 * n + 1) := by
        simpa only [Nat.zero_add, h₂, one_mul,
          show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega] using
          interval_right d u 0 (2 * n + 1)
      have heven :
          K (2 * n + 4) = d (2 * n + 3) * K (2 * (n + 1) + 1) +
            u (2 * n + 2) * K (2 * n + 2) := by
        simpa only [K, Nat.zero_add, Nat.mul_add,
          show 2 * n + 2 + 1 = 2 * n + 3 by omega] using
          interval_right d u 0 (2 * n + 2)
      have hnext :
          K (2 * (n + 2) + 1) = K (2 * n + 4) +
            u (2 * n + 3) * K (2 * (n + 1) + 1) := by
        simpa only [K, Nat.zero_add, Nat.mul_add,
          show 2 * n + 3 + 1 = 2 * n + 4 by omega, h₄, one_mul] using
          interval_right d u 0 (2 * n + 3)
      have hsub : K (2 * n + 2) =
          K (2 * (n + 1) + 1) - u (2 * n + 1) * K (2 * n + 1) :=
        eq_sub_of_add_eq hprev.symm
      have hstep :
          K (2 * (n + 2) + 1) =
            (d (2 * (n + 1) + 1) + u (2 * (n + 1)) + u (2 * (n + 1) + 1)) *
              K (2 * (n + 1) + 1) +
            -(u (2 * n + 1) * u (2 * n + 2)) * K (2 * n + 1) := by
        rw [hnext, heven, hsub, show 2 * (n + 1) = 2 * n + 2 by omega,
          show 2 * n + 2 + 1 = 2 * n + 3 by omega]
        ring
      rw [hstep, ih₀ (fun j hj => hd j (by omega)), ih₁ (fun j hj => hd j (by omega)),
        interval_right _ _ 0 n]
      simp only [Nat.zero_add]

/-- The first reduction of the signed polynomial in the same integer
polynomial ring and with the same weights as the spectral result. -/
theorem signed_eq_reduced_interval (s : ℕ → ℤ) (h : ℕ) :
    signed s 0 (2 * h + 1) =
      interval (fun j => 1 - C (diagonalWeight s j) * X)
        (fun j => -C (edgeProduct s j) * X ^ 2) 0 h := by
  rw [BlattnerContinuants.signed_eq_interval, interval_unit_decimation _ _ h (by simp)]
  congr 1
  · funext j
    simp [diagonalWeight, sub_eq_add_neg, add_mul]
    ring
  · funext j
    simp only [edgeProduct, map_mul, neg_mul, pow_two,
      show 2 * (j + 1) = 2 * j + 2 by omega]
    ring

end BlattnerUnitDecimation

end

section

open Polynomial BlattnerContinuants BlattnerAffine BlattnerAffine.Cubic
open BlattnerFoldCount

set_option linter.unusedSimpArgs false

namespace BlattnerOrdered

/-- Each index is an edge of the original ordered word. -/
abbrev OrderedWord (K : ℕ) := Fin (2 ^ K - 2) → Bool

noncomputable def polynomial {K : ℕ} (w : OrderedWord K) : ℤ[X] :=
  matchingPolynomial (edgeSign w) K

/-- The right half and central pair prescribed by the label `a x + x²`.
The parameter `r` is the number of noncentral pairs on the left. -/
structure QuadraticMirror (s : ℕ → ℤ) (r : ℕ) (a : Bool) : Prop where
  outside : ∀ j < r, ∀ t < 2,
    s (4*r+1-(2*j+t)) = if a ^^ decide (j % 2 = 0) then -s (2*j+t) else s (2*j+t)
  center : s (2*r+1) = if a then s (2*r) else -s (2*r)

def PairCancellation (s : ℕ → ℤ) (r : ℕ) : Prop :=
  ∀ j < r, s (2*j+1) = -s (2*j)

private theorem mismatch_quad (a : Bool) (i : ℕ) :
    defectBit a true false i = (bit (a ^^ decide (i % 4 = 1 ∨ i % 4 = 2)) : ZMod 2) := by
  rw [defectBit_eq_period]
  change (bit (period a true false i) : ZMod 2) = _
  rw [← period_mod a true false i]
  have hmod : i % 4 = i % 8 % 4 := by omega
  rw [hmod]
  have hb : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have check : ∀ (a : Bool) (j : Fin 8),
      (bit (period a true false j) : ZMod 2) =
      (bit (a ^^ decide (j.val % 4 = 1 ∨ j.val % 4 = 2)) : ZMod 2) := by decide
  exact check a ⟨i%8, hb⟩

theorem quadraticMirror_of_label (s : ℕ → ℤ) (k : ℕ) (a : Bool)
    (hs : EdgeSigns s (k+3)) (hl : ModFourLabel s (k+3) a true false) :
    QuadraticMirror s (edges k+1) a := by
  let r := edges k+1
  have hpow : 2 ^ (k+3) = 4*r+4 := by
    have h := edges_eq_pow_sub k
    rw [show k+3=k+1+2 by omega, pow_add]
    norm_num
    have hpos : 2 ≤ 2 ^ (k+1) :=
      Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 1≤k+1 by omega)
    dsimp [r]
    omega
  have hhalf : halfSize (k+3) = 2*r+2 := by
    have h := dyadicSize (k+3) (by omega)
    omega
  have hrel (e : ℕ) (he : e < 2*r+1) :
      s (4*r+1-e) =
        if (a ^^ decide ((e+1)%4=1 ∨ (e+1)%4=2)) ^^ decide (e=2*r)
        then -s e else s e := by
    have h := correctedMismatch_eq_defectBit_of_mod_four_label s (k+3) a true false
      (by omega) hs hl e (by omega)
    rw [correctedMismatch, hpow, hhalf, show 4*r+4-3-e=4*r+1-e by omega,
      mismatch_quad] at h
    simp only [show 2*r+2-1=2*r+1 by omega, Nat.add_right_cancel_iff] at h
    rcases hs e (by omega) with h₁ | h₁ <;> rcases hs (4*r+1-e) (by omega) with h₂ | h₂ <;>
      cases a <;> by_cases hp : (e+1)%4=1 ∨ (e+1)%4=2 <;> by_cases hc : e = 2*r <;> simp_all [bit]
  refine ⟨?_, ?_⟩
  · intro j hj t ht
    have h := hrel (2*j+t) (by omega)
    have he : (2*j+t+1)%4=1 ∨ (2*j+t+1)%4=2 ↔ j%2=0 := by omega
    simpa [he, show 2*j+t ≠ 2*r by omega] using h
  · have hr : r % 2 = 1 := by
      dsimp [r]
      cases k with
      | zero => decide
      | succ k => rw [edges]; omega
    have h := hrel (2*r) (by omega)
    rw [show 4*r+1-2*r=2*r+1 by omega] at h
    cases a <;> simpa [show ¬ ((2*r+1)%4=1 ∨ (2*r+1)%4=2) by omega] using h

private def reducedSign (s : ℕ → ℤ) (j : ℕ) : ℤ :=
  -(s (2*j+1) * s (2*j+2))

private theorem reduced_sign_reflect (s : ℕ → ℤ) (r : ℕ) (a : Bool) (h : QuadraticMirror s r a)
    (hr : r%2=1) :
    (∀ j, j+1<r → reducedSign s (2*r-1-j) = -reducedSign s j) ∧
    reducedSign s r = reducedSign s (r-1) := by
  have hp : 0 < r := by omega
  constructor
  · intro j hj
    unfold reducedSign
    rw [show 2*(2*r-1-j)+1 = 4*r+1-(2*(j+1)+0) by omega,
      show 2*(2*r-1-j)+2 = 4*r+1-(2*j+1) by omega,
      h.outside (j+1) (by omega) 0 (by omega), h.outside j (by omega) 1 (by omega)]
    simp only [Nat.add_zero]
    by_cases hjp : j%2=0 <;> cases a <;>
      simp [hjp, show (j+1)%2=0 ↔ ¬j%2=0 by omega, show 2*(j+1)=2*j+2 by omega, mul_comm]
  · unfold reducedSign
    rw [show 2*r+2 = 4*r+1-(2*(r-1)+1) by omega,
      h.outside (r-1) (by omega) 1 (by omega), h.center,
      show 2*(r-1)+2 = 2*r by omega]
    cases a <;> simp [show (r-1)%2=0 by omega, mul_comm]


private theorem interval_congr_range {R : Type*} [CommSemiring R]
    (d u e v : ℕ → R) (a n : ℕ)
    (hd : ∀ i < n, d (a+i) = e (a+i))
    (hu : ∀ i, i+1 < n → u (a+i) = v (a+i)) :
    interval d u a n = interval e v a n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => exact hd 0 (by omega)
  | more n ih₀ ih₁ =>
    rw [interval_right, interval_right, Nat.add_assoc a n 1, hd (n+1) (by omega), hu n (by omega),
      ih₀ (fun i hi => hd i (by omega)) (fun i hi => hu i (by omega)),
      ih₁ (fun i hi => hd i (by omega)) (fun i hi => hu i (by omega))]

private theorem interval_center_diag {R : Type*} [CommRing R]
    (d u : ℕ → R) (m : ℕ) (hd : ∀ i < 2*m+3, i ≠ m+1 → d i = 1) :
    interval d u 0 (2*m+3) =
      interval (fun _ => 1) u 0 (2*m+3) +
        (d (m+1)-1) * interval (fun _ => 1) u 0 (m+1) *
          interval (fun _ => 1) u (m+2) (m+1) := by
  have h (a n : ℕ) (h₀ : a+n ≤ 2*m+3) (h₁ : a+n ≤ m+1 ∨ m+1 < a) :
      interval d u a n = interval (fun _ => 1) u a n := by
    apply interval_congr_range
    · exact fun i hi => hd _ (by omega) (by omega)
    · exact fun _ _ => rfl
  rw [show 2*m+3 = m+2+(m+1) by omega, interval_center d u 0 m m,
    interval_center (fun _ => 1) u 0 m m]
  simp only [Nat.zero_add]
  rw [h 0 (m+1) (by omega) (by omega), h 0 m (by omega) (by omega),
    h (m+2) (m+1) (by omega) (by omega), h (m+3) m (by omega) (by omega)]
  ring

private theorem interval_eq_comp_signed (s : ℕ → ℤ) (a n : ℕ) :
    interval (fun _ => 1) (fun i => C (s i) * X^2) a n = (signed s a n).comp (X^2) := by
  rw [signed_eq_interval]
  have h := interval_map (Polynomial.compRingHom (X^2 : ℤ[X]))
    (fun _ => (1 : ℤ[X])) (fun i => C (s i) * X) a n
  change (interval (fun _ => 1) (fun i => C (s i) * X) a n).comp (X^2) =
    interval (fun _ => (1 : ℤ[X]).comp (X^2)) (fun i => (C (s i) * X).comp (X^2)) a n at h
  simpa only [one_comp, C_mul_comp, X_comp] using h.symm

private theorem cancel_diagonal (s : ℕ → ℤ) (r : ℕ) (a : Bool)
    (hm : QuadraticMirror s r a) (hc : PairCancellation s r) :
    ∀ j < 2*r+1, j ≠ r → s (2*j) + s (2*j+1) = 0 := by
  intro j hj hne
  by_cases hl : j < r
  · rw [hc j hl]
    ring
  · let i := 2*r-j
    have hi : i < r := by dsimp [i]; omega
    have h₀ : 2*j = 4*r+1-(2*i+1) := by dsimp [i]; omega
    have h₁ : 2*j+1 = 4*r+1-(2*i+0) := by dsimp [i]; omega
    rw [h₁, h₀, hm.outside i hi 1 (by omega), hm.outside i hi 0 (by omega), Nat.add_zero,
      hc i hi]
    split <;> simp

private theorem reduced_right_comp (s : ℕ → ℤ) (r : ℕ) (a : Bool)
    (hm : QuadraticMirror s r a) (hr : r%2=1) :
    signed (reducedSign s) (r+1) r =
      (signed (reducedSign s) 0 r).comp (-X) := by
  rw [signed_comp_neg_X]
  apply signed_reverse
  intro i hi
  have h := (reduced_sign_reflect s r a hm hr).1 (r-2-i) (by omega)
  rw [show 2*r-1-(r-2-i)=r+1+i by omega] at h
  simpa using h

private theorem pair_cancellation_polynomial (s : ℕ → ℤ) (r : ℕ) (a : Bool)
    (hm : QuadraticMirror s r a) (hr : r%2=1) (hc : PairCancellation s r) :
    let T := signed (reducedSign s) 0 r
    signed s 0 (4*r+3) = (signed (reducedSign s) 0 (2*r+1)).comp (X^2) +
      C (if a then 2*s (2*r) else 0) * X * (T * T.comp (-X)).comp (X^2) := by
  let d (j : ℕ) : ℤ[X] := 1 + C (s (2*j) + s (2*j+1)) * X
  let w (j : ℕ) : ℤ[X] := C (reducedSign s j) * X^2
  have hstep : signed s 0 (4*r+3) = interval d w 0 (2*r+1) := by
    rw [show 4*r+3 = 2*(2*r+1)+1 by omega, BlattnerUnitDecimation.signed_eq_reduced_interval]
    congr 1
    · funext j
      simp [d, BlattnerBounds.diagonalWeight]
      ring
    · funext j
      simp only [w, reducedSign, map_neg, neg_mul, BlattnerBounds.edgeProduct,
        show 2 * (j+1) = 2*j+2 by omega]
  have hdiag : ∀ j < 2*r+1, j ≠ r → d j = 1 := by
    intro j hj hne
    dsimp only [d]
    rw [cancel_diagonal s r a hm hc j hj hne, map_zero, zero_mul, add_zero]
  have hr' : r-1+1=r := by omega
  have hpred := interval_center_diag d w (r-1) (by
    rw [hr']; intro i hi hn; exact hdiag i (by omega) hn)
  have hpred' : interval d w 0 (2*r+1) = interval (fun _ => 1) w 0 (2*r+1) +
      (d r-1) * interval (fun _ => 1) w 0 r * interval (fun _ => 1) w (r+1) r := by
    rwa [show 2*(r-1)+3=2*r+1 by omega, hr', show r-1+2=r+1 by omega] at hpred
  have hcen : d r - 1 = C (if a then 2*s (2*r) else 0) * X := by
    simp only [d, hm.center]
    cases a <;> simp [two_mul]
  dsimp only
  rw [hstep, hpred', hcen]
  simp only [w, interval_eq_comp_signed, reduced_right_comp s r a hm hr, mul_comp]
  ring


theorem sign_of_decide {v : ℤ} (hv : v = 1 ∨ v = -1) : sign (decide (v = 1)) = v := by
  rcases hv with rfl | rfl <;> decide

private theorem sign_mul_sign (a b : Bool) : sign (a ^^ !b) = sign a * sign b := by
  cases a <;> cases b <;> decide

private theorem reducedSign_sign (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (i : ℕ) :
    reducedSign s i = 1 ∨ reducedSign s i = -1 := by
  rcases hs (2*i+1) with h | h <;> rcases hs (2*i+2) with h' | h' <;>
    norm_num [reducedSign, h, h']

def reducedLeft (s : ℕ → ℤ) (k : ℕ) : Word (edges k) :=
  fun i => decide (reducedSign s i = 1)

private theorem reducedLeft_matching (s : ℕ → ℤ) (k : ℕ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    signed (reducedSign s) 0 (edges k+1) = matching (reducedLeft s k) := by
  unfold matching
  apply signed_congr_edges
  intro i hi
  have h : i < edges k := by omega
  simpa only [reducedLeft, edgeSign, dite_eq_left h] using
    (sign_of_decide (reducedSign_sign s hs i)).symm

private theorem reduced_matching_eq (s : ℕ → ℤ) (k : ℕ) (a : Bool)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : QuadraticMirror s (edges k+1) a) :
    signed (reducedSign s) 0 (2*(edges k+1)+1) =
      matching (fold true (reducedLeft s k) (decide (reducedSign s (edges k) = 1))) := by
  let n := edges k
  have hn : 2 * (edges k+1)+1 = 2*n+2+1 := by rfl
  rw [hn]
  unfold matching
  apply signed_congr_edges
  intro i hi
  have hb (j : ℕ) : sign (decide (reducedSign s j = 1)) = reducedSign s j :=
    sign_of_decide (reducedSign_sign s hs j)
  have hr := reduced_sign_reflect s (n+1) a hm (by cases k with | zero => decide | succ k => simp only [n, edges]; omega)
  dsimp only [n] at *
  by_cases h₁ : i < edges k
  · rw [edgeSign, dite_eq_left (by omega), fold, dite_eq_left h₁]
    exact (hb i).symm
  by_cases h₂ : i = edges k
  · subst i
    simp [edgeSign, fold, show edges k < 2*edges k+2 by omega, hb]
  by_cases h₃ : i = edges k+1
  · subst i
    simpa [edgeSign, fold, show edges k+1 < 2*edges k+2 by omega, hb,
      show edges k+1-1=edges k by omega] using hr.2
  · let j := 2*edges k+1-i
    have hj : j < edges k := by dsimp [j]; omega
    have hrefl : 2*(edges k+1)-1-j = i := by dsimp [j]; omega
    have hh := hr.1 j (by omega)
    rw [hrefl] at hh
    simpa [edgeSign, fold, h₁, h₂, h₃, show i < 2*edges k+2 by omega, reducedLeft, hb, j] using hh

theorem signed_degree_two_iff_nilpotent_of_pairCancellation (s : ℕ → ℤ)
    (k : ℕ) (a : Bool) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hm : QuadraticMirror s (edges k+1) a) (hc : PairCancellation s (edges k+1)) :
    (signed s 0 (4*(edges k+1)+3)).natDegree = 2 ↔ reducedLeft s k ∈ nilpotentFamily k := by
  let r := edges k+1
  let D := signed s 0 (4*r+3)
  let R := signed (reducedSign s) 0 (2*r+1)
  let T := signed (reducedSign s) 0 r
  let b := decide (reducedSign s (edges k) = 1)
  have hr : r%2=1 := by cases k with | zero => decide | succ k => simp only [r, edges]; omega
  have hform : D = R.comp (X^2) +
      C (if a then 2*s (2*r) else 0) * X * (T*T.comp (-X)).comp (X^2) :=
    pair_cancellation_polynomial s r a hm hr hc
  have hR : R = matching (fold true (reducedLeft s k) b) := reduced_matching_eq s k a hs hm
  constructor
  · intro hd
    change D.natDegree = 2 at hd
    have hrsmall : R.natDegree ≤ 1 := by
      have hsym : D + D.comp (-X) = C (2 : ℤ) * R.comp (X^2) := by
        have he (P : ℤ[X]) : (P.comp (X^2)).comp (-X) = P.comp (X^2) := by
          simp [comp_assoc, pow_comp, neg_sq]
        calc
          _ = R.comp (X^2) + R.comp (X^2) := by
            conv_lhs => arg 2; rw [hform]
            rw [hform]
            simp only [add_comp, mul_comp, C_comp, X_comp, comp_assoc, pow_comp, neg_sq]
            ring
          _ = _ := by simp [two_mul]
      have hdeg : (D + D.comp (-X)).natDegree ≤ 2 := by
        apply natDegree_add_le_of_degree_le hd.le
        rw [natDegree_comp]
        simp [hd]
      have hdeg' : (C (2 : ℤ) * R.comp (X^2)).natDegree = 2 * R.natDegree := by
        rw [natDegree_C_mul (by decide), natDegree_comp]
        simp [Nat.mul_comm]
      rw [hsym, hdeg'] at hdeg
      omega
    have hu := BlattnerFoldCount.antifold_degree_bound (reducedLeft s k) b
    rw [← hR] at hu
    apply (nilpotentFamily_iff_matching_eq_one k _).2
    have hd₀ : (matching (reducedLeft s k)).natDegree = 0 := by omega
    rw [eq_C_of_natDegree_le_zero hd₀.le]
    simp [matching]
  · intro hnil
    have ht : T = 1 := (reducedLeft_matching s k hs).trans (matching_nilpotentFamily k hnil)
    have hf : fold true (reducedLeft s k) b ∈ antiFoldFamily k b :=
      ⟨reducedLeft s k, hnil, rfl⟩
    rw [hR.trans (matching_antiFoldFamily k b hf), ht] at hform
    simp only [one_comp, mul_one, add_comp, C_mul_comp, X_comp] at hform
    change D.natDegree = 2
    rw [hform]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      simp only [coeff_add, coeff_C_mul, coeff_one, coeff_X_pow, coeff_X,
        show j ≠ 0 by omega, show 1 ≠ j by omega, show 2 ≠ j by omega, show j ≠ 2 by omega, ite_false, mul_zero, add_zero]
    · simp only [coeff_add, coeff_C_mul, coeff_one, coeff_X_pow, coeff_X]
      cases b <;> norm_num [sign]


theorem ordered_size (k : ℕ) : 2^(k+3)-2 = 4*(edges k+1)+2 := by
  have hp := edges_add_two k
  rw [show k+3=k+1+2 by omega, pow_add, ← hp]
  norm_num
  omega

private def walk {n : ℕ} (u : Word n) (p : Bool) : ℕ → Bool
  | 0 => p
  | j+1 => walk u p j ^^ ! (if hj : j < n then u ⟨j, hj⟩ else true)

private def leftSign (k : ℕ) (p q : Bool) (u : Word (edges k)) (e : ℕ) : Bool :=
  if e < 2*(edges k+1) then
    if e%2=0 then walk u p (e/2) else !walk u p (e/2)
  else q

private def mirrorSign (r : ℕ) (a : Bool) (v : ℕ → Bool) (e : ℕ) : Bool :=
  if e ≤ 2*r then v e else
    let i := 4*r+1-e
    if i = 2*r then
      if a then v i else !v i
    else if a ^^ decide (i/2%2=0) then !v i else v i

private def reconstruct (k : ℕ) (a p q : Bool) (u : Word (edges k)) : OrderedWord (k+3) :=
  fun i => mirrorSign (edges k+1) a (leftSign k p q u) i

theorem word_ext {K : ℕ} {w v : OrderedWord K}
    (h : ∀ e < 2^K-2, edgeSign w e = edgeSign v e) : w = v := by
  funext i
  apply sign_injective
  simpa [edgeSign, i.isLt] using h i i.isLt

private theorem reconstruct_read (k : ℕ) (a p q : Bool) (u : Word (edges k)) (e : ℕ)
    (he : e < 4*(edges k+1)+2) :
    edgeSign (reconstruct k a p q u) e =
      sign (mirrorSign (edges k+1) a (leftSign k p q u) e) := by
  simp [edgeSign, reconstruct, show e < 2^(k+3)-2 by rw [ordered_size]; exact he]

private theorem reconstruct_even (k : ℕ) (a p q : Bool) (u : Word (edges k)) (j : ℕ)
    (hj : j < edges k+1) :
    edgeSign (reconstruct k a p q u) (2*j) = sign (walk u p j) := by
  rw [reconstruct_read _ _ _ _ _ _ (by omega)]
  simp [mirrorSign, leftSign, show 2*j ≤ 2*(edges k+1) by omega,
    show 2*j < 2*(edges k+1) by omega]

private theorem reconstruct_odd (k : ℕ) (a p q : Bool) (u : Word (edges k)) (j : ℕ)
    (hj : j < edges k+1) :
    edgeSign (reconstruct k a p q u) (2*j+1) = -sign (walk u p j) := by
  rw [reconstruct_read _ _ _ _ _ _ (by omega)]
  simp [mirrorSign, leftSign, show 2*j+1 ≤ 2*(edges k+1) by omega,
    show 2*j+1 < 2*(edges k+1) by omega, show (2*j+1)%2 ≠ 0 by omega,
    show (2*j+1)/2=j by omega]

private theorem reconstruct_center (k : ℕ) (a p q : Bool) (u : Word (edges k)) :
    edgeSign (reconstruct k a p q u) (2*(edges k+1)) = sign q := by
  rw [reconstruct_read _ _ _ _ _ _ (by omega)]
  simp [mirrorSign, leftSign]

private theorem reconstruct_mirror (k : ℕ) (a p q : Bool) (u : Word (edges k)) :
    QuadraticMirror (edgeSign (reconstruct k a p q u)) (edges k+1) a := by
  let r := edges k+1
  have h := reconstruct_read k a p q u
  have hl (e : ℕ) (he : e ≤ 2*r) :
      edgeSign (reconstruct k a p q u) e = sign (leftSign k p q u e) := by
    rw [h e (by omega)]
    simp [mirrorSign, he, r]
  refine ⟨?_, ?_⟩
  · intro j hj t ht
    change j < r at hj
    change edgeSign (reconstruct k a p q u) (4*r+1-(2*j+t)) = _
    have hjt : (2*j+t)/2=j := by omega
    have href : 4*r+1-(4*r+1-(2*j+t))=2*j+t := by omega
    have hn : ¬ 4*r+1-(2*j+t) ≤ 2*r := by omega
    rw [h _ (by omega), hl _ (by omega)]
    simp only [show edges k+1 = r by rfl, mirrorSign, ite_eq_right hn, href, show 2*j+t≠2*r by omega,
      ite_false, hjt]
    split <;> simp
  · change edgeSign (reconstruct k a p q u) (2*r+1) = _
    rw [h _ (by omega), hl _ (by omega)]
    have href : 4*r+1-(2*r+1)=2*r := by omega
    cases a <;> simp [show edges k+1=r by rfl, mirrorSign, href]

private theorem reconstruct_cancels (k : ℕ) (a p q : Bool) (u : Word (edges k)) :
    PairCancellation (edgeSign (reconstruct k a p q u)) (edges k+1) :=
  fun j hj => (reconstruct_odd k a p q u j hj).trans
    (congrArg Neg.neg (reconstruct_even k a p q u j hj)).symm

private theorem raw_reduced_left {k : ℕ} (s : ℕ → ℤ) (hc : PairCancellation s (edges k+1))
    (j : Fin (edges k)) : reducedSign s j = s (2*j.val) * s (2*(j.val+1)) := by
  unfold reducedSign
  rw [hc j (by have := j.isLt; omega), show 2*j.val+2=2*(j.val+1) by omega, neg_mul, neg_neg]

private theorem reconstruct_reduced (k : ℕ) (a p q : Bool) (u : Word (edges k)) :
    reducedLeft (edgeSign (reconstruct k a p q u)) k = u := by
  funext j
  apply sign_injective
  have h := j.isLt
  have hr := raw_reduced_left (edgeSign (reconstruct k a p q u)) (reconstruct_cancels k a p q u) j
  rw [reconstruct_even k a p q u j (by omega), reconstruct_even k a p q u (j.val+1) (by omega)] at hr
  rw [walk, dite_eq_left h, sign_mul_sign] at hr
  have hsign : sign (walk u p j) * (sign (walk u p j) * sign (u j)) = sign (u j) := by
    cases walk u p j <;> norm_num [sign]
  rw [hsign] at hr
  exact (sign_of_decide (reducedSign_sign _ (edgeSign_sign _) j)).trans hr

private theorem word_eq_of_left (k : ℕ) (a : Bool) (w v : OrderedWord (k+3))
    (hw : QuadraticMirror (edgeSign w) (edges k+1) a)
    (hv : QuadraticMirror (edgeSign v) (edges k+1) a)
    (h : ∀ e ≤ 2*(edges k+1), edgeSign w e = edgeSign v e) : w = v := by
  apply word_ext
  intro e he
  rw [ordered_size] at he
  let r := edges k+1
  by_cases h₁ : e ≤ 2*r
  · exact h e h₁
  by_cases h₂ : e = 2*r+1
  · rw [h₂, hw.center, hv.center, h _ le_rfl]
  · let i := 4*r+1-e
    have hi : i < 2*r := by dsimp [i]; omega
    have hrefl : e=4*r+1-(2*(i/2)+i%2) := by dsimp [i] at *; omega
    rw [hrefl, hw.outside (i/2) (by omega) (i%2) (by omega),
      hv.outside (i/2) (by omega) (i%2) (by omega), h _ (by omega)]

private theorem reconstruct_complete (k : ℕ) (a : Bool) (w : OrderedWord (k+3))
    (hm : QuadraticMirror (edgeSign w) (edges k+1) a)
    (hc : PairCancellation (edgeSign w) (edges k+1)) :
    reconstruct k a (decide (edgeSign w 0 = 1)) (decide (edgeSign w (2*(edges k+1)) = 1))
      (reducedLeft (edgeSign w) k) = w := by
  let u := reducedLeft (edgeSign w) k
  let p := decide (edgeSign w 0 = 1)
  let q := decide (edgeSign w (2*(edges k+1)) = 1)
  have heven (j : ℕ) (hj : j < edges k+1) : sign (walk u p j) = edgeSign w (2*j) := by
    induction j with
    | zero => exact sign_of_decide (edgeSign_sign _ _)
    | succ j ih =>
      have hj' : j < edges k := by omega
      have hr := raw_reduced_left (edgeSign w) hc ⟨j, hj'⟩
      simp only [walk, dite_eq_left hj', sign_mul_sign, ih (by omega)]
      have hu : sign (u ⟨j, hj'⟩) = reducedSign (edgeSign w) j :=
        sign_of_decide (reducedSign_sign _ (edgeSign_sign _) _)
      rw [hu, hr]
      rcases edgeSign_sign w (2*j) with hn | hn <;> simp [hn]
  apply word_eq_of_left k a _ w (reconstruct_mirror k a p q u) hm
  intro e he
  by_cases hcenter : e = 2*(edges k+1)
  · rw [hcenter, reconstruct_center]
    exact sign_of_decide (edgeSign_sign _ _)
  by_cases hpar : e%2=0
  · rw [show e = 2*(e/2) from by omega, reconstruct_even _ _ _ _ _ _ (by omega), heven _ (by omega)]
  · rw [show e = 2*(e/2)+1 from by omega, reconstruct_odd _ _ _ _ _ _ (by omega),
      heven _ (by omega), hc _ (by omega)]


@[simp] theorem polynomial_eq_signed (k : ℕ) (w : OrderedWord (k+3)) :
    polynomial w = signed (edgeSign w) 0 (4*(edges k+1)+3) := by
  have h := ordered_size k
  unfold polynomial matchingPolynomial
  rw [show 2^(k+3)-1 = 4*(edges k+1)+3 by omega]

theorem polynomial_of_nilpotent_of_pairCancellation (k : ℕ) (a : Bool) (w : OrderedWord (k+3))
    (hm : QuadraticMirror (edgeSign w) (edges k+1) a)
    (hc : PairCancellation (edgeSign w) (edges k+1))
    (hn : reducedLeft (edgeSign w) k ∈ nilpotentFamily k) :
    polynomial w =
      1 + C (if a then 2*edgeSign w (2*(edges k+1)) else 0) * X +
      C (2 * reducedSign (edgeSign w) (edges k)) * X^2 := by
  let s := edgeSign w
  let r := edges k+1
  let b := decide (reducedSign s (edges k) = 1)
  have hr : r%2=1 := by cases k with | zero => decide | succ k => simp only [r, edges]; omega
  have h := pair_cancellation_polynomial s r a hm hr hc
  dsimp only at h
  have hf : fold true (reducedLeft s k) b ∈ antiFoldFamily k b :=
    ⟨reducedLeft s k, hn, rfl⟩
  have hR := (reduced_matching_eq s k a (edgeSign_sign w) hm).trans
    (matching_antiFoldFamily k b hf)
  have hT := (reducedLeft_matching s k (edgeSign_sign w)).trans (matching_nilpotentFamily k hn)
  have hb : sign b = reducedSign s (edges k) :=
    sign_of_decide (reducedSign_sign s (edgeSign_sign w) _)
  rw [polynomial_eq_signed]
  change signed s 0 (4*r+3) = _
  rw [h, hR, hT]
  simp only [one_comp, mul_one, add_comp, C_mul_comp, X_comp, hb, s, r]
  ring

private theorem modFourLabel_of_pair_nilt (k : ℕ) (a : Bool) (w : OrderedWord (k+3))
    (hm : QuadraticMirror (edgeSign w) (edges k+1) a)
    (hc : PairCancellation (edgeSign w) (edges k+1))
    (hn : reducedLeft (edgeSign w) k ∈ nilpotentFamily k) :
    ModFourLabel (edgeSign w) (k+3) a true false := by
  unfold ModFourLabel
  change (polynomial w).map _ = _
  rw [polynomial_of_nilpotent_of_pairCancellation k a w hm hc hn, label_form]
  have hm1 : (Int.castRingHom (ZMod 4)) (2 * 1) = 2 := by decide
  have hm2 : (Int.castRingHom (ZMod 4)) (2 * (-1)) = 2 := by decide
  have hm3 : (Int.castRingHom (ZMod 4)) (2 : ℤ) = 2 := by decide
  rcases edgeSign_sign w (2*(edges k+1)) with hs | hs <;>
    rcases reducedSign_sign (edgeSign w) (edgeSign_sign w) (edges k) with hb | hb <;>
    cases a <;> simp only [hs, hb, ite_false, ite_true, Bool.false_eq_true, bit,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, map_C, map_X,
      Nat.cast_zero, Nat.cast_one, map_zero, mul_zero, zero_mul, mul_one, add_zero, hm1, hm2, hm3]

/-- Exactly the ordered degree-two words in the given label whose left pairs cancel. -/
theorem card_paired_degree_two (k : ℕ) (a : Bool) :
    Nat.card {w : OrderedWord (k+3) //
      ModFourLabel (edgeSign w) (k+3) a true false ∧
      (polynomial w).natDegree = 2 ∧ PairCancellation (edgeSign w) (edges k+1)} = 2^(k+2) := by
  let T := {w : OrderedWord (k+3) //
      ModFourLabel (edgeSign w) (k+3) a true false ∧
      (polynomial w).natDegree = 2 ∧ PairCancellation (edgeSign w) (edges k+1)}
  let f : (Bool × Bool × nilpotentFamily k) → T := fun ⟨p,q,u⟩ => by
    let w := reconstruct k a p q u
    have hm := reconstruct_mirror k a p q u
    have hc := reconstruct_cancels k a p q u
    have hn : reducedLeft (edgeSign w) k ∈ nilpotentFamily k := by
      change reducedLeft (edgeSign (reconstruct k a p q u)) k ∈ _
      rw [reconstruct_reduced]
      exact u.2
    refine ⟨w, modFourLabel_of_pair_nilt k a w hm hc hn, ?_, hc⟩
    rw [polynomial_eq_signed]
    exact (signed_degree_two_iff_nilpotent_of_pairCancellation _ k a
      (edgeSign_sign w) hm hc).2 hn
  have hpos : 0 < edges k+1 := Nat.succ_pos _
  have hinj : Function.Injective f := by
    intro ⟨p,q,u⟩ ⟨p',q',u'⟩ h
    have hw : reconstruct k a p q u = reconstruct k a p' q' u' := congrArg Subtype.val h
    have hp := congrArg (fun w => edgeSign w (2*0)) hw
    rw [reconstruct_even _ _ _ _ _ _ hpos, reconstruct_even _ _ _ _ _ _ hpos] at hp
    have hq := congrArg (fun w => edgeSign w (2*(edges k+1))) hw
    rw [reconstruct_center, reconstruct_center] at hq
    have hu := congrArg (fun w => reducedLeft (edgeSign w) k) hw
    rw [reconstruct_reduced, reconstruct_reduced] at hu
    exact Prod.ext (sign_injective hp) (Prod.ext (sign_injective hq) (Subtype.ext hu))
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hl, hd, hc⟩
    have hm := quadraticMirror_of_label _ k a (fun e _ => edgeSign_sign w e) hl
    have hn : reducedLeft (edgeSign w) k ∈ nilpotentFamily k := by
      rw [polynomial_eq_signed] at hd
      exact (signed_degree_two_iff_nilpotent_of_pairCancellation _ k a
        (edgeSign_sign w) hm hc).1 hd
    exact ⟨(decide (edgeSign w 0 = 1), decide (edgeSign w (2*(edges k+1)) = 1), ⟨_, hn⟩),
      Subtype.ext (reconstruct_complete k a w hm hc)⟩
  change Nat.card T = _
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, card_nilpotentFamily,
    show k+2=2+k by omega, pow_add]
  omega


end BlattnerOrdered

end
