/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticFold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticFold
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Quadratic Fold for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCorlessMatrix
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

section

open Polynomial BlattnerContinuants BlattnerBounds BlattnerDefects
open BlattnerAffine.Cubic

namespace BlattnerAffine

/-- For the (x^2) label, the relative flips preserve the reduced pair
products and either preserve or reverse the left reflection. -/
theorem quadratic_false_flip_constraints
    (s r : ℕ → ℤ) (K : ℕ) (hK : 7 ≤ K)
    (hs : EdgeSigns s K) (hr : EdgeSigns r K)
    (hsL : ModFourLabel s K false true false) (hrL : ModFourLabel r K false true false)
    (hsC : s (halfSize K-2) = 1) (hrC : r (halfSize K-2) = 1)
    (hd : (matchingPolynomial s K).natDegree ≤ 3)
    (hrD : (matchingPolynomial r K).natDegree ≤ 2) :
    let L := halfSize K
    let z : ℕ → F := fun e => (bit (negativeBit s e) : F) + (bit (negativeBit r e) : F)
    (∀ e, e < L-2 → z e + z (L-3-e) = total L z) ∧
    (∀ j, j < L/4-1 → z (4*j+1) + z (4*j+2) + z (4*j+3) + z (4*j+4) = 0) := by
  dsimp only
  let G := 2^(K-3)
  let L := halfSize K
  let z : ℕ → F := fun e => (bit (negativeBit s e) : F) + (bit (negativeBit r e) : F)
  let D := matchingPolynomial s K
  let R := matchingPolynomial r K
  let p : F := (((D.coeff 1 - R.coeff 1) / 4 : ℤ) : F)
  let q : F := (((D.coeff 2 - R.coeff 2) / 4 : ℤ) : F)
  have hL : L = 4*G := by
    unfold L halfSize G
    rw [show K-1 = 2+(K-3) by omega, pow_add]
    rfl
  have hG : 0 < G := Nat.two_pow_pos _
  have h₈ := quadratic_false_coeff_three_dvd_eight s K hK hs hsL hd
  have hγ : ((D.coeff 3 / 4 : ℤ) : F) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by dsimp [D]; omega)
  have hpref : QuadraticPrefixes L false z p q 0 := by
    intro u hu hU
    have hh := (quadratic_prefix_of_reference s r K (by omega) false hs hr hsL hrL hsC hrC hd hrD
      (quadratic_column_formula K false (by omega)) u hu hU).2
    change (u%4=2 → prefixSum L z (L-u) + total L z + pairedPrefix L z (u/2) = q) ∧
      (u%4=0 → pairedPrefix L z u + pairedPrefix L z (u/2) = 0) ∧
      (u%2=1 → false=true → midResidues L z + total L z + prefixSum L z (L-u) =
        p + ((D.coeff 3 / 4 : ℤ) : F) * oddCubicSupport u) ∧
      (u%2=1 → false=false → midResidues L z + pairedPrefix L z u =
        p + ((D.coeff 3 / 4 : ℤ) : F) * oddCubicSupport u) at hh
    rwa [hγ] at hh
  have hpref' : QuadraticPrefixes (4*G) false z p q 0 := hL ▸ hpref
  obtain ⟨hu, hi⟩ := zero_cubic_prefixes G hG z p q hpref'
  rw [← hL] at hu hi
  change (∀ e, e < L-2 → z e + z (L-3-e) = total L z) ∧
    (∀ j, j < L/4-1 → z (4*j+1) + z (4*j+2) + z (4*j+3) + z (4*j+4) = 0)
  constructor
  · intro e he
    have hh := hi (e+1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel, show L-2-(e+1)=L-3-e by omega] at hh
  · intro j hj
    have normalize (u : ℕ) (hu₀ : 0 < u) (hu₁ : u < L-1) :
        prefixSum L z (u+1) - prefixSum L z u = z (u-1) := by
      rw [prefix_succ L z u hu₀ hu₁, add_sub_cancel_left]
    have h₂ := normalize (4*j+2) (by omega) (by omega)
    have h₃ := normalize (4*j+3) (by omega) (by omega)
    have h₄ := normalize (4*j+4) (by omega) (by omega)
    have h₅ := normalize (4*j+5) (by omega) (by omega)
    have h₂' : prefixSum L z (4*j+3) - prefixSum L z (4*j+2) = z (4*j+1) := by
      simpa only [show 4*j+2+1=4*j+3 by omega, show 4*j+2-1=4*j+1 by omega] using h₂
    have h₃' : prefixSum L z (4*j+4) - prefixSum L z (4*j+3) = z (4*j+2) := by
      simpa only [show 4*j+3+1=4*j+4 by omega, show 4*j+3-1=4*j+2 by omega] using h₃
    have h₄' : prefixSum L z (4*j+5) - prefixSum L z (4*j+4) = z (4*j+3) := by
      simpa only [show 4*j+4+1=4*j+5 by omega, show 4*j+4-1=4*j+3 by omega] using h₄
    have h₅' : prefixSum L z (4*j+6) - prefixSum L z (4*j+5) = z (4*j+4) := by
      simpa only [show 4*j+5+1=4*j+6 by omega, show 4*j+5-1=4*j+4 by omega] using h₅
    rw [← h₂', ← h₃', ← h₄', ← h₅']
    calc
      _ = prefixSum L z (4*j+6) - prefixSum L z (4*j+2) := by abel
      _ = 0 := by rw [hu (4*j+6) (by omega) (by omega) (by omega),
          hu (4*j+2) (by omega) (by omega) (by omega), sub_self]

end BlattnerAffine

end

section

namespace BlattnerMod16

noncomputable section

open Polynomial
open scoped BigOperators

/-- Coefficient (i+1) determines the weight of column (X^{i+1}q_i)
after the weights at smaller indices have vanished. -/
theorem triangular {n : ℕ} (a : ℕ → ZMod 2) (q : ℕ → Polynomial (ZMod 2))
    (hconst : ∀ i < n, (q i).coeff 0 = 1)
    (hzero : ∀ d, 0 < d →
      (∑ i ∈ Finset.range n, C (a i) * (X ^ (i + 1) * q i)).coeff d = 0) :
    ∀ i < n, a i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have h := hzero (i + 1) (by omega)
    rw [finsetSum_coeff, Finset.sum_eq_single i] at h
    · have hcoeff := coeff_X_pow_mul (q i) (i+1) 0
      rw [zero_add, hconst i hi] at hcoeff
      simpa [hcoeff] using h
    · intro j hj hji
      have hj' := Finset.mem_range.mp hj
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · simp [ih j hlt hj']
      · simp [coeff_X_pow_mul', show ¬ j + 1 ≤ i + 1 by omega]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hi)).elim

/-- Unsigned matching polynomial of a path on (n) vertices, over `ZMod 2`. -/
def unsignedPath : ℕ → Polynomial (ZMod 2)
  | 0 => 1
  | 1 => 1
  | n + 2 => unsignedPath (n + 1) + X * unsignedPath n

@[simp] theorem unsignedPath_coeff_zero (n : ℕ) : (unsignedPath n).coeff 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [unsignedPath]
    | 1 => simp [unsignedPath]
    | n + 2 =>
      rw [unsignedPath, coeff_add, ih (n + 1) (by omega)]
      simp

/-- `eps k` is the integer `ε` at site (2k+1) of the left half.
The paper's summation index is (j=c-1-i). -/
def readout (c : ℕ) (eps : ℕ → ℤ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (c - 1),
    C ((eps (c - 2 - i) : ZMod 2) + (eps (c - 1 - i) : ZMod 2)) *
      (X ^ (i + 1) * unsignedPath (c - 2 - i) ^ 2)

/-- Equation (5), with the binary coefficient lifted to its representative
(0) or (1) before multiplying by (8) in `ZMod 16`. -/
def Mod16Identity (D : Polynomial ℤ) (c : ℕ) (eps : ℕ → ℤ) : Prop :=
  ∀ d : ℕ, 0 < d →
    (D.coeff (4 * d + 3) : ZMod 16) =
      8 * (((readout c eps).coeff d).val : ZMod 16)

private theorem eight_mul_bit_eq_zero (b : ZMod 2) :
    (8 : ZMod 16) * (b.val : ZMod 16) = 0 ↔ b = 0 := by
  exact (by decide : ∀ a : ZMod 2, (8 : ZMod 16) * (a.val : ZMod 16) = 0 ↔ a = 0) b

theorem adjacent_bits_eq_of_readout_zero {c : ℕ} (eps : ℕ → ℤ)
    (hzero : ∀ d, 0 < d → (readout c eps).coeff d = 0) :
    ∀ k, k + 1 < c → (eps k : ZMod 2) = (eps (k + 1) : ZMod 2) := by
  have h := triangular
    (fun i => (eps (c - 2 - i) : ZMod 2) + (eps (c - 1 - i) : ZMod 2))
    (fun i => unsignedPath (c - 2 - i) ^ 2)
    (fun i _ => by simp [pow_two, mul_coeff_zero]) hzero
  intro k hk
  have hz := h (c - 2 - k) (by omega)
  have h₁ : c - 2 - (c - 2 - k) = k := by omega
  have h₂ : c - 1 - (c - 2 - k) = k + 1 := by omega
  rw [h₁, h₂] at hz
  have hbit : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact hbit _ _ hz

theorem all_odd_bits_eq_of_mod16 {D : Polynomial ℤ} {c : ℕ} {eps : ℕ → ℤ}
    (hdeg : D.natDegree ≤ 3) (hidentity : Mod16Identity D c eps)
    (hreflect : ∀ k, k < c → eps (2 * c - 1 - k) = -eps k) :
    ∀ k, k < 2 * c → (eps k : ZMod 2) = (eps 0 : ZMod 2) := by
  have hzero (d : ℕ) (hd : 0 < d) : (readout c eps).coeff d = 0 := by
    have hc : D.coeff (4 * d + 3) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    apply (eight_mul_bit_eq_zero _).mp
    exact (hidentity d hd).symm.trans (by rw [hc, Int.cast_zero])
  have hadj := adjacent_bits_eq_of_readout_zero eps hzero
  have hleft (k : ℕ) (hk : k < c) : (eps k : ZMod 2) = (eps 0 : ZMod 2) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hadj k hk).symm.trans (ih (by omega))
  intro k hk
  by_cases h : k < c
  · exact hleft k h
  · have hr : 2 * c - 1 - k < c := by omega
    have hindex : 2 * c - 1 - (2 * c - 1 - k) = k := by omega
    have hneg : ∀ a : ZMod 2, -a = a := by decide
    rw [← hindex, hreflect _ hr, Int.cast_neg, hneg, hleft _ hr]

def oddDefectCount (c : ℕ) (eps : ℕ → ℤ) : ℕ :=
  ((Finset.range (2 * c)).filter fun k => eps k ≠ 0).card

theorem oddDefectCount_eq_zero_or_full {c : ℕ} {eps : ℕ → ℤ}
    (hsigns : ∀ k, k < 2 * c → eps k = 0 ∨ eps k = 1 ∨ eps k = -1)
    (hbits : ∀ k, k < 2 * c → (eps k : ZMod 2) = (eps 0 : ZMod 2)) :
    oddDefectCount c eps = 0 ∨ oddDefectCount c eps = 2 * c := by
  have hdetect (k : ℕ) (hk : k < 2 * c) : (eps k : ZMod 2) = 0 ↔ eps k = 0 := by
    rcases hsigns k hk with h | h | h <;> rw [h] <;> decide
  by_cases h : (eps 0 : ZMod 2) = 0
  · left
    unfold oddDefectCount
    rw [Finset.filter_false_of_mem]
    · simp
    · intro k hk hne
      exact hne ((hdetect k (Finset.mem_range.mp hk)).mp ((hbits k (Finset.mem_range.mp hk)).trans h))
  · right
    unfold oddDefectCount
    rw [Finset.filter_true_of_mem, Finset.card_range]
    intro k hk he
    exact h ((hbits k (Finset.mem_range.mp hk)).symm.trans ((hdetect k (Finset.mem_range.mp hk)).mpr he))

theorem oddDefectCount_eq_zero_of_mod16 {D : Polynomial ℤ} {c N : ℕ} {eps : ℕ → ℤ}
    (hdeg : D.natDegree ≤ 3) (hidentity : Mod16Identity D c eps)
    (hreflect : ∀ k, k < c → eps (2 * c - 1 - k) = -eps k)
    (hsigns : ∀ k, k < 2 * c → eps k = 0 ∨ eps k = 1 ∨ eps k = -1)
    (hcount : oddDefectCount c eps ≤ N) (hsparse : N ≤ 6) (hsize : 6 < 2 * c) :
    oddDefectCount c eps = 0 := by
  rcases oddDefectCount_eq_zero_or_full hsigns
    (all_odd_bits_eq_of_mod16 hdeg hidentity hreflect) with h | h
  · exact h
  · omega


end

end BlattnerMod16

end

section

namespace BlattnerMod16

noncomputable section

open Polynomial

section Path

variable {R : Type*} [CommRing R]

/-- The product on the edge from site `i` to site `i+1`, including (X). -/
def edge (p : ℕ → R) (i : ℕ) : Polynomial R := C (p i) * X

/-- Unit-diagonal path continuant on `n` sites starting at site `a`.
Site and edge indices are zero based. -/
def path (p : ℕ → R) (a : ℕ) : ℕ → Polynomial R
  | 0 => 1
  | 1 => 1
  | n + 2 => path p a (n + 1) - edge p (a + n) * path p a n

attribute [simp] path.eq_1 path.eq_2

theorem path_step (p : ℕ → R) (a n : ℕ) :
    path p a (n + 2) = path p a (n + 1) - edge p (a + n) * path p a n := rfl

theorem path_left (p : ℕ → R) (a n : ℕ) :
    path p a (n + 2) = path p (a + 1) (n + 1) - edge p a * path p (a + 2) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [path_step]
    | 1 => simp [path_step]; ring
    | n + 2 =>
      conv_lhs => rw [path_step, ih (n + 1) (by omega), ih n (by omega)]
      conv_rhs => rw [path_step p (a + 1) (n + 1), path_step p (a + 2) n]
      rw [show a + (n + 2) = a + 1 + (n + 1) by omega,
        show a + 1 + (n + 1) = a + 2 + n by omega]
      ring

/-- Joining two nonempty intervals across their common edge. -/
theorem path_join (p : ℕ → R) (a l r : ℕ) :
    path p a (l + 1 + (r + 1)) =
      path p a (l + 1) * path p (a + l + 1) (r + 1) -
        edge p (a + l) * path p a l * path p (a + l + 2) r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [show l + 1 + (0 + 1) = l + 2 by omega, path_step]
    | 1 =>
      rw [show l + 1 + (1 + 1) = (l + 1) + 2 by omega, path_step,
        show l + 1 + 1 = l + 1 + (0 + 1) by omega, ih 0 (by omega)]
      simp [path_step, Nat.add_assoc]
      ring
    | r + 2 =>
      rw [show l + 1 + (r + 2 + 1) = (l + 1 + (r + 1)) + 2 by omega, path_step,
        show l + 1 + (r + 1) + 1 = l + 1 + ((r + 1) + 1) by omega,
        ih (r + 1) (by omega), ih r (by omega),
        path_step p (a + l + 1) (r + 1), path_step p (a + l + 2) r]
      rw [show a + (l + 1 + (r + 1)) = a + l + 1 + (r + 1) by omega,
        show a + l + 1 + (r + 1) = a + l + 2 + r by omega]
      ring

theorem path_congr (p q : ℕ → R) (a b n : ℕ)
    (h : ∀ i, i + 1 < n → p (a + i) = q (b + i)) :
    path p a n = path q b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      rw [path_step, path_step, ih (n + 1) (by omega) (fun i hi => h i (by omega)),
        ih n (by omega) (fun i hi => h i (by omega)), edge, edge, h n (by omega)]

theorem path_reverse (p q : ℕ → R) (a b n : ℕ)
    (h : ∀ i, i + 1 < n → q (b + i) = p (a + (n - 2 - i))) :
    path p a n = path q b n := by
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      rw [path_step, path_left, ih (n + 1) (by omega) a (b + 1),
        ih n (by omega) a (b + 2)]
      · have he := h 0 (by omega)
        simp at he
        simp [edge, he]
      · intro i hi
        rw [show b + 2 + i = b + (i + 2) by omega, h (i + 2) (by omega)]
        congr 2
        omega
      · intro i hi
        rw [show b + 1 + i = b + (i + 1) by omega, h (i + 1) (by omega)]
        congr 2
        omega

/-- The determinant factors across a deleted site. -/
def deletion (p : ℕ → R) (n j : ℕ) : Polynomial R :=
  path p 0 j * path p (j + 1) (n - (j + 1))

/-- Continuant with the last site removed from the tail after site `j`.
At tail length zero this is the double-deletion boundary value. -/
def tailWithoutLast (p : ℕ → R) (j : ℕ) : ℕ → Polynomial R
  | 0 => 0
  | k + 1 => path p (j + 1) k

/-- Product of the edges used by the endpoint recurrence. -/
def edgeProduct (p : ℕ → R) (j : ℕ) : ℕ → Polynomial R
  | 0 => 1
  | k + 1 => edge p (j + k) * edgeProduct p j k

/-- The endpoint difference in the deletion calculation. The deleted site is
`j`, and `k` is the number of sites strictly between that site and the
center, counting the final site of the left block when present. -/
theorem endpoint_difference (p : ℕ → R) (j k : ℕ) :
    tailWithoutLast p j k * path p 0 (j + 1 + k) -
      path p (j + 1) k * path p 0 (j + k) =
      -(edgeProduct p j k * path p 0 j) := by
  induction k with
  | zero => simp [tailWithoutLast, edgeProduct]
  | succ k ih =>
    have hp := path_step p 0 (j + k)
    simp only [zero_add] at hp
    rw [show j + 1 + (k + 1) = j + k + 2 by omega, hp,
      show j + k + 1 = j + 1 + k by omega]
    change path p (j + 1) k * _ - path p (j + 1) (k + 1) * _ = _
    have ht : path p (j + 1) (k + 1) =
        path p (j + 1) k - edge p (j + k) * tailWithoutLast p j k := by
      cases k with
      | zero => simp [tailWithoutLast]
      | succ k =>
        rw [path_step]
        simp [tailWithoutLast, Nat.add_assoc, Nat.add_comm 1 k]
    rw [ht, edgeProduct, show j + (k + 1) = j + 1 + k by omega]
    calc
      _ = edge p (j + k) * (tailWithoutLast p j k * path p 0 (j + 1 + k) -
          path p (j + 1) k * path p 0 (j + k)) := by ring
      _ = _ := by rw [ih]; ring

/-- A center with (n) sites on each side. The right block mirrors the
left block, and its central edge has the opposite weight. -/
def centered (p : ℕ → R) (b : R) (n : ℕ) (i : ℕ) : R :=
  if i + 1 < n then p i
  else if i + 1 = n then b
  else if i = n then -b
  else p (2 * n - 1 - i)

theorem path_center_expand (p : ℕ → R) (j k r : ℕ) :
    path p (j + 1) (k + 1 + (r + 1)) =
      path p (j + 1) k *
        (path p (j + 1 + k + 1) (r + 1) -
          edge p (j + 1 + k) * path p (j + 1 + k + 2) r) -
      edge p (j + k) * tailWithoutLast p j k * path p (j + 1 + k + 1) (r + 1) := by
  cases k with
  | zero =>
    simpa [tailWithoutLast, Nat.add_assoc, show 1 + (r + 1) = r + 2 by omega] using
      path_left p (j + 1) r
  | succ k =>
    rw [show (k + 1) + 1 + (r + 1) = k + 1 + ((r + 1) + 1) by omega,
      path_join, path_left p (j + 1 + k + 1) r]
    simp only [tailWithoutLast]
    rw [show j + 1 + (k + 1) = j + 1 + k + 1 by omega,
      show j + (k + 1) = j + 1 + k by omega,
      show j + 1 + k + 2 = j + 1 + k + 1 + 1 by omega]

theorem deletion_reverse (p q : ℕ → R) (n j : ℕ) (hj : j < n)
    (h : ∀ i, i + 1 < n → q i = p (n - 2 - i)) :
    deletion p n j = deletion q n (n - 1 - j) := by
  unfold deletion
  have hl : path p 0 j = path q (n - 1 - j + 1) j := by
    apply path_reverse
    intro i hi
    rw [h _ (by omega)]
    congr 1
    omega
  have hr : path p (j + 1) (n - (j + 1)) = path q 0 (n - (j + 1)) := by
    apply path_reverse
    intro i hi
    rw [zero_add, h _ (by omega)]
    congr 1
    omega
  rw [show n - 1 - j = n - (j + 1) by omega, show n - (n - (j + 1) + 1) = j by omega]
  rw [hl, hr, show n - 1 - j + 1 = n - (j + 1) + 1 by omega, mul_comm]

private theorem centered_reverses (p : ℕ → R) (b : R) (n i : ℕ) (hi : i < 2 * n) :
    centered p (-b) n i = centered p b n (2 * n - 1 - i) := by
  unfold centered
  split_ifs <;> first | rfl | (congr 1; omega) | simp

/-- Center expansion for deleting a site in the left block. -/
theorem deletion_centered_left (p : ℕ → R) (b : R) (j k : ℕ) :
    let n := j + 1 + k
    deletion (centered p b n) (2 * n + 1) j =
      path p 0 j *
        (path p (j + 1) k * (path p 0 n + C b * X * path p 0 (n - 1)) -
          C b * X * tailWithoutLast p j k * path p 0 n) := by
  dsimp only
  let n := j + 1 + k
  let q := centered p b n
  change deletion q (2 * n + 1) j = _
  have hn : n = j + 1 + k := rfl
  have hleft (a m : ℕ) (ham : a + m ≤ n) : path q a m = path p a m := by
    apply path_congr
    intro i hi
    exact ite_eq_left (show a + i + 1 < n by omega)
  have htail : tailWithoutLast q j k = tailWithoutLast p j k := by
    cases k with
    | zero => rfl
    | succ k => exact hleft (j + 1) k (by omega)
  have hright : path q (n + 1) n = path p 0 n := by
    symm
    apply path_reverse
    intro i hi
    change centered p b n (n + 1 + i) = _
    simp [centered, show ¬ n + 1 + i + 1 < n by omega,
      show n + 1 + i + 1 ≠ n by omega, show n + 1 + i ≠ n by omega,
      show 2 * n - 1 - (n + 1 + i) = 0 + (n - 2 - i) by omega]
  have hright' : path q (n + 2) (n - 1) = path p 0 (n - 1) := by
    symm
    apply path_reverse
    intro i hi
    change centered p b n (n + 2 + i) = _
    simp [centered, show ¬ n + 2 + i + 1 < n by omega,
      show n + 2 + i + 1 ≠ n by omega, show n + 2 + i ≠ n by omega,
      show 2 * n - 1 - (n + 2 + i) = 0 + (n - 1 - 2 - i) by omega]
  have hb₁ : edge q (j + k) = C b * X := by
    simp [edge, q, centered, show j + k + 1 = n by omega]
  have hb₂ : edge q (j + 1 + k) = -(C b * X) := by
    simp [edge, q, centered, ← hn]
  unfold deletion
  rw [show 2 * n + 1 - (j + 1) = k + 1 + ((n - 1) + 1) by omega,
    path_center_expand, hleft 0 j (by omega), hleft (j + 1) k (by omega), htail, hb₁, hb₂,
    show j + 1 + k + 1 = n + 1 by omega, show j + 1 + k + 2 = n + 2 by omega,
    show n - 1 + 1 = n by omega, hright, hright']
  ring

/-- Exact signed identity for the two reflected vertex deletions, prior to
reducing the edge signs modulo two. The deletion site in the paper is `j+1`. -/
theorem deletion_difference (p : ℕ → R) (b : R) (j k : ℕ) :
    let n := j + 1 + k
    let q := centered p b n
    deletion q (2 * n + 1) j - deletion q (2 * n + 1) (2 * n - j) =
      2 * (C b * X) * edgeProduct p j k * path p 0 j ^ 2 := by
  dsimp only
  let n := j + 1 + k
  have hrev := deletion_reverse (centered p (-b) n) (centered p b n) (2 * n + 1) j
    (by dsimp [n]; omega) (fun i hi => by
      have h := centered_reverses p (-b) n i (by omega)
      rw [show 2 * n + 1 - 2 - i = 2 * n - 1 - i by omega]
      simpa only [neg_neg] using h)
  rw [show 2 * n + 1 - 1 - j = 2 * n - j by omega] at hrev
  rw [← hrev, deletion_centered_left, deletion_centered_left, map_neg]
  have he := endpoint_difference p j k
  rw [show j + k = j + 1 + k - 1 by omega] at he
  calc
    _ = -(2 * (C b * X) * path p 0 j) *
          (tailWithoutLast p j k * path p 0 (j + 1 + k) -
            path p (j + 1) k * path p 0 (j + 1 + k - 1)) := by ring
    _ = _ := by rw [he]; ring

end Path

theorem path_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : ℕ → R) (a n : ℕ) :
    (path p a n).map f = path (fun i => f (p i)) a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      simp only [path_step, Polynomial.map_sub, Polynomial.map_mul, edge, map_C, map_X,
        ih (n + 1) (by omega), ih n (by omega)]

theorem deletion_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : ℕ → R) (b : R) (n j : ℕ) :
    (deletion (centered p b n) (2 * n + 1) j).map f =
      deletion (centered (fun i => f (p i)) (f b) n) (2 * n + 1) j := by
  have h : (fun i => f (centered p b n i)) = centered (fun i => f (p i)) (f b) n := by
    funext i
    unfold centered
    split_ifs <;> simp
  simp only [deletion, Polynomial.map_mul, path_map, h]

private def mod2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)

theorem unsignedPath_eq_path (n : ℕ) :
    path (fun _ => (1 : ZMod 2)) 0 n = unsignedPath n := by
  have hn : -(1 : ZMod 2) = 1 := by decide
  have neg_one : -(1 : Polynomial (ZMod 2)) = 1 := by
    simpa only [C_1, map_neg] using congrArg (C : ZMod 2 → Polynomial (ZMod 2)) hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      rw [path_step, unsignedPath, ih (n + 1) (by omega), ih n (by omega), edge, C_1,
        one_mul, sub_eq_add_neg]
      congr 1
      calc
        _ = -(1 : Polynomial (ZMod 2)) * (X * unsignedPath n) := by ring
        _ = _ := by rw [neg_one, one_mul]

private theorem path_map_mod2 (p : ℕ → ZMod 4) (j : ℕ)
    (h : ∀ i, i + 1 < j → mod2 (p i) = 1) :
    (path p 0 j).map mod2 = unsignedPath j := by
  rw [path_map, ← unsignedPath_eq_path j]
  apply path_congr
  simpa only [zero_add] using h

private theorem edgeProduct_map_mod2 (p : ℕ → ZMod 4) (j k : ℕ)
    (h : ∀ i < k, mod2 (p (j + i)) = 1) :
    (edgeProduct p j k).map mod2 = X ^ k := by
  induction k with
  | zero => simp [edgeProduct]
  | succ k ih =>
    simp only [edgeProduct, Polynomial.map_mul, edge, map_C, map_X, h k (by omega), C_1,
      one_mul, ih (fun i hi => h i (by omega)), pow_succ']

private theorem double_eq_of_map_mod2_eq {P Q : Polynomial (ZMod 4)}
    (h : P.map mod2 = Q.map mod2) : 2 * P = 2 * Q := by
  have hd : ∀ a b : ZMod 4, mod2 a = mod2 b → 2 * a = 2 * b := by decide
  ext d
  have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff d) h
  simp only [coeff_map] at hc
  simpa only [coeff_ofNat_mul] using hd _ _ hc

/-- The paper's reflected deletion column modulo four. For site `j+1`
and (c=j+k+2), its lowest exponent is (k+1=c-(j+1)). -/
theorem deletion_difference_mod4 (p : ℕ → ℤ) (b : ℤ) (j k : ℕ)
    (hleft : ∀ i, i + 1 < j + 1 + k → p i = 1 ∨ p i = -1)
    (hb : b = 1 ∨ b = -1) :
    let n := j + 1 + k
    let q := centered p b n
    (deletion q (2 * n + 1) j - deletion q (2 * n + 1) (2 * n - j)).map
        (Int.castRingHom (ZMod 4)) =
      2 * (X ^ (k + 1) * path (fun _ => (1 : ZMod 4)) 0 j ^ 2) := by
  let p₄ (i : ℕ) : ZMod 4 := p i
  have hp (i : ℕ) (hi : i + 1 < j + 1 + k) : mod2 (p₄ i) = 1 := by
    rcases hleft i hi with h | h <;> simp [p₄, h]
  have hb₂ : mod2 (b : ZMod 4) = 1 := by
    rcases hb with h | h <;> simp [h]
  dsimp only
  rw [Polynomial.map_sub, deletion_map, deletion_map]
  change deletion (centered p₄ (b : ZMod 4) _) _ _ -
    deletion (centered p₄ (b : ZMod 4) _) _ _ = _
  have he := deletion_difference p₄ (b : ZMod 4) j k
  dsimp only at he
  rw [he, mul_assoc, mul_assoc]
  apply double_eq_of_map_mod2_eq
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, hb₂, C_1, one_mul,
    edgeProduct_map_mod2 p₄ j k (fun i hi => hp (j + i) (by omega)),
    path_map_mod2 p₄ j (fun i hi => hp i (by omega)),
    path_map_mod2 (fun _ => 1) j (fun _ _ => map_one mod2), pow_succ', mul_assoc]



open scoped BigOperators

/-- The two reflected deletion polynomials for a site in the left block. -/
def deletionColumn (p : ℕ → ℤ) (b : ℤ) (n j : ℕ) : Polynomial ℤ :=
  deletion (centered p b n) (2 * n + 1) j -
    deletion (centered p b n) (2 * n + 1) (2 * n - j)

/-- Pair contribution in (10) after the central summand has been removed.
The summation is in order of increasing lowest exponent. -/
def pairedDeletionSum (p : ℕ → ℤ) (b : ℤ) (n : ℕ) (ξ : ℕ → ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range n, C (ξ (n - 1 - i)) * deletionColumn p b n (n - 1 - i)

private def liftMinusFour : ZMod 4 →+ ZMod 16 where
  toFun a := -4 * (a.val : ZMod 16)
  map_zero' := by decide
  map_add' := by decide

private def liftEight : ZMod 2 →+ ZMod 16 where
  toFun a := 8 * (a.val : ZMod 16)
  map_zero' := by decide
  map_add' := by decide

private theorem liftMinusFour_int (a : ℤ) :
    liftMinusFour (a : ZMod 4) = -4 * (a : ZMod 16) := by
  let q : ℤ := (a : ZMod 4).val
  have hmod : a % 4 = q % 4 :=
    (ZMod.intCast_eq_intCast_iff' a q 4).mp ((ZMod.natCast_zmod_val (a : ZMod 4)).symm)
  have h : ((-4 * q : ℤ) : ZMod 16) = ((-4 * a : ℤ) : ZMod 16) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 16).mpr (by omega)
  change -4 * (((a : ZMod 4).val : ℕ) : ZMod 16) = _
  simpa only [q, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast] using h

/-- The parity of the Schur diagonal coefficient `ξ` drops the signed
edge factors. -/
theorem xi_mod2 (s t u v : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (↑(s * u + t * v) : ZMod 2) = (u : ZMod 2) + (v : ZMod 2) := by
  have hsign (z : ℤ) (hz : z = 1 ∨ z = -1) : (z : ZMod 2) = 1 := by
    rcases hz with h | h <;> rw [h] <;> decide
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, hsign _ hs, hsign _ ht, one_mul, one_mul]

/-- The paired, noncentral terms of (10) imply (5). The preceding Schur
coefficient expansion is the hypothesis `hcoeff`. -/
theorem mod16Identity_of_paired_expansion {D : Polynomial ℤ} {n : ℕ}
    (p : ℕ → ℤ) (b : ℤ) (ξ eps : ℕ → ℤ)
    (hleft : ∀ i, i + 1 < n → p i = 1 ∨ p i = -1)
    (hb : b = 1 ∨ b = -1)
    (hξ : ∀ j < n, (ξ j : ZMod 2) = (eps j : ZMod 2) + (eps (j + 1) : ZMod 2))
    (hcoeff : ∀ d, 0 < d →
      (D.coeff (4 * d + 3) : ZMod 16) =
        -4 * ((pairedDeletionSum p b n ξ).coeff d : ZMod 16)) :
    Mod16Identity D (n + 1) eps := by
  intro d hd
  rw [hcoeff d hd, ← liftMinusFour_int]
  change _ = liftEight ((readout (n + 1) eps).coeff d)
  unfold pairedDeletionSum readout
  have hn : n + 1 - 1 = n := by omega
  rw [hn, finsetSum_coeff, finsetSum_coeff]
  simp only [Int.cast_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  let j := n - 1 - i
  have hej : n = j + 1 + i := by dsimp [j]; omega
  have hj : j < n := by omega
  have h₁ : n + 1 - 2 - i = j := by dsimp [j]; omega
  have h₂ : n - i = j + 1 := by omega
  rw [h₁, h₂]
  simp only [coeff_C_mul]
  have hcol := deletion_difference_mod4 p b j i (by simpa only [← hej] using hleft) hb
  change (deletionColumn p b (j + 1 + i) j).map (Int.castRingHom (ZMod 4)) = _ at hcol
  rw [← hej] at hcol
  have hcol' := congrArg (fun q : Polynomial (ZMod 4) => q.coeff d) hcol
  simp only [coeff_map, coeff_ofNat_mul] at hcol'
  change (↑((deletionColumn p b n j).coeff d) : ZMod 4) = _ at hcol'
  change liftMinusFour (↑(ξ j * (deletionColumn p b n j).coeff d)) = _
  rw [Int.cast_mul, hcol']
  let Q : Polynomial (ZMod 4) := X ^ (i + 1) * path (fun _ => 1) 0 j ^ 2
  have hQ : Q.map mod2 = X ^ (i + 1) * unsignedPath j ^ 2 := by
    simp only [Q, Polynomial.map_mul, Polynomial.map_pow, map_X,
      path_map_mod2 (fun _ => 1) j (fun _ _ => map_one mod2)]
  have hcQ := congrArg (fun q : Polynomial (ZMod 2) => q.coeff d) hQ
  rw [coeff_map] at hcQ
  have hfinite : ∀ a b : ZMod 4,
      liftMinusFour (a * (2 * b)) = liftEight (mod2 a * mod2 b) := by decide
  rw [hfinite, show mod2 (ξ j : ZMod 4) = (ξ j : ZMod 2) by exact map_intCast mod2 (ξ j),
    hξ j hj, hcQ]

private theorem unsignedPath_odd (n : ℕ) : unsignedPath (2 * n + 1) = unsignedPath n ^ 2 := by
  cases n with
  | zero => simp [unsignedPath]
  | succ n =>
    simp only [← unsignedPath_eq_path]
    let p (_ : ℕ) : ZMod 2 := 1
    change path p 0 (2 * (n + 1) + 1) = path p 0 (n + 1) ^ 2
    have hshift (a m : ℕ) : path p a m = path p 0 m :=
      path_congr p p a 0 m (fun _ _ => rfl)
    have htwo : (2 : Polynomial (ZMod 2)) = 0 := by
      exact (map_ofNat C 2).symm.trans (by rw [show (2 : ZMod 2) = 0 by decide, map_zero])
    rw [show 2 * (n + 1) + 1 = n + 1 + ((n + 1) + 1) by omega, path_join,
      path_left p (0 + n + 1) n, hshift (0 + n + 1 + 1),
      hshift (0 + n + 1 + 2)]
    have he (i : ℕ) : edge p i = X := by simp [edge, p]
    simp only [he]
    calc
      _ = path p 0 (n + 1) ^ 2 -
          2 * (X * path p 0 n * path p 0 (n + 1)) := by ring
      _ = _ := by rw [htwo, zero_mul, sub_zero]

private theorem unsignedPath_dyadic (e : ℕ) : unsignedPath (2 ^ e - 1) = 1 := by
  induction e with
  | zero => simp [unsignedPath]
  | succ e ih =>
    have hpos : 0 < (2 : ℕ) ^ e := Nat.two_pow_pos _
    rw [pow_succ, show 2 ^ e * 2 - 1 = 2 * (2 ^ e - 1) + 1 by omega,
      unsignedPath_odd, ih, one_pow]

private theorem centeredDeletion_coefficient_mod2
    (p : ℕ → ℤ) (b : ℤ) (n e : ℕ) (hpow : n + 1 = 2 ^ e)
    (hleft : ∀ i, i + 1 < n → p i = 1 ∨ p i = -1) (hb : b = 1 ∨ b = -1) :
    (deletion (centered p b n) (2 * n + 1) n).map (Int.castRingHom (ZMod 2)) = 1 := by
  have hsign (z : ℤ) (hz : z = 1 ∨ z = -1) : (z : ZMod 2) = 1 := by
    rcases hz with h | h <;> rw [h] <;> decide
  have hconst (i : ℕ) (hi : i < 2 * n) :
      centered (fun i => (p i : ZMod 2)) (b : ZMod 2) n i = 1 := by
    unfold centered
    split_ifs with h₁ h₂ h₃
    · exact hsign _ (hleft i h₁)
    · exact hsign _ hb
    · rw [hsign _ hb]
      decide
    · exact hsign _ (hleft _ (by omega))
  rw [deletion_map]
  let q := centered (fun i => (p i : ZMod 2)) (b : ZMod 2) n
  change deletion q _ _ = _
  have he (a : ℕ) (ha : a + n ≤ 2 * n + 1) :
      path q a n = path (fun _ => 1) 0 n := by
    apply path_congr
    intro i hi
    exact hconst _ (by omega)
  rw [deletion, show 2 * n + 1 - (n + 1) = n by omega,
    he 0 (by omega), he (n + 1) (by omega), unsignedPath_eq_path,
    show n = 2 ^ e - 1 by omega, unsignedPath_dyadic, one_mul]

/-- The full sum of deletions in (10), with zero-based site indices. -/
def schurDeletionSum (p : ℕ → ℤ) (b : ℤ) (n : ℕ) (ξ : ℕ → ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (2 * n + 1), C (ξ j) * deletion (centered p b n) (2 * n + 1) j

private theorem pair_schurDeletionSum (p : ℕ → ℤ) (b : ℤ) (n : ℕ) (ξ : ℕ → ℤ)
    (hreflect : ∀ j < n, ξ (2 * n - j) = -ξ j) :
    schurDeletionSum p b n ξ =
      pairedDeletionSum p b n ξ + C (ξ n) * deletion (centered p b n) (2 * n + 1) n := by
  let q := centered p b n
  let term (j : ℕ) := C (ξ j) * deletion q (2 * n + 1) j
  change (∑ j ∈ Finset.range (2 * n + 1), term j) =
    pairedDeletionSum p b n ξ + term n
  rw [show 2 * n + 1 = n + 1 + n by omega, Finset.sum_range_add, Finset.sum_range_succ]
  rw [← Finset.sum_range_reflect term n, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hr : n + 1 + i = 2 * n - (n - 1 - i) := by omega
  change C (ξ (n - 1 - i)) * _ + C (ξ (n + 1 + i)) * _ =
    C (ξ (n - 1 - i)) * deletionColumn p b n (n - 1 - i)
  rw [hr, hreflect _ (by omega), map_neg, deletionColumn, mul_sub, neg_mul, sub_eq_add_neg]

/-- Equation (10) implies (5) on (dge1). The hypotheses are the
signed mirrored path, dyadic center size, and the parity and reflection
conditions on the Schur diagonal coefficients. -/
theorem mod16Identity_of_schur_expansion {D : Polynomial ℤ} {n e : ℕ}
    (p : ℕ → ℤ) (b : ℤ) (ξ eps : ℕ → ℤ) (hpow : n + 1 = 2 ^ e)
    (hleft : ∀ i, i + 1 < n → p i = 1 ∨ p i = -1) (hb : b = 1 ∨ b = -1)
    (hξ : ∀ j < n, (ξ j : ZMod 2) = (eps j : ZMod 2) + (eps (j + 1) : ZMod 2))
    (hreflect : ∀ j < n, ξ (2 * n - j) = -ξ j) (hcenter : (ξ n : ZMod 2) = 0)
    (hcoeff : ∀ d, 0 < d →
      (D.coeff (4 * d + 3) : ZMod 16) =
        -4 * ((schurDeletionSum p b n ξ).coeff d : ZMod 16)) :
    Mod16Identity D (n + 1) eps := by
  apply mod16Identity_of_paired_expansion p b ξ eps hleft hb hξ
  intro d hd
  have hc := congrArg (fun q : Polynomial (ZMod 2) => q.coeff d)
    (centeredDeletion_coefficient_mod2 p b n e hpow hleft hb)
  rw [coeff_map, coeff_one, ite_eq_right (by omega : d ≠ 0)] at hc
  have hzero : ∀ a b : ZMod 4, mod2 a = 0 → mod2 b = 0 → a * b = 0 := by decide
  have hcent : (↑(ξ n * (deletion (centered p b n) (2 * n + 1) n).coeff d) : ZMod 4) = 0 := by
    rw [Int.cast_mul]
    apply hzero
    · rwa [map_intCast]
    · rw [map_intCast]
      exact hc
  rw [hcoeff d hd, pair_schurDeletionSum p b n ξ hreflect, coeff_add, coeff_C_mul,
    ← liftMinusFour_int, Int.cast_add, hcent, add_zero, liftMinusFour_int]

end

end BlattnerMod16

end
