/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerModFourLabels
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerModFourLabels
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Mod Four Labels for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerContinuants
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

section

open Polynomial BlattnerContinuants
open scoped BigOperators

namespace BlattnerAffine

section Path

variable {R : Type*} [CommRing R]

private abbrev path (w : ℕ → R) (a n : ℕ) := interval (fun _ => 1) w a n

private theorem path_congr {u v : ℕ → R} (a n : ℕ)
    (h : ∀ e, e + 1 < n → u (a + e) = v (a + e)) :
    path u a n = path v a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ =>
      simp only [path, interval_right, one_mul] at *
      rw [ih₀ (fun e he => h e (by omega)), ih₁ (fun e he => h e (by omega)),
        h n (by omega)]

private def prefixWeights (v w : ℕ → R) (cut e : ℕ) : R := if e < cut then v e else w e

/-- Introduce the edge changes in order, using the split at the changed edge. -/
private theorem path_prefix_expansion (v w : ℕ → R) (n cut : ℕ) (hc : cut ≤ n - 1) :
    path (prefixWeights v w cut) 0 n =
      path w 0 n + ∑ e ∈ Finset.range cut,
        (v e - w e) * path v 0 e * path w (e + 2) (n - e - 2) := by
  induction cut with
  | zero =>
      rw [Finset.range_zero, Finset.sum_empty, add_zero]
      exact path_congr _ _ (fun e _ => by simp [prefixWeights])
  | succ e ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega)]
      have hprefix (cut : ℕ) (hl : e ≤ cut) (hr : cut ≤ e + 1) :
          path (prefixWeights v w cut) 0 n =
            path v 0 (e + 1) * path w (e + 1) (n - e - 1) +
              prefixWeights v w cut e * path v 0 e * path w (e + 2) (n - e - 2) := by
        let z := prefixWeights v w cut
        have hsplit :
            path z 0 (e + 1 + (n - e - 2 + 1)) =
              path z 0 (e + 1) * path z (e + 1) (n - e - 2 + 1) +
                z e * path z 0 e * path z (e + 2) (n - e - 2) := by
          simpa only [Nat.zero_add] using interval_split (fun _ => (1 : R)) z 0 e (n - e - 2)
        rw [show e + 1 + (n - e - 2 + 1) = n by omega,
          show n - e - 2 + 1 = n - e - 1 by omega] at hsplit
        change path z 0 n = _
        rw [hsplit]
        dsimp only [z]
        rw [
          path_congr (u := prefixWeights v w cut) (v := v) 0 (e + 1) (fun j hj => by
            simp [prefixWeights, show j < cut by omega]),
          path_congr (u := prefixWeights v w cut) (v := v) 0 e (fun j hj => by
            simp [prefixWeights, show j < cut by omega]),
          path_congr (u := prefixWeights v w cut) (v := w) (e + 1) (n - e - 1) (fun j _ => by
            simp [prefixWeights, show ¬ e + 1 + j < cut by omega]),
          path_congr (u := prefixWeights v w cut) (v := w) (e + 2) (n - e - 2) (fun j _ => by
            simp [prefixWeights, show ¬ e + 2 + j < cut by omega])]
      rw [hprefix (e + 1) (by omega) le_rfl, hprefix e le_rfl (by omega)]
      simp only [prefixWeights, Nat.lt_succ_self, Nat.lt_irrefl, ite_true, ite_false]
      ring

private theorem path_expansion (w u : ℕ → R) (q : R) (n : ℕ) :
    path (fun e => w e + q * u e) 0 n =
      path w 0 n + q * ∑ e ∈ Finset.range (n - 1),
        u e * path (fun j => w j + q * u j) 0 e * path w (e + 2) (n - e - 2) := by
  let v : ℕ → R := fun e => w e + q * u e
  have hprefix : path v 0 n = path (prefixWeights v w (n - 1)) 0 n :=
    path_congr _ _ (fun e he => by simp [prefixWeights, show e < n - 1 by omega])
  change path v 0 n = _
  rw [hprefix, path_prefix_expansion v w n (n - 1) le_rfl, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  dsimp [v]
  ring

private theorem path_expansion_order_two (w u : ℕ → R) (q : R) (hq : q ^ 3 = 0) (n : ℕ) :
    path (fun e => w e + q * u e) 0 n =
      path w 0 n +
        q * (∑ j ∈ Finset.range (n - 1), u j * path w 0 j * path w (j + 2) (n - j - 2)) +
        q ^ 2 * (∑ j ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (j - 1),
          u i * u j * path w 0 i * path w (i + 2) (j - i - 2) *
            path w (j + 2) (n - j - 2)) := by
  let v : ℕ → R := fun e => w e + q * u e
  have hsecond (i : ℕ) : q ^ 2 * path v 0 i = q ^ 2 * path w 0 i := by
    change q ^ 2 * path (fun e => w e + q * u e) 0 i = _
    rw [path_expansion w u q i, mul_add, ← mul_assoc, ← pow_succ, hq, zero_mul, add_zero]
  have hterm (j : ℕ) :
      q * (u j * path v 0 j * path w (j + 2) (n - j - 2)) =
        q * (u j * path w 0 j * path w (j + 2) (n - j - 2)) +
        q ^ 2 * (∑ i ∈ Finset.range (j - 1),
          u i * u j * path w 0 i * path w (i + 2) (j - i - 2) *
            path w (j + 2) (n - j - 2)) := by
    have hj : path v 0 j =
        path w 0 j + q * ∑ i ∈ Finset.range (j - 1),
          u i * path v 0 i * path w (i + 2) (j - i - 2) := path_expansion w u q j
    rw [hj]
    have halg (A : R) :
        q * (u j * (path w 0 j + q * A) * path w (j + 2) (n - j - 2)) =
          q * (u j * path w 0 j * path w (j + 2) (n - j - 2)) +
            u j * (q ^ 2 * A) * path w (j + 2) (n - j - 2) := by ring
    rw [halg]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = q ^ 2 * path v 0 i *
          (u i * u j * path w (i + 2) (j - i - 2) * path w (j + 2) (n - j - 2)) := by ring
      _ = _ := by rw [hsecond]; ring
  rw [path_expansion w u q n, add_assoc]
  simp only [Finset.mul_sum]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    simpa only [Finset.mul_sum] using hterm j

private theorem path_const_start (x : R) (a n : ℕ) :
    path (fun _ => x) a n = path (fun _ => x) 0 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ =>
      simp only [path, interval_right, one_mul] at *
      rw [ih₀, ih₁]

end Path

noncomputable def unsigned {R : Type*} [CommRing R] (n : ℕ) : R[X] :=
  signed (fun _ => 1) 0 n

/-- The indicator of a negative edge in the sign word. -/
def negativeEdge (s : ℕ → ℤ) (e : ℕ) : ℤ := if s e = -1 then 1 else 0

/-- With paper index `i = e + 1`, this is `x f_(i-1) f_(n-1-i)`. -/
noncomputable def singleDeletion {R : Type*} [CommRing R] (n e : ℕ) : R[X] :=
  X * unsigned e * unsigned (n - e - 2)

/-- For `i + 1 < j` in Lean indices, delete the two edges' endpoints.
The three remaining lengths are `i`, `j-i-2`, and `n-j-2`. -/
noncomputable def pairDeletion {R : Type*} [CommRing R] (n i j : ℕ) : R[X] :=
  X ^ 2 * unsigned i * unsigned (j - i - 2) * unsigned (n - j - 2)

/-- The paper's deletion-factor expansion, in the polynomial ring modulo eight.
The inner range selects exactly the pairs of disjoint edges with earlier edge
`i`, later edge `j`, and `i + 1 < j`. -/
theorem signed_map_mod8_deletion_expansion (s : ℕ → ℤ) (n : ℕ)
    (hs : ∀ e, e + 1 < n → s e = 1 ∨ s e = -1) :
    (signed s 0 n).map (Int.castRingHom (ZMod 8)) =
      unsigned n -
        2 * (∑ e ∈ Finset.range (n - 1), C (negativeEdge s e : ZMod 8) * singleDeletion n e) +
        4 * (∑ j ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (j - 1),
          C (negativeEdge s i : ZMod 8) * C (negativeEdge s j : ZMod 8) * pairDeletion n i j) := by
  let w : ℕ → (ZMod 8)[X] := fun _ => X
  let u : ℕ → (ZMod 8)[X] := fun e => C (negativeEdge s e : ZMod 8) * X
  let q : (ZMod 8)[X] := -2
  have hq : q ^ 3 = 0 := by
    change (-(C (2 : ZMod 8))) ^ 3 = 0
    rw [← map_neg, ← map_pow, show (-(2 : ZMod 8)) ^ 3 = 0 by decide, map_zero]
  have hq₂ : q ^ 2 = 4 := by
    dsimp [q]
    ring
  have hunsigned (a j : ℕ) : path w a j = (unsigned j : (ZMod 8)[X]) := by
    rw [show path w a j = path w 0 j from path_const_start X a j, unsigned, signed_eq_interval]
    simp [w]
  have hmap : (signed s 0 n).map (Int.castRingHom (ZMod 8)) =
      path (fun e => w e + q * u e) 0 n := by
    rw [signed_eq_interval]
    change Polynomial.mapRingHom (Int.castRingHom (ZMod 8)) (interval _ _ _ _) = _
    rw [interval_map]
    simp only [map_one, map_mul]
    refine path_congr 0 n fun e he => ?_
    simp only [Nat.zero_add]
    rcases hs e he with h | h
    · simp [w, q, u, negativeEdge, h]
    · simp [w, q, u, negativeEdge, h]
      ring
  rw [hmap, path_expansion_order_two w u q hq n]
  simp only [hunsigned, hq₂]
  dsimp only [q]
  rw [neg_mul, ← sub_eq_add_neg]
  have hsingle :
      (∑ e ∈ Finset.range (n - 1), u e * unsigned e * unsigned (n - e - 2)) =
        ∑ e ∈ Finset.range (n - 1), C (negativeEdge s e : ZMod 8) * singleDeletion n e := by
    exact Finset.sum_congr rfl fun e _ => by dsimp only [u, singleDeletion]; ring
  have hpair :
      (∑ j ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (j - 1),
        u i * u j * unsigned i * unsigned (j - i - 2) * unsigned (n - j - 2)) =
      ∑ j ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (j - 1),
        C (negativeEdge s i : ZMod 8) * C (negativeEdge s j : ZMod 8) * pairDeletion n i j := by
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => by dsimp only [u, pairDeletion]; ring
  rw [hsingle, hpair]

end BlattnerAffine

end

section

namespace BlattnerAffine

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants
open scoped BigOperators

namespace BlattnerAffine

/-- The size-`k` matchings of a path on `n` vertices. Edge `e` joins
vertices `e` and `e + 1` and has paper index `e + 1`. -/
def matchings : ℕ → ℕ → Finset (Finset ℕ)
  | _, 0 => {∅}
  | 0, _ + 1 | 1, _ + 1 => ∅
  | n + 2, k + 1 =>
      matchings (n + 1) (k + 1) ∪ (matchings n k).image (insert n)

theorem mem_matchings (n k : ℕ) (M : Finset ℕ) :
    M ∈ matchings n k ↔
      M.card = k ∧ (∀ e ∈ M, e + 1 < n) ∧ (∀ e ∈ M, e + 1 ∉ M) := by
  have hzero (j : ℕ) (M : Finset ℕ) : M ∈ matchings j 0 ↔
      M.card = 0 ∧ (∀ e ∈ M, e + 1 < j) ∧ (∀ e ∈ M, e + 1 ∉ M) := by
    simp only [matchings, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h => by subst M; simp, fun h => h.1⟩
  induction n using Nat.twoStepInduction generalizing k M with
  | zero =>
      cases k with
      | zero => exact hzero 0 M
      | succ k =>
          simp only [matchings, Finset.notMem_empty, false_iff, not_and]
          intro hcard hedge _
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
          have := hedge e he
          omega
  | one =>
      cases k with
      | zero => exact hzero 1 M
      | succ k =>
          simp only [matchings, Finset.notMem_empty, false_iff, not_and]
          intro hcard hedge _
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
          have := hedge e he
          omega
  | more n ih₀ ih₁ =>
      cases k with
      | zero => exact hzero (n + 2) M
      | succ k =>
          rw [matchings, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (hM | ⟨S, hS, rfl⟩)
            · obtain ⟨hcard, hedge, hsep⟩ := (ih₁ (k + 1) M).mp hM
              exact ⟨hcard, fun e he => by have := hedge e he; omega, hsep⟩
            · obtain ⟨hcard, hedge, hsep⟩ := (ih₀ k S).mp hS
              have hlast : n ∉ S := fun he => by have := hedge n he; omega
              refine ⟨by rw [Finset.card_insert_of_notMem hlast, hcard], ?_, ?_⟩
              · intro e he
                rcases Finset.mem_insert.mp he with rfl | he
                · omega
                · have := hedge e he
                  omega
              · intro e he hnext
                rcases Finset.mem_insert.mp he with heq | he
                · subst e
                  rcases Finset.mem_insert.mp hnext with h | h
                  · omega
                  · have := hedge (n + 1) h
                    omega
                · rcases Finset.mem_insert.mp hnext with h | h
                  · have := hedge e he
                    omega
                  · exact hsep e he h
          · rintro ⟨hcard, hedge, hsep⟩
            by_cases hlast : n ∈ M
            · right
              refine ⟨M.erase n, (ih₀ k _).mpr ⟨?_, ?_, ?_⟩, Finset.insert_erase hlast⟩
              · have := Finset.card_erase_add_one hlast
                omega
              · intro e he
                obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
                have := hedge e he
                have := hsep e he
                by_contra! h
                have he' : e + 1 = n := by omega
                exact ‹e + 1 ∉ M› (he' ▸ hlast)
              · intro e he hnext
                exact hsep e (Finset.mem_of_mem_erase he) (Finset.mem_of_mem_erase hnext)
            · left
              apply (ih₁ (k + 1) M).mpr
              refine ⟨hcard, ?_, hsep⟩
              intro e he
              have hb := hedge e he
              have hne : e ≠ n := fun h => hlast (h ▸ he)
              omega

/-- The coefficient of degree `k` is the sum of the products of the signs
over all size-`k` matchings in the path starting at vertex `a`. -/
theorem signed_coeff_eq_sum_matchings {R : Type*} [CommRing R]
    (s : ℕ → R) (a n k : ℕ) :
    (signed s a n).coeff k = ∑ M ∈ matchings n k, ∏ e ∈ M, s (a + e) := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => cases k <;> simp [matchings, show signed s a 0 = 1 from rfl, coeff_one]
  | one => cases k <;> simp [matchings, coeff_one]
  | more n ih₀ ih₁ =>
      cases k with
      | zero => simp [matchings]
      | succ k =>
          have hlast (M : Finset ℕ) (hM : M ∈ matchings n k) : n ∉ M := by
            intro he
            have := ((mem_matchings n k M).mp hM).2.1 n he
            omega
          have hdisj : Disjoint (matchings (n + 1) (k + 1))
              ((matchings n k).image (insert n)) := by
            refine Finset.disjoint_left.mpr fun M hM hI => ?_
            obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hI
            have := ((mem_matchings _ _ _).mp hM).2.1 n (Finset.mem_insert_self n S)
            omega
          rw [signed_coeff_succ, ih₁, ih₀, matchings, Finset.sum_union hdisj,
            Finset.sum_image]
          · congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun M hM =>
              (Finset.prod_insert (f := fun e => s (a + e)) (hlast M hM)).symm
          · intro M hM N hN he
            simpa only [Finset.erase_insert (hlast M hM), Finset.erase_insert (hlast N hN)]
              using congrArg (fun S : Finset ℕ => S.erase n) he

def negativeCount (s : ℕ → ℤ) (a : ℕ) (M : Finset ℕ) : ℕ :=
  (M.filter (fun e => s (a + e) = -1)).card

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine

noncomputable def matchingPolynomial (s : ℕ → ℤ) (K : ℕ) : ℤ[X] :=
  signed s 0 (2 ^ K - 1)

/-- Lean edge `e` is paper edge `e + 1`. A path on `2^K - 1` vertices
has `2^K - 2` edges. -/
def EdgeSigns (s : ℕ → ℤ) (K : ℕ) : Prop :=
  ∀ e < 2 ^ K - 2, s e = 1 ∨ s e = -1

def bit (b : Bool) : ℕ := if b then 1 else 0

noncomputable def labelPolynomial (a b c : Bool) : ℤ[X] :=
  1 + 2 * (C (bit a : ℤ) * X + C (bit b : ℤ) * X^2 + C (bit c : ℤ) * X^3)

def ModFourLabel (s : ℕ → ℤ) (K : ℕ) (a b c : Bool) : Prop :=
  (matchingPolynomial s K).map (Int.castRingHom (ZMod 4)) =
    (labelPolynomial a b c).map (Int.castRingHom (ZMod 4))

private theorem signed_map_eq_unsigned (s : ℕ → ℤ) (n : ℕ)
    (hs : ∀ e, e + 1 < n → (s e : ZMod 2) = 1) :
    (signed s 0 n).map (Int.castRingHom (ZMod 2)) =
      signed (fun _ => (1 : ZMod 2)) 0 n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
  | one => simp
  | more n ih₀ ih₁ =>
      rw [signed_step, signed_step, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_mul, map_C, map_X, ih₀ (fun e he => hs e (by omega)),
        ih₁ (fun e he => hs e (by omega))]
      simp only [Nat.zero_add]
      have hn : (Int.castRingHom (ZMod 2)) (s n) = 1 := hs n (by omega)
      rw [hn]

theorem matchingPolynomial_mod_two (s : ℕ → ℤ) (K : ℕ) (hs : EdgeSigns s K) :
    (matchingPolynomial s K).map (Int.castRingHom (ZMod 2)) = 1 := by
  unfold matchingPolynomial
  rw [signed_map_eq_unsigned s _ (fun e he => ?_), unsigned_dyadic]
  · decide
  · rcases hs e (by omega) with he' | he' <;> rw [he'] <;> decide

private def reduceFourToTwo : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide) (ZMod 2)

private theorem even_residue_bit (z : ZMod 4) (hz : reduceFourToTwo z = 0) :
    ∃ b : Bool, z = 2 * (bit b : ZMod 4) := by
  have h : ∀ v : ZMod 4, reduceFourToTwo v = 0 →
      ∃ b : Bool, v = 2 * (bit b : ZMod 4) := by decide
  exact h z hz

private theorem label_coeff (a b c : Bool) (n : ℕ) :
    ((labelPolynomial a b c).map (Int.castRingHom (ZMod 4))).coeff n =
      (if n = 0 then 1 else 0) +
      (if n = 1 then 2 * (bit a : ZMod 4) else 0) +
      (if n = 2 then 2 * (bit b : ZMod 4) else 0) +
      (if n = 3 then 2 * (bit c : ZMod 4) else 0) := by
  change ((1 + C (2 : ℤ) *
    (C (bit a : ℤ) * X + C (bit b : ℤ) * X ^ 2 + C (bit c : ℤ) * X ^ 3)).map
      (Int.castRingHom (ZMod 4))).coeff n = _
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_C, map_X]
  rw [coeff_add, coeff_C_mul]
  simp only [coeff_one, coeff_add, map_natCast, map_ofNat]
  split_ifs <;> simp_all [coeff_X_of_ne_one]

/-- A word of degree at most three has the paper's three mod-four label bits.
The conclusion is equality of full polynomials in `(ZMod 4)[X]`. -/
theorem exists_mod_four_label (s : ℕ → ℤ) (K : ℕ) (hs : EdgeSigns s K)
    (hd : (matchingPolynomial s K).natDegree ≤ 3) :
    ∃ a b c : Bool, ModFourLabel s K a b c := by
  let P := matchingPolynomial s K
  let Q := P.map (Int.castRingHom (ZMod 4))
  have hbit (n : ℕ) (hn : n ≠ 0) : ∃ b : Bool, Q.coeff n = 2 * (bit b : ZMod 4) := by
    apply even_residue_bit
    have h := congrArg (fun F : (ZMod 2)[X] => F.coeff n)
      (matchingPolynomial_mod_two s K hs)
    simpa [Q, P, coeff_map, coeff_one, hn, map_intCast] using h
  obtain ⟨a, ha⟩ := hbit 1 (by decide)
  obtain ⟨b, hb⟩ := hbit 2 (by decide)
  obtain ⟨c, hc⟩ := hbit 3 (by decide)
  refine ⟨a, b, c, Polynomial.ext fun n => ?_⟩
  change Q.coeff n = _
  rw [label_coeff]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 3 < n by omega)
    with rfl | rfl | rfl | rfl | hn
  · simp [Q, P, matchingPolynomial]
  · simpa using ha
  · simpa using hb
  · simpa using hc
  · have hzero : P.coeff n = 0 := (natDegree_le_iff_coeff_eq_zero.mp hd) n hn
    simp [Q, hzero, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega]

theorem mod_four_label_unique {s : ℕ → ℤ} {K : ℕ} {a b c a' b' c' : Bool}
    (h : ModFourLabel s K a b c) (h' : ModFourLabel s K a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have hpoly := h.symm.trans h'
  have hinj : ∀ v w : Bool, (2 : ZMod 4) * (bit v : ZMod 4) =
      2 * (bit w : ZMod 4) → v = w := by decide
  refine ⟨hinj _ _ ?_, hinj _ _ ?_, hinj _ _ ?_⟩
  · have h₁ := congrArg (fun F : (ZMod 4)[X] => F.coeff 1) hpoly
    rw [label_coeff, label_coeff] at h₁
    simpa using h₁
  · have h₂ := congrArg (fun F : (ZMod 4)[X] => F.coeff 2) hpoly
    rw [label_coeff, label_coeff] at h₂
    simpa using h₂
  · have h₃ := congrArg (fun F : (ZMod 4)[X] => F.coeff 3) hpoly
    rw [label_coeff, label_coeff] at h₃
    simpa using h₃

end BlattnerAffine

end
