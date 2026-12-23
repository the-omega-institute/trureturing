/- GID: D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Stability
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Stability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.MvPolynomial.Eval]
   utility: none
   digest: Setting the last variable to zero preserves chromatic Schur coefficients at zero-padded indices. -/

import D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook.Schur
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Stability under adjoining a zero variable

The chromatic polynomial specializes by discarding colorings that use the last color.
The Vandermonde specializes to the smaller Vandermonde times one copy of each
remaining variable.
-/

open Finset MvPolynomial
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook

variable {n : ℕ}

private noncomputable def zeroLast : MvPolynomial (Fin (n + 1)) ℤ →+*
    MvPolynomial (Fin n) ℤ :=
  eval₂Hom C (Fin.lastCases 0 X)

private theorem monomial_exponent (a : Fin n → ℕ) (c : ℤ) :
    monomial (exponent a) c = C c * ∏ i, (X i : MvPolynomial (Fin n) ℤ) ^ a i := by
  rw [prod_X_pow, C_mul_monomial, mul_one]
  have h : Finsupp.indicator univ (fun i _ => a i) = exponent a := by
    ext i
    simp
  rw [h]

private theorem zeroLast_monomial (d : Fin (n + 1) →₀ ℕ) (c : ℤ) :
    zeroLast (monomial d c) =
      if d (Fin.last n) = 0 then monomial (exponent fun i => d i.castSucc) c else 0 := by
  let a : Fin (n + 1) → ℕ := d
  have he : exponent a = d := Finsupp.equivFunOnFinite.symm_apply_apply d
  rw [← he]
  simp only [exponent_apply]
  rw [monomial_exponent, map_mul, map_prod, Fin.prod_univ_castSucc]
  simp only [zeroLast, eval₂Hom_C, map_pow]
  by_cases ha : a (Fin.last n) = 0
  · simp [ha, monomial_exponent]
  · simp [ha, zero_pow (Nat.pos_of_ne_zero ha).ne']

private theorem coeff_zeroLast (p : MvPolynomial (Fin (n + 1)) ℤ) (a : Fin n → ℕ) :
    (zeroLast p).coeff (exponent a) = p.coeff (exponent (Fin.snoc a 0)) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial d c =>
    rw [zeroLast_monomial]
    by_cases hd : d (Fin.last n) = 0
    · rw [ite_eq_left hd, coeff_monomial, coeff_monomial]
      have he : exponent (fun i => d i.castSucc) = exponent a ↔
          d = exponent (Fin.snoc a 0) := by
        constructor
        · intro h
          ext i
          cases i using Fin.lastCases with
          | last => simp [hd]
          | cast i =>
            simpa using congrArg (fun f : Fin n →₀ ℕ => f i) h
        · intro h
          ext i
          simpa using congrArg (fun f : Fin (n + 1) →₀ ℕ => f i.castSucc) h
      simp only [he]
    · rw [ite_eq_right hd, coeff_monomial, ite_eq_right]
      · simp
      · intro h
        apply hd
        simpa using congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.last n)) h

private theorem coloringExponent_last_zero_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (c : G.Coloring (Fin (n + 1))) :
    coloringExponent G c (Fin.last n) = 0 ↔ ∀ v, c v ≠ Fin.last n := by
  classical
  simp [coloringExponent, card_eq_zero, filter_eq_empty_iff]

private def liftColoring {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin n)) :
    G.Coloring (Fin (n + 1)) :=
  SimpleGraph.Coloring.mk (fun v => (c v).castSucc) fun h he =>
    c.valid h (Fin.castSucc_injective _ he)

private def restrictColoring {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin (n + 1))) (h : ∀ v, c v ≠ Fin.last n) :
    G.Coloring (Fin n) :=
  SimpleGraph.Coloring.mk (fun v => (c v).castPred (h v)) fun hAdj he =>
    c.valid hAdj (by simpa using congrArg Fin.castSucc he)

private def coloringsAvoidingLast {V : Type*} {G : SimpleGraph V} :
    G.Coloring (Fin n) ≃ {c : G.Coloring (Fin (n + 1)) // ∀ v, c v ≠ Fin.last n} where
  toFun c := ⟨liftColoring c, fun v => Fin.castSucc_ne_last (c v)⟩
  invFun c := restrictColoring c.val c.property
  left_inv c := by
    apply RelHom.ext
    intro v
    change ((c v).castSucc).castPred (Fin.castSucc_ne_last _) = c v
    simp
  right_inv c := by
    apply Subtype.ext
    apply RelHom.ext
    intro v
    change ((c.val v).castPred (c.property v)).castSucc = c.val v
    simp

/-- Setting the last chromatic variable to zero recovers the polynomial with one fewer color. -/
private theorem zeroLast_chromatic {V : Type*} [Fintype V] (G : SimpleGraph V) :
    zeroLast (chromatic G (n + 1)) = chromatic G n := by
  classical
  unfold chromatic
  rw [map_sum]
  simp_rw [zeroLast_monomial, coloringExponent_last_zero_iff]
  rw [← sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ]
  symm
  apply Fintype.sum_equiv coloringsAvoidingLast
  intro c
  rfl

private theorem delta_last : delta (Fin.last n) = 0 := by simp [delta]

private theorem delta_castSucc (i : Fin n) : delta i.castSucc = delta i + 1 := by
  have hi := i.isLt
  simp only [delta, Fin.val_castSucc]
  omega

private noncomputable def allVariables (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i, X i

private theorem zeroLast_vandermonde :
    zeroLast (vandermonde (n + 1)) = allVariables n * vandermonde n := by
  let vars : Fin (n + 1) → MvPolynomial (Fin n) ℤ := Fin.lastCases 0 X
  let A := Matrix.of fun i j : Fin (n + 1) => (vars j) ^ delta i
  unfold vandermonde alternant
  rw [RingHom.map_det]
  have he : (zeroLast (n := n)).mapMatrix
      (Matrix.of fun i j : Fin (n + 1) => (X j : MvPolynomial (Fin (n + 1)) ℤ) ^ delta i) = A := by
    ext i j
    simp [A, vars, zeroLast]
  rw [he, Matrix.det_succ_column A (Fin.last n), Fin.sum_univ_castSucc]
  have hzero : (∑ i : Fin n, (-1 : MvPolynomial (Fin n) ℤ) ^
        (i.castSucc.val + (Fin.last n).val) * A i.castSucc (Fin.last n) *
          (A.submatrix i.castSucc.succAbove (Fin.last n).succAbove).det) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [A, vars, delta_castSucc]
  rw [hzero, zero_add]
  simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    Fin.succAbove_last]
  have hlast : A (Fin.last n) (Fin.last n) = 1 := by simp [A, vars, delta_last]
  rw [hlast, one_mul]
  let B := Matrix.of fun i j : Fin n => (X j : MvPolynomial (Fin n) ℤ) ^ delta i
  have hmatrix : A.submatrix Fin.castSucc Fin.castSucc =
      B * Matrix.diagonal (fun j => (X j : MvPolynomial (Fin n) ℤ)) := by
    ext i j
    simp [A, B, vars, Matrix.submatrix_apply, Matrix.mul_diagonal, delta_castSucc, pow_succ]
  rw [hmatrix, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  rfl

/-- The Schur coefficient of a partition is unchanged upon appending a zero part
and permitting one more color. -/
private theorem schurCoefficient_chromatic_snoc_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : Fin n → ℕ) :
    schurCoefficient (chromatic G (n + 1)) (Fin.snoc lam 0) =
      schurCoefficient (chromatic G n) lam := by
  let a : Fin n → ℕ := fun i => 1 + (lam i + delta i)
  have he : (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => ℕ) lam 0 i + delta i) = Fin.snoc a 0 := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [delta_last]
    | cast i =>
      simp only [Fin.snoc_castSucc, delta_castSucc, a]
      omega
  unfold schurCoefficient
  rw [he, ← coeff_zeroLast, map_mul, zeroLast_vandermonde, zeroLast_chromatic, mul_assoc]
  have hall : allVariables n = monomial (exponent fun _ => 1) (1 : ℤ) := by
    rw [monomial_exponent]
    simp [allVariables]
  have ha : exponent a = exponent (fun _ => 1) + exponent (fun i => lam i + delta i) := by
    ext i
    simp [a]
  rw [hall, ha, coeff_monomial_mul, one_mul]

/-- A partition padded with any number of trailing zeros. -/
def padZeros (lam : Fin n → ℕ) : (k : ℕ) → Fin (n + k) → ℕ
  | 0 => lam
  | k + 1 => Fin.snoc (padZeros lam k) 0

/-- The direct limit readout stabilizes at the number of parts of the partition. -/
theorem schurCoefficient_chromatic_padZeros {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : Fin n → ℕ) (k : ℕ) :
    schurCoefficient (chromatic G (n + k)) (padZeros lam k) =
      schurCoefficient (chromatic G n) lam := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (schurCoefficient_chromatic_snoc_zero G (padZeros lam k)).trans ih

end D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook
