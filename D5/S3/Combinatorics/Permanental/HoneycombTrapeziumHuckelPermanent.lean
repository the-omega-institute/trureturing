/- GID: D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Molinari's Hückel permanent equals the determinant for arbitrary row weights. -/

import D5.S3.Combinatorics.Graph.HoneycombTrapeziumHuckelDeterminant
import D5.S3.Combinatorics.PerfectMatchings.LayeredCycleParity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permanent

open scoped BigOperators

namespace D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent

open D5.S3.Combinatorics.PerfectMatchings.LayeredCycleParity

private abbrev Site (k n : ℕ) := Σ m : Fin (n + 1 - k), Fin (2 * (m.val + k) + 1)

private def siteLayers (k n : ℕ) : Layers (Site k n) where
  row a := a.1.val + k
  slot a := a.2.val / 2
  even a := a.2.val % 2 = 0
  top := n
  row_le_top a := by
    have h := a.1.isLt
    omega
  even_bound := by
    intro a _
    have h := a.2.isLt
    omega
  odd_bound := by
    intro a ha
    have h := a.2.isLt
    omega
  eq_of_coords := by
    rintro ⟨r, i⟩ ⟨s, j⟩ hp hr ht
    change (i.val % 2 = 0 ↔ j.val % 2 = 0) at hp
    change r.val + k = s.val + k at hr
    change i.val / 2 = j.val / 2 at ht
    have hrs : r = s := Fin.ext (by omega)
    subst s
    have hij : i.val = j.val := by
      by_cases hi : i.val % 2 = 0
      · have hj := hp.mp hi
        omega
      · have hj : j.val % 2 ≠ 0 := fun h => hi (hp.mpr h)
        omega
    exact congrArg (fun j : Fin (2 * (r.val + k) + 1) => (⟨r, j⟩ : Site k n)) (Fin.ext hij)

private def reference (k n : ℕ) : Equiv.Perm (Site k n) :=
  Equiv.sigmaCongrRight (fun m => finRotate (2 * (m.val + k) + 1))

private theorem reference_pow_apply (k n i : ℕ) (a : Site k n) :
    (reference k n ^ i) a = ⟨a.1, (finRotate (2 * (a.1.val + k) + 1) ^ i) a.2⟩ := by
  rcases a with ⟨r, j⟩
  induction i with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply]
  | succ i ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply]
    rw [ih]
    change (reference k n) (Sigma.mk r ((finRotate (2 * (r.val + k) + 1) ^ i) j)) = _
    simp only [reference, Equiv.sigmaCongrRight_apply]

private theorem rotate_pow_eq_one_of_dvd {m N : ℕ} (h : 2 * m + 1 ∣ N) :
    finRotate (2 * m + 1) ^ N = 1 := by
  by_cases hm : m = 0
  · subst m
    change finRotate 1 ^ N = 1
    rw [finRotate_one, ← Equiv.Perm.one_def, one_pow]
  · have hsize : 2 ≤ 2 * m + 1 := by omega
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [(isCycle_finRotate_of_le hsize).orderOf, support_finRotate_of_le hsize,
      Finset.card_univ, Fintype.card_fin]
    exact h

/-- The product of the row lengths is an odd common exponent for all rotations. -/
private theorem sign_reference (k n : ℕ) : Equiv.Perm.sign (reference k n) = 1 := by
  let length (m : Fin (n + 1 - k)) := 2 * (m.val + k) + 1
  let N := ∏ m, length m
  have hodd : Odd N := by
    exact Finset.prod_induction (s := Finset.univ) length Odd (fun _ _ ha hb => ha.mul hb) ⟨0, rfl⟩
      (fun m _ => ⟨m.val + k, rfl⟩)
  have hdvd (m : Fin (n + 1 - k)) : length m ∣ N :=
    Finset.dvd_prod_of_mem length (Finset.mem_univ m)
  have hpow : reference k n ^ N = 1 := by
    apply Equiv.ext
    rintro ⟨m, j⟩
    simp only [reference_pow_apply, rotate_pow_eq_one_of_dvd (hdvd m), Equiv.Perm.one_apply]
  have hsign : Equiv.Perm.sign (reference k n) ^ N = 1 := by
    rw [← map_pow, hpow, Equiv.Perm.sign_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (reference k n)) with h | h
  · exact h
  · rw [h, hodd.neg_one_pow] at hsign
    exact ((by decide : (-1 : ℤˣ) ≠ 1) hsign).elim

private def integerHuckel (k n : ℕ) : Matrix (Site k n) (Site k n) ℤ :=
  D5.S3.Combinatorics.Graph.HoneycombTrapeziumHuckelDeterminant.huckel k n
    (fun _ => 1) (fun _ => 1)

open D5.S3.Combinatorics.Graph.HoneycombTrapeziumHuckelDeterminant
  (huckel sourceTriangle sourceT sourceR)

private theorem huckel_apply {R : Type*} [CommRing R] {k n : ℕ}
    (x y : ℕ → R) (a b : Site k n) :
    huckel k n x y a b =
      if a.1.val + k = b.1.val + k then sourceT x y (a.1.val + k) a.2.val b.2.val
      else if a.1.val + k = b.1.val + k + 1 then sourceR a.2.val b.2.val
      else if b.1.val + k = a.1.val + k + 1 then sourceR b.2.val a.2.val
      else 0 := by
  let absoluteRow (a : Site k n) : Fin (n + 1) :=
    ⟨a.1.val + k, by have ha := a.1.isLt; omega⟩
  rw [huckel, Matrix.submatrix_apply, sourceTriangle]
  change (if absoluteRow a = absoluteRow b then sourceT x y (a.1.val + k) a.2.val b.2.val
    else if a.1.val + k = b.1.val + k + 1 then sourceR a.2.val b.2.val
    else if b.1.val + k = a.1.val + k + 1 then sourceR b.2.val a.2.val
    else 0) = _
  simp only [Fin.ext_iff, absoluteRow]

/-- A nonzero integer entry at a distinct site gives a layer transition after rotation. -/
private def HuckelSupportSteps (k n : ℕ) : Prop :=
  ∀ u v : Site k n, u ≠ v → integerHuckel k n (reference k n v) u ≠ 0 →
    (siteLayers k n).Step u v

private theorem huckel_support_steps (k n : ℕ) : HuckelSupportSteps k n := by
  rintro ⟨uRow, uIndex⟩ ⟨vRow, vIndex⟩ huv hn
  let m := uRow.val + k
  let l := vRow.val + k
  let i := uIndex.val
  let j := vIndex.val
  let rotated := (finRotate (2 * l + 1) vIndex).val
  have hi : i < 2 * m + 1 := uIndex.isLt
  have hj : j < 2 * l + 1 := vIndex.isLt
  have hdistinct : ¬ (m = l ∧ i = j) := by
    rintro ⟨hrow, hindex⟩
    have hrows : uRow = vRow := Fin.ext (Nat.add_right_cancel hrow)
    subst vRow
    exact huv (congrArg (fun t : Fin (2 * (uRow.val + k) + 1) => (⟨uRow, t⟩ : Site k n))
      (Fin.ext hindex))
  have hrotate : rotated = if j = 2 * l then 0 else j + 1 := by
    simpa only [rotated, j, Fin.ext_iff, Fin.val_last] using
      (coe_finRotate (n := 2 * l) vIndex)
  have hentry :
      (if l = m then sourceT (fun _ => (1 : ℤ)) (fun _ => 1) l rotated i
       else if l = m + 1 then sourceR rotated i
       else if m = l + 1 then sourceR i rotated
       else 0) ≠ 0 := by
    have h : huckel k n (fun _ => (1 : ℤ)) (fun _ => 1)
        ⟨vRow, finRotate (2 * l + 1) vIndex⟩ ⟨uRow, uIndex⟩ ≠ 0 := hn
    simpa only [huckel_apply] using h
  have hs :
      (l = m ∧ (l = 0 ∨ rotated + 1 = i ∨ i + 1 = rotated ∨
        (rotated = 0 ∧ i = 2 * l) ∨ (rotated = 2 * l ∧ i = 0))) ∨
      (l = m + 1 ∧ rotated % 2 = 1 ∧ rotated = i + 1) ∨
      (m = l + 1 ∧ i % 2 = 1 ∧ i = rotated + 1) := by
    simp only [sourceT, sourceR] at hentry
    split_ifs at hentry
    all_goals omega
  clear hentry
  refine
    ⟨show i % 2 = 0 → j % 2 = 0 →
        (m ≤ l ∧ l ≤ m + 1) ∧ l + i / 2 = m + j / 2 + 1 from ?_,
      show i % 2 = 0 → j % 2 ≠ 0 →
        i / 2 = 0 ∧ l = m ∧ j / 2 + 1 = m from ?_,
      show i % 2 ≠ 0 → j % 2 ≠ 0 →
        (l ≤ m ∧ m ≤ l + 1) ∧ j / 2 + 1 = i / 2 from ?_,
      show i % 2 ≠ 0 → j % 2 = 0 →
        i / 2 = 0 ∧ j / 2 = l ∧ (l ≤ m ∧ m ≤ l + 1) from ?_⟩
  all_goals
    intro hu hv
    split_ifs at hrotate
    all_goals
      rcases hs with ⟨hrow, hsame⟩ | ⟨hrow, hparity, hindex⟩ | ⟨hrow, hparity, hindex⟩
      · rcases hsame with hzero | hnext | hprev | ⟨hfirst, hlast⟩ | ⟨hlast, hfirst⟩ <;> omega
      · omega
      · omega

/-- Every permutation supported by the integer Hückel matrix has positive sign. -/
private theorem sign_eq_one_of_huckel_support {k n : ℕ} (hsteps : HuckelSupportSteps k n)
    {σ : Equiv.Perm (Site k n)} (hσ : ∀ a, integerHuckel k n (σ a) a ≠ 0) :
    Equiv.Perm.sign σ = 1 :=
  sign_eq_one_of_layered_support (D := siteLayers k n) (B := integerHuckel k n)
    (sign_reference k n) hσ hsteps

private theorem huckel_eq_zero_of_integer {R : Type*} [CommRing R] {k n : ℕ}
    (x y : ℕ → R) {a b : Site k n} (hz : integerHuckel k n a b = 0) :
    huckel k n x y a b = 0 := by
  have h : huckel k n (fun _ => (1 : ℤ)) (fun _ => 1) a b = 0 := hz
  rw [huckel_apply] at h ⊢
  simp only [sourceT, sourceR] at h ⊢
  split_ifs at h ⊢ <;> first | rfl | omega

/-- The Hückel permanent equals the determinant for arbitrary row weights. -/
def claim : Prop :=
  ∀ {R : Type*} [CommRing R] (k n : ℕ) (x y : ℕ → R),
    Matrix.permanent (huckel k n x y) = Matrix.det (huckel k n x y)

/-- The termwise sign proof of Molinari's Conjecture 3. -/
theorem result : claim := by
  intro R _ k n x y
  classical
  rw [Matrix.permanent, Matrix.det_apply]
  refine Finset.sum_congr rfl ?_
  intro σ _
  by_cases hσ : ∀ a, integerHuckel k n (σ a) a ≠ 0
  · rw [sign_eq_one_of_huckel_support (huckel_support_steps k n) hσ, one_smul]
  · obtain ⟨a, ha⟩ : ∃ a, integerHuckel k n (σ a) a = 0 := by
      simpa only [not_forall, not_not] using hσ
    have hz : (∏ i : Site k n, huckel k n x y (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (huckel_eq_zero_of_integer x y ha)
    rw [hz, smul_zero]

end D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent
