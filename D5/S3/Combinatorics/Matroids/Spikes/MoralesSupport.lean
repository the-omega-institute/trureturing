/- GID: D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Spikes/MoralesSupport
   mirror-E: none(waiver:algebraic-inference)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement.chi_ne_zero_iff_isBase; instance=D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.sorted_support
   digest: Sparse determinant evaluation identifies the support of the spike signs. -/

import D5.S3.Combinatorics.Matroids.Spikes.MoralesSigns
import D5.S3.Combinatorics.Matroids.Spikes.MoralesField
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Set

namespace Morales

open scoped BigOperators

/-- Sparse Laplace expansion, always along the first row. -/
def sparseDet {R : Type} [CommRing R] [DecidableEq R] :
    (n : ℕ) → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | n+1, a => (List.finRange (n+1)).foldr (fun j acc =>
      if a 0 j = 0 then acc else
        (-1 : R) ^ j.val * a 0 j * sparseDet n (a.submatrix Fin.succ j.succAbove) + acc) 0

private theorem foldr_finRange {R : Type} [AddCommMonoid R] (n : ℕ) (f : Fin n → R) :
    (List.finRange n).foldr (fun j acc => f j + acc) 0 = ∑ j, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map, Fin.sum_univ_succ, ih]

theorem sparseDet_eq_det {R : Type} [CommRing R] [DecidableEq R] :
    ∀ (n : ℕ) (a : Matrix (Fin n) (Fin n) R), sparseDet n a = a.det
  | 0, _ => Matrix.det_fin_zero.symm
  | n+1, a => by
    rw [sparseDet, Matrix.det_succ_row_zero]
    have hh (j : Fin (n+1)) (acc : R) :
        (if a 0 j = 0 then acc else
          (-1 : R) ^ j.val * a 0 j * sparseDet n (a.submatrix Fin.succ j.succAbove) + acc) =
          (-1 : R) ^ j.val * a 0 j *
            (a.submatrix Fin.succ j.succAbove).det + acc := by
      by_cases h : a 0 j = 0 <;> simp [h, sparseDet_eq_det n]
    simp_rw [hh]
    exact foldr_finRange _ _

/-- Morales's matrix (2.1) after tip deletion. Rows 0 to 4 are the projected
leg columns and row 5 records the displacement from `a` to `b`. -/
def columns {R : Type} [Zero R] [One R] [Neg R] (params : ℕ → R) :
    Matrix (Fin 6) Endpoint R :=
  fun i e =>
    if i.val < 5 then (if leg e = 5 then -1 else if leg e = i.val then 1 else 0)
    else if e.val % 2 = 1 then params (leg e) else 0

def minor {R : Type} [Zero R] [One R] [Neg R] (params : ℕ → R) (x : Fin 6 → Endpoint) :
    Matrix (Fin 6) (Fin 6) R := (columns params).submatrix id x

def alpha (i : ℕ) : F16 := F16.bits ([2, 3, 4, 5, 8, 9][i]?.getD 0)

def entries (l : List Endpoint) (i : Fin 6) : Endpoint := l[i.val]?.getD 0

theorem list_entries {l : List Endpoint} (h : l.length = 6) : List.ofFn (entries l) = l := by
  apply List.ext_getElem (List.length_ofFn.trans h.symm)
  intro n h₁ h₂
  rw [List.getElem_ofFn]
  change l[n]?.getD 0 = l[n]
  rw [List.getElem?_eq_getElem h₂]
  rfl

/-- The original integer sign with the relaxation applied precisely on the
specified transversals. -/
private def relaxedIntegerSign (l : List Endpoint) (det : ℤ) : ℤ :=
  if (l.map leg).eraseDups.length = 6 then
    if zeroMask (mask (bLegs l)) then 0
    else if det = 0 then 1 else sign det
  else sign det

private def supportCheck (l : List Endpoint) : Bool :=
  ((orderedSign l != 0) == (sparseDet 6 (minor alpha (entries l)) != 0)) &&
    (orderedSign l == relaxedIntegerSign l (sparseDet 6 (minor beta (entries l))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem supportCertificate : (choices 6).all supportCheck = true := by rfl

theorem sorted_support {l : List Endpoint} (h : increasing l) (hl : l.length = 6) :
    chiList l ≠ 0 ↔ (minor alpha (entries l)).det ≠ 0 := by
  have hc := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp supportCertificate l (increasing_mem_choices h hl))
  rw [chi_of_increasing h, ← sparseDet_eq_det]
  have hh := beq_iff_eq.mp hc.1
  constructor
  · intro h
    exact bne_iff_ne.mp (hh ▸ bne_iff_ne.mpr h)
  · intro h
    exact bne_iff_ne.mp (hh.symm ▸ bne_iff_ne.mpr h)

theorem minor_support (x : Fin 6 → Endpoint) :
    chi x ≠ 0 ↔ (minor alpha x).det ≠ 0 := by
  by_cases hx : Function.Injective x
  · let l := sorted (List.ofFn x)
    have hp : l.Perm (List.ofFn x) := sorted_perm _
    have hl : l.length = 6 := hp.length_eq.trans List.length_ofFn
    have hn : (List.ofFn x).Nodup := List.nodup_ofFn.mpr hx
    have hy : Function.Injective (entries l) := by
      apply List.nodup_ofFn.mp
      simpa only [list_entries hl] using hp.nodup_iff.mpr hn
    have hr : Set.range x = Set.range (entries l) := by
      ext e
      simpa only [← List.mem_ofFn', list_entries hl] using hp.symm.mem_iff (a := e)
    let σ := (Equiv.ofInjective x hx).trans ((Set.equivOfEq hr).trans
      (Equiv.ofInjective (entries l) hy).symm)
    have he (i : Fin 6) : entries l (σ i) = x i := by
      exact congrArg Subtype.val ((Equiv.ofInjective (entries l) hy).apply_symm_apply
        ((Set.equivOfEq hr) (Equiv.ofInjective x hx i)))
    have hm : minor alpha x = (minor alpha (entries l)).submatrix id σ := by
      ext i j
      change columns alpha i (x j) = columns alpha i (entries l (σ j))
      rw [he]
    have hs := sorted_support (sorted_increasing hn) hl
    rw [hm, Matrix.det_permute', mul_ne_zero_iff]
    have hσ : ((Equiv.Perm.sign σ : ℤˣ) : F16) ≠ 0 := by
      exact Units.ne_zero (Units.map (Int.castRingHom F16).toMonoidHom (Equiv.Perm.sign σ))
    rw [and_iff_right hσ]
    rw [← hs, chi_of_increasing (sorted_increasing hn)]
    unfold chi chiList
    have hpar : parity (inversions (List.ofFn x)) ≠ 0 := by
      unfold parity
      split <;> decide
    rw [ite_eq_left hn, mul_ne_zero_iff, and_iff_right hpar]
  · have hn : ¬(List.ofFn x).Nodup := fun h => hx (List.nodup_ofFn.mp h)
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨i, j, he, hij⟩ := hx
    have hd : (minor alpha x).det = 0 := by
      apply Matrix.det_zero_of_column_eq hij
      intro k
      change columns alpha k (x i) = columns alpha k (x j)
      rw [he]
    change chiList (List.ofFn x) ≠ 0 ↔ _
    rw [chi_repeated hn, hd]
    exact ⟨fun h => (h rfl).elim, fun h => (h rfl).elim⟩

end Morales
