/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The reciprocal-factorial coefficient of a bounded shape and of each rectangle. -/

import D5.S3.Combinatorics.Partitions.RaisingOperatorDeterminant
import D5.S3.Combinatorics.Partitions.KPlancherel.ReducedCycle

/-! The reciprocal-factorial coefficient of a bounded shape and of each rectangle. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

section Source

variable {k : ℕ}

/-- The row lengths of a bounded partition in descending order. -/
def rows (m : Multiplicities k) : List ℕ :=
  (List.finRange k).reverse.flatMap fun i => List.replicate (m i) (i.val + 1)

def raisingPairs (k : ℕ) (parts : List ℕ) :
    Finset (Fin parts.length × Fin parts.length) :=
  Finset.univ.filter fun (a, b) => a < b ∧ b.val + parts.get a ≤ a.val + k

abbrev reciprocalFactorial := Omega.RaisingOperatorDeterminant.reciprocalFactorial

/-- The squarefree coefficient divided by degree factorial, expanded by the raising
operators of Linusson and Özdemir, Eq. (3). All shifts precede the factorial evaluation. -/
def sourceCoefficient (m : Multiplicities k) : ℚ :=
  let parts := rows m
  ∑ U ∈ (raisingPairs k parts).powerset, (-1 : ℚ) ^ U.card *
    ∏ a : Fin parts.length, reciprocalFactorial
      ((parts.get a : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) -
        ((U.filter fun p => p.2 = a).card : ℤ))

theorem rows_rectangle {k : ℕ} (i : Fin k) :
    rows (rectangle i) = List.replicate (k - i.val) (i.val + 1) := by
  have hd (l : List (Fin k)) (hn : l.Nodup) :
      (l.flatMap fun j => List.replicate (rectangle i j) (j.val + 1)) =
        if i ∈ l then List.replicate (k - i.val) (i.val + 1) else [] := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rcases List.nodup_cons.mp hn with ⟨hj, hl⟩
      rw [List.flatMap_cons, ih hl]
      by_cases h : j = i
      · subst j
        simp [rectangle, hj]
      · simp [rectangle, h, Ne.symm h]
  unfold rows
  rw [hd _ (List.nodup_reverse.mpr (List.nodup_finRange k))]
  simp

theorem rectangle_raising_sum_eq_det {R : Type*} [CommRing R]
    (i : Fin k) (f : ℤ → R) :
    (∑ U ∈ (raisingPairs k (rows (rectangle i))).powerset, (-1 : R) ^ U.card *
      ∏ a : Fin (rows (rectangle i)).length, f
        (((rows (rectangle i)).get a : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) -
          ((U.filter fun p => p.2 = a).card : ℤ))) =
      (Matrix.of fun a b : Fin (k - i.val) => f ((i.val : ℤ) + 1 + a.val - b.val)).det := by
  classical
  rw [rows_rectangle]
  let w := i.val + 1
  let D (t : ℕ) : R :=
    (Matrix.of fun a b : Fin t => f ((w : ℤ) + a.val - b.val)).det
  have h (l : List ℕ) (hl : l.length + w ≤ k + 1) (hget : ∀ a, l.get a = w) :
      (∑ U ∈ (raisingPairs k l).powerset, (-1 : R) ^ U.card *
        ∏ a : Fin l.length, f
          ((l.get a : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) -
            ((U.filter fun p => p.2 = a).card : ℤ))) = D l.length := by
    have hp : raisingPairs k l = Omega.RaisingOperatorDeterminant.upperPairs l.length := by
      ext ⟨a, b⟩
      simp only [raisingPairs, Omega.RaisingOperatorDeterminant.upperPairs, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · exact And.left
      · intro hab
        have hb := b.isLt
        refine ⟨hab, ?_⟩
        rw [hget a]
        omega
    rw [hp]
    simp_rw [hget]
    exact Omega.RaisingOperatorDeterminant.allPairs_eq_det f l.length w
  have ht : (List.replicate (k - i.val) w).length + w ≤ k + 1 := by
    simp only [List.length_replicate, w]
    have hi := i.isLt
    omega
  refine (h _ ht (fun a => by simp)).trans ?_
  calc
    D (List.replicate (k - i.val) w).length = D (k - i.val) := by rw [List.length_replicate]
    _ = _ := by simp only [D, w, Nat.cast_add, Nat.cast_one]

private theorem sourceCoefficient_rectangle (i : Fin k) :
    sourceCoefficient (rectangle i) =
      (∏ a : Fin (k - i.val), ((i.val + 1 + a.val).factorial : ℚ)⁻¹) *
        (∏ a : Fin (k - i.val), ∏ b ∈ Finset.Ioi a, ((b.val : ℚ) - a.val)) := by
  have h := rectangle_raising_sum_eq_det i reciprocalFactorial
  exact h.trans
    (Omega.RaisingOperatorDeterminant.reciprocalFactorial_det (k - i.val) (i.val + 1))

theorem sourceCoefficient_rectangle_pos (i : Fin k) :
    0 < sourceCoefficient (rectangle i) := by
  rw [sourceCoefficient_rectangle]
  refine mul_pos (Finset.prod_pos fun a _ => inv_pos.mpr (Rat.natCast_pos.mpr (Nat.factorial_pos _)))
    (Finset.prod_pos fun a _ => Finset.prod_pos fun b hb => ?_)
  have hab : a < b := Finset.mem_Ioi.mp hb
  exact sub_pos.mpr (by exact_mod_cast (show a.val < b.val from hab))

end Source

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
