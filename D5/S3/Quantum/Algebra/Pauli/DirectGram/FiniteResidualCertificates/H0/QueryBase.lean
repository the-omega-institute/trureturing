/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/QueryBase
   generality: I
   mirror-B: none(waiver:Internal FiniteResidualCertificates/H0/QueryBase definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H0
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Common

/-! Source-only H0 row-query composition; no new certificate or factorization. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

abbrev Index := Fin 67

theorem entry_of_actual_dot (b : IntegerResidualBlock) (i j : Fin b.dimension)
    (g r dot : Int) (hg : b.gnum i j = g) (hr : b.rnum i j = r)
    (hdot : (∑ k, b.cnum i k * b.cnum j k) = dot)
    (h : (b.gramMultiplier : Int) * g =
      (b.factorSquareMultiplier : Int) * dot + r) : b.EntryIdentity i j := by
  apply CachedQueries.entry_of_queries (b := b) b.gnum b.cnum b.rnum
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) i j
  rw [Fin.sum_ofFn, hg, hr, hdot]
  exact h

theorem full_dot_of_row_queries {n : Nat} (b : IntegerResidualBlock)
    (hn : b.dimension = n) (i j : Fin b.dimension) (u v : Fin n → Int)
    (hu : ∀ k, b.cnum i k = u (Fin.cast hn k))
    (hv : ∀ k, b.cnum j k = v (Fin.cast hn k)) :
    (∑ k, b.cnum i k * b.cnum j k) =
      (List.ofFn (fun k => u k * v k)).sum := by
  subst n
  simp only [Fin.cast_refl, id_eq] at hu hv
  rw [Fin.sum_ofFn]
  exact Finset.sum_congr rfl (fun k _ => by rw [hu k, hv k])

theorem full_row_dominates_of_query {n : Nat} (b : IntegerResidualBlock)
    (hn : b.dimension = n) (i : Fin b.dimension) (r : Fin n → Int)
    (hr : ∀ j, b.rnum i j = r (Fin.cast hn j))
    (h : (b.commonDenominator : Int) +
      200 * (List.ofFn (fun j => if Fin.cast hn i = j then 0 else |r j|)).sum ≤
        200 * r (Fin.cast hn i)) : b.RowDominates i := by
  subst n
  simp only [Fin.cast_refl, id_eq] at hr h
  apply CachedQueries.row_of_queries (b := b) b.rnum (fun _ _ => rfl) i
  simpa only [hr] using h

/-- Symmetry reuses a proved entry without weakening either ordered target.
The actual Gram and residual symmetries must be supplied independently. -/
theorem entry_reverse_of_actual_queries (b : IntegerResidualBlock)
    (i j : Fin b.dimension) (hg : b.gnum i j = b.gnum j i)
    (hr : b.rnum i j = b.rnum j i) (h : b.EntryIdentity i j) :
    b.EntryIdentity j i := by
  have hdot : (∑ k, b.cnum i k * b.cnum j k) =
      (∑ k, b.cnum j k * b.cnum i k) :=
    Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  unfold IntegerResidualBlock.EntryIdentity at h ⊢
  rw [← hg, ← hr, ← hdot]
  exact h

theorem extract_join {α} {xs ys : Array α} {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hl : xs.extract a b = ys.extract a b)
    (hr : xs.extract b c = ys.extract b c) :
    xs.extract a c = ys.extract a c := by
  have hx := Array.extract_append_extract (as := xs) (i := a) (j := b) (k := c)
  have hy := Array.extract_append_extract (as := ys) (i := a) (j := b) (k := c)
  simp only [Nat.min_eq_left hab, Nat.max_eq_right hbc] at hx hy
  rw [← hx, ← hy, hl, hr]

theorem extract_complete {α} {xs ys : Array α} {n : Nat}
    (hx : xs.size = n) (hy : ys.size = n)
    (h : xs.extract 0 n = ys.extract 0 n) : xs = ys := by
  have hx' : xs.extract 0 n = xs := by rw [← hx, Array.extract_size]
  have hy' : ys.extract 0 n = ys := by rw [← hy, Array.extract_size]
  exact hx'.symm.trans (h.trans hy')

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
