/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed-radius Hall threshold polynomial has an explicit polynomial-size rational addition and multiplication circuit and total degree at most kn. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWidth
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Final.CClasses

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCircuit
set_option autoImplicit false

open Finset MvPolynomial Nc KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles
open KleinOctantSATHallThreshold KleinOctantSATHallWidth

theorem size (n k : ℕ) : CSize (polynomial (bank n k)) (((n+1)*(n+1)^(2*k))*(6*(k*n)+2)+5) (k*n) := by
  have leaf (p : Cell n) : CSize (1-X p : MvPolynomial (Cell n) ℚ) 5 1 := by
    have minus := (CSize.const (X:=Cell n) (-1:ℚ)).mul (CSize.var p)
    have one := (CSize.const (X:=Cell n) (1:ℚ)).mono (s':=1) (d':=1) le_rfl (by decide)
    simpa [sub_eq_add_neg] using one.add minus
  have block (r : Rect n) (h : r∈bank n k) :
      CSize (∏ p ∈ cells r,(1-X p : MvPolynomial (Cell n) ℚ)) (6*(k*n)+1) (k*n) := by
    have small : min r.1.card r.2.card≤k := (mem_filter.mp h).2.2
    have l : r.1.card≤n := by simpa using r.1.card_le_univ
    have t : r.2.card≤n := by simpa using r.2.card_le_univ
    have cap : (cells r).card≤k*n := by
      rw [cells,card_product]
      rcases le_total r.1.card r.2.card with lt|lt
      · exact Nat.mul_le_mul ((min_eq_left lt) ▸ small) t
      · rw [mul_comm]; exact Nat.mul_le_mul ((min_eq_right lt) ▸ small) l
    apply (CSize.prod (cells r) fun p _ => leaf p).mono <;> omega
  have neg := (CSize.const (X:=Cell n) (-1:ℚ)).mul (CSize.sum (bank n k) block)
  have one := (CSize.const (X:=Cell n) (1:ℚ)).mono (s':=1) (d':=k*n) le_rfl (Nat.zero_le _)
  have h := one.add (by simpa only [Nat.zero_add] using neg)
  have cap := Nat.mul_le_mul_right (6*(k*n)+2) (polynomial_bound n k)
  apply (show CSize (polynomial (bank n k)) _ _ from by simpa [polynomial,sub_eq_add_neg] using h).mono
  · simp only [Nat.add_assoc,show 1+1=(2:ℕ) by rfl]
    omega
  · rfl


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCircuit
