/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallCircuitTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallCircuitTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An s-gate circuit for the full Hall polynomial of order 2n gives an explicit polynomial gate bound for the generic permanent of order n over the rationals. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSymbolicReduction
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallVNP
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.PermValiant

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCircuitTransfer
set_option autoImplicit false

open Finset MvPolynomial Nc KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles
open KleinOctantSATHallThreshold KleinOctantSATHallPaddedRectangles KleinOctantSATHallPaddedQueries
open KleinOctantSATHallSymbolicReduction KleinOctantSATHallSieveInterpolation InterpolationBinaryWeights
variable {n s : ℕ}

theorem doubled_bank (n : ℕ) : bank (n+n) (n+n) = bank (n+n) n := by
  apply Finset.ext
  intro r
  unfold bank
  rw [mem_filter,mem_filter]
  simp only [mem_univ,true_and,radius]
  omega

private theorem affine (z : ℚ) (F : Mask n) (p : Cell (n+n)) : IsAffine (leaf z F p) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨i,rfl⟩ := number.surjective a
  obtain ⟨j,rfl⟩ := number.surjective b
  cases i with
  | inl i =>
    cases j with
    | inl j => exact Or.inr ⟨(i,j),-z,0,by simp [leaf]⟩
    | inr j => left; by_cases h : Sum.inr j∈F
               · exact ⟨0,by simp [leaf,allowedRow,allowedCol,h]⟩
               · exact ⟨1,by simp [leaf,allowedRow,allowedCol,h]⟩
  | inr i =>
    cases j with
    | inl j => left; by_cases h : Sum.inl i∈F
               · exact ⟨0,by simp [leaf,allowedRow,allowedCol,h]⟩
               · exact ⟨1,by simp [leaf,allowedRow,allowedCol,h]⟩
    | inr j => left; by_cases h : Sum.inl i∈F ∧ Sum.inr j∈F
               · exact ⟨0,by simp [leaf,allowedRow,allowedCol,h]⟩
               · exact ⟨1,by simp [leaf,allowedRow,allowedCol,h]⟩

private theorem scale {p : MvPolynomial (Cell n) ℚ} (c : ℚ) (h : Computes p s) :
    Computes (C c * p) (s+2) :=
  ((CSize.const c).1.join h (Or.inr rfl)).mono (by omega)

private theorem complement {p : MvPolynomial (Cell n) ℚ} (h : Computes p s) :
    Computes (1-p) (s+4) := by
  have minus := scale (-1) h
  have one := (CSize.const (X:=Cell n) (1:ℚ)).1
  exact (one.join minus (Or.inl (by simp [sub_eq_add_neg]))).mono (by omega)

private theorem finite_sum {m : ℕ} {f : Fin m → MvPolynomial (Cell n) ℚ}
    (h : ∀ i, Computes (f i) s) : Computes (∑ i, f i) (m*(s+1)+1) := by
  have each (i : Fin m) : CSize (f i) s (univ.sup fun j => (f j).totalDegree) :=
    ⟨h i,le_sup (f:=fun j => (f j).totalDegree) (mem_univ i)⟩
  simpa only [card_univ,Fintype.card_fin] using (CSize.sum univ (fun i _ => each i)).1

def gates (n s : ℕ) := (n*n+1)*(2*n*(5*s+7)+8)+1

theorem transfer (h : Computes (polynomial (bank (n+n) (n+n))) s) :
    Computes (genPerm ℚ n) (gates n s) := by
  rw [doubled_bank] at h
  rw [genPerm,permanent_identity]
  apply finite_sum
  intro j
  apply scale
  apply complement
  apply finite_sum
  intro d
  apply scale
  apply complement
  exact h.aeval _ (affine _ _)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallCircuitTransfer
