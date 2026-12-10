/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATRationalQueryBarrier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATRationalQueryBarrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A pole-free quotient reading only fixed scalar answers requires exponential numerator or denominator degree. Nonnegative diagonal boards and one negative cell suffice, with a quadratic total bit budget at precision equal to the order. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMonicDiagonalCollision
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalDiagonalIdentity

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalQueryBarrier
open Finset MvPolynomial
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open KleinOctantSATScalarGridExtension (grid)
open KleinOctantSATNegativeDiagonalWitness (witness value)
open KleinOctantSATRationalBoardClearing (inputBits)
set_option autoImplicit false
variable {k r : ℕ}

def Reads (t : Fin r → ℚ) (p q : MvPolynomial (Fin r) ℚ) (A : Matrix (Fin k) (Fin k) ℚ) :=
  let y := fun i => fileValue A (t i)
  eval y q≠0 ∧ eval y p/eval y q=A.permanent

theorem lower {d N : ℕ} (t : Fin r → ℚ) (hr : r≤d+1) (ht : ∀ i,t i≠ -1)
    (p q : MvPolynomial (Fin r) ℚ)
    (positive : ∀ x : Fin (d+1) → ℚ, (∀ i,x i∈grid N) → Reads t p q (Matrix.diagonal x))
    (negative : Reads t p q (witness d)) : N ≤ max p.totalDegree (q.totalDegree+1) := by
  by_contra! small
  obtain ⟨v,matchNodes,diff⟩ := KleinOctantSATMonicDiagonalCollision.collision t hr ht
  have onGrid (x : Fin (d+1) → ℚ) (hx : ∀ i,x i∈grid N) := (div_eq_iff (positive x hx).1).mp (positive x hx).2
  have extended := KleinOctantSATRationalDiagonalIdentity.extend t p q small
    (fun x hx => by simpa only [Matrix.permanent_diagonal] using onGrid x hx) v
  let y := fun i => value d (t i)
  have castEval (a : MvPolynomial (Fin r) ℚ) :
      eval₂ (Rat.castHom ℂ) (fun i => (y i : ℂ)) a=(eval y a : ℂ) := by
    change _=(Rat.castHom ℂ) (eval₂ (RingHom.id ℚ) y a)
    rw [eval₂_comp_left,RingHom.comp_id]
    rfl
  dsimp only at extended
  simp_rw [matchNodes] at extended
  change eval₂ (Rat.castHom ℂ) (fun i => (y i : ℂ)) p=
    (∏ j,v j)*eval₂ (Rat.castHom ℂ) (fun i => (y i : ℂ)) q at extended
  rw [castEval,castEval] at extended
  have hn := negative
  simp only [Reads,KleinOctantSATNegativeDiagonalWitness.file_value,
    KleinOctantSATNegativeDiagonalWitness.at_permanent] at hn
  have quotient := (div_eq_iff hn.1).mp hn.2
  have atW : (eval y p : ℂ)=(value d (-1) : ℂ)*(eval y q : ℂ) := by exact_mod_cast quotient
  have nz : (eval y q : ℂ)≠0 := by exact_mod_cast hn.1
  exact diff (mul_right_cancel₀ nz (extended.symm.trans atW))

theorem bit_lower {h b : ℕ} (hk : 0<k) (hh : 0<h) (budget : k*k+k*h≤b)
    (t : Fin r → ℚ) (hr : r≤k) (ht : ∀ j,t j≠ -1) (p q : MvPolynomial (Fin r) ℚ)
    (correct : ∀ A : Matrix (Fin k) (Fin k) ℚ, inputBits A≤b → Reads t p q A) :
    2^h ≤ max p.totalDegree (q.totalDegree+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply lower t hr ht p q
  · intro x hx
    exact correct _ ((KleinOctantSATNegativeDiagonalWitness.grid_cost x hx).trans budget)
  · exact correct _ ((KleinOctantSATNegativeDiagonalWitness.witness_cost d hh).trans budget)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalQueryBarrier
