/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAdaptiveTwoBoard
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAdaptiveTwoBoard
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Give a fixed two-by-two baseline and positive rational perturbations realizing prescribed two-node collisions against that same baseline on the actual file curve. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardSum
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTranscript

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTwoBoard
open Polynomial
open KleinOctantSATArrowBoardSum (weightedMatrix top weightedPiece weightedLocal grouped_weighted)
open KleinOctantSATArrowBoardModels (allow)
open KleinOctantSATTwoClauseRookCurve (curve)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open SignedPermanentInterpolation (entry)
set_option autoImplicit false

def board (a b c : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := weightedMatrix (d:=1) ![-b,a] ![0,c]

theorem evaluate (a b c x : ℚ) (ha : 0≤a) (hb : 0<b) (hc : 0≤c) :
    (curve (board a b c)).eval x=(1+b)*(1+x)^2+(c+a-b+b*c)*(1+x)-b*c := by
  have nonneg (i : Fin 2) : 0≤(![0,c] : Fin 2 → ℚ) i := by fin_cases i <;> simp [hc]
  rw [board,grouped_weighted _ _ nonneg,Fintype.sum_option]
  simp only [KleinOctantSATArrowBoardModels.I, Nat.reduceAdd] at *
  simp [Fin.sum_univ_two,Fin.sum_univ_three,Fin.prod_univ_two,weightedLocal,weightedPiece,allow,top,entry,
    not_lt.mpr ha,neg_lt_zero.mpr hb]
  ring

theorem perturb (u v : ℚ) (hu : 0≤u) (hv : 0≤v) :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℚ) (e : ℚ), 0<e ∧
      ∀ x,(curve B).eval x-(curve (board 1 1 1)).eval x=e*(x-u)*(x-v) := by
  let U := 1+u
  let V := 1+v
  have hU : 0<U := by dsimp [U]; linarith
  have hV : 0<V := by dsimp [V]; linarith
  let e := 1/(1+2*(U+V+U*V))
  have he : 0<e := by dsimp [e]; positivity
  have clear : e*(1+2*(U+V+U*V))=1 := by dsimp [e]; field_simp
  have hs := mul_pos he (add_pos hU hV)
  have hp := mul_pos he (mul_pos hU hV)
  have T : e*(U+V)<1 := by linarith only [clear,hp,he,hs]
  have P : e*(U*V)<1 := by linarith only [clear,hp,he,hs]
  let b := 1+e
  let c := (1-e*(U*V))/b
  have hb : 0<b := by dsimp [b]; linarith
  have hc : 0<c := div_pos (sub_pos.mpr P) hb
  have hc1 : c≤1 := by apply (div_le_iff₀ hb).mpr; dsimp [b]; linarith
  have c_eq : b*c=1-e*(U*V) := by dsimp [c]; field_simp
  let a := 2-e*(U+V)-c+b-b*c
  have ha : 0<a := by dsimp [a]; nlinarith only [hc1,T,mul_le_mul_of_nonneg_left hc1 hb.le]
  refine ⟨board a b c,e,he,?_⟩
  intro x
  rw [evaluate _ _ _ _ ha.le hb hc.le,evaluate 1 1 1 _ (by norm_num) (by norm_num) (by norm_num)]
  dsimp only [a]
  have coeff' : c+(2-e*(U+V)-c+b-b*c)-b+b*c=2-e*(U+V) := by ring
  rw [coeff',c_eq]
  dsimp only [U,V,b]
  ring

theorem hits (u v : ℚ) (hu : 0≤u) (hv : 0≤v) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℚ, fileValue (board 1 1 1) u=fileValue B u ∧
      fileValue (board 1 1 1) v=fileValue B v ∧ (board 1 1 1).permanent≠B.permanent := by
  obtain ⟨B,e,he,h⟩ := perturb u v hu hv
  refine ⟨B,?_,?_,?_⟩
  · simp only [fileValue,KleinOctantSATTwoClauseNonnegativeQueries.sample,Option.getD_some]
    exact (sub_eq_zero.mp (by simpa using h u)).symm
  · simp only [fileValue,KleinOctantSATTwoClauseNonnegativeQueries.sample,Option.getD_some]
    exact (sub_eq_zero.mp (by simpa using h v)).symm
  · have eq := h (-1)
    rw [KleinOctantSATTwoClauseRookCurve.at_signed,KleinOctantSATTwoClauseRookCurve.at_signed] at eq
    exact Ne.symm (sub_ne_zero.mp (eq ▸ mul_ne_zero (mul_ne_zero he.ne' (by linarith)) (by linarith)))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTwoBoard
