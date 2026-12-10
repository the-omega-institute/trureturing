/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarGridExtension
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarGridExtension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Extend any sufficiently low-degree polynomial identity among fixed scalar queries from each signed integer grid to every rational matrix of the same order. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBoardMultiaffine
import Mathlib.Combinatorics.Nullstellensatz

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarGridExtension
open Finset MvPolynomial
open KleinOctantSATSignedBoardMultiaffine (Cells board sample)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
set_option autoImplicit false
variable {k r : ℕ}

private theorem substitution_degree {σ τ : Type} (p : MvPolynomial σ ℚ) (g : σ → MvPolynomial τ ℚ)
    (i : τ) (hg : ∀ j,(g j).degreeOf i≤1) : (eval₂ C g p).degreeOf i≤p.totalDegree := by
  classical
  rw [eval₂_eq]
  apply (degreeOf_sum_le ..).trans
  apply Finset.sup_le
  intro m hm
  apply (degreeOf_C_mul_le ..).trans
  apply (degreeOf_prod_le ..).trans
  apply le_trans _ (le_totalDegree hm)
  change _ ≤ ∑ j ∈ m.support, m j
  apply sum_le_sum
  intro j _
  exact (degreeOf_pow_le ..).trans (by simpa using Nat.mul_le_mul_left (m j) (hg j))

def grid (N : ℕ) : Finset ℚ := (range N).image (Nat.cast : ℕ → ℚ)

theorem grid_card (N : ℕ) : (grid N).card=N := by
  rw [grid,card_image_of_injective _ Nat.cast_injective,card_range]

def ReadsGrid (k N : ℕ) (t : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :=
  ∀ (s : Cells k → Bool) (x : Cells k → ℚ), (∀ c,x c∈grid N) →
    eval (fun j => fileValue (board s x) (t j)) p=(board s x).permanent

theorem extend {N : ℕ} (t : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ)
    (hN : 1<N) (small : p.totalDegree<N) (h : ReadsGrid k N t p) (A : Matrix (Fin k) (Fin k) ℚ) :
    eval (fun j => fileValue A (t j)) p=A.permanent := by
  obtain ⟨s,v,hv,rfl⟩ := KleinOctantSATSignedBoardMultiaffine.represent A
  let g := fun j => sample s (t j)
  let f := eval₂ C g p-sample s (-1)
  have deg (i : Cells k) : f.degreeOf i<(grid N).card := by
    rw [grid_card]
    apply lt_of_le_of_lt (degreeOf_sub_le ..)
    exact max_lt ((substitution_degree p g i (fun j => KleinOctantSATSignedBoardMultiaffine.multiaffine s (t j) i)).trans_lt small)
      ((KleinOctantSATSignedBoardMultiaffine.multiaffine s (-1) i).trans_lt hN)
  have at_x (x : Cells k → ℚ) (hx : ∀ c,0≤x c) :
      eval x f=eval (fun j => fileValue (board s x) (t j)) p-(board s x).permanent := by
    rw [show f=eval₂ C g p-sample s (-1) from rfl,map_sub,←eval_assoc,
      KleinOctantSATSignedBoardMultiaffine.permanent s hx]
    have vals : eval x ∘ g=(fun j => fileValue (board s x) (t j)) :=
      funext fun j => KleinOctantSATSignedBoardMultiaffine.file s hx (t j)
    rw [vals]
  have vanishes : f=0 := by
    apply eq_zero_of_eval_zero_at_prod_finset f (fun _ => grid N) deg
    intro x hx
    have nn (c : Cells k) : 0≤x c := by
      obtain ⟨a,_,ha⟩ := mem_image.mp (hx c)
      exact ha ▸ Nat.cast_nonneg a
    rw [at_x x nn,h s x hx,sub_self]
  apply sub_eq_zero.mp
  rw [←at_x v hv,vanishes,map_zero]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarGridExtension
