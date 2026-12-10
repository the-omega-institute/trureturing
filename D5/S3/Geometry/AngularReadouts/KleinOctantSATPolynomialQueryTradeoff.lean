/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPolynomialQueryTradeoff
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPolynomialQueryTradeoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prove the fixed-node query versus total-degree tradeoff on signed integer boards, with an explicit rational input-bit budget. One extra query permits a linear readout at every order. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarGridExtension
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedQueryComplexity
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalBoardClearing

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPolynomialQueryTradeoff
open Finset MvPolynomial
open KleinOctantSATScalarGridExtension (ReadsGrid grid)
open KleinOctantSATSignedBoardMultiaffine (Cells board)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open KleinOctantSATRationalBoardClearing (inputBits entryBits)
set_option autoImplicit false
variable {k r : ℕ}

/-- The nodes can depend arbitrarily on the precision bound and the order. -/
theorem grid_lower {N : ℕ} (hk : 0<k) (hr : r≤k) (hN : 1<N)
    (t : Fin r → ℚ) (ht : ∀ i,0≤t i) (p : MvPolynomial (Fin r) ℚ)
    (reads : ReadsGrid k N t p) : N≤p.totalDegree := by
  by_contra! small
  have allA := KleinOctantSATScalarGridExtension.extend t p hN small reads
  obtain ⟨A,B,same,ne⟩ := KleinOctantSATFixedQueryComplexity.collision hk hr t ht
  have eq := congrArg (fun ys => eval ys p) (funext same)
  exact ne ((allA A).symm.trans (eq.trans (allA B)))

theorem grid_bits {h : ℕ} (s : Cells k → Bool) (x : Cells k → ℚ)
    (hx : ∀ c,x c∈grid (2^h)) : inputBits (board s x)≤k*k*(h+1) := by
  have each (i j : Fin k) : entryBits (board s x i j)≤h+1 := by
    let c := ThreeLiteralRookClauses.cell i j
    obtain ⟨a,ha,he⟩ := mem_image.mp (hx c)
    have bits : a.size≤h := Nat.size_le.mpr (mem_range.mp ha)
    change entryBits (if s c then -x c else x c)≤h+1
    rw [←he]
    cases s c <;> simpa [entryBits,Nat.size_one] using bits
  have hh := sum_le_sum (s:=univ) (fun (j : Fin k) _ => sum_le_sum (s:=univ) (fun (i : Fin k) _ => each i j))
  simpa [inputBits,Nat.mul_assoc] using hh

theorem bit_lower {h b : ℕ} (hk : 0<k) (hr : r≤k) (precision : 0<h) (budget : k*k*(h+1)≤b)
    (t : Fin r → ℚ) (ht : ∀ i,0≤t i) (p : MvPolynomial (Fin r) ℚ)
    (reads : ∀ A : Matrix (Fin k) (Fin k) ℚ, inputBits A≤b →
      eval (fun j => fileValue A (t j)) p=A.permanent) : 2^h≤p.totalDegree := by
  apply grid_lower hk hr (Nat.one_lt_two_pow_iff.mpr precision.ne') t ht p
  intro s x hx
  exact reads _ ((grid_bits s x hx).trans budget)

/-- Linear interpolation provides the matching query count for degree below N. -/
theorem linear_upper (k : ℕ) :
    ∃ (t : Fin (k+1) → ℚ) (p : MvPolynomial (Fin (k+1)) ℚ), (∀ j,0≤t j) ∧ p.totalDegree≤1 ∧
      ∀ A : Matrix (Fin k) (Fin k) ℚ, eval (fun j => fileValue A (t j)) p=A.permanent := by
  obtain ⟨⟨t,c,ht,h⟩,_⟩ := KleinOctantSATTwoClauseFixedNodes.file_optimal (k:=k) (r:=0)
  refine ⟨t,∑ j, C (c j)*X j,ht,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro j _
    simpa only [totalDegree_C,totalDegree_X,zero_add] using totalDegree_mul (C (c j)) (X j)
  · intro A
    simpa only [map_sum,map_mul,eval_C,eval_X] using (h A).symm

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPolynomialQueryTradeoff
