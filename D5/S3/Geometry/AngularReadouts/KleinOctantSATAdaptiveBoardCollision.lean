/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAdaptiveBoardCollision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAdaptiveBoardCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every list of at most k rational probes avoiding minus one admits a collision against the same order-k base board for k at least two. The file traces coincide and the permanent changes. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowPerturbation
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTranscript

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveBoardCollision
open Finset Polynomial Filter
open scoped Topology
open KleinOctantSATArrowBoardModels (I)
open KleinOctantSATArrowBaseline (board base)
open KleinOctantSATArrowPerturbation (line)
open KleinOctantSATTwoClauseRookCurve (curve)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
set_option autoImplicit false

theorem collision {d : ℕ} (hd : 0<d) (ts : List ℚ) (length : ts.length≤d+1)
    (avoids : ∀ t∈ts,t≠ -1) : ∃ B : Matrix (I d) (I d) ℚ,
      (∀ t∈ts, (curve (board d)).eval t=(curve B).eval t) ∧ (board d).permanent≠B.permanent := by
  let p := Lagrange.nodal (Finset.univ : Finset (Fin ts.length)) ts.get
  have deg : p.natDegree≤d+1 := by simpa only [p,Lagrange.natDegree_nodal,card_univ,Fintype.card_fin] using length
  let j : I d := ⟨1,by omega⟩
  have ne : j≠0 := by intro eq; have e := congrArg (Fin.val (n:=d+1)) eq; contradiction
  have near := KleinOctantSATArrowPerturbation.along p deg j ne
  have right := near.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℚ)))
  have positive : ∀ᶠ e : ℚ in 𝓝[>] (0:ℚ),0<e := self_mem_nhdsWithin
  obtain ⟨e,he,B,eq⟩ := (positive.and right).exists
  have pos : 0<e := he
  have match' (x : ℚ) : (curve B).eval x=(base d).eval x+e*p.eval x := by rw [eq,line,eval_add,eval_mul,eval_C]
  refine ⟨B,?_,?_⟩
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    rw [match',show p.eval (ts.get i)=0 from Lagrange.eval_nodal_at_node (mem_univ i),mul_zero,add_zero]
  · have val : p.eval (-1)≠0 := Lagrange.eval_nodal_not_at_node (fun i _ eq => avoids _ (ts.get_mem i) eq.symm)
    have apart := mul_ne_zero pos.ne' val
    have eval := match' (-1)
    change (curve B).eval (-1)=(curve (board d)).eval (-1)+_ at eval
    rw [KleinOctantSATTwoClauseRookCurve.at_signed,KleinOctantSATTwoClauseRookCurve.at_signed] at eval
    intro same; rw [same] at eval; exact apart (by linarith)

theorem files {d : ℕ} (hd : 0<d) (ts : List ℚ) (length : ts.length≤d+1) (ht : ∀ t∈ts,0≤t) :
    ∃ B : Matrix (I d) (I d) ℚ, (∀ t∈ts,fileValue (board d) t=fileValue B t) ∧ (board d).permanent≠B.permanent := by
  obtain ⟨B,h,ne⟩ := collision hd ts length (by intro t mem; have := ht t mem; linarith)
  refine ⟨B,?_,ne⟩
  intro t mem
  simpa only [fileValue,KleinOctantSATTwoClauseNonnegativeQueries.sample,Option.getD_some] using h t mem

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveBoardCollision
