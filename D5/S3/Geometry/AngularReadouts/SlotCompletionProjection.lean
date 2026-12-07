/- GID: D5/S3/Geometry/AngularReadouts/SlotCompletionProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotCompletionProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An immutable single-slot history preserves the graph reduction and the permanent projection when ordered completions carry the weights. -/
import D5.S3.Geometry.AngularReadouts.SlotCompletion
import D5.S3.Geometry.AngularReadouts.IntervalGraphCompiler
import D5.S3.Geometry.AngularReadouts.IntervalRookPermanent

namespace D5.S3.Geometry.AngularReadouts.SlotCompletionProjection
open SlotCompletion IntervalSlotReader IntervalTape IntervalRecordCount
set_option autoImplicit false

theorem graph {v : ℕ} (es : List (IntervalGraphCompiler.Edge v)) :
    (completions (List.replicate (IntervalGraphCompiler.length es) (2,5))
      ((IntervalGraphCompiler.compile es).map shift)).Nonempty ↔
    ∃ c : IntervalGraphCompiler.Coloring v, IntervalGraphCompiler.Proper c es := by
  obtain ⟨f⟩ := IntervalGraphCompiler.compiled_fiber (fun _ => 0) es
  rw [completions_image _ _ f.windows_fit,Finset.image_nonempty,← IntervalGraphCompiler.feasible_iff]
  simp only [Finset.Nonempty,mem_records]

theorem sum_orientation {R : Type*} [AddCommMonoid R] (n : ℕ) (ws : List Window)
    (fit : ∀ w ∈ ws, Fits n w) (weight : List Bool → R) :
    ∑ gs ∈ completions (List.replicate n (2,5)) (ws.map shift), weight (gs.map orientation) =
      ∑ bs ∈ records n ws, weight bs := by
  classical
  have read (xs : List Bool) : (xs.map SlotCompletion.hidden).map orientation=xs := by
    simp [List.map_map,Function.comp_def,read_hidden]
  have inj : Function.Injective (List.map SlotCompletion.hidden) := Function.LeftInverse.injective read
  rw [completions_image _ _ fit,Finset.sum_image (fun _ _ _ _ h => inj h)]
  simp only [read]

open IntervalDifferenceCompiler IntervalWeightedSum IntervalTerminalWeight

noncomputable def family (k : ℕ) : MvPolynomial (IntervalRookPermanent.Coordinate k) ℚ :=
  let es := IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard k)
  ∑ gs ∈ completions (List.replicate (length es+1) (2,5)) ((compile es).map shift),
    let xs := gs.map orientation
    monomial (fun i => MvPolynomial.X (some i)) (decode xs) *
      (if xs[length es]?.getD false then MvPolynomial.X none else 1)

theorem same_family (k : ℕ) : family k=IntervalRookPermanent.family k := by
  let es := IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard k)
  have fit (w) (hw : w ∈ compile es) : Fits (length es+1) w :=
    ⟨(compile_fits es w hw).1,Nat.le_succ_of_le (compile_fits es w hw).2⟩
  exact sum_orientation (R:=MvPolynomial (IntervalRookPermanent.Coordinate k) ℚ) _ _ fit
    (fun xs => monomial (fun i => MvPolynomial.X (some i)) (decode xs) *
      (if xs[length es]?.getD false then MvPolynomial.X none else 1))

theorem permanent {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin k) (Fin k) R) :
    MvPolynomial.aeval (IntervalRookPermanent.projectVariable A) (family k)=A.permanent := by
  rw [same_family,IntervalRookPermanent.aeval_family]

end D5.S3.Geometry.AngularReadouts.SlotCompletionProjection
