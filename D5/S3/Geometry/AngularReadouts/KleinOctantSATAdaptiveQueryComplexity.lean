/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAdaptiveQueryComplexity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAdaptiveQueryComplexity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Determine the exact number of worst-case deterministic adaptive scalar file queries for the rational permanent at every matrix order, including zero, arbitrary stopping and repeated nonnegative nodes. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveBoardCollision
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTwoQueries

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveQueryComplexity
open KleinOctantSATAdaptiveTranscript (Strategy result)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open KleinOctantSATFixedQueryComplexity (Recovers)
set_option autoImplicit false

def Correct {r : ℕ} (k : ℕ) (s : Strategy r) :=
  ∀ A : Matrix (Fin k) (Fin k) ℚ,result s (fileValue A)=A.permanent

private theorem no_more (s : Strategy 0) (f g : ℚ → ℚ) : result s f=result s g := by cases s; rfl

private theorem single {k r : ℕ} (hr : r≤1) (s : Strategy r) (h : Correct k s) : Recovers k 1 := by
  interval_cases r
  · cases s with
    | done y => exact ⟨fun _ => 0,fun _ => y,by simp,h⟩
  · cases s with
    | done y => exact ⟨fun _ => 0,fun _ => y,by simp,h⟩
    | ask t ht next =>
      refine ⟨fun _ => t,fun v => result (next (v 0)) (fun _ => 0),fun _ => ht,?_⟩
      intro A
      exact (no_more (next (fileValue A t)) _ (fileValue A)).trans (h A)

theorem lower {k r : ℕ} (hk : 0<k) (s : Strategy r) (h : Correct k s) : k+1≤r := by
  by_contra! small
  have bound : r≤k := by omega
  cases k with
  | zero => omega
  | succ d =>
    cases d with
    | zero =>
      have fixed := single bound s h
      have absurd := KleinOctantSATFixedQueryComplexity.lower hk fixed
      omega
    | succ d =>
      apply KleinOctantSATAdaptiveTranscript.obstruction (KleinOctantSATArrowBaseline.board (d+1)) _ s h
      intro ts len ht
      exact KleinOctantSATAdaptiveBoardCollision.files (Nat.zero_lt_succ _) ts (len.trans bound) ht

theorem exact_complexity (k : ℕ) :
    let n := if k=0 then 0 else k+1
    (∃ s : Strategy n,Correct k s) ∧ ∀ r (s : Strategy r),Correct k s → n≤r := by
  cases k with
  | zero =>
    refine ⟨⟨.done 1,?_⟩,fun _ _ _ => Nat.zero_le _⟩
    intro A; simp [result,Matrix.permanent]
  | succ d => exact ⟨KleinOctantSATAdaptiveTwoQueries.upper _,fun _ s => lower (Nat.zero_lt_succ _) s⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveQueryComplexity
