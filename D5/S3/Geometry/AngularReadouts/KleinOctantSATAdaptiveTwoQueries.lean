/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAdaptiveTwoQueries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAdaptiveTwoQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prove the exact worst-case number of deterministic adaptive scalar file queries for two-by-two rational matrices. Realized traces may stop early and contain repeated nodes. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTwoBoard

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTwoQueries
open KleinOctantSATAdaptiveTranscript (Strategy result)
open KleinOctantSATFixedQueryComplexity (Recovers)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open KleinOctantSATAdaptiveTwoBoard (board hits)
set_option autoImplicit false

def fixed {r : ℕ} (t : Fin r → ℚ) (ht : ∀ i,0≤t i) (decode : (Fin r → ℚ) → ℚ) : Strategy r :=
  match r with
  | 0 => .done (decode Fin.elim0)
  | _+1 => .ask (t 0) (ht 0) (fun y => fixed (fun i => t i.succ) (fun i => ht i.succ)
      (fun ys => decode (Fin.cases y ys)))

theorem fixed_result {r : ℕ} (t : Fin r → ℚ) (ht : ∀ i,0≤t i) (decode : (Fin r → ℚ) → ℚ) (f : ℚ → ℚ) :
    result (fixed t ht decode) f=decode (fun i => f (t i)) := by
  induction r with
  | zero => apply congrArg decode; funext i; exact i.elim0
  | succ r ih =>
    rw [fixed,result,ih]
    apply congrArg decode; funext i; cases i using Fin.cases <;> rfl

theorem upper (k : ℕ) : ∃ s : Strategy (k+1), ∀ A : Matrix (Fin k) (Fin k) ℚ,result s (fileValue A)=A.permanent := by
  obtain ⟨t,read,ht,correct⟩ := KleinOctantSATFixedQueryComplexity.upper k
  exact ⟨fixed t ht read,fun A => (fixed_result ..).trans (correct A)⟩

theorem lower {r : ℕ} (hr : r≤2) (s : Strategy r) :
    ¬∀ A : Matrix (Fin 2) (Fin 2) ℚ,result s (fileValue A)=A.permanent := by
  apply KleinOctantSATAdaptiveTranscript.obstruction (board 1 1 1) _ s
  intro ts len ht
  have short : ts.length≤2 := len.trans hr
  cases ts with
  | nil =>
    obtain ⟨B,_,_,ne⟩ := hits 0 0 le_rfl le_rfl
    exact ⟨B,by simp,ne⟩
  | cons u more =>
    have hu := ht u (by simp)
    cases more with
    | nil =>
      obtain ⟨B,e,_,ne⟩ := hits u u hu hu
      exact ⟨B,by simpa using e,ne⟩
    | cons v tail =>
      have hv := ht v (by simp)
      have nil : tail=[] := List.length_eq_zero_iff.mp (by simpa using short)
      subst tail
      obtain ⟨B,a,b,ne⟩ := hits u v hu hv
      exact ⟨B,by simpa using And.intro a b,ne⟩

theorem exact_complexity : (∃ s : Strategy 3, ∀ A : Matrix (Fin 2) (Fin 2) ℚ,result s (fileValue A)=A.permanent) ∧
    ∀ r (s : Strategy r), (∀ A : Matrix (Fin 2) (Fin 2) ℚ,result s (fileValue A)=A.permanent) → 3≤r := by
  refine ⟨upper 2,?_⟩
  intro r s correct
  by_contra small
  exact lower (by omega) s correct

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTwoQueries
