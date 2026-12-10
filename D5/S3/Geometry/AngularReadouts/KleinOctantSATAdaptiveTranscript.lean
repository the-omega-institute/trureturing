/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAdaptiveTranscript
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAdaptiveTranscript
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Model bounded deterministic scalar queries with arbitrary rational-answer branching and early stopping, and prove identical answers on the realized trace force identical returns. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedQueryComplexity

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTranscript
open KleinOctantSATTwoClauseFixedNodes (fileValue)
set_option autoImplicit false

inductive Strategy : ℕ → Type where
  | done {r : ℕ} (answer : ℚ) : Strategy r
  | ask {r : ℕ} (node : ℚ) (nonnegative : 0≤node) (next : ℚ → Strategy r) : Strategy (r+1)

def result {r : ℕ} : Strategy r → (ℚ → ℚ) → ℚ
  | .done y, _ => y
  | .ask t _ next, f => result (next (f t)) f

def trace {r : ℕ} : Strategy r → (ℚ → ℚ) → List ℚ
  | .done _, _ => []
  | .ask t _ next, f => t :: trace (next (f t)) f

theorem length {r : ℕ} (s : Strategy r) (f : ℚ → ℚ) : (trace s f).length≤r := by
  induction s with
  | done => simp [trace]
  | ask t _ next ih => simpa only [trace,List.length_cons,Nat.succ_le_succ_iff] using ih (f t)

theorem nonnegative {r : ℕ} (s : Strategy r) (f : ℚ → ℚ) : ∀ t∈trace s f,0≤t := by
  induction s with
  | done => simp [trace]
  | ask t ht next ih => simpa [trace,ht] using ih (f t)

theorem agree {r : ℕ} (s : Strategy r) (f g : ℚ → ℚ) (h : ∀ t∈trace s f,f t=g t) :
    result s f=result s g ∧ trace s f=trace s g := by
  induction s with
  | done => exact ⟨rfl,rfl⟩
  | ask t _ next ih =>
    have eq := h t (List.mem_cons_self ..)
    have rest := ih (f t) (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [result,trace,←eq,rest.1,rest.2,and_self]

/-- A fixed base input can defeat any strategy if every short list on that input has a collision. -/
theorem obstruction {k r : ℕ} (A : Matrix (Fin k) (Fin k) ℚ)
    (hit : ∀ ts : List ℚ, ts.length≤r → (∀ t∈ts,0≤t) →
      ∃ B : Matrix (Fin k) (Fin k) ℚ, (∀ t∈ts,fileValue A t=fileValue B t) ∧ A.permanent≠B.permanent)
    (s : Strategy r) : ¬∀ B : Matrix (Fin k) (Fin k) ℚ,result s (fileValue B)=B.permanent := by
  intro correct
  obtain ⟨B,same,ne⟩ := hit (trace s (fileValue A)) (length ..) (nonnegative s _)
  exact ne ((correct A).symm.trans ((agree s _ _ same).1.trans (correct B)))

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAdaptiveTranscript
