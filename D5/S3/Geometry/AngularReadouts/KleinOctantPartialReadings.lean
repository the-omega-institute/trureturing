/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPartialReadings
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPartialReadings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Arbitrary lists of noisy half-arc observations reduce to a source check and unary masks on the original positive one-in-three assignment. A varying observation distinguishes the two copy states and excludes at least one possible winner in a clause. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantProbeVerifier

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPartialReadings
open KleinOctantProbePositions KleinOctantProbePackets KleinOctantUniformFormula KleinOctantFivePorts
open KleinOctantFormulaSignals KleinOctantFormulaPorts KleinOctantBareLinks ExactOneRookBlocks
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)

abbrev Trace := Bool → Block F → List (Edge × Tick)
def Compatible (T : Trace F) (z : Config F) : Prop := ∀ n i, ∀ r ∈ T n i,
    close r.2 (edgeValue (z.val n i).2.core r.1)=true

def localOK (L : List (Edge × Tick)) (n : Bool) (t : Tag) :=
  ∀ r ∈ L, close r.2 (label n t r.1)=true

def copyTag (b : Bool) : Tag := if b then 5 else 0
def clauseTag : Fin 3 → Tag := ![1,2,3]
def sources (T : Trace F) := ∀ n s, localOK (T n (.inr s)) n 0
def copyMask (T : Trace F) (x : Fin v) (b : Bool) :=
  ∀ n (k : Fin (degree F x+1)), localOK (T n (.inl (.inr ⟨x,k⟩))) n (copyTag b)
def winnerMask (T : Trace F) (c : Fin m) (j : Fin 3) :=
  ∀ n, localOK (T n (.inl (.inl c))) n (clauseTag j)
def unary (T : Trace F) (x : Fin v) (b : Bool) :=
  copyMask F T x b ∧ ∀ c j, F c j=x → b=true → winnerMask F T c j

private theorem hit_char (a : Fin 3 → Bool) (h : ∃! j, a j=true) :
    ∀ j, a j=true ↔ j=hit a := by revert h; revert a; unfold ExistsUnique; decide +kernel

private theorem clause_tag (a : Fin 3 → Bool) (h : ∃! j, a j=true) :
    tag (fun p => p.elim false (clauseWord a))=clauseTag (hit a) := by
  revert h; revert a; unfold ExistsUnique; decide +kernel

theorem encoded_source (a : {a // Satisfies F a}) (n : Bool) (s : Station F) :
    tag (((assignments F a).val n (.inr s)).1)=0 := rfl

theorem encoded_copy (a : {a // Satisfies F a}) (n : Bool) (s : Station F) :
    tag (((assignments F a).val n (.inl (.inr s))).1)=copyTag (a.val s.1) := by
  change tag (fun p => p.elim true (fun _ => a.val s.1))=_
  cases a.val s.1 <;> rfl

theorem encoded_clause (a : {a // Satisfies F a}) (n : Bool) (c : Fin m) :
    tag (((assignments F a).val n (.inl (.inl c))).1)=clauseTag (hit (a.val ∘ F c)) :=
  clause_tag _ (a.property c)

theorem normalize (T : Trace F) (a : {a // Satisfies F a}) :
    Compatible F T (assignments F a) ↔ sources F T ∧ ∀ x, unary F T x (a.val x) := by
  let z := assignments F a
  have geom (n i e) := actual (z.property.1 n i) e
  have bridge : Compatible F T z ↔ ∀ n i, localOK (T n i) n (tag (z.val n i).1) := by
    unfold Compatible localOK
    simp only [geom]
  rw [bridge]
  constructor
  · intro h
    refine ⟨fun n s => (encoded_source F a n s) ▸ h n (.inr s),fun x => ⟨?_,?_⟩⟩
    · intro n k
      exact (encoded_copy F a n ⟨x,k⟩) ▸ h n (.inl (.inr ⟨x,k⟩))
    · rintro c j rfl hj n
      have eq := (hit_char _ (a.property c) j).mp hj
      subst j
      exact (encoded_clause F a n c) ▸ h n (.inl (.inl c))
  · rintro ⟨src,masks⟩ n (i|s)
    · rcases i with c|⟨x,k⟩
      · rw [show tag (z.val n (.inl (.inl c))).1=_ from encoded_clause F a n c]
        let j := hit (a.val ∘ F c)
        exact (masks (F c j)).2 c j rfl ((hit_char _ (a.property c) j).mpr rfl) n
      · rw [show tag (z.val n (.inl (.inr ⟨x,k⟩))).1=_ from encoded_copy F a n ⟨x,k⟩]
        exact (masks x).1 n k
    · rw [show tag (z.val n (.inr s)).1=_ from encoded_source F a n s]
      exact src n s

theorem varying_copy (n : Bool) (e : Edge) :
    (∃ a b : Tag, label n a e ≠ label n b e) ↔ label n 0 e ≠ label n 5 e := by
  revert n e; decide +kernel

theorem single_copy (n : Bool) (e : Edge) (y : Tick) (h : label n 0 e ≠ label n 5 e) :
    ¬(close y (label n 0 e)=true ∧ close y (label n 5 e)=true) := by
  revert h; revert n e y; decide +kernel

theorem excludes_winner (n : Bool) (e : Edge) (y : Tick) (h : label n 0 e ≠ label n 5 e) :
    ∃ j, close y (label n (clauseTag j) e)=false := by
  revert h; revert n e y; decide +kernel

theorem clause_restricted {T : Trace F} {c : Fin m} {n : Bool} {r : Edge × Tick}
    (mem : r ∈ T n (.inl (.inl c))) (varies : label n 0 r.1 ≠ label n 5 r.1) :
    ∃ j, ¬winnerMask F T c j := by
  obtain ⟨j,bad⟩ := excludes_winner n r.1 r.2 varies
  exact ⟨j,fun ok => Bool.noConfusion (bad.symm.trans (ok n r mem))⟩

theorem copy_restricted {T : Trace F} {n : Bool} {s : Station F} {r : Edge × Tick}
    (mem : r ∈ T n (.inl (.inr s))) (varies : label n 0 r.1 ≠ label n 5 r.1) :
    ¬(unary F T s.1 false ∧ unary F T s.1 true) := by
  rintro ⟨a,b⟩
  exact single_copy n r.1 r.2 varies ⟨a.1 n s.2 r mem,b.1 n s.2 r mem⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantPartialReadings
