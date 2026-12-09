/- GID: D5/S3/Geometry/AngularReadouts/SlabRookMaskTable
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookMaskTable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single scan per line builds the threshold bounds on its hit position. The resulting explicit bipartite adjacency table agrees entrywise with the geometric mask graph. -/
import D5.S3.Geometry.AngularReadouts.SlabRookMaskGraph

namespace D5.S3.Geometry.AngularReadouts.SlabRookMaskTable
open SlabRookMaskGraph SlabRookMaskedCoordinates SlabRookTransitions
set_option autoImplicit false

private def advance {k : ℕ} (C : Fin k → Fin 3 → Bool) (b : ℕ × ℕ) (t : Fin k) :=
  (if C t 0 then b.1 else min t.val b.1,if C t 2 then b.2 else max (t.val+1) b.2)

/-- The first failure of mode zero and the last failure of mode two (shifted by one).
    Sentinels k and 0 also cover the empty line. -/
def limits {k : ℕ} (C : Fin k → Fin 3 → Bool) (ts : List (Fin k)) : ℕ × ℕ :=
  ts.foldl (advance C) (k,0)

private theorem scan {k : ℕ} (C : Fin k → Fin 3 → Bool) (ts : List (Fin k)) (h : Fin k)
    (b : ℕ × ℕ) :
    (h.val≤(ts.foldl (advance C) b).1 ∧ (ts.foldl (advance C) b).2≤h.val+1) ↔ (h.val≤b.1 ∧ b.2≤h.val+1) ∧
      ∀ t∈ts, (t<h → C t 0=true) ∧ (h<t → C t 2=true) := by
  induction ts generalizing b with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons,List.forall_mem_cons]
    rw [ih]
    unfold advance
    cases C t 0 <;> cases C t 2 <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,le_min_iff,max_le_iff,imp_false,imp_true_iff,and_true,true_and,Fin.lt_def,not_lt,Nat.add_le_add_iff_right] <;> tauto

def linePass {k : ℕ} (C : Fin k → Fin 3 → Bool) (h : Fin k) (b : ℕ × ℕ) :=
  decide (h.val≤b.1 ∧ b.2≤h.val+1) && C h 1

theorem line_spec {k : ℕ} (C : Fin k → Fin 3 → Bool) (h : Fin k) :
    linePass C h (limits C (List.finRange k))=true ↔ ∀ t, C t (mode h t)=true := by
  change (decide (_ ∧ _) && C h 1)=true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq]
  unfold limits
  rw [scan]
  simp only [List.mem_finRange,forall_const,le_of_lt h.isLt,Nat.zero_le,true_and]
  constructor
  · rintro ⟨sides,hit⟩ t
    rcases lt_trichotomy t h with lt|rfl|gt
    · simpa [mode,lt] using (sides t).1 lt
    · simpa [mode] using hit
    · simpa [mode,gt.not_gt,ne_of_gt gt] using (sides t).2 gt
  · intro ok
    exact ⟨fun t => ⟨fun lt => by simpa [mode,lt] using ok t,
      fun gt => by simpa [mode,gt.not_gt,ne_of_gt gt] using ok t⟩,by simpa [mode] using ok h⟩

def table {k : ℕ} (M : Mask k) : Vector (Vector Bool k) k :=
  let ts := List.finRange k
  let row := fun i j => cell M i j 0
  let col := fun j i => cell M i j 1
  let rows := Vector.ofFn fun i => limits (row i) ts
  let cols := Vector.ofFn fun j => limits (col j) ts
  Vector.ofFn fun i => Vector.ofFn fun j =>
    linePass (row i) j rows[i.val] && linePass (col j) i cols[j.val]

theorem table_edge {k : ℕ} (M : Mask k) (i j : Fin k) :
    (table M)[i.val][j.val]=edge M i j := by
  apply Bool.eq_iff_iff.mpr
  simp [table,line_spec,edge]

end D5.S3.Geometry.AngularReadouts.SlabRookMaskTable
