/- GID: D5/S3/Geometry/AngularReadouts/EdgeSlotOmission
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/EdgeSlotOmission
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Omitting the test for a nonloop edge whose deletion permits a three-coloring can produce an exact-final-depth witness in the original box. Each of the six K4 edge tests is individually necessary for the sparse reduction. -/
import D5.S3.Geometry.AngularReadouts.SparseEdgeSlotWeight
import D5.S3.Geometry.AngularReadouts.UnmaskedCliqueFour

namespace D5.S3.Geometry.AngularReadouts.EdgeSlotOmission
open SparseEdgeSlotColoring IntervalGraphCompiler UnitSlabRecords PlaneGraphTape
set_option autoImplicit false

def remaining {v : ℕ} (es : List (Edge v)) (e : Edge v) :=
  ((sites es).filter (fun a => a.1≠e)).map Prod.snd

/-- Keep all of the original windows. Only the listed slot tests for e are omitted. -/
theorem omission {v : ℕ} (es : List (Edge v)) (e : Edge v) (nonloop : e.1≠e.2) (c : Coloring v)
    (colors : ∀ a ∈ es, a≠e → c a.1≠c a.2) :
    ExistsAt (length es) (compile es) (remaining es e) (box (length es)) := by
  let paint (b : Bool) (x : Fin 3) : Fin 9 := ⟨x.val+(if b then 3 else 0),by have := x.isLt; split <;> omega⟩
  have residue : ∀ b x, reduce (paint b x)=x := by decide
  have sets : ∀ x y, paint true x≠paint false y := by decide
  let label (i : Fin v) := paint (decide (i=e.1)) (c i)
  let j (i : ℕ) := if h : i<v then label ⟨i,h⟩ else 0
  have restore (i : Fin v) : j i=label i := by simp [j]
  have mod3 (i : Fin v) : reduce (j i)=c i := by rw [restore]; exact residue ..
  apply selected_witness es _ j
  · intro a mem
    by_cases eq : a=e
    · subst a
      rw [restore,restore]
      simpa [label,nonloop.symm] using sets (c e.1) (c e.2)
    · intro same
      exact colors a mem eq ((mod3 a.1).symm.trans ((congrArg reduce same).trans (mod3 a.2)))
  · intro i hi
    obtain ⟨a,keep,rfl⟩ := List.mem_map.mp hi
    obtain ⟨member,other⟩ := List.mem_filter.mp keep
    refine ⟨a.1,member,?_⟩
    rw [mod3,mod3]
    exact colors a.1 (site_bounds es a member).1 (of_decide_eq_true other)

theorem clique_four : let es := UnmaskedCliqueFour.edges
    (¬ExistsAt (length es) (compile es) (positions es) (box (length es))) ∧
    ∀ e ∈ es, (remaining es e).length=5 ∧ ExistsAt (length es) (compile es) (remaining es e) (box (length es)) := by
  dsimp only
  refine ⟨(SparseEdgeSlotColoring.graph _).not.mpr UnmaskedCliqueFour.uncolorable,?_⟩
  have finite : ∀ e ∈ UnmaskedCliqueFour.edges, (remaining UnmaskedCliqueFour.edges e).length=5 ∧
      e.1≠e.2 ∧ ∃ c : Coloring 4, ∀ a ∈ UnmaskedCliqueFour.edges, a≠e → c a.1≠c a.2 := by decide +kernel
  intro e he
  obtain ⟨count,nonloop,c,proper⟩ := finite e he
  exact ⟨count,omission _ _ nonloop c proper⟩

end D5.S3.Geometry.AngularReadouts.EdgeSlotOmission
