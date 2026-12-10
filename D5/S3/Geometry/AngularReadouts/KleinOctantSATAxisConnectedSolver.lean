/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisConnectedSolver
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisConnectedSolver
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A constructive seed-normalized three-colour solver is complete on edge-connected face tables, including tables with unused vertices. It returns only globally checked assignments on every table. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisOppositeClasses

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisConnectedSolver
open KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisFacePropagation
open KleinOctantSATAxisOppositeClasses
set_option autoImplicit false

private def label (T : Table 3) (i : Fin T.vertices) := (classes T)[i]

private theorem other_corner : ∀ i j : Fin 3, i≠j → ∃ k,j≠k ∧ k≠i := by decide

private theorem reach (T : Table 3) (seed t : Fin T.rows) (path : Relation.ReflTransGen (Touch T.atIndex) seed t)
    (a : Fin T.vertices → Axis) (ok : ∀ s,Legal (T.atIndex s) a) :
    ∀ u,∃ b,label T (T.atIndex t u)=label T (T.atIndex seed b) := by
  induction path with
  | refl => exact fun i => ⟨i,rfl⟩
  | @tail s t _ edge ih =>
    obtain ⟨i,j,k,l,kl,hk,hl⟩ := edge
    have ij : i≠j := by
      rintro rfl
      exact kl ((ok t) (congrArg a (hk.symm.trans hl)))
    obtain ⟨o,jo,oi⟩ := other_corner i j ij
    intro u
    by_cases uk : u=k
    · subst u; rw [←hk]; exact ih i
    by_cases ul : u=l
    · subst u; rw [←hl]; exact ih j
    have same := equal_opposites T s t (view (T.atIndex s) i j o) (view (T.atIndex t) k l u)
      (mem_views _ _ _ _ ij jo oi) (mem_views _ _ _ _ kl (Ne.symm ul) uk) hk hl
    obtain ⟨b,hb⟩ := ih o
    exact ⟨b,same.symm.trans hb⟩

private def pick {v : ℕ} (labels : Labels v) (s : Face (Fin v)) (x : Fin v) : Axis :=
  if labels[x]=labels[s 0] then 0 else if labels[x]=labels[s 1] then 1 else 2

def candidate (T : Table 3) (seed : Fin T.rows) : Vector Axis T.vertices :=
  let labels := classes T
  Vector.ofFn (pick labels (T.atIndex seed))

def solveFrom (T : Table 3) (seed : Fin T.rows) : Option (Vector Axis T.vertices) :=
  let b := candidate T seed
  if checked T (fun v => b[v]) then some b else none

theorem sound (T : Table 3) (seed : Fin T.rows) (b : Vector Axis T.vertices) (h : solveFrom T seed=some b) :
    ∀ t,Legal (T.atIndex t) (fun v => b[v]) := by
  dsimp only [solveFrom] at h
  split at h
  next yes => cases h; exact (checked_iff ..).mp yes
  next => contradiction

private theorem agrees (T : Table 3) (seed : Fin T.rows) (a : Fin T.vertices → Axis)
    (ok : ∀ t,Legal (T.atIndex t) a) (x : Fin T.vertices)
    (hx : ∃ i,label T x=label T (T.atIndex seed i)) :
    a (T.atIndex seed ((candidate T seed)[x]))=a x := by
  let labels := classes T
  let s := T.atIndex seed
  have transfer (i : Fin 3) (e : labels[x]=labels[s i]) : a (s i)=a x :=
    (solution_class T a ok (s i)).symm.trans ((congrArg a e.symm).trans (solution_class T a ok x))
  change a (s ((Vector.ofFn (pick labels s))[x.val]))=a x
  rw [Vector.getElem_ofFn]
  change a (s (if labels[x]=labels[s 0] then 0 else if labels[x]=labels[s 1] then 1 else 2))=a x
  split
  next h => exact transfer 0 h
  next h₀ =>
    split
    next h => exact transfer 1 h
    next h₁ =>
      obtain ⟨i,hi⟩ := hx
      change labels[x]=labels[s i] at hi
      fin_cases i
      · exact (h₀ hi).elim
      · exact (h₁ hi).elim
      · exact transfer 2 hi

theorem complete (T : Table 3) (seed : Fin T.rows)
    (conn : ∀ t,Relation.ReflTransGen (Touch T.atIndex) seed t)
    (a : Fin T.vertices → Axis) (ok : ∀ t,Legal (T.atIndex t) a) :
    solveFrom T seed=some (candidate T seed) := by
  have lifts (s : Fin T.rows) (i : Fin 3) :=
    agrees T seed a ok (T.atIndex s i) (reach T seed s (conn s) a ok i)
  have good : ∀ s,Legal (T.atIndex s) (fun v => (candidate T seed)[v]) := by
    intro s i j eq
    apply ok s
    exact (lifts s i).symm.trans ((congrArg (a ∘ T.atIndex seed) eq).trans (lifts s j))
  dsimp only [solveFrom]
  rw [(checked_iff T _).mpr good]
  rfl

theorem solve_iff (T : Table 3) (seed : Fin T.rows)
    (conn : ∀ t,Relation.ReflTransGen (Touch T.atIndex) seed t) :
    (solveFrom T seed).isSome=true ↔ ∃ a,∀ t,Legal (T.atIndex t) a := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,sound T seed b hb⟩
  · rintro ⟨a,ok⟩
    simp [complete T seed conn a ok]

theorem connected_links (T : Table 3) (seed : Fin T.rows)
    (conn : ∀ t,Relation.ReflTransGen (KleinOctantSATAxisSurfaceSupport.Meet T.atIndex) seed t)
    (links : KleinOctantSATAxisSurfaceSupport.ConnectedLinks T.atIndex) :
    (solveFrom T seed).isSome=true ↔ ∃ a,∀ t,Legal (T.atIndex t) a :=
  solve_iff T seed (KleinOctantSATAxisSurfaceSupport.edge_connected _ seed conn links)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisConnectedSolver
