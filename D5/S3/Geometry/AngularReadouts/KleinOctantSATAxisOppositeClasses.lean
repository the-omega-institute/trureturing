/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisOppositeClasses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisOppositeClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Merge the opposite corners of triangles that match along two positions. Materialized vertex labels compute the resulting equality constraints and preserve every proper three-axis assignment. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisSurfaceSupport
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisTableWords

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisOppositeClasses
open KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
set_option autoImplicit false
variable {v : ℕ}
abbrev Labels (v : ℕ) := Vector (Fin v) v
abbrev Equation (v : ℕ) := Fin v × Fin v

private def merge (a : Labels v) (e : Equation v) : Labels v :=
  let x := a[e.1]
  let y := a[e.2]
  a.map fun z => if z=x then y else z

private theorem merge_get (a : Labels v) (e : Equation v) (i : Fin v) :
    (merge a e)[i]=(if a[i]=a[e.1] then a[e.2] else a[i]) := by simp [merge]
private theorem merge_same (a : Labels v) (e : Equation v) : (merge a e)[e.1]=(merge a e)[e.2] := by
  simp only [merge_get,ite_true,ite_self]
private theorem merge_keeps (a : Labels v) (e : Equation v) {i j : Fin v} (h : a[i]=a[j]) :
    (merge a e)[i]=(merge a e)[j] := by simp only [merge_get,h]

def applyAll (es : List (Equation v)) (a : Labels v) := es.foldl merge a

private theorem keeps (es : List (Equation v)) (a : Labels v) {i j : Fin v} (h : a[i]=a[j]) :
    (applyAll es a)[i]=(applyAll es a)[j] := by
  induction es generalizing a with
  | nil => exact h
  | cons e es ih => exact ih _ (merge_keeps _ _ h)

theorem enforces (es : List (Equation v)) (a : Labels v) (e : Equation v) (he : e∈es) :
    (applyAll es a)[e.1]=(applyAll es a)[e.2] := by
  induction es generalizing a with
  | nil => simp at he
  | cons f fs ih =>
    rcases List.mem_cons.mp he with rfl|h
    · exact keeps fs _ (merge_same a _)
    · exact ih _ h

theorem preserves (es : List (Equation v)) (a : Labels v) {C : Type*} (c : Fin v → C)
    (ha : ∀ i,c (a[i])=c i) (h : ∀ e∈es,c e.1=c e.2) :
    ∀ i,c ((applyAll es a)[i])=c i := by
  induction es generalizing a with
  | nil => exact ha
  | cons e es ih =>
    apply ih (merge a e)
    · intro i; rw [merge_get]; split
      next eq => exact (ha _).trans ((h e List.mem_cons_self).symm.trans ((ha _).symm.trans ((congrArg c eq).symm.trans (ha i))))
      next => exact ha i
    · exact fun z hz => h z (List.mem_cons_of_mem _ hz)

structure EdgeView (v : ℕ) where
  first : Fin v
  second : Fin v
  opposite : Fin v
deriving DecidableEq

def view (r : Face (Fin v)) (i j k : Fin 3) : EdgeView v := ⟨r i,r j,r k⟩
def views (r : Face (Fin v)) := [view r 0 1 2,view r 1 0 2,view r 1 2 0,view r 2 1 0,view r 2 0 1,view r 0 2 1]

theorem mem_views (r : Face (Fin v)) (i j k : Fin 3) (ij : i≠j) (jk : j≠k) (ki : k≠i) :
    view r i j k ∈ views r := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [views]

theorem view_indices (r : Face (Fin v)) (e : EdgeView v) (h : e∈views r) :
    ∃ i j k : Fin 3,i≠j ∧ j≠k ∧ k≠i ∧ e=view r i j k := by
  simp only [views,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,1,2,by decide,by decide,by decide,rfl⟩
  · exact ⟨1,0,2,by decide,by decide,by decide,rfl⟩
  · exact ⟨1,2,0,by decide,by decide,by decide,rfl⟩
  · exact ⟨2,1,0,by decide,by decide,by decide,rfl⟩
  · exact ⟨2,0,1,by decide,by decide,by decide,rfl⟩
  · exact ⟨0,2,1,by decide,by decide,by decide,rfl⟩

private theorem third (a : Fin 3 → Axis) (ha : Function.Injective a) :
    ∀ e∈views a,e.opposite=complete e.first e.second := by
  revert a
  decide +revert

private theorem opposite (r : Face (Fin v)) (a : Fin v → Axis) (legal : Legal r a) (e : EdgeView v)
    (mem : e∈views r) : a e.opposite=complete (a e.first) (a e.second) := by
  simp only [views,List.mem_cons,List.not_mem_nil,or_false] at mem
  have h := third (a ∘ r) legal
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h (view (a ∘ r) 0 1 2) (by simp [views])
  · exact h (view (a ∘ r) 1 0 2) (by simp [views])
  · exact h (view (a ∘ r) 1 2 0) (by simp [views])
  · exact h (view (a ∘ r) 2 1 0) (by simp [views])
  · exact h (view (a ∘ r) 2 0 1) (by simp [views])
  · exact h (view (a ∘ r) 0 2 1) (by simp [views])

def equations (T : Table 3) :=
  let edges := (List.ofFn T.atIndex).flatMap views
  edges.flatMap fun e => (edges.filter fun f => decide (e.first=f.first ∧ e.second=f.second)).map
    fun f => (e.opposite,f.opposite)

theorem equation_iff (T : Table 3) (x y : Fin T.vertices) :
    (x,y)∈equations T ↔ ∃ s t e f,e∈views (T.atIndex s) ∧ f∈views (T.atIndex t) ∧
      e.first=f.first ∧ e.second=f.second ∧ e.opposite=x ∧ f.opposite=y := by
  simp only [equations,List.mem_flatMap,List.mem_ofFn,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
  grind

def classes (T : Table 3) : Labels T.vertices := applyAll (equations T) (Vector.ofFn id)

theorem equal_opposites (T : Table 3) (s t : Fin T.rows) (e f : EdgeView T.vertices)
    (he : e∈views (T.atIndex s)) (hf : f∈views (T.atIndex t)) (h₁ : e.first=f.first) (h₂ : e.second=f.second) :
    (classes T)[e.opposite]=(classes T)[f.opposite] := by
  exact enforces _ _ _ ((equation_iff ..).mpr ⟨s,t,e,f,he,hf,h₁,h₂,rfl,rfl⟩)

theorem solution_class (T : Table 3) (a : Fin T.vertices → Axis) (ok : ∀ t,Legal (T.atIndex t) a) :
    ∀ i,a ((classes T)[i])=a i := by
  apply preserves
  · simp
  · rintro ⟨x,y⟩ h
    obtain ⟨s,t,e,f,he,hf,h₁,h₂,rfl,rfl⟩ := (equation_iff ..).mp h
    rw [opposite _ a (ok s) e he,opposite _ a (ok t) f hf,h₁,h₂]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisOppositeClasses
