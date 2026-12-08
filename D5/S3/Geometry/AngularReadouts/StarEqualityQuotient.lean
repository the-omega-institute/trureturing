/- GID: D5/S3/Geometry/AngularReadouts/StarEqualityQuotient
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarEqualityQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Contract all zero-difference constraints, including those incident to the center, and remove universal relations and satisfied loops without changing feasibility. -/
import D5.S3.Geometry.AngularReadouts.StarConstraintComponents

namespace D5.S3.Geometry.AngularReadouts.StarEqualityQuotient
open MixedStarGaps GroupedStarRadii StarConstraintComponents
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

abbrev Sat (qs : List (Check V)) := ∃ c : V → Fin 9, ∀ q ∈ qs, passes c q

def flat (g : Gap) : Bool := decide (∀ z : Fin 9, allows g z ↔ z=0)

private def edge (q : Check V) : Check (Option V) := ⟨some q.src,some q.dst,q.gap⟩
private def equalities (qs : List (Check V)) := (qs.filter (fun q => flat q.gap)).map edge

/-- Use the previous component algorithm on all physical endpoints, including the center. -/
def rootMap (qs : List (Check V)) : Option V → Option (Option V) :=
  let rep := labels (equalities qs)
  let center := rep none
  fun v => let label := rep v; if label=center then none else some label

private def rename (r : Option V → Option (Option V)) (q : Check V) : Check (Option V) :=
  ⟨r q.src,r q.dst,q.gap⟩

def trivialRow (q : Check V) : Bool :=
  if q.src=q.dst then decide (allows q.gap 0) else decide (∀ z : Fin 9, allows q.gap z)

def residual (qs : List (Check V)) : List (Check (Option V)) :=
  let r := rootMap qs
  (qs.map (rename r)).filter (fun q => !trivialRow q)

private theorem discard (q : Check V) (c : V → Fin 9) (h : trivialRow q = true) : passes c q := by
  unfold trivialRow at h
  split at h
  · rename_i he
    simpa [passes,he] using of_decide_eq_true h
  · exact of_decide_eq_true h _

theorem flat_collapses (qs : List (Check V)) (q : Check V) (mem : q ∈ qs) (h : flat q.gap = true) :
    rootMap qs q.src = rootMap qs q.dst := by
  have he : edge q ∈ equalities qs := List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨mem,h⟩,rfl⟩
  have joined := closed (equalities qs) (edge q) he
  have eq : labels (equalities qs) q.src = labels (equalities qs) q.dst := by
    simpa [edge,samePart] using joined
  simp only [rootMap,eq]

/-- Any network made entirely of equalities and universal relations disappears,
regardless of its connectivity or its number of unpinned leaves. -/
theorem residual_empty (qs : List (Check V))
    (h : ∀ q ∈ qs, flat q.gap = true ∨ ∀ z, allows q.gap z) : residual qs = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro row mem
  obtain ⟨image,keep⟩ := List.mem_filter.mp mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp image
  have drop : trivialRow (rename (rootMap qs) q) = true := by
    rcases h q hq with eq | univ
    · have hz := ((of_decide_eq_true eq : ∀ z, allows q.gap z ↔ z=0) 0).mpr rfl
      simp [trivialRow,rename,flat_collapses qs q hq eq,hz]
    · unfold trivialRow
      split <;> simp [rename,univ]
  simp [drop] at keep

theorem factor (qs : List (Check V)) (c : V → Fin 9) (ok : ∀ q ∈ qs, passes c q) :
    ∃ d : Option V → Fin 9, ∀ u, value d (rootMap qs u) = value c u := by
  classical
  let rep := labels (equalities qs)
  have consistent : ∀ row ∈ equalities qs, samePart (value c) row = true := by
    intro row mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨qin,isFlat⟩ := List.mem_filter.mp hq
    have zero := ((of_decide_eq_true isFlat : ∀ z, allows q.gap z ↔ z=0) _).mp (ok q qin)
    simpa [edge,samePart] using (sub_eq_zero.mp zero).symm
  have same (u v : Option V) (eq : rep u=rep v) : value c u=value c v :=
    finest _ _ consistent u v eq
  let d (v : Option V) : Fin 9 := if h : ∃ u, rep u=v then value c h.choose else 0
  have back (u : Option V) : d (rep u)=value c u := by
    have hit : ∃ v, rep v=rep u := ⟨u,rfl⟩
    simpa only [d,dite_eq_left hit] using same hit.choose u hit.choose_spec
  refine ⟨d,fun u => ?_⟩
  change value d (if rep u=rep none then none else some (rep u)) = value c u
  by_cases h : rep u=rep none
  · simpa [h,value] using (same u none h).symm
  · simpa [h,value] using back u

def pullback (qs : List (Check V)) (d : Option V → Fin 9) (v : V) :=
  value d (rootMap qs (some v))

theorem pullback_valid (qs : List (Check V)) (d : Option V → Fin 9) :
    (∀ row ∈ residual qs, passes d row) ↔ ∀ q ∈ qs, passes (pullback qs d) q := by
  have atEnd (u : Option V) : value (pullback qs d) u = value d (rootMap qs u) := by
    cases u with
    | none => simp [rootMap,value]
    | some v => rfl
  constructor
  · intro ok q hq
    have check : passes d (rename (rootMap qs) q) := by
      by_cases skip : trivialRow (rename (rootMap qs) q) = true
      · exact discard _ _ skip
      · exact ok _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q,hq,rfl⟩,by simpa using skip⟩)
    simpa only [passes,rename,atEnd] using check
  · intro ok row mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
    simpa only [passes,rename,atEnd] using ok q hq

theorem exact (qs : List (Check V)) : Sat (residual qs) ↔ Sat qs := by
  constructor
  · rintro ⟨d,ok⟩
    exact ⟨_,(pullback_valid qs d).mp ok⟩
  · rintro ⟨c,ok⟩
    obtain ⟨d,back⟩ := factor qs c ok
    have recover : pullback qs d = c := funext (fun v => back (some v))
    exact ⟨d,(pullback_valid qs d).mpr (recover ▸ ok)⟩

end D5.S3.Geometry.AngularReadouts.StarEqualityQuotient
