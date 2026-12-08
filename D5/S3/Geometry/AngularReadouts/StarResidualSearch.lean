/- GID: D5/S3/Geometry/AngularReadouts/StarResidualSearch
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarResidualSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decide a native mixed-star window on the residual components after equality contraction, searching only radii compatible with every unary restriction in a component. -/
import D5.S3.Geometry.AngularReadouts.StarEqualityQuotient

namespace D5.S3.Geometry.AngularReadouts.StarResidualSearch
open MixedStarGaps MixedStarParity UnpinnedStarRadii GroupedStarRadii StarEqualityQuotient
open EdgeBlockPaths PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

/-- The fixed center contributes no variable. -/
def active (qs : List (Check V)) : List V :=
  (qs.flatMap (fun q => q.src.toList ++ q.dst.toList)).dedup

private def unaryEnd (q : Check V) : Option V :=
  match q.src,q.dst with
  | none,r => r
  | l,none => l
  | _,_ => none

def domain (qs : List (Check V)) (v : V) : List (Fin 5) :=
  (List.finRange 5).filter (fun i => qs.all (fun q =>
    decide (unaryEnd q = some v → allows q.gap (liftRadius i))))

omit [DecidableEq V] in
private theorem unary_radius (c : V → Fin 9) (q : Check V) (ok : passes c q)
    (v : V) (atV : unaryEnd q = some v) : allows q.gap (liftRadius (magnitude (c v))) := by
  have good : allows q.gap (c v) := by
    obtain ⟨l,r,g⟩ := q
    cases l <;> cases r <;> simp_all [unaryEnd,passes,value,sign]
  rcases representative (c v) with positive | negative
  · rwa [← positive]
  · exact (sign ..).mp (negative ▸ good)

def localTest (qs : List (Check V)) : Bool :=
  let vs := active qs
  let ds := domain qs
  vs.all (fun v => !(ds v).isEmpty) &&
    searchWith (fun r => MixedStarSolver.solve (qs.map (reduce r))) ds vs (fun _ => 0)

theorem local_exact (qs : List (Check V)) : localTest qs = true ↔ Sat qs := by
  let accept (r : V → Fin 9) := MixedStarSolver.solve (qs.map (reduce r))
  constructor
  · intro yes
    obtain ⟨_,found⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨r,hr⟩ := soundWith accept (domain qs) (active qs) _ found
    obtain ⟨f,hf⟩ := (at_radius _ r).mp hr
    exact ⟨_,hf⟩
  · rintro ⟨c,ok⟩
    let digit (v : V) := magnitude (c v)
    let t := chooseRadii (active qs) (fun _ => 0) digit
    let f (v : V) := decide (c v ≠ t v)
    have eligible (v : V) : digit v ∈ domain qs v := by
      simp only [domain,List.mem_filter,List.mem_finRange,true_and,List.all_eq_true,decide_eq_true_eq]
      exact fun q hq => unary_radius c q (ok q hq) v
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr (fun v _ => ?_),?_⟩
    · have h := eligible v
      cases eq : domain qs v <;> simp_all
    apply reachesWith accept (domain qs) (active qs) _ t digit eligible
      (fun v h => by simp [t,chooseRadii,h]) (fun v h => by simp [t,chooseRadii,h])
    refine (at_radius ..).mpr ⟨f,fun q hq => ?_⟩
    have agree (o : Option V) (atEnd : q.src = o ∨ q.dst = o) :
        value (fun v => signed (t v) (f v)) o = value c o := by
      cases o with
      | none => rfl
      | some v =>
        have mem : v ∈ active qs := by
          simp only [active,List.mem_dedup,List.mem_flatMap,List.mem_append,Option.mem_toList]
          exact ⟨q,hq,atEnd⟩
        have both : c v = t v ∨ c v = -t v := by
          simpa [t,chooseRadii,mem,digit] using representative (c v)
        by_cases h : c v=t v
        · simp [value,signed,f,h]
        · simpa [value,signed,f,h] using (both.resolve_left h).symm
    simpa only [passes,agree q.src (Or.inl rfl),agree q.dst (Or.inr rfl)] using ok q hq

def solve (qs : List (Check V)) : Bool :=
  let rs := residual qs
  let g := StarConstraintComponents.labels rs
  (parts g rs).all (fun k => localTest (rowsFor g rs k))

theorem solve_exact (qs : List (Check V)) : solve qs = true ↔ Sat qs := by
  unfold solve
  simp only [List.all_eq_true,local_exact]
  exact (parts_sat _ _ (StarConstraintComponents.closed _)).trans (StarEqualityQuotient.exact qs)

def test (m : Mask) (ss : List (Spoke V)) := solve (checks m ss 0 none)

theorem correct (m : Mask) (ss : List (Spoke V)) :
    test m ss = true ↔ feasible (n:=3*(ss.map ends).length) (fun i => m i.val) (compile threeSlot (ss.map ends)) :=
  (solve_exact _).trans (MixedStarGaps.native ..).symm

end D5.S3.Geometry.AngularReadouts.StarResidualSearch
