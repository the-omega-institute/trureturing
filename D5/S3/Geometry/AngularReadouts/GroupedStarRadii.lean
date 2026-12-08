/- GID: D5/S3/Geometry/AngularReadouts/GroupedStarRadii
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GroupedStarRadii
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Split partial mixed-star feasibility along all leaf-leaf constraint edges, enumerate only the unpinned radii in each part, and glue witnesses through the fixed center. -/
import D5.S3.Geometry.AngularReadouts.UnpinnedStarRadii

namespace D5.S3.Geometry.AngularReadouts.GroupedStarRadii
open MixedStarGaps MixedStarParity UnpinnedStarRadii EdgeBlockPaths PartialSlotFeasibility FixedSlotColoring
set_option autoImplicit false
variable {V K : Type} [DecidableEq V] [DecidableEq K]

def key (g : V → K) (q : Check V) := (q.src.or q.dst).map g
def samePart (g : V → K) (q : Check V) : Bool :=
  match q.src,q.dst with
  | some u,some v => g u == g v
  | _,_ => true

omit [DecidableEq V] in
private theorem endpoint_key (g : V → K) (q : Check V) (h : samePart g q = true)
    (v : V) (whereAt : q.src = some v ∨ q.dst = some v) : key g q = some (g v) := by
  obtain ⟨l,r,gap⟩ := q
  cases l <;> cases r <;> simp_all [samePart,key,Option.or]; aesop

def rowsFor (g : V → K) (qs : List (Check V)) (k : Option K) := qs.filter (fun q => key g q == k)
def holesFor (g : V → K) (vs : List V) (k : Option K) := vs.filter (fun v => some (g v) == k)

private def partTest (g : V → K) (qs : List (Check V)) (vs : List V) (base : V → Fin 9) (k : Option K) :=
  let rows := rowsFor g qs k
  search (fun r => MixedStarSolver.solve (rows.map (reduce r))) (holesFor g vs k) base

def parts (g : V → K) (qs : List (Check V)) := (qs.map (key g)).dedup

omit [DecidableEq V] in
theorem parts_sat (g : V → K) (qs : List (Check V)) (closed : ∀ q ∈ qs, samePart g q = true) :
    (∀ k ∈ parts g qs, ∃ c : V → Fin 9, ∀ q ∈ rowsFor g qs k, passes c q) ↔
    ∃ c : V → Fin 9, ∀ q ∈ qs, passes c q := by
  classical
  constructor
  · intro each
    have localSat (k : Option K) : ∃ c : V → Fin 9, ∀ q ∈ rowsFor g qs k, passes c q := by
      by_cases seen : k ∈ parts g qs
      · exact each k seen
      · refine ⟨fun _ => 0,fun q hq => ?_⟩
        obtain ⟨mem,eq⟩ := List.mem_filter.mp hq
        exact False.elim (seen (by simpa [parts,← beq_iff_eq.mp eq] using List.mem_map.mpr ⟨q,mem,rfl⟩))
    choose c hc using localSat
    let global (v : V) := c (some (g v)) v
    refine ⟨global,fun q hq => ?_⟩
    have eq (o : Option V) (atEnd : o=q.src ∨ o=q.dst) : value global o = value (c (key g q)) o := by
      cases o with
      | none => rfl
      | some v => rw [endpoint_key g q (closed q hq) v (atEnd.imp Eq.symm Eq.symm)]; rfl
    simpa only [passes,eq q.src (Or.inl rfl),eq q.dst (Or.inr rfl)] using
      hc (key g q) q (List.mem_filter.mpr ⟨hq,by simp⟩)
  · rintro ⟨c,ok⟩ k _
    exact ⟨c,fun q hq => ok q (List.mem_filter.mp hq).1⟩

def grouped (g : V → K) (m : Mask) (ss : List (Spoke V)) :=
  let qs := checks m ss 0 none
  (parts g qs).all (partTest g qs (holes m ss) (radius m ss))

theorem split_correct (g : V → K) (m : Mask) (ss : List (Spoke V))
    (closed : ∀ q ∈ checks m ss 0 none, samePart g q = true) :
    grouped g m ss = true ↔ feasible (n:=3*(ss.map ends).length) (fun i => m i.val) (compile threeSlot (ss.map ends)) := by
  classical
  rw [MixedStarGaps.native]
  let qs := checks m ss 0 none
  let vs := holes m ss
  let base := radius m ss
  constructor
  · intro yes
    have each : ∀ k ∈ parts g qs, partTest g qs vs base k = true := List.all_eq_true.mp yes
    apply (parts_sat g qs closed).mp
    intro k seen
    obtain ⟨r,hr⟩ := sound (fun r => MixedStarSolver.solve ((rowsFor g qs k).map (reduce r))) _ _ (each k seen)
    obtain ⟨f,hf⟩ := (at_radius _ r).mp hr
    exact ⟨_,hf⟩
  · rintro ⟨c,ok⟩
    obtain ⟨d,f,hf⟩ := signed_solution m ss c ok
    apply List.all_eq_true.mpr
    intro k _
    let localR := chooseRadii (holesFor g vs k) base d
    apply reaches (fun r => MixedStarSolver.solve ((rowsFor g qs k).map (reduce r))) (holesFor g vs k)
      base localR d (fun v h => by simp [localR,chooseRadii,h]) (fun v h => by simp [localR,chooseRadii,h])
    refine (at_radius ..).mpr ⟨f,fun q hq => ?_⟩
    obtain ⟨mem,part⟩ := List.mem_filter.mp hq
    have eq (o : Option V) (atEnd : o=q.src ∨ o=q.dst) :
        value (fun v => signed (localR v) (f v)) o = value (fun v => signed (chooseRadii vs base d v) (f v)) o := by
      cases o with
      | none => rfl
      | some v =>
        have incl : some (g v) = k := (endpoint_key _ q (closed q mem) v (atEnd.imp Eq.symm Eq.symm)).symm.trans (beq_iff_eq.mp part)
        simp [value,localR,chooseRadii,holesFor,incl]
    simpa only [passes,eq q.src (Or.inl rfl),eq q.dst (Or.inr rfl)] using hf q mem

end D5.S3.Geometry.AngularReadouts.GroupedStarRadii
