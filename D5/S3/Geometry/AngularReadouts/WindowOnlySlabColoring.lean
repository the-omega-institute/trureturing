/- GID: D5/S3/Geometry/AngularReadouts/WindowOnlySlabColoring
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/WindowOnlySlabColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A graph has a proper nine-coloring exactly when a unit-slab box contains a native primitive witness for the graph windows followed by three singleton windows, with no slot constraints. -/
import D5.S3.Geometry.AngularReadouts.UnitSlabWindowTail

namespace D5.S3.Geometry.AngularReadouts.WindowOnlySlabColoring
open BlueprintRayAddress IntervalSlotReader IntervalGraphCompiler UnitSlabRecords PlaneGateBlocks PlaneGraphTape
open SparsePinnedRay SparseSlotOrientations PrimitiveGateReduction IntervalTape RectangularRayQueries
open SlotCompletion (tests)
set_option autoImplicit false

def tail (n : ℕ) : List Window := [⟨n,n+1,1⟩,⟨n+1,n+2,0⟩,⟨n+2,n+3,1⟩]
def windows {v : ℕ} (es : List (Edge v)) := compile es++tail (length es)

private theorem tail_test (xs : List Gate) (a b c : Gate) :
    tests (xs++[a,b,c]) (tail xs.length) ↔ modNine a=3 ∧ modNine b=0 ∧ modNine c=3 := by
  have drop (j : ℕ) : (xs++[a,b,c]).drop (xs.length+j)=[a,b,c].drop j := by simp
  have d₁ := drop 1
  have d₂ := drop 2
  have h₂ : xs.length+2-(xs.length+1)=1 := by omega
  have h₃ : xs.length+3-(xs.length+2)=1 := by omega
  simp only [tests,tail,List.forall_mem_cons,SlotCompletion.slice,h₂,h₃,
    List.drop_left,d₁,d₂,Nat.add_sub_cancel_left]
  change (accumulate 1 a=IntervalRayColoring.obs 1 ∧ accumulate 1 b=IntervalRayColoring.obs 0 ∧
    accumulate 1 c=IntervalRayColoring.obs 1 ∧ tests (xs++[a,b,c]) []) ↔ _
  have zero : ∀ g : Gate, accumulate 1 g=IntervalRayColoring.obs 0 ↔ modNine g=0 := by decide
  have one : ∀ g : Gate, accumulate 1 g=IntervalRayColoring.obs 1 ↔ modNine g=3 := by decide
  have empty : tests (xs++[a,b,c]) [] := by simp [tests]
  simp only [zero,one,empty,and_true]

private theorem prefix_tests (xs ys : List Gate) (ws : List Window) (fit : ∀ w ∈ ws, Fits xs.length w) :
    tests (xs++ys) ws ↔ tests xs ws := by
  rw [← delta_tests _ ws (fun w hw => (fit w hw).1),← delta_tests xs ws (fun w hw => (fit w hw).1)]
  unfold Delta
  apply forall_congr'; intro w
  apply forall_congr'; intro hw
  obtain ⟨a,b⟩ := fit w hw
  rw [pref_old _ _ b,pref_old _ _ (a.trans b)]

private theorem sound {v : ℕ} (es : List (Edge v)) (xs : List Gate)
    (len : xs.length=length es) (win : tests xs (compile es)) (plane : ∀ g∈xs, planeGate g) :
    ∃ j : Fin v → Fin 9, ∀ e∈es, j e.1≠j e.2 := by
  refine ⟨fun i => PlaneGraphTape.pref xs (mark i),?_⟩
  intro e he
  have located : ∀ (es : List (Edge v)), e∈es → ∃ i, (e,i) ∈ sites es := by
    intro list; induction list with
    | nil => simp
    | cons a as ih =>
      intro mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact ⟨_,List.mem_cons_self⟩
      · obtain ⟨i,hi⟩ := ih old
        exact ⟨i,List.mem_cons_of_mem _ hi⟩
  obtain ⟨i,hi⟩ := located es he
  obtain ⟨f⟩ := compiled_fiber (fun _ => 0) es
  have eqs := (delta_tests xs _ (fun w hw => (f.windows_fit w hw).1)).mpr win
  obtain ⟨wa,wb⟩ := site_windows es (e,i) hi
  have x := eqs _ wa
  have y := eqs _ wb
  dsimp only at x y
  rw [show IntervalRayColoring.obs 0 - 1=(0:Fin 9) by decide,sub_eq_zero] at x
  rw [show IntervalRayColoring.obs 2 - 1=(6:Fin 9) by decide] at y
  have inside : i<xs.length := len ▸ (site_bounds es (e,i) hi).2
  let g := xs[i]
  have hit : xs[i]?=some g := List.getElem?_eq_getElem inside
  change PlaneGraphTape.pref xs i=PlaneGraphTape.pref xs (mark e.1) at x
  change PlaneGraphTape.pref xs (i+1)-PlaneGraphTape.pref xs (mark e.2)=6 at y
  rw [end_step xs i g hit,x] at y
  intro same
  change PlaneGraphTape.pref xs (mark e.1)=PlaneGraphTape.pref xs (mark e.2) at same
  have no : ∀ (u : Fin 9) (g : Gate), planeGate g → u+modNine g-u≠6 := by decide
  rw [same] at y
  exact no _ g (plane _ (List.getElem_mem ..)) y

theorem nine {v : ℕ} (es : List (Edge v)) :
    BoxWitnessSearch.rectangular (∅ : Pins (length es+3)) (windows es) 0 (box (length es+3))=true ↔
      ∃ j : Fin v → Fin 9, ∀ e∈es, j e.1≠j e.2 := by
  rw [BoxWitnessSearch.accepts]
  obtain ⟨f⟩ := compiled_fiber (fun _ => 0) es
  constructor
  · rintro ⟨p,bound,yes⟩
    obtain ⟨gs,len,rfl,win,_⟩ := (gate_witness ..).mp yes
    let xs := gs.take (length es)
    have lx : xs.length=length es := by simp [xs,len]
    let rem := gs.drop (length es)
    have lr : rem.length=3 := by simp [rem,len]
    obtain ⟨a,b,c,eq⟩ : ∃ a b c, rem=[a,b,c] := by
      exact ⟨_,_,_,List.eq_getElem_of_length_eq_three rem lr⟩
    have word : gs=xs++[a,b,c] := by rw [←eq]; exact (List.take_append_drop ..).symm
    rw [word] at win bound
    have last := (tail_test xs a b c).mp (fun w hw => win w (List.mem_append_right _ (lx ▸ hw)))
    apply sound es xs lx
    · apply (prefix_tests xs [a,b,c] _ (fun w hw => lx ▸ f.windows_fit w hw)).mp
      exact fun w hw => win w (List.mem_append_left _ hw)
    · exact UnitSlabWindowTail.forces_plane xs a b c last.1 last.2.1 last.2.2 bound.2.2
  · rintro ⟨j,proper⟩
    let col (i : ℕ) := if h : i<v then j ⟨i,h⟩ else 0
    have same (i : Fin v) : col i=j i := by simp [col]
    obtain ⟨xs,t,_,_⟩ := construct col es (by simpa only [same] using proper)
    let ys : List Gate := [21,0,21]
    have plane : ∀ g∈xs++ys, planeGate g := by
      intro g mem
      rcases List.mem_append.mp mem with left|right
      · exact t.plane _ left
      · exact (by decide : ∀ g∈([21,0,21]:List Gate), planeGate g) g right
    obtain ⟨z,xy⟩ := geometry (xs++ys) plane
    have endBox : run ys (2,2) ≤ (2*4^3,2*4^3) := by decide
    have grow := t.bound _ _ endBox
    change run xs (run ys (2,2)) ≤ _ at grow
    have composition : run (xs++ys) (2,2)=run xs (run ys (2,2)) := List.foldr_append
    rw [←composition,←xy,t.len] at grow
    have cap : 4^length es*(2*4^3)=2*4^(length es+3) := by rw [pow_add]; ring
    rw [cap] at grow
    obtain ⟨x,y⟩ := grow
    refine ⟨address 0 (xs++ys),⟨by dsimp [box] at *; omega,by dsimp [box] at *; omega,by dsimp [box]; omega⟩,?_⟩
    apply (gate_witness ..).mpr
    refine ⟨xs++ys,by simp [ys,t.len],rfl,?_,by simp⟩
    intro w hw
    rcases List.mem_append.mp hw with old|last
    · have pre := (delta_tests xs _ (fun w hw => (f.windows_fit w hw).1)).mp t.windows
      exact (prefix_tests xs ys _ (fun w hw => t.len ▸ f.windows_fit w hw)).mpr pre w old
    · rw [←t.len] at last
      exact (tail_test xs 21 0 21).mpr (by decide) w last

end D5.S3.Geometry.AngularReadouts.WindowOnlySlabColoring
