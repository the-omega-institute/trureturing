/- GID: D5/S3/Geometry/AngularReadouts/SparseEdgeSlotColoring
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SparseEdgeSlotColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original unit-slab graph windows admit every proper nine-coloring. Testing endpoint residues modulo three at just one unordered slot per edge recovers precisely graph three-colorability, including exact final arrival. -/
import D5.S3.Geometry.AngularReadouts.PlaneGraphTape

namespace D5.S3.Geometry.AngularReadouts.SparseEdgeSlotColoring
open PlaneGraphTape PlaneGateBlocks IntervalGraphCompiler IntervalSlotReader IntervalTape
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction SortedRayRecords UnitSlabRecords
open SparsePinnedRay SparseSlotOrientations ExactArrivalProjection
set_option autoImplicit false

abbrev separated (s : Slot) := s.1%3≠s.2%3
def accepts (js : List ℕ) (gs : List Gate) := ∀ i ∈ js, ∃ g, gs[i]?=some g ∧ separated (slot g)
def positions {v : ℕ} (es : List (Edge v)) := (sites es).map Prod.snd

def reads (n : ℕ) (p : Ray) := (primitiveRead (3*n) p).bind (unpack 0)

def ExistsAt (n : ℕ) (ws : List Window) (js : List ℕ) (b : Ray) :=
  ∃ p ≤ b, verify (∅ : Pins n) ws 0 p=true ∧ firstDepth p=some (3*n) ∧
    ∃ gs, reads n p=some gs ∧ accepts js gs

theorem read_address (gs : List Gate) :
    reads gs.length (address 0 gs)=some gs := by
  have raw := (primitive_iff (3*gs.length) (address 0 gs) (IntervalBlueprintSlots.word (blocksFor 0 gs))).mpr
    ⟨size 0 gs,rfl⟩
  simp [reads,raw,unpack,parse_word,gates_blocksFor]

private theorem exact_depth (gs : List Gate) (plane : ∀ g ∈ gs, planeGate g) :
    firstDepth (address 0 gs)=some (3*gs.length) := by
  change firstDepth (primitive (encode _))=_
  rw [ArrivalDepthMask.geometric]
  let a := gs.get
  rw [←List.ofFn_get gs] at plane ⊢
  rw [←list_digits,List.length_ofFn]
  refine ⟨by simp,?_⟩
  intro j hj
  simp only [List.length_ofFn] at hj
  rw [List.getElem_ofFn]
  refine ⟨fun _ => by omega,fun _ => ?_⟩
  rw [RayRegisterReadout.native_digit]
  have table : ∀ (c : Fin 3) (g : Gate) (u : Fin 3), planeGate g →
      RayRegisterReadout.atLetter (IntervalBlueprintSlots.fromGate c g) u≠0 := by decide
  apply table
  exact plane _ (List.mem_ofFn.mpr ⟨_,rfl⟩)

private theorem fits_box {n : ℕ} {ws : List Window} {u : Fin 9} {gs : List Gate} (t : Tape n ws u gs) :
    address 0 gs ≤ box n := by
  obtain ⟨z,xy⟩ := geometry gs t.plane
  have le := t.bound 2 (2,2) le_rfl
  rw [←xy,t.len,Nat.mul_comm (4^n) 2] at le
  obtain ⟨x,y⟩ := le
  exact ⟨by dsimp [box] at *; omega,by dsimp [box] at *; omega,by dsimp [box]; omega⟩

private theorem witnesses {v : ℕ} (es : List (Edge v)) (j : ℕ → Fin 9) (proper : ∀ e ∈ es, j e.1≠j e.2) :
    ∃ p ≤ box (length es), verify (∅ : Pins (length es)) (compile es) 0 p=true ∧
      firstDepth p=some (3*length es) ∧ ∃ gs, reads (length es) p=some gs ∧
        ∀ a ∈ sites es, gs[a.2]?=some (lastGate (j a.1.2+6-j a.1.1)) := by
  obtain ⟨gs,t,_,ends⟩ := construct j es proper
  obtain ⟨f⟩ := compiled_fiber (fun _ => 0) es
  refine ⟨address 0 gs,fits_box t,(RectangularRayQueries.gate_witness ..).mpr
    ⟨gs,t.len,rfl,(delta_tests gs _ (fun w hw => (f.windows_fit w hw).1)).mp t.windows,by simp⟩,
    t.len ▸ exact_depth gs t.plane,gs,t.len ▸ read_address gs,ends⟩

theorem nine {v : ℕ} (es : List (Edge v)) (j : Fin v → Fin 9) (h : ∀ e ∈ es, j e.1≠j e.2) :
    ExistsAt (length es) (compile es) [] (box (length es)) := by
  let c (i : ℕ) := if hi : i<v then j ⟨i,hi⟩ else 0
  have eq (i : Fin v) : c i=j i := by simp [c]
  obtain ⟨p,le,ok,d,gs,read,_⟩ := witnesses es c (by simpa only [eq] using h)
  exact ⟨p,le,ok,d,gs,read,by simp [accepts]⟩

def reduce (x : Fin 9) : Fin 3 := ⟨x.val%3,by omega⟩
private def embed (x : Fin 3) : Fin 9 := ⟨x.val,by have := x.isLt; omega⟩

private theorem sound {v : ℕ} (es : List (Edge v)) (gs : List Gate) (t : Delta gs (compile es))
    (enabled : accepts (positions es) gs) : ∃ c : Coloring v, Proper c es := by
  refine ⟨fun i => reduce (PlaneGraphTape.pref gs (mark i)),?_⟩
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
  obtain ⟨wa,wb⟩ := site_windows es (e,i) hi
  obtain ⟨g,read,sep⟩ := enabled i (List.mem_map.mpr ⟨(e,i),hi,rfl⟩)
  have x := t _ wa
  have y := t _ wb
  dsimp only at x y
  rw [show IntervalRayColoring.obs 0 - 1=(0:Fin 9) by decide] at x
  rw [show IntervalRayColoring.obs 2 - 1=(6:Fin 9) by decide] at y
  change PlaneGraphTape.pref gs i-PlaneGraphTape.pref gs (mark e.1)=0 at x
  change PlaneGraphTape.pref gs (i+1)-PlaneGraphTape.pref gs (mark e.2)=6 at y
  rw [end_step gs i g read,sub_eq_zero.mp x] at y
  have table : ∀ (a b : Fin 9) (g : Gate), a+modNine g-b=6 → separated (slot g) → reduce a≠reduce b := by decide
  exact table _ _ _ y sep

/-- Any proper nine-coloring supplies a witness when the selected edges also
    have different endpoint colors modulo three. Positions refer to the original compiled tape. -/
theorem selected_witness {v : ℕ} (es : List (Edge v)) (js : List ℕ) (j : ℕ → Fin 9)
    (proper : ∀ e ∈ es, j e.1≠j e.2)
    (selected : ∀ i ∈ js, ∃ e, (e,i)∈sites es ∧ reduce (j e.1)≠reduce (j e.2)) :
    ExistsAt (length es) (compile es) js (box (length es)) := by
  obtain ⟨p,le,ok,d,gs,read,ends⟩ := witnesses es j proper
  refine ⟨p,le,ok,d,gs,read,?_⟩
  intro i hi
  obtain ⟨e,mem,diff⟩ := selected i hi
  have table : ∀ x y : Fin 9, reduce x≠reduce y → separated (slot (lastGate (y+6-x))) := by decide
  exact ⟨_,ends (e,i) mem,table _ _ diff⟩

theorem graph {v : ℕ} (es : List (Edge v)) :
    ExistsAt (length es) (compile es) (positions es) (box (length es)) ↔ ∃ c : Coloring v, Proper c es := by
  constructor
  · rintro ⟨p,_,ok,_,xs,read,enabled⟩
    obtain ⟨gs,len,rfl,win,_⟩ := (RectangularRayQueries.gate_witness ..).mp ok
    rw [←len,read_address] at read
    obtain rfl := Option.some.inj read
    obtain ⟨f⟩ := compiled_fiber (fun _ => 0) es
    exact sound es _ ((delta_tests _ _ (fun w hw => (f.windows_fit w hw).1)).mpr win) enabled
  · rintro ⟨c,proper⟩
    let j (i : ℕ) := if hi : i<v then embed (c ⟨i,hi⟩) else 0
    have eq (i : Fin v) : j i=embed (c i) := by simp [j]
    have distinct : ∀ e ∈ es, j e.1≠j e.2 := by
      intro e he; rw [eq,eq]
      exact fun same => proper e he (Fin.ext (congrArg (Fin.val (n:=9)) same))
    apply selected_witness es _ j distinct
    intro i hi
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hi
    refine ⟨a.1,mem,?_⟩
    rw [eq,eq]
    have section' : ∀ x : Fin 3, reduce (embed x)=x := by decide
    rw [section',section']; exact proper a.1 (site_bounds es a mem).1

theorem positions_length {v : ℕ} (es : List (Edge v)) : (positions es).length=es.length := by
  simp only [positions,List.length_map]
  induction es with
  | nil => rfl
  | cons e es ih => simpa [sites] using congrArg Nat.succ ih

end D5.S3.Geometry.AngularReadouts.SparseEdgeSlotColoring
