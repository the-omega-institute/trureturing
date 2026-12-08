/- GID: D5/S3/Geometry/AngularReadouts/FixedSlotColoring
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FixedSlotColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A graph edge list compiles to a constant unordered slot and equality windows, feasible precisely for proper three- or nine-colorings in the slot palette. -/
import D5.S3.Geometry.AngularReadouts.FixedSlotWalk

namespace D5.S3.Geometry.AngularReadouts.FixedSlotColoring
open IntervalSlotReader IntervalTape FreeSlotPolynomial PartialSlotFeasibility FixedSlotWalk SlotCompletion
set_option autoImplicit false
variable {V : Type*}

/-- A block has a frame count and names the vertex at its right endpoint. -/
private def width : List (ℕ × V) → ℕ
  | [] => 0
  | (k,_) :: bs => k + width bs

private def marks : List (ℕ × V) → List (V × ℕ)
  | [] => []
  | (k,v) :: bs => (v,k) :: (marks bs).map (fun p => (p.1,k+p.2))

private def value (x : Fin 9) (gs : List Gate) (i : ℕ) : Fin 9 :=
  x + ((gs.take i).map modNine).sum

private theorem join_value (x : Fin 9) (us gs : List Gate) (i : ℕ) :
    value x (us++gs) (us.length+i) = value (value x us us.length) gs i := by
  simp [value,List.take_append,add_assoc,List.take_of_length_le (show (us.map modNine).length ≤ us.length+i by simp)]

private def good (s : Name) (c : V → Fin 9) (x : Fin 9) (bs : List (ℕ × V)) (gs : List Gate) :=
  gs.length = width bs ∧ (∀ g ∈ gs, slot g = readName s) ∧
    ∀ p ∈ marks bs, value x gs p.2 = c p.1

private def run (s : Name) (c : V → Fin 9) (x : Fin 9) : List (ℕ × V) → Prop
  | [] => True
  | (k,v) :: bs => word s k (c v-x) ∧ run s c (c v) bs

private theorem split (s : Name) (c : V → Fin 9) (x : Fin 9) (v : V)
    (us gs : List Gate) (bs : List (ℕ × V)) :
    good s c x ((us.length,v)::bs) (us++gs) ↔
      (∀ g ∈ us, slot g = readName s) ∧ value x us us.length = c v ∧ good s c (c v) bs gs := by
  simp only [good,width,marks,List.length_append,Nat.add_left_cancel_iff,List.forall_mem_append,
    List.forall_mem_cons,List.forall_mem_map,join_value]
  have atEnd : value x (us++gs) us.length = value x us us.length := by simp [value]
  rw [atEnd]
  constructor
  · rintro ⟨hl,⟨hu,hg⟩,h,ht⟩
    exact ⟨hu,h,hl,hg,h ▸ ht⟩
  · rintro ⟨hu,h,hl,hg,ht⟩
    exact ⟨hl,⟨hu,hg⟩,h,h ▸ ht⟩

private theorem builds (s : Name) (c : V → Fin 9) (x : Fin 9) (bs : List (ℕ × V)) :
    (∃ gs, good s c x bs gs) ↔ run s c x bs := by
  induction bs generalizing x with
  | nil => exact ⟨fun _ => trivial,fun _ => ⟨[],by simp [good,width,marks]⟩⟩
  | cons b bs ih =>
    obtain ⟨k,v⟩ := b
    constructor
    · rintro ⟨gs,h⟩
      have le : k ≤ gs.length := by rw [h.1,width]; omega
      have len : (gs.take k).length = k := by simp [Nat.min_eq_left le]
      have expand : good s c x (((gs.take k).length,v)::bs) (gs.take k++gs.drop k) := by
        simpa [len] using h
      obtain ⟨hu,endval,tail⟩ := (split ..).mp expand
      refine ⟨⟨gs.take k,len,hu,?_⟩,(ih _).mp ⟨_,tail⟩⟩
      simp only [value,List.take_length] at endval
      rw [← endval]; abel
    · rintro ⟨⟨us,hl,hu,hd⟩,r⟩
      obtain ⟨gs,tail⟩ := (ih _).mpr r
      subst k
      refine ⟨us++gs,(split ..).mpr ⟨hu,?_,tail⟩⟩
      simp only [value,List.take_length,hd]
      abel

variable [DecidableEq V]

def anchor (v : V) : List (V × ℕ) → ℕ
  | [] => 0
  | (w,i) :: ms => if w=v then i else anchor v ms

theorem anchor_mem (ms : List (V × ℕ)) {v : V} {j : ℕ} (h : (v,j) ∈ ms) :
    (v,anchor v ms) ∈ ms := by
  induction ms with
  | nil => simp at h
  | cons m ms ih =>
    obtain ⟨w,i⟩ := m
    by_cases eq : w=v
    · subst w; simp [anchor]
    · have tail : (v,j) ∈ ms := (List.mem_cons.mp h).resolve_left (fun e => eq (congrArg Prod.fst e).symm)
      simp [anchor,eq,ih tail]

private def tie (i j : ℕ) : Window := ⟨min i j,max i j,0⟩

private theorem passes_tie (gs : List Gate) (i j : ℕ) :
    (slice gs (tie i j)).foldl accumulate 1 = IntervalRayColoring.obs (tie i j).color ↔
    prefixValue gs i = prefixValue gs j := by
  have cancel : ∀ x y : Fin 9, 1+y-x=1 ↔ x=y := by decide
  rcases le_total i j with h|h
  · simp [slice,tie,Nat.min_eq_left h,Nat.max_eq_right h,endpoint_difference _ _ _ h,
      IntervalRayColoring.obs,cancel]
  · simp [slice,tie,Nat.min_eq_right h,Nat.max_eq_left h,endpoint_difference _ _ _ h,
      IntervalRayColoring.obs,cancel,eq_comm]

private def windows (ms : List (V × ℕ)) : List Window :=
  ms.map (fun p => tie p.2 (anchor p.1 ms))

private theorem ties (ms : List (V × ℕ)) (gs : List Gate) :
    tests gs (windows ms) ↔ ∃ c : V → Fin 9, ∀ p ∈ ms, prefixValue gs p.2 = c p.1 := by
  simp only [tests,windows,List.forall_mem_map,passes_tie]
  constructor
  · intro h
    exact ⟨fun v => prefixValue gs (anchor v ms),h⟩
  · rintro ⟨c,h⟩ ⟨v,i⟩ mem
    exact (h _ mem).trans (h _ (anchor_mem ms mem)).symm

/-- Emit a connector followed by an inequality block for each edge in input order. -/
private def blocks (d : Fin 9) : List (V × V) → List (ℕ × V)
  | [] => []
  | (u,v) :: es => (colors d-1,u) :: (colors d-2,v) :: blocks d es

def frameCount (s : Name) (es : List (V × V)) := width (blocks (delta s) es)

def compile (s : Name) (es : List (V × V)) : List Window := windows (marks (blocks (delta s) es))

/-- The three-color instance uses a two-frame connector and a one-frame inequality. -/
def threeSlot : Name := ⟨(0,3),by decide⟩

/-- Prefix positions of the original vertex marks after a given physical frame offset. -/
def schedule (base : ℕ) : List (V × V) → List (V × ℕ)
  | [] => []
  | (u,v)::es => (u,base+2)::(v,base+3)::schedule (base+3) es

omit [DecidableEq V] in
private theorem scheduled_marks (es : List (V × V)) (base : ℕ) :
    (marks (blocks (delta threeSlot) es)).map (fun p => (p.1,base+p.2)) = schedule base es := by
  induction es generalizing base with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have color : colors (delta threeSlot)=3 := by decide
    simp only [blocks,marks,color,List.map_cons,List.map_map,schedule]
    rw [←ih (base+3)]
    simp [Function.comp_def,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem three_windows (es : List (V × V)) : compile threeSlot es =
    (schedule 0 es).map (fun p =>
      let a := anchor p.1 (schedule 0 es)
      (⟨min p.2 a,max p.2 a,0⟩ : Window)) := by
  have eq := scheduled_marks es 0
  simp only [Nat.zero_add,Prod.mk.eta] at eq
  change (marks (blocks (delta threeSlot) es)).map id = _ at eq
  rw [List.map_id] at eq
  rw [←eq]
  rfl

/-- The actual prefix colors are in the translate of the subgroup by the initial residue one. -/
def palette (d x : Fin 9) := available d (x-1) = true

private theorem color_diff : ∀ d x y : Fin 9, palette d x →
    (available d (y-x) = true ↔ palette d y) := by
  unfold palette
  decide

private theorem root_color : ∀ d : Fin 9, palette d 1 := by unfold palette; decide

omit [DecidableEq V] in
private theorem edges (s : Name) (hs : delta s ≠ 0) (c : V → Fin 9) (es : List (V × V))
    (x : Fin 9) (hx : palette (delta s) x) :
    run s c x (blocks (delta s) es) ↔
    ∀ e ∈ es, palette (delta s) (c e.1) ∧ palette (delta s) (c e.2) ∧ c e.1 ≠ c e.2 := by
  induction es generalizing x with
  | nil => simp [run,blocks]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    simp only [blocks,run,connector s hs,unequal s hs,color_diff _ _ _ hx,List.forall_mem_cons]
    constructor
    · rintro ⟨hu,⟨hv,ne⟩,tail⟩
      have pv := (color_diff _ _ _ hu).mp hv
      exact ⟨⟨hu,pv,fun eq => ne (by rw [eq,sub_self])⟩,(ih _ pv).mp tail⟩
    · rintro ⟨⟨hu,hv,ne⟩,tail⟩
      exact ⟨hu,⟨(color_diff _ _ _ hu).mpr hv,fun eq => ne (sub_eq_zero.mp eq).symm⟩,(ih _ hv).mpr tail⟩

private theorem gate_lists {n : ℕ} (s : Name) (ws : List Window) :
    feasible (n:=n) (fun _ => some s) ws ↔ ∃ gs : List Gate,
    gs.length=n ∧ (∀ g ∈ gs, slot g=readName s) ∧ tests gs ws := by
  constructor
  · rintro ⟨a,ha,hw⟩
    exact ⟨List.ofFn a,List.length_ofFn,fun g hg => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
      exact ha i,hw⟩
  · rintro ⟨gs,rfl,ha,hw⟩
    exact ⟨gs.get,fun i => ha _ (List.get_mem ..),by simpa using hw⟩

private instance (d x : Fin 9) : Decidable (palette d x) := inferInstanceAs (Decidable (_=true))

private theorem palette_size : ∀ d : Fin 9, Fintype.card {x : Fin 9 // palette d x} = colors d := by decide

/-- Edge-list coloring and feasibility of the emitted fixed-slot tape are equivalent. -/
theorem correct (s : Name) (hs : delta s ≠ 0) (es : List (V × V)) :
    feasible (n:=frameCount s es) (fun _ => some s) (compile s es) ↔
    ∃ c : V → Fin (colors (delta s)), ∀ e ∈ es, c e.1 ≠ c e.2 := by
  let d := delta s
  let bs := blocks d es
  let label := Fintype.equivFinOfCardEq (palette_size d)
  have readVal (gs : List Gate) (k : ℕ) : prefixValue gs k=value 1 gs k := fold_add ..
  have tape : feasible (n:=frameCount s es) (fun _ => some s) (compile s es) ↔
      ∃ c : V → Fin 9, ∃ gs : List Gate, good s c 1 bs gs := by
    rw [gate_lists]
    constructor
    · rintro ⟨gs,hl,hg,hw⟩
      obtain ⟨c,hc⟩ := (ties (marks bs) gs).mp hw
      exact ⟨c,gs,hl,hg,by simpa only [readVal] using hc⟩
    · rintro ⟨c,gs,hl,hg,hc⟩
      exact ⟨gs,hl,hg,(ties (marks bs) gs).mpr ⟨c,by simpa only [readVal] using hc⟩⟩
  rw [tape]
  simp_rw [builds]
  constructor
  · rintro ⟨c,h⟩
    have edge := (edges s hs c es 1 (root_color _)).mp h
    let get (v : V) : {x : Fin 9 // palette d x} :=
      if ok : palette d (c v) then ⟨c v,ok⟩ else ⟨1,root_color _⟩
    refine ⟨fun v => label (get v),fun e mem eq => ?_⟩
    obtain ⟨hu,hv,ne⟩ := edge e mem
    have same := congrArg Subtype.val (label.injective eq)
    exact ne (by simpa [get,show palette d (c e.1) from hu,show palette d (c e.2) from hv] using same)
  · rintro ⟨c,h⟩
    let f (v : V) := (label.symm (c v)).val
    refine ⟨f,(edges s hs f es 1 (root_color _)).mpr (fun e mem =>
      ⟨(label.symm (c e.1)).property,(label.symm (c e.2)).property,?_⟩)⟩
    intro eq
    exact h e mem (label.symm.injective (Subtype.ext eq))

theorem size (s : Name) (es : List (V × V)) :
    frameCount s es = (colors (delta s)-1 + (colors (delta s)-2))*es.length ∧
    (compile s es).length = 2*es.length := by
  induction es with
  | nil => simp [frameCount,compile,blocks,width,marks,windows]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨hf,hw⟩ := ih
    simp only [frameCount,compile,windows,List.length_map] at hf hw ⊢
    simp [blocks,width,marks,hf,hw,Nat.mul_succ]
    omega

omit [DecidableEq V] in
private theorem mark_bound (bs : List (ℕ × V)) : ∀ p ∈ marks bs, p.2 ≤ width bs := by
  induction bs with
  | nil => simp [marks]
  | cons b bs ih =>
    obtain ⟨k,v⟩ := b
    simp only [marks,width,List.forall_mem_cons,List.forall_mem_map]
    exact ⟨by omega,fun p hp => Nat.add_le_add_left (ih p hp) k⟩

theorem legal (s : Name) (es : List (V × V)) :
    ∀ w ∈ compile s es, Fits (frameCount s es) w ∧ w.color = 0 := by
  let bs := blocks (delta s) es
  change ∀ w ∈ windows (marks bs), Fits (width bs) w ∧ w.color = 0
  simp only [windows,List.forall_mem_map]
  rintro ⟨v,i⟩ h
  exact ⟨⟨(min_le_left ..).trans (le_max_left ..),
    max_le (mark_bound bs _ h) (mark_bound bs _ (anchor_mem _ h))⟩,rfl⟩

end D5.S3.Geometry.AngularReadouts.FixedSlotColoring
