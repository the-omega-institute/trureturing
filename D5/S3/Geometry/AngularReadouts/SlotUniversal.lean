/- GID: D5/S3/Geometry/AngularReadouts/SlotUniversal
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotUniversal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A residue window is certain under every orientation of a realizable unordered-slot transcript exactly when the target is the sentinel and every covered slot is diagonal. -/
import D5.S3.Geometry.AngularReadouts.SlotCompletion

namespace D5.S3.Geometry.AngularReadouts.SlotUniversal
open SlotCompletion IntervalSlotReader IntervalTape IntervalRayColoring
set_option autoImplicit false

def diagonal (s : Slot) := s.1=s.2
def swap (g : Gate) : Gate := ⟨(8*(g.val%8)+g.val/8)%64,Nat.mod_lt _ (by decide)⟩

private theorem swap_slot : ∀ g, slot (swap g)=slot g := by decide
private theorem swap_residue : ∀ g, modNine (swap g)=modNine g ↔ diagonal (slot g) := by unfold diagonal; decide
private theorem stationary : ∀ g q, diagonal (slot g) → accumulate q g=q := by unfold diagonal; decide

private theorem constant (gs : List Gate) (q r : Fin 9) :
    (∀ ys : List Gate, ys.map slot=gs.map slot → ys.foldl accumulate q=r) ↔
      (∀ g ∈ gs, diagonal (slot g)) ∧ q=r := by
  induction gs generalizing q r with
  | nil => simp
  | cons g gs ih =>
    constructor
    · intro h
      have extend (x : Gate) (hx : slot x=slot g) :
          (∀ y ∈ gs, diagonal (slot y)) ∧ accumulate q x=r := by
        apply (ih _ _).mp
        intro ys hy
        exact h (x::ys) (by simp [hx,hy])
      have orig := extend g rfl
      have alt := extend (swap g) (swap_slot g)
      have eq : modNine (swap g)=modNine g := add_left_cancel (alt.2.trans orig.2.symm)
      have diag := (swap_residue g).mp eq
      exact ⟨by simpa only [List.forall_mem_cons] using And.intro diag orig.1,
        (stationary g q diag).symm.trans orig.2⟩
    · rintro ⟨ds,rfl⟩ ys hy
      cases ys with
      | nil => simp at hy
      | cons x ys =>
        obtain ⟨hs,ht⟩ := List.cons.inj hy
        have dx : diagonal (slot x) := hs ▸ ds g (by simp)
        rw [List.foldl_cons,stationary _ _ dx]
        exact (ih q q).mpr ⟨fun u hu => ds u (List.mem_cons_of_mem _ hu),rfl⟩ _ ht

private theorem localize (gs : List Gate) (w : Window) (hw : Fits gs.length w) (r : Fin 9) :
    (∀ ys : List Gate, ys.map slot=gs.map slot → (slice ys w).foldl accumulate 1=r) ↔
      ∀ mid : List Gate, mid.map slot=(slice gs w).map slot → mid.foldl accumulate 1=r := by
  let pre := gs.take w.first
  let mid := slice gs w
  let rest := (gs.drop w.first).drop (w.last-w.first)
  have first : pre.length=w.first := by
    simp [pre,Nat.min_eq_left (hw.1.trans hw.2)]
  have width : mid.length=w.last-w.first := by
    simp [mid,slice,Nat.min_eq_left (Nat.sub_le_sub_right hw.2 w.first)]
  have split : pre++(mid++rest)=gs := by
    simp only [pre,mid,slice,rest,List.take_append_drop]
  constructor
  · intro h ys hs
    have ly : ys.length=w.last-w.first := by
      have eq := congrArg List.length hs
      simpa only [List.length_map,← width] using eq
    have view : (pre++(ys++rest)).map slot=gs.map slot := by
      calc
        _ = (pre++(mid++rest)).map slot := by simp only [List.map_append]; rw [hs]
        _ = _ := congrArg (List.map slot) split
    have test := h _ view
    simpa only [slice,List.drop_left' first,List.take_left' ly] using test
  · intro h ys hy
    apply h
    simpa only [slice,List.map_take,List.map_drop] using congrArg (fun ss => slice ss w) hy

theorem universal_iff (gs : List Gate) (ws : List Window) (fit : ∀ w ∈ ws, Fits gs.length w) :
    (∀ ys : List Gate, ys.map slot=gs.map slot → tests ys ws) ↔
      ∀ w ∈ ws, w.color=0 ∧ ∀ s ∈ slice (gs.map slot) w, diagonal s := by
  have one (w : Window) (hw : w ∈ ws) :
      (∀ ys : List Gate, ys.map slot=gs.map slot → (slice ys w).foldl accumulate 1=obs w.color) ↔
        w.color=0 ∧ ∀ s ∈ slice (gs.map slot) w, diagonal s := by
    rw [localize _ _ (fit w hw),constant]
    have sentinel : ∀ c, (1:Fin 9)=obs c ↔ c=0 := by decide
    rw [sentinel,and_comm]
    apply and_congr_right
    intro _
    simp only [slice,← List.map_drop,← List.map_take,List.forall_mem_map]
  constructor
  · intro h w hw
    exact (one _ hw).mp fun ys hy => h ys hy w hw
  · intro h ys hy w hw
    exact (one _ hw).mpr (h w hw) _ hy

private def off (s : Slot) := s.1 != s.2
private def addOff (k : ℕ) (s : Slot) := k+(off s).toNat

/-- One pass over the transcript builds a random-access prefix count. -/
def check (ss : List Slot) (ws : List Window) : Bool :=
  let a := (ss.scanl addOff 0).toArray
  ws.all fun w => w.color==0 && w.first≤w.last && w.last<a.size &&
    a[w.first]? == a[w.last]?

private theorem prefix_count (ss : List Slot) (k : ℕ) : ss.foldl addOff k=k+ss.countP off := by
  induction ss generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases h : off x <;> simp [addOff,h,ih,Nat.add_comm,Nat.add_left_comm]

theorem check_correct (gs : List Gate) (ws : List Window) (fit : ∀ w ∈ ws, Fits gs.length w) :
    check (gs.map slot) ws=true ↔ ∀ ys : List Gate, ys.map slot=gs.map slot → tests ys ws := by
  rw [universal_iff _ _ fit]
  unfold check
  rw [List.all_eq_true]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  let ss := gs.map slot
  have hi := (fit w hw).1
  have hj : w.last≤ss.length := by simpa [ss] using (fit w hw).2
  have left := hi.trans hj
  have split : ss.take w.first ++ slice ss w = ss.take w.last := by
    simpa [slice,List.take_take,Nat.min_eq_left hi,Nat.min_eq_right hi,List.drop_take] using
      List.take_append_drop w.first (ss.take w.last)
  have arith := congrArg (List.countP off) split
  rw [List.countP_append] at arith
  change (_ && _ && _ && ((ss.scanl addOff 0).toArray[w.first]? == (ss.scanl addOff 0).toArray[w.last]?))=true ↔ _
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,hi,and_true,
    List.size_toArray,List.length_scanl,List.getElem?_toArray,List.getElem?_scanl,ite_eq_left left,
    ite_eq_left hj,Option.some.injEq,prefix_count,zero_add]
  have bound : w.last < (gs.map slot).length + 1 := Nat.lt_succ_of_le hj
  simp only [bound,and_true]
  apply and_congr_right
  intro _
  have count_eq : (List.take w.first ss).countP off = (List.take w.last ss).countP off ↔
      (slice ss w).countP off=0 := by omega
  rw [count_eq,List.countP_eq_zero]
  simp [ss,off,diagonal]

end D5.S3.Geometry.AngularReadouts.SlotUniversal
