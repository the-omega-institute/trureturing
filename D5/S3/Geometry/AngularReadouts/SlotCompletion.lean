/- GID: D5/S3/Geometry/AngularReadouts/SlotCompletion
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotCompletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Repeating a single unordered slot leaves two hidden orientations which implement the native binary tape after a length-dependent shift of each window target. -/
import D5.S3.Geometry.AngularReadouts.IntervalSlotReader
import D5.S3.Geometry.AngularReadouts.IntervalRecordCount

namespace D5.S3.Geometry.AngularReadouts.SlotCompletion
open IntervalSlotReader IntervalTape IntervalRayColoring IntervalRecordCount RetainedRayFrames
set_option autoImplicit false

def slice {α : Type*} (xs : List α) (w : Window) := (xs.drop w.first).take (w.last-w.first)
def tests (gs : List Gate) (ws : List Window) :=
  ∀ w ∈ ws, (slice gs w).foldl accumulate 1 = obs w.color

noncomputable def completions (ss : List Slot) (ws : List Window) : Finset (List Gate) := by
  classical
  exact ((Finset.univ : Finset (Fin ss.length → Gate)).image List.ofFn).filter
    (fun gs => gs.map slot=ss ∧ tests gs ws)

theorem mem_completions (ss : List Slot) (ws : List Window) (gs : List Gate) :
    gs ∈ completions ss ws ↔ gs.map slot=ss ∧ tests gs ws := by
  classical
  simp only [completions,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · exact And.right
  · intro h
    have hl : gs.length=ss.length := by simpa using congrArg List.length h.1
    exact ⟨⟨(fun i => gs.get (i.cast hl.symm)),by rcases h with ⟨rfl,_⟩; simp⟩,h⟩

def hidden (b : Bool) : Gate := if b then 42 else 21
def orientation (g : Gate) := decide (g=42)

private theorem hidden_table : ∀ g : Gate, slot g=(2,5) ↔ hidden (orientation g)=g := by decide
theorem read_hidden : ∀ b, orientation (hidden b)=b := by decide

theorem word_iff (gs : List Gate) (n : ℕ) :
    gs.map slot=List.replicate n (2,5) ↔ gs.length=n ∧ (gs.map orientation).map hidden=gs := by
  induction gs generalizing n with
  | nil => cases n <;> simp
  | cons g gs ih =>
    cases n with
    | zero => simp
    | succ n => simp [List.replicate_succ,ih,hidden_table,and_left_comm]

theorem visible (xs : List Bool) :
    (xs.map hidden).map slot=List.replicate xs.length (2,5) := by
  apply (word_iff _ _).mpr
  simp [List.map_map,Function.comp_def,read_hidden]

def lenColor (k : ℕ) : Fin 3 := ⟨k%3,Nat.mod_lt _ (by decide)⟩
def shift (w : Window) : Window := {w with color := w.color+lenColor (w.last-w.first)}

private theorem len_succ (k : ℕ) : lenColor (k+1)=lenColor k+1 := by
  apply Fin.ext
  simp [lenColor,Fin.add_def,Nat.add_mod]

private theorem single : ∀ c b, accumulate (obs c) (hidden b)=obs (c+bit b+1) := by decide

theorem fold_hidden (xs : List Bool) (c : Fin 3) :
    (xs.map hidden).foldl accumulate (obs c)=obs (c+count xs+lenColor xs.length) := by
  induction xs generalizing c with
  | nil => simp [count,lenColor]
  | cons b xs ih =>
    rw [List.map_cons,List.foldl_cons,single,ih,List.length_cons,len_succ]
    simp only [count,List.map_cons,List.sum_cons]
    congr 1
    abel

theorem shift_test (xs : List Bool) (w : Window) (hw : Fits xs.length w) :
    (slice (xs.map hidden) (shift w)).foldl accumulate 1=obs (shift w).color ↔ Pass xs w := by
  have size : (slice xs w).length=w.last-w.first := by
    simp only [slice,List.length_take,List.length_drop]
    exact Nat.min_eq_left (Nat.sub_le_sub_right hw.2 _)
  have native := fold_count (slice xs w) 0
  have h := fold_hidden (slice xs w) 0
  change (slice xs w).foldl (fun (q : Fin 9) b => 64*q + (if b then 21 else 0)) 1=_ at native
  change ((slice xs w).map hidden).foldl accumulate 1=_ at h
  simp only [zero_add,size] at h native
  unfold Pass residue
  change (List.take _ (List.drop _ (List.map hidden xs))).foldl accumulate 1 = _ ↔
    (slice xs w).foldl (fun (q : Fin 9) b => 64*q + (if b then 21 else 0)) 1 = _
  rw [← List.map_drop,← List.map_take]
  change ((slice xs w).map hidden).foldl accumulate 1 = _ ↔ _
  rw [h,native]
  have inj : Function.Injective obs := by decide
  simp only [shift,inj.eq_iff,add_left_inj]

theorem oriented_tests (xs : List Bool) (ws : List Window) (fit : ∀ w ∈ ws, Fits xs.length w) :
    tests (xs.map hidden) (ws.map shift) ↔ passes ws xs := by
  simp only [tests,passes,List.forall_mem_map]
  exact forall_congr' (fun w => forall_congr' (fun h => shift_test _ _ (fit w h)))

theorem completions_image (n : ℕ) (ws : List Window) (fit : ∀ w ∈ ws, Fits n w) :
    completions (List.replicate n (2,5)) (ws.map shift) =
      (records n ws).image (List.map hidden) := by
  ext gs
  rw [mem_completions,Finset.mem_image,word_iff]
  constructor
  · rintro ⟨⟨hl,eq⟩,ok⟩
    let xs := gs.map orientation
    have lx : xs.length=n := by simp [xs,hl]
    refine ⟨xs,(mem_records _ _ _).mpr ⟨lx,?_⟩,eq⟩
    apply (oriented_tests xs ws (by simpa only [lx] using fit)).mp
    simpa only [xs,eq] using ok
  · rintro ⟨xs,hm,rfl⟩
    obtain ⟨hl,ok⟩ := (mem_records _ _ _).mp hm
    exact ⟨(word_iff _ _).mp (hl ▸ visible xs),
      (oriented_tests xs ws (by simpa only [hl] using fit)).mpr ok⟩

end D5.S3.Geometry.AngularReadouts.SlotCompletion
