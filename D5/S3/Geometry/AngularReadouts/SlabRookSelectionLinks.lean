/- GID: D5/S3/Geometry/AngularReadouts/SlabRookSelectionLinks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookSelectionLinks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Additional native equality windows between selection marks impose exactly the requested equivalences between occupied cells on the same geometric witness. -/
import D5.S3.Geometry.AngularReadouts.SlabRookBooleanMatching

namespace D5.S3.Geometry.AngularReadouts.SlabRookSelectionLinks
open SlabRookIncidences SlabRookWindowWiring SlabRookMaskedCoordinates SlabRookBooleanMatching
open SlabRookFrameLabels SlabRookFrameProduct SlabIncidenceTile SlabIncidenceReadback PlaneGraphTape
open BlueprintRayAddress PrimitiveGateReduction IntervalSlotReader IntervalTape
set_option autoImplicit false

abbrev Cell (k : ℕ) := Fin k × Fin k
abbrev Link (k : ℕ) := Cell k × Cell k

def markPos {k : ℕ} (u : Cell k) := start k u.1 u.2 0 1+1
def window {k : ℕ} (l : Link k) : Window :=
  ⟨min (markPos l.1) (markPos l.2),max (markPos l.1) (markPos l.2),0⟩

theorem fits_window {k : ℕ} (l : Link k) : Fits (frames k) (window l) := by
  have bound (u : Cell k) : markPos u≤frames k := by
    have h := cell_lt u.1.isLt u.2.isLt
    unfold markPos start frames
    rw [Nat.mul_assoc 18 k k]
    omega
  exact ⟨(min_le_left ..).trans (le_max_left ..),max_le (bound _) (bound _)⟩

theorem selectedMark {k : ℕ} (σ : Equiv.Perm (Fin k)) (u : Cell k) :
    PlaneGraphTape.pref (tape (symbols σ)) (markPos u)=bitColor (decide (u.1=σ u.2)) := by
  have mark := (values (symbols σ) (accepted σ).1 u.1.isLt u.2.isLt
    (show 0<2 by decide) (show 1<3 by decide)).1
  apply mark.trans
  apply congrArg bitColor
  apply Bool.eq_iff_iff.mpr
  simpa only [SlabRookPathReadback.row,Fin.val_one,decide_eq_true_eq] using row_selected σ u.1 u.2

theorem link_test {k : ℕ} (σ : Equiv.Perm (Fin k)) (l : Link k) :
    SlotCompletion.tests (tape (symbols σ)) [window l] ↔ (l.1.1=σ l.1.2 ↔ l.2.1=σ l.2.2) := by
  unfold window
  rw [equality_window _ _ _ ((min_le_left ..).trans (le_max_left ..))]
  have inj : Function.Injective bitColor := by unfold Function.Injective; decide
  by_cases lt : markPos l.1 ≤ markPos l.2
  · rw [min_eq_left lt,max_eq_right lt,selectedMark,selectedMark,inj.eq_iff,decide_eq_decide]
  · have rev := le_of_not_ge lt
    rw [min_eq_right rev,max_eq_left rev,eq_comm,selectedMark,selectedMark,inj.eq_iff,decide_eq_decide]

def Agrees {k : ℕ} (L : List (Link k)) (σ : Equiv.Perm (Fin k)) :=
  ∀ l∈L, l.1.1=σ l.1.2 ↔ l.2.1=σ l.2.2

theorem extra_tests {k : ℕ} (σ : Equiv.Perm (Fin k)) (L : List (Link k)) :
    SlotCompletion.tests (tape (symbols σ)) (L.map window) ↔ Agrees L σ := by
  simp only [SlotCompletion.tests,List.forall_mem_map,Agrees]
  apply forall_congr'; intro l
  apply forall_congr'; intro _
  simpa only [SlotCompletion.tests,List.forall_mem_singleton] using link_test σ l

def WithWindows {k : ℕ} (E : Fin k → Fin k → Bool) (ws : List Window) (p : Ray) :=
  p≤UnitSlabRecords.box (frames k) ∧ ∃ f : Fin (frames k) → Gate,
    p=address 0 (List.ofFn f) ∧ SlotCompletion.tests (List.ofFn f) (windows k++ws) ∧
    (∀ t, nativeLabel t (f t)≠.zero) ∧ permits (matrixMask E) f

def Linked {k : ℕ} (E : Fin k → Fin k → Bool) (L : List (Link k)) := WithWindows E (L.map window)

private theorem stream_eq {k : ℕ} {σ : Equiv.Perm (Fin k)} {f : Fin (frames k) → Gate}
    (h : point σ=address 0 (List.ofFn f)) : tape (symbols σ)=List.ofFn f := by
  have lens : (tape (symbols σ)).length=(List.ofFn f).length := by
    rw [List.length_ofFn,tape_length,(accepted σ).1,frames]; ring
  have raw := SparseEdgeSlotColoring.read_address (tape (symbols σ))
  change address 0 (tape (symbols σ))=_ at h
  rw [lens,h,SparseEdgeSlotColoring.read_address] at raw
  exact (Option.some.inj raw).symm

theorem withWindows_iff {k : ℕ} (E : Fin k → Fin k → Bool) (ws : List Window) (p : Ray) :
    WithWindows E ws p ↔ ∃ σ : Equiv.Perm (Fin k), point σ=p ∧ (∀ j, E (σ j) j=true) ∧ SlotCompletion.tests (tape (symbols σ)) ws := by
  have tests (f : Fin (frames k) → Gate) :
      SlotCompletion.tests (List.ofFn f) (windows k++ws) ↔
      SlotCompletion.tests (List.ofFn f) (windows k) ∧ SlotCompletion.tests (List.ofFn f) ws :=
    List.forall_mem_append
  constructor
  · rintro ⟨box,f,rfl,w,base,mask⟩
    obtain ⟨old,extra⟩ := (tests f).mp w
    obtain ⟨σ,eq,ok⟩ := (feasible_iff _ _).mp ⟨box,f,rfl,old,base,mask⟩
    exact ⟨σ,eq,(matrix_permits ..).mp ok,(stream_eq eq).symm ▸ extra⟩
  · rintro ⟨σ,rfl,ed,agree⟩
    have yes := (feasible_iff (matrixMask E) (point σ)).mpr ⟨σ,rfl,(matrix_permits ..).mpr ed⟩
    obtain ⟨box,f,eq,old,base,mask⟩ := yes
    exact ⟨box,f,eq,(tests f).mpr ⟨old,stream_eq eq ▸ agree⟩,base,mask⟩

theorem linked_iff {k : ℕ} (E : Fin k → Fin k → Bool) (L : List (Link k)) (p : Ray) :
    Linked E L p ↔ ∃ σ : Equiv.Perm (Fin k), point σ=p ∧ (∀ j, E (σ j) j=true) ∧ Agrees L σ := by
  simp only [Linked,withWindows_iff,extra_tests]

/-- A certificate gives one row per column. Distinctness, permitted edges and the link list
    can all be checked directly without constructing the geometric point. -/
def check {k : ℕ} (E : Fin k → Fin k → Bool) (L : List (Link k)) (f : Fin k → Fin k) :=
  decide (∀ i j, f i=f j → i=j) && decide (∀ j, E (f j) j=true) &&
    L.all (fun l => decide ((l.1.1=f l.1.2) ↔ (l.2.1=f l.2.2)))

theorem check_iff {k : ℕ} (E : Fin k → Fin k → Bool) (L : List (Link k)) :
    (∃ p, Linked E L p) ↔ ∃ f, check E L f=true := by
  have checks (f : Fin k → Fin k) : check E L f=true ↔
      (Function.Injective f ∧ ∀ j, E (f j) j=true) ∧
        ∀ l∈L, l.1.1=f l.1.2 ↔ l.2.1=f l.2.2 := by
    simp [check,Function.Injective]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨σ,_,ed,ok⟩ := (linked_iff ..).mp h
    exact ⟨σ,(checks _).mpr ⟨⟨σ.injective,ed⟩,ok⟩⟩
  · rintro ⟨f,ok⟩
    obtain ⟨⟨inj,ed⟩,agree⟩ := (checks _).mp ok
    let σ := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    exact ⟨point σ,(linked_iff ..).mpr ⟨σ,rfl,ed,agree⟩⟩

end D5.S3.Geometry.AngularReadouts.SlabRookSelectionLinks
