/- GID: D5/S3/Combinatorics/Graph/LadderCut/ColumnStarts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/ColumnStarts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Starting columns detect disconnection in circular and Möbius ladder survivors. -/

import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionColumns

/-! Opening the survivor graph at a missing rail boundary identifies each component
with its first occupied column. The resulting disconnection criterion supplies the
graph test for the [computer-assisted support checker](
https://github.com/the-omega-institute/trureturing/issues/43678#issuecomment-7653024286).
-/

set_option autoImplicit false

namespace BipartiteLadder

variable {n : ℕ} [NeZero n]

/-- Occupied columns whose incoming boundary has no surviving rail. -/
abbrev ColumnStart (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) :=
  {i : OccupiedColumn d // ¬ railJoined twisted hn d (prev i.val)}

/-- Opening at a missing boundary gives each column component a unique start.
The inverse takes the occupied column of least rotated index in the component. -/
private noncomputable def columnStartEquivColumnComponent
    (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) (origin : Fin n)
    (hmissing : ¬ railJoined twisted hn d (prev origin)) :
    ColumnStart twisted hn d ≃ (survivorColumnGraph twisted hn d).ConnectedComponent := by
  classical
  let C := survivorColumnGraph twisted hn d
  let index (i : Fin n) : ℕ := (i - origin).val
  have index_injective : Function.Injective index :=
    fun _ _ h => sub_left_injective (Fin.ext h)
  have prev_index_step (i : Fin n) (hi : 0 < index i) :
      index (prev i) + 1 = index i := by
    have hrot : prev i - origin = prev (i - origin) := by
      simp only [prev, sub_eq_add_neg, add_right_comm]
    rcases prev_index (i - origin) with h | ⟨h, _⟩
    · simpa only [index, hrot] using h
    · exact (Nat.ne_of_gt hi h).elim
  have exists_index (c : C.ConnectedComponent) :
      ∃ k : ℕ, ∃ a : OccupiedColumn d, C.connectedComponentMk a = c ∧ index a.val = k := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h a => exact ⟨index a.val, a, rfl, rfl⟩
  let least (c : C.ConnectedComponent) : OccupiedColumn d :=
    (Nat.find_spec (exists_index c)).choose
  have least_spec (c : C.ConnectedComponent) :
      C.connectedComponentMk (least c) = c ∧ index (least c).val = Nat.find (exists_index c) :=
    (Nat.find_spec (exists_index c)).choose_spec
  have least_le (c : C.ConnectedComponent) (a : OccupiedColumn d)
      (ha : C.connectedComponentMk a = c) : index (least c).val ≤ index a.val := by
    rw [(least_spec c).2]
    exact Nat.find_min' (exists_index c) ⟨a, ha, rfl⟩
  have least_start (c : C.ConnectedComponent) :
      ¬ railJoined twisted hn d (prev (least c).val) := by
    let a := least c
    change ¬ railJoined twisted hn d (prev a.val)
    by_cases ha : a.val = origin
    · simpa only [ha] using hmissing
    · have hpos : 0 < index a.val := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact ha (index_injective (hz.trans (by simp [index])))
      intro hjoin
      have hpocc : columnOccupied d (prev a.val) := by
        obtain ⟨b, _, hb, _, _⟩ := hjoin
        exact ⟨b, hb⟩
      let p : OccupiedColumn d := ⟨prev a.val, hpocc⟩
      have hadj : C.Adj p a := (survivorColumnGraph_adj_iff twisted hn p a).mpr
        (Or.inl ⟨(next_prev a.val).symm, hjoin⟩)
      have hp : C.connectedComponentMk p = c :=
        (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans (least_spec c).1
      have hle := least_le c p hp
      have hstep := prev_index_step a.val hpos
      change index a.val ≤ index (prev a.val) at hle
      omega
  refine
    { toFun := fun s => C.connectedComponentMk s.val
      invFun := fun c => ⟨least c, least_start c⟩
      left_inv := ?_
      right_inv := fun c => (least_spec c).1 }
  intro s
  let c := C.connectedComponentMk s.val
  have hle := least_le c s.val rfl
  apply Subtype.ext
  apply Subtype.ext
  apply index_injective
  change index (least c).val = index s.val.val
  by_contra hne
  have hlt : index (least c).val < index s.val.val := lt_of_le_of_ne hle hne
  have hreach : C.Reachable (least c) s.val :=
    SimpleGraph.ConnectedComponent.exact (least_spec c).1
  have hinterval :=
    (column_reachable_iff_interval_of_missing_boundary twisted hn origin hmissing
      (least c) s.val hle).mp hreach
  have hstep := prev_index_step s.val.val (by omega)
  have hprevle : index (least c).val ≤ (prev s.val.val - origin).val := by
    change index (least c).val ≤ index (prev s.val.val)
    omega
  have hprevlt : (prev s.val.val - origin).val < index s.val.val := by
    change index (prev s.val.val) < index s.val.val
    omega
  apply s.property
  simpa only [sub_add_cancel] using (hinterval (prev s.val.val - origin) hprevle hprevlt)

/-- At a missing incoming boundary, starts index the components of the row survivor graph. -/
noncomputable def columnStartEquivRowComponent
    (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) (origin : Fin n)
    (hmissing : ¬ railJoined twisted hn d (prev origin)) :
    ColumnStart twisted hn d ≃ (rowSurvivorGraph twisted hn d).ConnectedComponent :=
  (columnStartEquivColumnComponent twisted hn d origin hmissing).trans
    (rowComponentEquivColumn twisted hn d).symm

/-- A row survivor graph fails to be connected exactly when it has no vertices
or has at least two distinct starting columns. -/
theorem row_not_connected_iff_empty_or_two_column_starts
    (twisted : Bool) (hn : 2 ≤ n) (d : Finset (Vertex n)) :
    ¬ (rowSurvivorGraph twisted hn d).Connected ↔
      IsEmpty (RowSurvivor d) ∨ ∃ a b : ColumnStart twisted hn d, a ≠ b := by
  classical
  let R := rowSurvivorGraph twisted hn d
  change ¬ R.Connected ↔ _
  have empty_not_connected (he : IsEmpty (RowSurvivor d)) : ¬ R.Connected :=
    fun hconn => (not_nonempty_iff.mpr he) hconn.nonempty
  by_cases hall : ∀ i : Fin n, railJoined twisted hn d i
  · have hocc (i : Fin n) : columnOccupied d i := by
      obtain ⟨b, _, hb, _, _⟩ := hall i
      exact ⟨b, hb⟩
    have hconn : R.Connected := by
      by_contra hdis
      obtain ⟨i, _, _, hi, _⟩ :=
        (row_not_connected_iff_two_missing_boundaries_of_all_occupied twisted hn d hocc).mp hdis
      exact hi (hall i)
    constructor
    · exact fun hdis => (hdis hconn).elim
    · rintro (he | ⟨a, _, _⟩)
      · exact empty_not_connected he
      · exact (a.property (hall _)).elim
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    have hcut : ¬ railJoined twisted hn d (prev (next i)) := by
      simpa [prev, next] using hi
    let e := columnStartEquivRowComponent twisted hn d (next i) hcut
    constructor
    · intro hdis
      by_cases hsurv : Nonempty (RowSurvivor d)
      · right
        by_contra hnopair
        apply hdis
        refine (SimpleGraph.connected_iff R).mpr ⟨?_, hsurv⟩
        intro u v
        apply SimpleGraph.ConnectedComponent.exact
        apply e.symm.injective
        by_contra hne
        exact hnopair ⟨_, _, hne⟩
      · exact Or.inl (not_nonempty_iff.mp hsurv)
    · rintro (he | ⟨a, b, hab⟩) hconn
      · exact empty_not_connected he hconn
      · have componentsSubsingleton := hconn.preconnected.subsingleton_connectedComponent
        exact hab (e.injective (componentsSubsingleton.allEq _ _))

end BipartiteLadder
