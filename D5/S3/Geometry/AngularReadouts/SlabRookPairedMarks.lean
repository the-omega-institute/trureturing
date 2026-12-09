/- GID: D5/S3/Geometry/AngularReadouts/SlabRookPairedMarks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookPairedMarks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The row and column selection marks give distinct physical endpoints with the same Boolean readout at a cell. Sorting a comparison preserves its meaning and the multiplicities of its endpoints. -/
import D5.S3.Geometry.AngularReadouts.SlabRookSelectionLinks

namespace D5.S3.Geometry.AngularReadouts.SlabRookPairedMarks
open SlabRookSelectionLinks SlabRookMaskedCoordinates SlabRookFrameLabels SlabRookWindowWiring
open SlabIncidenceTile SlabIncidenceReadback SlabRookIncidences IntervalTape
set_option autoImplicit false

def port {k : ℕ} (u : Cell k) (s : Fin 2) := pos (u,s,1) 1
theorem port_inj {k : ℕ} {u w : Cell k} {s t : Fin 2}
    (h : (port u s).val=(port w t).val) : u=w ∧ s=t := by
  have same := (layout k).injective (show port u s=port w t from Fin.ext h)
  simpa [Prod.mk.injEq] using same

theorem read_port {k : ℕ} (σ : Equiv.Perm (Fin k)) (u : Cell k) (s : Fin 2) :
    PlaneGraphTape.pref (tape (symbols σ)) (port u s).val=bitColor (decide (u.1=σ u.2)) := by
  have h := accepted σ
  have eq := ((window_iff _ _ h.1).mp h.2.1).1 u.1 u.1.isLt u.2 u.2.isLt
  have marks (d : Fin 2) := (values (symbols σ) h.1 u.1.isLt u.2.isLt d.isLt (show 1<3 by decide)).1
  have same : (atSite (symbols σ) k u.1 u.2 s 1).1=(atSite (symbols σ) k u.1 u.2 0 1).1 := by
    fin_cases s
    · rfl
    · exact eq.2.2.2.2.symm
  calc
    _ = bitColor (atSite (symbols σ) k u.1 u.2 s 1).1 := by rw [port,pos_val]; exact marks s
    _ = bitColor (atSite (symbols σ) k u.1 u.2 0 1).1 := congrArg bitColor same
    _ = _ := (marks 0).symm.trans (selectedMark σ u)

def cross {k : ℕ} (l : Link k) : Window :=
  let a := (port l.1 1).val
  let b := (port l.2 0).val
  ⟨min a b,max a b,0⟩

theorem fits_cross {k : ℕ} (l : Link k) : Fits (frames k) (cross l) :=
  ⟨(min_le_left ..).trans (le_max_left ..),max_le (port l.1 1).isLt.le (port l.2 0).isLt.le⟩

theorem cross_test {k : ℕ} (σ : Equiv.Perm (Fin k)) (l : Link k) :
    SlotCompletion.tests (tape (symbols σ)) [cross l] ↔ (l.1.1=σ l.1.2 ↔ l.2.1=σ l.2.2) := by
  unfold cross
  rw [equality_window _ _ _ ((min_le_left ..).trans (le_max_left ..))]
  have inj : Function.Injective bitColor := by unfold Function.Injective; decide
  by_cases le : (port l.1 1).val≤(port l.2 0).val
  · rw [min_eq_left le,max_eq_right le,read_port,read_port,inj.eq_iff,decide_eq_decide]
  · have rev := le_of_not_ge le
    rw [min_eq_right rev,max_eq_left rev,eq_comm,read_port,read_port,inj.eq_iff,decide_eq_decide]

theorem cross_tests {k : ℕ} (σ : Equiv.Perm (Fin k)) (L : List (Link k)) :
    SlotCompletion.tests (tape (symbols σ)) (L.map cross) ↔ Agrees L σ := by
  simp only [SlotCompletion.tests,List.forall_mem_map,Agrees]
  apply forall_congr'; intro l
  apply forall_congr'; intro _
  simpa only [SlotCompletion.tests,List.forall_mem_singleton] using cross_test σ l

def ends (ws : List Window) := ws.flatMap fun w => [w.first,w.last]

private theorem end_perm {k : ℕ} (L : List (Link k)) :
    (ends (L.map cross)).Perm ((L.map (fun l => (port l.1 1).val))++L.map (fun l => (port l.2 0).val)) := by
  induction L with
  | nil => exact List.Perm.nil
  | cons l ls ih =>
    let a := (port l.1 1).val
    let b := (port l.2 0).val
    change (min a b::max a b::ends (ls.map cross)).Perm (a::(_++b::_))
    have straight := (ih.cons b).trans List.perm_middle.symm
    by_cases h : a≤b
    · rw [min_eq_left h,max_eq_right h]
      exact straight.cons a
    · rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)]
      exact (List.Perm.swap _ _ _).trans (straight.cons a)

theorem distinct_ends {k : ℕ} (L : List (Link k)) (src : (L.map Prod.fst).Nodup)
    (dst : (L.map Prod.snd).Nodup) : (ends (L.map cross)).Nodup := by
  apply (end_perm L).nodup_iff.mpr
  apply List.nodup_append.mpr
  have inj (s : Fin 2) : Function.Injective (fun u : Cell k => (port u s).val) := fun _ _ h => (port_inj h).1
  refine ⟨by simpa [Function.comp_def] using src.map (inj 1),by simpa [Function.comp_def] using dst.map (inj 0),?_⟩
  intro a ha b hb
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
  exact fun h => (by decide : (1 : Fin 2)≠0) (port_inj h).2

end D5.S3.Geometry.AngularReadouts.SlabRookPairedMarks
