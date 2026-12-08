/- GID: D5/S3/Geometry/AngularReadouts/ShortHeaderObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ShortHeaderObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every nonempty neutral directed prefix of at most three frames has a distinct slotwise transpose satisfying the same legal internal windows, which prevents unique orientation. -/
import D5.S3.Geometry.AngularReadouts.NativeWindowHeader

namespace D5.S3.Geometry.AngularReadouts.ShortHeaderObstruction
open IntervalSlotReader IntervalTape SlotCompletion DirectedRayHeader TwoSlotAxisWidths
set_option autoImplicit false

private def unit (r : Fin 9) := r.val%3 ≠ 0
private instance (r : Fin 9) : Decidable (unit r) := inferInstanceAs (Decidable (_ ≠ _))

private theorem unit_of_directed (a b : FreeSlotPolynomial.Name) (hard : isDirected a b=true)
    (g : Gate) (ok : accepted a b g=true) : unit (modNine g) := by
  have one : ∀ a b, isDirected a b=true →
      unit (Fin.ofNat 9 (TwoSlotOrbit.gap a)) ∧ unit (Fin.ofNat 9 (TwoSlotOrbit.gap b)) := by decide +kernel
  have gate : ∀ g : Gate, unit (Fin.ofNat 9 (TwoSlotOrbit.gap (FreeSlotPolynomial.name (slot g)))) →
      unit (modNine g) := by decide
  apply gate
  rcases (show FreeSlotPolynomial.name (slot g)=a ∨ FreeSlotPolynomial.name (slot g)=b from of_decide_eq_true ok) with h|h
  · rw [h]; exact (one a b hard).1
  · rw [h]; exact (one a b hard).2

private def windowValue (rs : List (Fin 9)) (w : Window) := 1+(slice rs w).sum

/-- A proper nonempty interval of a neutral pair or triple has either
    a single residue or the negative of the omitted single residue. -/
private theorem table : ∀ (n : Fin 4) (r : Fin n.val → Fin 9),
    (∀ i, unit (r i)) → (List.ofFn r).sum=0 → ∀ (l u : Fin 4) (c : Fin 3),
    u.val ≤ n.val → (windowValue (List.ofFn r) ⟨l.val,u.val,c⟩=IntervalRayColoring.obs c ↔
      windowValue ((List.ofFn r).map (- ·)) ⟨l.val,u.val,c⟩=IntervalRayColoring.obs c) := by decide +kernel

private theorem reads (gs : List Gate) (w : Window) :
    (slice gs w).foldl accumulate 1=windowValue (gs.map modNine) w := by
  simp [fold_add,windowValue,slice,List.map_take,List.map_drop]

theorem indistinguishable (a b : FreeSlotPolynomial.Name) (hard : isDirected a b=true)
    (gs : List Gate) (ne : gs≠[]) (short : gs.length≤3)
    (ok : ∀ g ∈ gs, accepted a b g=true) (neutral : gs.foldl accumulate 1=1)
    (ws : List Window) (fit : ∀ w ∈ ws, Fits gs.length w) :
    gs.map transpose ≠ gs ∧ (gs.map transpose).map slot=gs.map slot ∧
      (tests (gs.map transpose) ws ↔ tests gs ws) := by
  have units (g) (mem : g ∈ gs) := unit_of_directed a b hard g (ok g mem)
  have inv : ∀ g, modNine (transpose g) = -modNine g := by decide
  have rs : (gs.map modNine).sum=0 := by
    rw [fold_add] at neutral
    exact add_left_cancel (a:=1) (by simpa only [add_zero] using neutral)
  constructor
  · intro eq
    cases gs with
    | nil => contradiction
    | cons x xs =>
      have flip : transpose x=x := (List.cons.inj eq).1
      have uu := units x (List.mem_cons_self ..)
      exact (show ∀ x, unit (modNine x) → transpose x≠x by decide) x uu flip
  constructor
  · simp [List.map_map,Function.comp_def,fun g => (same_slot_neutral g 0).1]
  · apply forall_congr'
    intro w
    apply forall_congr'
    intro hw
    rw [reads,reads]
    obtain ⟨lf,uf⟩ := fit w hw
    let n : Fin 4 := ⟨gs.length,by omega⟩
    let r : Fin n.val → Fin 9 := fun i => modNine (gs.get i)
    have tape : List.ofFn r=gs.map modNine := by
      rw [← List.ofFn_get gs,List.map_ofFn]; rfl
    have ur : ∀ i, unit (r i) := fun i => units _ (gs.get_mem i)
    have eq := table n r ur (tape ▸ rs) ⟨w.first,by omega⟩ ⟨w.last,by omega⟩ w.color uf
    rw [tape] at eq
    simpa [List.map_map,Function.comp_def,inv] using eq.symm

end D5.S3.Geometry.AngularReadouts.ShortHeaderObstruction
