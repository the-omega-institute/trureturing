/- GID: D5/S3/Geometry/AngularReadouts/ClosedWindowComponents
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ClosedWindowComponents
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed windows determine graph components and modular offsets that hold for every feasible prefix path. -/
import D5.S3.Geometry.AngularReadouts.ActiveWindowStarts

namespace D5.S3.Geometry.AngularReadouts.ClosedWindowComponents
open IntervalTape LaminarSlotWindows FreeSlotPolynomial
set_option autoImplicit false

abbrev Label := ℕ × Fin 9

private def cache (t : ℕ) (f : ℕ → Label) : ℕ → Label :=
  let v := Array.ofFn (fun i : Fin (t+1) => f i.val)
  fun x => if h : x<t+1 then v[x]'(by simpa [v] using h) else f x

@[simp] private theorem cache_apply (t : ℕ) (f : ℕ → Label) (x : ℕ) : cache t f x=f x := by
  simp [cache]

def closed (t : ℕ) (w : Window) := decide (w.first<w.last ∧ w.last≤t)

private def merge (old : ℕ → Label) (w : Window) (x : ℕ) : Label :=
  if (old x).1=(old w.last).1 then
    ((old w.first).1,(old x).2 + (target w+(old w.first).2-(old w.last).2))
  else old x

def labels (t : ℕ) : List Window → ℕ → Label
  | [] => fun x => (x,0)
  | w::ws =>
    let old := labels t ws
    if closed t w then cache t (merge old w) else old

/-- A prefix satisfying every closed edge realizes its assigned offset from the component root. -/
theorem offset (t : ℕ) (ws : List Window) (p : ℕ → Fin 9)
    (ok : ∀ w ∈ ws, closed t w=true → p w.last-p w.first=target w) (x : ℕ) :
    p x = p (labels t ws x).1 + (labels t ws x).2 := by
  induction ws generalizing x with
  | nil => simp [labels]
  | cons w ws ih =>
    have prev := ih (fun W h => ok W (List.mem_cons_of_mem _ h))
    by_cases hc : closed t w=true
    · simp only [labels,hc,ite_true,cache_apply,merge]
      split
      · next eq =>
        have hx := prev x
        rw [eq] at hx
        have ha := prev w.first
        have hb := prev w.last
        have edge := ok w (List.mem_cons_self ..) hc
        dsimp only
        rw [hx,←edge,ha,hb]
        abel
      · exact prev x
    · simpa [labels,hc] using prev x

def Edge (t : ℕ) (ws : List Window) (x y : ℕ) :=
  ∃ w ∈ ws, closed t w=true ∧ w.first=x ∧ w.last=y

abbrev Connected (t : ℕ) (ws : List Window) := Relation.EqvGen (Edge t ws)

private theorem root_path (t : ℕ) (ws : List Window) (x : ℕ) :
    Connected t ws x (labels t ws x).1 := by
  induction ws generalizing x with
  | nil => exact .refl _
  | cons w ws ih =>
    have incl : Edge t ws ≤ Edge t (w::ws) := fun _ _ ⟨v,hv,h⟩ => ⟨v,List.mem_cons_of_mem _ hv,h⟩
    have prev (a : ℕ) : Connected t (w::ws) a (labels t ws a).1 :=
      Relation.EqvGen.mono incl _ _ (ih a)
    by_cases hc : closed t w=true
    · simp only [labels,hc,ite_true,cache_apply,merge]
      split
      · next eq =>
        have first : Connected t (w::ws) w.first w.last := .rel _ _ ⟨w,List.mem_cons_self ..,hc,rfl,rfl⟩
        apply Relation.EqvGen.trans _ _ _ (prev x)
        rw [eq]
        exact .trans _ _ _ (.symm _ _ (prev w.last)) (.trans _ _ _ (.symm _ _ first) (prev w.first))
      · exact prev x
    · simpa [labels,hc] using prev x

private theorem edge_root (t : ℕ) (ws : List Window) (x y : ℕ) (edge : Edge t ws x y) :
    (labels t ws x).1=(labels t ws y).1 := by
  obtain ⟨v,hv,closed_v,rfl,rfl⟩ := edge
  induction ws with
  | nil => simp at hv
  | cons w ws ih =>
    rcases List.mem_cons.mp hv with eq|hv
    · subst w
      simp only [labels,closed_v,ite_true,cache_apply,merge]
      split <;> simp_all
    · have old := ih hv
      by_cases h : closed t w=true
      · simp only [labels,h,ite_true,cache_apply,merge]
        rw [old]
        split
        · rfl
        · exact old
      · simpa [labels,h] using old

theorem connected_iff (t : ℕ) (ws : List Window) (x y : ℕ) :
    Connected t ws x y ↔ (labels t ws x).1=(labels t ws y).1 := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact edge_root _ _ _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  · intro eq
    apply Relation.EqvGen.trans _ _ _ (root_path t ws x)
    rw [eq]
    exact .symm _ _ (root_path t ws y)

end D5.S3.Geometry.AngularReadouts.ClosedWindowComponents
