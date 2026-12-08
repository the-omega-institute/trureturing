/- GID: D5/S3/Geometry/AngularReadouts/PrefixWindowCochain
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PrefixWindowCochain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The mod-nine gate tests are exactly the projections of rooted oriented tetrahedral face constraints, with one canonical edge cochain for each accepted gate record. -/
import OmegaMath.Topology.SimplicialCoboundary
import D5.S3.Geometry.AngularReadouts.TwoSlotReturnTape

namespace D5.S3.Geometry.AngularReadouts.PrefixWindowCochain
open Omega.SimplicialCoboundary
open IntervalSlotReader FreeSlotPrefixSum IntervalTape SlotCompletion
set_option autoImplicit false

private def group : Omega.AddCommGroup (Fin 9) :=
  Omega.AddCommGroup.ofOperations 0 (· + ·) (- ·)

private theorem laws : group.Laws :=
  ⟨add_assoc,add_comm,zero_add,neg_add_cancel⟩

variable {n : ℕ}
abbrev Vertex (n : ℕ) := Bool ⊕ Fin (n+1)
private abbrev apex : Vertex n := Sum.inl false
private abbrev base : Vertex n := Sum.inl true
private abbrev site (i : Fin (n+1)) : Vertex n := Sum.inr i

/-- The edge from the apex to site i carries minus its prefix value. The
    reverse edge carries the opposite value. All remaining edges carry zero. -/
def edges (p : Path n) : C1 (Vertex n) (Fin 9)
  | .inl false, .inr i => -p i
  | .inr i, .inl false => p i
  | _, _ => 0

def marking (p : Path n) := d1 group (edges p)
def prefixRead (f : C2 (Vertex n) (Fin 9)) (i : Fin (n+1)) := f apex base (site i)
def sideRead (f : C2 (Vertex n) (Fin 9)) (i j : Fin (n+1)) := f apex (site i) (site j)

private theorem prefix_eq (p : Path n) (i : Fin (n+1)) :
    prefixRead (marking p) i=p i := by
  change 0 + 0 + -(-p i) = p i
  abel

private theorem side_eq (p : Path n) (i j : Fin (n+1)) :
    sideRead (marking p) i j=p j-p i := by
  change 0 + (-p i) + -(-p j) = p j-p i
  abel

/-- Pair i,j uses the ordered cell (apex,base,i,j). Repeated endpoints are
    interpreted by the same cochain identity on ordered tuples. -/
def flatCell (f : C2 (Vertex n) (Fin 9)) (i j : Fin (n+1)) : Prop :=
  f base (site i) (site j)=0 ∧ d2 group f apex base (site i) (site j)=0

theorem canonical_flat (p : Path n) (i j : Fin (n+1)) : flatCell (marking p) i j :=
  ⟨by change (0 : Fin 9) + 0 + -0 = 0; simp, d2_d1 group laws (edges p) ..⟩

theorem flat_difference (f : C2 (Vertex n) (Fin 9)) (i j : Fin (n+1))
    (h : flatCell f i j) : sideRead f i j=prefixRead f j-prefixRead f i := by
  obtain ⟨back,boundary⟩ := h
  change (f base (site i) (site j) + prefixRead f j) +
    -(sideRead f i j + prefixRead f i)=0 at boundary
  rw [back,zero_add,← sub_eq_add_neg,sub_eq_zero] at boundary
  rw [boundary,add_sub_cancel_right]

private def start (w : Window) := cut n w.first
private def stop (w : Window) := cut n (max w.last w.first)

/-- A record asks for one step cell per gate and one cell per window.
    Only the faces meeting those requests impose conditions. -/
def reads (f : C2 (Vertex n) (Fin 9)) (a : Fin n → Gate) (ws : List Window) : Prop :=
  prefixRead f 0=1 ∧
  (∀ i : Fin n, flatCell f i.castSucc i.succ ∧ sideRead f i.castSucc i.succ=modNine (a i)) ∧
  ∀ w ∈ ws, flatCell f (start w) (stop w) ∧
    1+sideRead f (start w) (stop w)=IntervalRayColoring.obs w.color

private theorem advance : ∀ (q s : Fin 9) (g : Gate), accumulate q g=s ↔ s-q=modNine g := by
  decide +kernel

/-- The same global edge assignment serves every step and every window. -/
theorem canonical_reads (a : Fin n → Gate) (ws : List Window) :
    reads (marking (trace a)) a ws ↔ tests (List.ofFn a) ws := by
  obtain ⟨root,steps⟩ := (fixed_path a (trace a)).mpr rfl
  rw [← checked]
  simp only [reads,prefix_eq,root,canonical_flat,true_and,side_eq]
  have moves := fun i => (advance _ _ _).mp (steps i)
  simp only [moves,implies_true,true_and]
  exact forall_congr' fun w => forall_congr' fun _ =>
    by simp [endpoint,start,stop,sub_eq_add_neg,add_assoc]

/-- Arbitrary flat markings give exactly the same prefix path on the
    observed spine, including when two windows meet or cross. -/
theorem recover_prefix (f : C2 (Vertex n) (Fin 9)) (a : Fin n → Gate) (ws : List Window)
    (h : reads f a ws) : prefixRead f = trace a ∧ tests (List.ofFn a) ws := by
  obtain ⟨root,steps,wins⟩ := h
  have path : prefixRead f = trace a := (fixed_path a _).mp ⟨root,fun i =>
    (advance ..).mpr ((flat_difference f _ _ (steps i).1).symm.trans (steps i).2)⟩
  refine ⟨path,(checked ..).mp (fun w hw => ?_)⟩
  obtain ⟨flat,obs⟩ := wins w hw
  rw [flat_difference _ _ _ flat,path] at obs
  simpa [endpoint,start,stop,sub_eq_add_neg,add_assoc] using obs

theorem exists_reads (a : Fin n → Gate) (ws : List Window) :
    (∃ f, reads f a ws) ↔ tests (List.ofFn a) ws :=
  ⟨fun ⟨f,h⟩ => (recover_prefix f a ws h).2,
   fun h => ⟨_,(canonical_reads a ws).mpr h⟩⟩

open scoped Classical in
/-- Visible slot weights are counted on guarded gate records. The canonical
    representative prevents unrestricted face or edge lifts from multiplying
    a record's monomial. -/
theorem guarded_polynomial (m : ℕ) (ws : List Window) :
    FreeSlotPolynomial.unrestricted (3*m) (SlotVisibleFrame.compile m ws) =
      ∑ a : Fin (3*m) → Gate,
        (if reads (marking (trace a)) a (SlotVisibleFrame.compile m ws) then
          ∏ i, MvPolynomial.X (R:=ℚ) (i,FreeSlotPolynomial.name (slot (a i))) else 0) := by
  classical
  rw [FreeSlotPrefixSum.polynomial,transfer]
  apply Finset.sum_congr rfl
  intro a _
  rw [canonical_reads]
  split_ifs <;> simp

/-- Store each accessed pair in step order followed by window order. -/
def requests (n : ℕ) (ws : List Window) : List (Fin (n+1) × Fin (n+1)) :=
  List.ofFn (fun i : Fin n => (i.castSucc,i.succ)) ++ ws.map (fun w => (start w,stop w))

theorem request_count (ws : List Window) : (requests n ws).length=n+ws.length := by
  simp [requests]

/-- Three distinct tetrahedra already share the face (apex,base,3) in the
    single-block construction. This violates the usual two-coface bound. -/
theorem return_branch :
    ((requests 12 (TwoSlotReturnTape.windows 1 [])).toFinset.filter
      (fun ij => ij.1=3 ∨ ij.2=3)) = {(2,3),(3,4),(3,12)} := by decide +kernel

end D5.S3.Geometry.AngularReadouts.PrefixWindowCochain
