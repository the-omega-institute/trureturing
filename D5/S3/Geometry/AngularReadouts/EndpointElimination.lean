/- GID: D5/S3/Geometry/AngularReadouts/EndpointElimination
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/EndpointElimination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Elimination of endpoint differences modulo nine produces a normalized labeling and a short primitive ray for every positive unrestricted window instance. -/
import D5.S3.Geometry.AngularReadouts.SparseWindowWitness

namespace D5.S3.Geometry.AngularReadouts.EndpointElimination
open IntervalTape IntervalRayColoring IntervalSlotReader SlotCompletion SparseWindowWitness
set_option autoImplicit false

structure Equation where
  src : ℕ
  dst : ℕ
  diff : Fin 9
  deriving Repr

private abbrev Labels := ℕ → Fin 9
private def holds (p : Labels) (e : Equation) := p e.dst-p e.src=e.diff
private def models (p : Labels) (es : List Equation) := ∀ e ∈ es, holds p e

private def rep (e : Equation) (k : ℕ) := if k=e.dst then e.src else k
private def shift (e : Equation) (k : ℕ) : Fin 9 := if k=e.dst then e.diff else 0
private def restore (e : Equation) (p : Labels) : Labels := fun k => p (rep e k)+shift e k

private def contract (e f : Equation) : Equation :=
  ⟨rep e f.src,rep e f.dst,f.diff-shift e f.dst+shift e f.src⟩

/-- A nonloop replaces one endpoint everywhere in the remaining equations. -/
def solve (es : List Equation) : Option (ℕ → Fin 9) :=
  match es with
  | [] => some (fun _ => 0)
  | e::rest =>
    if e.src=e.dst then
      if e.diff=0 then solve rest else none
    else (solve (rest.map (contract e))).map (restore e)
termination_by es.length

private theorem restored (e f : Equation) (p : Labels) :
    holds (restore e p) f ↔ holds p (contract e f) := by
  unfold holds restore contract
  dsimp
  abel_nf
  constructor <;> intro h <;> linear_combination (norm := abel) h

private theorem pivot (e : Equation) (p : Labels) (h : e.src≠e.dst) : holds (restore e p) e := by
  simp [holds,restore,rep,shift,h]

private theorem fixed (e : Equation) (p : Labels) (h : holds p e) : restore e p=p := by
  funext k
  by_cases equal : k=e.dst
  · subst k; simp [restore,rep,shift]; unfold holds at h; rw [← h]; abel
  · simp [restore,rep,shift,equal]

private theorem contract_models (e : Equation) (es : List Equation) (p : Labels) :
    models p (es.map (contract e)) ↔ models (restore e p) es := by
  simp [models,restored]

private theorem specification (es : List Equation) :
    (∀ p, solve es=some p → models p es) ∧ ((∃ p, models p es) → (solve es).isSome=true) := by
  induction es using solve.induct with
  | case1 => simp [solve,models]
  | case2 e rest loop zero ih =>
    have ok (p : Labels) : holds p e := by simp [holds,loop,zero]
    simpa [solve,loop,zero,models,ok] using ih
  | case3 e rest loop neq =>
    have bad (p : Labels) : ¬holds p e := by simp [holds,loop,Ne.symm neq]
    simp [solve,loop,neq,models,bad]
  | case4 e rest nonloop ih =>
    simp only [List.map_subtype,List.unattach_attach] at ih
    have unfoldSolve : solve (e::rest)=(solve (rest.map (contract e))).map (restore e) := by
      rw [solve]; simp [nonloop]
    constructor
    · intro p solved
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp (unfoldSolve ▸ solved)
      have tail := (contract_models ..).mp (ih.1 _ hq)
      simpa [models,pivot e q nonloop] using tail
    · rintro ⟨p,hp⟩
      have he := hp e (by simp)
      have tail : models p rest := fun f hf => hp f (by simp [hf])
      have contracted := (contract_models e rest p).mpr (by rwa [fixed e p he])
      simpa [unfoldSolve] using ih.2 ⟨p,contracted⟩

private def equations (ws : List Window) : List Equation :=
  ws.map fun w => ⟨w.first,w.last,obs w.color-1⟩

/-- Translate the arbitrary origin of the solved endpoint component to sentinel one. -/
private def findFitRay (n : ℕ) (ws : List Window) (c : Fin 3) : Option BlueprintRayAddress.Ray :=
  (solve (equations ws)).map fun p =>
    let root := p 0
    witness n ws c (fun j => 1+p j-root)

private theorem sound_fit (n : ℕ) (ws : List Window) (c : Fin 3) (fit : ∀ w ∈ ws, Fits n w)
    (r : BlueprintRayAddress.Ray) (h : findFitRay n ws c=some r) :
    (BlueprintRayAddress.mass r).size≤bitBound n ws.length ∧ BinaryDepthWindows.verify (3*n) r c ws=true := by
  obtain ⟨p,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  have solution := (specification _).1 p ok
  refine ⟨bits _ _ _ _ fit,accepted _ _ _ _ fit (by abel) ?_⟩
  intro w hw
  have eq := solution ⟨w.first,w.last,obs w.color-1⟩ (List.mem_map.mpr ⟨w,hw,rfl⟩)
  change p w.last-p w.first=obs w.color-1 at eq
  rw [← eq]; abel

private theorem complete_fit (n : ℕ) (ws : List Window) (c : Fin 3) (fit : ∀ w ∈ ws, Fits n w) :
    (findFitRay n ws c).isSome=true ↔ ∃ gs : List Gate, gs.length=n ∧ tests gs ws := by
  rw [UnrestrictedSlotWindows.feasible_iff n ws fit]
  simp only [findFitRay,Option.isSome_map]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
    have ok := (specification _).1 p hp
    refine ⟨fun j => 1+p j-p 0,by abel,?_⟩
    intro w hw
    have eq := ok ⟨w.first,w.last,obs w.color-1⟩ (List.mem_map.mpr ⟨w,hw,rfl⟩)
    change p w.last-p w.first=obs w.color-1 at eq
    change (1+p w.last-p 0)-(1+p w.first-p 0)=_
    rw [← eq]; abel
  · rintro ⟨p,_,hp⟩
    apply (specification _).2
    refine ⟨p,?_⟩
    rintro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    exact hp w hw

private def clip (n : ℕ) (w : Window) : Window :=
  ⟨(FreeSlotPrefixSum.cut n w.first).val,(FreeSlotPrefixSum.cut n (max w.last w.first)).val,w.color⟩

private theorem fit_clipped (n : ℕ) (ws : List Window) : ∀ w ∈ ws.map (clip n), Fits n w := by
  rintro _ hw
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hw
  simp [Fits,clip,FreeSlotPrefixSum.cut]

private theorem same_tests (n : ℕ) (ws : List Window) (gs : List Gate) (len : gs.length=n) :
    tests gs (ws.map (clip n)) ↔ tests gs ws := by
  subst n
  let a := gs.get
  have base : List.ofFn a=gs := List.ofFn_get _
  have same (w : Window) : FreeSlotPrefixSum.endpoint (FreeSlotPrefixSum.trace a) (clip gs.length w) ↔
      FreeSlotPrefixSum.endpoint (FreeSlotPrefixSum.trace a) w := by
    simp [FreeSlotPrefixSum.endpoint,clip,FreeSlotPrefixSum.cut]
  rw [← base] at ⊢
  rw [List.length_ofFn,← FreeSlotPrefixSum.checked,← FreeSlotPrefixSum.checked]
  simp only [List.forall_mem_map,same]

def findRay (n : ℕ) (ws : List Window) (c : Fin 3) := findFitRay n (ws.map (clip n)) c

theorem sound (n : ℕ) (ws : List Window) (c : Fin 3) (r : BlueprintRayAddress.Ray)
    (h : findRay n ws c=some r) :
    (BlueprintRayAddress.mass r).size≤bitBound n ws.length ∧ BinaryDepthWindows.verify (3*n) r c ws=true := by
  obtain ⟨bound,valid⟩ := sound_fit n _ c (fit_clipped n ws) r h
  refine ⟨by simpa using bound,?_⟩
  obtain ⟨ds,ks,read,parsed,ok⟩ := (BinaryDepthWindows.verify_iff ..).mp valid
  have count := ((ProjectiveRayTerminal.primitive_iff ..).mp read).1
  rw [SortedRayRecords.parse_inverse ds ks parsed,SortedRayRecords.word_size] at count
  have len : (IntervalBlueprintSlots.gates c ks).length=n := by rw [IntervalBlueprintSlots.gates_length]; omega
  exact (BinaryDepthWindows.verify_iff ..).mpr ⟨ds,ks,read,parsed,(same_tests n ws _ len).mp ok⟩

theorem complete (n : ℕ) (ws : List Window) (c : Fin 3) :
    (findRay n ws c).isSome=true ↔ ∃ gs : List Gate, gs.length=n ∧ tests gs ws := by
  rw [findRay,complete_fit _ _ _ (fit_clipped n ws)]
  exact exists_congr fun gs => and_congr_right fun len => same_tests n ws gs len

end D5.S3.Geometry.AngularReadouts.EndpointElimination
