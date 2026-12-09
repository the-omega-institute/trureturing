/- GID: D5/S3/Geometry/AngularReadouts/SlabRookGeometricReadback
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookGeometricReadback
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Any native gate witness in the unit slab whose frame labels survive decodes to an accepted rook tape. The argument uses the actual terminal windows and each actual three-frame return window. -/
import D5.S3.Geometry.AngularReadouts.SlabRookFrameProduct

namespace D5.S3.Geometry.AngularReadouts.SlabRookGeometricReadback
open SlabRookFrameLabels SlabRookFrameProduct SlabRookTapeEquiv SlabRookIncidences SlabIncidenceTile
open SlabRookWindowWiring IntervalSlotReader PrimitiveGateReduction PlaneGraphTape PlaneGateBlocks
open IntervalTape (Window)
set_option autoImplicit false

private theorem return_mem {k : ℕ} (p : Site k) :
    (⟨(pos p 0).val,(pos p 0).val+3,0⟩ : Window) ∈ windows k := by
  obtain ⟨⟨i,j⟩,s,r⟩ := p
  apply List.mem_append_left
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨(i.val,j.val),List.mem_product.mpr
    ⟨List.mem_range.mpr i.isLt,List.mem_range.mpr j.isLt⟩,?_⟩
  apply List.mem_append_left
  refine List.mem_map.mpr ⟨3*s.val+r.val,List.mem_range.mpr (by omega),?_⟩
  have addr : (pos ((i,j),s,r) 0).val=start k i j 0 0+3*(3*s.val+r.val) := by
    rw [pos_val]; unfold start; change _+0=_; ring
  rw [addr]
  rfl

private theorem closed {k : ℕ} (f : Fin (frames k) → Gate)
    (pass : SlotCompletion.tests (List.ofFn f) (windows k)) (p : Site k) :
    modNine (f (pos p 0))+modNine (f (pos p 1))+modNine (f (pos p 2))=0 := by
  let gs := List.ofFn f
  let t := (pos p 0).val
  have atLetter (a : Fin 3) : gs[t+a.val]?=some (f (pos p a)) := by
    have ix : t+a.val=(pos p a).val := by dsimp [t]; rw [pos_val,pos_val]; rfl
    simp [gs,ix]
  have first := end_step gs t _ (atLetter 0)
  have second := end_step gs (t+1) _ (atLetter 1)
  have third := end_step gs (t+2) _ (atLetter 2)
  have eq := (SlabIncidenceReadback.equality_window gs t (t+3) (by omega)).mp
    (List.forall_mem_singleton.mpr (pass _ (return_mem p)))
  change pref gs t=pref gs (t+2+1) at eq
  rw [third,second,first] at eq
  simpa only [add_assoc,eq_comm (a:=pref gs t),add_eq_left] using eq

private theorem decode_tail {k : ℕ} (f : Fin (frames k) → Gate)
    (pass : SlotCompletion.tests (List.ofFn f) (windows k))
    (allowed : ∀ i, nativeLabel i (f i)≠.zero)
    (slab : (address 0 (List.ofFn f)).2.2≤1) :
    (∀ a, f (tailPos k a)=tailGate a) ∧ ∀ (p : Site k) a, planeGate (f (pos p a)) := by
  let n := 18*k*k
  let xs := List.ofFn fun i : Fin n => f (Fin.castAdd 3 i)
  have len : xs.length=n := List.length_ofFn
  have term (a : Fin 3) : tailPos k a=Fin.natAdd n a := Fin.ext (tail_val k a)
  have split : List.ofFn f=xs++[f (tailPos k 0),f (tailPos k 1),f (tailPos k 2)] := by
    change List.ofFn (n:=n+3) f=_
    refine (List.ofFn_add (n:=n) (m:=3) (f:=f)).trans ?_
    simp only [term]
    rfl
  have passes : SlotCompletion.tests (List.ofFn f) (WindowOnlySlabColoring.tail n) :=
    fun w hw => pass w (List.mem_append_right _ hw)
  rw [split,←len,WindowOnlySlabColoring.tail_test] at passes
  have matchSlot (a : Fin 3) : slot (f (tailPos k a))=slot (tailGate a) := by
    have h := allowed (tailPos k a)
    rw [tail_label] at h
    split at h <;> simp_all
  have out : ∀ g : Gate, modNine g=3 → slot g=slot 21 → g=21 := by decide
  have mid : ∀ g : Gate, modNine g=0 → slot g=slot 0 → g=0 := by decide
  refine ⟨?_,?_⟩
  · intro a
    fin_cases a
    · exact out _ passes.1 (matchSlot 0)
    · exact mid _ passes.2.1 (matchSlot 1)
    · exact out _ passes.2.2 (matchSlot 2)
  · rw [split] at slab
    have all := UnitSlabWindowTail.forces_plane xs _ _ _ passes.1 passes.2.1 passes.2.2 slab
    intro p a
    have bound := cell_lt p.1.1.isLt p.1.2.isLt
    have eq : n=18*(k*k) := by dsimp [n]; ring
    have inside : (pos p a).val<n := by rw [pos_val,eq]; unfold start; omega
    apply all
    exact List.mem_ofFn.mpr ⟨⟨_,inside⟩,rfl⟩

theorem geometric_readback {k : ℕ} (f : Fin (frames k) → Gate)
    (pass : SlotCompletion.tests (List.ofFn f) (windows k)) (allowed : ∀ i, nativeLabel i (f i)≠.zero)
    (slab : (address 0 (List.ofFn f)).2.2≤1) :
    ∃ vs, Accepted k vs ∧ List.ofFn f=tape vs := by
  obtain ⟨tail,plane⟩ := decode_tail f pass allowed slab
  have localWord (p : Site k) : ∃ v : Symbol, ∀ a, f (pos p a)=letter v a := by
    obtain ⟨b,hb,_⟩ := (left_support p _).mp (allowed (pos p 0))
    obtain ⟨s,hs⟩ := (right_support p _).mp (allowed (pos p 2))
    have eq := SlabIncidenceTile.decode _ _ _ b s (plane p 0) (plane p 1) (plane p 2) hb hs (closed f pass p)
    change [_,_,_]=[_,_,_] at eq
    simp only [List.cons.injEq] at eq
    refine ⟨(b,s),fun a => ?_⟩
    fin_cases a
    · exact eq.1
    · exact eq.2.1
    · exact eq.2.2.1
  choose v hv using localWord
  let vs := List.ofFn fun t => v ((offset k).symm t)
  have len : vs.length=6*(k*k) := List.length_ofFn
  have atP (p : Site k) : site vs p=v p := by
    unfold site atSite
    rw [←offset_index p,List.getElem?_eq_getElem (show (offset k p).val < vs.length by rw [len]; exact (offset k p).isLt)]
    simp [vs]
  have same (i : Fin (frames k)) : f i=gates vs i := by
    obtain ⟨u,rfl⟩ := (layout k).surjective i
    rcases u with ⟨p,a⟩|a
    · change f (pos p a)=gates vs (pos p a)
      rw [gates_pos vs len,atP,hv]
    · change f (tailPos k a)=gates vs (tailPos k a)
      rw [gates_tail vs len,tail]
  have eq : List.ofFn f=tape vs := (congrArg List.ofFn (funext same)).trans (gates_list vs len)
  exact ⟨vs,⟨len,eq ▸ pass,(supported_iff vs len).mp (fun i => same i ▸ allowed i)⟩,eq⟩

end D5.S3.Geometry.AngularReadouts.SlabRookGeometricReadback
