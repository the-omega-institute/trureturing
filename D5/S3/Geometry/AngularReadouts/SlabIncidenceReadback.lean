/- GID: D5/S3/Geometry/AngularReadouts/SlabIncidenceReadback
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabIncidenceReadback
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On any fixed-length unit-slab tape the terminal slots and windows fix the tail. Closed three-frame records with admissible outside slots decode uniquely, and equality windows compare their actual marks. -/
import D5.S3.Geometry.AngularReadouts.SlabIncidenceTile

namespace D5.S3.Geometry.AngularReadouts.SlabIncidenceReadback
open SlabIncidenceTile PlaneGraphTape PlaneGateBlocks IntervalSlotReader PrimitiveGateReduction
open SparsePinnedRay SparseSlotOrientations ProjectiveRayTerminal
open IntervalTape (Window)
set_option autoImplicit false

abbrev Triple := Gate × Gate × Gate
def letters (t : Triple) : List Gate := [t.1,t.2.1,t.2.2]
def supported (t : Triple) := (∃ b, slot t.1=slot (left b)) ∧
  (∃ s, slot t.2.2=slot (right s)) ∧ modNine t.1+modNine t.2.1+modNine t.2.2=0

private theorem split_tiles (ts : List Triple) (h : ∀ t∈ts, supported t)
    (plane : ∀ g∈ts.flatMap letters, planeGate g) : ∃ vs : List Symbol, vs.flatMap word=ts.flatMap letters := by
  induction ts with
  | nil => exact ⟨[],rfl⟩
  | cons t ts ih =>
    obtain ⟨⟨b,hb⟩,⟨s,hs⟩,sum⟩ := h t List.mem_cons_self
    have localPlane : ∀ g∈letters t, planeGate g := fun g hg => plane g (List.mem_append_left _ hg)
    have decoded := decode _ _ _ b s (localPlane _ (by simp [letters])) (localPlane _ (by simp [letters]))
      (localPlane _ (by simp [letters])) hb hs sum
    obtain ⟨vs,hvs⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      (fun g hg => plane g (List.mem_append_right _ hg))
    exact ⟨(b,s)::vs,by simp only [List.flatMap_cons,hvs,←decoded,letters]⟩

private theorem words_inj (vs ws : List Symbol) (h : vs.flatMap word=ws.flatMap word) : vs=ws := by
  induction vs generalizing ws with
  | nil => cases ws with
    | nil => rfl
    | cons b bs => contradiction
  | cons a as ih =>
    cases ws with
    | nil => contradiction
    | cons b bs =>
      change left a.1 :: middle a :: right a.2 :: as.flatMap word =
        left b.1 :: middle b :: right b.2 :: bs.flatMap word at h
      simp only [List.cons.injEq] at h
      exact congrArg₂ List.cons (middle_injective (congrArg slot h.2.1)) (ih _ h.2.2.2)

theorem classify (ts : List Triple) (a b c : Gate) (h : ∀ t∈ts, supported t)
    (ra : modNine a=3) (rb : modNine b=0) (rc : modNine c=3)
    (sa : slot a=slot 21) (sb : slot b=slot 0) (sc : slot c=slot 21)
    (slab : (address 0 (ts.flatMap letters++[a,b,c])).2.2≤1) :
    ∃! vs, tape vs=ts.flatMap letters++[a,b,c] := by
  have out : ∀ g : Gate, modNine g=3 → slot g=slot 21 → g=21 := by decide
  have mid : ∀ g : Gate, modNine g=0 → slot g=slot 0 → g=0 := by decide
  obtain ⟨vs,hvs⟩ := split_tiles ts h (UnitSlabWindowTail.forces_plane _ _ _ _ ra rb rc slab)
  rw [out a ra sa,mid b rb sb,out c rc sc]
  refine ⟨vs,by simp [tape,hvs,suffix],?_⟩
  intro ws hw
  apply words_inj
  rw [hvs]
  exact List.append_cancel_right (show ws.flatMap word++suffix=ts.flatMap letters++suffix from hw)

theorem point_inj (vs ws : List Symbol) (len : vs.length=ws.length)
    (eq : address 0 (tape vs)=address 0 (tape ws)) : vs=ws := by
  have same : (tape vs).length=(tape ws).length := by rw [tape_length,tape_length,len]
  have h := SparseEdgeSlotColoring.read_address (tape vs)
  rw [same,eq,SparseEdgeSlotColoring.read_address] at h
  apply words_inj
  exact List.append_cancel_right (Option.some.inj h).symm

theorem verify_tape (vs : List Symbol) (ws : List Window) :
    verify (∅ : Pins (tape vs).length) ws 0 (address 0 (tape vs))=true ↔ SlotCompletion.tests (tape vs) ws := by
  rw [RectangularRayQueries.gate_witness]
  constructor
  · rintro ⟨gs,len,eq,passes,_⟩
    have x := SparseEdgeSlotColoring.read_address gs
    rw [len,←eq,SparseEdgeSlotColoring.read_address] at x
    rwa [←Option.some.inj x] at passes
  · exact fun h => ⟨tape vs,rfl,rfl,h,by simp⟩

def mark (v : Symbol) (j : Fin 3) : Fin 9 := ![0,bitColor v.1,modeColor v.2] j

theorem prefix_mark (vs : List Symbol) (i : Fin vs.length) (j : Fin 3) :
    pref (tape vs) (3*i.val+j.val)=mark vs[i.val] j := by
  induction vs with
  | nil => exact Fin.elim0 i
  | cons v vs ih =>
    induction i using Fin.cases with
    | zero =>
      change pref (word v ++ tape vs) (3*0+j.val)=mark v j
      simp only [Nat.mul_zero,Nat.zero_add]
      rw [pref_old _ _ (by change j.val≤3; omega)]
      exact (by decide : ∀ (v : Symbol) (j : Fin 3), pref (word v) j.val=mark v j) v j
    | succ i =>
      change pref (word v ++ tape vs) (3*(i.val+1)+j.val)=mark vs[i.val] j
      rw [show 3*(i.val+1)+j.val=(word v).length+(3*i.val+j.val) by change _=3+_; omega,
        pref_new,(marks v).2.2,zero_add,ih]

theorem equality_window (gs : List Gate) (a b : ℕ) (ordered : a≤b) :
    SlotCompletion.tests gs [⟨a,b,0⟩] ↔ pref gs a=pref gs b := by
  rw [←delta_tests gs _ (by simpa using ordered)]
  simpa [Delta,sub_eq_zero,show IntervalRayColoring.obs 0 - 1=(0:Fin 9) by decide] using
    (eq_comm (a:=pref gs b) (b:=pref gs a))

end D5.S3.Geometry.AngularReadouts.SlabIncidenceReadback
