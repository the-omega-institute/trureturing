/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantProbePackets
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantProbePackets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four half-arc samples of five bits each recover the geometric tag under one tick of circular error per sample. Exactly 81 packets decode to each tag. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantProbePrecision

namespace D5.S3.Geometry.AngularReadouts.KleinOctantProbePackets
open KleinOctantProbePositions KleinOctantSubarcTransport KleinOctantProbePrecision KleinOctantAffineControls
set_option autoImplicit false

abbrev Tick := ZMod 32
abbrev Packet := Fin 4 → Tick
def center (k : Q) : Tick := ((4 * liftTurns k : ℤ) : Tick)
def clean (n : Bool) (t : Tag) : Packet := fun i => center (label n t (probe i))

theorem half_phase (k : Q) : phase (1/2) k = ((4 * liftTurns k : ℤ) : ℝ)/32 := by
  simp only [phase,Int.cast_mul,Int.cast_ofNat]
  ring

def offset : Fin 3 → Tick := ![0,1,-1]
def close (y : Tick) (k : Q) : Bool := decide (∃ j, y=center k+offset j)
def accepts (n : Bool) (p : Packet) (t : Tag) : Bool :=
  decide (∀ i, close (p i) (label n t (probe i))=true)
def decode (n : Bool) (p : Packet) := (List.finRange 6).find? (accepts n p)

private theorem tick_unique (y : Tick) (k l : Q) :
    close y k=true → close y l=true → k=l := by revert y k l; decide +kernel

theorem unique {n : Bool} {p : Packet} {a b : Tag}
    (left : accepts n p a=true) (right : accepts n p b=true) : a=b :=
  fixed.mp (fun i => tick_unique _ _ _ (of_decide_eq_true left i) (of_decide_eq_true right i))

theorem decode_iff (n : Bool) (p : Packet) (t : Tag) : decode n p=some t ↔ accepts n p t=true := by
  refine ⟨List.find?_some,fun ok => ?_⟩
  cases h : decode n p with
  | none => exact False.elim ((List.find?_eq_none.mp h) t (List.mem_finRange t) ok)
  | some a => exact congrArg some (unique (List.find?_some h) ok)

theorem decode_clean (n : Bool) (t : Tag) : decode n (clean n t)=some t := by
  apply (decode_iff ..).mpr
  apply decide_eq_true
  intro i
  apply decide_eq_true
  exact ⟨0,by simp [clean,offset]⟩

/-- Independent tick errors on the four measured edges give distinct packets. -/
def perturb (n : Bool) (t : Tag) (j : Fin 4 → Fin 3) : Packet := fun i => clean n t i + offset (j i)

noncomputable def perturbations (n : Bool) (t : Tag) :
    (Fin 4 → Fin 3) ≃ {p : Packet // decode n p=some t} := by
  classical
  let f : (Fin 4 → Fin 3) → {p : Packet // decode n p=some t} := fun j =>
    ⟨perturb n t j,(decode_iff ..).mpr (decide_eq_true (fun i => decide_eq_true ⟨j i,rfl⟩))⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    funext i
    have h := congrArg (fun p : {p : Packet // decode n p=some t} => p.val i) eq
    have inj : Function.Injective offset := by intro x y; revert x y; decide +kernel
    exact inj (add_left_cancel (show clean n t i+offset (a i)=clean n t i+offset (b i) from h))
  · intro p
    have h := of_decide_eq_true ((decode_iff ..).mp p.property)
    have each (i) : ∃ j, p.val i=clean n t i+offset j := of_decide_eq_true (h i)
    choose j hj using each
    exact ⟨j,Subtype.ext (funext fun i => (hj i).symm)⟩

theorem fiber_size (n : Bool) (t : Tag) : Fintype.card {p : Packet // decode n p=some t}=81 := by
  rw [←Fintype.card_congr (perturbations n t),Fintype.card_fun]
  decide

end D5.S3.Geometry.AngularReadouts.KleinOctantProbePackets
