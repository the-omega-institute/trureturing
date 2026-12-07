/- GID: D5/S3/Geometry/AngularReadouts/IntervalSlotMessages
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalSlotMessages
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For full binary-payload recovery with rejection on arbitrary gate tapes, separate fixed-length deterministic slot messages require exactly L bits and one flag at positive length. -/
import D5.S3.Geometry.AngularReadouts.IntervalSlotReader

namespace D5.S3.Geometry.AngularReadouts.IntervalSlotMessages
open IntervalSlotReader
set_option autoImplicit false

def firstSlots (gs : List Gate) := gs.map slot
def secondSlots (gs : List Gate) := gs.map (fun g => slot (rotate g))
def result (gs : List Gate) : Option (List Bool) :=
  if IntervalSlotReader.guard gs then some (payload gs) else none

def protocol (u v : List Slot) : Option (List Bool) :=
  if v.all signal then some (u.map signal) else none

theorem protocol_correct (gs : List Gate) :
    protocol (firstSlots gs) (secondSlots gs)=result gs := by
  simp [protocol,firstSlots,secondSlots,result,IntervalSlotReader.guard,payload,Function.comp_def,List.map_map]

variable {A B : Type*}

def Correct (L : ℕ) (f : List Slot → A) (g : List Slot → B) (d : A → B → Option (List Bool)) :=
  ∀ gs : List Gate, gs.length=L → d (f (firstSlots gs)) (g (secondSlots gs)) = result gs

private theorem second_constant (bs : List Bool) : secondSlots (bs.map code) = List.replicate bs.length (2,5) := by
  have h : ∀ b, slot (rotate (code b))=(2,5) := by decide
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change slot (rotate (code b)) :: secondSlots (bs.map code) = _
    rw [h,ih,List.length_cons,List.replicate_succ]

theorem first_capacity [Fintype A] {L : ℕ} {f : List Slot → A} {g : List Slot → B} {d : A → B → Option (List Bool)}
    (ok : Correct L f g d) : 2^L ≤ Fintype.card A := by
  let send (b : Fin L → Bool) := f (firstSlots ((List.ofFn b).map code))
  have recover (b : Fin L → Bool) :
      d (send b) (g (List.replicate L (2,5))) = some (List.ofFn b) := by
    have h := ok ((List.ofFn b).map code) (by simp)
    simpa only [send,second_constant,List.length_ofFn,result,guard_map,ite_true,payload_map] using h
  have inj : Function.Injective send := by
    intro a b eq
    have h := (recover a).symm.trans ((congrArg (fun x => d x (g (List.replicate L (2,5)))) eq).trans (recover b))
    exact List.ofFn_injective (Option.some.inj h)
  simpa using Fintype.card_le_of_injective send inj

theorem second_capacity [Fintype B] {k : ℕ} {f : List Slot → A} {g : List Slot → B} {d : A → B → Option (List Bool)}
    (ok : Correct (k+1) f g d) : 2 ≤ Fintype.card B := by
  classical
  let tail := List.replicate k (0 : Gate)
  have good := ok (21::tail) (by simp [tail])
  have bad := ok (42::tail) (by simp [tail])
  have views : firstSlots (21::tail)=firstSlots (42::tail) := rfl
  have yes : IntervalSlotReader.guard (21::tail)=true := by
    have eq : (true :: List.replicate k false).map code = (21::tail) := by simp [tail,code]
    rw [← eq,guard_map]
  have no : IntervalSlotReader.guard (42::tail)=false := rfl
  have ne : g (secondSlots (21::tail)) ≠ g (secondSlots (42::tail)) := by
    intro eq
    rw [views,eq,bad,result,no] at good
    simp [result,yes] at good
  exact (Fintype.one_lt_card_iff.mpr ⟨_,_,ne⟩)

end D5.S3.Geometry.AngularReadouts.IntervalSlotMessages
