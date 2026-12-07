/- GID: D5/S3/Geometry/AngularReadouts/SlotWeightFilter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotWeightFilter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zero-valued slot weights remove every off-profile history from the unrestricted visible window sum and preserve one copy of each feasible Boolean record. -/
import D5.S3.Geometry.AngularReadouts.UnrestrictedSlotWindows
import D5.S3.Geometry.AngularReadouts.SlotProfileProjection

namespace D5.S3.Geometry.AngularReadouts.SlotWeightFilter
open IntervalSlotReader IntervalTape IntervalRecordCount SlotCompletion SlotVisibleFrame
open SlotProfileProjection UnrestrictedSlotWindows
set_option autoImplicit false

variable {R : Type*} [CommSemiring R]

def term : List (Slot → R) → List Slot → R
  | [], [] => 1
  | f::fs, s::ss => f s * term fs ss
  | _, _ => 0

def bitTerm : List R → List Bool → R
  | [], [] => 1
  | w::ws, b::bs => (if b then w else 1) * bitTerm ws bs
  | _, _ => 0

def first (w : R) (s : Slot) : R :=
  if s=(0,0) then 1 else if s=(2,5) then w else 0

def companion (s : Slot) : R := if s=(2,5) then 1 else 0

def rows : List R → List (Slot → R)
  | [] => []
  | w::ws => first w :: companion :: companion :: rows ws

theorem rows_length (ws : List R) : (rows ws).length=3*ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => simp [rows,ih,Nat.mul_succ]

private theorem profile_cons (b : Bool) (bs : List Bool) :
    profile (b::bs) = (if b then (2,5) else (0,0)) :: (2,5) :: (2,5) :: profile bs := by
  cases b <;> rfl

theorem on_profile (ws : List R) (bs : List Bool) :
    term (rows ws) (profile bs)=bitTerm ws bs := by
  induction ws generalizing bs with
  | nil => cases bs with
           | nil => rfl
           | cons b bs => rw [profile_cons]; rfl
  | cons w ws ih =>
    cases bs with
    | nil => rfl
    | cons b bs => cases b <;> simp [rows,profile_cons,term,bitTerm,ih,first,companion]

theorem nonzero_profile (ws : List R) (ss : List Slot) (h : term (rows ws) ss≠0) :
    ∃ bs, bs.length=ws.length ∧ ss=profile bs := by
  induction ws generalizing ss with
  | nil => cases ss with
           | nil => exact ⟨[],rfl,rfl⟩
           | cons s ss => exact False.elim (h rfl)
  | cons w ws ih =>
    match ss with
    | a::b::c::tail =>
      change first w a * (companion b * (companion c * term (rows ws) tail))≠0 at h
      have hb : b=(2,5) := by by_contra bad; simp [companion,bad] at h
      have hc : c=(2,5) := by by_contra bad; simp [companion,bad] at h
      subst b; subst c
      have ht : term (rows ws) tail≠0 := fun hz => h (by simp [hz])
      obtain ⟨bs,hl,rfl⟩ := ih _ ht
      by_cases ha : a=(0,0)
      · exact ⟨false::bs,by simp [hl],by simp [profile_cons,ha]⟩
      · have eq : a=(2,5) := by by_contra bad; simp [first,ha,bad] at h
        exact ⟨true::bs,by simp [hl],by simp [profile_cons,eq]⟩
    | [] => exact False.elim (h rfl)
    | [_] => exact False.elim (h (by simp [rows,term]))
    | [_,_] => exact False.elim (h (by simp [rows,term]))

theorem mem_histories (n : ℕ) (ws : List Window) (ss : List Slot) :
    ss ∈ histories n ws ↔ ss.length=n ∧ (completions ss ws).Nonempty := by
  classical
  simp only [histories,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.Nonempty,mem_completions]
  constructor
  · rintro ⟨gs,⟨⟨a,rfl⟩,ok⟩,rfl⟩
    exact ⟨by simp,_,rfl,ok⟩
  · rintro ⟨hl,gs,view,ok⟩
    have lg : gs.length=n := by simpa [← view] using hl
    subst n
    exact ⟨gs,⟨⟨fun i => gs.get (i.cast lg.symm),by subst ss; simp⟩,ok⟩,view⟩

theorem filter_sum (w : List R) (ws : List Window) :
    ∑ ss ∈ histories (3*w.length) (SlotVisibleFrame.compile w.length ws), term (rows w) ss =
      ∑ bs ∈ records w.length ws, bitTerm w bs := by
  classical
  let n := w.length
  let full := histories (3*n) (SlotVisibleFrame.compile n ws)
  let masked := profiles n ws
  have sub : masked ⊆ full := by
    intro ss hm
    change ss ∈ profiles n ws at hm
    rw [profile_image] at hm
    obtain ⟨bs,h,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hl,hw⟩ := (mem_records _ _ _).mp h
    apply (mem_histories _ _ _).mpr
    refine ⟨by rw [profile_length,hl],wire bs,(mem_completions _ _ _).mpr ⟨rfl,?_⟩⟩
    rw [← hl]
    exact (full_tests _ _ _ rfl).mpr ⟨rfl,hw⟩
  have vanish (ss) (hf : ss ∈ full) (hm : ss ∉ masked) : term (rows w) ss=0 := by
    by_contra nz
    obtain ⟨bs,hl,rfl⟩ := nonzero_profile _ _ nz
    obtain ⟨gs,hg⟩ := ((mem_histories _ _ _).mp hf).2
    obtain ⟨view,ok⟩ := (mem_completions _ _ _).mp hg
    apply hm
    rw [show masked=(records n ws).image profile from profile_image n ws]
    exact Finset.mem_image.mpr ⟨bs,(mem_records _ _ _).mpr ⟨hl,
      ((full_tests bs ws gs view).mp (by simpa only [hl] using ok)).2⟩,rfl⟩
  rw [← Finset.sum_subset sub vanish,show masked=(records n ws).image profile from profile_image n ws,
    Finset.sum_image (fun _ _ _ _ h => Function.LeftInverse.injective decode_profile h)]
  simp only [on_profile,n]

end D5.S3.Geometry.AngularReadouts.SlotWeightFilter
