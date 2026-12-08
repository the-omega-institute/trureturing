/- GID: D5/S3/Geometry/AngularReadouts/NativeHeaderProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NativeHeaderProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four native slot indicators and two native windows preserve every visible history and the rational weighted polynomial exactly. -/
import D5.S3.Geometry.AngularReadouts.NativeWindowHeader

namespace D5.S3.Geometry.AngularReadouts.NativeHeaderProjection
open NativeWindowHeader DirectedRayHeader IntervalSlotReader SlotCompletion UnrestrictedSlotWindows
open SlotWeightFilter FreeSlotPolynomial IntervalTape MvPolynomial
set_option autoImplicit false

def visible (g h : Gate) (ss : List Slot) := slot g :: slot h :: slot h :: slot g :: ss

theorem histories_iff (g h : Gate) (sum : modNine g+modNine h=6) (n : ℕ) (ws : List Window) (ss : List Slot) :
    visible g h ss ∈ histories (n+4) (NativeWindowHeader.windows ws) ↔ ss ∈ histories n ws := by
  simp only [mem_histories,Finset.Nonempty,mem_completions,visible,List.length_cons]
  constructor
  · rintro ⟨len,gs,view,ok⟩
    obtain ⟨x,y,z,u,tail,rfl⟩ : ∃ x y z u tail, gs=x::y::z::u::tail := by
      have lg := congrArg List.length view
      cases gs with
      | nil => simp at lg
      | cons x gs =>
        cases gs with
        | nil => simp at lg
        | cons y gs =>
          cases gs with
          | nil => simp at lg
          | cons z gs =>
            cases gs with
            | nil => simp at lg
            | cons u tail => exact ⟨_,_,_,_,_,rfl⟩
    simp only [List.map_cons,List.cons.injEq] at view
    obtain ⟨gx,hy,hz,gu,rest⟩ := view
    have locked := (locks _ _ _ _ _ _ sum gx.symm hy.symm hz.symm gu.symm tail ws).mp ok
    exact ⟨by omega,tail,rest,locked.2.2.2.2⟩
  · rintro ⟨len,gs,view,ok⟩
    have gz := (same_slot_neutral g 0).1
    have hz := (same_slot_neutral h 0).1
    exact ⟨by omega,g::h::transpose h::transpose g::gs,by simp [view,gz,hz],
      (locks _ _ _ _ _ _ sum rfl rfl hz.symm gz.symm gs ws).mpr ⟨rfl,rfl,rfl,rfl,ok⟩⟩

variable {R : Type*} [CommRing R]
def pin (g : Gate) (s : Slot) : R := if s=slot g then 1 else 0

def rows (g h : Gate) (fs : List (Slot → R)) :=
  pin g :: pin h :: pin h :: pin g :: fs

private theorem weight (g h : Gate) (fs : List (Slot → R)) (ss : List Slot) :
    term (rows g h fs) (visible g h ss)=term fs ss := by simp [rows,visible,pin,term]

private theorem support (g h : Gate) (fs : List (Slot → R)) (ss : List Slot)
    (nz : term (rows g h fs) ss ≠ 0) : ∃ tail, ss=visible g h tail := by
  cases ss with
  | nil => simp [rows,term] at nz
  | cons a ss =>
    cases ss with
    | nil => simp [rows,term] at nz
    | cons b ss =>
      cases ss with
      | nil => simp [rows,term] at nz
      | cons c ss =>
        cases ss with
        | nil => simp [rows,term] at nz
        | cons e ss =>
          refine ⟨ss,?_⟩
          by_cases ha : a=slot g <;> by_cases hb : b=slot h <;> by_cases hc : c=slot h <;> by_cases he : e=slot g
          all_goals simp_all [rows,term,pin,visible]

variable [Algebra ℚ R]

/-- Includes arbitrary rational polynomial substitutions on all payload
    slots. The four additional rows use only zero and one. -/
theorem projection (g h : Gate) (sum : modNine g+modNine h=6) (fs : List (Slot → R)) (ws : List Window) :
    aeval (substitute (rows g h fs)) (unrestricted (rows g h fs).length (NativeWindowHeader.windows ws)) =
      aeval (substitute fs) (unrestricted fs.length ws) := by
  classical
  rw [evaluate,evaluate]
  let old := histories fs.length ws
  let new := histories (fs.length+4) (NativeWindowHeader.windows ws)
  have mem (ss : List Slot) : visible g h ss ∈ new ↔ ss ∈ old := histories_iff g h sum fs.length ws ss
  have inside : old.image (visible g h) ⊆ new := by
    rintro _ hl
    obtain ⟨ss,hs,rfl⟩ := Finset.mem_image.mp hl
    exact (mem ss).mpr hs
  change (∑ ss ∈ new, term (rows g h fs) ss) = ∑ ss ∈ old, term fs ss
  rw [← Finset.sum_subset inside (by
    intro ss good out
    by_contra nonzero
    obtain ⟨ts,rfl⟩ := support g h fs ss nonzero
    exact out (Finset.mem_image.mpr ⟨ts,(mem ts).mp good,rfl⟩))]
  have inj : Function.Injective (visible g h) := fun _ _ eq => by simpa [visible] using eq
  rw [Finset.sum_image inj.injOn]
  simp only [weight]

end D5.S3.Geometry.AngularReadouts.NativeHeaderProjection
