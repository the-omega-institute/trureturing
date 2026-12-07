/- GID: D5/S3/Geometry/AngularReadouts/FreeSlotUnique
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FreeSlotUnique
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For arbitrary unrestricted slots the two guard windows per triple force a unique ordered completion whenever one exists. -/
import D5.S3.Geometry.AngularReadouts.FreeSlotPermanent

namespace D5.S3.Geometry.AngularReadouts.FreeSlotUnique
open IntervalSlotReader IntervalTape SlotCompletion SlotVisibleFrame
set_option autoImplicit false

private theorem options : ∀ g h : Gate, slot g=slot h →
    modNine h=modNine g ∨ modNine h= -modNine g := by decide

private theorem resolve : ∀ g h : Gate, slot g=slot h → modNine g=modNine h → g=h := by decide

private theorem pair_order : ∀ a b x y : Fin 9, (x=a ∨ x= -a) → (y=b ∨ y= -b) →
    a+b=6 → x+y=6 → a=x ∧ b=y := by decide

private theorem readPair (a b : Gate) : [a,b].foldl accumulate 1=1+(modNine a+modNine b) := by
  change 64*(64*1+modNine a)+modNine b=_
  rw [show (64:Fin 9)=1 by decide]
  simp [add_assoc]

private theorem block_unique (a b c x y z : Gate)
    (ha : slot a=slot x) (hb : slot b=slot y) (hc : slot c=slot z)
    (p : [a,b].foldl accumulate 1=7) (q : [b,c].foldl accumulate 1=1)
    (u : [x,y].foldl accumulate 1=7) (v : [y,z].foldl accumulate 1=1) :
    a=x ∧ b=y ∧ c=z := by
  rw [readPair] at p q u v
  have seven : (7:Fin 9)=1+6 := rfl
  obtain ⟨a',b'⟩ := pair_order _ _ _ _ (options _ _ ha) (options _ _ hb)
    (add_left_cancel (p.trans seven)) (add_left_cancel (u.trans seven))
  rw [← b'] at v
  have c' := add_left_cancel (add_left_cancel (q.trans v.symm) : modNine b+modNine c=modNine b+modNine z)
  exact ⟨resolve _ _ ha a',resolve _ _ hb b',resolve _ _ hc c'⟩

theorem unique (n : ℕ) (gs hs : List Gate) (len : gs.length=3*n)
    (view : gs.map slot=hs.map slot) (g : tests gs (guards n)) (h : tests hs (guards n)) : gs=hs := by
  have lh : hs.length=gs.length := by simpa using congrArg List.length view.symm
  induction n generalizing gs hs with
  | zero => simp_all
  | succ n ih =>
    match gs,hs with
    | a::b::c::gs,x::y::z::hs =>
      simp only [List.map_cons,List.cons.injEq] at view
      obtain ⟨ha,hb,hc,v⟩ := view
      obtain ⟨⟨g1,g2⟩,gt⟩ := (SlotVisibleFrame.local_steps _ _ _ _ _).mp g
      obtain ⟨⟨h1,h2⟩,ht⟩ := (SlotVisibleFrame.local_steps _ _ _ _ _).mp h
      obtain ⟨rfl,rfl,rfl⟩ := block_unique _ _ _ _ _ _ ha hb hc g1 g2 h1 h2
      simp only [List.length_cons] at len lh
      rw [ih gs hs (by omega) v gt ht (by omega)]
    | [],_ | [_],_ | [_,_],_ | _,[] | _,[_] | _,[_,_] => simp_all [Nat.mul_succ]

noncomputable def orderedWords (n : ℕ) (ws : List Window) : Finset (List Gate) := by
  classical
  exact ((Finset.univ : Finset (Fin n → Gate)).image List.ofFn).filter (fun gs => tests gs ws)

/-- For the compiled family the ordered-gate witness sum has no repeated visible records. -/
theorem sum_ordered {R : Type*} [AddCommMonoid R] (n : ℕ) (ws : List Window) (weight : List Slot → R) :
    ∑ ss ∈ UnrestrictedSlotWindows.histories (3*n) (SlotVisibleFrame.compile n ws), weight ss =
      ∑ gs ∈ orderedWords (3*n) (SlotVisibleFrame.compile n ws), weight (gs.map slot) := by
  classical
  unfold UnrestrictedSlotWindows.histories
  rw [Finset.sum_image]
  · rfl
  · intro a ha b hb eq
    obtain ⟨fa,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
    have valid (gs : List Gate) (h : tests gs (SlotVisibleFrame.compile n ws)) : tests gs (guards n) :=
      fun w hw => h w (List.mem_append_left _ hw)
    exact unique n _ _ List.length_ofFn eq (valid _ (Finset.mem_filter.mp ha).2)
      (valid _ (Finset.mem_filter.mp hb).2)

end D5.S3.Geometry.AngularReadouts.FreeSlotUnique
