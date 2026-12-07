/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Arithmetic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Arithmetic
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Optimum21.noColoring35; instance=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Arithmetic.arithmetic_exclusion
   digest: Integer interval propagation for the order-21 triangular and window inequalities. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder21.Profile21
import Mathlib.Data.Vector.Basic

set_option autoImplicit false

namespace IntervalOrder21

private structure Bounds where
  lo : Int
  hi : Int
  deriving DecidableEq, Inhabited

private structure Box where
  z : List.Vector Bounds 22
  b : List.Vector (List Nat) 22

private def lo (s : Box) (i : Idx) := (s.z.get i).lo
private def hi (s : Box) (i : Idx) := (s.z.get i).hi
private def widths (s : Box) (i : Idx) := s.b.get i

private def Contains (s : Box) (z : Idx → Int) (b : Idx → Nat) : Prop :=
  ∀ i : Idx, lo s i ≤ z i ∧ z i ≤ hi s i ∧ b i ∈ widths s i

private def restrictZ (s : Box) (i : Idx) (l h : Int) : Box :=
  { s with z := s.z.set i ⟨max (lo s i) l, min (hi s i) h⟩ }

private lemma restrictZ_sound {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (i : Idx) (l h : Int) (hl : l ≤ z i) (hh : z i ≤ h) :
    Contains (restrictZ s i l h) z b := by
  intro j
  by_cases e : i = j
  · subst j
    simpa [lo, hi, widths, restrictZ, max_le_iff, le_min_iff] using
      ⟨⟨(hs i).1, hl⟩, ⟨(hs i).2.1, hh⟩, (hs i).2.2⟩
  · simpa [lo, hi, widths, restrictZ, List.Vector.get_set_of_ne e] using hs j

private def restrictB (s : Box) (i : Idx) (bs : List Nat) : Box :=
  { s with b := s.b.set i bs }

private lemma restrictB_sound {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (i : Idx) (bs : List Nat) (hb : b i ∈ bs) :
    Contains (restrictB s i bs) z b := by
  intro j
  by_cases e : i = j
  · subst j
    simpa [lo, hi, widths, restrictB] using ⟨(hs i).1, (hs i).2.1, hb⟩
  · simpa [lo, hi, widths, restrictB, List.Vector.get_set_of_ne e] using hs j

private def lower (s : Box) (i : Idx) (l : Int) := restrictZ s i l (hi s i)
private def upper (s : Box) (i : Idx) (h : Int) := restrictZ s i (lo s i) h

private lemma lower_sound {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (i : Idx) (l : Int) (hl : l ≤ z i) :
    Contains (lower s i l) z b :=
  restrictZ_sound hs i l _ hl (hs i).2.1

private lemma upper_sound {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (i : Idx) (h : Int) (hh : z i ≤ h) :
    Contains (upper s i h) z b :=
  restrictZ_sound hs i _ h (hs i).1 hh

private def concavity (s : Box) (x : Idx) : Box :=
  let l := left x 1
  let r := right x 1
  let a := upper s x ((hi s l + hi s r + 2) / 2)
  let a := lower a l (2 * lo s x - hi s r - 2)
  lower a r (2 * lo s x - hi s l - 2)

private lemma concavity_sound {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (p : Profile z b) (x : Idx) (hx : x ∈ interior) :
    Contains (concavity s x) z b := by
  have hc := p.concave x hx
  have h₀ := hs x
  have h₁ := hs (left x 1)
  have h₂ := hs (right x 1)
  unfold concavity
  apply lower_sound (lower_sound (upper_sound hs _ _ (by omega)) _ _ (by omega))
  omega

private def triangularFixed (s : Box) (x : Idx) (w : Nat) : Box :=
  let l := left x (step w)
  let r := right x (step w)
  let d := demand w
  let a := lower s x ((d + lo s l + lo s r + 1) / 2)
  let a := upper a l (2 * hi s x - lo s r - d)
  upper a r (2 * hi s x - lo s l - d)

private lemma triangularFixed_sound {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (p : Profile z b) (x : Idx) (hx : x ∈ interior)
    (w : Nat) (hw : b x = w) : Contains (triangularFixed s x w) z b := by
  have hc := p.triangular x hx
  rw [hw] at hc
  have h₀ := hs x
  have h₁ := hs (left x (step w))
  have h₂ := hs (right x (step w))
  unfold triangularFixed
  apply upper_sound (upper_sound (lower_sound hs _ _ (by omega)) _ _ (by omega))
  omega

private def admissible (s : Box) (x : Idx) (w : Nat) : Bool :=
  decide (demand w ≤ 2 * hi s x - lo s (left x (step w)) - lo s (right x (step w))) &&
  (widths s (left x 1)).any (fun v => decide (w ≤ v + 1 ∧ v ≤ w + 1)) &&
  (widths s (right x 1)).any (fun v => decide (w ≤ v + 1 ∧ v ≤ w + 1))

private lemma admissible_sound {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (p : Profile z b) (x : Idx) (hx : x ∈ interior) :
    admissible s x (b x) = true := by
  have hc := p.triangular x hx
  have ha := p.adjacent x hx
  have h₀ := hs x
  have h₁ := hs (left x (step (b x)))
  have h₂ := hs (right x (step (b x)))
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  exact ⟨⟨by omega, ⟨b (left x 1), (hs _).2.2, by simpa using ⟨ha.1, ha.2.1⟩⟩⟩,
    ⟨b (right x 1), (hs _).2.2, by simpa using ⟨ha.2.2.1, ha.2.2.2⟩⟩⟩

private def requiredLo (s : Box) (x : Idx) (w : Nat) : Int :=
  (demand w + lo s (left x (step w)) + lo s (right x (step w)) + 1) / 2

private lemma foldMin_le {α : Type} (xs : List α) (f : α → Int) (d : Int)
    (x : α) (hx : x ∈ xs) : xs.foldr (fun v a => min (f v) a) d ≤ f x := by
  induction xs with
  | nil => simp at hx
  | cons v vs ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

private def triangular (s : Box) (x : Idx) : Box :=
  let bs := (widths s x).filter (admissible s x)
  let a := restrictB s x bs
  let a := lower a x (bs.foldr (fun w l => min (requiredLo s x w) l) (hi s x + 1))
  match bs with
  | [w] => triangularFixed a x w
  | _ => a

private lemma triangular_sound {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (p : Profile z b) (x : Idx) (hx : x ∈ interior) :
    Contains (triangular s x) z b := by
  let bs := (widths s x).filter (admissible s x)
  have hb : b x ∈ bs := List.mem_filter.mpr ⟨(hs x).2.2, admissible_sound hs p x hx⟩
  have hreq : requiredLo s x (b x) ≤ z x := by
    have hc := p.triangular x hx
    have h₁ := hs (left x (step (b x)))
    have h₂ := hs (right x (step (b x)))
    unfold requiredLo
    omega
  have ha := lower_sound (restrictB_sound hs x bs hb) x _
    ((foldMin_le bs (requiredLo s x) (hi s x + 1) (b x) hb).trans hreq)
  unfold triangular
  dsimp only
  split
  · rename_i w he
    have hw : b x = w := by
      change b x ∈ (widths s x).filter (admissible s x) at hb
      simpa [he] using hb
    exact triangularFixed_sound ha p x hx w hw
  · exact ha

private def widthLo (s : Box) (x : Idx) : Nat := (widths s x).foldr min 22
private def widthHi (s : Box) (x : Idx) : Nat := (widths s x).foldr max 0

private lemma widthLo_le {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (x : Idx) : widthLo s x ≤ b x := by
  unfold widthLo
  have hb := (hs x).2.2
  generalize widths s x = xs at hb ⊢
  induction xs with
  | nil => simp at hb
  | cons v vs ih =>
    rcases List.mem_cons.mp hb with h | h
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

private lemma le_widthHi {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (x : Idx) : b x ≤ widthHi s x := by
  unfold widthHi
  have hb := (hs x).2.2
  generalize widths s x = xs at hb ⊢
  induction xs with
  | nil => simp at hb
  | cons v vs ih =>
    rcases List.mem_cons.mp hb with h | h
    · rw [h]; exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private def window (s : Box) (x y : Idx) : Box :=
  if x.val ≤ y.val ∧ y.val - x.val < widthLo s x + widthLo s y then
    let d := (2 * ((y.val - x.val : Nat) + 1) : Int) -
      (min 20 (y.val - x.val + widthHi s x + widthHi s y - 1) : Nat)
    let l := left x 1
    let r := right y 1
    let a := lower s x (d + lo s l + lo s r - hi s y)
    let a := lower a y (d + lo s l + lo s r - hi s x)
    let a := upper a l (hi s x + hi s y - lo s r - d)
    upper a r (hi s x + hi s y - lo s l - d)
  else s

private lemma window_sound {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (p : Profile z b) (x y : Idx) (hx : x ∈ interior)
    (hy : y ∈ interior) : Contains (window s x y) z b := by
  unfold window
  split
  · rename_i h
    have h₁ := widthLo_le hs x
    have h₂ := widthLo_le hs y
    have h₃ := le_widthHi hs x
    have h₄ := le_widthHi hs y
    have hb : y.val - x.val < b x + b y := by omega
    have hc := p.window x hx y hy h.1 hb
    have hcap : min 20 (y.val - x.val + b x + b y - 1) ≤
        min 20 (y.val - x.val + widthHi s x + widthHi s y - 1) := by omega
    have hz₁ := hs x
    have hz₂ := hs y
    have hz₃ := hs (left x 1)
    have hz₄ := hs (right y 1)
    apply upper_sound (upper_sound (lower_sound (lower_sound hs _ _ (by omega)) _ _ (by omega)) _ _ (by omega))
    omega
  · exact hs


private lemma fold_sound {α : Type} {z : Idx → Int} {b : Idx → Nat}
    (f : Box → α → Box) (xs : List α) (s : Box) (hs : Contains s z b)
    (hf : ∀ a ∈ xs, ∀ t, Contains t z b → Contains (f t a) z b) :
    Contains (xs.foldl f s) z b := by
  induction xs generalizing s with
  | nil => exact hs
  | cons a as ih =>
    exact ih (f s a) (hf a (by simp) s hs) (fun v hv => hf v (by simp [hv]))

private def initial (H : Int) : Box where
  z := List.Vector.ofFn fun x =>
    let i := x.val
    if i = 0 then ⟨0,0⟩ else if i = 1 then ⟨2,2⟩ else
    if i = 20 then ⟨45-H,45-H⟩ else if i = 21 then ⟨42-H,42-H⟩ else
    ⟨(comparison i + 3 * (i : Int) * (42-H) + 62) / 63,
      2 * (i : Int) - (i : Int) * ((i : Int)-1) + 35 * ((i : Int)-1)⟩
  b := List.Vector.ofFn fun x => List.range (min x.val (21-x.val) + 1)

private lemma initial_sound {H : Int} {z : Idx → Int} {b : Idx → Nat}
    (h : InitialBounds H z b) : Contains (initial H) z b := by
  intro x
  have hx := h x
  simp only [lo, hi, widths, initial, List.Vector.get_ofFn, List.mem_range]
  refine ⟨?_, ?_, by omega⟩
  all_goals
    by_cases h0 : x.val = 0 <;> by_cases h1 : x.val = 1 <;>
      by_cases h20 : x.val = 20 <;> by_cases h21 : x.val = 21 <;>
      simp_all


private def order (reverse : Bool) : List Idx :=
  if reverse then interior.reverse else interior

private lemma mem_order {reverse : Bool} {x : Idx} (hx : x ∈ order reverse) :
    x ∈ interior := by
  cases reverse <;> simpa [order] using hx

private def windowCuts : List Idx := [3,4,7,8]

private def sweep (reverse : Bool) (s : Box) : Box :=
  let s := (order reverse).foldl concavity s
  let s := (order reverse).foldl triangular s
  windowCuts.foldl (fun s x => window s x (right x 10)) s

private lemma sweep_sound {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (p : Profile z b) (reverse : Bool) :
    Contains (sweep reverse s) z b := by
  unfold sweep
  apply fold_sound
  · apply fold_sound
    · exact fold_sound concavity (order reverse) s hs
        (fun x hx _ ht => concavity_sound ht p x (mem_order hx))
    · exact fun x hx _ ht => triangular_sound ht p x (mem_order hx)
  · intro x hx t ht
    have h : ∀ x ∈ windowCuts, x ∈ interior ∧ right x 10 ∈ interior := by decide
    exact window_sound ht p x (right x 10) (h x hx).1 (h x hx).2

private def initialRestricted (H : Int) (x a b : Nat) : Box :=
  restrictB (initial H) (atIndex x) (List.range' a (b+1-a))

private lemma initialRestricted_sound {H : Int} {z : Idx → Int} {b : Idx → Nat}
    (h : InitialBounds H z b) (x a c : Nat) (ha : a ≤ b (atIndex x))
    (hc : b (atIndex x) ≤ c) :
    Contains (initialRestricted H x a c) z b :=
  restrictB_sound (initial_sound h) _ _ (List.mem_range'_1.mpr ⟨ha, by omega⟩)

private lemma contradiction_at {s : Box} {z : Idx → Int} {b : Idx → Nat}
    (hs : Contains s z b) (x : Idx) (h : hi s x < lo s x) : False := by
  have h₁ := (hs x).1
  have h₂ := (hs x).2.1
  omega


/- Each checkpoint is the literal output of one alternating sweep.
   Equality is checked by kernel reduction on list-backed vectors. -/

private def box0_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨4,70⟩,⟨4,101⟩,⟨4,130⟩,⟨5,157⟩,⟨5,182⟩,⟨4,205⟩,⟨4,226⟩,⟨3,245⟩,⟨2,262⟩,⟨3,277⟩,⟨2,290⟩,⟨2,301⟩,⟨1,310⟩,⟨0,317⟩,⟨-1,322⟩,⟨-2,325⟩,⟨-3,326⟩,⟨-5,-5⟩,⟨-8,-8⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box0_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,70⟩,⟨4,4⟩,⟨4,130⟩,⟨5,157⟩,⟨5,182⟩,⟨4,4⟩,⟨4,226⟩,⟨3,245⟩,⟨2,3⟩,⟨3,277⟩,⟨2,290⟩,⟨2,301⟩,⟨1,310⟩,⟨0,0⟩,⟨-1,322⟩,⟨0,325⟩,⟨-3,-3⟩,⟨-5,-5⟩,⟨-8,-8⟩], by decide⟩,
    ⟨[[0],[1],[2],[1,2,3],[4],[3,4,5],[2,3,4,5,6],[1,2,3,4,5,6,7],[8],[7,8,9],[6,7,8,9,10],[5,6,7,8,9,10],[4,5,6,7,8,9],[3,4,5,6,7,8],[2,3,4,5,6,7],[1,2,3,4,5,6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
private def box0_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨3,2⟩,⟨4,3⟩,⟨5,4⟩,⟨5,4⟩,⟨57,56⟩,⟨107,-12⟩,⟨200,35⟩,⟨169,4⟩,⟨61,60⟩,⟨116,115⟩,⟨4,3⟩,⟨128,127⟩,⟨251,250⟩,⟨222,221⟩,⟨152,151⟩,⟨1,0⟩,⟨200,81⟩,⟨207,42⟩,⟨-2,-167⟩,⟨-5,-5⟩,⟨-8,-8⟩], by decide⟩,
    ⟨[[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1],[0]], by decide⟩⟩
-- Terminal 0 at 1 bounds 3,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase0 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 50 0 0 0) z b) : False := by
  have h0 : Contains box0_0 z b := (show initialRestricted 50 0 0 0 = box0_0 by rfl) ▸ hs
  have h1 : Contains box0_1 z b :=
    (show sweep false box0_0 = box0_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box0_2 z b :=
    (show sweep true box0_1 = box0_2 by rfl) ▸ sweep_sound h1 p true
  exact contradiction_at h2 1 (by decide)

private def box1_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨4,70⟩,⟨4,101⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨4,205⟩,⟨3,226⟩,⟨2,245⟩,⟨2,262⟩,⟨2,277⟩,⟨2,290⟩,⟨1,301⟩,⟨0,310⟩,⟨-1,317⟩,⟨-1,322⟩,⟨-3,325⟩,⟨-4,326⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box1_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,70⟩,⟨4,4⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨4,4⟩,⟨3,226⟩,⟨2,245⟩,⟨3,262⟩,⟨3,277⟩,⟨2,290⟩,⟨1,301⟩,⟨0,310⟩,⟨0,317⟩,⟨-1,322⟩,⟨-3,325⟩,⟨-4,-4⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[1,2,3],[4],[3,4,5],[2,3,4,5,6],[1,2,3,4,5,6,7],[1,2,8],[0,1,2,3,7,8,9],[0,1,2,3,4,6,7,8,9,10],[0,1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4],[0,1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box1_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨5,56⟩,⟨5,5⟩,⟨4,81⟩,⟨4,4⟩,⟨5,125⟩,⟨4,107⟩,⟨3,260⟩,⟨3,206⟩,⟨3,284⟩,⟨1,155⟩,⟨0,289⟩,⟨0,0⟩,⟨-1,239⟩,⟨-3,160⟩,⟨-4,-4⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[0,1,2,3,7,8],[0,1,2,3,4,6,7],[0,1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4],[0,1,2,3],[1,2],[1],[0]], by decide⟩⟩
private def box1_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨5,5⟩,⟨5,5⟩,⟨4,-1⟩,⟨9,4⟩,⟨5,56⟩,⟨5,5⟩,⟨5,157⟩,⟨4,4⟩,⟨3,181⟩,⟨1,1⟩,⟨1,78⟩,⟨0,0⟩,⟨-1,81⟩,⟨2,-3⟩,⟨-3,-8⟩,⟨-5,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[7,8],[6,7],[5,6],[4,5],[3,4,5,6],[2,4,5,6,7],[1,2,3,4,5,6],[2],[1,2,3],[],[],[],[0]], by decide⟩⟩
-- Terminal 1 at 7 bounds 4,-1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase1 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 51 12 0 5) z b) : False := by
  have h0 : Contains box1_0 z b := (show initialRestricted 51 12 0 5 = box1_0 by rfl) ▸ hs
  have h1 : Contains box1_1 z b :=
    (show sweep false box1_0 = box1_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box1_2 z b :=
    (show sweep true box1_1 = box1_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box1_3 z b :=
    (show sweep false box1_2 = box1_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 7 (by decide)

private def box2_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨4,70⟩,⟨4,101⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨4,205⟩,⟨3,226⟩,⟨2,245⟩,⟨2,262⟩,⟨2,277⟩,⟨2,290⟩,⟨1,301⟩,⟨0,310⟩,⟨-1,317⟩,⟨-1,322⟩,⟨-3,325⟩,⟨-4,326⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[6],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box2_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,70⟩,⟨4,4⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨4,4⟩,⟨3,226⟩,⟨2,245⟩,⟨4,262⟩,⟨4,277⟩,⟨3,290⟩,⟨1,301⟩,⟨0,310⟩,⟨0,317⟩,⟨-1,322⟩,⟨-3,325⟩,⟨-4,-4⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[1,2,3],[4],[3,4,5],[2,3,4,5,6],[1,2,3,4,5,6,7],[1,2,8],[0,1,2,3,7,8,9],[0,1,2,3,4,6,7,8,9,10],[5,6,7],[6],[5,6,7],[4,5,6,7],[3,4,5,6],[2,3,4,5],[1,2,3,4],[0,1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box2_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨5,56⟩,⟨5,5⟩,⟨4,81⟩,⟨4,4⟩,⟨3,125⟩,⟨4,107⟩,⟨4,260⟩,⟨4,206⟩,⟨3,284⟩,⟨1,155⟩,⟨0,289⟩,⟨0,0⟩,⟨-1,239⟩,⟨-3,160⟩,⟨-4,-4⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[3,7,8,9],[4,6,7,8],[5,6,7],[6],[5,6,7],[4,5,6,7],[3,4,5,6],[2,3,4,5],[1,2,3,4],[0,1,2,3],[1,2],[1],[0]], by decide⟩⟩
private def box2_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨5,5⟩,⟨5,5⟩,⟨4,3⟩,⟨5,4⟩,⟨3,56⟩,⟨4,5⟩,⟨4,157⟩,⟨4,4⟩,⟨3,181⟩,⟨1,3⟩,⟨0,0⟩,⟨0,0⟩,⟨-1,-1⟩,⟨-2,-3⟩,⟨-4,-5⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[7,8,9],[6,7,8],[5,6,7],[6],[5,6,7],[4,5,6,7],[3,4,5,6],[2,5],[1,2,3,4],[3],[2],[1],[0]], by decide⟩⟩
-- Terminal 2 at 7 bounds 4,3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase2 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 51 12 6 6) z b) : False := by
  have h0 : Contains box2_0 z b := (show initialRestricted 51 12 6 6 = box2_0 by rfl) ▸ hs
  have h1 : Contains box2_1 z b :=
    (show sweep false box2_0 = box2_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box2_2 z b :=
    (show sweep true box2_1 = box2_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box2_3 z b :=
    (show sweep false box2_2 = box2_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 7 (by decide)

private def box3_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨4,70⟩,⟨4,101⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨4,205⟩,⟨3,226⟩,⟨2,245⟩,⟨2,262⟩,⟨2,277⟩,⟨2,290⟩,⟨1,301⟩,⟨0,310⟩,⟨-1,317⟩,⟨-1,322⟩,⟨-3,325⟩,⟨-4,326⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[7, 8],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box3_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,70⟩,⟨4,4⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨4,4⟩,⟨3,226⟩,⟨2,245⟩,⟨3,262⟩,⟨3,277⟩,⟨2,290⟩,⟨1,301⟩,⟨0,310⟩,⟨0,317⟩,⟨-1,322⟩,⟨-3,325⟩,⟨-4,-4⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[1,2,3],[4],[3,4,5],[2,3,4,5,6],[1,2,3,4,5,6,7],[1,2,8],[0,1,2,3,7,8,9],[0,1,2,3,4,6,7,8,9,10],[6,7,8,9],[7,8],[6,7,8],[5,6,7],[4,5,6],[3,4,5],[2,3,4],[1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box3_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨4,56⟩,⟨5,5⟩,⟨4,81⟩,⟨4,4⟩,⟨3,125⟩,⟨2,107⟩,⟨3,260⟩,⟨3,206⟩,⟨2,284⟩,⟨1,155⟩,⟨0,289⟩,⟨0,0⟩,⟨-1,239⟩,⟨-3,160⟩,⟨-4,-4⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[7,8,9],[6,7,8,9,10],[6,7,8,9],[7,8],[6,7,8],[5,6,7],[4,5,6],[3,4,5],[2,3,4],[1,2,3],[1,2],[1],[0]], by decide⟩⟩
private def box3_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨4,5⟩,⟨5,5⟩,⟨5,3⟩,⟨6,4⟩,⟨3,56⟩,⟨2,5⟩,⟨3,4⟩,⟨3,4⟩,⟨2,167⟩,⟨1,3⟩,⟨0,78⟩,⟨0,0⟩,⟨-1,-1⟩,⟨-1,-3⟩,⟨-4,-6⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[7,8,9],[6,7,8,9,10],[6,7,8,9],[7,8],[6,7,8],[5,6,7],[4,5,6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
-- Terminal 3 at 7 bounds 5,3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase3 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 51 12 7 8) z b) : False := by
  have h0 : Contains box3_0 z b := (show initialRestricted 51 12 7 8 = box3_0 by rfl) ▸ hs
  have h1 : Contains box3_1 z b :=
    (show sweep false box3_0 = box3_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box3_2 z b :=
    (show sweep true box3_1 = box3_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box3_3 z b :=
    (show sweep false box3_2 = box3_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 7 (by decide)

private def box4_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨4,70⟩,⟨4,101⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨4,205⟩,⟨3,226⟩,⟨2,245⟩,⟨2,262⟩,⟨2,277⟩,⟨2,290⟩,⟨1,301⟩,⟨0,310⟩,⟨-1,317⟩,⟨-1,322⟩,⟨-3,325⟩,⟨-4,326⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[9],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box4_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,70⟩,⟨4,4⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨4,4⟩,⟨3,226⟩,⟨2,245⟩,⟨2,262⟩,⟨2,277⟩,⟨2,290⟩,⟨2,301⟩,⟨0,299⟩,⟨-1,317⟩,⟨-1,322⟩,⟨-3,325⟩,⟨-4,-4⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[1,2,3],[4],[3,4,5],[2,3,4,5,6],[1,2,3,4,5,6,7],[1,2,8],[0,1,2,3,7,8,9],[0,1,2,3,4,6,7,8,9,10],[8,9,10],[9],[8],[7],[6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
private def box4_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨4,7⟩,⟨4,5⟩,⟨5,80⟩,⟨4,4⟩,⟨3,125⟩,⟨2,9⟩,⟨2,260⟩,⟨2,206⟩,⟨3,3⟩,⟨2,2⟩,⟨0,0⟩,⟨-1,0⟩,⟨-1,-1⟩,⟨-1,74⟩,⟨-4,-4⟩,⟨-6,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[7,8,9],[7,8,9,10],[8,9,10],[9],[8],[7],[6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
private def box4_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,3⟩,⟨5,4⟩,⟨4,5⟩,⟨4,-1⟩,⟨10,-4⟩,⟨18,4⟩,⟨4,7⟩,⟨2,5⟩,⟨2,108⟩,⟨2,4⟩,⟨3,3⟩,⟨3,2⟩,⟨1,0⟩,⟨1,0⟩,⟨4,-1⟩,⟨8,-6⟩,⟨-3,-17⟩,⟨-5,-6⟩,⟨-9,-9⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[7,8,9],[8,9,10],[8,9,10],[9],[8],[7],[],[],[],[],[],[],[0]], by decide⟩⟩
-- Terminal 4 at 3 bounds 4,3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase4 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 51 12 9 9) z b) : False := by
  have h0 : Contains box4_0 z b := (show initialRestricted 51 12 9 9 = box4_0 by rfl) ▸ hs
  have h1 : Contains box4_1 z b :=
    (show sweep false box4_0 = box4_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box4_2 z b :=
    (show sweep true box4_1 = box4_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box4_3 z b :=
    (show sweep false box4_2 = box4_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 3 (by decide)

private def box5_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨4,70⟩,⟨4,101⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨3,205⟩,⟨3,226⟩,⟨2,245⟩,⟨1,262⟩,⟨2,277⟩,⟨1,290⟩,⟨1,301⟩,⟨0,310⟩,⟨-2,317⟩,⟨-2,322⟩,⟨-3,325⟩,⟨-5,326⟩,⟨-7,-7⟩,⟨-10,-10⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box5_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,70⟩,⟨4,4⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨3,4⟩,⟨3,226⟩,⟨2,245⟩,⟨3,262⟩,⟨3,277⟩,⟨1,290⟩,⟨1,301⟩,⟨0,310⟩,⟨-1,317⟩,⟨-2,322⟩,⟨-3,325⟩,⟨-5,-5⟩,⟨-7,-7⟩,⟨-10,-10⟩], by decide⟩,
    ⟨[[0],[1],[2],[1,2,3],[4],[3,4,5],[2,3,4,5,6],[1,2,3,4,5,6,7],[1,2,3,8],[0,1,2,3,4,7,8,9],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4],[0,1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box5_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨4,56⟩,⟨5,5⟩,⟨4,81⟩,⟨4,4⟩,⟨3,125⟩,⟨3,244⟩,⟨3,260⟩,⟨3,274⟩,⟨1,2⟩,⟨1,290⟩,⟨0,289⟩,⟨-1,275⟩,⟨-2,-2⟩,⟨-3,159⟩,⟨-5,-5⟩,⟨-7,-7⟩,⟨-10,-10⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[3,4,5],[2,3,6],[1,2,7],[1,8],[0,1,2,3,4,7,8,9],[0,1,2,3,4,5,6,7,8,9],[1,2,3,4,5,6,7,8],[2,3,4,6,7],[3,7,8],[1,2,3,4,5,6,7],[2,3,4,5,6],[3,4,5],[4],[1,2,3],[2],[1],[0]], by decide⟩⟩
private def box5_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,3⟩,⟨5,4⟩,⟨4,5⟩,⟨5,5⟩,⟨4,5⟩,⟨4,4⟩,⟨3,125⟩,⟨3,193⟩,⟨3,215⟩,⟨3,119⟩,⟨2,2⟩,⟨2,1⟩,⟨0,-1⟩,⟨-1,105⟩,⟨-2,-2⟩,⟨-3,-3⟩,⟨-5,-5⟩,⟨-7,-7⟩,⟨-10,-10⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[3,4,5],[2,3,6],[1,2,7],[1,8],[0,1,2,7,8,9],[0,1,2,3,6,7,8,9],[1,2,3,4,5,6,7,8],[2,3,4,6,7],[8],[7],[6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
-- Terminal 5 at 3 bounds 4,3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase5 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 52 12 0 7) z b) : False := by
  have h0 : Contains box5_0 z b := (show initialRestricted 52 12 0 7 = box5_0 by rfl) ▸ hs
  have h1 : Contains box5_1 z b :=
    (show sweep false box5_0 = box5_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box5_2 z b :=
    (show sweep true box5_1 = box5_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box5_3 z b :=
    (show sweep false box5_2 = box5_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 3 (by decide)

private def box6_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨4,70⟩,⟨4,101⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨3,205⟩,⟨3,226⟩,⟨2,245⟩,⟨1,262⟩,⟨2,277⟩,⟨1,290⟩,⟨1,301⟩,⟨0,310⟩,⟨-2,317⟩,⟨-2,322⟩,⟨-3,325⟩,⟨-5,326⟩,⟨-7,-7⟩,⟨-10,-10⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box6_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,70⟩,⟨4,4⟩,⟨4,130⟩,⟨4,157⟩,⟨4,182⟩,⟨3,4⟩,⟨3,226⟩,⟨2,245⟩,⟨1,262⟩,⟨2,277⟩,⟨1,290⟩,⟨1,301⟩,⟨0,310⟩,⟨-2,317⟩,⟨-2,322⟩,⟨-3,325⟩,⟨-5,-5⟩,⟨-7,-7⟩,⟨-10,-10⟩], by decide⟩,
    ⟨[[0],[1],[2],[1,2,3],[4],[3,4,5],[2,3,4,5,6],[1,2,3,4,5,6,7],[1,2,3,8],[0,1,2,3,4,7,8,9],[0,1,2,3,4,5,6,7,8,9,10],[7,8,9,10],[8,9],[7,8],[6,7],[5,6],[4,5],[3,4],[2,3],[1,2],[1],[0]], by decide⟩⟩
private def box6_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨4,56⟩,⟨4,5⟩,⟨5,81⟩,⟨3,4⟩,⟨3,125⟩,⟨2,107⟩,⟨1,260⟩,⟨2,206⟩,⟨1,2⟩,⟨1,155⟩,⟨0,289⟩,⟨-2,0⟩,⟨-2,-2⟩,⟨-3,73⟩,⟨-5,-5⟩,⟨-7,-7⟩,⟨-10,-10⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[7,8,9],[6,7,8,9,10],[7,8,9,10],[8,9],[7,8],[6,7],[5,6],[4,5],[4],[2,3],[2],[1],[0]], by decide⟩⟩
private def box6_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨4,5⟩,⟨4,4⟩,⟨5,4⟩,⟨5,4⟩,⟨3,56⟩,⟨2,5⟩,⟨1,157⟩,⟨2,4⟩,⟨1,2⟩,⟨1,3⟩,⟨0,1⟩,⟨-2,0⟩,⟨-2,-2⟩,⟨-2,-3⟩,⟨-5,-6⟩,⟨-7,-7⟩,⟨-10,-10⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[7,8,9],[6,7,8,9,10],[7,8,9,10],[8,9],[7,8],[6,7],[5,6],[4,5],[4],[3],[2],[1],[0]], by decide⟩⟩
-- Terminal 6 at 7 bounds 5,4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase6 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 52 12 8 9) z b) : False := by
  have h0 : Contains box6_0 z b := (show initialRestricted 52 12 8 9 = box6_0 by rfl) ▸ hs
  have h1 : Contains box6_1 z b :=
    (show sweep false box6_0 = box6_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box6_2 z b :=
    (show sweep true box6_1 = box6_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box6_3 z b :=
    (show sweep false box6_2 = box6_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 7 (by decide)

private def box7_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨4,70⟩,⟨4,101⟩,⟨3,130⟩,⟨4,157⟩,⟨4,182⟩,⟨3,205⟩,⟨3,226⟩,⟨1,245⟩,⟨1,262⟩,⟨1,277⟩,⟨0,290⟩,⟨0,301⟩,⟨-1,310⟩,⟨-2,317⟩,⟨-3,322⟩,⟨-4,325⟩,⟨-6,326⟩,⟨-8,-8⟩,⟨-11,-11⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box7_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,70⟩,⟨4,4⟩,⟨3,130⟩,⟨4,157⟩,⟨4,182⟩,⟨3,205⟩,⟨3,226⟩,⟨3,245⟩,⟨2,262⟩,⟨1,277⟩,⟨0,290⟩,⟨0,301⟩,⟨-1,310⟩,⟨-2,317⟩,⟨-3,322⟩,⟨-4,325⟩,⟨-6,-6⟩,⟨-8,-8⟩,⟨-11,-11⟩], by decide⟩,
    ⟨[[0],[1],[2],[1,2,3],[1,4],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4],[0,1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box7_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨4,81⟩,⟨4,5⟩,⟨4,181⟩,⟨3,4⟩,⟨4,225⟩,⟨3,244⟩,⟨2,260⟩,⟨1,274⟩,⟨0,1⟩,⟨0,290⟩,⟨-1,289⟩,⟨-2,275⟩,⟨-3,-3⟩,⟨-4,159⟩,⟨-6,-6⟩,⟨-8,-8⟩,⟨-11,-11⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8],[0,1,2,3,6,7,8,9],[0,1,2,7,8,9],[1,8],[1,2,3,4,5,6,7],[2,3,4,5,6],[3,4,5],[4],[1,2,3],[2],[1],[0]], by decide⟩⟩
private def box7_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,2⟩,⟨6,4⟩,⟨4,5⟩,⟨4,5⟩,⟨4,5⟩,⟨3,4⟩,⟨4,125⟩,⟨4,193⟩,⟨2,216⟩,⟨1,118⟩,⟨1,1⟩,⟨2,0⟩,⟨0,-2⟩,⟨-2,105⟩,⟨-3,-3⟩,⟨-4,-4⟩,⟨-6,-6⟩,⟨-8,-8⟩,⟨-11,-11⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[3,4,5],[2,4,5,6],[1,2,3,4,5,6,7],[7,8],[6,7],[5,6,7,8],[6,7,8,9],[7,8,9],[8],[7],[6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
-- Terminal 7 at 3 bounds 4,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase7 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 53 9 0 7) z b) : False := by
  have h0 : Contains box7_0 z b := (show initialRestricted 53 9 0 7 = box7_0 by rfl) ▸ hs
  have h1 : Contains box7_1 z b :=
    (show sweep false box7_0 = box7_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box7_2 z b :=
    (show sweep true box7_1 = box7_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box7_3 z b :=
    (show sweep false box7_2 = box7_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 3 (by decide)

private def box8_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨4,70⟩,⟨4,101⟩,⟨3,130⟩,⟨4,157⟩,⟨4,182⟩,⟨3,205⟩,⟨3,226⟩,⟨1,245⟩,⟨1,262⟩,⟨1,277⟩,⟨0,290⟩,⟨0,301⟩,⟨-1,310⟩,⟨-2,317⟩,⟨-3,322⟩,⟨-4,325⟩,⟨-6,326⟩,⟨-8,-8⟩,⟨-11,-11⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box8_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,70⟩,⟨4,4⟩,⟨3,130⟩,⟨4,157⟩,⟨4,182⟩,⟨3,205⟩,⟨3,226⟩,⟨1,245⟩,⟨1,262⟩,⟨1,277⟩,⟨0,290⟩,⟨0,301⟩,⟨-1,310⟩,⟨-2,317⟩,⟨-3,322⟩,⟨-4,325⟩,⟨-6,-6⟩,⟨-8,-8⟩,⟨-11,-11⟩], by decide⟩,
    ⟨[[0],[1],[2],[1,2,3],[1,4],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[7,8],[8,9],[7,8,9,10],[6,7,8,9,10],[5,6,7,8,9],[4,5,6,7,8],[3,4,5,6,7],[2,3,4,5,6],[1,2,3,4,5],[0,1,2,3,4],[0,1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box8_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,4⟩,⟨4,4⟩,⟨3,5⟩,⟨4,5⟩,⟨4,181⟩,⟨3,4⟩,⟨3,225⟩,⟨1,244⟩,⟨1,260⟩,⟨1,274⟩,⟨1,1⟩,⟨0,0⟩,⟨-1,289⟩,⟨-2,275⟩,⟨-3,-3⟩,⟨-4,159⟩,⟨-6,-6⟩,⟨-8,-8⟩,⟨-11,-11⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[4,5],[5,6],[6,7],[7,8],[8,9],[7,8,9,10],[6,7,8,9,10],[7,8,9],[8],[3,4,5,6,7],[2,3,4,5,6],[3,4,5],[4],[1,2,3],[2],[1],[0]], by decide⟩⟩
private def box8_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,3⟩,⟨5,4⟩,⟨3,5⟩,⟨4,5⟩,⟨4,4⟩,⟨3,4⟩,⟨3,125⟩,⟨1,193⟩,⟨1,142⟩,⟨1,118⟩,⟨1,1⟩,⟨1,0⟩,⟨-1,-2⟩,⟨-2,68⟩,⟨-3,-3⟩,⟨-4,-4⟩,⟨-6,-6⟩,⟨-8,-8⟩,⟨-11,-11⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[4,5],[5,6],[6,7],[7,8],[8,9],[7,8,9,10],[6,7,8,9,10],[7,8,9],[8],[7],[6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
-- Terminal 8 at 3 bounds 4,3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase8 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 53 9 8 9) z b) : False := by
  have h0 : Contains box8_0 z b := (show initialRestricted 53 9 8 9 = box8_0 by rfl) ▸ hs
  have h1 : Contains box8_1 z b :=
    (show sweep false box8_0 = box8_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box8_2 z b :=
    (show sweep true box8_1 = box8_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box8_3 z b :=
    (show sweep false box8_2 = box8_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 3 (by decide)

private def box9_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨3,70⟩,⟨4,101⟩,⟨3,130⟩,⟨3,157⟩,⟨3,182⟩,⟨3,205⟩,⟨2,226⟩,⟨1,245⟩,⟨0,262⟩,⟨0,277⟩,⟨0,290⟩,⟨-1,301⟩,⟨-2,310⟩,⟨-3,317⟩,⟨-4,322⟩,⟨-5,325⟩,⟨-7,326⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box9_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨3,70⟩,⟨4,101⟩,⟨3,130⟩,⟨3,157⟩,⟨3,182⟩,⟨3,205⟩,⟨3,226⟩,⟨2,245⟩,⟨2,262⟩,⟨2,277⟩,⟨0,290⟩,⟨-1,301⟩,⟨-1,310⟩,⟨-2,317⟩,⟨-4,322⟩,⟨-5,325⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[1,2],[0,1,2,3],[0,1,2,3,4],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4],[0,1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box9_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨3,2⟩,⟨4,-1⟩,⟨8,3⟩,⟨4,100⟩,⟨4,4⟩,⟨4,156⟩,⟨3,3⟩,⟨4,204⟩,⟨4,225⟩,⟨4,244⟩,⟨3,260⟩,⟨2,274⟩,⟨5,0⟩,⟨-1,-6⟩,⟨-1,289⟩,⟨-2,275⟩,⟨-4,-4⟩,⟨-5,158⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[],[],[],[1,2,3],[2],[1,2,3,4,5,6],[2,3,4,5,6,7],[3,4,5,6],[4,5],[5,6],[6,7],[7,8],[8],[1,2,3,4,5,6,7],[2,3,4,5,6],[3,4,5],[4],[1,2,3],[2],[1],[0]], by decide⟩⟩
-- Terminal 9 at 1 bounds 3,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase9 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 54 9 0 5) z b) : False := by
  have h0 : Contains box9_0 z b := (show initialRestricted 54 9 0 5 = box9_0 by rfl) ▸ hs
  have h1 : Contains box9_1 z b :=
    (show sweep false box9_0 = box9_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box9_2 z b :=
    (show sweep true box9_1 = box9_2 by rfl) ▸ sweep_sound h1 p true
  exact contradiction_at h2 1 (by decide)

private def box10_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨3,70⟩,⟨4,101⟩,⟨3,130⟩,⟨3,157⟩,⟨3,182⟩,⟨3,205⟩,⟨2,226⟩,⟨1,245⟩,⟨0,262⟩,⟨0,277⟩,⟨0,290⟩,⟨-1,301⟩,⟨-2,310⟩,⟨-3,317⟩,⟨-4,322⟩,⟨-5,325⟩,⟨-7,326⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[6],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box10_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨3,70⟩,⟨4,101⟩,⟨3,130⟩,⟨3,157⟩,⟨3,182⟩,⟨4,205⟩,⟨4,226⟩,⟨3,245⟩,⟨2,262⟩,⟨0,277⟩,⟨0,290⟩,⟨-1,301⟩,⟨-1,310⟩,⟨-2,317⟩,⟨-4,322⟩,⟨-5,325⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[1,2],[0,1,2,3],[0,1,2,3,4],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[5,6,7],[6],[5,6,7],[4,5,6,7,8],[3,4,5,6,7,8,9],[2,3,4,5,6,7,8],[1,2,3,4,5,6,7],[0,1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4],[0,1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box10_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨3,52⟩,⟨4,100⟩,⟨4,4⟩,⟨3,156⟩,⟨3,181⟩,⟨4,204⟩,⟨4,225⟩,⟨3,244⟩,⟨2,260⟩,⟨0,274⟩,⟨0,0⟩,⟨-1,290⟩,⟨-1,289⟩,⟨-2,275⟩,⟨-4,-4⟩,⟨-5,158⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[1,2],[0,1,2,3],[1,2,3,4],[2,5],[3,4,5,6],[4,5,6,7],[5,6,7],[6],[5,6,7],[6,7,8],[7,8,9],[8],[1,2,3,4,5,6,7],[2,3,4,5,6],[3,4,5],[4],[1,2,3],[2],[1],[0]], by decide⟩⟩
private def box10_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨3,52⟩,⟨4,29⟩,⟨4,4⟩,⟨3,93⟩,⟨3,149⟩,⟨4,188⟩,⟨4,217⟩,⟨3,239⟩,⟨2,215⟩,⟨0,129⟩,⟨0,0⟩,⟨-1,145⟩,⟨-1,-1⟩,⟨-2,104⟩,⟨-4,-4⟩,⟨-5,-5⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[1,2],[0,1,2,3],[1,2,3,4],[2,5],[3,4,5,6],[4,5,6,7],[5,6,7],[6],[5,6,7],[6,7,8],[7,8,9],[8],[7],[6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
private def box10_4 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,2⟩,⟨4,3⟩,⟨4,4⟩,⟨4,4⟩,⟨3,3⟩,⟨3,5⟩,⟨4,172⟩,⟨4,4⟩,⟨3,196⟩,⟨2,3⟩,⟨0,108⟩,⟨1,0⟩,⟨-1,-2⟩,⟨-1,-1⟩,⟨-2,-2⟩,⟨-4,-4⟩,⟨-5,-5⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[1,2,3,4],[2,5],[3,4,5,6],[4,5,6,7],[5,6,7],[6],[5,6,7],[6,7,8],[7,8,9],[8],[7],[6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
-- Terminal 10 at 2 bounds 3,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase10 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 54 9 6 6) z b) : False := by
  have h0 : Contains box10_0 z b := (show initialRestricted 54 9 6 6 = box10_0 by rfl) ▸ hs
  have h1 : Contains box10_1 z b :=
    (show sweep false box10_0 = box10_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box10_2 z b :=
    (show sweep true box10_1 = box10_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box10_3 z b :=
    (show sweep false box10_2 = box10_3 by rfl) ▸ sweep_sound h2 p false
  have h4 : Contains box10_4 z b :=
    (show sweep true box10_3 = box10_4 by rfl) ▸ sweep_sound h3 p true
  exact contradiction_at h4 2 (by decide)

private def box11_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨3,70⟩,⟨4,101⟩,⟨3,130⟩,⟨3,157⟩,⟨3,182⟩,⟨3,205⟩,⟨2,226⟩,⟨1,245⟩,⟨0,262⟩,⟨0,277⟩,⟨0,290⟩,⟨-1,301⟩,⟨-2,310⟩,⟨-3,317⟩,⟨-4,322⟩,⟨-5,325⟩,⟨-7,326⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[7, 8],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box11_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨3,70⟩,⟨4,101⟩,⟨3,130⟩,⟨3,157⟩,⟨3,182⟩,⟨3,205⟩,⟨3,226⟩,⟨2,245⟩,⟨0,262⟩,⟨0,277⟩,⟨0,290⟩,⟨-1,301⟩,⟨-1,310⟩,⟨-3,317⟩,⟨-4,322⟩,⟨-5,325⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[1,2],[0,1,2,3],[0,1,2,3,4],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[6,7,8],[7,8],[6,7,8,9],[5,6,7,8,9,10],[4,5,6,7,8,9],[3,4,5,6,7,8],[2,3,4,5,6,7],[1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4],[0,1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box11_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,52⟩,⟨4,4⟩,⟨4,4⟩,⟨3,101⟩,⟨3,181⟩,⟨3,196⟩,⟨3,225⟩,⟨2,3⟩,⟨0,260⟩,⟨0,274⟩,⟨0,0⟩,⟨-1,47⟩,⟨-1,289⟩,⟨-3,275⟩,⟨-4,-4⟩,⟨-5,158⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[4,5,6],[5,6,7],[6,7,8],[7,8],[6,7,8,9],[6,7,8,9,10],[7,8,9],[8],[2,3,4,5,6,7],[2,3,4,5,6],[3,4,5],[4],[1,2,3],[2],[1],[0]], by decide⟩⟩
private def box11_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,2⟩,⟨6,4⟩,⟨4,4⟩,⟨3,5⟩,⟨3,99⟩,⟨3,4⟩,⟨3,95⟩,⟨2,3⟩,⟨0,139⟩,⟨1,70⟩,⟨0,0⟩,⟨1,-1⟩,⟨-1,-3⟩,⟨-3,80⟩,⟨-4,-4⟩,⟨-5,-5⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[4,5,6],[5,6,7],[6,7,8],[7,8],[8,9],[7,8,9,10],[7,8,9],[8],[7],[6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
-- Terminal 11 at 3 bounds 4,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase11 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 54 9 7 8) z b) : False := by
  have h0 : Contains box11_0 z b := (show initialRestricted 54 9 7 8 = box11_0 by rfl) ▸ hs
  have h1 : Contains box11_1 z b :=
    (show sweep false box11_0 = box11_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box11_2 z b :=
    (show sweep true box11_1 = box11_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box11_3 z b :=
    (show sweep false box11_2 = box11_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 3 (by decide)

private def box12_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨3,70⟩,⟨4,101⟩,⟨3,130⟩,⟨3,157⟩,⟨3,182⟩,⟨3,205⟩,⟨2,226⟩,⟨1,245⟩,⟨0,262⟩,⟨0,277⟩,⟨0,290⟩,⟨-1,301⟩,⟨-2,310⟩,⟨-3,317⟩,⟨-4,322⟩,⟨-5,325⟩,⟨-7,326⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box12_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨3,70⟩,⟨4,101⟩,⟨3,130⟩,⟨3,157⟩,⟨3,182⟩,⟨3,205⟩,⟨2,226⟩,⟨1,245⟩,⟨0,262⟩,⟨0,277⟩,⟨0,290⟩,⟨-1,301⟩,⟨-2,310⟩,⟨-3,317⟩,⟨-4,322⟩,⟨-5,325⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[1,2],[0,1,2,3],[0,1,2,3,4],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[8],[9],[8,9,10],[7,8,9,10],[6,7,8,9],[5,6,7,8],[4,5,6,7],[3,4,5,6],[2,3,4,5],[1,2,3,4],[0,1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box12_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨4,52⟩,⟨4,4⟩,⟨3,4⟩,⟨3,101⟩,⟨4,181⟩,⟨3,196⟩,⟨2,225⟩,⟨1,3⟩,⟨0,260⟩,⟨0,274⟩,⟨0,0⟩,⟨-1,47⟩,⟨-2,289⟩,⟨-3,275⟩,⟨-4,-4⟩,⟨-5,158⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[8,9,10],[7,8,9,10],[7,8,9],[8],[4,5,6,7],[3,4,5,6],[3,4,5],[4],[1,2,3],[2],[1],[0]], by decide⟩⟩
private def box12_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,2⟩,⟨5,3⟩,⟨6,4⟩,⟨3,4⟩,⟨3,5⟩,⟨4,4⟩,⟨4,4⟩,⟨2,95⟩,⟨1,3⟩,⟨0,7⟩,⟨1,4⟩,⟨1,0⟩,⟨1,-1⟩,⟨-2,-4⟩,⟨-3,0⟩,⟨-4,-4⟩,⟨-5,-5⟩,⟨-7,-7⟩,⟨-9,-9⟩,⟨-12,-12⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[8,9,10],[7,8,9,10],[7,8,9],[8],[7],[6],[5],[4],[3],[2],[1],[0]], by decide⟩⟩
-- Terminal 12 at 2 bounds 3,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase12 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 54 9 9 9) z b) : False := by
  have h0 : Contains box12_0 z b := (show initialRestricted 54 9 9 9 = box12_0 by rfl) ▸ hs
  have h1 : Contains box12_1 z b :=
    (show sweep false box12_0 = box12_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box12_2 z b :=
    (show sweep true box12_1 = box12_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box12_3 z b :=
    (show sweep false box12_2 = box12_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 2 (by decide)

private def box13_0 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,37⟩,⟨3,70⟩,⟨3,101⟩,⟨3,130⟩,⟨3,157⟩,⟨3,182⟩,⟨2,205⟩,⟨2,226⟩,⟨0,245⟩,⟨0,262⟩,⟨0,277⟩,⟨-1,290⟩,⟨-1,301⟩,⟨-2,310⟩,⟨-4,317⟩,⟨-5,322⟩,⟨-6,325⟩,⟨-8,326⟩,⟨-10,-10⟩,⟨-13,-13⟩], by decide⟩,
    ⟨[[0],[0, 1],[0, 1, 2],[0, 1, 2, 3],[0, 1, 2, 3, 4],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],[0, 1, 2, 3, 4, 5, 6, 7, 8],[0, 1, 2, 3, 4, 5, 6, 7],[0, 1, 2, 3, 4, 5, 6],[0, 1, 2, 3, 4, 5],[0, 1, 2, 3, 4],[0, 1, 2, 3],[0, 1, 2],[0, 1],[0]], by decide⟩⟩
private def box13_1 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨3,70⟩,⟨3,101⟩,⟨3,130⟩,⟨3,157⟩,⟨3,182⟩,⟨2,205⟩,⟨2,226⟩,⟨0,245⟩,⟨0,262⟩,⟨0,277⟩,⟨-1,290⟩,⟨-1,301⟩,⟨-2,310⟩,⟨-4,317⟩,⟨-5,322⟩,⟨-6,325⟩,⟨-8,-8⟩,⟨-10,-10⟩,⟨-13,-13⟩], by decide⟩,
    ⟨[[0],[1],[1,2],[0,1,2,3],[0,1,2,3,4],[0,1,2,3,4,5],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6],[0,1,2,3,4,5],[0,1,2,3,4],[0,1,2,3],[0,1,2],[1],[0]], by decide⟩⟩
private def box13_2 : Box :=
  ⟨⟨[⟨0,0⟩,⟨2,2⟩,⟨3,3⟩,⟨5,52⟩,⟨3,4⟩,⟨3,3⟩,⟨3,101⟩,⟨3,181⟩,⟨2,196⟩,⟨2,225⟩,⟨0,1⟩,⟨0,260⟩,⟨0,274⟩,⟨-1,-1⟩,⟨-1,46⟩,⟨-2,289⟩,⟨-4,275⟩,⟨-5,-5⟩,⟨-6,158⟩,⟨-8,-8⟩,⟨-10,-10⟩,⟨-13,-13⟩], by decide⟩,
    ⟨[[0],[1],[2],[3],[4],[5],[1,2,3,4,5,6],[2,3,4,5,6,7],[3,4,5,6,7,8],[4,5,6,7,8,9],[5,6,7,8,9,10],[6,7,8,9,10],[7,8,9],[8],[1,2,3,4,5,6,7],[2,3,4,5,6],[3,4,5],[4],[1,2,3],[2],[1],[0]], by decide⟩⟩
private def box13_3 : Box :=
  ⟨⟨[⟨0,0⟩,⟨3,2⟩,⟨4,-57⟩,⟨65,-185⟩,⟨254,4⟩,⟨4,3⟩,⟨94,93⟩,⟨146,145⟩,⟨187,186⟩,⟨95,94⟩,⟨2,1⟩,⟨139,138⟩,⟨70,69⟩,⟨60,-1⟩,⟨236,-14⟩,⟨162,-88⟩,⟨80,79⟩,⟨-4,-5⟩,⟨-5,-6⟩,⟨-7,-8⟩,⟨-9,-10⟩,⟨-13,-13⟩], by decide⟩,
    ⟨[[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0]], by decide⟩⟩
-- Terminal 13 at 1 bounds 3,2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem closeCase13 {z : Idx → Int} {b : Idx → Nat} (p : Profile z b)
    (hs : Contains (initialRestricted 55 0 0 0) z b) : False := by
  have h0 : Contains box13_0 z b := (show initialRestricted 55 0 0 0 = box13_0 by rfl) ▸ hs
  have h1 : Contains box13_1 z b :=
    (show sweep false box13_0 = box13_1 by rfl) ▸ sweep_sound h0 p false
  have h2 : Contains box13_2 z b :=
    (show sweep true box13_1 = box13_2 by rfl) ▸ sweep_sound h1 p true
  have h3 : Contains box13_3 z b :=
    (show sweep false box13_2 = box13_3 by rfl) ▸ sweep_sound h2 p false
  exact contradiction_at h3 1 (by decide)

/-- The 14 boxes cover every admissible normalized profile. -/
theorem arithmetic_exclusion (H : Int) (z : Fin 22 → Int) (b : Fin 22 → Nat)
    (hH : 50 ≤ H ∧ H ≤ 55) (h : InitialBounds H z b) (p : Profile z b) : False := by
  have h0 : b (atIndex 0) = 0 := by
    have hb := (h (atIndex 0)).2
    simpa [atIndex] using hb
  have h9 : b (atIndex 9) ≤ 9 := by simpa [atIndex] using (h (atIndex 9)).2
  have h12 : b (atIndex 12) ≤ 9 := by simpa [atIndex] using (h (atIndex 12)).2
  have cases : H = 50 ∨ H = 51 ∨ H = 52 ∨ H = 53 ∨ H = 54 ∨ H = 55 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closeCase0 p (initialRestricted_sound h 0 0 0 (by omega) (by omega))
  · by_cases h1 : b (atIndex 12) ≤ 5
    · exact closeCase1 p (initialRestricted_sound h 12 0 5 (by omega) h1)
    by_cases h2 : b (atIndex 12) ≤ 6
    · exact closeCase2 p (initialRestricted_sound h 12 6 6 (by omega) h2)
    by_cases h3 : b (atIndex 12) ≤ 8
    · exact closeCase3 p (initialRestricted_sound h 12 7 8 (by omega) h3)
    exact closeCase4 p (initialRestricted_sound h 12 9 9 (by omega) h12)
  · by_cases h1 : b (atIndex 12) ≤ 7
    · exact closeCase5 p (initialRestricted_sound h 12 0 7 (by omega) h1)
    exact closeCase6 p (initialRestricted_sound h 12 8 9 (by omega) h12)
  · by_cases h1 : b (atIndex 9) ≤ 7
    · exact closeCase7 p (initialRestricted_sound h 9 0 7 (by omega) h1)
    exact closeCase8 p (initialRestricted_sound h 9 8 9 (by omega) h9)
  · by_cases h1 : b (atIndex 9) ≤ 5
    · exact closeCase9 p (initialRestricted_sound h 9 0 5 (by omega) h1)
    by_cases h2 : b (atIndex 9) ≤ 6
    · exact closeCase10 p (initialRestricted_sound h 9 6 6 (by omega) h2)
    by_cases h3 : b (atIndex 9) ≤ 8
    · exact closeCase11 p (initialRestricted_sound h 9 7 8 (by omega) h3)
    exact closeCase12 p (initialRestricted_sound h 9 9 9 (by omega) h9)
  · exact closeCase13 p (initialRestricted_sound h 0 0 0 (by omega) (by omega))

end IntervalOrder21
