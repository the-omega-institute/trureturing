/- GID: D5/S3/Geometry/AngularReadouts/SingleWindowStates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SingleWindowStates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The single-window residue set of any fully visible segment has one of exactly 27 states, all realizable with four frames. -/
import D5.S3.Geometry.AngularReadouts.CrossingSlotProfiles

namespace D5.S3.Geometry.AngularReadouts.SingleWindowStates
open IntervalTape IntervalSlotReader FreeSlotPolynomial PartialSlotFeasibility CrossingSlotProfiles
set_option autoImplicit false

abbrev State := Fin 27

/-- Each bit records membership of the corresponding residue modulo nine. -/
def code (s : State) : ℕ :=
  #[1, 48, 49, 72, 73, 120, 132, 133, 180, 181, 204, 252, 253, 258, 259, 306, 307, 330, 378, 379, 390, 391, 438, 462, 463, 510, 511][s.val]!
def contains (s : State) (r : Fin 9) := (code s).testBit r.val

/-- Rows are unsigned differences 0 through 4. Columns are the previous states. -/
def advance (s : State) (d : Fin 5) : State :=
  let rows : Array (Array State) := #[
    #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    #[13, 5, 18, 8, 22, 11, 17, 17, 18, 18, 25, 25, 25, 7, 21, 12, 26, 9, 12, 26, 24, 24, 26, 26, 26, 26, 26],
    #[6, 10, 10, 15, 22, 25, 2, 9, 12, 12, 16, 26, 26, 17, 23, 23, 23, 18, 25, 25, 19, 26, 26, 19, 26, 26, 26],
    #[3, 20, 23, 4, 4, 24, 15, 18, 22, 25, 19, 26, 26, 8, 11, 22, 25, 12, 26, 26, 22, 25, 22, 26, 26, 26, 26],
    #[1, 14, 16, 20, 22, 21, 10, 11, 24, 26, 23, 24, 26, 5, 5, 19, 19, 25, 26, 26, 11, 11, 26, 25, 25, 26, 26]]
  (rows[d.val]!)[s.val]!

private def direction (d : Fin 9) : Fin 5 := Fin.ofNat 5 (min d.val (9-d.val))

private theorem update : ∀ (d : Fin 9) (s : State) (r : Fin 9),
    contains (advance s (direction d)) r = (contains s (r-d) || contains s (r+d)) := by decide

/-- Add the two possible orientations of one visible slot to a residue set. -/
def readSlot (s : Name) (u : State) := advance u (direction (delta s))

theorem read_contains (s : Name) (u : State) (r : Fin 9) :
    contains (readSlot s u) r = (contains u (r-delta s) || contains u (r+delta s)) :=
  update _ _ _

theorem initial : ∀ r : Fin 9, contains 0 r=true ↔ r=0 := by decide

theorem distinct : Function.Injective (fun s : State => contains s) := by decide

/-- Frames outside the absolute window contribute zero. -/
def classify (a : ℕ) (w : Window) : List Name → State
  | [] => 0
  | s::ss =>
    let tail := classify (a+1) w ss
    if w.first ≤ a ∧ a < w.last then advance tail (direction (delta s)) else tail

theorem classify_full (a : ℕ) (w : Window) (ss : List Name)
    (lo : w.first≤a) (hi : a+ss.length≤w.last) :
    classify a w ss=ss.foldr readSlot 0 := by
  induction ss generalizing a with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.length_cons] at hi
    simp only [classify,show (w.first≤a ∧ a<w.last) by exact ⟨lo,by omega⟩,and_self,ite_true,List.foldr_cons,readSlot]
    rw [ih (a+1) (by omega) (by omega)]

theorem possible (a : ℕ) (w : Window) {n : ℕ} (s : Fin n → Name) (r : Fin 9) :
    contains (classify a w (List.ofFn s)) r=true ↔ ∃ f : Fin n → Gate,
      (∀ i, permits (some (s i)) (f i)) ∧ score a (List.ofFn f) w=r := by
  induction n generalizing a r with
  | zero =>
    simp only [List.ofFn_zero,classify,initial]
    constructor
    · rintro rfl; exact ⟨Fin.elim0,(fun i => i.elim0),by simp [score]⟩
    · rintro ⟨_,_,h⟩; simpa [score] using h.symm
  | succ n ih =>
    let tail := fun i : Fin n => s i.succ
    let d := delta (s 0)
    have orient (e : Fin 9) : (e=d ∨ e= -d) ↔ ∃ g, permits (some (s 0)) g ∧ modNine g=e := gate_step (some (s 0)) e
    have headScore (f : Fin (n+1) → Gate) :
        score a (List.ofFn f) w=(if w.first≤a ∧ a<w.last then modNine (f 0) else 0) +
          score (a+1) (List.ofFn fun i => f i.succ) w := by rw [List.ofFn_succ]; rfl
    rw [List.ofFn_succ,classify]
    change contains (if w.first≤a ∧ a<w.last then advance (classify (a+1) w (List.ofFn tail)) (direction d)
      else classify (a+1) w (List.ofFn tail)) r=true ↔ _
    constructor
    · intro h
      have pick : ∃ e, (e=d ∨ e= -d) ∧ contains (classify (a+1) w (List.ofFn tail))
          (r-(if w.first≤a ∧ a<w.last then e else 0))=true := by
        split at h
        · next inside =>
          rw [update,Bool.or_eq_true] at h
          rcases h with h|h
          · exact ⟨d,Or.inl rfl,by simpa [inside] using h⟩
          · exact ⟨-d,Or.inr rfl,by simpa [inside] using h⟩
        · next out => exact ⟨d,Or.inl rfl,by simpa [out] using h⟩
      obtain ⟨e,he,ok⟩ := pick
      obtain ⟨g,hg,eq⟩ := (orient e).mp he
      obtain ⟨f,hf,hs⟩ := (ih _ tail _).mp ok
      refine ⟨Fin.cons g f,Fin.cases (by simpa using hg) (fun i => by simpa [tail] using hf i),?_⟩
      rw [headScore]; simp only [Fin.cons_zero,Fin.cons_succ,eq,hs]; abel
    · rintro ⟨f,hf,h⟩
      rw [headScore] at h
      have tailSum := (ih (a+1) tail _).mpr ⟨fun i => f i.succ,fun i => hf i.succ,rfl⟩
      have values := (orient _).mpr ⟨_,hf 0,rfl⟩
      split
      · next inside =>
        rw [update,Bool.or_eq_true]
        rw [ite_eq_left inside] at h
        rcases values with eq|eq
        · left; convert tailSum using 2; rw [←h,eq]; abel
        · right; convert tailSum using 2; rw [←h,eq]; abel
      · next out =>
        rw [ite_eq_right out,zero_add] at h
        simpa only [←h] using tailSum

theorem exact_profile {n : ℕ} (a : ℕ) (w : Window) (s : Fin n → Name) (v : Vector 1) :
    v ∈ profile (fun i => some (s i)) a [] (fun _ => w) ↔
      contains (classify a w (List.ofFn s)) (v 0)=true := by
  rw [profile_spec,possible]
  constructor
  · rintro ⟨f,hf,_,eq⟩; exact ⟨f,hf,congrFun eq 0⟩
  · rintro ⟨f,hf,h⟩
    exact ⟨f,hf,by simp,funext (fun i => by simpa only [Subsingleton.elim i 0] using h)⟩

/-- All states occur at the same frame length. Zero-difference slots pad shorter words. -/
def representative (i : State) : Fin 4 → Name :=
  let words : Array (Array (Fin 8)) := #[
    #[0, 0, 0, 0],
    #[4, 0, 0, 0],
    #[2, 2, 0, 0],
    #[3, 0, 0, 0],
    #[3, 3, 0, 0],
    #[4, 1, 0, 0],
    #[2, 0, 0, 0],
    #[1, 1, 0, 0],
    #[3, 1, 0, 0],
    #[2, 1, 1, 0],
    #[4, 2, 0, 0],
    #[4, 1, 1, 0],
    #[3, 2, 1, 0],
    #[1, 0, 0, 0],
    #[4, 4, 0, 0],
    #[3, 2, 0, 0],
    #[4, 2, 2, 0],
    #[2, 1, 0, 0],
    #[3, 1, 1, 0],
    #[4, 3, 2, 0],
    #[4, 3, 0, 0],
    #[4, 4, 1, 0],
    #[3, 3, 1, 0],
    #[3, 2, 2, 0],
    #[4, 3, 1, 0],
    #[4, 2, 1, 0],
    #[4, 2, 1, 1]]
  fun j => ⟨(0,(words[i.val]!)[j.val]!),by simp⟩

theorem realized : ∀ i : State, classify 0 ⟨0,4,0⟩ (List.ofFn (representative i))=i := by decide

end D5.S3.Geometry.AngularReadouts.SingleWindowStates
