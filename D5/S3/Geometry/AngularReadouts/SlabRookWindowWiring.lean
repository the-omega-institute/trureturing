/- GID: D5/S3/Geometry/AngularReadouts/SlabRookWindowWiring
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookWindowWiring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a decoded incidence tape the full native window list is equivalent to explicit equality constraints on cell modes, selection bits and consecutive row and column states. -/
import D5.S3.Geometry.AngularReadouts.SlabIncidenceReadback
import D5.S3.Geometry.AngularReadouts.SlabRookIncidences

namespace D5.S3.Geometry.AngularReadouts.SlabRookWindowWiring
open SlabRookIncidences SlabIncidenceTile PlaneGraphTape SlabIncidenceReadback PrimitiveGateReduction
open IntervalTape (Window)
open SlotCompletion (tests)
set_option autoImplicit false

def index (k i j side role : ℕ) := 6*(i*k+j)+3*side+role
def atSite (vs : List Symbol) (k i j side role : ℕ) : Symbol :=
  vs[index k i j side role]?.getD (false,0)

def cellOK (vs : List Symbol) (k i j : ℕ) :=
  let v := atSite vs k i j
  (v 0 0).2=(v 0 1).2 ∧ (v 0 1).2=(v 0 2).2 ∧
  (v 1 0).2=(v 1 1).2 ∧ (v 1 1).2=(v 1 2).2 ∧ (v 0 1).1=(v 1 1).1

def wired (vs : List Symbol) (k : ℕ) :=
  (∀ i < k, ∀ j < k, cellOK vs k i j) ∧
  ∀ i < k, ∀ j < k-1,
    (atSite vs k i j 0 2).1=(atSite vs k i (j+1) 0 0).1 ∧
    (atSite vs k j i 1 2).1=(atSite vs k (j+1) i 1 0).1

theorem cell_lt {i j k : ℕ} (hi : i < k) (hj : j < k) : i*k+j < k*k := by
  have h := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at h
  omega

theorem index_lt {i j k s a : ℕ} (hi : i < k) (hj : j < k) (hs : s < 2) (ha : a < 3) :
    index k i j s a < 6*(k*k) := by
  have bound := cell_lt hi hj
  unfold index; omega

private theorem flat_length (vs : List Symbol) : (vs.flatMap word).length=3*vs.length := by
  have h := tape_length vs
  simp only [tape,List.length_append] at h
  change _+3=3*vs.length+3 at h
  omega

private theorem boundary (vs : List Symbol) (t : ℕ) (ht : t≤vs.length) : pref (tape vs) (3*t)=0 := by
  rcases lt_or_eq_of_le ht with lt|rfl
  · exact prefix_mark vs ⟨t,lt⟩ 0
  · rw [←flat_length]
    change pref (vs.flatMap word++suffix) _=_
    rw [pref_old _ _ le_rfl]
    simp only [pref,List.take_length]
    clear ht
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons,show total (word v++vs.flatMap word)=total (word v)+total (vs.flatMap word) by simp [total],
        (marks v).2.2,ih,add_zero]

private def pass (vs : List Symbol) (w : Window) :=
  (SlotCompletion.slice (tape vs) w).foldl IntervalSlotReader.accumulate 1=IntervalRayColoring.obs w.color

private theorem compare_marks (vs : List Symbol) (a b : ℕ) (h : a≤b) :
    pass vs ⟨a,b,0⟩ ↔ pref (tape vs) a=pref (tape vs) b := by
  simpa [tests,pass] using equality_window (tape vs) a b h

private theorem values (vs : List Symbol) {k i j side role : ℕ} (len : vs.length=6*(k*k))
    (hi : i < k) (hj : j < k) (hs : side < 2) (hr : role < 3) :
    pref (tape vs) (start k i j side role+1)=bitColor (atSite vs k i j side role).1 ∧
    pref (tape vs) (start k i j side role+2)=modeColor (atSite vs k i j side role).2 := by
  let t := index k i j side role
  have inside : t < vs.length := len ▸ index_lt hi hj hs hr
  have pos : start k i j side role=3*t := by dsimp [t,index,start]; ring
  rw [pos]
  change _=bitColor (vs[t]?.getD (false,0)).1 ∧ _=modeColor (vs[t]?.getD (false,0)).2
  rw [List.getElem?_eq_getElem inside]
  exact ⟨prefix_mark vs ⟨t,inside⟩ 1,prefix_mark vs ⟨t,inside⟩ 2⟩

private theorem bit_inj : Function.Injective bitColor := by unfold Function.Injective; decide
private theorem mode_inj : Function.Injective modeColor := by unfold Function.Injective; decide

private theorem cell_test (vs : List Symbol) {k i j : ℕ} (len : vs.length=6*(k*k))
    (hi : i < k) (hj : j < k) :
    tests (tape vs) (cellWindows k i j) ↔ cellOK vs k i j := by
  let o := start k i j 0 0
  have close (s : ℕ) (hs : s < 6) : pass vs ⟨o+3*s,o+3*s+3,0⟩ := by
    rw [compare_marks _ _ _ (by omega)]
    let t := 6*(i*k+j)+s
    have inside : t < vs.length := by have := cell_lt hi hj; dsimp [t]; omega
    have a : o+3*s=3*t := by dsimp [o,t,start]; ring
    rw [a,show 3*t+3=3*(t+1) by omega,boundary _ _ inside.le,boundary _ _ inside]
  have modes (side role : ℕ) (hs : side < 2) (hr : role < 2) :
      pass vs ⟨start k i j side role+2,start k i j side (role+1)+2,0⟩ ↔
      (atSite vs k i j side role).2=(atSite vs k i j side (role+1)).2 := by
    rw [compare_marks _ _ _ (by unfold start; omega),(values vs len hi hj hs (show role<3 by omega)).2,
      (values vs len hi hj hs (show role+1<3 by omega)).2,mode_inj.eq_iff]
  have hit : pass vs ⟨start k i j 0 1+1,start k i j 1 1+1,0⟩ ↔
      (atSite vs k i j 0 1).1=(atSite vs k i j 1 1).1 := by
    rw [compare_marks _ _ _ (by unfold start; omega),(values vs len hi hj (side:=0) (role:=1) (by decide) (by decide)).1,
      (values vs len hi hj (side:=1) (role:=1) (by decide) (by decide)).1,bit_inj.eq_iff]
  change (∀ w∈cellWindows k i j, pass vs w) ↔ _
  simp only [cellWindows,List.forall_mem_append,List.forall_mem_map,List.mem_range,List.forall_mem_cons]
  change ((∀ s < 6, pass vs ⟨o+3*s,o+3*s+3,0⟩) ∧
    pass vs ⟨o+2,o+5,0⟩ ∧ pass vs ⟨o+5,o+8,0⟩ ∧ pass vs ⟨o+11,o+14,0⟩ ∧
    pass vs ⟨o+14,o+17,0⟩ ∧ pass vs ⟨o+4,o+13,0⟩ ∧ (∀ w∈([] : List Window), pass vs w)) ↔ _
  have empty : ∀ w∈([] : List Window), pass vs w := by simp
  rw [and_iff_right close,and_iff_left empty]
  exact and_congr (modes 0 0 (by decide) (by decide)) (and_congr (modes 0 1 (by decide) (by decide))
    (and_congr (modes 1 0 (by decide) (by decide)) (and_congr (modes 1 1 (by decide) (by decide)) hit)))

theorem window_iff (vs : List Symbol) (k : ℕ) (len : vs.length=6*(k*k)) :
    tests (tape vs) (windows k) ↔ wired vs k := by
  have inside (i j : ℕ) (hi : i < k) (hj : j < k-1) :
    pass vs ⟨start k i j 0 2+1,start k i (j+1) 0 0+1,0⟩ ∧
    pass vs ⟨start k j i 1 2+1,start k (j+1) i 1 0+1,0⟩ ↔
    (atSite vs k i j 0 2).1=(atSite vs k i (j+1) 0 0).1 ∧
    (atSite vs k j i 1 2).1=(atSite vs k (j+1) i 1 0).1 := by
    have lt : j < k := by omega
    have next : j+1 < k := by omega
    rw [compare_marks _ _ _ (by unfold start; omega),
      compare_marks _ _ _ (by unfold start; rw [Nat.add_mul]; simp; omega),
      (values vs len hi lt (side:=0) (by decide) (by decide)).1]
    rw [(values vs len hi next (by decide) (by decide)).1,(values vs len lt hi (by decide) (by decide)).1,
      (values vs len next hi (by decide) (by decide)).1,bit_inj.eq_iff,bit_inj.eq_iff]
  have tail : tests (tape vs) (WindowOnlySlabColoring.tail (18*k*k)) := by
    have endAt : 18*k*k=(vs.flatMap word).length := by rw [flat_length,len]; ring
    rw [endAt]
    exact (WindowOnlySlabColoring.tail_test (vs.flatMap word) 21 0 21).mpr (by decide)
  have combine (as bs : List Window) :
      tests (tape vs) (as++bs) ↔ tests (tape vs) as ∧ tests (tape vs) bs := List.forall_mem_append
  have pairs (m n : ℕ) (P : ℕ × ℕ → Prop) :
      (∀ p ∈ List.range m ×ˢ List.range n, P p) ↔ ∀ i < m, ∀ j < n, P (i,j) := by
    constructor
    · intro h i hi j hj
      exact h _ (List.mem_product.mpr ⟨List.mem_range.mpr hi,List.mem_range.mpr hj⟩)
    · intro h ⟨i,j⟩ hp
      obtain ⟨hi,hj⟩ := List.mem_product.mp hp
      exact h _ (List.mem_range.mp hi) _ (List.mem_range.mp hj)
  rw [windows,combine,combine,and_iff_left tail]
  apply and_congr
  · change (∀ w ∈ _, pass vs w) ↔ _
    simp only [List.forall_mem_flatMap,pairs]
    exact forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j => forall_congr' fun hj =>
      cell_test vs len hi hj
  · change (∀ w ∈ _, pass vs w) ↔ _
    simp only [List.forall_mem_flatMap,pairs,List.forall_mem_cons]
    have empty : ∀ w∈([] : List Window), pass vs w := by simp
    simp_rw [and_iff_left empty]
    exact forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j => forall_congr' fun hj =>
      inside i j hi hj

end D5.S3.Geometry.AngularReadouts.SlabRookWindowWiring
