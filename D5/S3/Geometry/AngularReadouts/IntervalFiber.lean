/- GID: D5/S3/Geometry/AngularReadouts/IntervalFiber
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalFiber
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed vertex colors give exact finite sets of accepted tapes; adding a vertex or a forbidden-difference edge updates their cardinality. -/
import D5.S3.Geometry.AngularReadouts.IntervalRecordCount

namespace D5.S3.Geometry.AngularReadouts.IntervalFiber
open IntervalTape IntervalRecordCount IntervalRayColoring RetainedRayFrames
set_option autoImplicit false

abbrev Pin := ℕ × Fin 3
def agrees (ps : List Pin) (xs : List Bool) := ∀ p ∈ ps, pref xs p.1=p.2

structure Fiber (n : ℕ) (ws : List Window) (ps : List Pin) (last : Fin 3) (ways : ℕ) where
  tapes : Finset (List Bool)
  exact_mem : ∀ xs, xs ∈ tapes ↔ xs.length=n ∧ passes ws xs ∧ agrees ps xs
  final_value : ∀ xs ∈ tapes, count xs=last
  exact_card : tapes.card=ways
  windows_fit : ∀ w ∈ ws, Fits n w
  pins_fit : ∀ p ∈ ps, p.1 ≤ n

def start : Fiber 0 [] [] 0 1 where
  tapes := {[]}
  exact_mem := by simp [passes,agrees]
  final_value := by simp [count]
  exact_card := by simp
  windows_fit := by simp
  pins_fit := by simp

variable {n ways : ℕ} {ws : List Window} {ps : List Pin} {last : Fin 3}

/-- Concatenate a fixed-length suffix family with an exact local membership test. -/
def glue (f : Fiber n ws ps last ways) (m : ℕ) (extra : List Window)
    (pins : List Pin) (suffix : Finset (List Bool)) (target : Fin 3)
    (win_fit : ∀ w ∈ extra, Fits (n+m) w) (pin_fit : ∀ p ∈ pins, p.1 ≤ n+m)
    (size : ∀ y ∈ suffix, y.length=m)
    (test : ∀ x ∈ f.tapes, ∀ y, y.length=m →
      (passes extra (x++y) ∧ agrees pins (x++y) ↔ y ∈ suffix))
    (final : ∀ y ∈ suffix, last+count y=target) :
    Fiber (n+m) (ws++extra) (ps++pins) target (ways*suffix.card) := by
  have len := fun x (h : x ∈ f.tapes) => ((f.exact_mem x).mp h).1
  have old (x y : List Bool) (h : x.length=n) :
      (passes ws (x++y) ∧ agrees ps (x++y)) ↔ (passes ws x ∧ agrees ps x) := by
    rw [passes_keep _ _ _ (by simpa [h] using f.windows_fit)]
    apply and_congr_right
    intro _
    exact forall_congr' fun p => forall_congr' fun hp => by
      rw [prefix_old _ _ (by simpa [h] using f.pins_fit p hp)]
  have marks (z : List Bool) : agrees (ps++pins) z ↔ agrees ps z ∧ agrees pins z := by
    simp only [agrees,List.mem_append,or_imp,forall_and]
  refine ⟨join f.tapes suffix,?_,?_,?_,?_,?_⟩
  · intro z
    rw [mem_join,passes_append,marks]
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      have h := (old x y (len x hx)).mpr ((f.exact_mem x).mp hx).2
      have h' := (test x hx y (size y hy)).mpr hy
      exact ⟨by simp [len x hx,size y hy], ⟨h.1,h'.1⟩,h.2,h'.2⟩
    · rintro ⟨hz,⟨h1,h2⟩,h3,h4⟩
      let x := z.take n
      let y := z.drop n
      have dec : x++y=z := List.take_append_drop _ _
      have lx : x.length=n := by simp [x,hz]
      have ly : y.length=m := by simp [y,hz]
      have hx := (f.exact_mem x).mpr ⟨lx,(old x y lx).mp (by simpa [dec] using And.intro h1 h3)⟩
      exact ⟨x,hx,y,(test x hx y ly).mp (by simpa [dec] using And.intro h2 h4),dec⟩
  · intro z h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_join.mp h
    rw [show count (x++y) = count x+count y by simp [count], f.final_value x hx, final y hy]
  · rw [join_card _ _ _ len, f.exact_card]
  · intro w h
    rcases List.mem_append.mp h with h|h
    · exact ⟨(f.windows_fit w h).1, (f.windows_fit w h).2.trans (by omega)⟩
    · exact win_fit w h
  · intro p h
    rcases List.mem_append.mp h with h|h
    · exact (f.pins_fit p h).trans (by omega)
    · exact pin_fit p h

theorem vertex (f : Fiber n ws ps last ways) (c : Fin 3) :
    Nonempty (Fiber (n+6) (ws++bridge n) (ps++[(n+6,c)]) c (ways*2)) := by
  let suffix := choices (c-last)
  have size (y) (hy : y ∈ suffix) : y.length=6 := by
    obtain ⟨v,_,rfl⟩ := mem_choices.mp hy
    simp
  have final (y) (hy : y ∈ suffix) : last+count y=c := by
    obtain ⟨v,h,rfl⟩ := mem_choices.mp hy
    have eq := ((bridge_spec [] v _).mpr h).2
    rw [eq,add_sub_cancel]
  rw [← choices_card (c-last)]
  refine ⟨glue f 6 _ _ suffix c (bridge_fits _) (by simp) size ?_ final⟩
  intro x hx y ly
  obtain ⟨v,rfl⟩ := represent ly
  have lx := ((f.exact_mem x).mp hx).1
  rw [← lx, show agrees [(x.length+6,c)] (x++List.ofFn v) ↔ last + count (List.ofFn v) = c by
    simp only [agrees,List.mem_singleton,forall_eq]
    rw [prefix_new, f.final_value x hx]
    have allSix : (List.ofFn v).take 6 = List.ofFn v := List.take_of_length_le ly.le
    rw [pref,allSix]]
  have conv : ∀ a b c : Fin 3, a+b=c ↔ b=c-a := by decide
  rw [conv,bridge_spec,mem_choices]
  simp only [List.ofFn_injective.eq_iff,exists_eq_right']

theorem edge (f : Fiber n ws ps last ways) {u v : Pin} (hu : u ∈ ps) (hv : v ∈ ps)
    (ban : Fin 3) : Nonempty (Fiber (n+7) (ws++edgeChecks n u.1 v.1 ban) ps
      (v.2+(2-ban)) (ways*(2*(if v.2-u.2=ban then 0 else 1)))) := by
  let a := choices (u.2-last)
  let b := single u.2 v.2 ban
  have split_word (y) : y ∈ join a b ↔ ∃ x : Six, ∃ t : Bool,
      bridgeOK x (u.2-last) ∧ u.2+bit t=v.2+(2-ban) ∧ y=List.ofFn x++[t] := by
    rw [mem_join]
    constructor
    · rintro ⟨s,hs,t,ht,rfl⟩
      obtain ⟨x,h,rfl⟩ := mem_choices.mp hs
      obtain ⟨z,hz,rfl⟩ := mem_single.mp ht
      exact ⟨x,z,h,hz,rfl⟩
    · rintro ⟨x,t,h,hb,rfl⟩
      exact ⟨_,mem_choices.mpr ⟨x,h,rfl⟩,_,mem_single.mpr ⟨t,hb,rfl⟩,rfl⟩
  have sz (y) (hy : y ∈ a) : y.length=6 := by
    obtain ⟨_,_,rfl⟩ := mem_choices.mp hy
    simp
  have num : (join a b).card = 2*(if v.2-u.2=ban then 0 else 1) := by
    rw [join_card _ _ _ sz, choices_card, single_card]
  rw [← num, ← List.append_nil ps]
  refine ⟨glue f 7 _ [] (join a b) _ (edge_fits _ _ _ (f.pins_fit _ hu) (f.pins_fit _ hv) _) (by simp) ?_ ?_ ?_⟩
  · intro y hy
    obtain ⟨x,t,_,_,rfl⟩ := (split_word y).mp hy
    simp
  · intro old hold y hy
    obtain ⟨fn,rfl⟩ := represent hy
    let x : Six := fun i => fn i.castSucc
    let t := fn (Fin.last 6)
    have dec : List.ofFn fn = List.ofFn x++[t] := List.ofFn_succ_last
    rw [dec,← List.append_assoc]
    obtain ⟨hlen,_,hpins⟩ := (f.exact_mem old).mp hold
    rw [← hlen,edge_spec _ _ _ (by simpa [hlen] using f.pins_fit _ hu)
        (by simpa [hlen] using f.pins_fit _ hv),hpins _ hu,hpins _ hv,f.final_value _ hold,split_word]
    simp only [agrees,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    constructor
    · rintro ⟨a',b'⟩
      exact ⟨x,t,a',b',rfl⟩
    · rintro ⟨x',t',a',b',eq⟩
      obtain ⟨h₁,h₂⟩ : x=x' ∧ t=t' := by
        obtain ⟨h₁,h₂⟩ := List.append_inj eq (by simp)
        exact ⟨List.ofFn_injective h₁,by simpa using h₂⟩
      exact ⟨h₁.symm ▸ a',h₂.symm ▸ b'⟩
  · intro y hy
    obtain ⟨x,t,h,ht,rfl⟩ := (split_word y).mp hy
    have e := ((bridge_spec [] x _).mpr h).2
    rw [show count (List.ofFn x++[t])=count (List.ofFn x)+bit t by simp [count,add_assoc],e]
    simpa [← add_assoc] using ht

end D5.S3.Geometry.AngularReadouts.IntervalFiber
