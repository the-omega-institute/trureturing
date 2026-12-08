/- GID: D5/S3/Geometry/AngularReadouts/ThreeColorConnectorCut
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeColorConnectorCut
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The connector cut in the fixed three-color compiler has exactly one free component per vertex incident to edges on both sides. -/
import D5.S3.Geometry.AngularReadouts.FixedSlotColoring
import D5.S3.Geometry.AngularReadouts.ComponentWindowCircuit

namespace D5.S3.Geometry.AngularReadouts.ThreeColorConnectorCut
open FixedSlotColoring IntervalTape ActiveWindowStarts ClosedWindowComponents ComponentWindowSweep
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

def vertices (es : List (V × V)) := (es.flatMap (fun e => [e.1,e.2])).toFinset

omit [DecidableEq V] in
private theorem append_marks (base : ℕ) (pre post : List (V × V)) :
    schedule base (pre++post) = schedule base pre ++ schedule (base+3*pre.length) post := by
  induction pre generalizing base with
  | nil => simp [schedule]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    simp only [List.cons_append,schedule,ih,List.length_cons]
    congr 3
    ring_nf

omit [DecidableEq V] in
private theorem range_marks (base : ℕ) (es : List (V × V)) {p : V × ℕ} (hp : p ∈ schedule base es) :
    base+2 ≤ p.2 ∧ p.2 ≤ base+3*es.length := by
  induction es generalizing base with
  | nil => simp [schedule] at hp
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    simp only [schedule,List.mem_cons] at hp
    rcases hp with rfl|rfl|tail
    · simp; omega
    · simp
    · obtain ⟨lo,hi⟩ := ih _ tail
      simp; omega

omit [DecidableEq V] in
private theorem ordered (base : ℕ) (es : List (V × V)) :
    (schedule base es).Pairwise (fun p q => p.2 < q.2) := by
  induction es generalizing base with
  | nil => exact .nil
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    simp only [schedule,List.pairwise_cons,List.forall_mem_cons]
    exact ⟨⟨by omega,fun a ha => by have := (range_marks _ _ ha).1; omega⟩,
      ⟨fun a ha => by have := (range_marks _ _ ha).1; omega,ih _⟩⟩

private theorem earliest (ms : List (V × ℕ)) (sorted : ms.Pairwise (fun p q => p.2 < q.2))
    {v : V} {i : ℕ} (h : (v,i) ∈ ms) : anchor v ms ≤ i := by
  induction ms with
  | nil => simp at h
  | cons p ms ih =>
    obtain ⟨u,j⟩ := p
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp h with eq|h
    · cases eq; simp [anchor]
    · by_cases eq : u=v
      · simpa [anchor,eq] using (head _ h).le
      · simpa [anchor,eq] using ih tail h

omit [DecidableEq V] in
private theorem unique_at (ms : List (V × ℕ)) (sorted : ms.Pairwise (fun p q => p.2 < q.2))
    {u v : V} {i : ℕ} (hu : (u,i) ∈ ms) (hv : (v,i) ∈ ms) : u=v := by
  induction ms with
  | nil => simp at hu
  | cons p ms ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp hu with eq|hu <;> rcases List.mem_cons.mp hv with eq'|hv
    · exact congrArg Prod.fst (eq.trans eq'.symm)
    · exact ((head _ hv).ne (by rw [←eq])).elim
    · exact ((head _ hu).ne (by rw [←eq'])).elim
    · exact ih tail hu hv

omit [DecidableEq V] in
theorem mark_limit (es : List (V × V)) {v : V} {i : ℕ} (h : (v,i) ∈ schedule 0 es) :
    i ≤ 3*es.length := by simpa using (range_marks 0 es h).2

/-- Original vertex, if any, marked at the given prefix position. -/
def site (es : List (V × V)) (i : ℕ) : Option V :=
  ((schedule 0 es).find? (fun p => p.2 == i)).map Prod.fst

omit [DecidableEq V] in
theorem site_mark (es : List (V × V)) {v : V} {i : ℕ} (h : (v,i) ∈ schedule 0 es) :
    site es i=some v := by
  unfold site
  cases eq : (schedule 0 es).find? (fun p => p.2 == i) with
  | none => exact ((List.find?_eq_none.mp eq _ h) (by simp)).elim
  | some q =>
    obtain ⟨u,j⟩ := q
    have same : j=i := by simpa using List.find?_some eq
    subst j
    simp [unique_at _ (ordered 0 es) (List.mem_of_find?_eq_some eq) h]

omit [DecidableEq V] in
theorem site_zero (es : List (V × V)) : site es 0=none := by
  unfold site
  rw [List.find?_eq_none.mpr (fun p h => by have := (range_marks 0 es h).1; simp; omega)]
  rfl

omit [DecidableEq V] in
/-- The two vertex occurrences belonging to one edge of the input. -/
theorem edge_sites (es : List (V × V)) {j : ℕ} (hj : j<es.length) :
    (es[j].1,3*j+2) ∈ schedule 0 es ∧ (es[j].2,3*j+3) ∈ schedule 0 es := by
  have aux (base : ℕ) (xs : List (V × V)) {k : ℕ} (hk : k<xs.length) :
      (xs[k].1,base+3*k+2) ∈ schedule base xs ∧
      (xs[k].2,base+3*k+3) ∈ schedule base xs := by
    induction xs generalizing k base with
    | nil => simp at hk
    | cons e xs ih =>
      obtain ⟨u,v⟩ := e
      cases k with
      | zero => simp [schedule]
      | succ k =>
        have tailMarks := ih (base+3) (k:=k) (by simpa using hk)
        simpa [schedule, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          And.intro (List.mem_cons_of_mem (u,base+2) (List.mem_cons_of_mem (v,base+3) tailMarks.1))
            (List.mem_cons_of_mem (u,base+2) (List.mem_cons_of_mem (v,base+3) tailMarks.2))
  simpa using aux 0 es hj

private theorem marked (base : ℕ) (es : List (V × V)) (v : V) :
    v ∈ vertices es ↔ ∃ i, (v,i) ∈ schedule base es := by
  induction es generalizing base with
  | nil => simp [schedule,vertices]
  | cons e es ih =>
    obtain ⟨u,w⟩ := e
    simp only [vertices,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_toFinset,List.mem_cons,
      schedule,Prod.mk.injEq,exists_or,exists_and_left,exists_eq, and_true]
    simpa only [vertices,List.mem_toFinset] using or_congr_right (a:=v=u) (or_congr_right (a:=v=w) (ih (base+3)))

private theorem window_iff (es : List (V × V)) (w : Window) :
    w ∈ compile threeSlot es ↔ ∃ v i, (v,i) ∈ schedule 0 es ∧
      w=⟨anchor v (schedule 0 es),i,0⟩ := by
  rw [three_windows,List.mem_map]
  constructor
  · rintro ⟨⟨v,i⟩,h,rfl⟩
    have le := earliest _ (ordered 0 es) h
    exact ⟨v,i,h,by simp [Nat.min_eq_right le,Nat.max_eq_left le]⟩
  · rintro ⟨v,i,h,rfl⟩
    have le := earliest _ (ordered 0 es) h
    exact ⟨(v,i),h,by simp [Nat.min_eq_right le,Nat.max_eq_left le]⟩

private theorem split_sites (pre post : List (V × V)) (v : V) :
    let ms := schedule 0 (pre++post)
    let t := 3*pre.length+1
    (v ∈ vertices pre ↔ ∃ i, (v,i) ∈ ms ∧ i < t) ∧
    (v ∈ vertices post ↔ ∃ i, (v,i) ∈ ms ∧ t < i) ∧
    (v,t) ∉ ms := by
  dsimp only
  rw [append_marks]
  simp only [Nat.zero_add]
  have lo {i : ℕ} (h : (v,i) ∈ schedule 0 pre) : i<3*pre.length+1 := by
    have := (range_marks _ _ h).2; omega
  have hi {i : ℕ} (h : (v,i) ∈ schedule (3*pre.length) post) : 3*pre.length+1 < i := by
    have := (range_marks _ _ h).1; omega
  rw [marked 0 pre v,marked (3*pre.length) post v]
  simp only [List.mem_append]
  exact ⟨⟨fun ⟨i,h⟩ => ⟨i,Or.inl h,lo h⟩,fun ⟨i,h,lt⟩ =>
    ⟨i,h.resolve_right (fun r => lt.asymm (hi r))⟩⟩,
    ⟨fun ⟨i,h⟩ => ⟨i,Or.inr h,hi h⟩,fun ⟨i,h,lt⟩ =>
    ⟨i,h.resolve_left (fun l => lt.asymm (lo l))⟩⟩,
    fun h => h.elim (fun l => (lo l).false) (fun r => (hi r).false)⟩

theorem active_starts (pre post : List (V × V)) :
    starts (compile threeSlot (pre++post)) (3*pre.length+1) =
      (vertices pre ∩ vertices post).image (fun v => anchor v (schedule 0 (pre++post))) := by
  ext a
  constructor
  · intro h
    obtain ⟨w,⟨hw,lo,hi⟩,rfl⟩ : ∃ w, (w ∈ compile threeSlot (pre++post) ∧
        w.first < 3*pre.length+1 ∧ 3*pre.length+1 < w.last) ∧ w.first=a := by simpa [starts] using h
    obtain ⟨v,i,hm,rfl⟩ := (window_iff _ _).mp hw
    have split := split_sites pre post v
    exact Finset.mem_image.mpr ⟨v,Finset.mem_inter.mpr
      ⟨split.1.mpr ⟨_,anchor_mem _ hm,lo⟩,split.2.1.mpr ⟨i,hm,hi⟩⟩,rfl⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨left,right⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,hm,hi⟩ := (split_sites pre post v).2.1.mp right
    obtain ⟨j,hj,hlt⟩ := (split_sites pre post v).1.mp left
    have lo := lt_of_le_of_lt (earliest _ (ordered _ _) hj) hlt
    change _ ∈ ((List.filter _ _).map Window.first).toFinset
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨_,i,0⟩,List.mem_filter.mpr
      ⟨(window_iff _ _).mpr ⟨v,i,hm,rfl⟩,decide_eq_true ⟨lo,hi⟩⟩,rfl⟩)

open scoped Classical in
private noncomputable def key (ms : List (V × ℕ)) (a : ℕ) :=
  if h : ∃ v, (v,a) ∈ ms then anchor (Classical.choose h) ms else a

private theorem key_mark {ms : List (V × ℕ)} (hs : ms.Pairwise (fun p q => p.2<q.2))
    {v : V} {i : ℕ} (h : (v,i) ∈ ms) : key ms i=anchor v ms := by
  have hit : ∃ u, (u,i) ∈ ms := ⟨v,h⟩
  rw [key,dite_eq_left hit,unique_at _ hs (Classical.choose_spec hit) h]

private theorem key_connected (es : List (V × V)) (t a b : ℕ)
    (h : Connected t (compile threeSlot es) a b) : key (schedule 0 es) a=key (schedule 0 es) b := by
  induction h with
  | rel x y edge =>
    obtain ⟨w,hw,_,rfl,rfl⟩ := edge
    obtain ⟨v,i,hm,rfl⟩ := (window_iff _ _).mp hw
    exact (key_mark (ordered _ _) (anchor_mem _ hm)).trans (key_mark (ordered _ _) hm).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem free_components (pre post : List (V × V)) :
    (roots (compile threeSlot (pre++post)) (3*pre.length+1)).card =
      (vertices pre ∩ vertices post).card := by
  classical
  let ms := schedule 0 (pre++post)
  let ws := compile threeSlot (pre++post)
  let t := 3*pre.length+1
  let root (a : ℕ) := (labels t ws a).1
  let shared := vertices pre ∩ vertices post
  have anc {v : V} (hv : v ∈ shared) : (v,anchor v ms) ∈ ms ∧ anchor v ms<t := by
    obtain ⟨i,h,lt⟩ := (split_sites pre post v).1.mp (Finset.mem_inter.mp hv).1
    exact ⟨anchor_mem _ h,lt_of_le_of_lt (earliest _ (ordered _ _) h) lt⟩
  have same {a b : ℕ} (eq : root a=root b) : key ms a=key ms b :=
    key_connected _ _ _ _ ((connected_iff ..).mpr eq)
  have kt : key ms t=t := dite_eq_right (fun ⟨v,h⟩ => (split_sites pre post v).2.2 h)
  have distinct {v : V} (h : v ∈ shared) : root (anchor v ms) ≠ root t := by
    intro eq
    have imp := same eq
    rw [key_mark (ordered _ _) (anc h).1,kt] at imp
    exact (anc h).2.ne imp
  have inj : Set.InjOn (fun v => root (anchor v ms)) ↑shared := by
    intro u hu v hv eq
    have imp := same eq
    rw [key_mark (ordered _ _) (anc hu).1,key_mark (ordered _ _) (anc hv).1] at imp
    exact unique_at ms (ordered _ _) (anc hu).1 (imp.symm ▸ (anc hv).1)
  have domains : roots ws t=shared.image (fun v => root (anchor v ms)) := by
    change ((starts ws t).image root).erase (root t)=_
    rw [active_starts pre post,Finset.image_image]
    apply Finset.erase_eq_of_notMem
    rintro h
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp h
    exact distinct hv eq
  rw [domains,Finset.card_image_of_injOn inj]

/-- A mark-free connector also bounds the cuts immediately to its left and right. -/
theorem nearby (pre post : List (V × V)) (t : ℕ)
    (lo : 3*pre.length ≤ t) (hi : t ≤ 3*pre.length+2) :
    (roots (compile threeSlot (pre++post)) t).card ≤ (vertices pre ∩ vertices post).card := by
  let ws := compile threeSlot (pre++post)
  have sub : starts ws t ⊆ starts ws (3*pre.length+1) := by
    intro a ha
    obtain ⟨w,⟨hw,hl,hr⟩,rfl⟩ : ∃ w, (w ∈ ws ∧ w.first<t ∧ t<w.last) ∧ w.first=a := by
      simpa [starts] using ha
    obtain ⟨v,i,hm,eq⟩ := (window_iff _ _).mp hw
    have nonmark := (split_sites pre post v).2.2
    have left_ne : w.first ≠ 3*pre.length+1 := by
      rw [eq]
      exact fun e => nonmark (e ▸ anchor_mem _ hm)
    have right_ne : w.last ≠ 3*pre.length+1 := by
      rw [eq]
      exact fun e => nonmark (e ▸ hm)
    change _ ∈ ((List.filter _ _).map Window.first).toFinset
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_filter.mpr
      ⟨hw,decide_eq_true ⟨by omega,by omega⟩⟩,rfl⟩)
  calc
    _ ≤ (starts ws t).card :=
      (Finset.card_le_card (Finset.erase_subset ..)).trans Finset.card_image_le
    _ ≤ (starts ws (3*pre.length+1)).card := Finset.card_le_card sub
    _ ≤ _ := (active_starts pre post ▸ Finset.card_image_le)

/-- The source edge ordering parameter controls the complete physical circuit. -/
theorem circuit_bound (es : List (V × V)) (b : ℕ)
    (layout : ∀ j ≤ es.length, (vertices (es.take j) ∩ vertices (es.drop j)).card ≤ b) :
    ComponentWindowCircuit.gateCount (3*es.length) (compile threeSlot es) ≤
      72*(3*es.length)*2^(9^b) := by
  apply ComponentWindowCircuit.size
  intro i
  let j := i.val/3
  have hj : j≤es.length := by dsimp [j]; omega
  have len : (es.take j).length=j := by simp [Nat.min_eq_left hj]
  have lower : 3*(es.take j).length ≤ i.val := by rw [len]; dsimp [j]; omega
  have upper : i.val≤3*(es.take j).length+2 := by rw [len]; dsimp [j]; omega
  have h := (nearby (es.take j) (es.drop j) i.val lower upper).trans (layout j hj)
  simpa only [List.take_append_drop] using h

end D5.S3.Geometry.AngularReadouts.ThreeColorConnectorCut
