/- GID: D5/S3/Geometry/AngularReadouts/OptimalWindowPartition
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/OptimalWindowPartition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Interval dynamic programming on occurrence indices finds a maximum noncrossing subfamily, preserving duplicate and empty windows. -/
import D5.S3.Geometry.AngularReadouts.LaminarSlotWindows

namespace D5.S3.Geometry.AngularReadouts.OptimalWindowPartition
open IntervalTape LaminarSlotWindows
set_option autoImplicit false
variable {m : ℕ}
abbrev Picks (m : ℕ) := Finset (Fin m)

def Noncrossing (w : Fin m → Window) (s : Picks m) :=
  ∀ i ∈ s, ∀ j ∈ s, compatible (w i) (w j)

private def contained (w : Window) (a b : ℕ) :=
  a ≤ w.first ∧ w.first < w.last ∧ w.last ≤ b
private def valid (w : Fin m → Window) (a b : ℕ) (s : Picks m) :=
  (∀ i ∈ s, contained (w i) a b) ∧ Noncrossing w s
private def best (w : Fin m → Window) (a b : ℕ) (s : Picks m) :=
  valid w a b s ∧ ∀ t, valid w a b t → t.card ≤ s.card

private def full (w : Fin m → Window) (a b : ℕ) : Picks m :=
  Finset.univ.filter (fun i => (w i).first=a ∧ (w i).last=b)
private theorem full_mem (w : Fin m → Window) (a b : ℕ) (i : Fin m) :
    i ∈ full w a b ↔ (w i).first=a ∧ (w i).last=b := by simp [full]

private def combine (w : Fin m → Window) (a b : ℕ) (l r : Picks m) := full w a b ∪ (l ∪ r)

private theorem combine_valid (w : Fin m → Window) {a c b : ℕ} (ac : a<c) (cb : c<b)
    {l r : Picks m} (hl : valid w a c l) (hr : valid w c b r) :
    valid w a b (combine w a b l r) := by
  have range {i} (h : i ∈ combine w a b l r) : contained (w i) a b := by
    simp only [combine,Finset.mem_union,full_mem] at h
    rcases h with ⟨x,y⟩|h|h
    · simp [contained,x,y,ac.trans cb]
    · obtain ⟨x,y,z⟩ := hl.1 i h; exact ⟨x,y,z.trans cb.le⟩
    · obtain ⟨x,y,z⟩ := hr.1 i h; exact ⟨ac.le.trans x,y,z⟩
  refine ⟨fun _ h => range h,?_⟩
  intro i hi j hj
  obtain ⟨i₁,_,i₂⟩ := range hi
  obtain ⟨j₁,_,j₂⟩ := range hj
  simp only [combine,Finset.mem_union,full_mem] at hi hj
  rcases hi with ⟨x,y⟩|li|ri
  · exact Or.inr (Or.inr (Or.inl ⟨x ▸ j₁,y ▸ j₂⟩))
  · rcases hj with ⟨x,y⟩|lj|rj
    · exact Or.inr (Or.inr (Or.inr ⟨x ▸ i₁,y ▸ i₂⟩))
    · exact hl.2 _ li _ lj
    · exact Or.inl ((hl.1 _ li).2.2.trans (hr.1 _ rj).1)
  · rcases hj with ⟨x,y⟩|lj|rj
    · exact Or.inr (Or.inr (Or.inr ⟨x ▸ i₁,y ▸ i₂⟩))
    · exact Or.inr (Or.inl ((hl.1 _ lj).2.2.trans (hr.1 _ ri).1))
    · exact hr.2 _ ri _ rj

private theorem combine_card (w : Fin m → Window) {a c b : ℕ} (ac : a<c) (cb : c<b)
    {l r : Picks m} (hl : valid w a c l) (hr : valid w c b r) :
    (combine w a b l r).card=(full w a b).card+(l.card+r.card) := by
  have lr : Disjoint l r := Finset.disjoint_left.mpr (fun i li ri => by
    obtain ⟨_,ne,hi⟩ := hl.1 i li
    have lo := (hr.1 i ri).1
    omega)
  have outer : Disjoint (full w a b) (l∪r) := by
    apply Finset.disjoint_left.mpr
    intro i hi h
    obtain ⟨x,y⟩ := (full_mem ..).mp hi
    rcases Finset.mem_union.mp h with inl|inr
    · have endpt := (hl.1 i inl).2.2; omega
    · have start := (hr.1 i inr).1; omega
  rw [combine,Finset.card_union_of_disjoint outer,Finset.card_union_of_disjoint lr]

/-- Every admissible selection fits one of the candidate cuts. -/
private theorem split_selection (w : Fin m → Window) {a b : ℕ} (wide : a+1<b)
    {s : Picks m} (hs : valid w a b s) :
    ∃ c, a<c ∧ c<b ∧ ∃ l r : Picks m, valid w a c l ∧ valid w c b r ∧
      s ⊆ combine w a b l r := by
  classical
  let ws := s.toList.map w
  have lam : Laminar ws := by
    intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact hs.2 _ (Finset.mem_toList.mp hi) _ (Finset.mem_toList.mp hj)
  let c := divider ws a b
  let l := s.filter (fun i => (w i).last ≤ c)
  let r := s.filter (fun i => c ≤ (w i).first)
  obtain ⟨ac,cb⟩ := bounds ws wide
  refine ⟨c,ac,cb,l,r,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp hi
    obtain ⟨lo,ne,_⟩ := hs.1 i mem; exact ⟨lo,ne,le⟩
  · exact fun _ hi _ hj => hs.2 _ (Finset.mem_filter.mp hi).1 _ (Finset.mem_filter.mp hj).1
  · intro i hi
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,ne,up⟩ := hs.1 i mem; exact ⟨le,ne,up⟩
  · exact fun _ hi _ hj => hs.2 _ (Finset.mem_filter.mp hi).1 _ (Finset.mem_filter.mp hj).1
  · intro i hi
    have hw : w i ∈ ws := List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩
    obtain ⟨lo,_,up⟩ := hs.1 i hi
    rcases separates ws lam hw lo up with left|right|eq
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,left⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,right⟩))
    · exact Finset.mem_union_left _ ((full_mem ..).mpr eq)

private def largest : List (Picks m) → Picks m
  | [] => ∅
  | x :: xs =>
    let y := largest xs
    if x.card ≥ y.card then x else y

private theorem largest_ok (xs : List (Picks m)) (P : Picks m → Prop) (nil : P ∅)
    (each : ∀ x ∈ xs, P x) : P (largest xs) := by
  induction xs with
  | nil => exact nil
  | cons x xs ih =>
    rw [largest]; split
    · exact each _ List.mem_cons_self
    · exact ih (fun y hy => each y (List.mem_cons_of_mem _ hy))

private theorem largest_ge (xs : List (Picks m)) (x : Picks m) (hx : x ∈ xs) :
    x.card ≤ (largest xs).card := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [largest]
    rcases List.mem_cons.mp hx with rfl|mem
    · split <;> omega
    · have := ih mem; split <;> omega

private abbrev Cache (m : ℕ) := Array (Array (Picks m))
private def lookup (rows : Cache m) (a d : ℕ) : Picks m :=
  ((rows[d]?.getD #[])[a]?).getD ∅

private def cell (w : Fin m → Window) (rows : Cache m) (a : ℕ) : ℕ → Picks m
  | 0 => ∅
  | 1 => full w a (a+1)
  | j+2 =>
    let ends := full w a (a+(j+2))
    largest ((List.range (j+1)).map (fun t =>
      ends ∪ (lookup rows a (t+1) ∪ lookup rows (a+(t+1)) (j+2-(t+1)))))

private theorem cell_best (w : Fin m → Window) (rows : Cache m) (a d : ℕ)
    (prev : ∀ i t, a ≤ i → i+t ≤ a+d → t<d → best w i (i+t) (lookup rows i t)) :
    best w a (a+d) (cell w rows a d) := by
  cases d with
  | zero =>
    refine ⟨⟨by simp [cell],by simp [cell,Noncrossing]⟩,?_⟩
    intro s hs
    have e : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i h => by
      obtain ⟨lo,ne,hi⟩ := hs.1 i h; omega)
    simp [e]
  | succ d =>
    cases d with
    | zero =>
      rw [cell]
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro i h; obtain ⟨x,y⟩ := (full_mem ..).mp h; simp [contained,x,y]
      · intro i hi j hj
        obtain ⟨x,y⟩ := (full_mem ..).mp hi
        obtain ⟨u,v⟩ := (full_mem ..).mp hj
        exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
      · intro s hs
        apply Finset.card_le_card
        intro i hi
        obtain ⟨l,ne,r⟩ := hs.1 i hi
        exact (full_mem ..).mpr ⟨by omega,by omega⟩
    | succ j =>
      let b := a+(j+2)
      let candidate (t : ℕ) := combine w a b (lookup rows a (t+1)) (lookup rows (a+(t+1)) (j+2-(t+1)))
      change best w a b (largest ((List.range (j+1)).map candidate))
      have children (t : ℕ) (ht : t<j+1) :
          best w a (a+(t+1)) (lookup rows a (t+1)) ∧
          best w (a+(t+1)) b (lookup rows (a+(t+1)) (j+2-(t+1))) := by
        refine ⟨prev a _ le_rfl (by omega) (by omega),?_⟩
        have h := prev (a+(t+1)) (j+2-(t+1)) (by omega) (by omega) (by omega)
        rwa [show a+(t+1)+(j+2-(t+1))=b by dsimp [b]; omega] at h
      refine ⟨largest_ok _ _ ⟨by simp,by simp [Noncrossing]⟩ ?_,?_⟩
      · intro s hs
        obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hs
        have ht := List.mem_range.mp mem
        obtain ⟨L,R⟩ := children t ht
        exact combine_valid w (by omega) (by dsimp [b]; omega) L.1 R.1
      · intro s hs
        obtain ⟨c,ac,cb,l,r,hl,hr,sub⟩ := split_selection w (by dsimp [b]; omega) hs
        let t := c-a-1
        have offset : a+(t+1)=c := by dsimp [t]; omega
        have ht : t<j+1 := by dsimp [b] at cb; omega
        obtain ⟨L,R⟩ := children t ht
        rw [offset] at L
        rw [offset] at R
        have le : s.card ≤ (candidate t).card := by
          change s.card ≤ (combine w a b _ _).card
          rw [offset,combine_card w ac cb L.1 R.1]
          have h := Finset.card_le_card sub
          rw [combine_card w ac cb hl hr] at h
          exact h.trans (Nat.add_le_add_left (Nat.add_le_add (L.2 l hl) (R.2 r hr)) _)
        exact le.trans (largest_ge _ _ (List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩))

/-- Row d stores all witnesses for intervals of width d in the explicit N-frame input. -/
private def rows (w : Fin m → Window) (n : ℕ) : ℕ → Cache m
  | 0 => #[]
  | d+1 =>
    let prev := rows w n d
    prev.push (Array.ofFn (fun i : Fin (n-d+1) => cell w prev i.val d))

private theorem rows_size (w : Fin m → Window) (n d : ℕ) : (rows w n d).size=d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [rows,ih]

private theorem rows_best (w : Fin m → Window) (n d : ℕ) :
    ∀ t<d, ∀ a, a+t≤n → best w a (a+t) (lookup (rows w n d) a t) := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro t ht a bound
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|lt
    · have hit : a<n-t+1 := by omega
      simp only [rows,lookup,Array.getElem?_push,rows_size,ite_true,Option.getD_some,
        Array.getElem?_ofFn,dite_eq_left hit]
      apply cell_best
      intro i s _ upto smaller
      exact ih s smaller i (upto.trans bound)
    · have ne : t≠d := Nat.ne_of_lt lt
      simpa only [rows,lookup,Array.getElem?_push,rows_size,ite_eq_right ne] using ih t lt a bound

private def positive (w : Fin m → Window) (n : ℕ) := lookup (rows w n (n+1)) 0 n
private theorem positive_best (w : Fin m → Window) (n : ℕ) : best w 0 n (positive w n) := by
  simpa [positive] using rows_best w n (n+1) n (by omega) 0 (by omega)

private def emptyIds (w : Fin m → Window) : Picks m :=
  Finset.univ.filter (fun i => (w i).first=(w i).last)

def retained (w : Fin m → Window) (n : ℕ) := positive w n ∪ emptyIds w

private theorem empty_ok {u v : Window} (h : u.first=u.last) : compatible u v := by
  unfold compatible; omega

private theorem symmetric {u v : Window} (h : compatible u v) : compatible v u := by
  unfold compatible at *; omega

theorem retained_ok (w : Fin m → Window) (n : ℕ) : Noncrossing w (retained w n) := by
  intro i hi j hj
  simp only [retained,Finset.mem_union,emptyIds,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
  rcases hi with hp|he
  · rcases hj with hq|he
    · exact (positive_best w n).1.2 _ hp _ hq
    · exact symmetric (empty_ok he)
  · exact empty_ok he

theorem maximum (w : Fin m → Window) (n : ℕ) (fit : ∀ i, Fits n (w i))
    (s : Picks m) (hs : Noncrossing w s) : s.card ≤ (retained w n).card := by
  let p := s.filter (fun i => (w i).first < (w i).last)
  have ok : valid w 0 n p := by
    refine ⟨?_,fun _ hi _ hj => hs _ (Finset.mem_filter.mp hi).1 _ (Finset.mem_filter.mp hj).1⟩
    intro i hi; exact ⟨Nat.zero_le _,(Finset.mem_filter.mp hi).2,(fit i).2⟩
  have sub : s ⊆ p ∪ emptyIds w := by
    intro i hi
    rcases eq_or_lt_of_le (fit i).1 with eq|ne
    · exact Finset.mem_union_right _ (by simp [emptyIds,eq])
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,ne⟩)
  have disj : Disjoint (positive w n) (emptyIds w) := by
    apply Finset.disjoint_left.mpr
    intro i hp he
    have ne := ((positive_best w n).1.1 _ hp).2.1
    exact ne.ne (Finset.mem_filter.mp he).2
  rw [retained,Finset.card_union_of_disjoint disj]
  exact (Finset.card_le_card sub).trans (Finset.card_union_le .. |>.trans
    (Nat.add_le_add_right ((positive_best w n).2 p ok) _))

/-- Distinct endpoints bound the dynamic-programming grid even when frame indices are large. -/
def endpoints (w : Fin m → Window) : Finset ℕ :=
  Finset.univ.image (fun i => (w i).first) ∪ Finset.univ.image (fun i => (w i).last)

theorem endpoint_count (w : Fin m → Window) : (endpoints w).card ≤ 2*m := by
  apply (Finset.card_union_le ..).trans
  simpa [two_mul] using Nat.add_le_add
    (Finset.card_image_le (s:=Finset.univ) (f:=fun i => (w i).first))
    (Finset.card_image_le (s:=Finset.univ) (f:=fun i => (w i).last))

private def rankAt (points : Finset ℕ) (x : ℕ) := (points.filter (· < x)).card
private theorem rank_mono (points : Finset ℕ) : Monotone (rankAt points) :=
  fun _ _ le => Finset.card_le_card (fun _ h => by
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨mem,lt.trans_le le⟩)

private theorem rank_le (points : Finset ℕ) {x y : ℕ} (hy : y ∈ points) :
    rankAt points x ≤ rankAt points y ↔ x≤y := by
  refine ⟨fun le => le_of_not_gt (fun gt => ?_),fun le => rank_mono points le⟩
  have sub : points.filter (· < y) ⊆ points.filter (· < x) :=
    fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.trans gt⟩
  have ne : points.filter (· < y) ≠ points.filter (· < x) := by
    intro eq
    have mem : y ∈ points.filter (· < x) := Finset.mem_filter.mpr ⟨hy,gt⟩
    rw [←eq] at mem
    exact (lt_irrefl y) (Finset.mem_filter.mp mem).2
  exact (Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)).not_ge le

private def packed (points : Finset ℕ) (w : Window) : Window :=
  ⟨rankAt points w.first,rankAt points w.last,w.color⟩

private theorem packed_noncrossing (w : Fin m → Window) (s : Picks m) :
    Noncrossing (packed (endpoints w) ∘ w) s ↔ Noncrossing w s := by
  have first (i : Fin m) : (w i).first ∈ endpoints w :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have last (i : Fin m) : (w i).last ∈ endpoints w :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  simp only [Noncrossing,compatible,Function.comp_apply,packed,rank_le _ (first _),rank_le _ (last _)]

def selected (w : Fin m → Window) : Picks m :=
  let points := endpoints w
  let packedWindows := Array.ofFn (packed points ∘ w)
  retained (fun i : Fin m => packedWindows[i.val]'(by simp [packedWindows])) points.card

private theorem selected_eq (w : Fin m → Window) :
    selected w=retained (packed (endpoints w) ∘ w) (endpoints w).card := by
  simp [selected,Function.comp_def]

theorem selected_ok (w : Fin m → Window) : Noncrossing w (selected w) := by
  rw [selected_eq,← packed_noncrossing]
  exact retained_ok _ _

theorem selected_max (w : Fin m → Window) (ordered : ∀ i, (w i).first ≤ (w i).last)
    (s : Picks m) (hs : Noncrossing w s) : s.card ≤ (selected w).card := by
  rw [selected_eq]
  apply maximum _ _ _ _ ((packed_noncrossing ..).mpr hs)
  exact fun i => ⟨rank_mono (endpoints w) (ordered i),Finset.card_filter_le (endpoints w) (· < (w i).last)⟩

/-- Keep the original order within each output list, including repeated identical entries. -/
def partition (ws : List Window) : List Window × List Window :=
  let keep := selected ws.get
  let pair := (List.finRange ws.length).partition (fun i => decide (i ∈ keep))
  (pair.1.map ws.get,pair.2.map ws.get)

theorem perm (ws : List Window) :
    ((partition ws).1++(partition ws).2).Perm ws := by
  let pred (i : Fin ws.length) := decide (i ∈ selected ws.get)
  have h := (List.filter_append_perm pred (List.finRange ws.length)).map ws.get
  simpa [partition,List.partition_eq_filter_filter,List.map_append,pred,Function.comp_def,← List.ofFn_eq_map] using h

theorem laminar (ws : List Window) : Laminar (partition ws).1 := by
  intro u hu v hv
  simp only [partition,List.partition_eq_filter_filter,List.mem_map,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq] at hu hv
  obtain ⟨i,hi,rfl⟩ := hu
  obtain ⟨j,hj,rfl⟩ := hv
  exact selected_ok ws.get _ hi _ hj

theorem exceptions (ws : List Window) :
    (partition ws).2.length=ws.length-(selected ws.get).card := by
  let l := (List.finRange ws.length).filter (fun i => !(decide (i ∈ selected ws.get)))
  have same : l.toFinset=(selected ws.get)ᶜ := by ext i; simp [l]
  have unique : l.Nodup := (List.nodup_finRange ws.length).filter _
  have h := List.toFinset_card_of_nodup unique
  rw [same,Finset.card_compl,Fintype.card_fin] at h
  simpa [partition,List.partition_eq_filter_filter,l,Function.comp_def] using h.symm

theorem minimum (n : ℕ) (ws : List Window) (fit : ∀ w ∈ ws, Fits n w)
    (kept : Picks ws.length) (ok : Noncrossing ws.get kept) :
    (partition ws).2.length ≤ ws.length-kept.card := by
  rw [exceptions]
  exact Nat.sub_le_sub_left (selected_max ws.get (fun i => (fit _ (List.get_mem ..)).1) kept ok) _

end D5.S3.Geometry.AngularReadouts.OptimalWindowPartition
