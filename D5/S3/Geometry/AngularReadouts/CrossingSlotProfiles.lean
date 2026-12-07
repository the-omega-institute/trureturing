/- GID: D5/S3/Geometry/AngularReadouts/CrossingSlotProfiles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CrossingSlotProfiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At a frame cut the joint set of attainable partial window sums suffices to join two arbitrary masked segments without mixing hidden witnesses. -/
import D5.S3.Geometry.AngularReadouts.SeparatedSlotWindows

namespace D5.S3.Geometry.AngularReadouts.CrossingSlotProfiles
open IntervalTape IntervalSlotReader SlotCompletion FreeSlotPolynomial PartialSlotFeasibility LaminarSlotWindows
set_option autoImplicit false

abbrev Vector (k : ℕ) := Fin k → Fin 9

private def addFrame (a : ℕ) (d : Fin 9) (w : Window) : Fin 9 :=
  if w.first ≤ a ∧ a < w.last then d else 0

/-- Absolute frame coordinates allow a window to be probed on either side of the cut. -/
def score (a : ℕ) : List Gate → Window → Fin 9
  | [], _ => 0
  | g::gs, w => addFrame a (modNine g) w + score (a+1) gs w

private theorem slice_sum (a : ℕ) (gs : List Gate) (w : Window) :
    score a gs w = (((gs.drop (w.first-a)).take (w.last-max a w.first)).map modNine).sum := by
  induction gs generalizing a with
  | nil => simp [score]
  | cons g gs ih =>
    rw [score,ih]
    by_cases lo : a < w.first
    · have drop : w.first-a=(w.first-(a+1))+1 := by omega
      simp [addFrame,Nat.not_le_of_lt lo,drop,Nat.max_eq_right lo.le,Nat.max_eq_right lo]
    · have lo' : w.first ≤ a := by omega
      simp only [Nat.max_eq_left lo',Nat.max_eq_left (by omega : w.first≤a+1),
        Nat.sub_eq_zero_of_le lo',Nat.sub_eq_zero_of_le (by omega : w.first≤a+1),List.drop_zero]
      by_cases hi : a < w.last
      · simp [addFrame,lo',hi,show w.last-a=w.last-(a+1)+1 by omega]
      · simp [addFrame,hi,Nat.sub_eq_zero_of_le (by omega : w.last≤a),
          Nat.sub_eq_zero_of_le (by omega : w.last≤a+1)]

private theorem score_append (a : ℕ) (xs ys : List Gate) (w : Window) :
    score a (xs++ys) w = score a xs w + score (a+xs.length) ys w := by
  induction xs generalizing a with
  | nil => simp [score]
  | cons x xs ih => simp [score,ih,add_assoc,Nat.add_comm 1 xs.length]

private theorem after_end (a : ℕ) (xs : List Gate) (w : Window) (h : w.last≤a) :
    score a xs w=0 := by
  rw [slice_sum,Nat.sub_eq_zero_of_le (h.trans (Nat.le_max_left ..))]; simp

private theorem before_start (a : ℕ) (xs : List Gate) (w : Window) (h : a+xs.length≤w.first) :
    score a xs w=0 := by
  rw [slice_sum,List.drop_of_length_le (by omega)]; simp

private def localTests (a : ℕ) (xs : List Gate) (ws : List Window) :=
  ∀ w ∈ ws, score a xs w=target w

private theorem at_zero (gs : List Gate) (ws : List Window) : tests gs ws ↔ localTests 0 gs ws := by
  simp only [tests,localTests,slice_sum,Nat.sub_zero,Nat.zero_max,fold_add,target,slice]
  exact forall_congr' fun w => forall_congr' fun _ => by rw [eq_sub_iff_add_eq,add_comm (1 : Fin 9)]

/-- For each crossing window the vector contains the sum on this segment for the same gate word. -/
private def sweep {k : ℕ} (probe : Fin k → Window) (a : ℕ) :
    {n : ℕ} → (Fin n → Option Name) → Finset (Vector k)
  | 0, _ => {0}
  | n+1, mask =>
    Finset.image₂ (fun d u i => addFrame a d (probe i) + u i)
      (digits (mask 0)) (sweep probe (a+1) (fun i : Fin n => mask i.succ))

private theorem sweep_spec {k n : ℕ} (probe : Fin k → Window) (a : ℕ)
    (mask : Fin n → Option Name) (u : Vector k) :
    u ∈ sweep probe a mask ↔ ∃ f : Fin n → Gate,
      (∀ i, permits (mask i) (f i)) ∧ (fun j => score a (List.ofFn f) (probe j))=u := by
  induction n generalizing a u with
  | zero =>
    simp only [sweep,Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨Fin.elim0,(fun i => i.elim0),by simp [score]; rfl⟩
    · rintro ⟨f,_,rfl⟩; simp [score]; rfl
  | succ n ih =>
    rw [sweep,Finset.mem_image₂]
    constructor
    · rintro ⟨d,hd,v,hv,rfl⟩
      obtain ⟨g,hg,rfl⟩ := (gate_step ..).mp ((mem_digits ..).mp hd)
      obtain ⟨f,hf,rfl⟩ := (ih _ _ _).mp hv
      refine ⟨Fin.cons g f,Fin.cases (by simpa using hg) (fun i => by simpa using hf i),?_⟩
      simp [List.ofFn_succ,score]
    · rintro ⟨f,hf,rfl⟩
      refine ⟨modNine (f 0),(mem_digits ..).mpr ((gate_step ..).mpr ⟨_,hf 0,rfl⟩),
        _,(ih _ _ _).mpr ⟨fun i => f i.succ,fun i => hf i.succ,rfl⟩,?_⟩
      simp [List.ofFn_succ,score]

/-- Check local targets first, then project away those registers. -/
def profile {k n : ℕ} (mask : Fin n → Option Name) (a : ℕ)
    (ws : List Window) (probe : Fin k → Window) : Finset (Vector k) :=
  ((sweep (Fin.append ws.get probe) a mask).filter
    (fun u => ∀ j : Fin ws.length, u (Fin.castAdd k j)=target (ws.get j))).image
    (fun u j => u (Fin.natAdd ws.length j))

theorem profile_spec {k n : ℕ} (mask : Fin n → Option Name) (a : ℕ)
    (ws : List Window) (probe : Fin k → Window) (v : Vector k) :
    v ∈ profile mask a ws probe ↔ ∃ f : Fin n → Gate,
    (∀ i, permits (mask i) (f i)) ∧ (∀ w ∈ ws, score a (List.ofFn f) w=target w) ∧
    (fun j => score a (List.ofFn f) (probe j))=v := by
  simp only [profile,Finset.mem_image,Finset.mem_filter,sweep_spec]
  constructor
  · rintro ⟨_,⟨⟨f,hf,rfl⟩,localOk⟩,rfl⟩
    refine ⟨f,hf,?_,by simp⟩
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    simpa using localOk i
  · rintro ⟨f,hf,localOk,rfl⟩
    exact ⟨_,⟨⟨f,hf,rfl⟩,fun i => by simpa using localOk _ (List.get_mem ..)⟩,by simp⟩

/-- Keep absolute coordinates on both sides. Empty windows at the cut belong on the left. -/
def far (c : ℕ) (ws : List Window) :=
  ws.filter (fun w => decide (c < w.last ∧ c ≤ w.first))

def bridges (c : ℕ) (ws : List Window) :=
  ws.filter (fun w => decide (w.first < c ∧ c < w.last))

def targets {k : ℕ} (probe : Fin k → Window) : Vector k := fun i => target (probe i)

def compatibleProfiles {k : ℕ} (t : Vector k) (u v : Finset (Vector k)) : Bool :=
  decide (∃ x ∈ u, t-x ∈ v)

private theorem join_tests (xs ys : List Gate) (c : ℕ) (len : xs.length=c) (ws : List Window) :
    tests (xs++ys) ws ↔ localTests 0 xs (SeparatedSlotWindows.left c ws) ∧
      localTests c ys (far c ws) ∧ ∀ w ∈ bridges c ws, score 0 xs w+score c ys w=target w := by
  rw [at_zero]
  simp only [localTests,score_append,len,Nat.zero_add,SeparatedSlotWindows.left,far,bridges,
    List.forall_mem_filter,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun w hw le => by simpa [after_end c ys w le] using h w hw,
      fun w hw le => by simpa [before_start 0 xs w (by simpa [len] using le.2)] using h w hw,
      fun w hw _ => h w hw⟩
  · rintro ⟨l,r,b⟩ w hw
    by_cases short : w.last ≤ c
    · simpa [after_end c ys w short] using l w hw short
    · by_cases late : c ≤ w.first
      · simpa [before_start 0 xs w (by simpa [len] using late)] using r w hw ⟨by omega,late⟩
      · exact b w hw ⟨by omega,by omega⟩

def test {c n : ℕ} (ws : List Window) (l : Fin c → Option Name) (r : Fin n → Option Name) : Bool :=
  let probe := (bridges c ws).get
  compatibleProfiles (targets probe) (profile l 0 (SeparatedSlotWindows.left c ws) probe) (profile r c (far c ws) probe)

theorem join {c n : ℕ} (ws : List Window) (l : Fin c → Option Name) (r : Fin n → Option Name) :
    test ws l r=true ↔ feasible (Fin.append l r) ws := by
  let bs := bridges c ws
  let x (f : Fin c → Gate) := fun i => score 0 (List.ofFn f) (bs.get i)
  let y (g : Fin n → Gate) := fun i => score c (List.ofFn g) (bs.get i)
  have eqs (f : Fin c → Gate) (g : Fin n → Gate) :
      y g=targets bs.get-x f ↔ ∀ w ∈ bs, score 0 (List.ofFn f) w+score c (List.ofFn g) w=target w := by
    constructor
    · intro eq w hw
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
      have h := congrFun eq i
      change _=target _ - _ at h
      change x f i + y g i = target (bs.get i)
      rw [h]; abel
    · intro h
      funext i
      exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans (h _ (List.get_mem ..)))
  have consume (f : Fin c → Gate) (g : Fin n → Gate) :
      tests (List.ofFn (Fin.append f g)) ws ↔
      localTests 0 (List.ofFn f) (SeparatedSlotWindows.left c ws) ∧
      localTests c (List.ofFn g) (far c ws) ∧ y g=targets bs.get-x f := by
    rw [eqs]
    simpa only [List.ofFn_add (f:=Fin.append f g),Fin.append_left',Fin.append_right] using
      join_tests (List.ofFn f) (List.ofFn g) c List.length_ofFn ws
  simp only [test,compatibleProfiles,decide_eq_true_eq,profile_spec]
  constructor
  · rintro ⟨_,⟨f,hf,lf,rfl⟩,g,hg,rg,eq⟩
    refine ⟨Fin.append f g,?_,(consume f g).mpr ⟨lf,rg,eq⟩⟩
    intro i
    induction i using Fin.addCases with
    | left i => simpa using hf i
    | right i => simpa using hg i
  · rintro ⟨a,ha,ok⟩
    let f := fun i => a (Fin.castAdd n i)
    let g := fun i => a (Fin.natAdd c i)
    have same : Fin.append f g=a := Fin.append_castAdd_natAdd
    obtain ⟨lf,rg,eq⟩ := (consume f g).mp (same.symm ▸ ok)
    exact ⟨_,⟨f,fun i => by simpa [f] using ha (Fin.castAdd n i),lf,rfl⟩,
      g,fun i => by simpa [g] using ha (Fin.natAdd c i),rg,eq⟩

/-- Native entry point for a supplied cut. Endpoint validation precedes the residue calculation. -/
def accepts (l r : Array (Option Name)) (ws : List Window) : Bool :=
  ws.all (fun w => decide (w.first ≤ w.last ∧ w.last ≤ l.size+r.size)) &&
    test ws (fun i : Fin l.size => l[i]) (fun i : Fin r.size => r[i])

theorem correct (l r : Array (Option Name)) (ws : List Window) :
    accepts l r ws=true ↔ (∀ w ∈ ws, Fits (l.size+r.size) w) ∧
      feasible (Fin.append (fun i : Fin l.size => l[i]) (fun i : Fin r.size => r[i])) ws := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Fits,join]

theorem vector_count (k : ℕ) : Fintype.card (Vector k)=9^k := by simp [Vector]
theorem interface_count (k : ℕ) : Fintype.card (Finset (Vector k))=2^(9^k) := by
  rw [Fintype.card_finset,vector_count]

end D5.S3.Geometry.AngularReadouts.CrossingSlotProfiles
