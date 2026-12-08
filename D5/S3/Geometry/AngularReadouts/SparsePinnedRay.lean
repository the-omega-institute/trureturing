/- GID: D5/S3/Geometry/AngularReadouts/SparsePinnedRay
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SparsePinnedRay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each accepted sparse orientation certificate reconstructs a polynomial-bit primitive ray whose native frames obey every prescribed slot and window. -/
import D5.S3.Geometry.AngularReadouts.SparseSlotOrientations

namespace D5.S3.Geometry.AngularReadouts.SparsePinnedRay
open SparseSlotOrientations SparseEndpointRay SparseWindowWitness EndpointElimination
open FreeSlotPolynomial PartialSlotFeasibility IntervalSlotReader IntervalBlueprintSlots
open BlueprintRayAddress ProjectiveRayTerminal IntervalTape IntervalRayColoring SlotCompletion
set_option autoImplicit false
variable {n : ℕ}

private def pinWindow (x : Pin n) : Window := ⟨x.1.val,x.1.val+1,0⟩
private def boundaries (ps : Pins n) (ws : List Window) :=
  ws.map (clip n) ++ ps.entries.map pinWindow

private theorem fit (ps : Pins n) (ws : List Window) :
    ∀ w ∈ boundaries ps ws, Fits n w := by
  intro w mem
  rcases List.mem_append.mp mem with h|h
  · exact fit_clipped n ws w h
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.le_succ _,x.1.isLt⟩

private def pickGate (s : Option Name) (r : Fin 9) : Gate :=
  let free : Gate := ⟨r.val,by have := r.isLt; omega⟩
  match s with
  | none => free
  | some x =>
    let a := x.val.1.val
    let b := x.val.2.val
    let ab : Gate := ⟨8*a+b,by have := x.val.1.isLt; have := x.val.2.isLt; dsimp [a,b]; omega⟩
    let ba : Gate := ⟨8*b+a,by have := x.val.1.isLt; have := x.val.2.isLt; dsimp [a,b]; omega⟩
    if modNine ab=r then ab else if modNine ba=r then ba else free

private theorem residue : ∀ s r, modNine (pickGate s r)=r := by decide
private theorem selected : ∀ (s : Name) (r : Fin 9),
    PartialSlotFeasibility.step (some s) r → slot (pickGate (some s) r)=readName s := by
  unfold PartialSlotFeasibility.step
  decide

private def pick (ps : Pins n) : Picker := fun i c r =>
  fromGate c (pickGate (if h : i<n then ps.lookup ⟨i,h⟩ else none) r)

private theorem inverse : ∀ c g, (frameRead c (fromGate c g)).1=g := by decide
private theorem valid (ps : Pins n) : Valid (pick ps) := fun _ _ _ => by
  simp only [pick,inverse,residue]

private def build (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Labels) :=
  primitive (coords (compile c (fun j => 1+p j-p 0) 0 (cuts n (boundaries ps ws)) (pick ps)))

def reconstruct (ps : Pins n) (ws : List Window) (c : Fin 3) (bs : List Bool) :=
  (solveBits ps ws bs).map (build ps ws c)

/-- The coordinates are decoded at their original depth; both tests use those decoded frames. -/
def Reads (ps : Pins n) (ws : List Window) (c : Fin 3) (r : Ray) :=
  ∃ ks : List Block, primitiveRead (3*n) r=some (word ks) ∧
    tests (gates c ks) ws ∧ ∀ x ∈ ps.entries,
      ((gates c ks)[x.1.val]?).map slot=some (readName x.2)

theorem from_certificate (ps : Pins n) (ws : List Window) (c : Fin 3) (bs : List Bool)
    (accepted : checkBits ps ws bs=true) :
    ∃ r, reconstruct ps ws c bs=some r ∧
      (mass r).size≤bitBound n (ws.length+ps.entries.length) ∧ Reads ps ws c r := by
  obtain ⟨p,solved,windows,pins⟩ := solved_bits ps ws bs accepted
  let q : Labels := fun j => 1+p j-p 0
  let allCuts := boundaries ps ws
  let js := cuts n allCuts
  let ks := blocks (compile c q 0 js (pick ps))
  let gs := gates c ks
  have start : q 0=1 := by simp [q]
  obtain ⟨read,atCut⟩ := read_cuts n allCuts c q (pick ps) (valid ps) (fit ps ws) start
  have size := picked_bits n allCuts c q (fit ps ws) (pick ps)
  have words := ((primitive_iff ..).mp read).1
  change (word ks).length=3*n at words
  rw [SortedRayRecords.word_size] at words
  have len : gs.length=n := by rw [show gs.length=ks.length from gates_length ..]; omega
  refine ⟨build ps ws c p,by simp [reconstruct,solved],?_,ks,read,?_,?_⟩
  · have count : allCuts.length=ws.length+ps.entries.length := by simp [allCuts,boundaries]
    rw [count] at size
    exact size
  · apply (same_tests n ws gs len).mp
    intro w hw
    have mem : w ∈ allCuts := List.mem_append_left _ hw
    have endpoint (j) (h : j=w.first ∨ j=w.last) :=
      atCut j ((covers allCuts n j).mpr (Or.inr (Or.inr ⟨w,mem,h⟩)))
    have first := endpoint _ (Or.inl rfl)
    have last := endpoint _ (Or.inr rfl)
    have eq := windows ⟨w.first,w.last,obs w.color-1⟩ (List.mem_map.mpr ⟨w,hw,rfl⟩)
    change p w.last-p w.first=obs w.color-1 at eq
    change (slice gs w).foldl accumulate 1=obs w.color
    rw [slice,endpoint_difference _ _ _ (fit ps ws w mem).1,first,last]
    dsimp only [q]
    linear_combination (norm := abel) eq
  · intro x hx
    have key : ps.lookup x.1=some x.2 := AList.mem_lookup_iff.mpr hx
    have mem : pinWindow x ∈ allCuts := List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have ends (j) (h : j=(pinWindow x).first ∨ j=(pinWindow x).last) :=
      (covers allCuts n j).mpr (Or.inr (Or.inr ⟨_,mem,h⟩))
    obtain ⟨offset,hg⟩ := unit_gate c q 0 x.1.val js (pick ps) (ordered allCuts n)
      (ends _ (Or.inl rfl)) (ends _ (Or.inr rfl))
    have delta : q (x.1.val+1)-q x.1.val=p (x.1.val+1)-p x.1.val := by dsimp [q]; abel
    simp only [Nat.sub_zero,pick,inverse,dite_eq_left x.1.isLt,Fin.eta,key,delta] at hg
    exact (congrArg (Option.map slot) hg).trans (congrArg some (selected _ _ (pins x hx)))

def gateAt : List PackedRayFrames.GateRun → ℕ → Option Gate
  | [],_ => none
  | (g,k)::rs,i => if i<k then some g else gateAt rs (i-k)

theorem gateAt_exact (rs : List PackedRayFrames.GateRun) (i : ℕ) :
    gateAt rs i=(PackedRayFrames.expand rs)[i]? := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨g,k⟩ := r
    change (if i<k then some g else gateAt rs (i-k))=(List.replicate k g ++ PackedRayFrames.expand rs)[i]?
    by_cases hi : i<k
    · simp [hi,List.getElem?_append_left, List.length_replicate]
    · rw [ite_eq_right hi,List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi)]
      simp [ih]

def testRuns (ps : Pins n) (ws : List Window) (rs : List PackedRayFrames.GateRun) : Bool :=
  ws.all (fun w => decide (PackedSlotQueries.windowValue rs w=obs w.color)) &&
    ps.entries.all (fun x => decide ((gateAt rs x.1.val).map slot=some (readName x.2)))

def verify (ps : Pins n) (ws : List Window) (c : Fin 3) (r : Ray) : Bool :=
  match (BinaryDepthReader.primitiveAt (3*n) r).bind (BinaryDepthWindows.gateRuns c) with
  | none => false
  | some rs => testRuns ps ws rs

private theorem parse_iff (ds : BlueprintRayAddress.Word) (ks : List Block) :
    ds=word ks ↔ SortedRayRecords.parse ds=some ks :=
  ⟨fun h => h ▸ SortedRayRecords.parse_word ks,SortedRayRecords.parse_inverse ds ks⟩

theorem verify_iff (ps : Pins n) (ws : List Window) (c : Fin 3) (r : Ray) :
    verify ps ws c r=true ↔ Reads ps ws c r := by
  unfold Reads
  rw [← BinaryDepthReader.primitive_exact]
  cases h : BinaryDepthReader.primitiveAt (3*n) r with
  | none => simp [verify,h]
  | some o =>
    simp only [Option.map_some,Option.some.injEq,parse_iff]
    have eq := BinaryDepthWindows.gates_exact c o
    cases hr : BinaryDepthWindows.gateRuns c o <;> cases hk : SortedRayRecords.parse o.view.1 <;>
      simp_all [verify,testRuns,List.all_eq_true,gateAt_exact,PackedSlotQueries.tests_exact]

theorem feasible_of_verify (ps : Pins n) (ws : List Window) (c : Fin 3) (r : Ray)
    (ok : verify ps ws c r=true) : feasible ps.lookup ws := by
  obtain ⟨ks,read,windows,pins⟩ := (verify_iff ..).mp ok
  have count := ((primitive_iff ..).mp read).1
  rw [SortedRayRecords.word_size] at count
  let gs := gates c ks
  have len : gs.length=n := by rw [show gs.length=ks.length from gates_length ..]; omega
  let a (i : Fin n) := gs[i.val]'(by rw [len]; exact i.isLt)
  have same : List.ofFn a=gs := by
    apply List.ext_getElem
    · simpa using len.symm
    · intros; simp [a]
  refine ⟨a,?_,same ▸ windows⟩
  intro i
  change permits (ps.lookup i) (a i)
  cases h : ps.lookup i with
  | none => trivial
  | some s =>
    have wanted := pins ⟨i,s⟩ (AList.mem_lookup_iff.mp h)
    change (gs[i.val]?).map slot=some (readName s) at wanted
    simpa [permits,a,List.getElem?_eq_getElem (show i.val<gs.length by rw [len]; exact i.isLt)] using wanted

theorem short_ray_iff (ps : Pins n) (ws : List Window) (c : Fin 3) :
    feasible ps.lookup ws ↔ ∃ r, (mass r).size≤bitBound n (ws.length+ps.entries.length) ∧
      verify ps ws c r=true := by
  constructor
  · intro h
    obtain ⟨bs,_,ok⟩ := (certificate ps ws).mp h
    obtain ⟨r,_,size,validRead⟩ := from_certificate ps ws c bs ok
    exact ⟨r,size,(verify_iff ..).mpr validRead⟩
  · rintro ⟨r,_,ok⟩
    exact feasible_of_verify ps ws c r ok

end D5.S3.Geometry.AngularReadouts.SparsePinnedRay
