/- GID: D5/S3/Geometry/AngularReadouts/SortedRayRecords
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SortedRayRecords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two fixed native corner steps put every positive ray in one strict coordinate chamber; sorted triples then encode entire gate records injectively and preserve rational witness weights. -/
import D5.S3.Geometry.AngularReadouts.BlueprintAxisInformation
import D5.S3.Geometry.AngularReadouts.TetrahedralFanWindows

namespace D5.S3.Geometry.AngularReadouts.SortedRayRecords
open BlueprintRayAddress BlueprintAxisInformation IntervalBlueprintSlots IntervalSlotReader
open FreeSlotPrefixSum IntervalTape SlotCompletion
set_option autoImplicit false

def header (p : Ray) := lift 1 (lift 2 p)
def sortedRay (p : Ray) := key (header p)

/-- Ordering is forced before the payload is inspected. -/
theorem chamber (p : Ray) (hp : positive p) :
    (header p).2.2 < (header p).2.1 ∧ (header p).2.1 < (header p).1 ∧
    axes (sortedRay p) 5 = header p ∧ mass (sortedRay p) ≤ 4*mass p := by
  obtain ⟨x,y,z⟩ := p
  simp only [positive] at hp
  simp [header,sortedRay,key,lift,axes,mass,Prod.ext_iff]
  omega

/-- The two geometric header digits precede the arithmetic frame register. -/
def removeHeader (s : Ray) : Option Ray := do
  let (d,q) ← peel (axes s 5)
  if d ≠ 1 then none else
    let (e,p) ← peel q
    if e=2 then some p else none

theorem remove_sorted (p : Ray) (hp : positive p) : removeHeader (sortedRay p)=some p := by
  rw [removeHeader,(chamber p hp).2.2.1]
  simp [header,peel_lift 1 _ (lift_positive 2 p hp),peel_lift 2 _ hp,scale]

def blocksFor : Fin 3 → List Gate → List Block
  | _, [] => []
  | c, g::gs =>
    let k := fromGate c g
    k :: blocksFor (frameRead c k).2 gs

theorem gates_blocksFor (c : Fin 3) (gs : List Gate) : gates c (blocksFor c gs)=gs := by
  induction gs generalizing c with
  | nil => rfl
  | cons g gs ih =>
    have inverse : ∀ (c : Fin 3) (g : Gate), (frameRead c (fromGate c g)).1=g := by decide
    simp [blocksFor,gates,inverse,ih]

theorem word_size (ks : List Block) : (word ks).length=3*ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change (digits k ++ word ks).length=3*(ks.length+1)
    rw [List.length_append,ih]; simp [digits]; omega

def parse : Word → Option (List Block)
  | [] => some []
  | a::b::c::ds => (parse ds).map ((a,b,c) :: ·)
  | _ => none

theorem parse_word (ks : List Block) : parse (word ks)=some ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change (parse (word ks)).map (k :: ·)=some (k::ks)
    rw [ih]; rfl

theorem parse_inverse (ds : Word) (ks : List Block)
    (h : parse ds=some ks) : ds=word ks := by
  induction ds using parse.induct generalizing ks with
  | case1 => cases h; rfl
  | case2 a b c ds ih =>
    obtain ⟨tail,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ih tail ok]; rfl
  | case3 ds nonempty short =>
    match ds with
    | [] => exact (nonempty rfl).elim
    | [_] | [_,_] => contradiction
    | a::b::c::rest => exact (short a b c rest rfl).elim

def archive (c : Fin 3) (gs : List Gate) := sortedRay (encode (word (blocksFor c gs)))

def readGates (n : ℕ) (c : Fin 3) (p : Ray) : Option (List Gate) := do
  let ds ← read (3*n) p
  let ks ← parse ds
  return gates c ks

def replay (n : ℕ) (c : Fin 3) (s : Ray) := (removeHeader s).bind (readGates n c)

theorem size (c : Fin 3) (gs : List Gate) :
    (word (blocksFor c gs)).length=3*gs.length := by
  rw [word_size,← gates_length (blocksFor c gs) c,gates_blocksFor]

theorem read_encoded (c : Fin 3) (gs : List Gate) :
    readGates gs.length c (encode (word (blocksFor c gs)))=some gs := by
  let ds := word (blocksFor c gs)
  have native : read (3*gs.length) (encode ds)=some ds := by
    rw [← size c gs]
    simpa [scale] using read_scaled ds 1 (by decide)
  simp [readGates,← show ds = word (blocksFor c gs) from rfl,
    native,ds,parse_word,gates_blocksFor]

theorem roundtrip (c : Fin 3) (gs : List Gate) :
    replay gs.length c (archive c gs)=some gs := by
  simp [replay,archive,remove_sorted _ (encode_positive _),read_encoded]

theorem size_bound (c : Fin 3) (gs : List Gate) :
    mass (archive c gs) ≤ 12*2^(3*gs.length) := by
  apply (chamber _ (encode_positive _)).2.2.2.trans
  have h := short_witness (word (blocksFor c gs))
  rw [size] at h
  omega

variable {n : ℕ}
private def store (c : Fin 3) (a : Fin n → Gate) := archive c (List.ofFn a)

private theorem lookup (c : Fin 3) (a : Fin n → Gate) :
    replay n c (store c a)=some (List.ofFn a) := by simpa [store] using roundtrip c (List.ofFn a)

private theorem unique (c : Fin 3) : Function.Injective (store (n:=n) c) := by
  intro a b eq
  have same := congrArg (replay n c) eq
  rw [lookup,lookup] at same
  exact List.ofFn_injective (Option.some.inj same)

/-- Each canonical sorted ray contributes once. Any additional conditions
    on the replayed gate list, including zero weights, are permitted. -/
theorem sum_sorted {R : Type*} [AddCommMonoid R] (c : Fin 3) (v : List Gate → R)
    (records : Finset (Fin n → Gate)) :
    ∑ p ∈ records.image (store c), ((replay n c p).map v).getD 0 =
      ∑ a ∈ records, v (List.ofFn a) := by
  rw [Finset.sum_image (unique c).injOn]
  simp [lookup]

open scoped Classical in
/-- The guarded rational polynomial can be summed directly over sorted
    integer triples, using one canonical address per original gate list. -/
theorem sorted_polynomial (m : ℕ) (ws : List Window) (c : Fin 3) :
    let n := 3*m
    let checks := SlotVisibleFrame.compile m ws
    let value := fun gs : List Gate => if tests gs checks then
      SlotWeightFilter.term (List.ofFn (fun i : Fin n => fun s =>
        MvPolynomial.X (R:=ℚ) (i,FreeSlotPolynomial.name s))) (gs.map slot) else 0
    FreeSlotPolynomial.unrestricted n checks =
      ∑ p ∈ Finset.univ.image (store (n:=n) c), ((replay n c p).map value).getD 0 := by
  classical
  dsimp only
  rw [sum_sorted,TetrahedralFanWindows.fan_polynomial]
  apply Finset.sum_congr rfl
  intro a _
  rw [TetrahedralFanWindows.fan_witness,List.map_ofFn,term_fn]
  rfl

end D5.S3.Geometry.AngularReadouts.SortedRayRecords
