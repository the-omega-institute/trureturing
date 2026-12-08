/- GID: D5/S3/Geometry/AngularReadouts/ProjectiveBoxWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ProjectiveBoxWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A projective existential verifier omits the gcd test for any rectangular query; each accepted primitive ray has exactly the box-clipped number of positive multiples. -/
import D5.S3.Geometry.AngularReadouts.PackedRayBitBounds
import D5.S3.Geometry.AngularReadouts.ProjectiveDepthProfile

namespace D5.S3.Geometry.AngularReadouts.ProjectiveBoxWitness
open BlueprintRayAddress CanonicalRayTerminal ProjectiveRayTerminal BinaryDepthReader BinaryDepthWindows
open SparsePinnedRay SparseSlotOrientations PackedRayFrames IntervalTape IntervalBlueprintSlots IntervalSlotReader
open SortedRayRecords FreeSlotPolynomial
set_option autoImplicit false
variable {n : ℕ}

/-- Only the positive diagonal terminal is required of the compressed read. -/
def readProjective (depth : ℕ) (p : Ray) : Option Observation := ProjectiveDepthProfile.read depth p

theorem read_at (depth : ℕ) (p : Ray) : readProjective depth p = (do
  let o ← readAt depth p
  if balanced o.ray then some o else none) := ProjectiveDepthProfile.read_eq ..

theorem read_spec (depth : ℕ) (p : Ray) :
    (readProjective depth p).map (fun o => o.view.1)=observe depth p := by
  rw [read_at]
  unfold observe
  rw [← exact_read]
  cases readAt depth p with
  | none => rfl
  | some o => by_cases h : balanced o.ray <;> simp [h,Observation.view]

def check (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) : Bool :=
  match (readProjective (3*n) p).bind (gateRuns c) with
  | none => false
  | some rs => testRuns ps ws rs

theorem check_iff (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) :
    check ps ws c p=true ↔ ∃ ks : List Block, observe (3*n) p=some (word ks) ∧
      SlotCompletion.tests (gates c ks) ws ∧ ∀ x∈ps.entries,
        ((gates c ks)[x.1.val]?).map slot=some (readName x.2) := by
  rw [← read_spec]
  cases h : readProjective (3*n) p with
  | none => simp [check,h]
  | some o =>
    have parsed (ks : List Block) : o.view.1=word ks ↔ parse o.view.1=some ks :=
      ⟨fun e => e ▸ parse_word ks,parse_inverse _ _⟩
    simp only [Option.map_some,Option.some.injEq,parsed]
    have e := gates_exact c o
    cases hg : gateRuns c o <;> cases hk : parse o.view.1 <;>
      simp_all [check,testRuns,List.all_eq_true,gateAt_exact,PackedSlotQueries.tests_exact]

private theorem positive_of_direction (p r : Ray) (hr : positive r) (h : sameDirection p r) : positive p := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  have good : positive (scale a p) := e ▸ (show positive (scale b r) by simpa [positive,scale,hb] using hr)
  simpa [positive,scale,ha] using good

theorem native (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) :
    check ps ws c p=true ↔ ∃ q k, verify ps ws c q=true ∧ 0<k ∧ p=scale k q := by
  rw [check_iff]
  constructor
  · rintro ⟨ks,observed,win,pin⟩
    obtain ⟨len,dir⟩ := (observe_iff ..).mp observed
    have pos := positive_of_direction _ _ (encode_positive _) dir
    have prim := (direction_iff _ _ pos (encode_positive _)).mp dir
    exact ⟨primitive p,content p,(SparsePinnedRay.verify_iff ..).mpr ⟨ks,(primitive_iff ..).mpr ⟨len,prim⟩,win,pin⟩,
      Nat.gcd_pos_of_pos_left _ pos.1,(recover p).symm⟩
  · rintro ⟨q,k,ok,hk,rfl⟩
    obtain ⟨ks,read,win,pin⟩ := (SparsePinnedRay.verify_iff ..).mp ok
    have obs : observe (3*n) q=some (word ks) := by
      unfold primitiveRead at read; split at read <;> simp_all
    exact ⟨ks,by rwa [observe_scale _ _ _ hk],win,pin⟩

/-- Each witness consists of three coordinate fields sized by their respective input caps. -/
theorem decision (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) :
    BoxWitnessSearch.rectangular ps ws c box=true ↔
      ∃ x : Fin (box.1+1), ∃ y : Fin (box.2.1+1), ∃ z : Fin (box.2.2+1),
        check ps ws c (x.val,y.val,z.val)=true := by
  rw [BoxWitnessSearch.accepts]
  constructor
  · rintro ⟨p,h,ok⟩
    exact ⟨⟨p.1,by have := h.1; omega⟩,⟨p.2.1,by have := h.2.1; omega⟩,
      ⟨p.2.2,by have := h.2.2; omega⟩,(native ..).mpr ⟨p,1,ok,by decide,by simp [scale]⟩⟩
  · rintro ⟨x,y,z,h⟩
    obtain ⟨q,k,ok,pos,eq⟩ := (native ..).mp h
    have le (t : ℕ) : t≤k*t := by simpa using Nat.mul_le_mul_right t pos
    have inside : (x.val,y.val,z.val)≤box :=
      ⟨Nat.le_of_lt_succ x.isLt,Nat.le_of_lt_succ y.isLt,Nat.le_of_lt_succ z.isLt⟩
    rw [eq] at inside
    exact ⟨q,le_trans (show q ≤ scale k q from ⟨le _,le _,le _⟩) inside,ok⟩

def multiplicity (box q : Ray) := min (box.1/q.1) (min (box.2.1/q.2.1) (box.2.2/q.2.2))

theorem scaling_fits (box q : Ray) (pos : positive q) (k : ℕ) :
    scale k q≤box ↔ k ≤ multiplicity box q := by
  change k*q.1≤box.1 ∧ k*q.2.1≤box.2.1 ∧ k*q.2.2≤box.2.2 ↔ _
  simp only [multiplicity,le_min_iff,Nat.le_div_iff_mul_le pos.1,Nat.le_div_iff_mul_le pos.2.1,
    Nat.le_div_iff_mul_le pos.2.2]

/-- Count points whose primitive representative is a fixed accepted q. -/
theorem count (ps : Pins n) (ws : List Window) (c : Fin 3) (box q : Ray) (ok : verify ps ws c q=true) :
    ((Finset.Iic box).filter (fun p => check ps ws c p=true ∧ primitive p=q)).card=multiplicity box q := by
  classical
  obtain ⟨ks,read,_,_⟩ := (SparsePinnedRay.verify_iff ..).mp ok
  obtain ⟨_,eq⟩ := (primitive_iff ..).mp read
  have pos : positive q := eq ▸ primitive_positive _ (encode_positive _)
  have fixed : primitive q=q := by
    have one : content q=1 := eq ▸ primitive_content _ (encode_positive _)
    simp [primitive,one]
  let M := multiplicity box q
  have set_eq : (Finset.Iic box).filter (fun p => check ps ws c p=true ∧ primitive p=q)=
      (Finset.Icc 1 M).image (fun k => scale k q) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Iic,Finset.mem_image,Finset.mem_Icc]
    constructor
    · rintro ⟨inside,yes,prim⟩
      obtain ⟨r,k,good,hk,rfl⟩ := (native ..).mp yes
      obtain ⟨bs,read',_,_⟩ := (SparsePinnedRay.verify_iff ..).mp good
      have one : content r=1 := by unfold primitiveRead at read'; split at read' <;> simp_all
      rw [primitive_scale _ hk,show primitive r=r by simp [primitive,one]] at prim
      subst r
      exact ⟨k,⟨hk,(scaling_fits _ _ pos k).mp inside⟩,rfl⟩
    · rintro ⟨k,⟨hk,le⟩,rfl⟩
      exact ⟨(scaling_fits _ _ pos k).mpr le,(native ..).mpr ⟨q,k,ok,hk,rfl⟩,
        (primitive_scale k hk q).trans fixed⟩
  rw [set_eq,Finset.card_image_of_injective]
  · simp [M]
  · intro a b eq
    exact Nat.eq_of_mul_eq_mul_right pos.1 (congrArg Prod.fst eq)

end D5.S3.Geometry.AngularReadouts.ProjectiveBoxWitness
