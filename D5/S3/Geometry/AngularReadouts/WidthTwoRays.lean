/- GID: D5/S3/Geometry/AngularReadouts/WidthTwoRays
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/WidthTwoRays
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: When both transverse coordinates are at most two, every accepted word consists of a corner run, one of five explicit residual words, and a central tail. -/
import D5.S3.Geometry.AngularReadouts.UnitWidthRay

namespace D5.S3.Geometry.AngularReadouts.WidthTwoRays
open BlueprintRayAddress ProjectiveRayTerminal CanonicalRayTerminal QuotientRayWalk
set_option autoImplicit false

/-- Shortest accepted word for each primitive residual direction. -/
def seed : Ray → Option Word
  | (1,1,1) => some []
  | (2,1,2) => some [0,3]
  | (2,2,1) => some [0,1]
  | (1,2,2) => some [0,2]
  | (3,2,2) => some [0,0,3,1]
  | _ => none

private def certificate (q : Ray) : Bool :=
  match seed q with
  | none => decide (content q≠1 ∨ (peel q=none ∧ ¬balanced q))
  | some w => decide (content q=1) && (List.range w.length).all (fun j => (primitiveRead j q).isNone) &&
      match walk w.length q with
      | none => false
      | some (v,p) => decide (v=w ∧ balanced p)

private theorem certified (q : Ray) (pos : positive q) (bx : q.1≤q.2.1+q.2.2)
    (byz : q.2.1≤2 ∧ q.2.2≤2) : certificate q=true := by
  have table : ∀ (x : Fin 5) (y z : Fin 3), positive (x.val,y.val,z.val) →
      x.val≤y.val+z.val → certificate (x.val,y.val,z.val)=true := by unfold positive; decide
  exact table ⟨q.1,by omega⟩ ⟨q.2.1,by omega⟩ ⟨q.2.2,by omega⟩ pos bx

def pad (n : ℕ) (w : Word) : Option Word :=
  if w.length≤n then some (w++List.replicate (n-w.length) 0) else none

theorem residual_read (n : ℕ) (q : Ray) (pos : positive q) (bx : q.1≤q.2.1+q.2.2)
    (byz : q.2.1≤2 ∧ q.2.2≤2) : primitiveRead n q=(seed q).bind (pad n) := by
  have cert := certified q pos bx byz
  cases e : seed q with
  | none =>
    simp only [certificate,e,decide_eq_true_eq] at cert
    rcases cert with bad|⟨wall,off⟩
    · simp [primitiveRead,bad]
    · cases n <;> simp [primitiveRead,observe,walk,wall,off]
  | some w =>
    simp only [certificate,e,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
    obtain ⟨⟨prim,short⟩,hit⟩ := cert
    by_cases fit : w.length≤n
    · cases h : walk w.length q with
      | none => simp [h] at hit
      | some out =>
        obtain ⟨v,p⟩ := out
        simp only [h,decide_eq_true_eq] at hit
        obtain ⟨vw,bal⟩ := hit
        subst v
        have endWalk := BinaryDepthReader.join w.length (n-w.length) q p w h
        rw [BinaryDepthReader.diagonal_walk _ _ bal, Nat.add_sub_of_le fit] at endWalk
        simp [primitiveRead,prim,observe,endWalk,bal,pad,fit]
    · have reject := short n (List.mem_range.mpr (by omega))
      simpa [Option.isNone_iff_eq_none,pad,fit] using reject

private theorem content_extend (q : Ray) (k : ℕ) : content (extend k q)=content q := by
  obtain ⟨x,y,z⟩ := q
  obtain ⟨v,hv⟩ := dvd_add (Nat.gcd_dvd_left y z) (Nat.gcd_dvd_right y z)
  change (x+k*(y+z)).gcd (y.gcd z)=x.gcd (y.gcd z)
  rw [hv,←Nat.mul_assoc,Nat.mul_comm k, Nat.mul_assoc,Nat.gcd_add_mul_left_left]

/-- Peeling a leading corner run preserves primitiveness and consumes exactly
    its length before any balanced terminal can occur. -/
theorem translate (q : Ray) (pos : positive q) (k n : ℕ) :
    primitiveRead n (extend k q)=
      if k≤n then (primitiveRead (n-k) q).map (List.replicate k 1 ++ ·) else none := by
  induction k generalizing n with
  | zero => simp [extend]
  | succ k ih =>
    obtain ⟨x,y,z⟩ := q
    obtain ⟨hx,hy,hz⟩ := pos
    change 0<x at hx
    change 0<y at hy
    change 0<z at hz
    let u := x+k*(y+z)
    have large : y+z<u+(y+z) := by dsimp [u]; omega
    have form : extend (k+1) (x,y,z)=(u+(y+z),y,z) := by simp [extend,u,Nat.succ_mul,Nat.add_assoc]
    have next : peel (extend (k+1) (x,y,z))=some (1,extend k (x,y,z)) := by
      rw [form]; simp [peel,hy.ne',hz.ne',large]; rfl
    cases n with
    | zero =>
      have off : ¬balanced (extend (k+1) (x,y,z)) := by rw [form]; simp only [balanced]; omega
      simp [primitiveRead,observe,walk,off]
    | succ n =>
      have recursive : primitiveRead (n+1) (extend (k+1) (x,y,z))=
          (primitiveRead n (extend k (x,y,z))).map (1 :: ·) := by
        simp only [primitiveRead,content_extend,UnitWidthRay.nextRead,next,Option.bind_some]
        split <;> rfl
      rw [recursive,ih]
      by_cases fit : k≤n <;> simp [fit,List.replicate_succ,Function.comp_def]

theorem normal_form (n : ℕ) (p : Ray) (pos : positive p) (byz : p.2.1≤2 ∧ p.2.2≤2) :
    primitiveRead n p =
      let k := ones p
      if k≤n then ((seed (remainder p)).bind (pad (n-k))).map (List.replicate k 1 ++ ·) else none := by
  have ⟨positiveRem,bound⟩ := residual p pos
  calc
    primitiveRead n p=primitiveRead n (extend (ones p) (remainder p)) := by rw [decomposition p pos]
    _=_ := by rw [translate _ positiveRem,residual_read _ _ positiveRem bound byz]

/-- The five families reuse the residual decoder. Their integer parameters
    advance the first coordinate in strides two, three or four. -/
def bases : List Ray := [(1,1,1),(2,1,2),(2,2,1),(1,2,2),(3,2,2)]

private theorem base_iff (q : Ray) (pos : positive q) (bx : q.1≤q.2.1+q.2.2)
    (byz : q.2.1≤2 ∧ q.2.2≤2) : (seed q).isSome ↔ q∈bases := by
  have finite : ∀ (x : Fin 5) (y z : Fin 3),
      (seed (x.val,y.val,z.val)).isSome ↔ (x.val,y.val,z.val)∈bases := by decide
  have := pos.1
  exact finite ⟨q.1,by omega⟩ ⟨q.2.1,by omega⟩ ⟨q.2.2,by omega⟩

open SparseSlotOrientations SparsePinnedRay BoxWitnessSearch IntervalTape IntervalBlueprintSlots in
theorem rectangle {n : ℕ} (ps : Pins n) (ws : List Window) (c : Fin 3) (X : ℕ) :
    rectangular ps ws c (X,2,2)=true ↔ ∃ q∈bases, ∃ k : ℕ,
      k+((seed q).getD []).length≤3*n ∧ (extend k q).1≤X ∧ verify ps ws c (extend k q)=true := by
  rw [accepts]
  constructor
  · rintro ⟨p,box,valid⟩
    obtain ⟨ks,rd,_,_⟩ := (verify_iff ..).mp valid
    have posEq := ((primitive_iff ..).mp rd).2
    have pos : positive p := posEq ▸ primitive_positive _ (encode_positive _)
    have lim : p.2.1≤2 ∧ p.2.2≤2 := box.2
    have normal := (normal_form (3*n) p pos lim).symm.trans rd
    dsimp only at normal
    split at normal <;> try contradiction
    cases seedEq : seed (remainder p) with
    | none => simp [seedEq] at normal
    | some w =>
      have len : w.length≤3*n-ones p := by
        by_contra short
        simp [seedEq,pad,short] at normal
      have member := (base_iff _ (residual p pos).1 (residual p pos).2 lim).mp (by simp [seedEq])
      exact ⟨_,member,ones p,by simp [seedEq]; omega,by simpa [decomposition p pos] using box.1,
        by simpa [decomposition p pos] using valid⟩
  · rintro ⟨q,hq,k,_,le,ok⟩
    have bounds : ∀ q∈bases, q.2.1≤2 ∧ q.2.2≤2 := by decide
    exact ⟨extend k q,⟨le,bounds q hq⟩,ok⟩

end D5.S3.Geometry.AngularReadouts.WidthTwoRays
