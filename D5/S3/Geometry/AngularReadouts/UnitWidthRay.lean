/- GID: D5/S3/Geometry/AngularReadouts/UnitWidthRay
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitWidthRay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a rectangle with its last two bounds equal to one, every accepted primitive word consists of a run of first corners followed by a central tail. -/
import D5.S3.Geometry.AngularReadouts.RectangularRayQueries

namespace D5.S3.Geometry.AngularReadouts.UnitWidthRay
open BlueprintRayAddress ProjectiveRayTerminal CanonicalRayTerminal
open IntervalBlueprintSlots SortedRayRecords SparsePinnedRay IntervalSlotReader
open SparseSlotOrientations IntervalTape BoxWitnessSearch FreeSlotPolynomial
set_option autoImplicit false

private theorem nextRead (n : ℕ) (p : Ray) :
    observe (n+1) p=(peel p).bind (fun v => (observe n v.2).map (v.1 :: ·)) := by
  unfold observe
  rw [walk]
  cases h : peel p with
  | none => rfl
  | some x =>
    obtain ⟨d,q⟩ := x
    cases t : walk n q with
    | none => simp [t]
    | some v =>
      obtain ⟨w,r⟩ := v
      by_cases hb : balanced r <;> simp [t,hb]

def raw (n k : ℕ) : Word := List.replicate k 1 ++ List.replicate (n-k) 0

private theorem center (n : ℕ) : observe n (1,1,1)=some (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nextRead,show peel (1,1,1)=some (0,(1,1,1)) by decide]
    simp [ih,List.replicate_succ]

theorem read_line (n x : ℕ) (w : Word) : primitiveRead n (x,1,1)=some w ↔
    ∃ k≤n, x=2*k+1 ∧ w=raw n k := by
  simp only [primitiveRead,content,Nat.gcd_one_right,Nat.gcd_self,ite_true]
  induction n generalizing x w with
  | zero =>
    cases x with
    | zero => simp [observe,walk,balanced,raw]
    | succ x =>
      cases x with
      | zero => simp [observe,walk,balanced,raw,eq_comm]
      | succ x => simp [observe,walk,balanced,raw]
  | succ n ih =>
    match x with
    | 0 | 2 =>
      rw [nextRead,show peel (_,1,1)=none by decide]
      simp only [Option.bind_none,reduceCtorEq]
      constructor
      · exact False.elim
      · rintro ⟨k,_,hk,_⟩; omega
    | 1 =>
      rw [center]
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨0,Nat.zero_le _,rfl,by simp [raw]⟩
      · rintro ⟨k,_,hk,rfl⟩
        obtain rfl : k=0 := by omega
        simp [raw]
    | x+3 =>
      have peelEq : peel (x+3,1,1)=some (1,(x+1,1,1)) := by
        simp [peel]
      rw [nextRead,peelEq]
      simp only [Option.bind_some,Option.map_eq_some_iff]
      constructor
      · rintro ⟨ds,ok,rfl⟩
        obtain ⟨k,le,hx,rfl⟩ := (ih _ _).mp ok
        exact ⟨k+1,by omega,by omega,by simp [raw,List.replicate_succ]⟩
      · rintro ⟨k,le,hx,rfl⟩
        obtain _|k := k
        · omega
        exact ⟨raw n k,(ih _ _).mpr ⟨k,by omega,by omega,rfl⟩,by simp [raw,List.replicate_succ]⟩

/-- k complete corner frames, optionally one mixed frame, then centres. -/
def blocks (n k r : ℕ) : List Block :=
  List.replicate k (1,1,1) ++ (if r=0 then [] else [if r=1 then (1,0,0) else (1,1,0)]) ++
    List.replicate (n-k-(if r=0 then 0 else 1)) (0,0,0)

private theorem copies (d : Fin 4) (n : ℕ) : word (List.replicate n (d,d,d))=List.replicate (3*n) d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,show word ((d,d,d)::List.replicate n (d,d,d))=d::d::d::word (List.replicate n (d,d,d)) by rfl,ih,Nat.mul_succ]
    rfl

theorem word_blocks (n k r : ℕ) (hr : r<3) (hk : 3*k+r≤3*n) :
    word (blocks n k r)=raw (3*n) (3*k+r) := by
  have split (xs ys : List Block) : word (xs++ys)=word xs++word ys := List.flatMap_append
  interval_cases r <;> simp only [blocks,split,copies,raw,reduceCtorEq,ite_true,ite_false,
    Nat.add_zero,Nat.sub_zero,List.append_nil]
  · rw [Nat.mul_sub_left_distrib]
  · rw [show 3*n-(3*k+1)=2+3*(n-k-1) by omega]
    simp [List.replicate_add,word,digits,List.append_assoc]
  · rw [show 3*n-(3*k+2)=1+3*(n-k-1) by omega]
    simp [List.replicate_add,word,digits,List.append_assoc]

theorem witness {n : ℕ} (ps : Pins n) (ws : List Window) (X : ℕ) (c : Fin 3) :
    rectangular ps ws c (X,1,1)=true ↔ ∃ k r : ℕ, r<3 ∧ 3*k+r≤3*n ∧ 2*(3*k+r)+1≤X ∧
      let gs := gates c (blocks n k r)
      SlotCompletion.tests gs ws ∧ ∀ t∈ps.entries, (gs[t.1.val]?).map slot=some (readName t.2) := by
  rw [accepts]
  constructor
  · rintro ⟨p,le,ok⟩
    obtain ⟨ks,rd,pass,pins⟩ := (verify_iff ..).mp ok
    obtain ⟨_,eq⟩ := (primitive_iff ..).mp rd
    have pos := eq ▸ primitive_positive _ (encode_positive (word ks))
    have ypos := pos.2.1
    have zpos := pos.2.2
    obtain ⟨x,y,z⟩ := p
    change x≤X ∧ y≤1 ∧ z≤1 at le
    obtain rfl : y=1 := by change 0<y at ypos; omega
    obtain rfl : z=1 := by change 0<z at zpos; omega
    obtain ⟨s,hs,hx,hw⟩ := (read_line ..).mp rd
    let k := s/3
    let r := s%3
    have decomp : 3*k+r=s := by dsimp [k,r]; omega
    have wordEq := word_blocks n k r (by dsimp [r]; omega) (by omega)
    rw [decomp,←hw] at wordEq
    have same := Option.some.inj ((parse_word (blocks n k r)).symm.trans
      ((congrArg parse wordEq).trans (parse_word ks)))
    exact ⟨k,r,by dsimp [r]; omega,by omega,by omega,same ▸ pass,same ▸ pins⟩
  · rintro ⟨k,r,hr,hk,fit,pass,pins⟩
    refine ⟨(2*(3*k+r)+1,1,1),⟨fit,le_rfl,le_rfl⟩,(verify_iff ..).mpr ⟨blocks n k r,?_,pass,pins⟩⟩
    exact (read_line ..).mpr ⟨3*k+r,hk,rfl,word_blocks n k r hr hk⟩

end D5.S3.Geometry.AngularReadouts.UnitWidthRay
