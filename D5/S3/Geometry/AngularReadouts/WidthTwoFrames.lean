/- GID: D5/S3/Geometry/AngularReadouts/WidthTwoFrames
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/WidthTwoFrames
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Regroup each width-two ray into a counted head, at most two transition gates, and a central suffix, preserving arbitrary pins and windows. -/
import D5.S3.Geometry.AngularReadouts.WidthTwoRays

namespace D5.S3.Geometry.AngularReadouts.WidthTwoFrames
open BlueprintRayAddress ProjectiveRayTerminal QuotientRayWalk IntervalBlueprintSlots SortedRayRecords
open WidthTwoRays IntervalSlotReader SparsePinnedRay SparseSlotOrientations FreeSlotPolynomial IntervalTape
set_option autoImplicit false

def core (q : Ray) := (seed q).getD []
def boundary (q : Ray) (r : Fin 3) : List Block :=
  let ds := List.replicate r.val 1 ++ core q
  (parse (ds ++ List.replicate ((3-ds.length%3)%3) 0)).getD []

private theorem shape : ∀ q∈bases, ∀ r : Fin 3,
    let b := boundary q r
    b.length≤2 ∧ 3*b.length=(r.val+(core q).length+2)/3*3 ∧
    word b=List.replicate r.val 1 ++ core q ++ List.replicate (3*b.length-r.val-(core q).length) 0 := by decide

def middle (q : Ray) (r : Fin 3) (c : Fin 3) := gates c (boundary q r)
theorem short (q : Ray) (hq : q∈bases) (r c : Fin 3) : (middle q r c).length≤2 := by
  rw [middle,gates_length]; exact (shape q hq r).1

def headGate (c : Fin 3) := (frameRead c (1,1,1)).1

def tape (n k : ℕ) (h : Gate) (mid : List Gate) :=
  List.replicate k h ++ mid ++ List.replicate (n-k-mid.length) 63

def surround (b : List Block) (n k : ℕ) :=
  List.replicate k ((1,1,1) : Block) ++ b ++ List.replicate (n-k-b.length) (0,0,0)

/-- The transition absorbs the partial frame on either side of the residual word. -/
theorem surround_word (w : Word) (b : List Block) (n k r : ℕ)
    (size : b.length=(r+w.length+2)/3)
    (shape : word b=List.replicate r 1 ++ w ++ List.replicate (3*b.length-r-w.length) 0)
    (fit : 3*k+r+w.length≤3*n) :
    List.replicate (3*k+r) 1 ++ (w ++ List.replicate (3*n-(3*k+r)-w.length) 0)=
      word (surround b n k) := by
  have add (l t : List Block) : word (l++t)=word l++word t := List.flatMap_append
  simp only [surround,add,UnitWidthRay.copies,shape,List.append_assoc]
  have zeros : 3*n-(3*k+r)-w.length=(3*b.length-r-w.length)+3*(n-k-b.length) := by omega
  simp only [zeros,List.replicate_add,List.append_assoc]

theorem fits (q : Ray) (hq : q∈bases) (r : Fin 3) (n k : ℕ) (c : Fin 3)
    (fit : 3*k+r.val+(core q).length≤3*n) : k+(middle q r c).length≤n := by
  have ar := (shape q hq r).2.1
  rw [middle,gates_length]
  omega

private theorem reads (q : Ray) (hq : q∈bases) (r : Fin 3) (n k : ℕ)
    (fit : 3*k+r.val+(core q).length≤3*n) :
    primitiveRead (3*n) (extend (3*k+r.val) q)=some (word (surround (boundary q r) n k)) := by
  have data : ∀ q∈bases, positive q ∧ q.1≤q.2.1+q.2.2 ∧ (q.2.1≤2 ∧ q.2.2≤2) ∧ seed q=some (core q) := by
    unfold positive; decide
  obtain ⟨pos,bx,byz,found⟩ := data q hq
  rw [translate q pos,ite_eq_left (by omega),residual_read _ _ pos bx byz,found]
  simp only [Option.bind_some,pad,ite_eq_left (by omega : (core q).length≤3*n-(3*k+r.val)),
    Option.map_some,Option.some.injEq]
  exact surround_word _ _ _ _ _ (by have := (shape q hq r).2.1; omega) (shape q hq r).2.2 fit

theorem surround_gates (b : List Block) (n k : ℕ) (c : Fin 3) :
    gates c (surround b n k)=tape n k (headGate c) (gates c b) := by
  have hold : ∀ c : Fin 3, (frameRead c (1,1,1)).2=c ∧ frameRead c (0,0,0)=(63,c) := by decide
  have front (m : ℕ) (bs : List Block) : gates c (List.replicate m (1,1,1) ++ bs)=
      List.replicate m (headGate c) ++ gates c bs := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,headGate,gates,(hold c).1,ih]
  have centers (m : ℕ) (v : Fin 3) : gates v (List.replicate m (0,0,0))=List.replicate m 63 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,gates,(hold v).2,ih]
  have back (bs : List Block) (m : ℕ) (v : Fin 3) :
      gates v (bs++List.replicate m (0,0,0))=gates v bs++List.replicate m 63 := by
    induction bs generalizing v with
    | nil => simp [gates,centers]
    | cons b bs ih => simp [gates,ih]
  simp only [surround,List.append_assoc,front,back,tape,gates_length]

theorem tests_of_read {n : ℕ} (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray)
    (b : List Block) (k : ℕ) (seen : primitiveRead (3*n) p=some (word (surround b n k))) :
    verify ps ws c p=true ↔
      let gs := tape n k (headGate c) (gates c b)
      SlotCompletion.tests gs ws ∧ ∀ t∈ps.entries, (gs[t.1.val]?).map slot=some (readName t.2) := by
  rw [verify_iff]
  constructor
  · rintro ⟨bs,other,pass,pins⟩
    have hw := Option.some.inj (other.symm.trans seen)
    have eq := Option.some.inj ((parse_word bs).symm.trans ((congrArg parse hw).trans (parse_word _)))
    subst bs
    exact surround_gates b n k c ▸ And.intro pass pins
  · rintro ⟨pass,pins⟩
    exact ⟨_,seen,surround_gates b n k c ▸ pass,surround_gates b n k c ▸ pins⟩

theorem tests_iff {n : ℕ} (ps : Pins n) (ws : List Window) (c : Fin 3) (q : Ray) (hq : q∈bases)
    (r : Fin 3) (k : ℕ) (fit : 3*k+r.val+(core q).length≤3*n) :
    verify ps ws c (extend (3*k+r.val) q)=true ↔
      let gs := tape n k (headGate c) (middle q r c)
      SlotCompletion.tests gs ws ∧ ∀ t∈ps.entries, (gs[t.1.val]?).map slot=some (readName t.2) :=
  tests_of_read ps ws c _ _ _ (reads q hq r n k fit)

end D5.S3.Geometry.AngularReadouts.WidthTwoFrames
