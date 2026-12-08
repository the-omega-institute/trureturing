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

private def frames (q : Ray) (r : Fin 3) (n k : ℕ) :=
  List.replicate k ((1,1,1) : Block) ++ boundary q r ++ List.replicate (n-k-(boundary q r).length) (0,0,0)

theorem fits (q : Ray) (hq : q∈bases) (r : Fin 3) (n k : ℕ) (c : Fin 3)
    (fit : 3*k+r.val+(core q).length≤3*n) : k+(middle q r c).length≤n := by
  have ar := (shape q hq r).2.1
  rw [middle,gates_length]
  omega

private theorem reads (q : Ray) (hq : q∈bases) (r : Fin 3) (n k : ℕ)
    (fit : 3*k+r.val+(core q).length≤3*n) :
    primitiveRead (3*n) (extend (3*k+r.val) q)=some (word (frames q r n k)) := by
  have data : ∀ q∈bases, positive q ∧ q.1≤q.2.1+q.2.2 ∧ (q.2.1≤2 ∧ q.2.2≤2) ∧ seed q=some (core q) := by
    unfold positive; decide
  obtain ⟨pos,bx,byz,found⟩ := data q hq
  rw [translate q pos,ite_eq_left (by omega),residual_read _ _ pos bx byz,found]
  simp only [Option.bind_some,pad,ite_eq_left (by omega : (core q).length≤3*n-(3*k+r.val)),
    Option.map_some,Option.some.injEq]
  have add (l t : List Block) : word (l++t)=word l++word t := List.flatMap_append
  have ar := (shape q hq r).2.1
  simp only [frames,add,UnitWidthRay.copies,(shape q hq r).2.2,List.append_assoc]
  have zeros : 3*n-(3*k+r.val)-(core q).length=
      (3*(boundary q r).length-r.val-(core q).length)+3*(n-k-(boundary q r).length) := by omega
  simp only [zeros,List.replicate_add,List.append_assoc]

private theorem read_gates (q : Ray) (r : Fin 3) (n k : ℕ) (c : Fin 3) :
    gates c (frames q r n k)=tape n k (headGate c) (middle q r c) := by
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
  simp only [frames,List.append_assoc,front,back,tape,middle,gates_length]

theorem tests_iff {n : ℕ} (ps : Pins n) (ws : List Window) (c : Fin 3) (q : Ray) (hq : q∈bases)
    (r : Fin 3) (k : ℕ) (fit : 3*k+r.val+(core q).length≤3*n) :
    verify ps ws c (extend (3*k+r.val) q)=true ↔
      let gs := tape n k (headGate c) (middle q r c)
      SlotCompletion.tests gs ws ∧ ∀ t∈ps.entries, (gs[t.1.val]?).map slot=some (readName t.2) := by
  rw [verify_iff]
  have seen := reads q hq r n k fit
  constructor
  · rintro ⟨bs,other,pass,pins⟩
    have hw := Option.some.inj (other.symm.trans seen)
    have eq := Option.some.inj ((parse_word bs).symm.trans ((congrArg parse hw).trans (parse_word _)))
    subst bs
    exact read_gates q r n k c ▸ And.intro pass pins
  · rintro ⟨pass,pins⟩
    exact ⟨_,seen,read_gates q r n k c ▸ pass,read_gates q r n k c ▸ pins⟩

end D5.S3.Geometry.AngularReadouts.WidthTwoFrames
