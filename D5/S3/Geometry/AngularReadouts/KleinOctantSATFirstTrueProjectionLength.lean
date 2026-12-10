/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueProjectionLength
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueProjectionLength
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the exact unary bit length of the block projection and exhibit linear-size one-clause inputs that attain quadratic output growth. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionBlocks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionLength
open Complexity.SAT
open KleinOctantSATFirstTrueProjectionBlocks (blocks choice palette repeatFields assembleBlocks directory_eq)
open KleinOctantSATFirstTrueProjectionDirectory (directory)
open KleinOctantSATFirstTrueSourceProjection (sizes)
open KleinOctantSATFirstTrueVertexNumbers (nameList occursName)
open KleinOctantSATFirstTrueRowCounter (countRow scan probe)
set_option autoImplicit false

abbrev bits := writeValues writeNat
theorem bits_append (xs ys : List ℕ) : bits (xs++ys)=bits xs++bits ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bits,writeValues] at ih ⊢; rw [ih]
theorem bits_repeat (n : ℕ) (pat : List ℕ) : bits (repeatFields n pat)=(List.replicate n (bits pat)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatFields,List.replicate_succ,List.flatten_cons,bits_append]; rw [←ih]; rfl

private theorem length_repeat (n : ℕ) (pat : List ℕ) : (bits (repeatFields n pat)).length=n*(bits pat).length := by
  rw [bits_repeat]
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,Nat.add_comm]
private theorem length_names (ns : List ℕ) : (bits (ns.flatMap choice)).length=(ns.map (fun x => 15+4*x)).sum := by
  induction ns with
  | nil => rfl
  | cons x ns ih =>
    rw [List.flatMap_cons,bits_append,List.length_append,ih]
    simp [choice,bits,writeValues]; omega

theorem block_length (ns : List ℕ) (m q e : ℕ) : let v := 2*ns.length+m+q; let p := e+2*v
    (bits (blocks ns m q e)).length=(ns.map (fun x => 15+4*x)).sum+5*m+6*q+5*v+192*p+120 := by
  simp only [blocks,bits_append,List.length_append,length_repeat,length_names]
  change _+m*5+q*6+(2*ns.length+m+q)*5+_ *6+12+_ *6=_
  ring

/-- One nonempty clause of repeated copies of variable zero. The input still records each occurrence. -/
def family (k : ℕ) : CNF := [List.replicate (k+1) (⟨0,true⟩ : Literal)]
private abbrev x : Literal := ⟨0,true⟩

private theorem reps (k j e t : ℕ) :
    2*(scan (List.replicate k x) [x] j e t).1+k=2*e+2*k*j+k*k+4*k := by
  induction k generalizing j e t with
  | zero => simp [scan]
  | succ k ih =>
    have h := ih (j+1) (e+j+2) (t+1)
    rw [List.replicate_succ,scan]
    change 2*(scan (List.replicate k x) [x] (j+1) (e+j+2) (t+1)).1+(k+1)=_
    nlinarith only [h]

private theorem row_size (k : ℕ) : 2*(countRow (List.replicate (k+1) x)).1=k*k+5*k+2 := by
  have h := reps k 1 1 0
  simp only [countRow,List.replicate_succ,scan]
  change 2*(scan (List.replicate k x) [x] 1 1 0).1=_
  omega

theorem source_length (k : ℕ) : (encode (family k)).length=3*k+6 := by
  have clause (n : ℕ) : (encodeClause (List.replicate n x)).length=3*n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,Complexity.SATBounds.encodeClause_cons_length,ih]; simp; omega
  simp only [family,Complexity.SATBounds.encode_cons_length,clause,Complexity.SATBounds.encode_nil_length]
  omega

private theorem only_name (k : ℕ) : nameList (family k)=[0] := by
  have test (v : ℕ) : occursName (family k) v=decide (0=v) := by
    cases v <;> simp [family,occursName,List.replicate_succ]
  unfold nameList
  rw [source_length]
  rw [funext test]
  have go (s n : ℕ) (hs : 0<s) : ((List.range' s n).filter (fun v => decide (0=v)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have := (List.mem_range'_1.mp ha).1
    simp [show 0≠a by omega]
  rw [List.range_eq_range',show 3*k+6=(3*k+5)+1 by omega,List.range'_succ]
  simp [go]

theorem family_length (k : ℕ) : (directory (family k)).length=96*k^2+1066*k+3057 := by
  rw [←directory_eq]
  have len : (family k).flatten.length=k+1 := by simp [family]
  let r := (countRow (List.replicate (k+1) x)).1
  have rows : ((family k).map (fun c => (countRow c).1)).sum=r := Nat.add_zero _
  have sz : (family k).length=1 := rfl
  simp only [assembleBlocks,only_name,len,sizes,rows,sz,block_length,List.length_cons,List.length_nil]
  have cnt : 2*r=k*k+5*k+2 := row_size k
  change 15+5*(k+1)+6*2+5*(2*1+(k+1)+2)+192*(1+r+(2*1+(k+1))+2*(2*1+(k+1)+2))+120=_
  nlinarith only [cnt]

theorem quadratic_witness (k : ℕ) :
    10*(encode (family k)).length^2 ≤ (directory (family k)).length := by
  rw [source_length,family_length]; nlinarith only [Nat.zero_le k,Nat.zero_le (k^2)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionLength
