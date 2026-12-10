/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMeshBitBounds
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMeshBitBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prove a quartic output-size barrier for the complete unary mesh and a quadratic bound at fixed clause width. Transfer physical output length to tape time and bound the triangle writer linearly in emitted bits. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMeshEmitter
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidBitCost
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionWidth

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMeshBitBounds
open Complexity
open SAT (CNF encode)
open KleinOctantSATFirstTrueMeshEmitter (numbered intermediate emitMesh)
open KleinOctantSATFirstTrueSignedFile (word)
open KleinOctantSATFirstTrueSignedTable (table)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueProjectionLength (family row_size source_length)
open KleinOctantSATFirstTrueRowCounter (countRow)
set_option autoImplicit false

private theorem sizes (f : CNF) : let v := (table f).vertices; let m := (table f).rows; let p := m+2*v
    (numbered f).vertices=2*v+2*p+3 ∧ (numbered f).rows=5*p+3 := by
  change _+_+(_+_*2)*2+3=_ ∧ (_+_*2)*3+((_+_*2)*2+3)=_
  constructor <;> ring

theorem quartic_floor (k : ℕ) : let f := family k; let L := (encode f).length
    5*L^4 ≤ (word f).length := by
  let f := family k
  let A := numbered f
  let c : SAT.Clause := List.replicate (k+1) ⟨0,true⟩
  let r := (countRow c).1
  have cnt : 2*r=k*k+5*k+2 := row_size k
  have flatten : f.flatten.length=k+1 := by simp [f,family]
  have sum : (f.map fun c => (countRow c).1).sum=r := Nat.add_zero _
  have eq := KleinOctantSATFirstTrueSourceProjection.sizes_eq f
  have m := congrArg Prod.snd eq
  change (nameList f).length+(f.map (fun c => (countRow c).1)).sum+(2*(nameList f).length+f.flatten.length)=(table f).rows at m
  rw [sum,flatten] at m
  have v := congrArg Prod.fst eq
  change 2*(nameList f).length+f.flatten.length+((nameList f).length+f.length)=(table f).vertices at v
  rw [flatten] at v
  have edges := (sizes f).2
  change A.rows=5*((table f).rows+2*(table f).vertices)+3 at edges
  have dense : (3*k+6)^2≤4*A.rows := by nlinarith only [cnt,m,v,edges,Nat.zero_le (nameList f).length,Nat.zero_le k,Nat.zero_le f.length]
  have square := Nat.pow_le_pow_left dense 2
  have fileCost := KleinOctantSATBipyramidBitCost.quadratic_floor A
  change 84*A.rows^2≤(word f).length at fileCost
  change 5*(encode (family k)).length^4≤(word f).length
  rw [source_length]
  nlinarith only [square,fileCost,Nat.zero_le (A.rows^2)]

theorem time_floor (k : ℕ) (M : Machine) (t : ℕ) (b : Bool) (tape : Tape)
    (run : runInput M t (encode (family k))=some (b,tape)) (out : tape.output=word (family k)) :
    5*(encode (family k)).length^4≤(encode (family k)).length+2*t := by
  have cost := runInput_output_length_le M t _ (b,tape) run
  change tape.output.length≤_ at cost
  rw [out] at cost
  exact (quartic_floor k).trans cost

theorem width_bound (f : CNF) (w : ℕ) (h : ∀ c∈f, c.length≤w) : let L := (encode f).length
    (word f).length ≤ 24000*((w+12)*(L+1))^2 := by
  let L := (encode f).length
  let v := (table f).vertices
  let m := (table f).rows
  let d := (nameList f).length
  let n := f.flatten.length
  let b := (f.map (fun c => (countRow c).1)).sum
  have cnt := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at cnt
  change f.length+n≤L at cnt
  have q := (KleinOctantSATFirstTrueTable.graph_bounds f).2.2
  change (KleinOctantSATClauseFreeVariables.names f).card+f.length≤L at q
  have dn : d=(KleinOctantSATClauseFreeVariables.names f).card := by simp [d,KleinOctantSATFirstTrueVertexNumbers.sorted_names]
  rw [←dn] at q
  have vb : v≤4*L := (KleinOctantSATFirstTrueSignedTable.bounds f).1
  have edgeBound : b≤w*n := KleinOctantSATFirstTrueProjectionWidth.edges_of_width f w h
  have mb : d+b+(2*d+n)=m := congrArg Prod.snd (KleinOctantSATFirstTrueSourceProjection.sizes_eq f)
  have inc := Nat.mul_le_mul_left w (show n≤L by omega)
  let s := (w+12)*(L+1)
  have path : m+2*v+1 ≤ s := by dsimp [s]; nlinarith only [q,cnt,edgeBound,mb,vb,inc]
  have weight : v ≤ s := by omega
  have dims := sizes f
  change (numbered f).vertices=2*v+2*(m+2*v)+3 ∧ (numbered f).rows=5*(m+2*v)+3 at dims
  let A := numbered f
  have va : A.vertices≤5*s := by change (numbered f).vertices≤_; omega
  have ra : A.rows≤5*s := by change (numbered f).rows≤_; omega
  have pos : 1 ≤ s := by omega
  have cap := KleinOctantSATBipyramidFiles.file_length A
  have product := Nat.mul_le_mul ra (show A.vertices+6*A.rows≤35*s by omega)
  change (word f).length≤A.vertices+18*A.rows+2+36*A.rows*(A.vertices+6*A.rows) at cap
  change (word f).length≤24000*s^2
  nlinarith only [cap,product,va,ra,pos,Nat.mul_le_mul_left s pos]

/-- Repeating the single positive literal in separate clauses keeps the width one. -/
theorem unit_floor (n : ℕ) : let f : CNF := List.replicate n [⟨0,true⟩]
    (encode f).length=5*n+1 ∧ (∀ c∈f, c.length=1) ∧ 756*(encode f).length^2≤(word f).length := by
  let c : SAT.Clause := [⟨0,true⟩]
  let f := List.replicate n c
  have len (j : ℕ) : (encode (List.replicate j c)).length=5*j+1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ,SATBounds.encode_cons_length,ih]
      change 4+1+(5*j+1)=5*(j+1)+1
      omega
  have flat (j : ℕ) : (List.replicate j c).flatten.length=j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ,c] at *
  refine ⟨len n,?_,?_⟩
  · intro row mem
    have eq : row=c := (List.mem_replicate.mp mem).2
    rw [eq]; rfl
  · let v := (table f).vertices
    let A := numbered f
    have counts := congrArg Prod.fst (KleinOctantSATFirstTrueSourceProjection.sizes_eq f)
    change 2*(nameList f).length+f.flatten.length+((nameList f).length+f.length)=v at counts
    have nf : f.length=n := List.length_replicate
    have ff : f.flatten.length=n := flat n
    have h := (sizes f).2
    change A.rows=5*((table f).rows+2*v)+3 at h
    have lower : 3*(5*n+1)≤A.rows := by omega
    have squared := Nat.pow_le_pow_left lower 2
    have cap := KleinOctantSATBipyramidBitCost.quadratic_floor A
    change 84*A.rows^2≤(word f).length at cap
    change 756*(encode (List.replicate n c)).length^2≤(word f).length
    rw [len]
    nlinarith only [squared,cap]

theorem writer_steps (f : CNF) : ∃ t≤14*(emitMesh f).length+14, ∃ r,
    StackProgram.Exec KleinOctantSATBipyramidFileWriter.writer KleinOctantSATBipyramidFileWriter.writer.start
      (KleinOctantSATBipyramidFileWriter.initial (intermediate f)) t (true,r) ∧ r 0=emitMesh f := by
  rw [KleinOctantSATFirstTrueMeshEmitter.emit_eq,KleinOctantSATFirstTrueMeshEmitter.intermediate_eq]
  exact KleinOctantSATBipyramidBitCost.output_time (numbered f)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMeshBitBounds
