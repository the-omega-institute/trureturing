/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantLiteralRows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantLiteralRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Incidence rows are written in the physical order of the dense binary file. The literal marker updates the row for any previously seen literals, including repeated and opposite signs. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantLiteralMark

namespace D5.S3.Geometry.AngularReadouts.KleinOctantLiteralRows
set_option autoImplicit false
open Complexity StackProgram KleinOctantLiteralMark KleinOctantLiteralListReduction
open KleinOctantBinaryFrame KleinOctantBinaryCNF KleinOctantMixedClausePairs

def bit (c : SAT.Clause) (j : ℕ) (p : Bool) := decide ((⟨j,p⟩ : SAT.Literal)∈c)

def cells (c : SAT.Clause) : ℕ → ℕ → Word
  | 0, _ => []
  | n+1, s => bit c s false::bit c s true::cells c n (s+1)

theorem length_cells (c : SAT.Clause) (n s : ℕ) : (cells c n s).length=2*n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [cells,ih]; omega

private theorem split (c : SAT.Clause) (a b s : ℕ) :
    cells c (a+b) s=cells c a s++cells c b (s+a) := by
  induction a generalizing s with
  | zero => simp [cells]
  | succ a ih => simp only [Nat.succ_add,cells,List.cons_append,ih,Nat.add_succ]

private theorem away (l : SAT.Literal) (c : SAT.Clause) (n s : ℕ) (h : l.var<s ∨ s+n≤l.var) :
    cells (l::c) n s=cells c n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have ne : ∀ p : Bool, (⟨s,p⟩ : SAT.Literal)≠l := by intro p eq; have := congrArg SAT.Literal.var eq; dsimp at this; omega
    simp only [cells,bit,List.mem_cons,ne,false_or]
    rw [ih (s+1) (by omega)]

theorem empty_cells (n s : ℕ) : cells [] n s=List.replicate (2*n) false := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [cells,ih,show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.replicate_succ]
    rfl

theorem cells_congr {c d : SAT.Clause} (eq : ∀ l, l∈c ↔ l∈d) (n s : ℕ) : cells c n s=cells d n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [cells,bit,eq,ih]

theorem exec_mark (xs : Word) (seen : SAT.Clause) (l : SAT.Literal) (n : ℕ) (valid : l.var<n) :
    Exec marker marker.start (buffers (SAT.encodeLiteral l++xs) (cells seen n 0) [] 0)
      (steps l.var l.positive) (true,buffers xs (cells (l::seen) n 0) [] 0) := by
  obtain ⟨j,p⟩ := l
  change j<n at valid
  let k := n-(j+1)
  have expand (c : SAT.Clause) : cells c n 0=cells c j 0++(bit c j false::bit c j true::cells c k (j+1)) := by
    conv_lhs => rw [show n=j+(k+1) by dsimp [k]; omega,split]
    simp [cells]
  rw [expand seen,expand (_::seen),away _ seen j 0 (Or.inr (by simp)),away _ seen k (j+1) (Or.inl (by simp))]
  let a := bit seen j false
  let b := bit seen j true
  cases p with
  | false =>
    have h := mark_split xs (cells seen j 0) (b::cells seen k (j+1)) j false false a (length_cells ..)
    simp [bit]
    exact h
  | true =>
    have h := mark_split xs (cells seen j 0) (cells seen k (j+1)) j true a b (length_cells ..)
    simp [bit]
    exact h

private theorem asVector (c : SAT.Clause) (n s : ℕ) : cells c n s=
    (List.ofFn fun i : Fin n => [bit c (s+i.val) false,bit c (s+i.val) true]).flatten := by
  induction n generalizing s with
  | zero => simp [cells]
  | succ n ih =>
    rw [List.ofFn_succ,cells,ih]
    simp [show ∀ i : Fin n, s+1+i.val=s+(i.val+1) by intro i; omega]

def rows (n : ℕ) (f : SAT.CNF) := f.flatMap fun c => cells c n 0

theorem table_eq (f : SAT.CNF) : table f=SAT.writeNat f.length++(SAT.writeNat (SAT.encode f).length++rows (SAT.encode f).length f) := by
  let n := (SAT.encode f).length
  have eq : rows n f=(List.ofFn fun r : Fin f.length => cells (f.get r) n 0).flatten := by
    change (f.map (fun c => cells c n 0)).flatten=(List.ofFn ((fun c => cells c n 0) ∘ f.get)).flatten
    rw [←List.map_ofFn,List.ofFn_get]
  change SAT.writeNat _++(SAT.writeNat _++List.ofFn (source (incidence f)).data)=_
  rw [eq,KleinOctantCompilerGuard.source_bits]
  simp only [asVector,Nat.zero_add]
  rfl


end D5.S3.Geometry.AngularReadouts.KleinOctantLiteralRows
