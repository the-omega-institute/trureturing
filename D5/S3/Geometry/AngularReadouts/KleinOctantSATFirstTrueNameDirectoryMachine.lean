/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNameDirectoryMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueNameDirectoryMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Serialize the sorted variable names in one pass over the candidate range. The counted unary directory fits in the original source length and a single tape computes it in polynomial time. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameDirectory

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameDirectoryMachine
open Complexity StackProgram StackTableauArithmetic
open StackMachine (Registers set)
open KleinOctantSATAxisCycleWriter (unary)
open KleinOctantSATFirstTrueVertexNumbers (occursName nameList sorted_names)
open KleinOctantSATFirstTrueNameDirectory (fields below bank sweep)
set_option autoImplicit false

def directory (f : SAT.CNF) := SAT.writeList SAT.writeNat (nameList f)
theorem parse (f : SAT.CNF) (tail : Word) : SAT.readList SAT.readNat (directory f++tail)=some (nameList f,tail) :=
  SAT.readList_writeList SAT.readNat SAT.writeNat SAT.readNat_writeNat _ _

/-- Recover the original name at a zero-based directory index, including failure beyond the last record. -/
def lookup (bits : Word) (i : ℕ) : Option ℕ := do
  let (xs,tail) ← SAT.readList SAT.readNat bits
  if tail.isEmpty then xs[i]? else none

theorem lookup_index (f : SAT.CNF) (i : ℕ) : lookup (directory f) i=(nameList f)[i]? := by
  have h := parse f []
  simp only [List.append_nil] at h
  simp [lookup,h]

theorem lookup_rank (f : SAT.CNF) (v : KleinOctantSATClauseFreeVariables.Var f) :
    lookup (directory f) (KleinOctantSATFirstTrueNameRankSweep.countRange f 0 v.val)=some v.val := by
  rw [lookup_index,KleinOctantSATFirstTrueNameRankSweep.name_rank]
  have mem : v.val∈nameList f := by simp [sorted_names]
  simp [mem]

private theorem serial (xs : List ℕ) : SAT.writeValues SAT.writeNat xs=fields xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [SAT.writeValues,fields] at ih ⊢; exact ih

theorem layout (f : SAT.CNF) : directory f=SAT.writeNat (nameList f).length++fields (nameList f) := by
  rw [directory,SAT.writeList,serial]

private def weight (ns : List ℕ) := (ns.map (·+2)).sum
private theorem weight_mono {a b : List ℕ} (h : a.Sublist b) : weight a ≤ weight b := by
  induction h with
  | slnil => rfl
  | cons a _ ih => simp only [weight,List.map_cons,List.sum_cons] at ih ⊢; omega
  | cons_cons a _ ih => simp only [weight,List.map_cons,List.sum_cons] at ih ⊢; omega

private theorem used_weight (f : SAT.CNF) : weight (nameList f) ≤ weight (f.flatten.map SAT.Literal.var) := by
  have nd : (nameList f).Nodup := by rw [sorted_names]; exact Finset.sort_nodup ..
  have sub : nameList f ⊆ f.flatten.map SAT.Literal.var := by
    intro v hv
    obtain ⟨c,hc,hit⟩ := List.any_eq_true.mp (List.mem_filter.mp hv).2
    obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp hit
    exact List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨c,hc,hl⟩,beq_iff_eq.mp eq⟩
  obtain ⟨l,hp,hs⟩ := List.subperm_of_subset nd sub
  have eq : weight l=weight (nameList f) := (hp.map (·+2)).sum_eq
  rw [←eq]
  exact weight_mono hs

private theorem source_weight (f : SAT.CNF) : weight (f.flatten.map SAT.Literal.var)+1 ≤ (SAT.encode f).length := by
  have clause (c : SAT.Clause) : weight (c.map SAT.Literal.var) ≤ (SAT.encodeClause c).length := by
    induction c with
    | nil => decide
    | cons l c ih =>
      rw [SATBounds.encodeClause_cons_length]
      simp only [weight,List.map_cons,List.sum_cons] at ih ⊢
      omega
  induction f with
  | nil => decide
  | cons c f ih =>
    have hc := clause c
    rw [SATBounds.encode_cons_length]
    simp only [weight,List.flatten_cons,List.map_append,List.sum_append] at hc ih ⊢
    omega

/-- One distinct name pays for one unary field and one bit in the count prefix. -/
theorem directory_length (f : SAT.CNF) : (directory f).length ≤ (SAT.encode f).length := by
  have sizes (xs : List ℕ) : xs.length+(fields xs).length=weight xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [fields,List.flatMap_cons,List.length_append,SATBounds.writeNat_length,
        List.length_cons,weight,List.map_cons,List.sum_cons] at ih ⊢
      omega
  rw [layout,List.length_append,SATBounds.writeNat_length]
  have sz := sizes (nameList f)
  have used := used_weight f
  have bound := source_weight f
  omega

private def prepare := seq (StackControl.moveWord (k:=9) 0 6 2) (StackWords.copyMap 6 7 2 true true)
private def finish := seq (prependNat (k:=9) 8 9 2) (StackControl.moveWord 9 0 2)
def program := seq prepare (seq sweep finish)
def programEncoding := (StackControl.moveEncoding.sum StackWords.copyMapEncoding).sum
  (KleinOctantSATFirstTrueNameDirectory.encoding.sum (prependNatEncoding.sum StackControl.moveEncoding))
noncomputable def machine := compile program programEncoding

theorem program_run (f : SAT.CNF) : let w := SAT.encode f; let L := w.length
    ∃ t ≤ 40*(L+1)^2, Exec program program.start (bank w [] [] 0 0 0 0) t
      (true,bank (directory f) w [] 0 0 0 (nameList f).length) := by
  let w := SAT.encode f
  let L := w.length
  let xs := nameList f
  let s := bank w [] [] 0 0 0 0
  let mid := bank [] w [] 0 0 0 0
  have mv := StackControl.exec_moveWord (k:=9) 0 6 2 (by decide) (by decide) (by decide) s rfl
  change Exec _ _ _ (0+4*L+6) (true,set (set s 0 []) 6 w) at mv
  have p : set (set s 0 []) 6 w=mid := by funext i; fin_cases i <;> rfl
  rw [Nat.zero_add,p] at mv
  have cp := StackWords.exec_copyMap (k:=9) 6 7 2 (by decide) (by decide) (by decide) true true mid rfl
  have ones : w.map (StackWords.mapBit true true)=unary L := by
    have eq : StackWords.mapBit true true=(fun _ => true) := by funext b; cases b <;> rfl
    rw [eq,List.map_const']; rfl
  change Exec _ _ _ (0+5*L+6) (true,set mid 7 (w.map (StackWords.mapBit true true))) at cp
  have ready : set mid 7 (unary L)=bank [] w [] 0 0 L 0 := by funext i; fin_cases i <;> rfl
  rw [Nat.zero_add,ones,ready] at cp
  obtain ⟨u,hu,sw⟩ := KleinOctantSATFirstTrueNameDirectory.sweep_run f L 0 0 [] le_rfl (Nat.zero_le _)
  simp only [List.append_nil,Nat.zero_add,ite_self] at sw
  let body := bank [] w (fields xs) 0 0 0 xs.length
  let header := bank [] w (directory f) 0 0 0 xs.length
  have pr := exec_prependNat (k:=9) 8 9 2 (by decide) (by decide) (by decide) body rfl
  rw [show (body 8).length=xs.length from List.length_replicate] at pr
  have headEq : set body 9 (SAT.writeNat xs.length++body 9)=header := by
    funext i; fin_cases i <;> first | rfl | exact (layout f).symm
  rw [headEq] at pr
  have fl := StackControl.exec_moveWord (k:=9) 9 0 2 (by decide) (by decide) (by decide) header rfl
  change Exec _ _ _ (0+4*(directory f).length+6) (true,set (set header 9 []) 0 (directory f)) at fl
  have doneEq : set (set header 9 []) 0 (directory f)=bank (directory f) w [] 0 0 0 xs.length := by
    funext i; fin_cases i <;> rfl
  rw [Nat.zero_add,doneEq] at fl
  refine ⟨_,?_,exec_seq _ _ (exec_seq _ _ mv cp) (exec_seq _ _ sw (exec_seq _ _ pr fl))⟩
  have sz := directory_length f
  have cnt : xs.length ≤ L := (List.length_filter_le ..).trans_eq (List.length_range)
  change (directory f).length ≤ L at sz
  change u ≤ L*(27*L+26)+2 at hu
  change 4*L+6+(5*L+6)+(u+(5*xs.length+6+(4*(directory f).length+6))) ≤ 40*(L+1)^2
  nlinarith only [sz,cnt,hu,Nat.zero_le L,Nat.zero_le (L^2)]

theorem tape_run (f : SAT.CNF) : let w := SAT.encode f; let L := w.length
    ∃ t tape, t ≤ 68000*(L+1)^4 ∧ Complexity.runInput (StackCompile.compile machine) t w =
      some (true,tape) ∧ tape.output=directory f := by
  let w := SAT.encode f
  let L := w.length
  obtain ⟨u,hu,ex⟩ := program_run f
  have init : (StackMachine.initial machine w).registers=bank w [] [] 0 0 0 0 := by
    funext i; fin_cases i <;> rfl
  have run : StackMachine.runInput machine u w=some
      (true,bank (directory f) w [] 0 0 0 (nameList f).length) := by
    change StackMachine.run machine u ⟨machine.start,(StackMachine.initial machine w).registers⟩=_
    rw [init]
    exact compile_exec _ ex
  obtain ⟨t,tape,ht,h,ho⟩ := StackCompile.simulate machine u _ _ run
  refine ⟨t,tape,ht.trans ?_,h,ho⟩
  change u ≤ 40*(L+1)^2 at hu
  change 2*L+2*9+9+u*(4*((9+1)*(L+u+1)+1)+13) ≤ 68000*(L+1)^4
  calc
    _ ≤ 2*L+2*9+9+40*(L+1)^2*(4*(10*(L+40*(L+1)^2+1)+1)+13) := by gcongr
    _ ≤ _ := by ring_nf; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueNameDirectoryMachine
