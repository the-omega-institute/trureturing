/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedBranchBallot
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedBranchBallot
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relate the two-register scan to the actual vertex-major weight directory and the existing face checker. On every well-formed directory and raw candidate their combined decision is the fair-branch acceptance predicate. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchScan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchBallot
open Complexity StackProgram
open KleinOctantSATSignedBranchScan
open KleinOctantSATAxisTableWords (Table file emit axisBits verify)
open KleinOctantSATSignedFaceBallot (Candidate axis usable fieldWeight charge)
open KleinOctantSATSignedFaceMajority (accepts)
open KleinOctantSATFirstTruePairReadout (value)
set_option autoImplicit false

def certificate (t : Table 3) (a : Candidate t) := emit bits a
def row (t : Table 3) (ks : List ℕ) (i : Fin t.vertices) : Row :=
  fun c => ks[(finProdFinEquiv (i,c)).val]?.getD 0

private theorem bits_injective : Function.Injective bits := by decide +kernel
private theorem axis_bits (x : Fin 3) : bits x.castSucc=axisBits x := by fin_cases x <;> rfl

private theorem raw_injective {v : ℕ} (a b : Fin v → Fin 4) (eq : emit bits a=emit bits b) : a=b := by
  induction v with
  | zero => exact Subsingleton.elim _ _
  | succ v ih =>
    have split (f : Fin (v+1) → Fin 4) : emit bits f=bits (f 0)++emit bits (Fin.tail f) := by
      simp [emit,List.ofFn_succ,Fin.tail_def]
    rw [split,split b] at eq
    have head : a 0=b 0 := by
      apply bits_injective
      have len (j : Fin 4) : (bits j).length=2 := by fin_cases j <;> rfl
      simpa [List.take_append,len] using congrArg (List.take 2) eq
    rw [head] at eq
    have tail := ih _ _ (List.append_cancel_left eq)
    funext i; refine Fin.cases head (fun j => congrFun tail j) i

theorem face_guard (t : Table 3) (a : Candidate t) :
    verify (file t) (certificate t a)=true ↔ usable t a := by
  constructor
  · intro h
    obtain ⟨T,z,same,cert,hz⟩ := (KleinOctantSATAxisTableWords.verify_iff ..).mp h
    have eqT : t=T := Option.some.inj (((KleinOctantSATAxisTableWords.parse_iff _ t).mpr rfl).symm.trans
      ((KleinOctantSATAxisTableWords.parse_iff _ T).mpr same))
    subst T
    have eq : a=(fun i => (z i).castSucc) := by
      apply raw_injective
      simpa only [certificate,emit,←axis_bits, List.flatMap_def,List.map_ofFn,Function.comp_def] using cert
    rw [eq]
    have back : axis ∘ (fun i => (z i).castSucc)=z := by
      funext i; apply Fin.ext; exact Nat.mod_eq_of_lt (z i).isLt
    exact ⟨fun i => (z i).isLt,by rw [back]; exact hz⟩
  · intro h
    have good (i : Fin t.vertices) : bits (a i)=axisBits (axis (a i)) := by
      rw [←axis_bits]; congr 1; apply Fin.ext; exact (Nat.mod_eq_of_lt (h.1 i)).symm
    apply (KleinOctantSATAxisTableWords.verify_iff ..).mpr
    refine ⟨t,axis ∘ a,rfl,?_,h.2⟩
    simp only [certificate,emit,List.flatMap_def,List.map_ofFn,Function.comp_def,good]

private def factor (p : Fin 4 × Row) : ℚ :=
  if h : p.1.val<3 then value (fun _ _ => 1) (p.2 ⟨p.1.val,h⟩) else 0

private theorem fold_value (s : Sign) (xs : List (Fin 4 × Row)) :
    signedValue (result s xs)=signedValue s * (xs.map factor).prod := by
  induction xs generalizing s with
  | nil => simp [result]
  | cons p xs ih =>
    rcases p with ⟨j,r⟩
    simp only [result,ih,List.map_cons,List.prod_cons,←mul_assoc]
    congr 1
    by_cases h : j.val<3
    · simp [selected,factor,h,update_value]
    · simp [selected,factor,h,signedValue]

def rows (t : Table 3) (ks : List ℕ) (a : Candidate t) :=
  List.ofFn fun i => (a i,row t ks i)

def directory (t : Table 3) (ks : List ℕ) :=
  (List.ofFn (row t ks)).flatMap rowBits

private theorem flat_values {α β : Type} {n : ℕ} (f : Fin n → α) (g : α → List β) :
    (List.ofFn f).flatMap g=(List.ofFn (g ∘ f)).flatten := by
  rw [List.flatMap_def,List.map_ofFn]

theorem directory_eq (t : Table 3) (ks : List ℕ) (size : ks.length=t.vertices*3) :
    directory t ks=SAT.writeValues SAT.writeNat ks := by
  let val (i : Fin (t.vertices*3)) := ks[i.val]?.getD 0
  have allFields : List.ofFn val=ks := by
    apply List.ext_getElem <;> simp [size,val]
  have rowList (i : Fin t.vertices) :
      List.ofFn (row t ks i) = List.ofFn (fun j : Fin 3 => val ⟨i.val*3+j.val,by
        have hi := i.isLt; have hj := j.isLt; omega⟩) := by
    congr 1; funext j; simp [row,val,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  have fields : (List.ofFn (row t ks)).flatMap List.ofFn=ks := by
    apply Eq.trans _ allFields
    rw [flat_values,List.ofFn_mul val]
    simp only [Function.comp_def,rowList]
  have put (xs : List ℕ) : SAT.writeValues SAT.writeNat xs=xs.flatMap SAT.writeNat := by
    induction xs with
    | nil => rfl
    | cons k xs ih => simp [SAT.writeValues,ih]
  have triple (r : Row) : (List.ofFn r).flatMap SAT.writeNat=rowBits r := by
    simp [rowBits,List.ofFn_succ]
  rw [put]
  conv_rhs => rw [←fields,List.flatMap_assoc]
  simp only [triple,directory]

def outcome (t : Table 3) (ks : List ℕ) (a : Candidate t) (tie : Bool) :=
  if verify (file t) (certificate t a) then vote (result 1 (rows t ks a)) tie else tie

theorem ballot_eq (t : Table 3) (ks : List ℕ) (a : Candidate t) (tie : Bool) :
    outcome t ks a tie=accepts t ks (a,tie) := by
  unfold outcome accepts charge
  by_cases ok : usable t a
  · rw [ite_eq_left ((face_guard ..).mpr ok),ite_eq_left ok]
    have weight (i : Fin t.vertices) : factor (a i,row t ks i)=fieldWeight t ks (i,axis (a i)) := by
      simp only [factor,dite_eq_left (ok.1 i)]
      congr 1
      change (row t ks i) _=(row t ks i) _
      congr 1; apply Fin.ext; exact (Nat.mod_eq_of_lt (ok.1 i)).symm
    have prod := fold_value 1 (rows t ks a)
    simp only [rows,List.map_ofFn,Function.comp_def,weight,List.prod_ofFn,signedValue,ite_false,
      one_ne_zero,ite_true,one_mul] at prod
    change signedValue (result 1 (rows t ks a))=_ at prod
    rw [←prod]
    generalize result 1 (rows t ks a)=s
    fin_cases s <;> norm_num [vote,signedValue]
  · have face := Bool.eq_false_iff.mpr (fun h => ok ((face_guard ..).mp h))
    simp [face,ok]

theorem compiled_scan (t : Table 3) (ks : List ℕ) (size : ks.length=t.vertices*3)
    (a : Candidate t) (tie : Bool) :
    let ws := SAT.writeValues SAT.writeNat ks
    StackMachine.run (compile (program tie) encoding) (2*t.vertices+ws.length+3)
      ⟨encoding.encode (program tie).start,state (certificate t a) ws⟩=
      some (vote (result 1 (rows t ks a)) tie,state [] []) := by
  have h := compile_exec encoding (scan_rows tie 1 (rows t ks a))
  change StackMachine.run (compile (program tie) encoding) _ ⟨encoding.encode (first 1),_⟩=_
  rw [←directory_eq t ks size]
  simpa only [rows,certificate,directory,emit,flat_values,Function.comp_def,List.length_ofFn] using h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchBallot
