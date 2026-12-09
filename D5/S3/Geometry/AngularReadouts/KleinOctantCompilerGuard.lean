/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantCompilerGuard
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantCompilerGuard
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The single-tape file guard accepts exactly when the binary CNF-to-grid compiler emits a nonempty geometric file, including for malformed inputs and degenerate dimensions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSourceGuard
import D5.S3.Geometry.AngularReadouts.KleinOctantBinaryCNF

namespace D5.S3.Geometry.AngularReadouts.KleinOctantCompilerGuard
set_option autoImplicit false

open Complexity KleinOctantBinaryFrame KleinOctantSourceGuard KleinOctantSourceStack
open KleinOctantBinaryCNF KleinOctantMixedClausePairs KleinOctantClauseBits
variable {c n : ℕ}

private theorem fileLength {xs : List Bool} (h : legal c n xs=true) : xs.length=c*n*2 := by
  induction c generalizing xs with
  | zero => simpa [legal] using h
  | succ c ih =>
    cases e : rowRead n false xs with
    | none => simp [legal,e] at h
    | some tail =>
      have l := rowLength e
      have ht := ih (xs:=tail) (by simpa [legal,e] using h)
      rw [Nat.succ_mul]
      omega

private def rowBits (f : Fin n → Bool → Bool) :=
  (List.ofFn fun j => [f j false,f j true]).flatten

private def fileBits (f : Matrix c n) := (List.ofFn fun i => rowBits (f i)).flatten

private theorem pairList (n : ℕ) (f : Fin n → Bool → Bool) (seen : Bool) (tail : List Bool) :
    rowRead n seen (rowBits f ++ tail) =
    (if seen=true ∨ ∃ j p, f j p=true then some tail else none) := by
  classical
  induction n generalizing seen with
  | zero => simp [rowBits,rowRead]
  | succ n ih =>
    change rowRead (n+1) seen ((List.ofFn _).flatten ++ tail)=_
    rw [List.ofFn_succ]
    change rowRead n (seen || f 0 false || f 0 true) (rowBits (fun j => f j.succ) ++ tail)=_
    rw [ih]
    congr 1
    apply propext
    simp only [Bool.or_eq_true,Fin.exists_fin_succ]
    constructor
    · rintro (((s|a)|b)|h)
      · exact Or.inl s
      · exact Or.inr (Or.inl ⟨false,a⟩)
      · exact Or.inr (Or.inl ⟨true,b⟩)
      · exact Or.inr (Or.inr h)
    · rintro (s|(⟨p,h⟩|h))
      · exact Or.inl (Or.inl (Or.inl s))
      · cases p
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
      · exact Or.inr h

private theorem fileBits_ok (f : Matrix c n) :
    legal c n (fileBits f)=true ↔ ∀ r, ∃ j p, f r j p=true := by
  induction c with
  | zero => simp [fileBits,legal]
  | succ c ih =>
    change legal (c+1) n (List.ofFn _).flatten=true ↔ _
    rw [List.ofFn_succ]
    change (match rowRead n false (rowBits (f 0) ++ fileBits (fun i => f i.succ)) with
      | none => false | some t => legal c n t)=true ↔ _
    rw [pairList,Fin.forall_fin_succ]
    simp only [Bool.false_eq_true,false_or]
    by_cases h : ∃ j p, f 0 j p=true
    · rw [ite_eq_left h,ih]; simp only [h,true_and]
    · rw [ite_eq_right h]; simp only [h,false_and,Bool.false_eq_true]

theorem splitBits {a b : ℕ} {α : Type} (f : Fin (a*b) → α) :
    List.ofFn f=(List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => f (finProdFinEquiv (i,j))).flatten := by
  rw [List.ofFn_mul f]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg f
  apply Fin.ext
  change i.val*b+j.val=j.val+b*i.val
  ac_rfl

private theorem encoded (a : Source) : List.ofFn a.data=fileBits (matrix a) := by
  rw [splitBits a.data,splitBits (fun i => List.ofFn fun j : Fin 2 => a.data (finProdFinEquiv (i,j)))]
  simp only [List.flatten_flatten,List.map_ofFn]
  rfl

/-- Physical occurrence bits are ordered by clause, variable, then negative and positive sign. -/
theorem source_bits (f : Matrix c n) : List.ofFn (source f).data =
    (List.ofFn fun i => (List.ofFn fun j => [f i j false,f i j true]).flatten).flatten := by
  have e := encoded (source f)
  rw [matrix_source] at e
  exact e

private theorem maskPositive {k : ℕ} (s : Mask k) : 0<full s ↔ ∃ j, s j=true := by
  constructor
  · intro pos
    by_contra! empty
    apply (Nat.ne_of_gt pos)
    apply (KleinOctantResidueFormula.read_zero (ones s)).2
    intro i
    simp [ones,empty i]
  · rintro ⟨i,h⟩
    apply Nat.pos_of_ne_zero
    intro zero
    have e := (KleinOctantResidueFormula.read_zero (ones s)).1 zero i
    simp [ones,h] at e

private theorem nonemptyRows (f : Matrix c n) :
    (∀ r, 0<full (clauseSet f r)) ↔ ∀ i, ∃ j p, f i j p=true := by
  constructor
  · intro h i
    obtain ⟨k,hk⟩ := (maskPositive _).1 (h (rows c n (.inl (.inl i))))
    simp only [clauseSet,Equiv.symm_apply_apply] at hk
    cases e : (vars n).symm k with
    | inr u => simp [e,selected] at hk
    | inl v => exact ⟨v.1,v.2,by simpa [e,selected] using hk⟩
  · intro h r
    apply (maskPositive _).2
    obtain ⟨(i|⟨j,p⟩)|u,rfl⟩ := (rows c n).surjective r
    · obtain ⟨j,p,hp⟩ := h i
      exact ⟨vars n (.inl (j,p)),by simpa [clauseSet,selected] using hp⟩
    · exact ⟨vars n (.inl (j,false)),by simp [clauseSet,selected]⟩
    · exact ⟨vars n (.inr u),by simp [clauseSet,selected]⟩

theorem pack_guard (a : Source) :
    guard (pack a)=true ↔ ∀ r, 0<full (clauseSet (matrix a) r) := by
  simpa [KleinOctantSourceGuard.guard,pack,encoded,nonemptyRows] using fileBits_ok (matrix a)

theorem correct (xs : List Bool) : guard xs=true ↔ KleinOctantBinaryCNF.compile xs≠[] := by
  cases h : parse (fun c n => c*n*2) xs with
  | none =>
    simp only [KleinOctantBinaryCNF.compile,h,ne_eq,not_true_eq_false,iff_false]
    intro ok
    cases e : SAT.readNat xs with
    | none => simp [KleinOctantSourceGuard.guard,e] at ok
    | some p =>
      obtain ⟨c,ys⟩ := p
      cases e' : SAT.readNat ys with
      | none => simp [KleinOctantSourceGuard.guard,e,e'] at ok
      | some p =>
        obtain ⟨n,tail⟩ := p
        have len := fileLength (c:=c) (n:=n) (xs:=tail) (by simpa [KleinOctantSourceGuard.guard,e,e'] using ok)
        simp [parse,e,e',vector,len] at h
  | some a =>
    simp only [KleinOctantBinaryCNF.compile,h]
    rw [canonical h,pack_guard]
    unfold compileMatrix
    split
    · rename_i good
      have l := length_pack (target (matrix a))
      exact ⟨fun _ empty => by rw [empty] at l; simp only [List.length_nil] at l; omega,fun _ => good⟩
    · simp_all

theorem emits_in_p : InP (fun xs => KleinOctantBinaryCNF.compile xs≠[]) := by
  simpa only [←correct] using KleinOctantSourceGuard.in_p


end D5.S3.Geometry.AngularReadouts.KleinOctantCompilerGuard
