/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisGraphWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisGraphWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A sequential graph-file transducer copies both old endpoint numbers, inserts consecutive private vertices and writes three ordinary faces per original vertex; it agrees bit-for-bit with the exposed graph-colouring reduction. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisColorReduction
import Mathlib.Data.List.OfFn

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisGraphWriter
open Complexity.SAT KleinOctantSATSharedAxisFaces KleinOctantSATAxisColorReduction KleinOctantSATAxisTableWords
set_option autoImplicit false

def triple (x y z : ℕ) := writeNat x++writeNat y++writeNat z

def cycle (v m i : ℕ) :=
  let y := v+2*i
  let k := 3*v+m+3*i
  triple i y k ++ triple y (y+1) (k+1) ++ triple (y+1) i (k+2)

def suffix (v m : ℕ) := (List.ofFn (fun i : Fin v => cycle v m i.val)).flatten

def edges (v : ℕ) : ℕ → ℕ → Word → Option Word
  | 0,_,xs => if xs.isEmpty then some [] else none
  | m+1,k,xs => do
    let (a,s) ← readNat xs
    let (b,t) ← readNat s
    if a<v ∧ b<v ∧ a≠b then
      let rest ← edges v m (k+1) t
      return triple a b k ++ rest
    else none

private def blocks {n : ℕ} (f : Fin n → Word) := (List.ofFn f).flatten

private theorem grouped {m n : ℕ} (f : Fin (m*n) → Word) :
    blocks f=blocks (fun i : Fin m => blocks (fun j : Fin n => f (finProdFinEquiv (i,j)))) := by
  unfold blocks
  rw [List.ofFn_mul f,List.flatten_flatten,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  apply congrArg f
  apply Fin.ext
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

private def copyRows {n v : ℕ} (rows : Fin n → Fin 2 → Fin v) (k : ℕ) :=
  blocks (fun i => triple (rows i 0) (rows i 1) (k+i.val))

private theorem copy_succ {n v : ℕ} (rows : Fin (n+1) → Fin 2 → Fin v) (k : ℕ) :
    copyRows rows k=triple (rows 0 0) (rows 0 1) k++copyRows (Fin.tail rows) (k+1) := by
  simp only [copyRows,blocks,List.ofFn_succ,List.flatten_cons,Fin.val_zero,Nat.add_zero,Fin.tail_def,Fin.val_succ]
  congr 2
  apply congrArg List.ofFn
  funext j
  rw [show k+(j.val+1)=k+1+j.val by omega]

theorem file_layout (G : Table 2) : file (compile G)=
    writeNat (G.rows+6*G.vertices)++writeNat (G.rows+3*G.vertices)++
      (copyRows G.atIndex (3*G.vertices)++suffix G.vertices G.rows) := by
  let f (i : Fin (G.rows+G.vertices*3)) := emit (fun x : Fin (compile G).vertices => writeNat x.val) ((compile G).atIndex i)
  have cast (a b c : ℕ) (atRow : Axis → Fin (compile G).vertices)
      (eq : (fun j => (atRow j).val)=![a,b,c]) :
      emit (fun x => writeNat x.val) atRow=triple a b c := by
    have s (j : Axis) := congrFun eq j
    simp [emit,List.ofFn_succ,triple,s,List.append_assoc]
  have old (e : Fin G.rows) : f (Fin.castAdd _ e)=triple (G.atIndex e 0) (G.atIndex e 1) (3*G.vertices+e.val) :=
    cast _ _ _ _ (original_indices G e)
  have cyclic (i : Fin G.vertices) : blocks (fun j : Axis => f (Fin.natAdd G.rows (finProdFinEquiv (i,j)))) =
      cycle G.vertices G.rows i.val := by
    have part (j : Axis) := cycle_indices G i j
    simp only [blocks,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
    change f (Fin.natAdd G.rows (finProdFinEquiv (i,0))) ++
      (f (Fin.natAdd G.rows (finProdFinEquiv (i,1))) ++ f (Fin.natAdd G.rows (finProdFinEquiv (i,2))))=_
    dsimp only [f]
    rw [cast _ _ _ _ (part 0),cast _ _ _ _ (part 1),cast _ _ _ _ (part 2)]
    simp [cycle,List.append_assoc]
  have whole : emit (emit (fun x : Fin (compile G).vertices => writeNat x.val)) (compile G).atIndex=blocks f := by
    simp [emit,blocks,f,List.flatMap_def,List.map_ofFn,Function.comp_def]
    rfl
  unfold file
  rw [whole,(compile_sizes G).1,(compile_sizes G).2]
  congr 1
  change (List.ofFn f).flatten=_
  rw [List.ofFn_add,List.flatten_append]
  change blocks (fun e => f (Fin.castAdd (G.vertices*3) e)) ++
    blocks (fun j => f (Fin.natAdd G.rows j)) = _
  rw [grouped (fun j => f (Fin.natAdd G.rows j))]
  simp only [old,cyclic]
  rfl

private abbrev inputRows {v m : ℕ} (rs : Fin m → Fin 2 → Fin v) :=
  emit (emit (fun i => writeNat i.val)) rs

private theorem input_succ {v m : ℕ} (rs : Fin (m+1) → Fin 2 → Fin v) :
    inputRows rs=writeNat (rs 0 0)++(writeNat (rs 0 1)++inputRows (Fin.tail rs)) := by
  simp [inputRows,emit,List.ofFn_succ,Fin.tail_def]

theorem edges_iff (v m k : ℕ) (xs out : Word) : edges v m k xs=some out ↔
    ∃ rs : Fin m → Fin 2 → Fin v, xs=inputRows rs ∧ (∀ i,rs i 0 ≠ rs i 1) ∧ out=copyRows rs k := by
  induction m generalizing k xs out with
  | zero =>
    cases xs with
    | nil => simp [edges,inputRows,copyRows,blocks,emit,eq_comm]
    | cons b xs => simp [edges,inputRows,emit]
  | succ m ih =>
    constructor
    · intro h
      obtain ⟨⟨a,s⟩,ha,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨b,t⟩,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
      by_cases ok : a<v ∧ b<v ∧ a≠b
      · simp only [ite_eq_left ok] at rest
        obtain ⟨ys,tail,ho⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨rs,rfl,loop,rfl⟩ := (ih ..).mp tail
        cases ho
        let row : Fin 2 → Fin v := ![⟨a,ok.1⟩,⟨b,ok.2.1⟩]
        refine ⟨Fin.cons row rs,?_,Fin.forall_fin_succ.mpr ⟨Fin.val_ne_iff.mp ok.2.2,loop⟩,?_⟩
        · simp [input_succ,row,readNat_eq_some ha,readNat_eq_some hb]
        · simp [copy_succ,row]
      · simp [ok] at rest
    · rintro ⟨rs,rfl,loop,rfl⟩
      rw [input_succ]
      have good := (ih (k+1) _ _).mpr ⟨Fin.tail rs,rfl,fun i => loop i.succ,rfl⟩
      have ne := Fin.val_ne_iff.mpr (loop 0)
      simp [edges,good,ne,copy_succ]

/-- A forward pass over the declared edges followed by a vertex counter for the local cycles. -/
def attempt (w : Word) : Option Word := do
  let (v,s) ← readNat w
  let (m,t) ← readNat s
  let prefixRows ← edges v m (3*v) t
  return writeNat (m+6*v)++writeNat (m+3*v)++(prefixRows++suffix v m)

theorem attempt_iff (w out : Word) : attempt w=some out ↔ ∃ G : Table 2,
    w=file G ∧ SimpleRows G ∧ out=file (compile G) := by
  constructor
  · intro h
    obtain ⟨⟨v,s⟩,hv,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨m,t⟩,hm,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bits,he,ho⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rs,rfl,simple,rfl⟩ := (edges_iff ..).mp he
    cases ho
    refine ⟨⟨v,m,rs⟩,?_,simple,?_⟩
    · simp [file,readNat_eq_some hv,readNat_eq_some hm,List.append_assoc]
    · exact (file_layout ⟨v,m,rs⟩).symm
  · rintro ⟨G,rfl,simple,rfl⟩
    have he := (edges_iff G.vertices G.rows (3*G.vertices) _ _).mpr ⟨G.atIndex,rfl,simple,rfl⟩
    have input : file G=writeNat G.vertices++(writeNat G.rows++inputRows G.atIndex) := by
      simp [file,List.append_assoc]
    rw [input,file_layout]
    simp [attempt,he,List.append_assoc]

def stream (w : Word) := (attempt w).getD (file (compile clique))

theorem stream_eq (w : Word) : stream w=reduce w := by
  unfold stream reduce selectGraph
  cases hp : parse 2 w with
  | none =>
    cases h : attempt w with
    | none => rfl
    | some out =>
      obtain ⟨G,word,_,_⟩ := (attempt_iff ..).mp h
      have parsed := (parse_iff ..).mpr word
      simp [hp] at parsed
  | some G =>
    have word := (parse_iff ..).mp hp
    by_cases ok : SimpleRows G
    · simp [ok,(attempt_iff ..).mpr ⟨G,word,ok,rfl⟩]
    · simp only [ite_eq_right ok]
      cases h : attempt w with
      | none => rfl
      | some out =>
        obtain ⟨H,word',simple,_⟩ := (attempt_iff ..).mp h
        have same := (parse_iff ..).mpr word'
        rw [hp] at same
        cases same
        exact (ok simple).elim

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisGraphWriter
