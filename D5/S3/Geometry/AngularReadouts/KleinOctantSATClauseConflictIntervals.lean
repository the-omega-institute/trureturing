/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictIntervals
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identify the ordered occurrence cliques with the lexicographic endpoint search, splitting intervals exactly at each clause boundary. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictSweep

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictIntervals
open Complexity.SAT
open KleinOctantSATClauseConflictSweep (clique rows)
set_option autoImplicit false

def select (test : ℕ → ℕ → Bool) (xs ys : List ℕ) :=
  xs.flatMap (fun i => (ys.filter (test i)).map (Prod.mk i))

theorem select_congr {p q : ℕ → ℕ → Bool} (xs ys : List ℕ)
    (h : ∀ i∈xs, ∀ j∈ys, p i j=q i j) : select p xs ys=select q xs ys := by
  apply List.flatMap_congr
  intro i hi
  rw [List.filter_congr (h i hi)]

theorem drop_left {p : ℕ → ℕ → Bool} (xs bad ys : List ℕ)
    (h : ∀ i∈xs, ∀ j∈bad, p i j=false) : select p xs (bad++ys)=select p xs ys := by
  apply List.flatMap_congr
  intro i hi
  have none : bad.filter (p i)=[] := List.filter_eq_nil_iff.mpr (fun j hj => by simp [h i hi j hj])
  rw [List.filter_append,none,List.nil_append]

private theorem split {p : ℕ → ℕ → Bool} (a b : List ℕ)
    (ab : ∀ i∈a, ∀ j∈b, p i j=false) (ba : ∀ i∈b, ∀ j∈a, p i j=false) :
    select p (a++b) (a++b)=select p a a++select p b b := by
  change List.flatMap _ (a++b)=_
  rw [List.flatMap_append]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro i hi
    have none : b.filter (p i)=[] := List.filter_eq_nil_iff.mpr (fun j hj => by simp [ab i hi j hj])
    rw [List.filter_append,none,List.append_nil]
  · exact drop_left b a b ba

private theorem fan (x y n : ℕ) : KleinOctantSATClauseConflictFan.edges x y n=
    (List.range' y n).map (Prod.mk x) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => simp [KleinOctantSATClauseConflictFan.edges,List.range'_succ,ih]

private theorem triangle (x n : ℕ) : select (fun i j => decide (i<j)) (List.range' x n) (List.range' x n)=clique x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    let tail := List.range' (x+1) n
    have keep : tail.filter (fun j => decide (x<j))=tail := List.filter_eq_self.mpr (by
      intro j hj
      have := (List.mem_range'_1.mp hj).1
      simp; omega)
    have discard := drop_left (p:=fun i j => decide (i<j)) tail [x] tail (by
      intro i hi j hj
      have := (List.mem_range'_1.mp hi).1
      obtain rfl := List.mem_singleton.mp hj
      simp; omega)
    rw [List.range'_succ,clique,fan]
    change (((x::tail).filter (fun j => decide (x<j))).map (Prod.mk x))++select _ tail ([x]++tail)=_
    rw [discard,ih]
    simp [keep,tail] at keep ⊢

def clauseAt : CNF → ℕ → ℕ
  | [],_ => 0
  | c::f,i => if i<c.length then 0 else 1+clauseAt f (i-c.length)

def test (x : ℕ) (f : CNF) (i j : ℕ) := decide (i<j ∧ clauseAt f (i-x)=clauseAt f (j-x))

theorem ordered (x : ℕ) (f : CNF) : select (test x f) (List.range' x f.flatten.length) (List.range' x f.flatten.length)=rows x f := by
  induction f generalizing x with
  | nil => rfl
  | cons c f ih =>
    let a := List.range' x c.length
    let b := List.range' (x+c.length) f.flatten.length
    have cut : List.range' x (c::f).flatten.length=a++b := by
      apply List.range'_eq_append_iff.mpr
      refine ⟨c.length,by simp,rfl,?_⟩
      simp [b]
    have atA (i : ℕ) (hi : i∈a) : clauseAt (c::f) (i-x)=0 := by
      have bounds := List.mem_range'_1.mp hi
      simp [clauseAt,show i-x<c.length by omega]
    have atB (i : ℕ) (hi : i∈b) : clauseAt (c::f) (i-x)=1+clauseAt f (i-(x+c.length)) := by
      have bounds := List.mem_range'_1.mp hi
      simp [clauseAt,show ¬i-x<c.length by omega,Nat.sub_add_eq]
    rw [cut,split a b (fun i hi j hj => by simp [test,atA i hi,atB j hj,Nat.one_add]) (fun i hi j hj => by simp [test,atB i hi,atA j hj,Nat.one_add]),rows]
    apply congrArg₂ List.append
    · rw [←triangle]
      exact select_congr a a (fun i hi j hj => by simp [test,atA i hi,atA j hj])
    · rw [←ih]
      exact select_congr b b (fun i hi j hj => by simp [test,atB i hi,atB j hj])

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictIntervals
