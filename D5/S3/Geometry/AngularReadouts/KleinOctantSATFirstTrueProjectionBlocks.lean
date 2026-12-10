/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueProjectionBlocks
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueProjectionBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Write the rational substitution fields in consecutive vertex intervals. Each source name is read once, and all constant triples are emitted in runs with known lengths. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSourceProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionBlocks
open Complexity.SAT
open KleinOctantSATFirstTrueSourceProjection (weightCode sizes assemble)
open KleinOctantSATFirstTrueIndexedDirectory (codesWith)
open KleinOctantSATFirstTrueIndexedWeights (meshCodeWith)
open KleinOctantSATFirstTrueVertexNumbers (nameList)
open KleinOctantSATFirstTrueProjectionDirectory (directory)
set_option autoImplicit false

def repeatFields (n : ℕ) (xs : List ℕ) := (List.replicate n xs).flatten
def choice (x : ℕ) : List ℕ := [0,3+2*x,1,0,4+2*x,1]
def palette : List ℕ := [1,0,0,0,1,0,0,0,1]

/-- Each path contributes 32 physical vertices, with the three palette vertices inserted after the first two per path. -/
def blocks (ns : List ℕ) (m q e : ℕ) :=
  let v := 2*ns.length+m+q
  let paths := e+2*v
  ns.flatMap choice ++ repeatFields m [0,1,1] ++ repeatFields q [0,2,1] ++
    repeatFields v [1,0,1] ++ repeatFields (2*paths) [1,1,1] ++ palette ++ repeatFields (30*paths+18) [1,1,1]

private def region (g : ℕ → List ℕ) (start n : ℕ) := (List.range' start n).flatMap g
private theorem cut (g : ℕ → List ℕ) (s a b : ℕ) : region g s (a+b)=region g s a++region g (s+a) b := by
  simp only [region,←List.range'_append_1,List.flatMap_append]
private theorem constant (g : ℕ → List ℕ) (s n : ℕ) (pat : List ℕ) (h : ∀ (i : ℕ), s ≤ i → i < s+n → g i = pat) :
    region g s n=repeatFields n pat := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have first := h s (by omega) (by omega)
    have rest := ih (s+1) (fun i lo hi => h i (by omega) (by omega))
    simpa only [region,List.range'_succ,List.flatMap_cons,first,repeatFields,List.replicate_succ,List.flatten_cons] using
      congrArg (fun xs => pat++xs) rest

private theorem choices (g : ℕ → List ℕ) (s : ℕ) (ns : List ℕ)
    (h : ∀ j (hj : j<ns.length), g (s+2*j)++g (s+2*j+1)=choice ns[j]) :
    region g s (2*ns.length)=ns.flatMap choice := by
  induction ns generalizing s with
  | nil => rfl
  | cons x ns ih =>
    have one := h 0 (by simp)
    simp only [Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero] at one
    have rest := ih (s+2) (by
      intro j hj
      have hh := h (j+1) (by simpa using hj)
      simpa only [List.getElem_cons_succ,show s+2*(j+1)=s+2+2*j by omega] using hh)
    rw [List.length_cons,show 2*(ns.length+1)=2+2*ns.length by omega,cut,rest]
    change (g s++(g (s+1)++[]))++_=_
    simp only [List.append_nil,one,List.flatMap_cons]

private def triple (signed : ℕ → ℕ) (v e i : ℕ) :=
  [meshCodeWith signed v e i 0,meshCodeWith signed v e i 1,meshCodeWith signed v e i 2]

private theorem grouped (signed : ℕ → ℕ) (v e : ℕ) :
    codesWith signed v e=region (triple signed v e) 0 (2*v+32*(e+v*2)+21) := by
  let f := fun j => meshCodeWith signed v e (j/3) (j%3)
  have eq (n : ℕ) : (List.range (n*3)).map f=region (triple signed v e) 0 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.succ_mul,cut]
      rw [show List.range (n*3+3)=List.range (n*3)++[n*3,n*3+1,n*3+2] by
        rw [List.range_eq_range',←List.range'_append_1]; simp [List.range'_succ,List.range_eq_range']]
      rw [List.map_append,ih]
      congr 1
      simp [region,triple,List.range'_succ,f,Nat.add_div,Nat.add_mod]
  exact eq _

theorem blocks_eq (ns : List ℕ) (m q e : ℕ) : let v := 2*ns.length+m+q
    blocks ns m q e=codesWith (weightCode ns m) v e := by
  let v := 2*ns.length+m+q
  let p := e+2*v
  let a := 2*v+2*p
  let g := triple (weightCode ns m) v e
  have start : region g 0 (2*ns.length)=ns.flatMap choice := by
    apply choices
    intro j hj
    have lo : 2*j < 2*ns.length := by omega
    have hi : 2*j+1 < 2*ns.length := by omega
    have lv : 2*j < v := by dsimp [v]; omega
    have hv : 2*j+1 < v := by omega
    have div : (2*j+1)/2=j := by omega
    simp [g,triple,meshCodeWith,lo,hi,lv,hv,weightCode,choice,div,List.getElem?_eq_getElem hj]
    omega
  have occ := constant g (2*ns.length) m [0,1,1] (by
    intro i hl hr
    have iv : i<v := by dsimp [v]; omega
    simp [g,triple,meshCodeWith,iv,weightCode,show ¬i<2*ns.length by omega,hr])
  have mark := constant g (2*ns.length+m) q [0,2,1] (by
    intro i hl hr
    have iv : i<v := hr
    simp [g,triple,meshCodeWith,iv,weightCode,show ¬i<2*ns.length by omega,show ¬i<2*ns.length+m by omega])
  have partner := constant g v v [1,0,1] (by
    intro i hl hr
    simp [g,triple,meshCodeWith,show ¬i<v by omega,show i<2*v by omega])
  have path := constant g (2*v) (2*p) [1,1,1] (by
    intro i hl hr
    have early : ¬(2*v+2*(e+2*v) ≤ i) := by change ¬(a ≤ i); omega
    simp [g,triple,meshCodeWith,show ¬i<v by omega,show ¬i<2*v by omega,early])
  have tail := constant g (a+3) (30*p+18) [1,1,1] (by
    intro i hl _
    have high : ¬i<2*v+2*(e+2*v)+3 := by change ¬i<a+3; omega
    have low : ¬i<2*v := by dsimp [a] at hl; omega
    simp [g,triple,meshCodeWith,low,show ¬i<v by omega,high])
  have pal (i : ℕ) (h : i<3) : g (a+i)=[if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0] := by
    have low : ¬a+i<2*v := by dsimp [a]; omega
    have lo : 2*v+2*(e+2*v)≤a+i := Nat.le_add_right ..
    have hi : a+i<2*v+2*(e+2*v)+3 := by change a+i<a+3; omega
    simp only [g,triple,meshCodeWith,low,show ¬a+i<v by omega,ite_false,lo,hi,and_self,ite_true]
    change [if a+i=a+0 then _ else _,if a+i=a+1 then _ else _,if a+i=a+2 then _ else _]=_
    simp
  have colors : region g a 3=palette := by
    change g a++(g (a+1)++(g (a+2)++[]))=_
    have zero := pal 0 (by decide)
    simp only [Nat.add_zero] at zero
    rw [zero,pal 1 (by decide),pal 2 (by decide)]; rfl
  let last := 30*p+18
  have total : 2*v+32*(e+v*2)+21=2*ns.length+(m+(q+(v+(2*p+(3+last))))) := by dsimp [last,v,p]; omega
  change blocks ns m q e=codesWith _ v e
  rw [grouped,total]
  simp only [cut,Nat.zero_add]
  change _=region g 0 (2*ns.length)++(region g (2*ns.length) m++(region g (2*ns.length+m) q++
    (region g v v++(region g (v+v) (2*p)++(region g (v+v+2*p) 3++region g (v+v+2*p+3) (30*p+18))))))
  rw [show v+v=2*v by omega,start,occ,mark,partner,path,colors,tail]
  simp [blocks,v,p,List.append_assoc]

/-- The row counter supplies the edge parameter. All output intervals then have a fixed source order. -/
def assembleBlocks (f : CNF) :=
  let ns := nameList f
  let m := f.flatten.length
  let (_,e) := sizes f ns.length m
  writeValues writeNat (blocks ns m (ns.length+f.length) e)

theorem directory_eq (f : CNF) : assembleBlocks f=directory f := by
  rw [←KleinOctantSATFirstTrueSourceProjection.assemble_eq]
  simp only [assembleBlocks,assemble,sizes,blocks_eq]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueProjectionBlocks
