/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathNumberedRows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathNumberedRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Enumerate the graph consumed by the bipyramid writer using only numeric endpoints and counters. Match the exact row order and orientation of the path and palette construction, including both synchronizing paths. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathGraphFiles
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFormulaGraphWords

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathNumberedRows
open KleinOctantSATPathGraphFiles (pathCount pathNumber vertexNumber edgeNumber endpoints)
open KleinOctantSATPathIndependentEncoding (Path ends orient)
open KleinOctantSATSharedAxisFaces (Axis)
open KleinOctantSATPathGraphCircuit (G)
open KleinOctantSATAxisTableWords (Table file emit)
open KleinOctantSATFormulaGraphWords (serialize edgeBits)
set_option autoImplicit false

abbrev graph (T : Table 2) := KleinOctantSATBipyramidNumbering.input
  (G (endpoints T)) (vertexNumber T.vertices T.rows) (edgeNumber T.vertices T.rows)

/-- Private vertices of path t have numbers 2v+2t and 2v+2t+1. -/
def pathRow (v t j : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ :=
  let u := 2*v+2*t
  if j=0 then (ab.1,u) else if j=1 then (u,u+1) else (u+1,v+ab.2)

def pathEnds (m : ℕ) (source : ℕ → ℕ × ℕ) (t : ℕ) : ℕ × ℕ :=
  if t < m then source t else let v := (t-m)/2; (v,v)

def banAxis (m t b : ℕ) :=
  if t < m then b else if (t-m)%2=b then 2 else b

/-- Three path edges per path, two prohibited-axis edges per path, then the three palette edges. -/
def rowAt (v m : ℕ) (source : ℕ → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  let p := pathCount v m
  let palette := 2*v+2*p
  if i<3*p then pathRow v (i/3) (i%3) (pathEnds m source (i/3))
  else if i<5*p then
    let j := i-3*p
    (2*v+j,palette+banAxis m (j/2) (j%2))
  else let c := i-5*p; (palette+c,palette+(c+1)%3)

abbrev sourceAt (T : Table 2) (i : ℕ) : ℕ × ℕ :=
  if h : i<T.rows then ((T.atIndex ⟨i,h⟩ 0).val,(T.atIndex ⟨i,h⟩ 1).val) else (0,0)

private theorem path_ends (T : Table 2) (e : Path (Fin T.vertices) (Fin T.rows)) :
    let t := (pathNumber T.vertices T.rows e).val
    let baseId := finSumFinEquiv (m:=T.vertices) (n:=T.vertices)
    ((baseId ((ends (endpoints T) e).1)).val,(baseId ((ends (endpoints T) e).2)).val) =
      ((pathEnds T.rows (sourceAt T) t).1,T.vertices+(pathEnds T.rows (sourceAt T) t).2) := by
  rcases e with i | ⟨i,b⟩
  · change ((T.atIndex i 0).val,T.vertices+(T.atIndex i 1).val)=_
    simp [pathEnds,pathNumber,sourceAt,i.isLt]
  · cases b <;> change (i.val,T.vertices+i.val)=_
    all_goals simp [pathEnds,pathNumber,finTwoEquiv,finProdFinEquiv]
    omega

private theorem ban_axis (v m : ℕ) (e : Path (Fin v) (Fin m)) (b : Bool) :
    banAxis m (pathNumber v m e).val b.toNat=((orient e) (if b then 1 else 0)).val := by
  rcases e with i | ⟨i,s⟩
  · cases b <;> simp [banAxis,pathNumber,i.isLt,orient]
  · cases s <;> cases b <;> simp [banAxis,pathNumber,finTwoEquiv,finProdFinEquiv,orient,KleinOctantSATPathIndependentEncoding.twist] <;> decide

private theorem leg (T : Table 2) (e : Path (Fin T.vertices) (Fin T.rows)) (j : Fin 3) :
    let t := (pathNumber T.vertices T.rows e).val
    let q := G (endpoints T) (.inl (e,j))
    pathRow T.vertices t j.val (pathEnds T.rows (sourceAt T) t) =
      ((vertexNumber T.vertices T.rows q.1).val,(vertexNumber T.vertices T.rows q.2).val) := by
  have endsEq := path_ends T e
  let v := T.vertices
  let t := (pathNumber v T.rows e).val
  let raw := pathEnds T.rows (sourceAt T) t
  let ab := ends (endpoints T) e
  have l : (finSumFinEquiv ab.1).val=raw.1 := congrArg Prod.fst endsEq
  have r : (finSumFinEquiv ab.2).val=v+raw.2 := congrArg Prod.snd endsEq
  fin_cases j
  · change (raw.1,2*v+2*t)=((finSumFinEquiv ab.1).val,v+v+(0+2*t))
    rw [l]; congr 1; omega
  · change (2*v+2*t,2*v+2*t+1)=(v+v+(0+2*t),v+v+(1+2*t))
    congr 1 <;> omega
  · change (2*v+2*t+1,v+raw.2)=(v+v+(1+2*t),(finSumFinEquiv ab.2).val)
    rw [r]; congr 1; omega

theorem row_number (T : Table 2) (i : Fin (graph T).rows) :
    rowAt T.vertices T.rows (sourceAt T) i.val=((graph T).atIndex i 0 |>.val,(graph T).atIndex i 1 |>.val) := by
  let v := T.vertices
  let m := T.rows
  let p := pathCount v m
  obtain ⟨a,rfl⟩ := (edgeNumber v m).surjective i
  let vn := vertexNumber v m
  change rowAt v m (sourceAt T) (edgeNumber v m a).val =
    ((vn ((G (endpoints T) ((edgeNumber v m).symm (edgeNumber v m a))).1)).val,
     (vn ((G (endpoints T) ((edgeNumber v m).symm (edgeNumber v m a))).2)).val)
  rw [Equiv.symm_apply_apply]
  rcases a with ⟨e,j⟩ | ⟨e,b⟩ | c
  · let t := (pathNumber v m e).val
    have ht : t<p := (pathNumber v m e).isLt
    have hj := j.isLt
    change rowAt v m (sourceAt T) (j.val+3*t)=_
    rw [rowAt,ite_eq_left (show j.val+3*t<3*p by omega)]
    rw [show (j.val+3*t)/3=t by omega,show (j.val+3*t)%3=j.val by omega]
    exact leg T e j
  · let t := (pathNumber v m e).val
    have ht : t<p := (pathNumber v m e).isLt
    have cb : (finTwoEquiv.symm b).val=b.toNat := by cases b <;> rfl
    have hb : b.toNat≤1 := by cases b <;> decide
    let i := p*3+((finTwoEquiv.symm b).val+2*t)
    change rowAt v m (sourceAt T) i=(v+v+((finTwoEquiv.symm b).val+2*t),
      v+v+p*2+((orient e) (if b then 1 else 0)).val)
    have hi : i=3*p+(b.toNat+2*t) := by dsimp [i]; rw [cb]; omega
    rw [hi,rowAt,ite_eq_right (by change ¬ _<3*p; omega),ite_eq_left (by change _<5*p; omega)]
    rw [show 3*p+(b.toNat+2*t)-3*pathCount v m=b.toNat+2*t by change 3*p+_-3*p=_; omega]
    dsimp only
    rw [show (b.toNat+2*t)/2=t by omega,show (b.toNat+2*t)%2=b.toNat by omega,←ban_axis v m e b,cb]
    change (2*v+(b.toNat+2*t),2*v+2*p+banAxis m t b.toNat)=(v+v+(b.toNat+2*t),v+v+p*2+banAxis m t b.toNat)
    congr 1 <;> omega
  · change rowAt v m (sourceAt T) (p*3+(p*2+c.val))=(v+v+p*2+c.val,v+v+p*2+(c+1).val)
    have hc := c.isLt
    rw [rowAt,ite_eq_right (by change ¬ _<3*p; omega),ite_eq_right (by change ¬ _<5*p; omega)]
    change (2*v+2*p+_,2*v+2*p+_)=(v+v+p*2+c.val,v+v+p*2+((c.val+1)%3))
    congr 1 <;> omega

def rows (v m : ℕ) (source : ℕ → ℕ × ℕ) :=
  (List.range (5*pathCount v m+3)).map (rowAt v m source)

theorem row_list (T : Table 2) : rows T.vertices T.rows (sourceAt T) =
    List.ofFn (fun i : Fin (graph T).rows => ((graph T).atIndex i 0 |>.val,(graph T).atIndex i 1 |>.val)) := by
  have sz : (graph T).rows=5*pathCount T.vertices T.rows+3 := by
    change _*3+(_*2+3)=_; omega
  apply List.ext_getElem (by simp [rows,sz])
  intro i _ hr
  have hi : i<(graph T).rows := by simpa only [List.length_ofFn] using hr
  simpa only [rows,List.getElem_map,List.getElem_range,List.getElem_ofFn] using row_number T ⟨i,hi⟩

def graphFile (v m : ℕ) (source : ℕ → ℕ × ℕ) :=
  serialize (2*v+2*pathCount v m+3) (rows v m source)

theorem graph_file (T : Table 2) : graphFile T.vertices T.rows (sourceAt T)=file (graph T) := by
  rw [graphFile,row_list]
  let A := graph T
  have sz : A.vertices=2*T.vertices+2*pathCount T.vertices T.rows+3 := by change _+_+_*2+3=_; omega
  change serialize _ (List.ofFn fun i : Fin A.rows => ((A.atIndex i 0).val,(A.atIndex i 1).val))=file A
  rw [←sz]
  simp only [serialize,List.length_ofFn,file,List.append_cancel_left_eq,emit,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp [emit,edgeBits,List.ofFn_succ]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathNumberedRows
