/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisExposedPrefix
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisExposedPrefix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decorating only the repeated-position pair tests in the permutation prefix family gives two distinct neighbours at every graph site with quadratic many sites and ordinary three-axis faces. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisRootCycles
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPrefixTopology

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisExposedPrefix
open KleinOctantSATSharedAxisFaces KleinOctantSATAxisNineTriangleClause KleinOctantSATAxisRootCycles
  ExactOnePermutationFormula ExactOnePermanentProjection
set_option autoImplicit false
variable {V E K : Type} {n : ℕ}

abbrev Root (n : ℕ) := Fin 1 ⊕ Line n
def markedClause : Root n → Clause n :=
  Sum.elim Sum.inl (fun l => .inr (l,.inr (.inr 1)))
def root (k : Root n) : Site (varCount n) (clauses n) :=
  .inr (clauseIndex n (markedClause k),some 0)
abbrev Sites (n : ℕ) := Site (varCount n) (clauses n) ⊕ (Root n × Bool)
abbrev Edges (n : ℕ) := Wire (clauses n) ⊕ (Root n × Axis)
def graph (n : ℕ) : Edges n → Sites n × Sites n := augment (ends (formula n)) root

def Neighbour (d : E → V × V) (x y : V) := ∃ e, d e=(x,y) ∨ d e=(y,x)
def Two (d : E → V × V) (x : V) := ∃ y z, y ≠ z ∧ Neighbour d x y ∧ Neighbour d x z

private theorem lift_two (d : E → V × V) (r : K → V) {x : V} (h : Two d x) :
    Two (augment d r) (.inl x) := by
  obtain ⟨y,z,ne,⟨e,he⟩,⟨f,hf⟩⟩ := h
  refine ⟨.inl y,.inl z,Sum.inl_injective.ne ne,⟨.inl e,?_⟩,⟨.inl f,?_⟩⟩
  · rcases he with he|he <;> simp [augment,he]
  · rcases hf with hf|hf <;> simp [augment,hf]

private theorem root_two (d : E → V × V) (r : K → V) (k : K) :
    Two (augment d r) (.inl (r k)) :=
  ⟨.inr (k,false),.inr (k,true),by simp,⟨.inr (k,0),Or.inl rfl⟩,⟨.inr (k,2),Or.inr rfl⟩⟩

private theorem fresh_two (d : E → V × V) (r : K → V) (k : K) (b : Bool) :
    Two (augment d r) (.inr (k,b)) := by
  cases b
  · exact ⟨.inl (r k),.inr (k,true),by simp,⟨.inr (k,0),Or.inr rfl⟩,⟨.inr (k,1),Or.inl rfl⟩⟩
  · exact ⟨.inl (r k),.inr (k,false),by simp,⟨.inr (k,2),Or.inl rfl⟩,⟨.inr (k,1),Or.inr rfl⟩⟩

private theorem heads (c : Clause n) : gates c 0 ≠ gates c 1 ∧ gates c 0 ≠ gates c 2 := by
  rcases c with u|⟨l,j|i|b⟩
  · simp [gates]
  · simp [gates,state]
  · simp [gates,state,cell]
  · fin_cases b <;> simp [gates,state]

private theorem tails (c : Clause n) : (∃ k, markedClause k=c) ∨ gates c 1 ≠ gates c 2 := by
  rcases c with u|⟨l,j|i|b⟩
  · exact .inl ⟨.inl u,rfl⟩
  · right; simp [gates,state]
  · right; simp [gates,state,cell]
  · fin_cases b
    · right; simp [gates]
    · exact .inl ⟨.inr l,rfl⟩

private theorem helper_two (c : Fin (clauses n)) (h : Test) :
    Two (graph n) (.inl (.inr (c,h))) := by
  obtain ⟨t,rfl⟩ := (clauseIndex n).surjective c
  let c := clauseIndex n t
  have pair (i j : Axis) (hi : h ≠ some i) (hj : h ≠ some j) (ne : gates t i ≠ gates t j) :
      Two (graph n) (.inl (.inr (c,h))) := by
    apply lift_two
    refine ⟨.inl (formula n c i),.inl (formula n c j),?_,⟨(c,⟨(h,i),hi⟩),Or.inr rfl⟩,
      ⟨(c,⟨(h,j),hj⟩),Or.inr rfl⟩⟩
    simpa [formula,c] using ne
  cases h with
  | none => exact pair 0 1 (by decide) (by decide) (heads t).1
  | some i =>
    fin_cases i
    · rcases tails t with ⟨k,rfl⟩|ne
      · exact root_two _ root k
      · exact pair 1 2 (by decide) (by decide) ne
    · exact pair 0 2 (by decide) (by decide) (heads t).2
    · exact pair 0 1 (by decide) (by decide) (heads t).1

private theorem var_two (x : Fin (varCount n)) : Two (graph n) (.inl (.inl x)) := by
  obtain ⟨e,j,h⟩ := KleinOctantSATAxisPrefixTopology.covered n (.inl (.inl x))
  have occurs : ∃ c i, formula n c i=x := by
    fin_cases j
    · exact ⟨e.1,e.2.val.2,by simpa [KleinOctantSATAxisPrefixTopology.complex,triangle,ends] using h⟩
    · simp [KleinOctantSATAxisPrefixTopology.complex,triangle,ends] at h
    · simp [KleinOctantSATAxisPrefixTopology.complex,triangle] at h
  obtain ⟨c,i,rfl⟩ := occurs
  obtain ⟨j,hj⟩ : ∃ j : Axis, j ≠ i := (by decide : ∀ i : Axis, ∃ j : Axis, j ≠ i) i
  apply lift_two
  exact ⟨.inr (c,none),.inr (c,some j),by simp,
    ⟨(c,⟨(none,i),by simp⟩),Or.inl rfl⟩,⟨(c,⟨(some j,i),by simpa using hj⟩),Or.inl rfl⟩⟩

theorem every_site (s : Sites n) : Two (graph n) s := by
  rcases s with (x|⟨c,h⟩)|⟨k,b⟩
  · exact var_two x
  · exact helper_two c h
  · exact fresh_two _ root k b

open KleinOctantSATAxisFacePropagation

def key (d : E → V × V) (e : E) : Sym2 V := s((d e).1, (d e).2)
abbrev Cluster (d : E → V × V) := Relation.ReflTransGen (Touch (triangle d))

private theorem old_corner (d : E → V × V) (e : E) {x : V} (i : Axis)
    (h : triangle d e i = .inl x) : (d e).1=x ∨ (d e).2=x := by
  fin_cases i <;> simp [triangle] at h <;> simp [h]

private theorem private_corner (d : E → V × V) {e f : E} (ne : e ≠ f) (i : Axis) :
    triangle d e i ≠ .inr f := by fin_cases i <;> simp [triangle,ne]

private theorem touch_key (d : E → V × V) (loopless : ∀ e, (d e).1 ≠ (d e).2)
    {e f : E} (h : Touch (triangle d) e f) : key d e = key d f := by
  by_cases same : e=f
  · rw [same]
  obtain ⟨i,j,k,l,kl,hi,hj⟩ := h
  have both : ((d e).1=(d f).1 ∨ (d e).2=(d f).1) ∧
      ((d e).1=(d f).2 ∨ (d e).2=(d f).2) := by
    fin_cases k <;> fin_cases l <;> first
      | exact (kl rfl).elim
      | exact (private_corner d same i hi).elim
      | exact (private_corner d same j hj).elim
      | exact ⟨old_corner d e i hi,old_corner d e j hj⟩
      | exact ⟨old_corner d e j hj,old_corner d e i hi⟩
  apply Sym2.eq_iff.mpr
  have ne := loopless f
  rcases both with ⟨a|a,b|b⟩ <;> grind

theorem cluster_iff (d : E → V × V) (loopless : ∀ e, (d e).1 ≠ (d e).2) {e f : E} :
    Cluster d e f ↔ key d e = key d f := by
  constructor
  · intro path
    induction path with
    | refl => rfl
    | tail _ h ih => exact ih.trans (touch_key d loopless h)
  · intro eq
    apply Relation.ReflTransGen.single
    rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨0,1,0,1,by decide,congrArg Sum.inl a,congrArg Sum.inl b⟩
    · exact ⟨0,1,1,0,by decide,congrArg Sum.inl a,congrArg Sum.inl b⟩

/-- A public site lies on faces in two different edge-connected components. -/
def Public (d : E → V × V) (x : V) :=
  ∃ e f i j, triangle d e i=.inl x ∧ triangle d f j=.inl x ∧ ¬ Cluster d e f

private theorem incident_key {d : E → V × V} {x y : V} (h : Neighbour d x y) :
    ∃ e i, triangle d e i=.inl x ∧ key d e=s(x,y) := by
  obtain ⟨e,he|he⟩ := h
  · exact ⟨e,0,by simp [triangle,he],by simp [key,he]⟩
  · exact ⟨e,1,by simp [triangle,he],by simp [key,he]⟩

theorem public_of_two {d : E → V × V} (loopless : ∀ e, (d e).1 ≠ (d e).2) {x : V}
    (h : Two d x) : Public d x := by
  obtain ⟨y,z,ne,hy,hz⟩ := h
  obtain ⟨e,i,hi,he⟩ := incident_key hy
  obtain ⟨f,j,hj,hf⟩ := incident_key hz
  refine ⟨e,f,i,j,hi,hj,fun path => ?_⟩
  have eq := he.symm.trans (((cluster_iff d loopless).mp path).trans hf)
  rcases Sym2.eq_iff.mp eq with ⟨_,h⟩|⟨a,b⟩
  · exact ne h
  · exact ne (b.trans a)

theorem loopless (e : Edges n) : ((graph n) e).1 ≠ ((graph n) e).2 := by
  rcases e with e|⟨k,i⟩
  · simp [graph,augment,ends]
  · fin_cases i <;> simp [graph,augment]

theorem exposed (e : Edges n) (a : Sites n ⊕ Edges n → Axis)
    (legal : Legal (triangle (graph n) e) a) :
    Public (graph n) ((graph n) e).1 ∧ Public (graph n) ((graph n) e).2 ∧
    a (.inl ((graph n) e).1) ≠ a (.inl ((graph n) e).2) :=
  ⟨public_of_two loopless (every_site _),public_of_two loopless (every_site _),((local_rule ..).mp legal).1⟩

theorem feasible (n : ℕ) : ∃ a, ∀ e, Legal (triangle (graph n) e) a :=
  (feasible_iff _ root).mpr (threeColors (formula n))

theorem resources (n : ℕ) : Fintype.card (Sites n) = 21*n^2+32*n+8 ∧
    Fintype.card (Edges n) = 36*n^2+60*n+12 := by
  obtain ⟨vars,cs,_⟩ := ExactOnePermanentProjection.resources n
  have wires := triangle_count n
  have roots : Fintype.card (Root n)=1+(n+n) := by simp [Root,Line]
  constructor
  · simp only [Sites,Site,Test,Axis,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
      Fintype.card_bool,Fintype.card_fin,roots,vars,cs]
    ring
  · rw [Fintype.card_sum,wires,Fintype.card_prod,roots,Fintype.card_fin]
    ring

theorem permanent {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    triangleSum (graph n) (lists (weight (entry A ∘ (varIndex n).symm))) = A.permanent :=
  KleinOctantSATAxisRootCycles.permanent A root

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisExposedPrefix
