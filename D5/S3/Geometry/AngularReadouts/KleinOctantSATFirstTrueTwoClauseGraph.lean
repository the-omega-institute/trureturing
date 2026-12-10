/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTwoClauseGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTwoClauseGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compile a numbered graph into satisfiable two-literal clauses with exactly one occurring variable per vertex. Identify its model polynomial under literal substitution with the weighted independent-set sum, including isolated vertices. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueVertexNumbers
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCircuit
import D5.S3.Geometry.AngularReadouts.DiagonalSlotRooks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTwoClauseGraph
open Complexity SAT
open KleinOctantSATClauseFreeVariables (names Var assign)
open KleinOctantSATFirstTrueVertexNumbers (occursName occurs_iff)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATFirstTrueCircuit (modelSum Label)
open DiagonalSlotRooks (Edges independent)
open MvPolynomial
set_option autoImplicit false
variable {n : ℕ}

def edgeList (es : Edges n) : List (Fin n × Fin n) :=
  ((es.map finProdFinEquiv.toEmbedding).sort).map finProdFinEquiv.symm

@[simp] theorem mem_edges (es : Edges n) (e : Fin n × Fin n) : e∈edgeList es ↔ e∈es := by
  simp only [edgeList,List.mem_map,Finset.mem_sort,Finset.mem_map]
  constructor
  · rintro ⟨k,⟨p,hp,rfl⟩,rfl⟩
    simpa using hp
  · intro he
    exact ⟨finProdFinEquiv e,⟨e,he,rfl⟩,finProdFinEquiv.symm_apply_apply _⟩

private def touch (i : Fin n) : Clause := [⟨i,true⟩,⟨i,false⟩]
private def ban (e : Fin n × Fin n) : Clause := [⟨e.1,false⟩,⟨e.2,false⟩]

/-- Tautological clauses keep isolated vertices visible to the occurring-variable semantics. -/
def formula (es : Edges n) : CNF := (List.finRange n).map touch ++ (edgeList es).map ban

theorem row_iff (es : Edges n) (c : Clause) : c∈formula es ↔
    (∃ i : Fin n, touch i=c) ∨ (∃ e∈es, ban e=c) := by simp [formula]

theorem width (es : Edges n) {c : Clause} (h : c∈formula es) : c.length=2 := by
  rcases (row_iff es c).mp h with ⟨i,rfl⟩|⟨e,_,rfl⟩ <;> rfl

theorem name_iff (es : Edges n) (k : ℕ) : k∈names (formula es) ↔ k<n := by
  rw [←occurs_iff]
  simp only [occursName,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨c,hc,l,hl,rfl⟩
    rcases (row_iff es c).mp hc with ⟨i,rfl⟩|⟨e,_,rfl⟩
    · simp only [touch,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl <;> exact i.isLt
    · simp only [ban,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl
      · exact e.1.isLt
      · exact e.2.isLt
  · intro h
    let i : Fin n := ⟨k,h⟩
    exact ⟨touch i,(row_iff ..).mpr (Or.inl ⟨i,rfl⟩),⟨k,true⟩,List.mem_cons_self ..,rfl⟩

def vertex (es : Edges n) : Fin n ≃ Var (formula es) where
  toFun i := ⟨i.val,(name_iff es i.val).mpr i.isLt⟩
  invFun v := ⟨v.val,(name_iff es v.val).mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem eval (es : Edges n) (a : Assignment) :
    evalCNF a (formula es)=true ↔ independent es (fun i => a i.val) := by
  have anyTouch (i : Fin n) : evalClause a (touch i)=true := by
    cases h : a i.val <;> simp [touch,evalClause,evalLiteral,h]
  have anyBan (e : Fin n × Fin n) : evalClause a (ban e)=true ↔ ¬(a e.1.val=true ∧ a e.2.val=true) := by
    cases h : a e.1.val <;> cases j : a e.2.val <;> simp [ban,evalClause,evalLiteral,h,j]
  simp [evalCNF,formula,List.all_eq_true,anyTouch,anyBan,independent]

theorem satisfiable (es : Edges n) : Satisfiable (formula es) :=
  ⟨fun _ => false,(eval es _).mpr (by simp [independent])⟩

private theorem atVertex (es : Edges n) (a : Var (formula es) → Bool) (i : Fin n) :
    assign (formula es) a i.val=a (vertex es i) := by
  simp [assign,(name_iff es i.val).mpr i.isLt,vertex]

def models (es : Edges n) : Sat (formula es) ≃ {a : Fin n → Bool // independent es a} where
  toFun a := ⟨fun i => a.val (vertex es i),by
    simpa only [atVertex] using (eval es _).mp a.property⟩
  invFun a := ⟨fun v => a.val ((vertex es).symm v),by
    apply (eval es _).mpr
    simpa only [atVertex,Equiv.symm_apply_apply] using a.property⟩
  left_inv a := Subtype.ext (funext fun v => congrArg a.val ((vertex es).apply_symm_apply v))
  right_inv a := Subtype.ext (funext fun i => congrArg a.val ((vertex es).symm_apply_apply i))

theorem literal_sum (es : Edges n) : modelSum (formula es)=
    ∑ a : {a : Fin n → Bool // independent es a}, ∏ i, (X (vertex es i,a.val i) : MvPolynomial _ ℚ) := by
  classical
  unfold modelSum
  apply Fintype.sum_equiv (models es)
  intro a
  exact ((vertex es).prod_comp (fun v => (X (v,a.val v) : MvPolynomial _ ℚ))).symm

theorem weighted {R : Type*} [CommRing R] [Algebra ℚ R] (es : Edges n) (x : Fin n → R) :
    aeval (fun p : Label (formula es) => if p.2 then x ((vertex es).symm p.1) else 1)
      (modelSum (formula es))=
    ∑ a : {a : Fin n → Bool // independent es a}, ∏ i, if a.val i then x i else 1 := by
  classical
  simp only [modelSum,map_sum,map_prod,aeval_X]
  apply Fintype.sum_equiv (models es)
  intro a
  rw [←(vertex es).prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply]
  rfl

theorem lengths (es : Edges n) : (formula es).length=n+es.card ∧
    (encode (formula es)).length≤1+(2*n+8)*(n+es.card) := by
  have rows : (formula es).length=n+es.card := by simp [formula,edgeList]
  refine ⟨rows,?_⟩
  have cost (c : Clause) (hc : c∈formula es) : (encodeClause c).length+1≤2*n+8 := by
    rcases (row_iff es c).mp hc with ⟨i,rfl⟩|⟨e,_,rfl⟩
    · simp only [touch,SATBounds.encodeClause_cons_length,SATBounds.encodeClause_nil_length]
      omega
    · simp only [ban,SATBounds.encodeClause_cons_length,SATBounds.encodeClause_nil_length]
      have := e.1.isLt
      have := e.2.isLt
      omega
  have all (f : CNF) (h : ∀ c∈f,(encodeClause c).length+1≤2*n+8) :
      (encode f).length≤1+(2*n+8)*f.length := by
    induction f with
    | nil => exact Nat.le_refl 1
    | cons c cs ih =>
      have a := h c (List.mem_cons_self ..)
      have b := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      rw [SATBounds.encode_cons_length,List.length_cons,Nat.mul_succ]
      omega
  exact rows ▸ all (formula es) cost

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTwoClauseGraph
